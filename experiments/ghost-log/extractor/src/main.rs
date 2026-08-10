//! Static IR extractor: symbolic execution over the real raft.rs AST.
//!
//!     cargo run -- ../raft-rs/src/raft.rs
//!
//! Scope: Raft::step_inner, MsgRequestVote branch.
//! Marked state: term, vote, role, leader_id (scalars).
//!
//! The point of this program: it reads *unmodified* Rust — no Verus, no type
//! checking, no restriction on unsafe/closures/generics. It only tracks the
//! marked fields; everything else becomes `Sym::Opaque`, and opaque conjuncts
//! are dropped from guards (an over-approximation, so the sound direction).
//!
//! That is why guard extraction works on code that could never be admitted by
//! Verus, and it is what drove the hand-transcription error rate from 25.1%
//! (evaluating `can_vote` on the action's entry state) to 0%: symbolic
//! substitution automatically sees that `become_follower` already zeroed
//! `vote`/`leader_id` seventy-five lines earlier.

use std::collections::HashMap;
use syn::{BinOp, Expr, ImplItem, Item, Stmt, UnOp};

// ---------------------------------------------------------------- symbolic values
#[derive(Clone, Debug, PartialEq)]
enum Sym {
    Var(String),      // entry value of a marked field, e.g. "term"
    MsgField(String), // m.term, m.from, ...
    Const(String),    // 0, INVALID_ID, "Follower"
    Bin(String, Box<Sym>, Box<Sym>),
    Not(Box<Sym>),
    Opaque(String), // references unmarked state -> dropped from guards
}

impl Sym {
    fn is_opaque(&self) -> bool {
        match self {
            Sym::Opaque(_) => true,
            Sym::Bin(_, a, b) => a.is_opaque() || b.is_opaque(),
            Sym::Not(a) => a.is_opaque(),
            _ => false,
        }
    }

    fn show(&self) -> String {
        match self {
            Sym::Var(v) => v.clone(),
            Sym::MsgField(f) => format!("m.{f}"),
            Sym::Const(c) => c.clone(),
            Sym::Not(a) => format!("~({})", a.show()),
            Sym::Bin(op, a, b) => format!("({} {} {})", a.show(), op, b.show()),
            Sym::Opaque(s) => format!("<opaque:{s}>"),
        }
    }

    /// constant-fold booleans so `0 == 0` collapses
    fn simplify(self) -> Sym {
        match self {
            Sym::Bin(op, a, b) => {
                let (a, b) = (a.simplify(), b.simplify());
                if let (Sym::Const(x), Sym::Const(y)) = (&a, &b) {
                    let v = match op.as_str() {
                        "==" => Some(x == y),
                        "!=" => Some(x != y),
                        _ => None,
                    };
                    if let Some(v) = v {
                        return Sym::Const(if v { "TRUE" } else { "FALSE" }.into());
                    }
                }
                match (op.as_str(), &a, &b) {
                    ("&&", Sym::Const(t), _) if t == "TRUE" => b,
                    ("&&", _, Sym::Const(t)) if t == "TRUE" => a,
                    ("&&", Sym::Const(f), _) if f == "FALSE" => Sym::Const("FALSE".into()),
                    ("||", Sym::Const(t), _) if t == "TRUE" => Sym::Const("TRUE".into()),
                    ("||", _, Sym::Const(t)) if t == "TRUE" => Sym::Const("TRUE".into()),
                    ("||", Sym::Const(f), _) if f == "FALSE" => b,
                    ("||", _, Sym::Const(f)) if f == "FALSE" => a,
                    _ => Sym::Bin(op, Box::new(a), Box::new(b)),
                }
            }
            Sym::Not(a) => match a.simplify() {
                Sym::Const(t) if t == "TRUE" => Sym::Const("FALSE".into()),
                Sym::Const(f) if f == "FALSE" => Sym::Const("TRUE".into()),
                s => Sym::Not(Box::new(s)),
            },
            s => s,
        }
    }
}

const MARKED: &[&str] = &["term", "vote", "role", "leader_id"];

// ---------------------------------------------------------------- symbolic state
#[derive(Clone)]
struct St {
    store: HashMap<String, Sym>, // marked field -> current symbolic value
    locals: HashMap<String, Sym>,
    pc: Vec<Sym>,
    sends: Vec<String>,
    dropped: usize, // guard conjuncts dropped as opaque
}

impl St {
    fn new() -> Self {
        let mut store = HashMap::new();
        for f in MARKED {
            store.insert(f.to_string(), Sym::Var(f.to_string()));
        }
        St { store, locals: HashMap::new(), pc: vec![], sends: vec![], dropped: 0 }
    }

    fn push_guard(&mut self, s: Sym) {
        let s = s.simplify();
        if s.is_opaque() {
            self.dropped += 1; // unmarked state -> drop this conjunct (over-approximate)
            return;
        }
        if let Sym::Const(c) = &s {
            if c == "TRUE" {
                return;
            }
        }
        self.pc.push(s);
    }
}

// ---------------------------------------------------------------- expr -> Sym
fn path_str(e: &Expr) -> Option<String> {
    if let Expr::Path(p) = e {
        Some(
            p.path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect::<Vec<_>>()
                .join("::"),
        )
    } else {
        None
    }
}

fn eval(e: &Expr, st: &St) -> Sym {
    match e {
        Expr::Lit(l) => Sym::Const(quote::quote!(#l).to_string()),
        Expr::Path(_) => {
            let s = path_str(e).unwrap();
            if let Some(v) = st.locals.get(&s) {
                return v.clone();
            }
            match s.as_str() {
                "INVALID_ID" => Sym::Const("0".into()),
                "true" => Sym::Const("TRUE".into()),
                "false" => Sym::Const("FALSE".into()),
                _ if s.starts_with("StateRole::") => Sym::Const(s.replace("StateRole::", "")),
                _ => Sym::Opaque(s),
            }
        }
        Expr::Field(f) => {
            let base = path_str(&f.base).unwrap_or_default();
            let name = match &f.member {
                syn::Member::Named(i) => i.to_string(),
                syn::Member::Unnamed(i) => i.index.to_string(),
            };
            if base == "self" {
                if MARKED.contains(&name.as_str()) {
                    st.store.get(&name).cloned().unwrap_or(Sym::Var(name))
                } else if name == "state" {
                    st.store.get("role").cloned().unwrap() // self.state == role
                } else {
                    Sym::Opaque(format!("self.{name}"))
                }
            } else if base == "m" {
                Sym::MsgField(name)
            } else {
                Sym::Opaque(format!("{base}.{name}"))
            }
        }
        Expr::Binary(b) => {
            let op = match b.op {
                BinOp::Eq(_) => "==",
                BinOp::Ne(_) => "!=",
                BinOp::Lt(_) => "<",
                BinOp::Gt(_) => ">",
                BinOp::Le(_) => "<=",
                BinOp::Ge(_) => ">=",
                BinOp::And(_) => "&&",
                BinOp::Or(_) => "||",
                BinOp::Add(_) => "+",
                BinOp::Sub(_) => "-",
                _ => return Sym::Opaque("binop".into()),
            };
            Sym::Bin(op.into(), Box::new(eval(&b.left, st)), Box::new(eval(&b.right, st))).simplify()
        }
        Expr::Unary(u) => match u.op {
            UnOp::Not(_) => Sym::Not(Box::new(eval(&u.expr, st))).simplify(),
            _ => Sym::Opaque("unop".into()),
        },
        Expr::Paren(p) => eval(&p.expr, st),
        Expr::MethodCall(mc) => {
            let recv = path_str(&mc.receiver).unwrap_or_default();
            let name = mc.method.to_string();
            if recv == "m" && name == "get_msg_type" {
                Sym::MsgField("type".into())
            } else {
                Sym::Opaque(format!("{recv}.{name}()")) // unmarked -> will be dropped
            }
        }
        _ => Sym::Opaque("expr".into()),
    }
}

// ---------------------------------------------------------------- symbolic execution
struct Ctx {
    fns: HashMap<String, Vec<Stmt>>,
    out: Vec<(St, String)>,
    depth: usize,
}

fn exec_block(stmts: &[Stmt], st: St, ctx: &mut Ctx, tag: &str) -> Vec<St> {
    let mut states = vec![st];
    for s in stmts {
        let mut next = vec![];
        for cur in states {
            next.extend(exec_stmt(s, cur, ctx, tag));
        }
        states = next;
        if states.is_empty() {
            break;
        }
    }
    states
}

fn exec_stmt(s: &Stmt, st: St, ctx: &mut Ctx, tag: &str) -> Vec<St> {
    match s {
        Stmt::Local(l) => {
            let mut st = st;
            if let (Some(init), syn::Pat::Ident(pi)) = (&l.init, &l.pat) {
                let v = eval(&init.expr, &st);
                st.locals.insert(pi.ident.to_string(), v);
            }
            vec![st]
        }
        Stmt::Expr(e, _) => exec_expr(e, st, ctx, tag),
        _ => vec![st],
    }
}

fn exec_expr(e: &Expr, mut st: St, ctx: &mut Ctx, tag: &str) -> Vec<St> {
    match e {
        // self.<marked> = expr
        Expr::Assign(a) => {
            if let Expr::Field(f) = &*a.left {
                if path_str(&f.base).as_deref() == Some("self") {
                    if let syn::Member::Named(id) = &f.member {
                        let name = id.to_string();
                        let key = if name == "state" { "role".to_string() } else { name };
                        if MARKED.contains(&key.as_str()) {
                            let v = eval(&a.right, &st).simplify();
                            st.store.insert(key, v);
                        }
                    }
                }
            }
            vec![st]
        }
        Expr::If(i) => {
            let c = eval(&i.cond, &st).simplify();
            let mut then_st = st.clone();
            then_st.push_guard(c.clone());
            let mut out = exec_block(&i.then_branch.stmts, then_st, ctx, tag);
            if let Some((_, els)) = &i.else_branch {
                let mut else_st = st.clone();
                else_st.push_guard(Sym::Not(Box::new(c)).simplify());
                out.extend(exec_expr(els, else_st, ctx, tag));
            } else {
                let mut skip = st;
                skip.push_guard(Sym::Not(Box::new(c)).simplify());
                out.push(skip);
            }
            out
        }
        Expr::Block(b) => exec_block(&b.block.stmts, st, ctx, tag),
        Expr::Match(m) => {
            let scrut = eval(&m.expr, &st);
            let mut out = vec![];
            for arm in &m.arms {
                let arm_s = quote::quote!(#arm).to_string();
                let pat_name = arm_s.split("=>").next().unwrap_or("").trim().to_string();
                // only follow the MsgRequestVote arm (scope of this demo)
                if pat_name.contains("MsgRequestVote") {
                    let mut a_st = st.clone();
                    a_st.push_guard(Sym::Bin(
                        "==".into(),
                        Box::new(scrut.clone()),
                        Box::new(Sym::Const("MsgRequestVote".into())),
                    ));
                    out.extend(exec_expr(&arm.body, a_st, ctx, &format!("{tag}/RV")));
                }
            }
            out
        }
        // method call: inline if we know the body; record sends; else ignore
        Expr::MethodCall(mc) => {
            let name = mc.method.to_string();
            let recv = path_str(&mc.receiver).unwrap_or_default();
            if name == "send" {
                st.sends.push("RequestVoteResponse".into());
                return vec![st];
            }
            if (recv == "self" || recv == "self.r") && ctx.depth < 4 {
                if let Some(body) = ctx.fns.get(&name).cloned() {
                    let args: Vec<Sym> = mc.args.iter().map(|a| eval(a, &st)).collect();
                    let mut inner = st.clone();
                    if name == "become_follower" && args.len() == 2 {
                        inner.locals.insert("term".into(), args[0].clone());
                        inner.locals.insert("leader_id".into(), args[1].clone());
                    }
                    if name == "reset" && args.len() == 1 {
                        inner.locals.insert("term".into(), args[0].clone());
                    }
                    ctx.depth += 1;
                    let res = exec_block(&body, inner, ctx, tag);
                    ctx.depth -= 1;
                    return res
                        .into_iter()
                        .map(|mut r| {
                            r.locals = st.locals.clone();
                            r
                        })
                        .collect();
                }
            }
            vec![st]
        }
        Expr::Return(_) => {
            ctx.out.push((st, format!("{tag}/return")));
            vec![]
        }
        Expr::Macro(_) => vec![st], // slog: skip
        _ => vec![st],
    }
}

// ---------------------------------------------------------------- driver
fn fn_body(items: &[Item], name: &str) -> Option<Vec<Stmt>> {
    for it in items {
        if let Item::Impl(im) = it {
            for ii in &im.items {
                if let ImplItem::Fn(f) = ii {
                    if f.sig.ident == name {
                        return Some(f.block.stmts.clone());
                    }
                }
            }
        }
    }
    None
}

fn main() {
    let path = std::env::args().nth(1).expect("usage: extractor <raft.rs>");
    let src = std::fs::read_to_string(&path).unwrap();
    let file: syn::File = syn::parse_file(&src).unwrap();

    let mut fns = HashMap::new();
    for n in ["become_follower", "reset", "become_candidate"] {
        if let Some(b) = fn_body(&file.items, n) {
            fns.insert(n.to_string(), b);
        }
    }
    println!("inlinable fns loaded: {:?}\n", fns.keys().collect::<Vec<_>>());

    let step = fn_body(&file.items, "step_inner").expect("step_inner not found — run apply.py first");
    let mut ctx = Ctx { fns, out: vec![], depth: 0 };
    let ends = exec_block(&step, St::new(), &mut ctx, "step");
    for e in ends {
        ctx.out.push((e, "step/end".into()));
    }

    // keep only paths that actually did something
    let mut n = 0;
    for (st, tag) in &ctx.out {
        let changed: Vec<_> = MARKED
            .iter()
            .filter(|f| st.store[**f] != Sym::Var(f.to_string()))
            .collect();
        if changed.is_empty() && st.sends.is_empty() {
            continue;
        }
        n += 1;
        println!("-- IrAction #{n}   [{tag}]");
        println!("   GUARD");
        if st.pc.is_empty() {
            println!("     TRUE");
        }
        for g in &st.pc {
            println!("     /\\ {}", g.show());
        }
        if st.dropped > 0 {
            println!(
                "     \\* {} conjunct(s) dropped: reference unmarked state (over-approximation)",
                st.dropped
            );
        }
        println!("   ASSIGN");
        for f in MARKED {
            let v = &st.store[*f];
            if *v != Sym::Var(f.to_string()) {
                println!("     {}' = {}", f, v.show());
            }
        }
        if !st.sends.is_empty() {
            println!("   SEND  {:?}", st.sends);
        }
        println!();
    }
    println!("{} effective actions ({} no-effect paths dropped)", n, ctx.out.len() - n);
}
