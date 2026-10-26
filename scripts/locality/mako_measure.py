#!/usr/bin/env python3
"""Mako's proof by the raft-rs accounting (glue_families / port_refinement_lines, by hand for a crate
with no un-ghosted baseline): coupling.rs by function role (VIR extents), the exec files by line
(exec / contract / proof / recording / ghost items, each refinement-related or ordinary by the names it
uses), and the covered exec code.

Usage (from the repository root):
  SPEC_EXPORT_DIR=... src/ports/mako/verify.sh --verus PATH --no-verify --log vir --log vir-option=no_type
  python3 scripts/locality/parse_vir.py .verus-log/crate.vir <dir>/mako-funcs.json
  S=<dir> python3 scripts/locality/mako_measure.py
"""
import json, re, collections, os, sys
S=os.environ.get('S', os.path.dirname(os.path.abspath(__file__))); ROOT='src/ports/mako/core/src/'
fns=[f for f in json.load(open(S+'/mako-funcs.json')) if (f['module'] or '').startswith('lib::')]
name=lambda f: f['path'].split('::')[-1]
# ---------------- A. coupling.rs families (VIR extents)
FAM={
 'views': 'n_view my_rank c_view role_view log_view votes_view match_view next_view state_view entry_view entries_view match_of rank last_term_of request_vote_msg campaign_msg vote_reply_view reply_msg comp_msg empty_msg first_msg ae_view ae_answer send_msg',
 'view algebra': 'lemma_rank_bounds lemma_sorted_len lemma_sorted_ge lemma_rank_of lemma_my_rank lemma_peer_ranks_differ lemma_log_view_push lemma_no_conf_entries lemma_ae_result lemma_granted_ranks_contains lemma_ge_ords',
 'segment shapes': 'load_config_log step_aside_log client_request_log step_down_seg stepped_down vote_label vote_group vote_steps timeout_log settle_entries_ok granted_ranks grant_groups become_leader_log settle_step_down_log settle_won_log comp_logs fae_label ae_reject_label raise_commit fae_seg comp_commit fae_groups ae_log ae_log_ok har_label har_log reply_log_ok ge_ords advance_log sae_label send_segs send_count tick_sends_log',
 'action lemmas': 'lemma_new_ginv lemma_load_config lemma_step_aside lemma_step_aside_ginv lemma_same_view_ginv lemma_client_request_ginv lemma_step_down_seg lemma_vote_group lemma_timeout_ginv lemma_become_leader lemma_settle_step_down lemma_settle_won lemma_settle_aside lemma_fae_seg lemma_append_entries lemma_recv_step_down lemma_har_ginv lemma_reply_stutter lemma_advance_ginv lemma_same_fields_ginv lemma_rebuild_ginv',
 'batching decomposition': 'lemma_grant_groups lemma_fae_groups lemma_send_segs lemma_tick_sends_push lemma_comp_logs lemma_comp_logs_prev',
 'protocol reasoning': 'lemma_settle_quorum lemma_commit_quorum',
 'other predicates': 'ginv v2 log_entries_ok fresh view_frame settle_inputs_ok spec_fields_same coupled coupled_checked',
 'composition': 'lemma_node_cert cluster_logs theorem_mako_safety',
}
fam_of={n:k for k,v in FAM.items() for n in v.split()}
fam=collections.Counter(); famn=collections.Counter(); unassigned=[]
coup=[f for f in fns if (f['module']=='lib::coupling' or f['module'].startswith('lib::surface')) and ('coupling.rs' in f['file'] or '/surface/' in f['file'])]  # [A16] surface/ holds the definitions
for f in coup:
    n=f['line_hi']-f['line_lo']+1; k=fam_of.get(name(f))
    if k is None: unassigned.append((name(f),f['mode'],n)); k='unassigned'
    fam[k]+=n; famn[k]+=1
print('=== A. coupling.rs by family (VIR extents)'); tot=sum(fam.values())
for k,v in sorted(fam.items(), key=lambda x:-x[1]): print('  %-24s %5d lines %3d items %3d%%' % (k,v,famn[k],round(100*v/tot)))
print('  total in items', tot, '; file', sum(1 for _ in open(ROOT+'coupling.rs')))
if unassigned: print('  UNASSIGNED', unassigned)
# ---------------- B. ghost lines in the exec files
EXEC_FILES=['node.rs','heartbeat.rs','event.rs','election.rs','authority.rs','helpers.rs','log.rs','logging.rs','output.rs','pending.rs','progress.rs','lib.rs']
ghost_items={}  # file -> set of ghost lines from Spec/Proof fns (VIR extents)
for f in fns:
    fn=f['file'].split('/')[-1]
    if fn in EXEC_FILES and f['mode'] in ('Spec','Proof'):
        ghost_items.setdefault(fn,set()).update(range(f['line_lo'],f['line_hi']+1))
DIRECT=re.compile(r'\bginv\b|\bcoupled\b|coupled_checked|g_log_|\bgated_\b|crate::coupling::|glr::|\b\w+_view\b|\bL[A-Z][A-Za-z]+\b|\breplay\b|Entry::|\brank\(|votes_view|match_view|next_view|spec_entries|state_view|\bon\b.*ginv|log_ok\(')
CLAUSE=re.compile(r'^\s*(requires|ensures|invariant|decreases|returns|recommends|invariant_except_break|ensures_)\b')
tot=collections.Counter(); per=collections.defaultdict(collections.Counter)
for fn in EXEC_FILES:
    lines=open(ROOT+fn).read().split('\n'); gi=ghost_items.get(fn,set())
    state='exec'; depth=0; direct_block=[]; # stack of (depth_at_open, direct?)
    cfg_ghost=False; block_direct=False
    i=0
    while i<len(lines):
        ln=lines[i]; s=ln.strip(); i+=1; lineno=i
        if s=='' or s.startswith('//'): tot['neutral']+=1; continue
        if lineno in gi: kind='ghost items'; tot[kind]+=1; per[fn][kind]+=1; per[fn]['direct' if DIRECT.search(ln) else 'ordinary']+=1 if False else 0; per[fn][kind+'_direct' if DIRECT.search(ln) else kind+'_ord']+=1; continue
        # decide state transitions
        if s.startswith('#[cfg(verus_keep_ghost)]'): cfg_ghost=True; tot['ghost fields']+=1; per[fn]['ghost fields']+=1; continue
        if cfg_ghost: cfg_ghost=False; tot['ghost fields']+=1; per[fn]['ghost fields']+=1; continue
        if s.startswith('#[verifier') or s.startswith('#[allow') and False: tot['contract']+=1; per[fn]['contract_ord']+=1; continue
        if state=='exec':
            if CLAUSE.match(s): state='contract'; depth=0; block_direct=False
            elif s.startswith('proof {') or s=='proof' : state='proof'; depth=0; block_direct=bool(DIRECT.search(s))
            elif s.startswith('assert') or s.startswith('let ghost') or s.startswith('let tracked') or re.match(r'^\s*\w+(\.\w+)*@? = Ghost\(',ln) or 'Ghost(' in s and '=' in s and not 'fn ' in s:
                state='assert'; depth=0; block_direct=bool(DIRECT.search(s))
        if state=='contract':
            d=DIRECT.search(ln) is not None
            opens=ln.count('{')-ln.count('}')
            # body brace of the fn at depth 0 ends the clauses
            if depth==0 and re.match(r'^\s*\{\s*$',ln) or (depth==0 and s=='{'):
                state='exec'; tot['neutral']+=1; continue
            kind='contract'; sub='direct' if (d or any(direct_block)) else 'ord'
            tot[kind]+=1; per[fn][kind+'_'+sub]+=1
            if DIRECT.search(ln) and opens>0: direct_block.extend([True]*opens)
            elif opens>0: direct_block.extend([False]*opens)
            elif opens<0: 
                for _ in range(-opens):
                    if direct_block: direct_block.pop()
            depth+=opens
            if depth<0: depth=0
            # a clause ends when a line at depth 0 opens the body brace '{' at its end (e.g. "ensures ... {"? rare) -> handled by next '{' line
            continue
        if state in ('proof','assert'):
            opens=ln.count('{')-ln.count('}')
            if DIRECT.search(ln): block_direct=True
            rec = ('g_log_@ =' in ln) or ('crate::coupling::lemma_' in ln) or ('crate::coupling::theorem' in ln)
            kind='recording' if rec else 'proof'
            sub='direct' if (block_direct or DIRECT.search(ln)) else 'ord'
            tot[kind]+=1; per[fn][kind+'_'+sub]+=1
            depth+=opens
            if depth<=0 and (state=='assert' and (s.endswith(';') or depth<0 or (opens==0 and depth==0 and not s.endswith('{'))) or (state=='proof' and depth<=0 and opens!=0)):
                state='exec'
            if state=='assert' and depth==0 and (s.endswith(';')): state='exec'
            continue
        tot['exec']+=1; per[fn]['exec']+=1
print('=== B. the exec files, by line')
for k in ['exec','contract','proof','recording','ghost items','ghost fields','neutral']: print('  %-14s %6d' % (k,tot[k]))
g=sum(v for k,v in tot.items() if k not in ('exec','neutral')); print('  ghost total', g, '; exec', tot['exec'], '; neutral', tot['neutral'])
dsum=collections.Counter()
for fn,c in per.items():
    for k,v in c.items():
        if k.endswith('_direct'): dsum['direct:'+k[:-7]]+=v
        elif k.endswith('_ord'): dsum['ordinary:'+k[:-4]]+=v
print('  refinement-related (direct) vs ordinary:')
for k,v in sorted(dsum.items()): print('    %-26s %6d' % (k,v))
print('  per file:'); 
for fn in EXEC_FILES:
    c=per[fn]; print('    %-14s exec %5d  ghost %5d  (direct %4d)' % (fn, c['exec'], sum(v for k,v in c.items() if k!='exec'), sum(v for k,v in c.items() if k.endswith('_direct'))))
# ---------------- C. covered code
ex=[f for f in fns if f['mode']=='Exec' and f['file'].split('/')[-1]!='coupling.rs']
print('=== C. exec functions', len(ex), 'verified bodies', sum(1 for f in ex if f['has_body'] and not f['external_body']), 'external_body', [(name(f), f['line_hi']-f['line_lo']+1) for f in ex if f['external_body']])
