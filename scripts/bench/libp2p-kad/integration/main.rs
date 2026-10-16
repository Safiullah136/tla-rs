use std::io::{self, BufRead, Write};
fn main() {
    match std::env::args().nth(1).as_deref() {
        None => kad_integration_witness::refinement_rpc_witness(),
        Some("--routing") => kad_integration_witness::refinement_routing_witness(),
        Some("--records") => kad_integration_witness::refinement_records_witness(),
        Some("--distances") => println!("{}", kad_integration_witness::refinement_distances()),
        Some(mode @ ("--routing-traces" | "--routing-geometry-traces" | "--expiry")) => {
            let mut output = io::BufWriter::new(io::stdout().lock());
            for line in io::stdin().lock().lines() {
                let line = line.unwrap();
                let result = match mode {
                    "--routing-traces" => kad_integration_witness::refinement_routing_trace(&line),
                    "--routing-geometry-traces" => kad_integration_witness::refinement_geometry_trace(&line),
                    _ => kad_integration_witness::refinement_expiry_trace(&line),
                };
                writeln!(output, "{result:?}").unwrap();
            }
        }
        Some(mode @ ("--closest-traces" | "--fixed-traces" | "--disjoint-traces")) => {
            let mut output = io::BufWriter::new(io::stdout().lock());
            for line in io::stdin().lock().lines() {
                let line = line.unwrap();
                let result = match mode {
                    "--fixed-traces" => kad_integration_witness::refinement_fixed_trace(&line),
                    "--disjoint-traces" => kad_integration_witness::refinement_disjoint_trace(&line),
                    _ => kad_integration_witness::refinement_trace(&line),
                };
                writeln!(output, "{result}").unwrap();
            }
        }
        _ => panic!("unknown witness mode"),
    }
}
