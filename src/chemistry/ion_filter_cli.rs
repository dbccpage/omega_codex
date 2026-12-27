#[path = "ion_filter.rs"]
mod ion_filter;
use ion_filter::*;
use std::io::{self, Read};
fn main() {
    if let Err(e) = run() {
        eprintln!("{}", e);
        std::process::exit(1)
    }
}
fn run() -> Result<(), Box<dyn std::error::Error>> {
    let command = std::env::args().nth(1).ok_or("COMMAND_REQUIRED")?;
    let mut text = String::new();
    io::stdin().read_to_string(&mut text)?;
    if command == "grid" {
        let v: Vec<f64> = text
            .split_whitespace()
            .map(str::parse)
            .collect::<Result<_, _>>()?;
        if v.len() != 9 {
            return Err("GRID_INPUT_INVALID".into());
        }
        let g = grid([v[0], v[1], v[2]], [v[3], v[4], v[5]], [v[6], v[7], v[8]])?;
        print!("[");
        for (i, c) in g.iter().enumerate() {
            if i > 0 {
                print!(",")
            }
            print!(
                "{{\"id\":{},\"position_angstrom\":[{:.12},{:.12},{:.12}]}}",
                c.id, c.point[0], c.point[1], c.point[2]
            )
        }
        println!("]");
    } else if command == "search" {
        let mut candidates = Vec::new();
        let mut energies = Vec::new();
        for line in text.lines() {
            let v: Vec<&str> = line.split_whitespace().collect();
            if v.len() != 6 {
                return Err("TABLE_ROW_INVALID".into());
            }
            candidates.push(Candidate {
                id: v[0].parse()?,
                point: [v[1].parse()?, v[2].parse()?, v[3].parse()?],
                admissible: v[4] == "1",
            });
            energies.push(if v[5] == "NA" {
                None
            } else {
                Some(v[5].parse::<f64>()?)
            });
        }
        print!("{{\"runs\":[");
        let mut first = true;
        for method in METHODS {
            for seed in 0..20 {
                let trace = search(&candidates, method, seed, |i| energies[i])?;
                if !first {
                    print!(",")
                }
                first = false;
                print!(
                    "{{\"method\":\"{}\",\"seed\":{},\"queries\":[",
                    method.name(),
                    seed
                );
                for (n, (id, _)) in trace.iter().enumerate() {
                    if n > 0 {
                        print!(",")
                    }
                    print!("{}", id)
                }
                print!("]}}");
            }
        }
        print!("],\"basins\":[");
        for (i, id) in distinct_basins(&candidates, &energies).iter().enumerate() {
            if i > 0 {
                print!(",")
            }
            print!("{}", id)
        }
        println!("]}}");
    } else {
        return Err("UNKNOWN_COMMAND".into());
    }
    Ok(())
}
