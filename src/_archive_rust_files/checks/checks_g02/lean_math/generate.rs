//! Lower the checked Nat equation fragment exported by Lean.

use super::{lean, output, Group, Result};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fmt::Write;
use std::fs;
use std::path::Path;

pub(super) struct Product {
    pub equations: Vec<Value>,
    pub rust: String,
    pub values: String,
}

fn export(dir: &Path, group: &Group, mappings: &[(&str, &str)]) -> Result<(Vec<Value>, String)> {
    let mut driver = format!("import Lean\nimport {}\n", group.module);
    driver.push_str(include_str!("Export.lean"));
    driver.push_str("\nopen Lean Elab Command in\n#eval show CommandElabM Unit from do\n");
    for (name, _) in mappings {
        writeln!(
            driver,
            "  let record ← liftTermElabM (OmegaCodex.LeanMath.exportDefinition `{name} `{})",
            group.module
        )?;
        writeln!(driver, "  IO.println record.compress")?;
    }
    driver.push_str("\nopen Lean Elab Command in\n#eval show CommandElabM Unit from do\n");
    writeln!(driver, "  for index in [:{}] do", group.samples)?;
    let mut columns = vec!["toString index".to_owned()];
    for (column, (name, _)) in mappings.iter().enumerate() {
        writeln!(driver, "    let value{column} ← liftTermElabM (OmegaCodex.LeanMath.checkedSample `{name} index ({name} index))")?;
        columns.push(format!("value{column}"));
    }
    writeln!(
        driver,
        "    IO.println (String.intercalate \"\\t\" [{}])",
        columns.join(", ")
    )?;
    let script = dir.join("Export.lean");
    fs::write(&script, driver)?;
    let report = String::from_utf8(output(lean(dir).arg(&script))?)?;
    let mut lines = report.lines();
    let mut equations = Vec::new();
    for (expected, symbol) in mappings {
        let mut row: Value = serde_json::from_str(lines.next().ok_or("missing Lean equation")?)?;
        if row["name"] != *expected {
            return Err(format!("expected equation record for {expected}").into());
        }
        row["rust_function"] = Value::String((*symbol).to_owned());
        equations.push(row);
    }
    let mut samples = String::new();
    for index in 0..group.samples {
        let line = lines.next().ok_or("missing Lean reference values")?;
        let fields: Vec<_> = line.split('\t').collect();
        if fields.len() != mappings.len() + 1
            || fields[0].parse::<u32>()? != index
            || fields
                .iter()
                .any(|v| v.is_empty() || !v.bytes().all(|b| b.is_ascii_digit()))
        {
            return Err(format!("invalid reference row at index {index}").into());
        }
        writeln!(samples, "{line}")?;
    }
    if lines.next().is_some() {
        return Err("extra output from Lean".into());
    }
    Ok((equations, samples))
}

struct Body<'a> {
    input: &'a str,
    callees: &'a BTreeMap<&'a str, &'a str>,
    lines: Vec<String>,
    previous_reads: usize,
}

impl Body<'_> {
    fn expression(&mut self, expr: &Value) -> Result<String> {
        let kind = expr["kind"].as_str().ok_or("missing expression kind")?;
        let (label, code) = match kind {
            "input" => return Ok(format!("nat({})?", self.input)),
            "previous" => {
                self.previous_reads = self
                    .previous_reads
                    .checked_sub(1)
                    .ok_or("unexpected recursive call")?;
                if self.previous_reads == 0 {
                    return Ok("previous".into());
                }
                // Bind the clone before a later subtree can consume the original.
                ("previous", "previous.clone()".into())
            }
            "literal" => {
                let value = expr["value"]
                    .as_u64()
                    .and_then(|n| u32::try_from(n).ok())
                    .ok_or("literal is outside the supported u32 range")?;
                return Ok(format!("nat({value})?"));
            }
            "add" | "mul" | "pow" => {
                let left = self.expression(&expr["left"])?;
                let right = self.expression(&expr["right"])?;
                let label = match kind {
                    "add" => "sum",
                    "mul" => "product",
                    _ => "power",
                };
                (
                    label,
                    format!("lean_nat::{kind}({left}, {right}, max_bits)?"),
                )
            }
            "call" => {
                let name = expr["name"].as_str().ok_or("missing callee")?;
                let rust = self
                    .callees
                    .get(name)
                    .copied()
                    .ok_or_else(|| format!("unregistered or unordered dependency {name}"))?;
                let argument = self.expression(&expr["arg"])?;
                (
                    "term",
                    format!("{rust}(lean_nat::to_index({argument})?, max_bits)?"),
                )
            }
            _ => return Err(format!("unsupported expression kind {kind}").into()),
        };
        let binding = format!("{label}_{}", self.lines.len() + 1);
        self.lines.push(format!("let {binding} = {code};"));
        Ok(binding)
    }
}

fn previous_reads(expr: &Value) -> usize {
    match expr["kind"].as_str() {
        Some("previous") => 1,
        Some("call") => previous_reads(&expr["arg"]),
        Some("add" | "mul" | "pow") => {
            previous_reads(&expr["left"]) + previous_reads(&expr["right"])
        }
        _ => 0,
    }
}

fn render_expression(
    code: &mut String,
    expr: &Value,
    input: &str,
    callees: &BTreeMap<&str, &str>,
    indent: &str,
    recursive: bool,
) -> Result<String> {
    let mut body = Body {
        input,
        callees,
        lines: Vec::new(),
        previous_reads: if recursive { previous_reads(expr) } else { 0 },
    };
    let result = body.expression(expr)?;
    for line in body.lines {
        writeln!(code, "{indent}{line}")?;
    }
    Ok(result)
}

fn render(equations: &[Value], mappings: &[(&str, &str)]) -> Result<String> {
    let mut code = String::from("//! Generated by lean_math from elaborated Lean equations.\n\nuse super::lean_nat::{self, NatLimitError};\nuse num_bigint::BigUint;\n");
    let mut callees = BTreeMap::new();
    for (row, &(lean, rust)) in equations.iter().zip(mappings) {
        writeln!(
            code,
            "\n/// Exact evaluation of the Lean declaration `{lean}`."
        )?;
        writeln!(code, "/// `max_bits` bounds each computed natural number.")?;
        writeln!(
            code,
            "pub fn {rust}(index: u32, max_bits: u64) -> Result<BigUint, NatLimitError> {{"
        )?;
        writeln!(
            code,
            "    let nat = |value| lean_nat::from_index(value, max_bits);"
        )?;
        let bodies = &row["bodies"];
        if let Some(body) = bodies.get("body") {
            let value = render_expression(&mut code, body, "index", &callees, "    ", false)?;
            writeln!(code, "    Ok({value})")?;
        } else {
            let base =
                render_expression(&mut code, &bodies["base"], "index", &callees, "    ", false)?;
            writeln!(
                code,
                "    let mut previous = {base};\n    for predecessor in 0..index {{"
            )?;
            let step = render_expression(
                &mut code,
                &bodies["step"],
                "predecessor",
                &callees,
                "        ",
                true,
            )?;
            writeln!(code, "        previous = {step};\n    }}\n    Ok(previous)")?;
        }
        writeln!(code, "}}")?;
        callees.insert(lean, rust);
    }
    Ok(code)
}

pub(super) fn translate(dir: &Path, group: &Group, declaration: &str) -> Result<Product> {
    let end = group
        .declarations
        .iter()
        .position(|(name, _)| *name == declaration)
        .ok_or("requested declaration is absent from the reviewed group")?;
    let mappings = &group.declarations[..=end];
    let (equations, values) = export(dir, group, mappings)?;
    let rust = render(&equations, mappings)?;
    Ok(Product {
        equations,
        rust,
        values,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn rejects_unsupported_operations_and_unknown_callees() {
        let callees = BTreeMap::new();
        for term in [
            json!({"kind":"sub","left":{"kind":"input"},"right":{"kind":"literal","value":1}}),
            json!({"kind":"call","name":"outside","arg":{"kind":"input"}}),
            json!({"kind":"literal","value":u64::from(u32::MAX)+1}),
            json!({"kind":"previous"}),
        ] {
            assert!(
                render_expression(&mut String::new(), &term, "index", &callees, "    ", false)
                    .is_err()
            );
        }
    }

    #[test]
    fn nested_recursive_results_clone_before_the_last_use() {
        let term = json!({"kind":"mul","left":{"kind":"previous"},
            "right":{"kind":"add","left":{"kind":"previous"},"right":{"kind":"literal","value":1}}});
        let mut rust = String::new();
        let value = render_expression(
            &mut rust,
            &term,
            "predecessor",
            &BTreeMap::new(),
            "    ",
            true,
        )
        .unwrap();
        assert_eq!(value, "product_3");
        assert_eq!(
            rust,
            concat!(
                "    let previous_1 = previous.clone();\n",
                "    let sum_2 = lean_nat::add(previous, nat(1)?, max_bits)?;\n",
                "    let product_3 = lean_nat::mul(previous_1, sum_2, max_bits)?;\n",
            )
        );
    }
}
