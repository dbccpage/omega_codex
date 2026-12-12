//! Match the original non-arbitrary-precision parser at the CLI boundary.

/// The caller has already validated the JSON syntax. Preserve integer values,
/// and round other numeric tokens using serde_json's ordinary f64 parser.
pub(super) fn normalize(input: &str) -> Result<Option<String>, String> {
    let bytes = input.as_bytes();
    let mut output = String::new();
    let mut copied = 0;
    let mut index = 0;
    while index < bytes.len() {
        match bytes[index] {
            b'"' => {
                index += 1;
                while index < bytes.len() {
                    match bytes[index] {
                        b'\\' => index += 2,
                        b'"' => {
                            index += 1;
                            break;
                        }
                        _ => index += 1,
                    }
                }
            }
            b'-' | b'0'..=b'9' => {
                let start = index;
                index += 1;
                while index < bytes.len()
                    && matches!(bytes[index], b'0'..=b'9' | b'.' | b'e' | b'E' | b'+' | b'-')
                {
                    index += 1;
                }
                let token = &input[start..index];
                if token != "-0" && (token.parse::<u64>().is_ok() || token.parse::<i64>().is_ok()) {
                    continue;
                }
                let number = serde_json::from_str::<f64>(token).map_err(|error| {
                    let prefix = &input[..start];
                    let line = prefix.bytes().filter(|&byte| byte == b'\n').count() + 1;
                    let column = prefix.rsplit('\n').next().unwrap_or("").len() + error.column();
                    format!("number out of range at line {line} column {column}")
                })?;
                output.push_str(&input[copied..start]);
                output.push_str(&serde_json::to_string(&number).map_err(|error| error.to_string())?);
                copied = index;
            }
            _ => index += 1,
        }
    }
    if copied == 0 {
        return Ok(None);
    }
    output.push_str(&input[copied..]);
    Ok(Some(output))
}
