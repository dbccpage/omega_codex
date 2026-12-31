//! Multi-provider OpenAI-compatible HTTP `ModelPort` (OpenRouter / NVIDIA / Google).
//!
//! Security & cost boundary:
//! - Uses `curl --config -` over stdin so API keys NEVER appear in process argv.
//! - Free models first; paid (`Metered`) models are refused before any HTTP
//!   request unless `allow_paid == true` AND the worst-case cost of the call
//!   fits in what is left of `max_microusd` (default `$0.25` = `250_000`
//!   micro-USD per D5). The reservation is then replaced by the reported cost.
//! - Every error message is passed through `redact_secrets`.
//! AuthorityEffect: None.

use std::collections::BTreeMap;
use std::io::Write;
use std::process::{Command, Stdio};

use _v0::app::ports::{ModelPort, ModelReply, ProviderErrorKind, ProviderFailure, Seat};
use _v0::domain::roster::CostClass;
use _v0::domain::status::ExecutionOrigin;
use _v0::domain::trace::json_escape;

use crate::config::ModelMeta;
use crate::secrets::{redact_secrets, SecretString};

pub const DEFAULT_MAX_MICROUSD: u64 = 250_000; // $0.25 hard cap (D5)

/// Highest prices accepted, in USD per million tokens (so micro-USD per
/// token). Sent to OpenRouter as `provider.max_price`, which refuses the call
/// when no endpoint is this cheap. Reservations use the same two numbers.
pub const MAX_PROMPT_PRICE_MILLI: u64 = 500; // $0.50
pub const MAX_COMPLETION_PRICE_MILLI: u64 = 2_000; // $2.00
/// Allowance for the chat template a provider wraps around the prompt.
pub const TEMPLATE_TOKENS: u64 = 1_024;

pub struct LiveHttpModelPort {
    pub meta_by_key: BTreeMap<String, ModelMeta>,
    pub keys_by_provider: BTreeMap<String, SecretString>,
    pub allow_paid: bool,
    pub max_microusd: u64,
    pub spent_microusd: u64,
    pub timeout_secs: u64,
    /// Sampling temperature in thousandths. 0 repeats itself.
    pub temperature_milli: u64,
    /// Ask OpenRouter to switch the model's hidden reasoning off.
    pub reasoning_off: bool,
    /// Keep each reply under `runs/_partial_replies`, one file per seat.
    pub save_partial: bool,
}

impl LiveHttpModelPort {
    fn secrets_slice(&self) -> Vec<&SecretString> {
        self.keys_by_provider.values().collect()
    }

    fn build_request_body(meta: &ModelMeta, prompt: &str, temperature_milli: u64, reasoning_off: bool) -> String {
        // Only OpenRouter knows these two fields.
        let reasoning = if reasoning_off && meta.provider == "openrouter" {
            ",\"reasoning\":{\"effort\":\"none\"}"
        } else {
            ""
        };
        let price = if meta.provider == "openrouter" && meta.cost_class != CostClass::Free {
            let usd = |milli: u64| format!("{}.{:03}", milli / 1000, milli % 1000);
            format!(
                ",\"provider\":{{\"max_price\":{{\"prompt\":{},\"completion\":{},\"request\":0}}}}",
                usd(MAX_PROMPT_PRICE_MILLI),
                usd(MAX_COMPLETION_PRICE_MILLI)
            )
        } else {
            String::new()
        };
        format!(
            "{{\"model\":{},\"messages\":[{{\"role\":\"user\",\"content\":{}}}],\"temperature\":{}.{:03},\"max_tokens\":{}{reasoning}{price}}}",
            json_escape(&meta.slug),
            json_escape(prompt),
            temperature_milli / 1000,
            temperature_milli % 1000,
            meta.max_output_tokens
        )
    }

    /// Most this call can cost at the accepted prices, in micro-USD. A token is
    /// at least one byte, so the prompt's byte length bounds its token count.
    fn worst_case_microusd(prompt: &str, max_tokens: u64) -> u64 {
        let input = (prompt.len() as u64).saturating_add(TEMPLATE_TOKENS);
        input
            .saturating_mul(MAX_PROMPT_PRICE_MILLI)
            .saturating_add(max_tokens.saturating_mul(MAX_COMPLETION_PRICE_MILLI))
            .div_ceil(1000)
    }

    /// Provider-reported `cost` in USD, rounded up to whole micro-USD.
    fn parse_cost_microusd(src: &str) -> Option<u64> {
        let start = src.find("\"cost\":")? + "\"cost\":".len();
        let number: String = src[start..]
            .trim_start()
            .chars()
            .take_while(|c| c.is_ascii_digit() || matches!(c, '.' | 'e' | 'E' | '-' | '+'))
            .collect();
        let usd: f64 = number.parse().ok()?;
        (usd.is_finite() && usd >= 0.0).then(|| (usd * 1e6).ceil() as u64)
    }

    fn parse_json_str_after(src: &str, key: &str) -> Option<String> {
        let needle = format!("\"{key}\":");
        let start = src.find(&needle)? + needle.len();
        let rest = src[start..].trim_start();
        if !rest.starts_with('"') {
            return None;
        }
        let mut out = String::new();
        let mut chars = rest[1..].chars();
        while let Some(ch) = chars.next() {
            match ch {
                '"' => return Some(out),
                '\\' => match chars.next()? {
                    '"' => out.push('"'),
                    '\\' => out.push('\\'),
                    '/' => out.push('/'),
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    'u' => {
                        let hex: String = chars.by_ref().take(4).collect();
                        if let Ok(code) = u32::from_str_radix(&hex, 16) {
                            if let Some(u) = char::from_u32(code) {
                                out.push(u);
                            }
                        }
                    }
                    other => out.push(other),
                },
                c => out.push(c),
            }
        }
        None
    }

    fn parse_json_u64_after(src: &str, key: &str) -> Option<u64> {
        let needle = format!("\"{key}\":");
        let start = src.find(&needle)? + needle.len();
        let digits: String = src[start..]
            .trim_start()
            .chars()
            .take_while(|c| c.is_ascii_digit())
            .collect();
        digits.parse().ok()
    }
}

impl ModelPort for LiveHttpModelPort {
    fn execution_origin(&self) -> ExecutionOrigin {
        ExecutionOrigin::Live
    }

    fn call(&mut self, seat: &Seat, prompt: &str) -> Result<ModelReply, ProviderFailure> {
        let meta = self.meta_by_key.get(&seat.model_id).cloned().ok_or_else(|| {
            ProviderFailure::new(
                ProviderErrorKind::UnknownModel,
                format!("unknown model key {}", seat.model_id),
            )
        })?;
        let mut reserved = 0;
        if meta.cost_class != CostClass::Free {
            if !self.allow_paid {
                return Err(ProviderFailure::new(
                    ProviderErrorKind::PaidRefused,
                    format!("model {} is paid; pass --allow-paid", seat.model_id),
                ));
            }
            reserved = Self::worst_case_microusd(prompt, meta.max_output_tokens);
            if self.spent_microusd.saturating_add(reserved) > self.max_microusd {
                return Err(ProviderFailure::new(
                    ProviderErrorKind::PaidRefused,
                    format!(
                        "spend cap: this call could cost {reserved} micro-USD, {} of {} already used",
                        self.spent_microusd, self.max_microusd
                    ),
                ));
            }
        }
        // Local routes (llama.cpp on Jeremy's machine) carry no API key.
        // Every other provider fails closed without its .env key.
        let secret = if meta.provider == "local" {
            None
        } else {
            Some(self.keys_by_provider.get(&meta.provider).ok_or_else(|| {
                ProviderFailure::new(
                    ProviderErrorKind::ProviderError,
                    format!("missing API key in .env for provider {}", meta.provider),
                )
            })?)
        };
        let body = Self::build_request_body(&meta, prompt, self.temperature_milli, self.reasoning_off);
        // Write request JSON to a temp file so large prompts never hit Windows argv limits.
        // The API key stays exclusively on stdin via `curl --config -`.
        let body_path = std::env::temp_dir().join(format!(
            "omega_v0_req_{}_{}.json",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0)
        ));
        std::fs::write(&body_path, body.as_bytes()).map_err(|e| {
            ProviderFailure::new(
                ProviderErrorKind::ProviderError,
                format!("temp request write failed: {e}"),
            )
        })?;
        let data_arg = format!("@{}", body_path.display());
        let curl_cfg = match secret {
            Some(secret) => format!(
                "url = \"{}\"\nrequest = \"POST\"\nheader = \"Content-Type: application/json\"\nheader = \"Authorization: Bearer {}\"\nheader = \"X-Title: omega-engine-v0\"\n",
                meta.endpoint,
                secret.expose()
            ),
            None => format!(
                "url = \"{}\"\nrequest = \"POST\"\nheader = \"Content-Type: application/json\"\nheader = \"X-Title: omega-engine-v0\"\n",
                meta.endpoint
            ),
        };
        let t0 = std::time::Instant::now();
        eprintln!(
            "[omega-v0] calling seat={} model={} max_tokens={} timeout={}s",
            seat.name, seat.model_id, meta.max_output_tokens, self.timeout_secs
        );
        let child_res = Command::new("curl")
            .args([
                "--silent",
                "--show-error",
                "--max-time",
                &self.timeout_secs.to_string(),
                "--write-out",
                "\n%{http_code}",
                "--config",
                "-",
                "--data-binary",
                &data_arg,
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn();
        let mut child = match child_res {
            Ok(c) => c,
            Err(e) => {
                let _ = std::fs::remove_file(&body_path);
                return Err(ProviderFailure::new(
                    ProviderErrorKind::ProviderError,
                    redact_secrets(&format!("curl spawn failed: {e}"), &self.secrets_slice()),
                ));
            }
        };
        // From here the provider may bill, so the reservation stands until the
        // provider reports a cost or answers with an error status.
        self.spent_microusd = self.spent_microusd.saturating_add(reserved);
        if let Some(mut stdin) = child.stdin.take() {
            let _ = stdin.write_all(curl_cfg.as_bytes());
        }
        let output_res = child.wait_with_output();
        let _ = std::fs::remove_file(&body_path);
        let output = output_res.map_err(|e| {
            ProviderFailure::new(
                ProviderErrorKind::ProviderError,
                redact_secrets(&format!("curl wait failed: {e}"), &self.secrets_slice()),
            )
        })?;
        let raw = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        if !output.status.success() {
            return Err(ProviderFailure::new(
                ProviderErrorKind::ProviderError,
                redact_secrets(&format!("curl error: {stderr}"), &self.secrets_slice()),
            ));
        }
        let (resp_body, status_str) = match raw.rsplit_once('\n') {
            Some((b, s)) => (b, s.trim()),
            None => (raw.as_ref(), "0"),
        };
        let status: u16 = status_str.parse().unwrap_or(0);
        let reported = Self::parse_cost_microusd(resp_body);
        if (400..500).contains(&status) || reported.is_some() {
            // A 4xx was refused before the model ran. A 5xx may have run it.
            self.spent_microusd = self.spent_microusd - reserved + reported.unwrap_or(0);
        }
        if status == 429 {
            return Err(ProviderFailure::new(
                ProviderErrorKind::RateLimit,
                redact_secrets(
                    &format!("HTTP 429: {}", &resp_body[..resp_body.len().min(200)]),
                    &self.secrets_slice(),
                ),
            ));
        }
        if !(200..300).contains(&status) {
            return Err(ProviderFailure::new(
                ProviderErrorKind::ProviderError,
                redact_secrets(
                    &format!("HTTP {status}: {}", &resp_body[..resp_body.len().min(240)]),
                    &self.secrets_slice(),
                ),
            ));
        }
        let tokens = Self::parse_json_u64_after(resp_body, "total_tokens").unwrap_or(0);
        let text = Self::parse_json_str_after(resp_body, "content").unwrap_or_default();
        let finish = Self::parse_json_str_after(resp_body, "finish_reason")
            .unwrap_or_else(|| "unknown".to_string());
        if text.trim().is_empty() {
            return Err(ProviderFailure::new(
                ProviderErrorKind::EmptyContent,
                format!("empty content from {}, finish={finish}, tokens={tokens}", seat.model_id),
            ));
        }
        eprintln!(
            "[omega-v0] OK seat={} model={} tokens={} finish={} elapsed={}s",
            seat.name,
            seat.model_id,
            tokens,
            finish,
            t0.elapsed().as_secs()
        );
        // Save raw reply immediately so a later seat timeout never loses completed work.
        let save_dir =
            std::path::PathBuf::from("src/omega_engine_v0_runtime/runs/_partial_replies");
        if self.save_partial && std::fs::create_dir_all(&save_dir).is_ok() {
            let safe = redact_secrets(&text, &self.secrets_slice());
            let _ = std::fs::write(save_dir.join(format!("{}.md", seat.name)), safe.as_bytes());
        }
        Ok(ModelReply {
            text,
            model_id: seat.model_id.clone(),
            provider: meta.provider.clone(),
            model_slug: meta.slug.clone(),
            token_units: tokens,
            finish_reason: finish,
        })
    }
}

impl crate::quip_pilot::Tempered for LiveHttpModelPort {
    fn set_temperature_milli(&mut self, t: u64) {
        self.temperature_milli = t;
    }
    fn set_reasoning_off(&mut self, off: bool) {
        self.reasoning_off = off;
    }
    fn spent_microusd(&self) -> u64 {
        self.spent_microusd
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reported_cost_is_read_and_rounded_up() {
        let f = LiveHttpModelPort::parse_cost_microusd;
        assert_eq!(f("{\"usage\":{\"cost\":0.0001234,\"x\":1}}"), Some(124));
        assert_eq!(f("{\"usage\":{\"cost\":1.5e-05}}"), Some(15));
        assert_eq!(f("{\"usage\":{\"cost\":null}}"), None);
        assert_eq!(f("{\"usage\":{\"cost_details\":{}}}"), None);
    }

    #[test]
    fn temperature_reaches_the_request() {
        let mut meta = paid_meta("http://unused".into());
        let body = LiveHttpModelPort::build_request_body(&meta, "p", 1000, true);
        assert!(body.contains("\"temperature\":1.000") && !body.contains("reasoning") && !body.contains("max_price"));
        meta.provider = "openrouter".into();
        let body = LiveHttpModelPort::build_request_body(&meta, "p", 0, false);
        assert!(!body.contains("reasoning"));
        assert!(LiveHttpModelPort::build_request_body(&meta, "p", 0, true).contains("\"reasoning\":{\"effort\":\"none\"}"));
        assert!(body.contains("\"temperature\":0.000"));
        assert!(body.ends_with("\"provider\":{\"max_price\":{\"prompt\":0.500,\"completion\":2.000,\"request\":0}}}"));
    }

    fn paid_meta(endpoint: String) -> ModelMeta {
        ModelMeta {
            slug: "m".into(),
            endpoint,
            provider: "local".into(),
            cost_class: CostClass::Metered,
            max_output_tokens: 16,
        }
    }

    fn paid_port(endpoint: String, max_microusd: u64) -> LiveHttpModelPort {
        LiveHttpModelPort {
            meta_by_key: BTreeMap::from([("local:paid".to_string(), paid_meta(endpoint))]),
            keys_by_provider: BTreeMap::new(),
            allow_paid: true,
            max_microusd,
            spent_microusd: 0,
            timeout_secs: 5,
            temperature_milli: 0,
            reasoning_off: false,
            save_partial: false,
        }
    }

    /// A one-shot local server stands in for a paid provider.
    fn serve_once(status: &'static str, body: &'static str) -> (String, std::thread::JoinHandle<()>) {
        use std::io::Read;
        let server = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = server.local_addr().unwrap();
        let handle = std::thread::spawn(move || {
            let (mut c, _) = server.accept().unwrap();
            let mut seen = Vec::new();
            let mut buf = [0u8; 4096];
            while !String::from_utf8_lossy(&seen).contains("max_tokens") {
                let n = c.read(&mut buf).unwrap();
                seen.extend_from_slice(&buf[..n]);
            }
            write!(c, "HTTP/1.1 {status}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}", body.len()).unwrap();
        });
        (format!("http://{addr}/v1/chat/completions"), handle)
    }

    const WITH_COST: &str = "{\"choices\":[{\"message\":{\"content\":\"hi\"},\"finish_reason\":\"stop\"}],\"usage\":{\"total_tokens\":7,\"cost\":0.0002}}";
    const NO_COST: &str = "{\"choices\":[{\"message\":{\"content\":\"hi\"},\"finish_reason\":\"stop\"}],\"usage\":{\"total_tokens\":7}}";

    #[test]
    fn a_call_is_refused_when_its_worst_case_does_not_fit() {
        let seat = Seat::new("spend_test", "local:paid");
        let worst = LiveHttpModelPort::worst_case_microusd("hello", 16);
        assert_eq!(worst, 547); // (5 + 1024) * 0.5 + 16 * 2, rounded up
        // One micro-USD short: refused before the (dead) endpoint is contacted.
        let mut port = paid_port("http://127.0.0.1:1/".into(), worst - 1);
        assert_eq!(port.call(&seat, "hello").unwrap_err().kind, ProviderErrorKind::PaidRefused);
        assert_eq!(port.spent_microusd, 0);
        // The case from review: a little is left, but not enough for a call.
        let mut port = paid_port("http://127.0.0.1:1/".into(), 250_000);
        port.spent_microusd = 249_500;
        assert_eq!(port.call(&seat, "hello").unwrap_err().kind, ProviderErrorKind::PaidRefused);
        assert_eq!(port.spent_microusd, 249_500);
    }

    #[test]
    fn a_reservation_becomes_the_reported_cost_or_stands() {
        let seat = Seat::new("spend_test", "local:paid");
        let worst = LiveHttpModelPort::worst_case_microusd("hello", 16);
        for (status, body, spent) in [
            ("200 OK", WITH_COST, 200),
            ("200 OK", NO_COST, worst),
            ("402 Payment Required", "{}", 0),
            ("502 Bad Gateway", "{}", worst),
        ] {
            let (url, handle) = serve_once(status, body);
            let mut port = paid_port(url, worst);
            assert_eq!(port.call(&seat, "hello").is_ok(), status.starts_with("200"), "{status}");
            handle.join().unwrap();
            assert_eq!(port.spent_microusd, spent, "{status} {body}");
        }
        // Nothing listens here: the outcome is unknown, so the money stays reserved.
        let mut port = paid_port("http://127.0.0.1:1/".into(), worst);
        assert!(port.call(&seat, "hello").is_err());
        assert_eq!(port.spent_microusd, worst);
    }

    #[test]
    fn paid_model_refused_without_allow_paid_and_at_cap() {
        let mut meta = BTreeMap::new();
        meta.insert(
            "openrouter:paid-1".to_string(),
            ModelMeta {
                slug: "deepseek/deepseek-v4.1-flash-1214".to_string(),
                endpoint: "https://openrouter.ai/api/v1/chat/completions".to_string(),
                provider: "openrouter".to_string(),
                cost_class: CostClass::Metered,
                max_output_tokens: 32768,
            },
        );
        let mut port = LiveHttpModelPort {
            meta_by_key: meta.clone(),
            keys_by_provider: BTreeMap::new(),
            allow_paid: false,
            max_microusd: DEFAULT_MAX_MICROUSD,
            spent_microusd: 0,
            timeout_secs: 5,
            temperature_milli: 0,
            reasoning_off: false,
            save_partial: false,
        };
        let seat = Seat::new("koroviev", "openrouter:paid-1");
        let err = port.call(&seat, "hello").unwrap_err();
        assert_eq!(err.kind, ProviderErrorKind::PaidRefused);

        port.allow_paid = true;
        port.spent_microusd = DEFAULT_MAX_MICROUSD;
        let err2 = port.call(&seat, "hello").unwrap_err();
        assert_eq!(err2.kind, ProviderErrorKind::PaidRefused);
    }
}
