//! A caller-declared template reference on a fresh v001-format mine.
#![forbid(unsafe_code)]

use serde_json::{json, Value};
use woland_v001::validate::{exact, object, req_str};

const REVISION: &str = "9bd9ef0881e2b54fc9e1cd63a1c93159479fa78e";
const ROOT: &str = "omega_engine_pfp/infrastructure/yaml";
// (public id, path relative to ROOT, upstream Git blob id)
const TEMPLATES: &[(&str, &str, &str)] = &[
    (
        "omega.pfp.finite-qm.prompt-template.v2",
        "prompts/finite_qm/prompt_template.yaml",
        "5396ed91b11201170093b6c7bd5759aefaa3b590",
    ),
    (
        "operad_categorical",
        "prompts/templates/template_operad_categorical.yaml",
        "1c9de1e14492b5c7900922455a5b027fca64615d",
    ),
    (
        "operad_compressed",
        "prompts/templates/template_operad_compressed.yaml",
        "00a996b225cbb41515d0fbee959a33b2adc91313",
    ),
    (
        "p_star_family",
        "prompts/templates/template_p_star_family.yaml",
        "92066952074cec04c0e6b738771e0f5b42b62a70",
    ),
    (
        "p_subprompt_family",
        "prompts/templates/template_p_subprompt_family.yaml",
        "dcb0b667f612a35d3bc94a0cacddd89df8027ff6",
    ),
    (
        "pfp_r0001",
        "prompts/templates/template_pfp_r0001.yaml",
        "6f1796a986bc894039bad56c5369ab8c5a65ce50",
    ),
    (
        "pfp_t0001",
        "prompts/templates/template_pfp_t0001.yaml",
        "3243e7bd94c6372d95b1985b6aab5eddf17f4875",
    ),
    (
        "pfp_t0002",
        "prompts/templates/template_pfp_t0002.yaml",
        "6c17a9b5c9b06cfd2a7bebd2f6fd456c680a9943",
    ),
    (
        "pfp_t0003",
        "prompts/templates/template_pfp_t0003.yaml",
        "a53231640e2b0c56ba1323e295c078545073a154",
    ),
    (
        "role_registry",
        "prompts/templates/template_role_registry.yaml",
        "a8ce37c837ef8e81f35e70351067e21a66a40b48",
    ),
    (
        "single_slot",
        "prompts/templates/template_single_slot.yaml",
        "d4458694f12cc3cb419b6f64b0e2f09b1b194319",
    ),
    (
        "standard_base",
        "prompts/templates/template_standard_base.yaml",
        "f90cb2f95c8e58031339d25588ec2d0afbb8c2cf",
    ),
    (
        "typed_contract",
        "prompts/templates/template_typed_contract.yaml",
        "bbc772baaf9111b89ad755d84bdeaf04341a291d",
    ),
];

pub fn dispatch(cmd: &str, body: &Value) -> Result<Value, String> {
    if cmd != "mine-operads" {
        return Err(format!("unknown command: {cmd}"));
    }
    let map = object(body)?;
    exact(map, &["traces", "prompt_template_id"])?;
    let id = req_str(map, "prompt_template_id")?;
    let &(_, path, blob) = TEMPLATES
        .iter()
        .find(|entry| entry.0 == id)
        .ok_or_else(|| "unknown prompt_template_id".to_string())?;

    let mut mined = woland_v001::mine::mine_operads(&json!({"traces": map["traces"]}))?;
    let operads = mined
        .get_mut("operads")
        .filter(|rows| rows.is_array())
        .ok_or_else(|| "miner returned no operads array".to_string())?
        .take();
    Ok(success(json!({
        "prompt_template_id": id,
        "source": {"repository": "dbccpage/anomalon", "revision": REVISION,
                   "path": format!("{ROOT}/{path}"), "blob": blob},
        "operads": operads
    })))
}

fn success(row: Value) -> Value {
    json!({
        "ok": true, "row": row, "authority_effect": "None", "authorized_by": null,
        "historical_rows_updated": false, "socket_opened": false, "env_read": false,
        "prompt_template_loaded": false, "model_called": false,
        "cross_version_mining_equivalence": false, "next_w_1": "OPEN"
    })
}

#[cfg(test)]
mod tests;
