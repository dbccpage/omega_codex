//! Compressed UROS ascent tower. Part of this crate, beside the white barn.
//!
//! The originals stay at `_ow/uros_ascent_tower/ascent_tower/registry.md`
//! and `registry.json`. These files do not replace them. Status words are labels.

pub const SOURCE: &str = include_str!("source.yaml");
pub const LEVELS: &str = include_str!("levels.yaml");
pub const LAYERS: &str = include_str!("layers.yaml");
pub const RANGES: &str = include_str!("ranges.yaml");
pub const MACHINE: &str = include_str!("machine.yaml");
pub const DISAGREEMENTS: &str = include_str!("disagreements.yaml");

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_index_is_in_this_crate_and_does_not_replace_the_originals() {
        assert!(SOURCE.contains("these_yaml_files_do_not_replace_the_originals: true"));
        assert!(SOURCE.contains("written_under: src/omega_engine_v0/src/uros_tower"));
        assert!(LEVELS.contains("these_are_prose_levels_not_meta_layers: true"));
        assert!(LAYERS.contains("these_are_meta_layers_not_prose_tier_numbers: true"));
        assert!(RANGES.contains("do_not_invent_kernel_names: true"));
        assert!(MACHINE.contains("resolved_array_length_is_not_a_level_height: true"));
        assert!(DISAGREEMENTS.contains("must_not_be_copied_back_onto_machine_rows: true"));
    }
}
