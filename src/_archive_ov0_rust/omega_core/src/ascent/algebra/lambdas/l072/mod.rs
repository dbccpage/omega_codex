pub mod infinity_groupoid;
pub mod kan_extension;

pub use infinity_groupoid::{is_loop_space, PathSpace, SimplicialSet};
pub use kan_extension::{
    build_morphology_3simplex, build_morphology_kan_complex, test_49_kan_extension_slavic, Horn,
    HornFillingResult, KanComplex, KanExtensionResult, Simplex,
};
