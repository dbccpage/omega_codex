//! Woland's Retinue: the 22 employees of the Omega Engine.
//!
//! These are Woland's people, not interchangeable persona prompts and not
//! generic LLM seats. Each employee has a stable identity, a purpose in the
//! house, and a character sketch that is the source material for who they
//! are (`omega_engine_woland/the_master_and_margarita/wolands_retinue/`).
//! A model assignment is configuration that will change over time; changing
//! the model under an employee does not change who the employee is, and the
//! actual provider/model used for every turn is recorded in the run's
//! conversation record so provenance never silently follows the config.
//!
//! Forge law (Jeremy, 2026-12-25):
//! - Hella receives every prompt before anyone else. She runs the initial
//!   Prompt Geometry and decides what the house works on and what it
//!   ignores.
//! - Begemot is the constructor. In the Forge he generates three similar
//!   candidate ideas.
//! - Koroviev is Begemot's opposition. He opposes the candidates in great
//!   detail and helps Begemot improve them.
//! - Woland is the adjudicator. He keeps the peace and decides when a
//!   result moves to the Master and the others for review (Lean, Python,
//!   etc.), when it goes back for revision, and when it stops.
//!
//! The remaining employees have their own purposes and join as roles are
//! wired in. Government/intelligence organs of the house exist in the
//! roster's wider architecture but are deliberately unhooked in the
//! current build; no employee here mints verification authority.
//! AuthorityEffect: None.

/// What an employee does in the house. Distinct from the model currently
/// assigned to them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EmployeeDuty {
    /// Hella: first intake, Prompt Geometry, work/ignore routing.
    Intake,
    /// Begemot: constructor of candidate ideas.
    Constructor,
    /// Koroviev: detailed opposition to the constructor.
    Opposition,
    /// Woland: adjudicator; keeps the peace, routes to review.
    Adjudicator,
    /// The Master: formal review (Lean/Python) after Woland routes to him.
    FormalReview,
    /// Everyone else: a named purpose, wired in as their scenes come online.
    House,
}

impl EmployeeDuty {
    pub fn as_str(self) -> &'static str {
        match self {
            EmployeeDuty::Intake => "intake_prompt_geometry",
            EmployeeDuty::Constructor => "constructor",
            EmployeeDuty::Opposition => "opposition",
            EmployeeDuty::Adjudicator => "adjudicator",
            EmployeeDuty::FormalReview => "formal_review",
            EmployeeDuty::House => "house",
        }
    }
}

/// One configured model route for an employee. `key` is the roster key
/// (`provider:id`) used for admission; `provider` + `slug` are what a
/// provider actually receives; `endpoint` is where it is sent. All three
/// are recorded per turn from the reply, never assumed from config alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModelRoute {
    pub key: &'static str,
    pub provider: &'static str,
    pub slug: &'static str,
    pub endpoint: &'static str,
}

/// Per-employee model assignment: a primary route and, where Jeremy has
/// named one, an explicit alternative. The alternative is used only when
/// the primary attempt fails at the provider boundary, and the turn record
/// names the route that actually answered. There is no silent substitution
/// and no fallback to an unlisted model.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModelAssignment {
    pub primary: ModelRoute,
    pub alternative: Option<ModelRoute>,
}

pub const OPENROUTER_ENDPOINT: &str = "https://openrouter.ai/api/v1/chat/completions";
/// Jeremy's local llama.cpp server base; the OpenAI-compatible chat path
/// hangs off it. Configurable in `roster.conf`; this is the default.
pub const LOCAL_LLAMA_ENDPOINT: &str = "http://127.0.0.1:9931/v1/chat/completions";

/// Default for every employee Jeremy did not name individually.
pub const DEFAULT_ROUTE: ModelRoute = ModelRoute {
    key: "openrouter:or-deepseek-v4.1",
    provider: "openrouter",
    slug: "deepseek/deepseek-v4.1-flash-1214",
    endpoint: OPENROUTER_ENDPOINT,
};

/// Begemot's primary: local llama.cpp. Alternative: OpenRouter Gemma free.
pub const BEGEMOT_ASSIGNMENT: ModelAssignment = ModelAssignment {
    primary: ModelRoute {
        key: "local:begemot-qwen3-4b-thinking",
        provider: "local",
        slug: "unsloth/Qwen3-4B-Thinking-2507-GGUF:Q4_K_M",
        endpoint: LOCAL_LLAMA_ENDPOINT,
    },
    alternative: Some(ModelRoute {
        key: "openrouter:or-gemma-4-26b-a4b-free",
        provider: "openrouter",
        slug: "google/gemma-4-26b-a4b-it:free",
        endpoint: OPENROUTER_ENDPOINT,
    }),
};

pub const KOROVIEV_ASSIGNMENT: ModelAssignment = ModelAssignment {
    primary: DEFAULT_ROUTE,
    alternative: None,
};

pub const WOLAND_ASSIGNMENT: ModelAssignment = ModelAssignment {
    primary: ModelRoute {
        key: "openrouter:or-mistral-5-nano",
        provider: "openrouter",
        slug: "mistralai/mistral-5-nano",
        endpoint: OPENROUTER_ENDPOINT,
    },
    alternative: None,
};

pub const DEFAULT_ASSIGNMENT: ModelAssignment = ModelAssignment {
    primary: DEFAULT_ROUTE,
    alternative: None,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Employee {
    pub id: &'static str,
    pub name: &'static str,
    pub duty: EmployeeDuty,
    /// The employee's purpose in the house, in the registry's own terms.
    pub purpose: &'static str,
    /// Character sketch: source material for who this person is.
    pub sketch: &'static str,
    pub assignment: ModelAssignment,
}

const fn house(
    id: &'static str,
    name: &'static str,
    purpose: &'static str,
    sketch: &'static str,
) -> Employee {
    Employee {
        id,
        name,
        duty: EmployeeDuty::House,
        purpose,
        sketch,
        assignment: DEFAULT_ASSIGNMENT,
    }
}

/// The full Omega Engine team: 22 people. Order is the persona registry's
/// order; Forge order is Hella -> Begemot -> Koroviev -> Woland -> Master.
pub const RETINUE: [Employee; 22] = [
    Employee {
        id: "woland",
        name: "Woland",
        duty: EmployeeDuty::Adjudicator,
        purpose: "Satan, proprietor of the house; adjudicator who keeps the peace between Begemot and Koroviev and decides when a result moves to the Master and the others for review, when it is revised, and when it stops",
        sketch: "wolands_retinue/woland.md",
        assignment: WOLAND_ASSIGNMENT,
    },
    Employee {
        id: "begemot",
        name: "Begemot",
        duty: EmployeeDuty::Constructor,
        purpose: "Constructor: generates three similar candidate ideas in the Forge, wild first, precision later",
        sketch: "wolands_retinue/begemot.md",
        assignment: BEGEMOT_ASSIGNMENT,
    },
    Employee {
        id: "koroviev",
        name: "Koroviev",
        duty: EmployeeDuty::Opposition,
        purpose: "Begemot's opposition: opposes each candidate in great detail and, by opposing, helps Begemot improve it",
        sketch: "wolands_retinue/koroviev.md",
        assignment: KOROVIEV_ASSIGNMENT,
    },
    Employee {
        id: "the_master",
        name: "The Master",
        duty: EmployeeDuty::FormalReview,
        purpose: "Formal review after Woland routes a result to him: Lean mechanization, Python sandbox, manuscript truth",
        sketch: "wolands_retinue/master.md",
        assignment: DEFAULT_ASSIGNMENT,
    },
    house(
        "margarita",
        "Margarita",
        "Queen of the Ball; courage carrier and unvarnished residual-honesty defender",
        "wolands_retinue/margarita.md",
    ),
    Employee {
        id: "hella",
        name: "Hella",
        duty: EmployeeDuty::Intake,
        purpose: "Receives every prompt before anyone else; runs the initial Prompt Geometry and decides what the house works on and what it ignores",
        sketch: "wolands_retinue/hella.md",
        assignment: DEFAULT_ASSIGNMENT,
    },
    house(
        "azazello",
        "Azazello",
        "Scope muscle; round-cap enforcer and crate-firewall assassin",
        "wolands_retinue/azazello.md",
    ),
    house(
        "abadonna",
        "Abadonna",
        "Angel of annihilation; terminal purge with evidence preservation",
        "wolands_retinue/abadonna.md",
    ),
    house(
        "natasha",
        "Natasha",
        "Anointed assistant; fast-path context transport and emergency escalation",
        "wolands_retinue/natasha.md",
    ),
    house(
        "ivan_bezdomny",
        "Ivan Bezdomny",
        "Converted poet and witness scribe; chronicler of run journals, scars, and antibody candidates",
        "wolands_retinue/bezdomny.md",
    ),
    house(
        "annushka",
        "Annushka",
        "Environmental mutation and unmodelled-friction injector",
        "wolands_retinue/annushka.md",
    ),
    house(
        "georges_bengalsky",
        "Georges Bengalsky",
        "Master of ceremonies; anti-hype claim-hygiene target",
        "wolands_retinue/bengalsky.md",
    ),
    house(
        "jeremy",
        "Jeremy",
        "The Yankee physicist; ground-reality anchor and bullshit-intolerant generative solver",
        "wolands_retinue/jeremy.md",
    ),
    house(
        "liudmila",
        "Liudmila",
        "Practical crisis-resolution matriarch; incident triage and operational calm",
        "wolands_retinue/liudmila.md",
    ),
    house(
        "polina",
        "Polina",
        "Southern wit; overconfidence puncturer and ultimate gauge-breaker",
        "wolands_retinue/polina.md",
    ),
    house(
        "yaroslava",
        "Yaroslava",
        "Methodical precision; punctual discipline and structured execution",
        "wolands_retinue/yaroslava.md",
    ),
    house(
        "dr_stravinsky",
        "Dr. Alexander Nikolaevich Stravinsky",
        "Epistemic sanatorium director; hallucination quarantine without erasure",
        "wolands_retinue/stravinsky.md",
    ),
    house(
        "levy_matvei",
        "Levy Matvei",
        "Record keeper; transcript fidelity, citation exactness, unbroken custody",
        "wolands_retinue/levy_matvei.md",
    ),
    house(
        "aphranius",
        "Aphranius",
        "Covert execution verifier; completion receipts without false green",
        "wolands_retinue/aphranius.md",
    ),
    house(
        "yeshua_ha_nozri",
        "Yeshua Ha-Nozri",
        "Wanderer from Gamala; finite truth repair and radical invariance",
        "wolands_retinue/yeshua.md",
    ),
    house(
        "pontius_pilate",
        "Pontius Pilate",
        "Fifth Procurator of Judea; governance cowardice and hand-washing auditor",
        "wolands_retinue/pontius_pilate.md",
    ),
    house(
        "mark_ratslayer",
        "Centurion Mark Ratslayer",
        "Brute hardware constraint; enforces physical ceilings",
        "wolands_retinue/mark_ratslayer.md",
    ),
];

pub fn employee(id: &str) -> Option<&'static Employee> {
    RETINUE.iter().find(|e| e.id == id)
}

/// The Forge cast in speaking order. Hella first, always.
pub const FORGE_ORDER: [&str; 4] = ["hella", "begemot", "koroviev", "woland"];

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn retinue_is_twenty_two_unique_employees() {
        assert_eq!(RETINUE.len(), 22);
        let ids: BTreeSet<&str> = RETINUE.iter().map(|e| e.id).collect();
        assert_eq!(ids.len(), 22);
        for e in &RETINUE {
            assert!(!e.name.is_empty() && !e.purpose.is_empty() && !e.sketch.is_empty());
        }
    }

    #[test]
    fn forge_duties_are_the_named_people() {
        assert_eq!(employee("hella").unwrap().duty, EmployeeDuty::Intake);
        assert_eq!(employee("begemot").unwrap().duty, EmployeeDuty::Constructor);
        assert_eq!(employee("koroviev").unwrap().duty, EmployeeDuty::Opposition);
        assert_eq!(employee("woland").unwrap().duty, EmployeeDuty::Adjudicator);
        assert_eq!(FORGE_ORDER[0], "hella");
    }

    #[test]
    fn jeremy_model_assignments_are_the_defaults() {
        let b = employee("begemot").unwrap().assignment;
        assert_eq!(b.primary.provider, "local");
        assert_eq!(b.primary.slug, "unsloth/Qwen3-4B-Thinking-2507-GGUF:Q4_K_M");
        assert_eq!(
            b.alternative.unwrap().slug,
            "google/gemma-4-26b-a4b-it:free"
        );
        assert_eq!(
            employee("koroviev").unwrap().assignment.primary.slug,
            "deepseek/deepseek-v4.1-flash-1214"
        );
        assert_eq!(
            employee("woland").unwrap().assignment.primary.slug,
            "mistralai/mistral-5-nano"
        );
        // Everyone Jeremy did not name, Hella included: DeepSeek flash.
        for e in &RETINUE {
            if !matches!(e.id, "begemot" | "woland") {
                assert_eq!(e.assignment.primary.slug, DEFAULT_ROUTE.slug, "{}", e.id);
            }
        }
    }
}
