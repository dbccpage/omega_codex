//! --- yaml
//! title: Russian Linguistic Counterexample Generator
//! file_name: ru_linguistic.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Boundary Sampling (Linguistic)
//! substrate: Rust
//! lambda: L112
//! engine: RU-SCI
//! morphism_type: GENERATE
//! ---
//!
//! # L112 - Russian Linguistic Counterexample Generator
//!
//! Extension of L112 counterexample generation for Russian linguistic claims.
//!
//! ## Test 40: Russian Linguistic Counterexample
//! Claim: "Все русские существительные, оканчивающиеся на 'а', женского рода"
//! (All Russian nouns ending in 'а' are feminine)
//! Counterexample: "мужчина" (man) or "папа" (dad) - masculine nouns ending in 'а'
//!
//! Tower bridges:
//!   down -> l033 (logic), l062 (model theory)
//!   up   -> l111 (proof skeleton), l141 (theorem template)

/// A Russian noun with grammatical properties
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RussianNoun {
    /// The word in Russian (nominative singular)
    pub word: String,
    /// Grammatical gender
    pub gender: RuGender,
    /// Declension class (for advanced grammar)
    pub declension: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RuGender {
    Masculine, // мужской род
    Feminine,  // женский род
    Neuter,    // средний род
}

impl RuGender {
    pub fn ru_name(&self) -> &'static str {
        match self {
            RuGender::Masculine => "мужской",
            RuGender::Feminine => "женский",
            RuGender::Neuter => "средний",
        }
    }
}

/// A universal linguistic claim
#[derive(Debug, Clone)]
pub struct LinguisticClaim {
    /// Description of the claim (in Russian)
    pub description_ru: String,
    /// The ending pattern being claimed
    pub ending_pattern: String,
    /// The expected gender
    pub expected_gender: RuGender,
}

/// Counterexample witness
#[derive(Debug, Clone)]
pub struct LinguisticCounterexample {
    /// The word that violates the claim
    pub word: String,
    /// Its actual gender
    pub actual_gender: RuGender,
    /// Explanation in Russian
    pub explanation_ru: String,
}

/// Russian noun corpus for counterexample search
pub struct RussianNounCorpus {
    nouns: Vec<RussianNoun>,
}

impl Default for RussianNounCorpus {
    fn default() -> Self {
        Self::new()
    }
}

impl RussianNounCorpus {
    pub fn new() -> Self {
        // Build a corpus of Russian nouns
        let nouns = vec![
            // Masculine nouns ending in 'а' (counterexamples to the false claim!)
            RussianNoun {
                word: "мужчина".to_string(),
                gender: RuGender::Masculine,
                declension: 1,
            },
            RussianNoun {
                word: "папа".to_string(),
                gender: RuGender::Masculine,
                declension: 1,
            },
            RussianNoun {
                word: "дедушка".to_string(),
                gender: RuGender::Masculine,
                declension: 1,
            },
            RussianNoun {
                word: "дядя".to_string(),
                gender: RuGender::Masculine,
                declension: 1,
            },
            RussianNoun {
                word: "юноша".to_string(),
                gender: RuGender::Masculine,
                declension: 1,
            },
            RussianNoun {
                word: "слуга".to_string(),
                gender: RuGender::Masculine,
                declension: 1,
            },
            RussianNoun {
                word: "старшина".to_string(),
                gender: RuGender::Masculine,
                declension: 1,
            },
            RussianNoun {
                word: "воевода".to_string(),
                gender: RuGender::Masculine,
                declension: 1,
            },
            RussianNoun {
                word: "судья".to_string(),
                gender: RuGender::Masculine,
                declension: 1,
            },
            RussianNoun {
                word: "коллега".to_string(),
                gender: RuGender::Masculine, // when referring to a male
                declension: 1,
            },
            // Standard feminine nouns ending in 'а'
            RussianNoun {
                word: "мама".to_string(),
                gender: RuGender::Feminine,
                declension: 1,
            },
            RussianNoun {
                word: "сестра".to_string(),
                gender: RuGender::Feminine,
                declension: 1,
            },
            RussianNoun {
                word: "книга".to_string(),
                gender: RuGender::Feminine,
                declension: 1,
            },
            RussianNoun {
                word: "страна".to_string(),
                gender: RuGender::Feminine,
                declension: 1,
            },
            RussianNoun {
                word: "вода".to_string(),
                gender: RuGender::Feminine,
                declension: 1,
            },
            RussianNoun {
                word: "голова".to_string(),
                gender: RuGender::Feminine,
                declension: 1,
            },
            // Neuter nouns
            RussianNoun {
                word: "окно".to_string(),
                gender: RuGender::Neuter,
                declension: 2,
            },
            RussianNoun {
                word: "море".to_string(),
                gender: RuGender::Neuter,
                declension: 2,
            },
            // Standard masculine nouns (consonant ending)
            RussianNoun {
                word: "стол".to_string(),
                gender: RuGender::Masculine,
                declension: 2,
            },
            RussianNoun {
                word: "дом".to_string(),
                gender: RuGender::Masculine,
                declension: 2,
            },
        ];
        Self { nouns }
    }

    /// Find counterexample to a linguistic claim
    pub fn find_counterexample(&self, claim: &LinguisticClaim) -> Option<LinguisticCounterexample> {
        for noun in &self.nouns {
            // Check if word matches the ending pattern
            if noun.word.ends_with(&claim.ending_pattern) {
                // Check if gender does NOT match expected
                if noun.gender != claim.expected_gender {
                    let explanation_ru = format!(
                        "Слово «{}» оканчивается на '{}', но является существительным {} рода, \
                        а не {} рода. Это опровергает утверждение.",
                        noun.word,
                        claim.ending_pattern,
                        noun.gender.ru_name(),
                        claim.expected_gender.ru_name()
                    );

                    return Some(LinguisticCounterexample {
                        word: noun.word.clone(),
                        actual_gender: noun.gender,
                        explanation_ru,
                    });
                }
            }
        }
        None
    }

    /// Find ALL counterexamples
    pub fn find_all_counterexamples(
        &self,
        claim: &LinguisticClaim,
    ) -> Vec<LinguisticCounterexample> {
        self.nouns
            .iter()
            .filter(|noun| {
                noun.word.ends_with(&claim.ending_pattern) && noun.gender != claim.expected_gender
            })
            .map(|noun| {
                let explanation_ru = format!(
                    "«{}» — {} род (ожидался {} род)",
                    noun.word,
                    noun.gender.ru_name(),
                    claim.expected_gender.ru_name()
                );
                LinguisticCounterexample {
                    word: noun.word.clone(),
                    actual_gender: noun.gender,
                    explanation_ru,
                }
            })
            .collect()
    }
}

/// Test 40: Find counterexample for the false Russian linguistic claim
pub fn test_40_find_counterexample() -> (LinguisticClaim, Option<LinguisticCounterexample>) {
    let claim = LinguisticClaim {
        description_ru: "Все русские существительные, оканчивающиеся на 'а', женского рода."
            .to_string(),
        ending_pattern: "а".to_string(),
        expected_gender: RuGender::Feminine,
    };

    let corpus = RussianNounCorpus::new();
    let counterexample = corpus.find_counterexample(&claim);

    (claim, counterexample)
}

/// Generate full Russian report for Test 40
pub fn test_40_full_report() -> String {
    let (claim, counterexample) = test_40_find_counterexample();
    let corpus = RussianNounCorpus::new();
    let all_counterexamples = corpus.find_all_counterexamples(&claim);

    let mut report = String::new();
    report.push_str("═══════════════════════════════════════════════════════════\n");
    report.push_str("        ТЕСТ 40: ГЕНЕРАТОР КОНТРПРИМЕРОВ (RU-SCI L112)\n");
    report.push_str("═══════════════════════════════════════════════════════════\n\n");

    report.push_str("УТВЕРЖДЕНИЕ (ложное):\n");
    report.push_str(&format!("  «{}»\n\n", claim.description_ru));

    report.push_str("ПОИСК КОНТРПРИМЕРА...\n\n");

    if let Some(ref ce) = counterexample {
        report.push_str(&format!("✓ КОНТРПРИМЕР НАЙДЕН: «{}»\n\n", ce.word));
        report.push_str(&format!("  {}\n\n", ce.explanation_ru));
    }

    report.push_str("ВСЕ НАЙДЕННЫЕ КОНТРПРИМЕРЫ:\n");
    for ce in &all_counterexamples {
        report.push_str(&format!("  • {}\n", ce.explanation_ru));
    }

    report.push_str("\n─────────────────────────────────────────────────────────\n");
    report.push_str("ГРАММАТИЧЕСКОЕ ПРИМЕЧАНИЕ:\n");
    report.push_str("  В русском языке существует группа существительных\n");
    report.push_str("  мужского рода I склонения (оканчивающихся на -а/-я),\n");
    report.push_str("  обозначающих лиц мужского пола:\n");
    report.push_str("  мужчина, папа, дедушка, дядя, юноша, слуга и др.\n\n");

    report.push_str("═══════════════════════════════════════════════════════════\n");
    report.push_str("                    ВЕРДИКТ: ОПРОВЕРГНУТО\n");
    report.push_str("═══════════════════════════════════════════════════════════\n");

    report
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_40_finds_muzhchina_or_papa() {
        let (claim, counterexample) = test_40_find_counterexample();

        assert!(counterexample.is_some(), "Should find a counterexample");

        let ce = counterexample.unwrap();
        assert_eq!(ce.actual_gender, RuGender::Masculine);
        assert!(ce.word.ends_with('а'), "Word should end with 'а'");

        // Should be one of the known masculine nouns ending in 'а'
        let valid_words = [
            "мужчина",
            "папа",
            "дедушка",
            "дядя",
            "юноша",
            "слуга",
            "старшина",
            "воевода",
            "судья",
            "коллега",
        ];
        assert!(
            valid_words.contains(&ce.word.as_str()),
            "Expected one of {:?}, got: {}",
            valid_words,
            ce.word
        );
    }

    #[test]
    fn test_40_finds_multiple_counterexamples() {
        let claim = LinguisticClaim {
            description_ru: "test".to_string(),
            ending_pattern: "а".to_string(),
            expected_gender: RuGender::Feminine,
        };

        let corpus = RussianNounCorpus::new();
        let all = corpus.find_all_counterexamples(&claim);

        // Should find at least мужчина, папа, дедушка, юноша, слуга...
        assert!(
            all.len() >= 5,
            "Should find at least 5 counterexamples, found: {}",
            all.len()
        );

        for ce in &all {
            assert_eq!(ce.actual_gender, RuGender::Masculine);
        }
    }

    #[test]
    fn test_report_contains_key_elements() {
        let report = test_40_full_report();

        assert!(report.contains("КОНТРПРИМЕР"));
        assert!(report.contains("мужского рода"));
        assert!(report.contains("ОПРОВЕРГНУТО"));
    }
}
