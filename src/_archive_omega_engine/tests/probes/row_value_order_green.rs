#[derive(Clone, Debug)]
pub enum RowValue {
    Int(i64),
    Float(f64),
    Text(String),
}

impl PartialEq for RowValue {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (RowValue::Int(a), RowValue::Int(b)) => a == b,
            (RowValue::Float(a), RowValue::Float(b)) => a.to_bits() == b.to_bits(),
            (RowValue::Text(a), RowValue::Text(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for RowValue {}

impl std::hash::Hash for RowValue {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match self {
            RowValue::Int(i) => {
                0u8.hash(state);
                i.hash(state);
            }
            RowValue::Float(f) => {
                1u8.hash(state);
                f.to_bits().hash(state);
            }
            RowValue::Text(s) => {
                2u8.hash(state);
                s.hash(state);
            }
        }
    }
}

impl PartialOrd for RowValue {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for RowValue {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match (self, other) {
            (RowValue::Int(a), RowValue::Int(b)) => a.cmp(b),
            (RowValue::Float(a), RowValue::Float(b)) => a.total_cmp(b),
            (RowValue::Text(a), RowValue::Text(b)) => a.cmp(b),
            (RowValue::Int(_), RowValue::Float(_) | RowValue::Text(_)) => std::cmp::Ordering::Less,
            (RowValue::Float(_) | RowValue::Text(_), RowValue::Int(_)) => {
                std::cmp::Ordering::Greater
            }
            (RowValue::Float(_), RowValue::Text(_)) => std::cmp::Ordering::Less,
            (RowValue::Text(_), RowValue::Float(_)) => std::cmp::Ordering::Greater,
        }
    }
}

#[cfg(test)]
mod row_value_order_tests {
    use super::RowValue;
    use std::collections::{BTreeSet, HashSet};
    use std::hash::{DefaultHasher, Hash, Hasher};

    fn hash(value: &RowValue) -> u64 {
        let mut state = DefaultHasher::new();
        value.hash(&mut state);
        state.finish()
    }

    #[test]
    fn typed_row_values_do_not_collapse_in_ordered_sets() {
        let values = [
            RowValue::Int(1),
            RowValue::Float(1.0),
            RowValue::Text("1".to_string()),
            RowValue::Text("x".to_string()),
        ];
        let mut ordered = BTreeSet::new();
        let mut hashed = HashSet::new();
        for value in &values {
            ordered.insert(value.clone());
            hashed.insert(value.clone());
        }
        assert_eq!(ordered.len(), values.len());
        assert_ne!(values[0].cmp(&values[1]), std::cmp::Ordering::Equal);
        assert_ne!(values[0].cmp(&values[2]), std::cmp::Ordering::Equal);
        assert_eq!(hashed.len(), values.len());
        assert_eq!(ordered.into_iter().collect::<Vec<_>>(), values);
    }

    #[test]
    fn float_row_identity_is_reflexive_and_preserves_bits() {
        let nan = RowValue::Float(f64::from_bits(0x7ff8_0000_0000_0001));
        let other_nan = RowValue::Float(f64::from_bits(0x7ff8_0000_0000_0002));
        assert_eq!(nan, nan.clone());
        assert_eq!(hash(&nan), hash(&nan.clone()));
        assert_ne!(nan, other_nan);
        assert_ne!(RowValue::Float(-0.0), RowValue::Float(0.0));
        let set: BTreeSet<_> = [
            nan.clone(),
            nan,
            other_nan,
            RowValue::Float(-0.0),
            RowValue::Float(0.0),
        ]
        .into_iter()
        .collect();
        assert_eq!(set.len(), 4);
    }

    #[test]
    fn row_value_eq_hash_and_order_agree_on_boundary_values() {
        let values = [
            RowValue::Int(i64::MIN),
            RowValue::Int(1),
            RowValue::Int(i64::MAX),
            RowValue::Float(f64::NEG_INFINITY),
            RowValue::Float(-0.0),
            RowValue::Float(0.0),
            RowValue::Float(1.0),
            RowValue::Float(f64::INFINITY),
            RowValue::Float(f64::from_bits(0xfff8_0000_0000_0001)),
            RowValue::Float(f64::from_bits(0x7ff8_0000_0000_0001)),
            RowValue::Float(f64::from_bits(0x7ff8_0000_0000_0002)),
            RowValue::Text(String::new()),
            RowValue::Text("1".to_string()),
        ];
        for left in &values {
            assert_eq!(left, &left.clone());
            for right in &values {
                assert_eq!(left.cmp(right).is_eq(), left == right);
                assert_eq!(left.partial_cmp(right), Some(left.cmp(right)));
                assert_eq!(left.cmp(right), right.cmp(left).reverse());
                if left == right {
                    assert_eq!(hash(left), hash(right));
                }
                for third in &values {
                    if left <= right && right <= third {
                        assert!(left <= third);
                    }
                }
            }
        }
    }
}
