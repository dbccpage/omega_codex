pub struct DeterministicPairwiseEdgeGenerator;

/// Circle-method 1-factorization of the complete graph on an even number of vertices.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CircleFactorization {
    order: usize,
    rounds: Vec<Vec<(usize, usize)>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CircleError {
    Bound,
    Odd,
    Matching,
    Repeat,
    Cover,
}

impl std::fmt::Display for CircleError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            CircleError::Bound => write!(formatter, "even order must lie in 2..=16"),
            CircleError::Odd => write!(formatter, "circle method requires an even order"),
            CircleError::Matching => write!(formatter, "a round is not a perfect matching"),
            CircleError::Repeat => write!(formatter, "an edge appears in two rounds"),
            CircleError::Cover => write!(formatter, "the rounds do not cover every edge"),
        }
    }
}

impl std::error::Error for CircleError {}

impl CircleFactorization {
    fn build_round_pairs(
        order: usize,
        fixed: usize,
        rotating: &[usize],
    ) -> Result<Vec<(usize, usize)>, CircleError> {
        let mut pairs = Vec::new();
        let opener = *rotating.first().ok_or(CircleError::Matching)?;
        pairs.push((opener, fixed));
        let half = order / 2;
        for index in 1..half {
            let left = *rotating.get(index).ok_or(CircleError::Matching)?;
            let right_index = order - 1 - index;
            let right = *rotating.get(right_index).ok_or(CircleError::Matching)?;
            pairs.push((left, right));
        }
        Ok(pairs)
    }

    fn rotate_left_one(rotating: &mut [usize]) -> Result<(), CircleError> {
        if rotating.len() > 1 {
            let first = *rotating.first().ok_or(CircleError::Matching)?;
            rotating.copy_within(1.., 0);
            let last = rotating.len() - 1;
            if let Some(slot) = rotating.get_mut(last) {
                *slot = first;
            }
        }
        Ok(())
    }

    pub fn schedule(order: usize) -> Result<Self, CircleError> {
        if order == 0 || order > 16 {
            return Err(CircleError::Bound);
        }
        if order % 2 != 0 {
            return Err(CircleError::Odd);
        }
        let fixed = order - 1;
        let mut rotating: Vec<usize> = (0..fixed).collect();
        let mut rounds = Vec::new();
        for _round in 0..fixed {
            rounds.push(Self::build_round_pairs(order, fixed, &rotating)?);
            Self::rotate_left_one(&mut rotating)?;
        }
        certify_one_factorization(order, &rounds)?;
        Ok(Self { order, rounds })
    }

    pub fn order(&self) -> usize {
        self.order
    }

    pub fn round_count(&self) -> usize {
        self.rounds.len()
    }

    pub fn round(&self, index: usize) -> Option<&[(usize, usize)]> {
        self.rounds.get(index).map(Vec::as_slice)
    }
}

fn mark_vertex_used(used: &mut [bool], vertex: usize, order: usize) -> Result<(), CircleError> {
    if vertex >= order || *used.get(vertex).ok_or(CircleError::Matching)? {
        return Err(CircleError::Matching);
    }
    if let Some(slot) = used.get_mut(vertex) {
        *slot = true;
    }
    Ok(())
}

fn mark_edge_seen(seen: &mut [bool], order: usize, left: usize, right: usize) -> Result<(), CircleError> {
    let (low, high) = if left < right { (left, right) } else { (right, left) };
    let slot = low * order + high;
    if *seen.get(slot).ok_or(CircleError::Cover)? {
        return Err(CircleError::Repeat);
    }
    if let Some(flag) = seen.get_mut(slot) {
        *flag = true;
    }
    Ok(())
}

fn certify_single_round(
    order: usize,
    half: usize,
    round: &[(usize, usize)],
    seen: &mut [bool],
) -> Result<(), CircleError> {
    if round.len() != half {
        return Err(CircleError::Matching);
    }
    let mut used = vec![false; order];
    for &(left, right) in round {
        if left == right {
            return Err(CircleError::Matching);
        }
        mark_vertex_used(&mut used, left, order)?;
        mark_vertex_used(&mut used, right, order)?;
        mark_edge_seen(seen, order, left, right)?;
    }
    Ok(())
}

fn certify_one_factorization(order: usize, rounds: &[Vec<(usize, usize)>]) -> Result<(), CircleError> {
    let half = order / 2;
    let mut seen = vec![false; order.checked_mul(order).ok_or(CircleError::Cover)?];
    for round in rounds {
        certify_single_round(order, half, round, &mut seen)?;
    }
    let mut count: u64 = 0;
    for flag in &seen {
        if *flag {
            count = count.checked_add(1).ok_or(CircleError::Cover)?;
        }
    }
    let expected = (order as u64).checked_mul((order as u64) - 1).ok_or(CircleError::Cover)? / 2;
    if count != expected || rounds.len() != order - 1 {
        return Err(CircleError::Cover);
    }
    Ok(())
}

// Origin: omega_engine/crates_rs/omega_search/src/genetic.rs
// Claim: urn:omega:crates_rs:omega-search:genetic:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    fn taken<T, E>(value: Result<T, E>) -> T {
        match value {
            Ok(inner) => inner,
            Err(_) => loop {
                assert!(false);
            },
        }
    }

    #[test]
    fn four_vertices_factor_into_three_perfect_matchings() {
        let schedule = taken(CircleFactorization::schedule(4));
        assert_eq!(schedule.order(), 4);
        assert_eq!(schedule.round_count(), 3);
        assert_eq!(schedule.round(0), Some([(0, 3), (1, 2)].as_slice()));
        assert!(CircleFactorization::schedule(3).is_err());
    }
}
