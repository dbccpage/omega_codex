//! OWE-4451. Vertices of the labelled binary-input, binary-output no-signalling polytope.
use num_rational::Rational64;
use std::collections::BTreeSet;

type Point = [Rational64; 8];
// Each row represents row[8] + sum(row[i] * point[i]).
type Affine = [i64; 9];

fn probability_rows() -> Vec<Affine> {
    let mut rows = Vec::new();
    for x in 0..2 {
        for y in 0..2 {
            let joint = 4 + 2 * x + y;
            for (a, b, c, constant) in [(0, 0, 1, 0), (1, 0, -1, 0),
                                        (0, 1, -1, 0), (-1, -1, 1, 1)] {
                let mut row = [0; 9];
                row[x] = a;
                row[2 + y] = b;
                row[joint] = c;
                row[8] = constant;
                rows.push(row);
            }
        }
    }
    rows
}

fn intersection(active: &[Affine]) -> Option<Point> {
    let mut matrix: Vec<_> = active.iter()
        .map(|row| row.map(Rational64::from_integer))
        .collect();
    for column in 0..8 {
        let pivot = (column..8).find(|&i| *matrix[i][column].numer() != 0)?;
        matrix.swap(column, pivot);
        let divisor = matrix[column][column];
        let pivot_row = matrix[column].map(|entry| entry / divisor);
        for (i, row) in matrix.iter_mut().enumerate() {
            if i == column {
                *row = pivot_row;
            } else {
                let multiplier = row[column];
                if *multiplier.numer() != 0 {
                    for j in column..9 {
                        row[j] -= multiplier * pivot_row[j];
                    }
                }
            }
        }
    }
    Some(std::array::from_fn(|i| -matrix[i][8]))
}

fn feasible(point: &Point, rows: &[Affine]) -> bool {
    rows.iter().all(|row| {
        let probability = point.iter().zip(row.iter()).fold(
            Rational64::from_integer(row[8]),
            |value, (&coordinate, &coefficient)| value + coordinate * coefficient,
        );
        *probability.numer() >= 0
    })
}

fn model_vertices() -> BTreeSet<Point> {
    let mut expected = BTreeSet::new();
    for code in 0_i64..16 {
        let bits: [i64; 4] = std::array::from_fn(|i| (code >> i) & 1);
        let point = std::array::from_fn(|i| {
            let value = if i < 4 { bits[i] } else {
                let setting = i - 4;
                bits[setting / 2] * bits[2 + setting % 2]
            };
            Rational64::from_integer(value)
        });
        expected.insert(point);
    }
    assert_eq!(expected.len(), 16);
    // For settings x,y the output parity is xy xor alpha*x xor beta*y xor gamma.
    for code in 0_i64..8 {
        let point = std::array::from_fn(|i| {
            if i < 4 {
                return Rational64::new(1, 2);
            }
            let x = ((i - 4) / 2) as i64;
            let y = ((i - 4) % 2) as i64;
            let parity = (x & y) ^ ((code & 1) & x) ^ (((code >> 1) & 1) & y) ^ (code >> 2);
            Rational64::new(1 - parity, 2)
        });
        expected.insert(point);
    }
    assert_eq!(expected.len(), 24);
    expected
}

#[test]
fn every_vertex_is_deterministic_or_pr() {
    let rows = probability_rows();
    let mut found = BTreeSet::new();
    let mut bases = 0;
    let mut nonsingular = 0;
    let mut feasible_bases = 0;
    for mask in 0_u32..(1 << rows.len()) {
        if mask.count_ones() != 8 {
            continue;
        }
        bases += 1;
        let active: Vec<_> = (0..rows.len())
            .filter(|&i| mask & (1 << i) != 0)
            .map(|i| rows[i])
            .collect();
        if let Some(point) = intersection(&active) {
            nonsingular += 1;
            if feasible(&point, &rows) {
                feasible_bases += 1;
                found.insert(point);
            }
        }
    }
    assert_eq!((bases, nonsingular, feasible_bases), (12_870, 4_072, 3_080));
    assert_eq!(found, model_vertices());
}
