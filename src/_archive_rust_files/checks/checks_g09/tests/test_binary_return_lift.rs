fn associative(table: &[[usize; 4]; 4]) -> bool {
    (0..4).all(|a| (0..4).all(|b| (0..4).all(|c| table[table[a][b]][c] == table[a][table[b][c]])))
}

#[test]
fn exactly_two_products_survive_the_central_lift_laws() {
    // Encode the visible history in the low bit and the kernel in the high bit.
    // Kernel translation fixes 12 cells. Projection gives two outputs for
    // each of the four cells where both histories are visible steps.
    let mut survivors = Vec::new();
    for candidates in 0..16 {
        let table = std::array::from_fn(|a| {
            std::array::from_fn(|b| {
                if a % 2 == 1 && b % 2 == 1 {
                    let cell = (a / 2) * 2 + b / 2;
                    ((candidates >> cell) & 1) * 2
                } else {
                    a ^ b
                }
            })
        });
        if associative(&table) {
            survivors.push(table);
        }
    }
    assert_eq!(survivors.len(), 2);
    survivors.sort_by_key(|table| table[1][1]);
    let split = survivors[0];
    let cyclic = survivors[1];
    assert!((0..4).all(|a| split[a][a] == 0));
    assert_eq!([cyclic[1][1], cyclic[3][3], cyclic[2][2]], [2, 2, 0]);
}

#[test]
fn opposite_lifts_reverse_the_quarter_turn_and_share_its_square() {
    let rotate = |row: [i64; 4], count| std::array::from_fn(|i| row[(i + 4 - count) % 4]);
    let differences = |[a, b, c, d]: [i64; 4]| [a - c, b - d];
    let row = [1, 0, -1, 0];
    assert_eq!(differences(rotate(row, 1)), [0, 2]);
    assert_eq!(differences(rotate(row, 3)), [0, -2]);
    assert_eq!(rotate(rotate(row, 1), 1), rotate(rotate(row, 3), 3));
    assert_ne!(differences(rotate(row, 2)), differences(row));
}
