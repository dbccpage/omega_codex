import WitnessedDifference.RationalWeightBlocks

namespace WitnessedDifference.GaussianWeightWidth
open FiniteHermitianization

private theorem residue_three (x : Int) : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by
  have low := Int.emod_nonneg x (by decide : (3 : Int) ≠ 0)
  have high := Int.emod_lt_of_pos x (by decide : (0 : Int) < 3)
  omega

private theorem square_residue_three (x : Int) :
    x*x % 3 = if x % 3 = 0 then 0 else 1 := by
  rw [Int.mul_emod]
  rcases residue_three x with h | h | h <;> rw [h] <;> decide

private theorem divisible_pair (a b : Int) (h : (a*a + b*b) % 3 = 0) :
    (3 : Int) ∣ a ∧ (3 : Int) ∣ b := by
  rw [Int.add_emod, square_residue_three a, square_residue_three b] at h
  by_cases aZero : a % 3 = 0 <;> by_cases bZero : b % 3 = 0 <;> simp [aZero,bZero] at h
  exact ⟨Int.dvd_of_emod_eq_zero aZero, Int.dvd_of_emod_eq_zero bZero⟩

private theorem no_int_norm (k : Int) (kSmall : k = 1 ∨ k = 2) :
    ∀ size : Nat, ∀ a b d : Int, d.toNat = size → 0 < d → 3*(a*a+b*b) = k*(d*d) → False := by
  intro size
  induction size using Nat.strongRecOn with
  | _ size ih =>
    intro a b d measure positive equation
    have rhsMod : k*(d*d) % 3 = 0 := by rw [← equation]; omega
    rw [Int.mul_emod, square_residue_three] at rhsMod
    have dZero : d % 3 = 0 := by
      by_cases h : d % 3 = 0
      · exact h
      · rcases kSmall with same | same <;> simp [h, same] at rhsMod
    obtain ⟨d', dividesD⟩ := Int.dvd_of_emod_eq_zero dZero
    have scaled : 3*(a*a+b*b) = 3*(3*(k*(d'*d'))) := by
      rw [equation, dividesD]
      int_ring
    have sumMod : (a*a+b*b) % 3 = 0 := by
      have cancels := Int.eq_of_mul_eq_mul_left (by decide : (3 : Int) ≠ 0) scaled
      rw [cancels]
      omega
    obtain ⟨⟨a', dividesA⟩, ⟨b', dividesB⟩⟩ := divisible_pair a b sumMod
    have next : 3*(a'*a'+b'*b') = k*(d'*d') := by
      apply Int.eq_of_mul_eq_mul_left (by decide : (3 * 3 : Int) ≠ 0)
      calc
        _ = 3*(a*a+b*b) := by rw [dividesA, dividesB]; int_ring
        _ = k*(d*d) := equation
        _ = _ := by rw [dividesD]; int_ring
    exact ih d'.toNat (by omega) a' b' d' rfl (by omega) next

def thirds (k : Int) : Q := Q.mk ⟨k, 3, by decide⟩

theorem one_coordinate_cannot_realize_thirds (k : Int) (small : k = 1 ∨ k = 2)
    (z : GaussianRat) : gnorm z ≠ thirds k := by
  rcases z with ⟨x,y⟩
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y =>
      intro same
      change (Q.mk x)*(Q.mk x) + (Q.mk y)*(Q.mk y) = Q.mk ⟨k,3,by decide⟩ at same
      simp only [Q.mk_mul, Q.mk_add] at same
      have cross := Quotient.exact same
      change (x.num*x.num*(y.den*y.den) + y.num*y.num*(x.den*x.den))*3 =
        k*(x.den*x.den*(y.den*y.den)) at cross
      have cleared : 3*((x.num*y.den)*(x.num*y.den)+(y.num*x.den)*(y.num*x.den)) =
          k*((x.den*y.den)*(x.den*y.den)) := by
        calc
          _ = _ := (by int_ring :
            3*((x.num*y.den)*(x.num*y.den)+(y.num*x.den)*(y.num*x.den)) =
              (x.num*x.num*(y.den*y.den) + y.num*y.num*(x.den*x.den))*3)
          _ = _ := cross
          _ = _ := by int_ring
      exact no_int_norm k small _ _ _ _ rfl (Int.mul_pos x.den_pos y.den_pos) cleared

def blockMass : List GaussianRat → Q
  | [] => 0
  | x :: xs => gnorm x + blockMass xs

def pack : List Q → List GaussianRat
  | [] => []
  | [a] => [⟨a,0⟩]
  | a :: b :: rest => ⟨a,b⟩ :: pack rest

theorem pack_preserves_mass (coordinates : List Q) :
    blockMass (pack coordinates) = RationalWeightBlocks.squareMass coordinates := by
  induction coordinates using pack.induct with
  | case1 => rfl
  | case2 a => simp [pack, blockMass, gnorm, RationalWeightBlocks.squareMass, Q.zero_mul, Q.add_zero]
  | case3 a b rest ih =>
    simp only [pack, blockMass, gnorm, RationalWeightBlocks.squareMass, ih]
    rw [Q.add_assoc]

theorem pack_coordinate_count (coordinates : List Q) :
    (pack coordinates).length = (coordinates.length + 1) / 2 := by
  induction coordinates using pack.induct with
  | case1 => rfl
  | case2 =>
    change (1 : Nat) = 2 / 2
    decide
  | case3 a b rest ih =>
    simp only [pack, List.length_cons, ih]
    omega

theorem square_weight_blocks_pack_exactly (n : Nat) (positive : 0 < n) (m : Nat) :
    blockMass (pack (RationalWeightBlocks.block n positive m)) = Q.mk ⟨m,n,by omega⟩ := by
  rw [pack_preserves_mass, RationalWeightBlocks.block_mass]

theorem thirds_require_two_coordinates (k : Int) (small : k = 1 ∨ k = 2)
    (xs : List GaussianRat) (represents : blockMass xs = thirds k) : 2 ≤ xs.length := by
  cases xs with
  | nil =>
    have nonzero : (0 : Q) ≠ thirds k := by rcases small with h | h <;> rw [h] <;> decide +kernel
    exact (nonzero represents).elim
  | cons x tail =>
    cases tail with
    | nil =>
      simp only [blockMass, Q.add_zero] at represents
      exact (one_coordinate_cannot_realize_thirds k small x represents).elim
    | cons y rest => simp

private def realThird (a b : Int) : GaussianRat := ⟨thirds a, thirds b⟩

theorem two_sector_width_four_is_least :
    (∀ first second : List GaussianRat, blockMass first = thirds 1 → blockMass second = thirds 2 →
      4 ≤ first.length + second.length) ∧
    ∃ first second : List GaussianRat, blockMass first = thirds 1 ∧
      blockMass second = thirds 2 ∧ first.length + second.length = 4 := by
  constructor
  · intro first second p q
    have h := thirds_require_two_coordinates 1 (Or.inl rfl) first p
    have j := thirds_require_two_coordinates 2 (Or.inr rfl) second q
    omega
  · exact ⟨[realThird 1 1, realThird 1 0], [realThird 2 1, realThird 1 0],
      by decide +kernel, by decide +kernel, rfl⟩

/-- The ratio is represented by one coordinate per sector before
    normalization. No common Gaussian-rational scalar normalizes it. -/
theorem ray_ratio_exists_without_a_unit_representative :
    gnorm gone = 1 ∧ gnorm (gadd gone gi) = 2 ∧
      ∀ z : GaussianRat, gnorm (gmul z gone) + gnorm (gmul z (gadd gone gi)) ≠ 1 := by
  have first : gnorm gone = 1 := by decide +kernel
  have second : gnorm (gadd gone gi) = 2 := by decide +kernel
  refine ⟨first, second, ?_⟩
  intro z normal
  rw [gnorm_mul, gnorm_mul, first, second] at normal
  have weight : gnorm z * (3 : Q) = 1 := by
    rw [show (3 : Q) = 1 + 2 by decide, Q.mul_add]
    exact normal
  have represented : gnorm z = thirds 1 := by
    rw [show thirds 1 = (1 : Q) / 3 by decide +kernel]
    exact (Q.eq_div_iff (by decide : (3 : Q) ≠ 0)).mpr weight
  exact one_coordinate_cannot_realize_thirds 1 (Or.inl rfl) z represented

theorem quarter_turn_preserves_refined_mass (xs : List GaussianRat) :
    blockMass (xs.map (gmul gi)) = blockMass xs := by
  have norm : gnorm gi = 1 := by decide +kernel
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, blockMass, ih, gnorm_mul, norm, Q.one_mul]

theorem quarter_turn_twice_is_sign_flip (xs : List GaussianRat) :
    (xs.map (gmul gi)).map (gmul gi) = xs.map gneg := by
  rw [List.map_map]
  congr 1
  funext z
  change gmul gi (gmul gi z) = gneg z
  rw [← gmul_assoc, gi_square]
  apply gaussian_ext <;> simp [gmul, gneg, gone, Q.neg_zero, Q.neg_mul, Q.one_mul, Q.zero_mul,
    Q.add_zero] <;> rat_ring

#print axioms one_coordinate_cannot_realize_thirds
#print axioms pack_preserves_mass
#print axioms pack_coordinate_count
#print axioms square_weight_blocks_pack_exactly
#print axioms thirds_require_two_coordinates
#print axioms two_sector_width_four_is_least
#print axioms ray_ratio_exists_without_a_unit_representative
#print axioms quarter_turn_preserves_refined_mass
#print axioms quarter_turn_twice_is_sign_flip
end WitnessedDifference.GaussianWeightWidth
