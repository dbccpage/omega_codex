import Gln.Results.Clauses.Motives.ChowCohomology.CupProductLimit

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TensorProduct
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open EtaleCohomologyTheory (EtaleHypercohomology done puL DerivedArrowOver)

namespace MainClauses.ArithmeticGeometry.Chow

namespace CupLeaf

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{0}} {i j k : ℕ}

theorem pull_cup (f : X ⟶ Y) (h : i + j = k) (x : H ℓ Y i) (y : H ℓ Y j) : pull f k (adicCupProduct k h x y) = adicCupProduct k h (pull f i x) (pull f j y) := by
  obtain ⟨c, x, -, rfl⟩ := exists_rat x
  obtain ⟨c', y, -, rfl⟩ := exists_rat y
  simp only [map_smul, LinearMap.smul_apply, rat_cup, rat_pull, pullInt_cup]

theorem pull_one (f : X ⟶ Y) : pull f 0 (one ℓ Y) = one ℓ X := (rat_pull f _).trans (congrArg rat (pullInt_one f))

theorem one_cup (h) (x : H ℓ X i) : adicCupProduct i h (one ℓ X) x = x := by
  obtain ⟨c, x, -, rfl⟩ := exists_rat x
  rw [map_smul, one, rat_cup, one_cupInt]

theorem comm (h : i + j = k) (h') (x : H ℓ X i) (y : H ℓ X j) : adicCupProduct k h x y = (-1 : ℚ_[ℓ]) ^ (i * j) • adicCupProduct k h' y x := by
  obtain ⟨c, x, -, rfl⟩ := exists_rat x
  obtain ⟨c', y, -, rfl⟩ := exists_rat y
  simp only [map_smul, LinearMap.smul_apply, rat_cup]
  rw [cupInt_comm h h', rat_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

theorem assoc {a b c : ℕ} (ha : i + j = a) (hb : j + k = b) (hc : a + k = c) (hc') (x : H ℓ X i) (y : H ℓ X j) (z : H ℓ X k) :
    adicCupProduct c hc (adicCupProduct a ha x y) z = adicCupProduct c hc' x (adicCupProduct b hb y z) := by
  obtain ⟨r, x, -, rfl⟩ := exists_rat x
  obtain ⟨s, y, -, rfl⟩ := exists_rat y
  obtain ⟨t, z, -, rfl⟩ := exists_rat z
  simp only [map_smul, LinearMap.smul_apply, rat_cup, cupInt_assoc ha hb hc hc']

theorem pull_prod (f : X ⟶ Y) : ∀ (d : ℕ) (z : Fin d → H ℓ Y 2), pull f _ (prod d z) = prod d fun i => pull f 2 (z i)
  | 0, _ => pull_one f
  | d + 1, z => (pull_cup f _ _ _).trans (congrArg (fun t => adicCupProduct (2 * (d + 1)) (by omega) t (pull f 2 (z (Fin.last d)))) (pull_prod f d (Fin.init z)))

theorem multilinear : ∀ d, ∃ μ : MultilinearMap ℚ_[ℓ] (fun _ : Fin d => H ℓ X 2) (H ℓ X (2 * d)), ∀ z, μ z = prod d z
  | 0 => ⟨MultilinearMap.constOfIsEmpty _ _ (one ℓ X), fun _ => rfl⟩
  | d + 1 => by
    obtain ⟨μ, h⟩ := multilinear d
    exact ⟨MultilinearMap.uncurryRight (M := fun _ => H ℓ X 2) ((adicCupProduct (j := 2) (2 * (d + 1)) (by omega)).compMultilinearMap μ),
      fun z => congrArg (fun t => adicCupProduct (2 * (d + 1)) (by omega) t (z (Fin.last d))) (h (Fin.init z))⟩

end CupLeaf

end MainClauses.ArithmeticGeometry.Chow
