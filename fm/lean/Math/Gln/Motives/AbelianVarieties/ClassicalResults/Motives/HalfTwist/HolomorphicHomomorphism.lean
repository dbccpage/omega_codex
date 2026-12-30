import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.GaloisActionTateModule
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.HomomorphismLatticeLinear
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Chow

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open CategoryTheory AlgebraicGeometry MonObj Matrix
open ShtukaTheory.Abelian (HomologyBasisIndex intMat)
open MainClauses.AbelianCuspForms (Coord specAlongRingHom)
open VersalFamily (AV Unif sp cpt)

namespace HtHom
open HtGal

theorem exists_int {m n : Type} [Finite m] [Finite n] (q : Matrix m n ℚ) : ∃ (N : ℕ) (f : Matrix m n ℤ), 0 < N ∧ intMat ℚ f = N • q := by
  have := Fintype.ofFinite (m × n)
  have h (i j) : ∃ k : ℤ, (k : ℚ) = (∏ p : m × n, (q p.1 p.2).den : ℕ) * q i j := by
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun p : m × n => (q p.1 p.2).den) (Finset.mem_univ (i, j))
    refine ⟨t * (q i j).num, ?_⟩
    rw [ht]
    push_cast
    rw [← Rat.den_mul_eq_num]
    ring
  choose f hf using h
  exact ⟨_, Matrix.of f, Finset.prod_pos fun p _ => (q p.1 p.2).den_pos, Matrix.ext fun i j => (hf i j).trans (nsmul_eq_mul _ _).symm⟩

theorem cast_eq (R : Type) [Field R] [CharZero R] {m n : Type} {N : ℕ} {f : Matrix m n ℤ} {q : Matrix m n ℚ} (h : intMat ℚ f = N • q) :
    intMat R f = N • rat R q := by
  refine Matrix.ext fun i j => ?_
  have e : (f i j : ℚ) = N • q i j := congrFun (congrFun h i) j
  change (f i j : R) = N • (q i j : R)
  rw [← Rat.cast_intCast, e, nsmul_eq_mul, nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast]

theorem int_vec (R : Type) [Field R] {g g' : ℕ} (f : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ) (a : DyadicVector g) :
    intMat R f *ᵥ vec R a = vec R (a.1, f *ᵥ a.2) := funext fun i => by
  simp [vec, mulVec, dotProduct, Finset.sum_div, mul_div_assoc, add_div]

theorem ind_cpt {Y Y' : AV ℂ} {g g' : ℕ} {u : Unif Y g} {u' : Unif Y' g'} {φ : Y.X ⟶ Y'.X} {f} (h : Ind u u' φ f)
    {S : Coord 2 (g + g) Y.Pt} {S' : Coord 2 (g' + g') Y'.Pt} (hS : ∀ a, cpt S (vec ℚ_[2] a) = upt u (vec ℝ a))
    (hS' : ∀ a, cpt S' (vec ℚ_[2] a) = upt u' (vec ℝ a)) (x) : cpt S' (intMat ℚ_[2] f *ᵥ x) = cpt S x ≫ φ := by
  obtain ⟨a, ha, hb⟩ := near (intMat ℚ_[2] f) x
  rw [(VersalFamily.TateModuleCoords.cpt_eq_iff S _ _).2 ha, (VersalFamily.TateModuleCoords.cpt_eq_iff S' _ _).2 hb, int_vec, hS, hS', ← int_vec, h.2]

theorem exists_complex {g g' : ℕ} (l : VersalFamily.E g →ₗ[ℝ] VersalFamily.E g') (h : ∀ v, l (Complex.I • v) = Complex.I • l v) :
    ∃ L : VersalFamily.E g →L[ℂ] VersalFamily.E g', ∀ v, L v = l v := by
  refine ⟨LinearMap.toContinuousLinearMap ⟨⟨l, l.map_add⟩, fun c v => ?_⟩, fun _ => rfl⟩
  change l (c • v) = c • l v
  rw [← Complex.re_add_im c, add_smul, add_smul, mul_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul,
    Complex.coe_smul, map_add, map_smul, map_smul, h]

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {j : Matrix n n ℝ} {j' : Matrix n' n' ℝ}

theorem exists_ind (T : Tor j) (T' : Tor j') {m : Matrix n' n ℚ} (hm : rat ℝ m * j = j' * rat ℝ m) {N : ℕ} {f}
    (hf : intMat ℚ f = N • (T'.b * m * T.b')) : ∃ φ : T.Y.X ⟶ T'.Y.X, Ind T.u T'.u φ f := by
  have e (a) : intMat ℝ f *ᵥ rat ℝ T.b *ᵥ a = N • rat ℝ T'.b *ᵥ rat ℝ m *ᵥ a := by
    rw [cast_eq ℝ hf, smul_mulVec, mulVec_mulVec, mulVec_mulVec, rat_mul, rat_mul, Matrix.mul_assoc, rat_inv ℝ T.left, Matrix.mul_one]
  let l : VersalFamily.E T.g →ₗ[ℝ] VersalFamily.E T'.g := T'.u.period.toLinearMap ∘ₗ toLin' (intMat ℝ f) ∘ₗ T.u.period.symm.toLinearMap
  have hl (a) : l (T.u.period a) = T'.u.period (intMat ℝ f *ᵥ a) :=
    congrArg (fun x => T'.u.period (intMat ℝ f *ᵥ x)) (T.u.period.symm_apply_apply a)
  obtain ⟨L, hL⟩ := exists_complex l fun v => by
    obtain ⟨a, rfl⟩ := T.u.period.surjective v
    obtain ⟨a, rfl⟩ : ∃ x, rat ℝ T.b *ᵥ x = a := ⟨rat ℝ T.b' *ᵥ a, by rw [mulVec_mulVec, rat_inv ℝ T.right, one_mulVec]⟩
    have e' : rat ℝ m *ᵥ j *ᵥ a = j' *ᵥ rat ℝ m *ᵥ a := by rw [mulVec_mulVec, mulVec_mulVec, hm]
    rw [← T.cx, hl, hl, e, e, e', map_nsmul, map_nsmul, T'.cx, smul_comm]
  obtain ⟨φ, hφ, h⟩ := VersalFamily.chow VersalFamily.linear _ _ _ _ T.u T'.u f L T.dim T'.dim fun a => (hL _).trans (hl a)
  refine ⟨φ, hφ, fun a => ?_⟩
  have := h (T.u.period a)
  rwa [hL, hl] at this

end HtHom

open HtGal HtHom in
theorem stHom (h₁ : StGal) (h₂ : StEquiv) : StHom := by
  intro n n' _ _ _ _ j j' T T' m hm
  obtain ⟨N, f, hN, hf⟩ := exists_int (T'.b * m * T.b')
  obtain ⟨φ, hφ⟩ := exists_ind T T' hm hf
  obtain ⟨c, hc⟩ := h₂ _ _ T.M T'.M φ
  obtain ⟨S, hS, hG, -⟩ := h₁ n j T
  obtain ⟨S', hS', hG', -⟩ := h₁ n' j' T'
  refine ⟨⟨N, φ, f, hN, hφ, hf⟩, c, fun σ hσ w w' h h' => ?_⟩
  have e : intMat ℚ_[2] f * (rat ℚ_[2] T.b * w * rat ℚ_[2] T.b') = rat ℚ_[2] T'.b * w' * rat ℚ_[2] T'.b' * intMat ℚ_[2] f :=
    matrix_eq S' fun x => by
      have k := hc σ hσ _ _ ((hG σ w).1 h x)
      rw [← ind_cpt hφ hS hS', ← ind_cpt hφ hS hS', mulVec_mulVec] at k
      have k' := (hG' σ w').1 h' (intMat ℚ_[2] f *ᵥ x)
      rw [mulVec_mulVec] at k'
      exact conj_unique T'.M k k'
  have l (p : Type) (v : Matrix n p ℚ_[2]) : rat ℚ_[2] T.b' * (rat ℚ_[2] T.b * v) = v := by
    rw [← Matrix.mul_assoc, rat_inv _ T.left, Matrix.one_mul]
  have l' (p : Type) (v : Matrix n' p ℚ_[2]) : rat ℚ_[2] T'.b' * (rat ℚ_[2] T'.b * v) = v := by
    rw [← Matrix.mul_assoc, rat_inv _ T'.left, Matrix.one_mul]
  rw [cast_eq ℚ_[2] hf, ← Nat.cast_smul_eq_nsmul ℚ_[2], Matrix.smul_mul, Matrix.mul_smul] at e
  have e' := congrArg (fun v => rat ℚ_[2] T'.b' * v * rat ℚ_[2] T.b) (smul_right_injective _ (Nat.cast_ne_zero.2 hN.ne') e)
  simpa only [rat_mul, Matrix.mul_assoc, l, l', rat_inv _ T.left, Matrix.mul_one] using e'

end AbelianMotives.ClassicalResults₂.HalfTwist₂
