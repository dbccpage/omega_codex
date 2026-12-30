import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.SchemeStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.TateModuleCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.BettiCoordinates
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open CategoryTheory AlgebraicGeometry MonObj Matrix
open ShtukaTheory.Abelian (HomologyBasisIndex intMat)
open MainClauses.AbelianCuspForms (Coord specAlongRingHom)
open VersalFamily (AV Unif sp cpt)

namespace HtGal

theorem rat_mul (R : Type) [Field R] [CharZero R] {l m n : Type} [Fintype m] (a : Matrix l m ℚ) (b : Matrix m n ℚ) :
    rat R (a * b) = rat R a * rat R b := Matrix.map_mul (f := Rat.castHom R)

theorem rat_inv (R : Type) [Field R] [CharZero R] {l m : Type} [Fintype m] [DecidableEq l] {a : Matrix l m ℚ} {b : Matrix m l ℚ}
    (h : a * b = 1) : rat R a * rat R b = 1 := by
  rw [← rat_mul, h]
  exact Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem dense (g : ℕ) : DenseRange (vec ℚ_[2] : DyadicVector g → HomologyBasisIndex g → ℚ_[2]) := by
  intro x
  have h2 : ‖(2 : ℚ_[2])‖ < 1 := by simpa using Padic.norm_p_lt_one (p := 2)
  have h0 : 0 < ‖x‖ + 1 := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 h0) h2
  have hz (i) : ‖(2 : ℚ_[2]) ^ k * x i‖ ≤ 1 := by
    rw [norm_mul, norm_pow, ← inv_mul_cancel₀ h0.ne']
    exact mul_le_mul hk.le ((norm_le_pi_norm x i).trans (by linarith)) (norm_nonneg _) (inv_pos.2 h0).le
  let c : (HomologyBasisIndex g → ℤ_[2]) → HomologyBasisIndex g → ℚ_[2] := fun z i => (z i : ℚ_[2]) / 2 ^ k
  have hc : Continuous c := continuous_pi fun i => (continuous_subtype_val.comp (continuous_apply i)).div_const _
  have hx : x = c fun i => ⟨_, hz i⟩ := funext fun i => by
    change x i = 2 ^ k * x i / 2 ^ k
    field_simp
  have hd : DenseRange (Pi.map fun _ : HomologyBasisIndex g => (Int.cast : ℤ → ℤ_[2])) := DenseRange.piMap fun _ => PadicInt.denseRange_intCast
  rw [hx]
  refine map_mem_closure hc (hd _) ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨(k, a), funext fun i => by simp [vec, c]⟩

theorem near {g : ℕ} {m : Type} [Fintype m] (W : Matrix m (HomologyBasisIndex g) ℚ_[2]) (x : HomologyBasisIndex g → ℚ_[2]) :
    ∃ a : DyadicVector g, ‖x - vec ℚ_[2] a‖ ≤ 1 ∧ ‖W *ᵥ x - W *ᵥ vec ℚ_[2] a‖ ≤ 1 := by
  have h1 : Continuous fun y : HomologyBasisIndex g → ℚ_[2] => ‖x - y‖ := (continuous_const.sub continuous_id).norm
  have h2 : Continuous fun y : HomologyBasisIndex g → ℚ_[2] => ‖W *ᵥ x - W *ᵥ y‖ :=
    (continuous_const.sub (continuous_const.matrix_mulVec continuous_id)).norm
  obtain ⟨a, ha, hb⟩ := (dense g).exists_mem_open
    ((isOpen_lt h1 (continuous_const (y := (1 : ℝ)))).inter (isOpen_lt h2 (continuous_const (y := (1 : ℝ))))) ⟨x, by simp, by simp⟩
  exact ⟨a, le_of_lt ha, le_of_lt hb⟩

theorem matrix_eq {g : ℕ} {M n : Type} [Group M] [Fintype n] [DecidableEq n] (S : Coord 2 (g + g) M) {W W' : Matrix (HomologyBasisIndex g) n ℚ_[2]}
    (h : ∀ x, cpt S (W *ᵥ x) = cpt S (W' *ᵥ x)) : W = W' := by
  refine Matrix.ext fun i j => sub_eq_zero.1 (VersalFamily.TateModuleCoords.eq_zero_of_norm_div fun m => ?_)
  have h1 := (norm_le_pi_norm _ i).trans ((VersalFamily.TateModuleCoords.cpt_eq_iff S _ _).1 (h (Pi.single j ((((2 : ℕ) : ℚ_[2]) ^ m)⁻¹))))
  have e : ∀ (G : Matrix (HomologyBasisIndex g) n ℚ_[2]) (t), (G *ᵥ Pi.single j t) i = G i j * t := fun G t => dotProduct_single _ _ _
  rwa [Pi.sub_apply, e, e, ← sub_mul, ← div_eq_mul_inv] at h1

variable {Y : AV ℂ} (M : Model Y)

theorem conj_unique {σ : RingAut ℂ} {x y y' : Y.Pt} (h : M.Conj σ x y) (h' : M.Conj σ x y') : y = y' :=
  M.base.hom_ext (Eq.trans h (Eq.symm h'))

theorem conj_symm {σ : RingAut ℂ} {x y : Y.Pt} (h : M.Conj σ x y) : M.Conj σ.symm y x := by
  have e : sp ((σ.symm : ℂ ≃+* ℂ) : ℂ →+* ℂ) ≫ sp (σ : ℂ →+* ℂ) = 𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, RingEquiv.symm_comp]
    exact Spec.map_id _
  have h' : y.left ≫ M.pr = sp (σ : ℂ →+* ℂ) ≫ x.left ≫ M.pr := h
  change x.left ≫ M.pr = sp ((σ.symm : ℂ ≃+* ℂ) : ℂ →+* ℂ) ≫ y.left ≫ M.pr
  exact ((congrArg (sp ((σ.symm : ℂ ≃+* ℂ) : ℂ →+* ℂ) ≫ ·) h').trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ x.left ≫ M.pr) e).trans (Category.id_comp _)))).symm

theorem exists_conj (σ : RingAut ℂ) (h : ∀ x, σ (M.f x) = M.f x) : ∃ c : Y.Pt →* Y.Pt, ∀ x, M.Conj σ x (c x) := by
  obtain ⟨E, hE⟩ := (MainClauses.AbelianCuspForms.base_hom _ _ M.f _ _ _ _ _ _ M.base M.base).1 ℂ (algebraMap ℂ ℂ)
  let s : specAlongRingHom ((algebraMap ℂ ℂ).comp M.f) ⟶ specAlongRingHom ((algebraMap ℂ ℂ).comp M.f) := Over.homMk (sp (σ : ℂ →+* ℂ)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext h)
  refine ⟨MonoidHom.mk' (fun x => E.symm (s ≫ E x)) fun a b => by rw [map_mul, MonObj.comp_mul, map_mul], fun x => ?_⟩
  change (E.symm (s ≫ E x)).left ≫ M.pr = _
  rw [← hE, E.apply_symm_apply, ← hE]
  rfl

theorem exists_unit {g : ℕ} (S : Coord 2 (g + g) Y.Pt) (σ : RingAut ℂ) (h : ∀ x, σ (M.f x) = M.f x) :
    ∃ u : GL (HomologyBasisIndex g) ℤ_[2], ∀ x, M.Conj σ (cpt S x) (cpt S (up u *ᵥ x)) := by
  obtain ⟨c, hc⟩ := exists_conj M σ h
  obtain ⟨c', hc'⟩ := exists_conj M σ.symm fun x => σ.symm_apply_eq.2 (h x).symm
  obtain ⟨F, hF⟩ := VersalFamily.TateModuleCoords.exists_matrix S S c
  obtain ⟨F', hF'⟩ := VersalFamily.TateModuleCoords.exists_matrix S S c'
  have e : F' * F = 1 := VersalFamily.TateModuleCoords.matrix_unique S _ _ fun a j => by
    have e : (F' * F).map ((↑) : ℤ_[2] → ℚ_[2]) = F'.map (↑) * F.map (↑) := Matrix.map_mul (f := PadicInt.Coe.ringHom)
    rw [e, ← mulVec_mulVec, hF', hF, Matrix.map_one _ PadicInt.coe_zero PadicInt.coe_one, one_mulVec]
    exact conj_unique M (hc' _) (conj_symm M (hc _))
  refine ⟨⟨F, F', mul_eq_one_comm.1 e, e⟩, fun x => ?_⟩
  have := hc (cpt S x)
  rwa [← hF] at this

end HtGal

open HtGal in
theorem stGal : StGal := by
  intro n _ _ j T
  obtain ⟨S, hS, -⟩ := VersalFamily.bettiCoord 2 (VersalFamily.lift 2) T.g T.Y T.u
  have h1 (a : DyadicVector T.g) : cpt S (vec ℚ_[2] a) = upt T.u (vec ℝ a) := hS a.2 a.1
  have h2 (σ w) : T.Gal σ w ↔ ∀ x, T.M.Conj σ (cpt S x) (cpt S ((rat ℚ_[2] T.b * w * rat ℚ_[2] T.b') *ᵥ x)) := by
    refine ⟨fun h x => ?_, fun h a a' ha => ?_⟩
    · obtain ⟨a, ha, hb⟩ := near (rat ℚ_[2] T.b * w * rat ℚ_[2] T.b') x
      obtain ⟨a', ha', -⟩ := near (1 : Mx T.g ℚ_[2]) ((rat ℚ_[2] T.b * w * rat ℚ_[2] T.b') *ᵥ vec ℚ_[2] a)
      rw [(VersalFamily.TateModuleCoords.cpt_eq_iff S _ _).2 ha, (VersalFamily.TateModuleCoords.cpt_eq_iff S _ _).2 hb, (VersalFamily.TateModuleCoords.cpt_eq_iff S _ _).2 ha', h1, h1]
      exact h a a' ha'
    · rw [← h1, ← h1, ← (VersalFamily.TateModuleCoords.cpt_eq_iff S _ _).2 ha]
      exact h _
  have l := rat_inv ℚ_[2] T.left
  have r := rat_inv ℚ_[2] T.right
  refine ⟨S, h1, h2, fun σ w w' h h' => ?_, fun σ h => ?_⟩
  · have e := matrix_eq S fun x => conj_unique T.M ((h2 σ w).1 h x) ((h2 σ w').1 h' x)
    have k (v : Matrix n n ℚ_[2]) : rat ℚ_[2] T.b' * (rat ℚ_[2] T.b * v * rat ℚ_[2] T.b') * rat ℚ_[2] T.b = v := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.one_mul, Matrix.mul_assoc, l, Matrix.mul_one]
    rw [← k w, e, k]
  · obtain ⟨u, hu⟩ := exists_unit T.M S σ h
    refine ⟨u, (h2 σ _).2 fun x => ?_⟩
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, r, Matrix.one_mul, Matrix.mul_assoc, r, Matrix.mul_one]
    exact hu x

end AbelianMotives.ClassicalResults₂.HalfTwist₂
