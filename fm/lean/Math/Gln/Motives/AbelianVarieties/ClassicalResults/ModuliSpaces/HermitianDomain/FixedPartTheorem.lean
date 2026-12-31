import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.HermitianDomain.MahlerComplexStructuresProper

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix Filter Topology SymplecticGroup
open SiegelFamily (sym siegel)
open SiegelFamily.MahlerCompactnessTori (form_mul form_ext intMat_mul)
open GodementCompactness

namespace GodementCompactness
variable {g : ℕ}

theorem exists_eigen {j j₀ : Mx g ℝ} (h : Pol (J (Fin g) ℝ) j) (h₀ : Pol (J (Fin g) ℝ) j₀) :
    ∃ (U : Mx g ℝ) (l : HomologyBasisIndex g → ℝ), IsUnit U ∧ ∀ i, l i < 0 ∧ (j * j₀) *ᵥ U.col i = l i • U.col i := by
  obtain ⟨M, hM⟩ := exists_root h₀
  have uM : IsUnit M.1 := (isUnit_iff_isUnit_det _).2 (symplectic_det M.2)
  have hP := (pol_iff.1 h).2.2.inv.mul_mul_conjTranspose_same (vecMul_injective_iff_isUnit.2 uM)
  rw [inv_eq_right_inv (metric_inv h.sq), conjTranspose_eq_transpose_of_trivial] at hP
  have e : j * j₀ * (M⁻¹).1 = -((M⁻¹).1 * (M.1 * (j * J (Fin g) ℝ) * M.1ᵀ)) := by
    rw [Matrix.mul_assoc, rel_inv M hM, ← Matrix.mul_assoc _ _ M.1ᵀ, ← Matrix.mul_assoc _ M.1, inv_mul, one_mul, coe_inv]
    simp only [Matrix.mul_assoc, neg_mul, mul_neg, neg_neg, J_squared, mul_one]
  generalize M.1 * (j * J (Fin g) ℝ) * M.1ᵀ = P at hP e
  refine ⟨(M⁻¹).1 * hP.1.eigenvectorUnitary.1, fun i => -hP.1.eigenvalues i,
    ((isUnit_iff_isUnit_det _).2 (symplectic_det (M⁻¹).2)).mul (Unitary.toUnits hP.1.eigenvectorUnitary).isUnit,
    fun i => ⟨neg_lt_zero.2 (hP.eigenvalues_pos i), ?_⟩⟩
  change _ *ᵥ (M⁻¹).1 *ᵥ ⇑(hP.1.eigenvectorBasis i) = _ • (M⁻¹).1 *ᵥ ⇑(hP.1.eigenvectorBasis i)
  rw [mulVec_mulVec, e, neg_mulVec, ← mulVec_mulVec, hP.1.mulVec_eigenvectorBasis, mulVec_smul, neg_smul]

theorem B_smul (c : Mx g ℝ) (x y : ℝ) (a b) : B c (x • a) (y • b) = x * y * B c a b := by
  rw [B, B, mulVec_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

theorem pow_eigen {s : Mx g ℝ} {x : ℝ} {a} (h : s *ᵥ a = x • a) (n : ℕ) : (s ^ n) *ᵥ a = x ^ n • a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']

theorem inv_eigen (s : Sp g ℝ) {x : ℝ} {a} (h : s.1 *ᵥ a = x • a) (x0 : x ≠ 0) : (s⁻¹).1 *ᵥ a = x⁻¹ • a := by
  rw [eq_inv_smul_iff₀ x0, ← mulVec_smul, ← h, mulVec_mulVec, inv_mul, one_mulVec]

end GodementCompactness

theorem stFixed (hC : SiegelSpaceComplexStructures) (hS : StStable) (hK : StCocompact) : StFixed := by
  intro g D Γ' c fi hc τ hτ
  obtain ⟨K, cK, KX, H⟩ := hK g D
  have pol {τ} (h : τ ∈ siegel g) := ((hC g).1 τ h).2
  obtain ⟨h0, h1, h2⟩ := hS g D
  have hK' : IsCompact (cx '' K) := cK.image_of_continuousOn ((hC g).2.2.1.mono fun _ h => (KX h).1)
  obtain ⟨C, hb⟩ : ∃ C : ℝ, ∀ τ ∈ D.X, hs (cx τ) c ≤ C := by
    choose R hR using fun q : D.Γ ⧸ Γ' =>
      hK'.bddAbove_image (continuous_hs ((toReal q.out.1).1 * c * ((toReal q.out.1)⁻¹).1)).continuousOn
    obtain ⟨C, hC⟩ := (Set.finite_range R).bddAbove
    refine ⟨C, fun τ h => ?_⟩
    obtain ⟨γ, hγ, τ', h', r⟩ := H τ h
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul Γ' (⟨γ, hγ⟩⁻¹ : D.Γ)
    refine le_trans (le_of_eq_of_le (hs_move (toReal γ) r ?_) (hR (QuotientGroup.mk (⟨γ, hγ⟩⁻¹ : D.Γ)) ⟨_, ⟨τ', h', rfl⟩, rfl⟩))
      (hC ⟨_, rfl⟩)
    have e : (toReal k.1.1).1 * c = c * (toReal k.1.1).1 := hc k.1 k.2
    rw [hk]
    change _ = _ * ((toReal (γ⁻¹ * k.1.1)).1 * c * ((toReal (γ⁻¹ * k.1.1))⁻¹).1)
    rw [map_mul, map_inv, _root_.mul_inv_rev, inv_inv, Submonoid.coe_mul, Submonoid.coe_mul]
    simp only [← Matrix.mul_assoc]
    rw [GodementCompactness.mul_inv, one_mul, e, Matrix.mul_assoc c (toReal k.1.1).1, GodementCompactness.mul_inv, mul_one]
  have key (s : Sp g ℝ) (hs : ∀ f ∈ D.𝒜, Commute s.1 (rat ℝ f)) (a b) (x y : ℝ) (ha : s.1 *ᵥ a = x • a) (hb' : s.1 *ᵥ b = y • b)
      (xy : 1 < x * y) : B c a b = 0 := by
    by_contra z
    have p : 0 < B c a b ^ 2 := sq_pos_of_ne_zero z
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C * (B (cx D.τ₀) a a * B (cx D.τ₀) b b) / B c a b ^ 2) (one_lt_pow₀ xy two_ne_zero)
    obtain ⟨τ', h', r⟩ := exists_rel hC (s ^ n) D.mem
    have hX := h1 _ (s ^ n).2 (fun f hf => (hs f hf).pow_left n) _ h0 τ' h' r
    have i := (B_sq_le (pol h') c ((s ^ n).1 *ᵥ a) ((s ^ n).1 *ᵥ b)).trans (mul_le_mul_of_nonneg_right (hb _ hX)
      (mul_nonneg (B_nonneg (pol h') _) (B_nonneg (pol h') _)))
    rw [B_move (s ^ n).2 r, B_move (s ^ n).2 r, SubmonoidClass.coe_pow, pow_eigen ha, pow_eigen hb', B_smul] at i
    rw [div_lt_iff₀ p] at hn
    refine hn.not_ge (le_of_eq_of_le ?_ i)
    ring
  obtain ⟨U, l, uU, hU⟩ := exists_eigen (pol hτ.1) (pol D.mem)
  let r : Sp g ℝ := ⟨_, (h2 τ hτ).1⟩
  have hr : ∀ f ∈ D.𝒜, Commute r.1 (rat ℝ f) := hτ.2
  have e (i k) : B c (r.1 *ᵥ U.col i) (r.1 *ᵥ U.col k) = B c (U.col i) (U.col k) := by
    rw [(hU i).2, (hU k).2, B_smul]
    rcases lt_trichotomy 1 (l i * l k) with h | h | h
    · rw [key r hr _ _ _ _ (hU i).2 (hU k).2 h, mul_zero]
    · rw [← h, one_mul]
    · rw [key r⁻¹ (fun f hf => (rel_inv r (hr f hf).eq.symm).symm) _ _ _ _ (inv_eigen r (hU i).2 (hU i).1.ne)
        (inv_eigen r (hU k).2 (hU k).1.ne) (by
          rw [← _root_.mul_inv]
          exact (one_lt_inv₀ (mul_pos_of_neg_of_neg (hU i).1 (hU k).1)).2 h), mul_zero]
  have e1 : c * r.1 = r.1 * ((r⁻¹).1 * c * r.1) := by
    rw [Matrix.mul_assoc _ c, ← Matrix.mul_assoc r.1 (r⁻¹).1, GodementCompactness.mul_inv, one_mul]
  have e2 : Uᵀ * (J (Fin g) ℝ * ((r⁻¹).1 * c * r.1 * U)) = Uᵀ * (J (Fin g) ℝ * (c * U)) := by
    ext i k
    exact (B_move r.2 e1 _ _).symm.trans (e i k)
  rw [uU.mul_right_cancel (((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)).mul_left_cancel
    (((isUnit_transpose _).2 uU).mul_left_cancel e2))] at e1
  exact e1.symm

end AbelianMotives.ClassicalResults₂.HalfTwist₂
