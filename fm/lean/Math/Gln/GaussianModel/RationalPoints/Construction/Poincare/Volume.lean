import Gln.GaussianModel.RationalPoints.Construction.Poincare.QuadraticConstantTerm

noncomputable section
namespace GaussianFoundations.Points.Construction.Poincare
open Lin.Sub Zeros MeasureTheory Filter Topology Herm ComplexConjugate
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] [Uncountable k] {ι κ E Ω : Type} [Finite ι] [Finite κ] [MeasurableSpace Ω]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]
  {W : FlatSheaf k (Fin 2 → E) K} {e : S.N} (P : Pair W e Ω) {B B' : Set Ω} {H : ℕ+} {s : Fin 2 → ℝ} {N : Herm Four} {a r A : ℝ} {d d' : Four → ℤ}
  {F F' : (Four → M k) → Submodule k (ι → k)} {n : ℕ}

variable (k) in
def Additive (f : ∀ {ι : Type} [Finite ι], ((Four → M k) → Submodule k (ι → k)) → ℝ) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (g : Matrix κ ι k) {F₀ F : (Four → M k) → Submodule k (ι → k)} {F'}, Subbundle F₀ → Subbundle F → Subbundle F' →
    (∀ p, (F p).map (actₗ k g) = F' p) → (∀ p v, v ∈ F₀ p ↔ v ∈ F p ∧ act g v = 0) → f F = f F₀ + f F'

omit [Uncountable k] in
theorem Additive.modular {f} (h : Additive k f) (a : Subbundle F) (b : Subbundle F') (c : Subbundle fun p => F p ⊓ F' p) :
    f (fun p => F p ⊔ F' p) - f F = f F' - f fun p => F p ⊓ F' p := by
  obtain ⟨χ, -, eq, -⟩ := Vect.exists_adds @f @h
  let U : QuotientVectorBundle (Four → M k) := ⟨b, c, fun _ => inf_le_right⟩
  let V : QuotientVectorBundle (Four → M k) := ⟨a.sup_of_inf b c, a, fun _ => le_sup_left⟩
  have one (X : Submodule k (ι → k)) : X.map (actₗ k (scalarMatrixOf k fun x => x)) = X := by ext; simp
  refine (eq V).symm.trans (.trans (congrArg χ (QuotientVectorBundle.cls_eq_of_onto (A := U) (B := V) (scalarMatrixOf k fun x => x) (fun p => by simp [U, V, one, sup_comm])
    (fun p => by simp [U, V, one]) ?_).symm) (eq U))
  have := U.finrank_eq 0; have := V.finrank_eq 0; have := (F 0).finrank_sup_add_finrank_inf_eq (F' 0)
  linarith

theorem weight_block (ξ m N N') : weight ξ m (block N N') =
    pairing (ξ 0 ^ 2, ξ 1 ^ 2, 2 * ξ 0 * ξ 1) N * (m 0 0).re + pairing (ξ 0 ^ 2, ξ 1 ^ 2, 2 * ξ 0 * ξ 1) N' * (m 1 1).re := by
  have (N : Herm (Fin 2)) (i : Fin 2) : (N i i : ℂ).im = 0 := Complex.conj_eq_iff_im.1 (conj_entry ..)
  simp [weight, Fintype.sum_prod_type, block_apply, pairing, ← conj_entry N 0 1, ← conj_entry N' 0 1, this]; ring

namespace Pair

def volume (B : Set Ω) (H : ℕ+) (t : Params) (F : (Four → M k) → Submodule k (ι → k)) : ℝ :=
  P.χ B H (.of F) - (t.a + t.φ) * W.ht (P.axis 1) (P.on B H F) + (t.s - t.φ) * W.ht (P.axis 0) (P.on B H F) +
    t.φ * W.ht (P.axis 0 + P.axis 1) (P.on B H F) - (t.a * t.s + ‖e‖ ^ 2 * t.φ ^ 2) * rk (P.on B H F)

variable {P} [Complete K]

namespace Bounded
variable (h : P.Bounded B s)
include h

theorem additive (H t) : Additive k (P.volume B H t) := by
  intro _ _ _ _ g F₀ F F' a b c x y
  have r := rk_kexact g (P.on B H F)
  rw [← LPoint.ker_eq _ g b a y, ← LPoint.image _ g b c x] at r
  simp only [volume, h.adds H (Vect.exact_of a b c g x y), (P.exact B H _).ht_eq g b c x, ← LPoint.ker_eq _ g b a y, ← r]; ring

theorem volume_eq (t : Params) {N a} {V : QuotientVectorBundle (Four → M k)} (c : V.cls = Vect.L k (block N ((H : ℕ) ^ 2 • -square a))) :
    P.volume B H t V.top - P.volume B H t V.bot = -(t.a * t.s + ‖e‖ ^ 2 * t.φ ^ 2) * P.Λ.law.real B -
      pairing (-t.s, t.a, -2 * t.φ) (square a) * (∫ ω in B, P.η 1 ω ∂P.Λ.law) + N.det * (∫ ω in B, P.η 0 ω ^ 2 ∂P.Λ.law) / H ^ 4 +
      (pairing (-t.s, t.a, -2 * t.φ) N * (∫ ω in B, P.η 0 ω ∂P.Λ.law) + pairing (cross (P.poly B 1) (-square a)) N) / H ^ 2 := by
  have c' : V.cls = (1 : ℕ) * Vect.L k (block N ((H : ℕ) ^ 2 • -square a)) := by rw [c, Nat.cast_one, one_mul]
  have int ξ N N' : ∫ ω in B, weight ξ (P.gram ω) (block N N') / H ^ 2 ∂P.Λ.law = (pairing (ξ 0 ^ 2, ξ 1 ^ 2, 2 * ξ 0 * ξ 1) N * (∫ ω in B, P.η 0 ω ∂P.Λ.law) +
      pairing (ξ 0 ^ 2, ξ 1 ^ 2, 2 * ξ 0 * ξ 1) N' * ∫ ω in B, P.η 1 ω ∂P.Λ.law) / H ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((P.integrable_η 0).integrableOn.const_mul _) ((P.integrable_η 1).integrableOn.const_mul _)]
    simp only [integral_div, weight_block, η]
  have r := P.rk_on (H := H) h.event V
  have x := h.adds H V.exact
  have d := P.deg_on h.event c' H 1
  rw [c] at r x; rw [← poly, h.poly_block] at x
  rw [show (fun i => (1 : Fin 2 → ℝ) i • P.u) = P.axis 0 + P.axis 1 by ext i; fin_cases i <;> simp] at d
  simp only [volume, x, sub_eq_iff_eq_add.1 d, sub_eq_iff_eq_add.1 r, sub_eq_iff_eq_add.1 (P.deg_axis h.event c' H _), int,
    show ∀ c, pairing c ((H : ℕ) ^ 2 • -square a) = -H ^ 2 * pairing c (square a) by intro c; simp [pairing, sq]; ring]
  generalize square a = N'
  simp [pairing]; field_simp; ring

theorem capped' (f : Fits s H d r) (p : 0 ≤ r) (l : Effective (diag d - N)) (b : Subbundle F) {w}
    (x : Vect.Exact (QuotientVectorBundle.quot b).cls (n * Vect.L k N) w) (i) : W.Capped (P.axis i) r (P.on B H F) := by
  have {N} (l : Effective N) : P.Below i B H (diag d - N) r := by
    induction l with
    | zero => simpa using h.below f i
    | add_sq a _ ih => simpa only [Below, one_smul, sub_sub] using FlatSheaf.Exact.pullbackH0_sub_square_nonpos _ ih a 1
  exact .of_le (P.fin_on ..) (P.neutral B _) (P.on_le F) p (by
    rw [← P.on_top (H := H)]; exact FlatSheaf.Exact.pullbackH0_nonpos (P.exact ..) x (sub_sub_cancel (diag d) N ▸ this l : P.Below i B H N r))

theorem capped_pencil (f : Fits s H d r) (p : 0 ≤ r) {b} (l : Effective (diag d - square b)) (i) : W.Capped (P.axis i) r (P.on B H fun p => pencil (M.row b p)) :=
  h.capped' f p l (pencil_bundle b) (n := 1) (w := 0) (by simpa [cls_quot_pencil] using Vect.exact_add (Vect.L k (square b)) 0) i

theorem safe (f : Fits s H d r) (p : 0 ≤ r) (b : Subbundle F) (cov : Covered F (diag d)) (cap : W.Capped (P.axis 0) r (P.on B H F)) {m}
    (l : r + m ≤ a) (l' : a + m + r ≤ A) : W.Safe (P.axis 0) A a m (P.on B H F) :=
  ⟨cap.fin, by linarith, by linarith, h.h1_eq (f.mono (by linarith)) b cov 0, cap.eq (by linarith)⟩

theorem h1_sec (f : Fits s H d r) (f' : Fits s H d' r) (p : 0 ≤ r) (bF : Subbundle F) (c : Vect.of F = n * Vect.L k (-N)) {b} (e' : N + square b = diag d')
    (e₁ : Effective (diag d - square b)) (e₂ : Effective (diag d - (diag d' + square b))) (cap : W.Capped (P.axis 0) r (P.on B H F))
    (pos : 0 < A) (l : r ≤ a) (l' : a + r ≤ A) : (P.sections.on A pos).sheaf.h1 (P.axis 1, 0) ⊥ ((P.sections.on A pos).Ψ a (P.on B H F)) r = 0 := by
  let G := (P.sections.on A pos).toUntwisted
  have safe {ι : Type} [Finite ι] {F : _ → Submodule k (ι → k)} (b : Subbundle F) cov cap := h.safe (a := a) (A := A) (m := 0) f p b cov cap (by simpa) (by simpa)
  have bC := bF.tensor (pencil_bundle b)
  have cC : Vect.of (fun p => tensor (F p) (pencil (M.row b p))) = n * Vect.L k (-diag d') := by
    rw [Vect.of_tensor bF (pencil_bundle b), c, Vect.of_pencil, ← e', neg_add, Vect.L_add, mul_assoc]
  have cov := ((Covered.of_eq bC cC).add (.square b)).mono e₂
  have capC := (P.on B H).tensor_eq bF (pencil_bundle b) ▸ cap.tens (h.capped_pencil f p e₁ 0)
  have ex (q : Four → M k) := pencil_exact (F q) (M.row b q)
  have sC := safe bC cov capC
  have sF := safe bF (((Covered.of_eq bF c).add (.square b)).add (.square b) |>.mono (e' ▸ e₂)) cap
  have low := h.h1_eq (f.mono l) ((bC.subbundle_directSum bC).ker bF _ fun q => (ex q).1) ((((Covered.of_eq bC cC).tensor (.row b)).mono e₂).map _ fun q => (ex q).2) 0
  rw [Vect.of_eq bC, ← map_neg] at cC
  have z := (h.defect_le (P.predicts_diag · H _) cC pos (FlatSheaf.safe_of_neutral (by simp) sC.le sC.le') sC (h.slope_nonneg (f'.neg.mono l) 0)
    (h.slope_nonneg f'.neg 1)).2
  rw [h.defect_eq (f.mono l) bC cov pos sC, Vect.of_eq bC, cC, (h.adds H).natCast_mul, h.χ_diag, sec_eq _ sC] at z
  replace z : G.sheaf.h1 (P.axis 1, 0) ⊥ (G.Ψ a (P.on B H fun p => tensor (F p) (pencil (M.row b p)))) r ≤ 0 :=
    nonpos_of_mul_nonpos_right (by simpa [defect, FlatSheaf.Values.sec] using z) pos
  have im := (P.on B H).image _ (bC.subbundle_directSum bC) bF fun q => (ex q).1
  have ht := (P.exact B H (P.axis 0)).ht_eq _ (bC.subbundle_directSum bC) bF fun q => (ex q).1
  have q := G.sheaf.isBundleQuotientAlong_bot (sec_eq G sC ▸ fin_sec G (P.fin_on B H (P.axis 1) _) 0 a)
  rw [LPoint.ker_eq _ (pencilSum k ι) (bC.subbundle_directSum bC) ((bC.subbundle_directSum bC).ker bF _ fun q => (ex q).1) fun _ _ => .rfl] at low
  rw [LPoint.apply_submoduleDirectSum_eq_prod _ bC bC] at im ht low
  generalize (P.on B H fun p => tensor (F p) (pencil (M.row b p))) = C at im ht low q z sC
  have onto : ((G.Ψ a C).prod (G.Ψ a C)).scalarMap₂ (pencilSum k ι) = G.Ψ a (P.on B H F) := by
    refine eq_of_le_of_rk_le (by rw [im, ← G.Ψ_prod]; exact G.scalarMap_Psi_le _) (le_of_mul_le_mul_left ?_ pos)
    have r₀ := G.rk_Ψ_eq (Class.inf _ (Class.prod _ sC.fin sC.fin) (Class.kcomap _ (Class.bot _))) (by linarith) low
    have r₁ := rk_kexact (pencilSum k ι) ((G.Ψ a C).prod (G.Ψ a C))
    have r₂ := im ▸ rk_kexact (pencilSum k ι) (C.prod C)
    rw [G.Ψ_inf_kcomap, G.Ψ_prod, G.Ψ_bot] at r₀; rw [rk_prod] at r₁ r₂
    have r₃ := rk_sec G sC; have r₄ := rk_sec G sF
    rw [sec_eq G sC] at r₃; rw [sec_eq G sF] at r₄; rw [W.ht_prod sC.fin sC.fin] at ht
    linear_combination r₄ - 2 * r₃ + r₀ - A * r₁ + a * r₂ + ht
  have le := G.sheaf.h1_scalarMap_le (pencilSum k ι) (G.sheaf.isBundleQuotientAlong_bot (Class.prod _ q.2 q.2)) r
  have two := G.sheaf.h1_prod q q r
  rw [show (⊥ : G.lin.Sub (ι × Fin 2)).prod (⊥ : G.lin.Sub (ι × Fin 2)) = ⊥ by ext; simp [funext_iff]] at two; rw [scalarMap_bot, onto] at le
  exact (le.trans (by linarith)).antisymm (G.sheaf.h1_nonneg (G.sheaf.isBundleQuotientAlong_bot (sec_eq G sF ▸ fin_sec G (P.fin_on ..) 0 a)) r)

end Bounded
end Pair
end GaussianFoundations.Points.Construction.Poincare
