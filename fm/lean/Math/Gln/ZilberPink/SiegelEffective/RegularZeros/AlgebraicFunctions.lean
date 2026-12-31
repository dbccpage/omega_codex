import Mathlib
import Gln.ZilberPink.SiegelEffective.RegularZeros.Chains

set_option autoImplicit false

namespace SiegelEffective.AV

open ModularCurvesEffective.K ModularCurvesEffective.K.KhovanskiiArcs ModularCurvesEffective.K.ChainPolynomialPullback ModularCurvesEffective.K.ChainPolynomialAlgebra ModularCurvesEffective.K.ChainPolynomialLift ModularCurvesEffective.K.KhovanskiiModularChain Set Module Function Filter Topology
open KhovanskiiBound (Fn W pull IsSmoothOfAllOrders)

section
variable {X V Λ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ Λ]

theorem many_dense (hd : finrank ℝ X = finrank ℝ V) {Φ : X → V} (h : ContDiff ℝ 1 Φ) {D : Set X} (oD : IsOpen D)
    (dD : Dense D) (Z : Finset X) {y : V} (hZ : ∀ x ∈ Z, x ∈ Reg univ Φ ∧ Φ x = y) {O : Set X} (oO : IsOpen O)
    (hO : ∀ x ∈ Z, x ∈ O) : ∃ᶠ v in 𝓝 y, v ∈ Many (O ∩ D) Φ Z.card := by
  classical
  induction Z using Finset.induction_on generalizing O with
  | empty => exact Frequently.of_forall fun v => ⟨∅, le_rfl, by simp⟩
  | insert x Z hx ih =>
    obtain ⟨A, B, oA, oB, hA, hB, dj⟩ := SeparatedNhds.of_singleton_finset hx
    have m := hZ x (Finset.mem_insert_self x Z)
    have e : Many (O ∩ A) Φ 1 ∈ 𝓝 y := (many_open hd (oO.inter oA) h.contDiffOn).mem_nhds ⟨{x}, le_rfl, fun z hz =>
      Finset.mem_singleton.1 hz ▸ ⟨⟨⟨hO x (Finset.mem_insert_self x Z), hA rfl⟩, m.1.2⟩, m.2⟩⟩
    refine frequently_iff.2 fun {T} hT => ?_
    obtain ⟨v, ⟨v1, Y, y1, y2⟩, v2⟩ := frequently_iff.1 (ih (fun z hz => hZ z (Finset.mem_insert_of_mem hz)) (oO.inter oB)
      fun z hz => ⟨hO z (Finset.mem_insert_of_mem hz), hB hz⟩) (inter_mem (interior_mem_nhds.2 hT) e)
    obtain ⟨z, hz⟩ := Finset.card_pos.1 y1
    obtain ⟨w, ⟨w1, w2, Y', w3, w4⟩, w5⟩ := dD.inter_open_nonempty _ ((locD_reg_of_contDiffOn hd (oO.inter oA) h.contDiffOn).1.inter
      (((isOpen_interior (s := T)).inter (many_open (N := Z.card) hd ((oO.inter oB).inter oD) h.contDiffOn)).preimage h.continuous))
      ⟨z, (y2 z hz).1, by rw [mem_preimage, (y2 z hz).2]; exact ⟨v1, v2⟩⟩
    refine ⟨Φ w, interior_subset w2, insert w Y', ?_, Finset.forall_mem_insert _ _ _ |>.2
      ⟨⟨⟨⟨w1.1.1, w5⟩, w1.2⟩, rfl⟩, fun u hu => ⟨⟨⟨(w4 u hu).1.1.1.1, (w4 u hu).1.1.2⟩, (w4 u hu).1.2⟩, (w4 u hu).2⟩⟩⟩
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem fun hw =>
      disjoint_left.1 dj w1.1.2 (w4 w hw).1.1.1.2]
    exact Nat.succ_le_succ w3

theorem regular_zeros_le_of_algebraic_functions {C : KhovanskiiChain X} {d B N : ℕ} (hC : Smooth C) (hU : C.U = univ) (hB : Cnt (C.ext Λ) d B)
    (hd : finrank ℝ X = finrank ℝ V) {r : X → Λ} (hr : Differentiable ℝ r) {p : X × Λ → Λ} (pp : IsChainPolynomialMap (C.ext Λ) d p)
    (p0 : ∀ x, p (x, r x) = 0) {F : X × Λ → V} (pF : IsChainPolynomialMap (C.ext Λ) d F) {D : Set X} {y : V}
    (hD : ∀ x ∈ D, ∀ τ, HasDerivAt (fun t : ℝ => p (x, r x + t • τ)) 0 0 → τ = 0)
    (hy : y ∈ Many D (fun x => F (x, r x)) N) : N ≤ B := by
  classical
  obtain ⟨Z, z1, z2⟩ := hy
  have m : ∀ q, q ∈ (C.ext Λ).U := fun q => ⟨hU ▸ trivial, trivial⟩
  refine (z1.trans (Finset.card_image_of_injective Z (f := fun x => (x, r x)) fun _ _ e => congrArg Prod.fst e).ge).trans
    (hB _ (fun q => (F q - y, p q)) (isChainPolynomialMap_prod (fun l => .congr (fun q _ => (map_sub l _ _).trans (sub_eq_add_neg _ _))
      (.add (pF l) (.mono d.zero_le (.const (-l y))))) pp) _ fun q hq => ?_)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
  have dF := (isChainPolynomialMap_differentiableAt K1_holds (smooth_ext hC) pF (m (x, r x))).hasFDerivAt
  have dp := (isChainPolynomialMap_differentiableAt K1_holds (smooth_ext hC) pp (m (x, r x))).hasFDerivAt
  have dr := (hasFDerivAt_id x).prodMk (hr x).hasFDerivAt
  refine ⟨m _, Prod.ext (sub_eq_zero.2 (z2 x hx).2) (p0 x), bij_of (by simp [hd]) ?_⟩
  rw [((dF.sub_const y).prodMk dp).fderiv, injective_iff_map_eq_zero]
  intro ζ e
  have e1 : fderiv ℝ p (x, r x) (ζ.1, fderiv ℝ r x ζ.1) = 0 := DFunLike.congr_fun ((dp.comp x dr).unique
    ((hasFDerivAt_const 0 x).congr_of_eventuallyEq (Eventually.of_forall p0))) ζ.1
  have e2 := sub_eq_zero.1 (hD x (z2 x hx).1.1 (ζ.2 - fderiv ℝ r x ζ.1) ((dp.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 x).prodMk (((hasDerivAt_id 0).smul_const _).const_add (r x))) (by simp)).congr_deriv (by
      rw [show ((0 : X), (1 : ℝ) • (ζ.2 - fderiv ℝ r x ζ.1)) = ζ - (ζ.1, fderiv ℝ r x ζ.1) from Prod.ext (by simp) (by simp),
        map_sub, e1, sub_zero]
      exact congrArg Prod.snd e)))
  have e3 : ζ.1 = 0 := (injective_iff_map_eq_zero _).1 (z2 x hx).1.2 _ (by
    rw [HasFDerivAt.fderiv (f := fun x => F (x, r x)) (dF.comp x dr)]
    exact (congrArg (fderiv ℝ F (x, r x)) (show (ζ.1, fderiv ℝ r x ζ.1) = ζ from Prod.ext rfl e2.symm)).trans
      (congrArg Prod.fst e))
  exact Prod.ext e3 (e2.trans (by rw [e3, map_zero]; rfl))

omit [FiniteDimensional ℝ Λ] in
theorem ext_lift {I κ ν : Type} [Fintype I] [Fintype κ] {n S : ℕ} {L L' : List (Fn I)} {φ : ν → RealDomainComplexFunction I} (hE : Ext L φ L')
    (hL : ∀ f ∈ L, IsSmoothOfAllOrders f) (hφ : ∀ a, SmC (φ a)) (e : Fin n × I ↪ κ) (r : (κ → ℝ) → Λ)
    (hr : ∀ i a, ∃ l : Λ →L[ℝ] ℂ, ∀ x, φ a (x ∘ fun j => e (i, j)) = l (r x)) {H : κ → Fn κ} {P : Finset (κ → ℝ)}
    (hH : ∀ i, H i ∈ W (cop e L') ^ S) (hP : ∀ p ∈ P, (∀ i, H i p = 0) ∧ KhovanskiiBound.HasInvertibleJacobian H p) :
    ∃ F : (κ → ℝ) × Λ → κ → ℝ, IsChainPolynomialMap ((DL (cop e L)).ext Λ) S F ∧ ContDiff ℝ 1 (fun x => F (x, r x)) ∧
      ∀ x ∈ P, x ∈ Reg univ (fun x => F (x, r x)) ∧ F (x, r x) = 0 := by
  have sm := smooth_DL_of_sm (sm_of_mem_cop e (L := L') fun f hf k => by
    rcases hE f hf with u | ⟨a, rfl | rfl⟩
    exacts [hL f u k, Complex.reCLM.contDiff.comp (hφ a k), Complex.imCLM.contDiff.comp (hφ a k)])
  have pH := fun i => pol_of_W S _ (hH i)
  obtain ⟨F, f1, f2⟩ := isChainPolynomialMap_exists_lift (C := (DL (cop e L)).ext Λ) (fun x => (x, r x)) 1 (by
    rintro _ (⟨i, rfl⟩ | u)
    · exact ⟨_, .gen (Or.inl ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩), fun _ _ => rfl⟩
    obtain ⟨i, f, hf, rfl⟩ := mem_cop.1 u
    rcases hE f hf with u | ⟨a, rfl | rfl⟩
    · exact ⟨_, .gen (Or.inl ⟨_, Or.inr (mem_cop.2 ⟨i, f, u, rfl⟩), rfl⟩), fun _ _ => rfl⟩
    · exact (hr i a).elim fun l h => ⟨_, .gen (Or.inr ⟨Complex.reCLM.comp l, rfl⟩), fun x _ => congrArg Complex.re (h x)⟩
    · exact (hr i a).elim fun l h => ⟨_, .gen (Or.inr ⟨Complex.imCLM.comp l, rfl⟩), fun x _ => congrArg Complex.im (h x)⟩)
    (polV_pi (F := fun x i => H i x) pH)
  refine ⟨F, one_mul S ▸ f1, ?_⟩
  simp only [← f2 _ trivial]
  exact ⟨contDiffOn_univ.1 (isChainPolynomialMap_contDiffOn sm (polV_pi pH)), fun x hx =>
    ⟨⟨trivial, (reg_iff sm pH x).1 (hP x hx).2⟩, funext (hP x hx).1⟩⟩
end

theorem adj_holds : RegularZeroBoundAdjoinAlgebraic := by
  intro I _ _ L L' c b ν _ φ q hb h hL hν hφ hq h0 hD hE κ _ _ n e S H P h1 h2 h3 hH hP
  classical
  have a := p4 (hb.trans h1)
  have s : S * S * 2 + S + S ≤ S ^ 4 := by
    nlinarith [show S ^ 4 = S * S * (S * S) by ring, show 16 * 16 ≤ S * S by nlinarith]
  have sm := smooth_DL_of_sm (sm_of_mem_cop e hL)
  have cφ : ∀ w : Fin n × ν, ContDiff ℝ 1 fun x : κ → ℝ => φ w.2 (x ∘ fun j => e (w.1, j)) := fun w =>
    (hφ w.2 1).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)
  obtain ⟨F, f1, f2, f3⟩ := ext_lift hE hL hφ e (fun x (w : Fin n × ν) => φ w.2 (x ∘ fun j => e (w.1, j)))
    (fun i a => ⟨.proj (i, a), fun _ => rfl⟩) hH hP
  let D : Fin n × ν → Set (κ → ℝ) := fun w => (fun x => x ∘ fun j => e (w.1, j)) ⁻¹'
    {x | ∑ k ∈ Finset.range b, (k + 1) * q w.2 (k + 1) x * φ w.2 x ^ k ≠ 0}
  have oD : ∀ w, IsOpen (D w) := fun w => isOpen_ne_fun (continuous_finset_sum _ fun k _ => (continuous_const.mul
    (contDiffOn_univ.1 (isChainPolynomialMap_contDiffOn sm (polV_cop_of_hasComplexDegreeLe e w.1 (hq w.2 (k + 1))))).continuous).mul ((cφ w).continuous.pow k))
    continuous_const
  obtain ⟨y, hy⟩ := (many_dense rfl f2 (isOpen_iInter_of_finite oD) (dense_iInter_of_isOpen oD fun w => (hD w.2).preimage
    ((ContinuousLinearMap.pi fun j => (.proj (e (w.1, j)) : (κ → ℝ) →L[ℝ] ℝ)).isOpenMap
      (Injective.surjective_comp_right (e.injective.comp (Prod.mk_right_injective w.1))))) P f3 isOpen_univ
    fun _ _ => trivial).exists
  have mul := (K1_holds _ ((DL (cop e L)).ext (Fin n × ν → ℂ))).2.2.2.2.2.2
  have pw : ∀ w k, IsChainPolynomialMap ((DL (cop e L)).ext (Fin n × ν → ℂ)) k fun p => p.2 w ^ k := fun w k => by
    induction k with
    | zero => exact fun l => .congr (fun _ _ => congrArg l (pow_zero _)) (.const (l 1))
    | succ k ih => simpa only [pow_succ] using mul k 1 _ (fun p => p.2 w) ih fun l => .gen (Or.inr ⟨l.comp (.proj w), rfl⟩)
  refine (regular_zeros_le_of_algebraic_functions sm rfl (kh_copies_of_kc h hL e h1 h3 (2 ^ S) _ ?_) rfl (differentiable_pi.2 fun w => (cφ w).differentiable one_ne_zero)
    (p := fun p w => ∑ k ∈ Finset.range (b + 1), q w.2 k (p.1 ∘ fun j => e (w.1, j)) * p.2 w ^ k) (fun l => ?_)
    (fun x => funext fun w => h0 _ _) (polV_mono f1 (by omega)) (fun x hx τ u => funext fun w => ?_) hy).trans ?_
  · have := Nat.mul_le_mul h3 (hν.trans h1)
    simp only [finrank_pi_fintype, Complex.finrank_real_complex, finrank_self, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Fintype.card_prod, Fintype.card_fin]
    omega
  · refine .congr (fun p _ => ?_) (pol_sum Finset.univ fun w => pol_sum Finset.univ fun k : Fin (b + 1) =>
      (mul b k _ _ (fun l => pol_fst (polV_cop_of_hasComplexDegreeLe e w.1 (hq w.2 k) l)) (pw w k) (l.comp (.single ℝ (fun _ => ℂ) w))).mono (by omega))
    rw [← ContinuousLinearMap.sum_comp_single (L := l)]
    exact Finset.sum_congr rfl fun w _ => (congrArg _ (Finset.sum_range _)).trans (map_sum _ _ _)
  · have v := (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (b + 1)) => ((((hasDerivAt_id (0 : ℝ)).smul_const (τ w)).const_add
      (φ w.2 (x ∘ fun j => e (w.1, j)))).fun_pow k).const_mul (q w.2 k (x ∘ fun j => e (w.1, j)))).unique
        (hasDerivAt_pi.1 u w)
    refine (mul_eq_zero.1 (Eq.trans ?_ v)).resolve_left (mem_iInter.1 hx.2 w)
    rw [Finset.sum_range_succ', Finset.sum_mul]
    simp [mul_assoc, mul_left_comm]
  · exact (tw_le le_rfl (max_le le_rfl (by omega))).trans (tw_add c 1 S).le

end SiegelEffective.AV
