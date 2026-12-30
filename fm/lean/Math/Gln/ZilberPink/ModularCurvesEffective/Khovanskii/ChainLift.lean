import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.ChainPullback
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.ChainPolynomials

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K.ChainPolynomialLift

open Metric Set Module Filter Topology KhovanskiiArcs ChainPolynomialPullback ChainPolynomialAlgebra

theorem pol_lift {X Y : Type} {C : KhovanskiiChain X} {D : KhovanskiiChain Y} (φ : Y → X) (e : ℕ)
    (hG : ∀ h ∈ D.G, ∃ f, Pol C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) {d : ℕ} {h : Y → ℝ} (hh : Pol D d h) :
    ∃ f, Pol C (e * d) f ∧ ∀ y ∈ D.U, h y = f (φ y) := by
  induction hh with
  | const c => exact ⟨_, .const c, fun _ _ => rfl⟩
  | gen hg => rw [mul_one]; exact hG _ hg
  | add _ _ h1 h2 =>
    obtain ⟨f, hf, e1⟩ := h1
    obtain ⟨g, hg, e2⟩ := h2
    exact ⟨_, .add hf hg, fun y hy => by simp only [e1 y hy, e2 y hy]⟩
  | mul _ _ h1 h2 =>
    obtain ⟨f, hf, e1⟩ := h1
    obtain ⟨g, hg, e2⟩ := h2
    exact ⟨_, .mono (by rw [mul_add]) (.mul hf hg), fun y hy => by simp only [e1 y hy, e2 y hy]⟩
  | mono hle _ h1 =>
    obtain ⟨f, hf, e1⟩ := h1
    exact ⟨f, .mono (Nat.mul_le_mul_left _ hle) hf, e1⟩
  | congr he _ h1 =>
    obtain ⟨f, hf, e1⟩ := h1
    exact ⟨f, hf, fun y hy => (he y hy).trans (e1 y hy)⟩

theorem isChainPolynomialMap_exists_lift {X Y V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {C : KhovanskiiChain X} {D : KhovanskiiChain Y} (φ : Y → X) (e : ℕ)
    (hG : ∀ h ∈ D.G, ∃ f, Pol C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) {d : ℕ} {F : Y → V} (hF : IsChainPolynomialMap D d F) :
    ∃ F', IsChainPolynomialMap C (e * d) F' ∧ ∀ y ∈ D.U, F y = F' (φ y) := by
  let B := Module.finBasis ℝ V
  choose f hf he using fun i => pol_lift φ e hG (hF (co B i))
  refine ⟨fun x => ∑ i, f i x • B i, fun l => ?_, fun y hy => ?_⟩
  · refine .congr (fun x _ => ?_) (pol_sum Finset.univ fun i => chainPolynomial_const_mul (hf i) (l (B i)))
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  · conv_lhs => rw [← B.sum_repr (F y)]
    exact Finset.sum_congr rfl fun i _ => by rw [← he i y hy]; rfl

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ Y] in
theorem cnt_pull {C : KhovanskiiChain X} {D : KhovanskiiChain Y} (φ : Y → X) (e d n : ℕ) (hC : Smooth C) (hD : IsOpen D.U)
    (hm : MapsTo φ D.U C.U) (hi : InjOn φ D.U)
    (hφ : ∀ y ∈ D.U, DifferentiableAt ℝ φ y ∧ Function.Bijective (fderiv ℝ φ y))
    (hG : ∀ h ∈ D.G, ∃ f, Pol C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) (h : Cnt C (e * d) n) : Cnt D d n := by
  classical
  intro V _ _ _ F hF Z hZ
  obtain ⟨F', hF', he⟩ := isChainPolynomialMap_exists_lift φ e hG hF
  rw [← Finset.card_image_of_injOn (f := φ) fun a ha b hb => hi (hZ a ha).1 (hZ b hb).1]
  refine h V F' hF' _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨h1, h2, h3⟩ := hZ y hy
  refine ⟨hm h1, (he y h1).symm.trans h2, ?_⟩
  have e1 := (((isChainPolynomialMap_differentiableAt K1_holds hC hF' (hm h1)).hasFDerivAt.comp y
    (hφ y h1).1.hasFDerivAt).congr_of_eventuallyEq (f₁ := F) (mem_of_superset (hD.mem_nhds h1) he)).fderiv
  rw [e1] at h3
  exact (Function.Bijective.of_comp_iff (⇑(fderiv ℝ F' (φ y))) (hφ y h1).2).1 h3

theorem pol_fst {X W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {C : KhovanskiiChain X} {d : ℕ} {f : X → ℝ}
    (h : Pol C d f) : Pol (C.ext W) d (fun p => f p.1) :=
  pol_pull (C := C) (D := C.ext W) Prod.fst (fun _ hp => hp.1) (fun g hg => Or.inl ⟨g, hg, rfl⟩) h

theorem hasKhovanskiiBound_pullback {C : KhovanskiiChain X} {D : KhovanskiiChain Y} {b : ℕ → ℕ} (φ : Y → X) (e : ℕ) (he : 1 ≤ e) (hC : Smooth C)
    (hD : IsOpen D.U) (hm : MapsTo φ D.U C.U) (hi : InjOn φ D.U)
    (hφ : ∀ y ∈ D.U, DifferentiableAt ℝ φ y ∧ Function.Bijective (fderiv ℝ φ y))
    (hG : ∀ h ∈ D.G, ∃ f, Pol C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) (h : HasKhovanskiiBound C b) :
    HasKhovanskiiBound D (fun M => b (e * M)) := by
  intro M W _ _ _ hM
  rcases D.U.eq_empty_or_nonempty with h0 | ⟨y₀, hy₀⟩
  · intro V _ _ _ F _ Z hZ
    rw [Finset.eq_empty_of_forall_notMem (s := Z) fun x hx => by
      have := (hZ x hx).1.1; rw [h0] at this; exact this]
    exact Nat.zero_le _
  have hd : finrank ℝ Y = finrank ℝ X :=
    (LinearEquiv.ofBijective (fderiv ℝ φ y₀).toLinearMap (hφ y₀ hy₀).2).finrank_eq
  refine cnt_pull (C := C.ext W) (D := D.ext W) (Prod.map φ id) e M _ (smooth_ext hC)
    (hD.prod isOpen_univ) (fun p hp => ⟨hm hp.1, mem_univ _⟩)
    (fun p hp q hq hpq => Prod.ext (hi hp.1 hq.1 (congrArg Prod.fst hpq)) (Prod.ext_iff.1 hpq).2)
    (fun p hp => ?_) ?_ (h (e * M) W (by nlinarith))
  · have := (hφ p.1 hp.1).1.hasFDerivAt.prodMap p (hasFDerivAt_id p.2)
    refine ⟨this.differentiableAt, ?_⟩
    rw [this.fderiv]
    exact (hφ p.1 hp.1).2.prodMap Function.bijective_id
  · rintro _ (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
    · obtain ⟨f, hf, e1⟩ := hG g hg
      exact ⟨_, pol_fst hf, fun p hp => e1 _ hp.1⟩
    · exact ⟨_, .mono he (.gen (Or.inr ⟨l, rfl⟩)), fun _ _ => rfl⟩

theorem hasKhovanskiiBound_ext {C : KhovanskiiChain X} {b : ℕ → ℕ} (hC : Smooth C) (h : HasKhovanskiiBound C b) : HasKhovanskiiBound (C.ext Y) b := by
  intro M W _ _ _ hM
  let φ := ContinuousLinearEquiv.prodAssoc ℝ X Y W
  refine cnt_pull (C := C.ext (Y × W)) (D := (C.ext Y).ext W) φ 1 M _ (smooth_ext hC)
    (smooth_ext (smooth_ext hC)).1 (fun p hp => ⟨hp.1.1, mem_univ _⟩) φ.injective.injOn
    (fun p _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact φ.bijective⟩) ?_ ?_
  · rintro _ (⟨_, (⟨g, hg, rfl⟩ | ⟨l, rfl⟩), rfl⟩ | ⟨l, rfl⟩)
    · exact ⟨_, .gen (Or.inl ⟨g, hg, rfl⟩), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr ⟨l.comp (.fst ℝ Y W), rfl⟩), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr ⟨l.comp (.snd ℝ Y W), rfl⟩), fun _ _ => rfl⟩
  · rw [one_mul]
    exact h M (Y × W) (by rw [finrank_prod] at hM ⊢; omega)

theorem cnt_of_hasKhovanskiiBound {C : KhovanskiiChain X} {b : ℕ → ℕ} (hC : Smooth C) (h : HasKhovanskiiBound C b) (M : ℕ) (hM : finrank ℝ X ≤ M) :
    Cnt C M (b M) := by
  let φ := ContinuousLinearMap.inl ℝ X (Fin 0 → ℝ)
  have hb : Function.Bijective φ :=
    ⟨fun _ _ h => congrArg Prod.fst h, fun p => ⟨p.1, Prod.ext rfl (Subsingleton.elim _ _)⟩⟩
  refine cnt_pull (C := C.ext (Fin 0 → ℝ)) (D := C) φ 1 M _ (smooth_ext hC) hC.1
    (fun p hp => ⟨hp, mem_univ _⟩) hb.1.injOn
    (fun p _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact hb⟩)
    (fun g hg => ⟨_, .gen (Or.inl ⟨g, hg, rfl⟩), fun _ _ => rfl⟩) ?_
  rw [one_mul]
  exact h M _ (by simpa using hM)

omit [FiniteDimensional ℝ X] in
theorem hasKhovanskiiBound_of_subset {C D : KhovanskiiChain X} {b : ℕ → ℕ} (hU : D.U = C.U) (hG : D.G ⊆ C.G) (h : HasKhovanskiiBound C b) : HasKhovanskiiBound D b := by
  intro M W _ _ _ hM V _ _ _ F hF Z hZ
  refine h M W hM V F (fun l => pol_le (C := D.ext W) (C' := C.ext W)
    (fun p hp => ⟨hU ▸ hp.1, hp.2⟩) ?_ (hF l)) Z fun x hx =>
      ⟨⟨hU ▸ (hZ x hx).1.1, mem_univ _⟩, (hZ x hx).2⟩
  rintro _ (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
  · exact Or.inl ⟨g, hG hg, rfl⟩
  · exact Or.inr ⟨l, rfl⟩

omit [FiniteDimensional ℝ X] in
theorem hasKhovanskiiBound_of_cover {C : KhovanskiiChain X} {b : ℕ → ℕ} (n : ℕ) (O : Fin n → Set X) (hO : C.U ⊆ ⋃ i, O i)
    (h : ∀ i, HasKhovanskiiBound ⟨C.U ∩ O i, C.G⟩ b) : HasKhovanskiiBound C (fun M => n * b M) := by
  classical
  intro M W _ _ _ hM V _ _ _ F hF Z hZ
  have hsub : Z ⊆ Finset.univ.biUnion fun i => Z.filter fun p => p.1 ∈ O i := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hO (hZ p hp).1.1)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hp, hi⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc _ ≤ ∑ _i : Fin n, b M := Finset.sum_le_sum fun i _ =>
        h i M W hM V F (fun l => pol_le (C := C.ext W) (C' := (⟨C.U ∩ O i, C.G⟩ : KhovanskiiChain X).ext W)
          (fun p hp => ⟨hp.1.1, hp.2⟩) (fun _ hg => hg) (hF l)) _ fun p hp =>
          ⟨⟨⟨(hZ p (Finset.mem_filter.1 hp).1).1.1, (Finset.mem_filter.1 hp).2⟩, mem_univ _⟩,
            (hZ p (Finset.mem_filter.1 hp).1).2⟩
    _ = _ := by simp

theorem subst {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {C : KhovanskiiChain X}
    (r : X → ℂ) {e : ℕ} {F : X → V} (hF : IsChainPolynomialMap (C.adj r) e F) :
    ∃ F' : X × ℂ → V, IsChainPolynomialMap (C.ext ℂ) e F' ∧ ∀ x ∈ C.U, F x = F' (x, r x) := by
  have := isChainPolynomialMap_exists_lift (C := C.ext ℂ) (D := C.adj r) (fun x => (x, r x)) 1 (by
    rintro g (rfl | rfl | hg)
    · exact ⟨_, .gen (Or.inr ⟨Complex.reCLM, rfl⟩), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr ⟨Complex.imCLM, rfl⟩), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inl ⟨g, hg, rfl⟩), fun _ _ => rfl⟩) hF
  rwa [one_mul] at this

theorem cnt_adj {C : KhovanskiiChain X} {d n : ℕ} (hC : Smooth C) (r : X → ℂ) (p : X × ℂ → ℂ)
    (hr : ∀ x ∈ C.U, DifferentiableAt ℝ r x) (hp : IsChainPolynomialMap (C.ext ℂ) d p)
    (hpr : ∀ x ∈ C.U, p (x, r x) = 0 ∧ Function.Bijective (fderiv ℝ (fun y => p (x, y)) (r x)))
    (h : Cnt (C.ext ℂ) d n) : Cnt (C.adj r) d n := by
  classical
  intro V _ _ _ F hF Z hZ
  obtain ⟨F', hF', he⟩ := subst r hF
  rw [← Finset.card_image_of_injective Z (f := fun x => (x, r x)) fun _ _ h => congrArg Prod.fst h]
  refine h (V × ℂ) _ (isChainPolynomialMap_prod hF' hp) _ fun q hq => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨h1, h2, h3⟩ := hZ x hx
  have hU : (x, r x) ∈ (C.ext ℂ).U := ⟨h1, mem_univ _⟩
  refine ⟨hU, Prod.ext ((he x h1).symm.trans h2) (hpr x h1).1, ?_⟩
  have dF := (isChainPolynomialMap_differentiableAt K1_holds (smooth_ext hC) hF' hU).hasFDerivAt
  have dp := (isChainPolynomialMap_differentiableAt K1_holds (smooth_ext hC) hp hU).hasFDerivAt
  have dι : HasFDerivAt (fun x => (x, r x)) ((ContinuousLinearMap.id ℝ X).prod (fderiv ℝ r x)) x :=
    (hasFDerivAt_id x).prodMk (hr x h1).hasFDerivAt
  have hnh := hC.1.mem_nhds h1
  have e1 := ((dF.comp x dι).congr_of_eventuallyEq (f₁ := F) (mem_of_superset hnh he)).fderiv
  have e2 := ((dp.comp x dι).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℂ))
    (mem_of_superset hnh fun y hy => (hpr y hy).1.symm)).unique (hasFDerivAt_const 0 x)
  have e3 : fderiv ℝ (fun y => p (x, y)) (r x) = _ :=
    (HasFDerivAt.comp (r x) (f := fun y : ℂ => (x, y)) dp (hasFDerivAt_prodMk_right x _)).fderiv
  have hinj : Function.Injective (fderiv ℝ (fun q => (F' q, p q)) (x, r x)) := by
    rw [(dF.prodMk dp).fderiv, injective_iff_map_eq_zero]
    rintro ⟨z, y⟩ hζ
    have k1 : fderiv ℝ p (x, r x) (z, fderiv ℝ r x z) = 0 := DFunLike.congr_fun e2 z
    have k2 : fderiv ℝ p (x, r x) (z, y) = 0 := congrArg Prod.snd hζ
    rw [show (z, y) = (z, fderiv ℝ r x z) + (0, y - fderiv ℝ r x z) by simp, map_add, k1,
      zero_add] at k2
    have k4 : y = fderiv ℝ r x z := sub_eq_zero.1 ((hpr x h1).2.1 (by rw [e3, map_zero]; exact k2))
    have k5 : z = 0 := h3.1 (by
      rw [e1, map_zero]
      have := congrArg Prod.fst hζ
      rw [k4] at this
      exact this)
    rw [k4, k5, map_zero]; rfl
  have hV : finrank ℝ X = finrank ℝ V :=
    (LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap h3).finrank_eq
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (fun q => (F' q, p q)) (x, r x)).toLinearMap)
    (by rw [finrank_prod, finrank_prod, hV])).1 hinj⟩

theorem hasKhovanskiiBound_adj {C : KhovanskiiChain X} {b : ℕ → ℕ} {e : ℕ} (hC : Smooth C) (r : X → ℂ) (p : X × ℂ → ℂ)
    (hr : ContDiffOn ℝ 1 r C.U) (hp : IsChainPolynomialMap (C.ext ℂ) e p)
    (hpr : ∀ x ∈ C.U, p (x, r x) = 0 ∧ Function.Bijective (fderiv ℝ (fun y => p (x, y)) (r x)))
    (h : HasKhovanskiiBound C b) : HasKhovanskiiBound (C.adj r) (fun M => b (M + e + 2)) := by
  intro M W _ _ _ hM V _ _ _ F hF Z hZ
  refine cnt_adj (C := C.ext W) (d := M + e + 2) (smooth_ext hC) (fun q => r q.1)
    (fun q => p (q.1.1, q.2)) (fun q hq => ((hr.differentiableOn one_ne_zero).differentiableAt
      (hC.1.mem_nhds hq.1)).comp q differentiableAt_fst) (fun l => .mono (d := e) (by omega) ?_)
    (fun q hq => hpr q.1 hq.1) (hasKhovanskiiBound_ext hC h _ ℂ (by
      rw [finrank_prod, Complex.finrank_real_complex]; omega)) V F (fun l => .mono (d := M) (by omega) ?_) Z hZ
  · refine pol_pull (C := C.ext ℂ) (D := (C.ext W).ext ℂ) (fun q => (q.1.1, q.2))
      (fun q hq => ⟨hq.1.1, mem_univ _⟩) ?_ (hp l)
    rintro _ (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl ⟨_, Or.inl ⟨g, hg, rfl⟩, rfl⟩
    · exact Or.inr ⟨l, rfl⟩
  · refine pol_le (C := (C.adj r).ext W) (C' := (C.ext W).adj fun q => r q.1) (fun _ hq => hq) ?_ (hF l)
    rintro _ (⟨_, (rfl | rfl | hg), rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨_, hg, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))

theorem bij_of_deriv {f : ℂ → ℂ} {w y : ℂ} (h : HasDerivAt f w y) (hw : w ≠ 0) :
    Function.Bijective (fderiv ℝ f y) := by
  have : ⇑(fderiv ℝ f y) = fun z => z * w := by
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]; funext z; simp
  rw [this]
  exact (Equiv.mulRight₀ w hw).bijective

theorem hasKhovanskiiBound_loc {C : KhovanskiiChain X} {b : ℕ → ℕ} {e : ℕ} (hC : Smooth C) {g : X → ℝ} (hg : Pol C e g)
    (h : HasKhovanskiiBound C b) : HasKhovanskiiBound (C.loc g) (fun M => b (M + e + 3)) := by
  have hL := smooth_loc hC (pol_contDiffOn hC hg)
  let Cg : KhovanskiiChain X := ⟨(C.loc g).U, C.G⟩
  have hS : Smooth Cg := ⟨hL.1, fun f hf => hL.2 f (Or.inr hf)⟩
  have h1 : HasKhovanskiiBound Cg (fun M => b (1 * M)) := hasKhovanskiiBound_pullback (C := C) (D := Cg) id 1 le_rfl hC hL.1
    (fun _ hx => hx.1) (injOn_id _)
    (fun y _ => ⟨differentiableAt_id, by rw [fderiv_id]; exact Function.bijective_id⟩)
    (fun f hf => ⟨f, .gen hf, fun _ _ => rfl⟩) h
  have hg' : Pol (Cg.ext ℂ) e (fun q => g q.1) :=
    pol_fst (pol_le (C := C) (C' := Cg) (fun _ hx => hx.1) (fun _ hf => hf) hg)
  have h2 := hasKhovanskiiBound_adj (e := e + 1) hS (fun x => (((g x)⁻¹ : ℝ) : ℂ)) (fun q => (g q.1 : ℂ) * q.2 - 1)
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hL.2 _ (Or.inl rfl)))
    ((isChainPolynomialMap_iff_pol_re_im _ _).2 ⟨.congr (fun q _ => by simp [sub_eq_add_neg])
        (.add (.mul hg' (.gen (Or.inr ⟨Complex.reCLM, rfl⟩))) (.mono (Nat.zero_le _) (.const (-1)))),
      .congr (fun q _ => by simp) (.mul hg' (.gen (Or.inr ⟨Complex.imCLM, rfl⟩)))⟩)
    (fun x hx => by
      have hx' : (g x : ℂ) ≠ 0 := by exact_mod_cast hx.2
      refine ⟨by simp [hx'], bij_of_deriv (w := g x) ?_ hx'⟩
      exact (((hasDerivAt_id _).const_mul (g x : ℂ)).sub_const 1).congr_deriv (mul_one _)) h1
  have e1 : (fun M => b (M + e + 3)) = fun M => b (1 * (M + (e + 1) + 2)) := by
    funext M; congr 1; omega
  rw [e1]
  refine hasKhovanskiiBound_of_subset (C := Cg.adj fun x => (((g x)⁻¹ : ℝ) : ℂ)) rfl ?_ h2
  rintro f (rfl | hf)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr hf)

end ModularCurvesEffective.K.ChainPolynomialLift

namespace ModularCurvesEffective.K

open ChainPolynomialLift

theorem K2a_holds : K2a := fun _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun φ e he hC hD hm hi hφ hG h => hasKhovanskiiBound_pullback φ e he hC hD hm hi hφ hG h, hasKhovanskiiBound_ext, cnt_of_hasKhovanskiiBound, hasKhovanskiiBound_of_cover⟩

theorem K2b_holds : K2b := fun _ _ _ _ _ _ _ hC =>
  ⟨fun r p hr hp hpr h => hasKhovanskiiBound_adj hC r p hr hp hpr h, fun _ hg h => hasKhovanskiiBound_loc hC hg h,
    fun r _ _ _ _ _ hF => subst r hF⟩

end ModularCurvesEffective.K
