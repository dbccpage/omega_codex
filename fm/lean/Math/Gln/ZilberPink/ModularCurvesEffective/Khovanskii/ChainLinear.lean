import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.ChainLift

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K.ChainPolynomialLift

open Metric Set Module Filter Topology KhovanskiiArcs ChainPolynomialPullback ChainPolynomialAlgebra

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem cpt_le {K : Set X} (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) (R : ℝ) :
    IsCompact {x | x ∈ K ∧ f x ≤ R} :=
  hK.of_isClosed_subset (hK.isClosed.isClosed_le hf continuousOn_const) fun _ hx => hx.1

theorem nice_loc {C : KhovanskiiChain X} {α e : ℕ} {ξ : X → X →L[ℝ] X} (h : Nice C α ξ) {g : X → ℝ}
    (hg : Pol C e g) : Nice (C.loc g) (α + e + 2) ξ := by
  have hS := h.smooth
  obtain ⟨ρ, h1, h2, h3⟩ := h.existsProperExhaustion
  have hi : Pol (C.loc g) 1 (fun x => (g x)⁻¹) := .gen (Or.inl rfl)
  refine ⟨smooth_loc hS (pol_contDiffOn hS hg), fun x hx => h.bij x hx.1, ?_,
    ⟨fun x => ρ x + (g x)⁻¹ * (g x)⁻¹, .add (.mono (by omega) (pol_loc g h1))
      (.mono (by omega) (.mul hi hi)), fun x hx => add_nonneg (h2 x hx.1) (mul_self_nonneg _),
      fun R => ?_⟩, fun x hx ζ hζ => ?_⟩
  · rintro f (rfl | hf) v
    · refine .congr (fun x hx => ?_) (.mono (by omega)
        (chainPolynomial_const_mul (.mul (.mul hi hi) (pol_loc g (pol_frame h hg v))) (-1)))
      have := ((hasDerivAt_inv hx.2).comp_hasFDerivAt x (pol_differentiableAt hS hg hx.1).hasFDerivAt).fderiv
      show fderiv ℝ ((fun y => y⁻¹) ∘ g) x _ = _
      rw [this]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, sq, mul_inv]
      ring
    · exact .mono (by omega) (pol_loc g (h.frame f hf v))
  · have hc : ContinuousOn (fun x => 1 - g x * g x * (R - ρ x)) {x | x ∈ C.U ∧ ρ x ≤ R} :=
      (continuousOn_const.sub (((pol_contDiffOn hS hg).continuousOn.mul (pol_contDiffOn hS hg).continuousOn).mul
        (continuousOn_const.sub (pol_contDiffOn hS h1).continuousOn))).mono fun x hx => hx.1
    convert cpt_le (h3 R) hc 0 using 1
    ext x
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      have e1 : g x * g x * ((g x)⁻¹ * (g x)⁻¹) = 1 := by field_simp
      have := mul_self_nonneg (g x)⁻¹
      have := mul_self_nonneg (g x)
      exact ⟨⟨a, by linarith⟩, by nlinarith⟩
    · rintro ⟨⟨a, b⟩, c⟩
      have hb : g x ≠ 0 := fun h0 => by rw [h0] at c; norm_num at c
      have e1 : (g x)⁻¹ * (g x)⁻¹ * (g x * g x) = 1 := by field_simp
      have e2 := mul_self_nonneg (g x)⁻¹
      refine ⟨⟨a, hb⟩, ?_⟩
      have e3 := mul_le_mul_of_nonneg_left (show 1 ≤ g x * g x * (R - ρ x) by linarith) e2
      rw [← mul_assoc, e1] at e3
      show ρ x + (g x)⁻¹ * (g x)⁻¹ ≤ R
      linarith
  · obtain ⟨f, hf, hf'⟩ := h.sep x hx.1 ζ hζ
    exact ⟨f, Or.inr hf, hf'⟩

theorem isFirstIntegral_loc {C : KhovanskiiChain X} {α α' K : ℕ} {ξ : X → X →L[ℝ] X} {c : X → ℂ} (h : IsFirstIntegral C α ξ K c) (g : X → ℝ)
    (hα : α ≤ α') : IsFirstIntegral (C.loc g) α' ξ K c := by
  obtain ⟨μ, A, k, f, h1, h2, h3, h4, h5, h6⟩ := (isFirstIntegral_mono h hα).ex
  exact ⟨h.diff.mono fun _ hx => hx.1, μ, A, k, f, h1, h2.mono fun _ hx => hx.1, fun x hx => h3 x hx.1,
    fun e l => pol_loc g (h4 e l), fun i => ⟨pol_loc g (h5 i).1, fun x hx => (h5 i).2 x hx.1⟩,
    fun x hx => h6 x hx.1⟩

theorem pol_p1 {X Y : Type} {C : KhovanskiiChain X} {D : KhovanskiiChain Y} {d : ℕ} {f : X → ℝ} (h : Pol C d f) :
    Pol (C.prod D) d (fun p => f p.1) :=
  pol_pull (C := C) (D := C.prod D) Prod.fst (fun _ hp => hp.1) (fun g hg => Or.inl ⟨g, hg, rfl⟩) h

theorem pol_p2 {X Y : Type} {C : KhovanskiiChain X} {D : KhovanskiiChain Y} {d : ℕ} {f : Y → ℝ} (h : Pol D d f) :
    Pol (C.prod D) d (fun p => f p.2) :=
  pol_pull (C := D) (D := C.prod D) Prod.snd (fun _ hp => hp.2) (fun g hg => Or.inr ⟨g, hg, rfl⟩) h

theorem fd1 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X → V} {p : X × Y}
    (h : DifferentiableAt ℝ f p.1) (ζ : X × Y) :
    fderiv ℝ (fun q : X × Y => f q.1) p ζ = fderiv ℝ f p.1 ζ.1 :=
  DFunLike.congr_fun (h.hasFDerivAt.comp p hasFDerivAt_fst).fderiv ζ

theorem fd2 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Y → V} {p : X × Y}
    (h : DifferentiableAt ℝ f p.2) (ζ : X × Y) :
    fderiv ℝ (fun q : X × Y => f q.2) p ζ = fderiv ℝ f p.2 ζ.2 :=
  DFunLike.congr_fun (h.hasFDerivAt.comp p hasFDerivAt_snd).fderiv ζ

theorem nice_prod {C : KhovanskiiChain X} {D : KhovanskiiChain Y} {α : ℕ} {ξ : X → X →L[ℝ] X} {η : Y → Y →L[ℝ] Y}
    (h : Nice C α ξ) (h' : Nice D α η) : Nice (C.prod D) α (fun p => (ξ p.1).prodMap (η p.2)) := by
  have hS := smooth_prod h.smooth h'.smooth
  obtain ⟨ρ, h1, h2, h3⟩ := h.existsProperExhaustion
  obtain ⟨ρ', k1, k2, k3⟩ := h'.existsProperExhaustion
  have hP : Pol (C.prod D) α (fun p => ρ p.1 + ρ' p.2) := .add (pol_p1 h1) (pol_p2 k1)
  refine ⟨hS, fun p hp => (h.bij _ hp.1).prodMap (h'.bij _ hp.2), ?_,
    ⟨_, hP, fun p hp => add_nonneg (h2 _ hp.1) (k2 _ hp.2), fun R => ?_⟩, fun p hp ζ hζ => ?_⟩
  · rintro _ (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) v
    · exact .congr (fun p hp => fd1 (pol_differentiableAt h.smooth (.gen hg) hp.1) _) (pol_p1 (h.frame g hg v.1))
    · exact .congr (fun p hp => fd2 (pol_differentiableAt h'.smooth (.gen hg) hp.2) _) (pol_p2 (h'.frame g hg v.2))
  · convert cpt_le ((h3 R).prod (k3 R)) ((pol_contDiffOn hS hP).continuousOn.mono
      fun p hp => ⟨hp.1.1, hp.2.1⟩) R using 1
    ext p
    constructor
    · rintro ⟨a, b⟩
      have := h2 _ a.1
      have := k2 _ a.2
      exact ⟨⟨⟨a.1, by linarith⟩, ⟨a.2, by linarith⟩⟩, b⟩
    · rintro ⟨a, b⟩
      exact ⟨⟨a.1.1, a.2.1⟩, b⟩
  · by_cases h0 : ζ.1 = 0
    · obtain ⟨g, hg, hg'⟩ := h'.sep _ hp.2 ζ.2 fun h => hζ (Prod.ext h0 h)
      exact ⟨_, Or.inr ⟨g, hg, rfl⟩, by rwa [fd2 (pol_differentiableAt h'.smooth (.gen hg) hp.2)]⟩
    · obtain ⟨g, hg, hg'⟩ := h.sep _ hp.1 ζ.1 h0
      exact ⟨_, Or.inl ⟨g, hg, rfl⟩, by rwa [fd1 (pol_differentiableAt h.smooth (.gen hg) hp.1)]⟩

theorem isFirstIntegral_prod_snd {C : KhovanskiiChain X} {D : KhovanskiiChain Y} {α K : ℕ} (ξ : X → X →L[ℝ] X) {η : Y → Y →L[ℝ] Y}
    (hD : Smooth D) {c : Y → ℂ} (h : IsFirstIntegral D α η K c) :
    IsFirstIntegral (C.prod D) α (fun p => (ξ p.1).prodMap (η p.2)) K (fun p => c p.2) := by
  obtain ⟨μ, A, k, f, h1, h2, h3, h4, h5, h6⟩ := h.ex
  refine ⟨h.diff.comp contDiff_snd.contDiffOn fun p hp => hp.2, fun p => μ p.2,
    fun p => (A p.2).comp (.snd ℝ X Y), k, fun i p => f i p.2, h1,
    h2.comp differentiable_snd.differentiableOn fun p hp => hp.2, fun p hp => ⟨(h3 _ hp.2).1, fun ζ => ?_⟩,
    fun e l => pol_p2 (h4 e.2 l), fun i => ⟨pol_p2 (h5 i).1, fun p hp => (h5 i).2 _ hp.2⟩,
    fun p hp ζ => ?_⟩
  · rw [fd2 ((h.diff.differentiableOn one_ne_zero).differentiableAt (hD.1.mem_nhds hp.2))]
    exact (h3 _ hp.2).2 _
  · rw [fd2 (h2.differentiableAt (hD.1.mem_nhds hp.2))]
    simp only [fun i => fd2 (X := X) (p := p) (pol_differentiableAt hD (h5 i).1 hp.2) ζ]
    exact h6 _ hp.2 _

def lin (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : KhovanskiiChain Y :=
  ⟨univ, {h | ∃ l : Y →L[ℝ] ℝ, h = l}⟩

theorem ext_eq {X : Type} (C : KhovanskiiChain X) : C.ext Y = C.prod (lin Y) := by
  unfold KhovanskiiChain.ext KhovanskiiChain.prod lin
  congr 1
  ext h
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨l, rfl⟩; exact ⟨l, ⟨l, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨l, rfl⟩, rfl⟩; exact ⟨l, rfl⟩

theorem nice_lin [FiniteDimensional ℝ Y] {α : ℕ} (hα : 2 ≤ α) :
    Nice (lin Y) α (fun _ => ContinuousLinearMap.id ℝ Y) := by
  let B := Module.finBasis ℝ Y
  haveI := FiniteDimensional.proper_real Y
  refine ⟨⟨isOpen_univ, ?_⟩, fun _ _ => Function.bijective_id, ?_,
    ⟨fun y => ∑ i, co B i y * co B i y, .mono hα (pol_sum _ fun i =>
      Pol.mul (C := lin Y) (.gen ⟨co B i, rfl⟩) (.gen ⟨co B i, rfl⟩)),
      fun y _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _, fun R => ?_⟩, fun y _ ζ hζ => ?_⟩
  · rintro _ ⟨l, rfl⟩; exact l.contDiff.contDiffOn
  · rintro _ ⟨l, rfl⟩ v
    exact .congr (fun y _ => by rw [l.fderiv]; rfl) (.mono (Nat.zero_le _) (.const (l v)))
  · convert cpt_le (isCompact_closedBall (0 : Y) (∑ i, (1 + R) * ‖B i‖))
      (f := fun y => ∑ i, co B i y * co B i y) (by fun_prop) R using 1
    ext y
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨mem_univ _, h.2⟩⟩
    rw [mem_closedBall_zero_iff, ← B.sum_repr y]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs, ← co_apply]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 : co B i y * co B i y ≤ R := le_trans (Finset.single_le_sum
      (f := fun i => co B i y * co B i y) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)) h.2
    rw [abs_le]; constructor <;> nlinarith
  · obtain ⟨j, hj⟩ : ∃ j, B.repr ζ j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hζ (B.ext_elem fun i => by simpa using hc i)
    exact ⟨_, ⟨co B j, rfl⟩, by rw [(co B j).fderiv]; exact hj⟩

theorem nice_adj {C : KhovanskiiChain X} {α : ℕ} {ξ : X → X →L[ℝ] X} (r : X → ℂ) (h : Nice C α ξ)
    (hr : ContDiffOn ℝ 1 r C.U) (hf : ∀ e, IsChainPolynomialMap (C.adj r) α (fun x => fderiv ℝ r x (ξ x e))) :
    Nice (C.adj r) α ξ := by
  have up : ∀ {d f}, Pol C d f → Pol (C.adj r) d f := fun hp =>
    pol_le (C := C) (C' := C.adj r) (fun _ hx => hx) (fun _ hg => Or.inr (Or.inr hg)) hp
  obtain ⟨ρ, h1, h2⟩ := h.existsProperExhaustion
  have hl : ∀ (l : ℂ →L[ℝ] ℝ) v, Pol (C.adj r) α fun x => fderiv ℝ (fun x => l (r x)) x (ξ x v) :=
    fun l v => .congr (fun x hx => DFunLike.congr_fun (l.hasFDerivAt.comp x
      ((hr.differentiableOn one_ne_zero).differentiableAt
        (h.smooth.1.mem_nhds hx)).hasFDerivAt).fderiv _) (hf v l)
  refine ⟨⟨h.smooth.1, ?_⟩, h.bij, ?_, ⟨ρ, up h1, h2⟩, fun x hx ζ hζ => ?_⟩
  · rintro g (rfl | rfl | hg)
    · exact Complex.reCLM.contDiff.comp_contDiffOn hr
    · exact Complex.imCLM.contDiff.comp_contDiffOn hr
    · exact h.smooth.2 g hg
  · rintro g (rfl | rfl | hg) v
    · exact hl Complex.reCLM v
    · exact hl Complex.imCLM v
    · exact up (h.frame g hg v)
  · obtain ⟨f, hf, hf'⟩ := h.sep x hx ζ hζ
    exact ⟨f, Or.inr (Or.inr hf), hf'⟩

theorem nice_pos {C : KhovanskiiChain X} {α e : ℕ} {ξ : X → X →L[ℝ] X} {g : X → ℝ} (hC : Smooth C) (hg : Pol C e g)
    (h : Nice (C.loc g) α ξ) : Nice ⟨{x | x ∈ C.U ∧ 0 < g x}, (C.loc g).G⟩ α ξ := by
  have sub : {x | x ∈ C.U ∧ 0 < g x} ⊆ (C.loc g).U := fun x hx => ⟨hx.1, hx.2.ne'⟩
  have dn : ∀ {d f}, Pol (C.loc g) d f → Pol ⟨{x | x ∈ C.U ∧ 0 < g x}, (C.loc g).G⟩ d f := fun hp =>
    pol_le (C := C.loc g) (C' := ⟨{x | x ∈ C.U ∧ 0 < g x}, (C.loc g).G⟩) sub (fun _ hf => hf) hp
  obtain ⟨ρ, h1, h2, h3⟩ := h.existsProperExhaustion
  refine ⟨⟨(pol_contDiffOn hC hg).continuousOn.isOpen_inter_preimage hC.1 (isOpen_Ioi (a := (0 : ℝ))),
    fun f hf => (h.smooth.2 f hf).mono sub⟩, fun x hx => h.bij x (sub hx),
    fun f hf v => dn (h.frame f hf v), ⟨ρ, dn h1, fun x hx => h2 x (sub hx), fun R => ?_⟩,
    fun x hx => h.sep x (sub hx)⟩
  convert cpt_le (h3 R) (f := fun x => -g x) ((pol_contDiffOn hC hg).continuousOn.neg.mono
    fun x hx => hx.1.1) 0 using 1
  ext x
  exact ⟨fun a => ⟨⟨sub a.1, a.2⟩, neg_nonpos.2 a.1.2.le⟩,
    fun a => ⟨⟨a.1.1.1, lt_of_le_of_ne (neg_nonpos.1 a.2) a.1.1.2.symm⟩, a.1.2⟩⟩

theorem hasKhovanskiiBound_mono {C : KhovanskiiChain X} {b b' : ℕ → ℕ} (hb : ∀ M, b M ≤ b' M) (h : HasKhovanskiiBound C b) : HasKhovanskiiBound C b' :=
  fun M W _ _ _ hM V _ _ _ F hF Z hZ => (h M W hM V F hF Z hZ).trans (hb M)

end ModularCurvesEffective.K.ChainPolynomialLift

namespace ModularCurvesEffective.K

open Set KhovanskiiArcs ChainPolynomialPullback ChainPolynomialAlgebra ChainPolynomialLift

theorem K2c_holds : K2c := fun _ _ _ _ _ _ _ _ C _ ξ hα h =>
  ⟨fun _ g hg => ⟨nice_loc h hg, fun _ _ hc => isFirstIntegral_loc hc g (by omega)⟩,
    by rw [ext_eq C]; exact nice_prod h (nice_lin hα),
    fun _ _ h' => ⟨nice_prod h h', fun _ _ hc => isFirstIntegral_prod_snd ξ h'.smooth hc⟩⟩

theorem K2d_holds : K2d := by
  refine ⟨fun X _ _ _ C α ξ => ⟨fun _ hα h => nice_mono h hα, nice_adj, fun _ _ => nice_pos⟩,
    fun U x hU hx hi hd X _ _ _ C b hC hb h => ?_, fun D n e hD hB => ⟨fun n' hn X _ _ _ C b hC hb h =>
      hasKhovanskiiBound_mono (fun M => hb (by omega)) (hB X C b hC hb h), fun r p hr hp hpr X _ _ _ C b hC hb h => ?_,
      fun g hg hg0 X _ _ _ C b hC hb h => ?_⟩⟩
  · refine hasKhovanskiiBound_mono (b := fun M => b (1 * M)) (fun M => hb (by omega))
      (hasKhovanskiiBound_pullback (C := C.ext ℂ) (Prod.map id x) 1 le_rfl (smooth_ext hC) (hC.1.prod hU)
        (fun p hp => ⟨hp.1, mem_univ _⟩) (fun p hp q hq hpq =>
          Prod.ext (Prod.ext_iff.1 hpq).1 (hi hp.2 hq.2 (Prod.ext_iff.1 hpq).2)) (fun p hp => ?_) ?_
        (hasKhovanskiiBound_ext hC h))
    · have d1 := hx.differentiableAt (hU.mem_nhds hp.2)
      have := (hasFDerivAt_id p.1).prodMap p (d1.restrictScalars ℝ).hasFDerivAt
      refine ⟨this.differentiableAt, ?_⟩
      rw [this.fderiv]
      exact Function.bijective_id.prodMap (bij_of_deriv d1.hasDerivAt (hd _ hp.2))
    · rintro _ (⟨g, hg, rfl⟩ | ⟨_, (rfl | rfl), rfl⟩)
      · exact ⟨_, .gen (Or.inl ⟨g, hg, rfl⟩), fun _ _ => rfl⟩
      · exact ⟨_, .gen (Or.inr ⟨Complex.reCLM, rfl⟩), fun _ _ => rfl⟩
      · exact ⟨_, .gen (Or.inr ⟨Complex.imCLM, rfl⟩), fun _ _ => rfl⟩
  · have := hasKhovanskiiBound_adj (e := e) (smooth_prod hC hD) (fun q => r q.2) (fun q => p (q.1.2, q.2))
      (hr.comp contDiff_snd.contDiffOn fun q hq => hq.2) (fun l => by
        refine pol_pull (C := D.ext ℂ) (D := (C.prod D).ext ℂ) (fun q => (q.1.2, q.2))
          (fun q hq => ⟨hq.1.2, mem_univ _⟩) ?_ (hp l)
        rintro _ (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
        · exact Or.inl ⟨_, Or.inr ⟨g, hg, rfl⟩, rfl⟩
        · exact Or.inr ⟨l, rfl⟩)
      (fun q hq => by
        obtain ⟨h1, w, hw, h2⟩ := hpr _ hq.2
        exact ⟨h1, bij_of_deriv h2 hw⟩) (hB X C b hC hb h)
    refine hasKhovanskiiBound_mono (b := fun M => b (M + e + 2 + n)) (fun M => hb (by omega))
      (hasKhovanskiiBound_of_subset (C := (C.prod D).adj fun q => r q.2) (D := C.prod (D.adj r)) rfl ?_ this)
    rintro _ (⟨g, hg, rfl⟩ | ⟨_, (rfl | rfl | hg), rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨g, hg, rfl⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨_, hg, rfl⟩))
  · have := hasKhovanskiiBound_loc (smooth_prod hC hD) (pol_p2 hg) (hB X C b hC hb h)
    refine hasKhovanskiiBound_mono (b := fun M => b (M + e + 3 + n)) (fun M => hb (by omega))
      (hasKhovanskiiBound_of_subset (D := C.prod ⟨D.U, insert (fun z => (g z)⁻¹) D.G⟩) ?_ ?_ this)
    · ext q
      exact ⟨fun hq => ⟨hq, hg0 _ hq.2⟩, fun hq => hq.1⟩
    · rintro _ (⟨f, hf, rfl⟩ | ⟨_, (rfl | hf), rfl⟩)
      · exact Or.inr (Or.inl ⟨f, hf, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨_, hf, rfl⟩)

end ModularCurvesEffective.K
