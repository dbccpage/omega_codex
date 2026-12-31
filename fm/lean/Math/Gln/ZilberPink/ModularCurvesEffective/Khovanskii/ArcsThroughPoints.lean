import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.DirectionMajorant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K.KhovanskiiArcs

open Metric Set Module

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ X] in
theorem nice_mono {C : KhovanskiiChain X} {α α' : ℕ} {ξ : X → X →L[ℝ] X} (h : Nice C α ξ) (hα : α ≤ α') :
    Nice C α' ξ := by
  obtain ⟨ρ, h1, h2⟩ := h.existsProperExhaustion
  exact ⟨h.smooth, h.bij, fun g hg e => .mono hα (h.frame g hg e), ⟨ρ, .mono hα h1, h2⟩, h.sep⟩

theorem arcs (h1 : K1) (h2a : K2a) (h2b : K2b) (h2c : K2c) (h4a : K4a) (h5 : K5) (C : KhovanskiiChain X)
    (M α K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F' : X → V) (E : Finset X)
    (hM : 10 ≤ M) (hX : finrank ℝ X ≤ M) (hα2 : 2 ≤ α) (hα : α ≤ 3 * M ^ 2) (hb : Monotone b)
    (hKH : HasKhovanskiiBound C b) (hN : Nice C α ξ) (hFI : IsFirstIntegral C α ξ K c) (hF : IsChainPolynomialMap C α F')
    (hdim : finrank ℝ V + 1 = finrank ℝ X) (Kc : Set X) (hKc : IsCompact Kc) (hKU : Kc ⊆ C.U)
    (hzK : ∀ x ∈ C.U, F' x = 0 → x ∈ Kc)
    (hinj : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ F' x ζ = 0 → fderiv ℝ c x ζ = 0 → ζ = 0)
    (hE : ∀ x ∈ E, x ∈ C.U ∧ F' x = 0 ∧ Function.Surjective (fderiv ℝ F' x)) :
    ∃ (n : ℕ) (a a' : Fin n → ℝ) (σ : Fin n → ℝ → X), n ≤ b (M ^ 9) ∧
      (∀ x ∈ E, ∃ j, ∃ t ∈ Ioo (a j) (a' j), σ j t = x) ∧
      ∀ j, ContinuousOn (σ j) (Icc (a j) (a' j)) ∧
        (∀ t ∈ Icc (a j) (a' j), σ j t ∈ C.U ∧ F' (σ j t) = 0) ∧
        ∃ (κ' κ'' : ℝ → ℂ) (Φ Φ' : ℝ → ℝ), ∀ t ∈ Ioo (a j) (a' j),
          HasDerivAt (fun s => c (σ j s)) (κ' t) t ∧ HasDerivAt κ' (κ'' t) t ∧ κ' t ≠ 0 ∧
          HasDerivAt Φ (Φ' t) t ∧ |(κ'' t / κ' t).im| ≤ Φ' t ∧ |Φ t| ≤ α * K + 3 := by
  classical
  obtain ⟨μ, A, k, g, hk, hμd, hμ, hA, hg, hvar⟩ := hFI.ex
  have hS := hN.smooth
  obtain ⟨t, ht, htL⟩ := ((h1 X C).2.2.1 V (α + α) (fun x => (fderiv ℝ F' x).comp (ξ x))
    (fun e => isChainPolynomialMap_fderiv h1 hN hF e)).2 hdim
  obtain ⟨N, hNdef⟩ : ∃ N, N = M ^ 3 := ⟨_, rfl⟩
  have hαN : 2 * α ≤ N := by rw [hNdef]; nlinarith
  have ht6 : IsChainPolynomialMap C (6 * N) t := polV_mono ht (by
    calc finrank ℝ X * (α + α) ≤ M * (3 * M ^ 2 + 3 * M ^ 2) := by gcongr
      _ = 6 * N := by rw [hNdef]; ring)
  set T : X → X := fun x => ξ x (t x) with hT
  have hT0 : ∀ x, fderiv ℝ F' x (T x) = 0 := fun x => (htL x).1
  have hTE : ∀ x ∈ E, T x ≠ 0 := by
    intro x hx h0
    obtain ⟨hU, -, hs⟩ := hE x hx
    have : t x ≠ 0 := (htL x).2.1 (hs.comp (hN.bij x hU).2)
    exact this ((hN.bij x hU).1 (by rw [map_zero]; exact h0))
  have hAT : ∀ x ∈ E, A x (T x) ≠ 0 := fun x hx h0 =>
    hTE x hx (hinj x (hE x hx).1 _ (hT0 x) (by rw [(hμ x (hE x hx).1).2, h0, mul_zero]))
  obtain ⟨u, hu, huE⟩ := exists_u h1 hN T E fun x hx => ⟨(hE x hx).1, hTE x hx⟩
  obtain ⟨l, -, -, hl⟩ := avoid E (fun x => (A x (T x)).re) (fun x => -(A x (T x)).im)
    (fun x hx => by
      by_contra hc
      push Not at hc
      exact hAT x hx (Complex.ext hc.1 (by simpa using hc.2))) 1 one_pos
  set w : ℂ := 1 + l * Complex.I with hw
  have hw0 : w ≠ 0 := fun h => by simpa [hw] using congrArg Complex.re h
  set a : X → ℂ := fun x => w * A x (T x) with ha
  have haE : ∀ x ∈ E, (a x).re ≠ 0 := fun x hx => by
    have := hl x hx
    simpa [ha, hw, sub_eq_add_neg] using this
  have haP : IsChainPolynomialMap C (7 * N) a := by
    have e1 : IsChainPolynomialMap C (α + 6 * N) (fun x => A x (T x)) :=
      (h1 X C).2.2.2.2.2.1 ℂ α (6 * N) (fun x => (A x).comp (ξ x)) t hA ht6
    exact polV_mono ((h1 X C).2.2.2.2.2.2 0 _ (fun _ => w) _ (fun l => .const _) e1) (by omega)
  set Du : X → ℝ := fun x => fderiv ℝ u x (T x) with hDu
  set Da : X → ℂ := fun x => fderiv ℝ a x (T x) with hDa
  set Dg : Fin k → X → ℝ := fun i x => fderiv ℝ (g i) x (T x) with hDg
  have hR := (h1 X C).2.2.2.2.1
  have hC := (h1 X C).2.2.2.1
  have hDuP : Pol C (8 * N) Du := .mono (by omega) ((hR _ _).1 (isChainPolynomialMap_fderiv_apply_field h1 hN (toV h1 hu) ht6))
  have hDgP : ∀ i, Pol C (8 * N) (Dg i) := fun i =>
    .mono (by omega) ((hR _ _).1 (isChainPolynomialMap_fderiv_apply_field h1 hN (toV h1 (hg i).1) ht6))
  have hDaP : IsChainPolynomialMap C (14 * N) Da := polV_mono (isChainPolynomialMap_fderiv_apply_field h1 hN haP ht6) (by omega)
  obtain ⟨ha1, ha2⟩ := (hC _ _).1 haP
  obtain ⟨hd1, hd2⟩ := (hC _ _).1 hDaP
  obtain ⟨Bu, hBu⟩ := hKc.exists_bound_of_continuousOn (f := u)
    ((((h1 X C).1 hS ℝ 1 u (toV h1 hu)).continuousOn).mono hKU)
  set ψ : X → ℝ := fun x => (a x).re * (Da x).im + (-1) * ((a x).im * (Da x).re) with hψ
  set χ : X → ℝ := fun x => ((a x).re * (a x).re + (a x).im * (a x).im) * Du x with hχ
  have hns : ∀ x, (a x).re ≠ 0 → (a x).re * (a x).re + (a x).im * (a x).im ≠ 0 := fun x hx => by
    have := mul_self_pos.2 hx
    have := mul_self_nonneg (a x).im
    linarith
  obtain ⟨η, hη0, hη1, hη⟩ := avoid (E ×ˢ (Finset.univ : Finset (Option (Fin k))))
    (fun y => y.2.elim (ψ y.1) fun i => Dg i y.1) (fun y => y.2.elim (-χ y.1) fun _ => -Du y.1)
    (fun y hy => by
      have hy1 := (Finset.mem_product.1 hy).1
      right
      rcases y with ⟨x, _ | i⟩
      · exact neg_ne_zero.2 (mul_ne_zero (hns x (haE x hy1)) (huE x hy1))
      · exact neg_ne_zero.2 (huE x hy1))
    (1 / (2 * (|Bu| + 1) * (k + 1))) (by positivity)
  have hηB : 2 * η * |Bu| * (k + 1) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hη1
    have : (0 : ℝ) ≤ η * (k + 1) := by positivity
    nlinarith
  set P : X → ℝ := fun x => Du x * (a x).re * (ψ x + (-η) * χ x) * ∏ i, (Dg i x + (-η) * Du x) with hP
  have hPP : Pol C (M ^ 7) P := by
    have p1 : Pol C (22 * N) ψ := .mono (by omega) (pol_lin (.mul ha1 hd2) (.mul ha2 hd1) (-1))
    have p2 : Pol C (22 * N) χ := .mono (by omega) (.mul (.add (.mul ha1 ha1) (.mul ha2 ha2)) hDuP)
    refine .mono ?_ (.mul (.mul (.mul hDuP ha1) (pol_lin p1 p2 (-η)))
      (pol_prod fun i => pol_lin (hDgP i) hDuP (-η)))
    have h100 : 100 ≤ M ^ 2 := by nlinarith
    calc 8 * N + 7 * N + 22 * N + k * (8 * N) = (37 + 8 * k) * N := by ring
      _ ≤ (M ^ 2 * M ^ 2) * N := Nat.mul_le_mul_right _ (by nlinarith)
      _ = M ^ 7 := by rw [hNdef]; ring
  have hPE : ∀ x ∈ E, P x ≠ 0 := fun x hx => by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (huE x hx) (haE x hx)) ?_)
      (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    · have := hη (x, none) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
      simp only [Option.elim] at this
      intro h; apply this; linarith
    · have := hη (x, some i) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
      simp only [Option.elim] at this
      intro h; apply this; linarith
  have hM7 : 3 * M ^ 2 + 3 ≤ M ^ 7 := by
    have : M ^ 7 = M ^ 5 * M ^ 2 := by ring
    have h5 : 10 ≤ M ^ 5 := le_trans hM (Nat.le_self_pow (by norm_num) M)
    nlinarith
  have hM8 : 10 * M ^ 7 ≤ M ^ 8 := by rw [pow_succ' M 7]; exact Nat.mul_le_mul_right _ hM
  have hM9 : 10 * M ^ 8 ≤ M ^ 9 := by rw [pow_succ' M 8]; exact Nat.mul_le_mul_right _ hM
  have hN2 : Nice (C.loc P) (M ^ 8) ξ :=
    nice_mono ((h2c X X C α ξ hα2 hN).1 _ P hPP).1 (by omega)
  have hCnt : Cnt (C.loc P) (M ^ 8) (b (M ^ 8 + M ^ 7 + 3)) :=
    (h2a X X (C.loc P) (C.loc P) _).2.2.1 hN2.smooth ((h2b X C b _ hS).2.1 P hPP hKH) (M ^ 8)
      (le_trans hX (Nat.le_self_pow (by norm_num) M))
  have hfd : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ (fun y => (F' y, u y)) x ζ = (fderiv ℝ F' x ζ, fderiv ℝ u x ζ) := by
    intro x hx ζ
    rw [(isChainPolynomialMap_differentiableAt h1 hS hF hx).fderiv_prodMk (isChainPolynomialMap_differentiableAt h1 hS (toV h1 hu) hx)]; rfl
  have hPx : ∀ x, P x ≠ 0 → Du x ≠ 0 ∧ (a x).re ≠ 0 ∧ ψ x + (-η) * χ x ≠ 0 ∧
      ∀ i, Dg i x + (-η) * Du x ≠ 0 := fun x hx =>
    ⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)),
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)),
      right_ne_zero_of_mul (left_ne_zero_of_mul hx),
      fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hx) i (Finset.mem_univ _)⟩
  have hLoc : IsLocalDiffeomorphismOn (C.loc P).U (fun x => (F' x, u x)) := by
    refine ⟨hN2.smooth.1, ((h1 X C).1 hS _ α _ (isChainPolynomialMap_prod hF
      (polV_mono (toV h1 hu) (by omega)))).mono fun x hx => hx.1, fun x hx => ?_⟩
    have hD := (hPx x hx.2).1
    have ht0 : t x ≠ 0 := fun h => hD (by simp [hDu, hT, h])
    have hs : Function.Surjective (fderiv ℝ F' x) :=
      Function.Surjective.of_comp (g := ξ x) ((htL x).2.2 ht0)
    have hsur : Function.Surjective (fderiv ℝ (fun y => (F' y, u y)) x) := by
      rintro ⟨v, r⟩
      obtain ⟨ζ, hζ⟩ := hs v
      refine ⟨ζ + ((r - fderiv ℝ u x ζ) / Du x) • T x, ?_⟩
      rw [hfd x hx.1, map_add, map_add, map_smul, map_smul, hT0, hζ, smul_zero, add_zero]
      congr 1
      show fderiv ℝ u x ζ + (r - fderiv ℝ u x ζ) / Du x * Du x = r
      field_simp
      ring
    refine ⟨?_, hsur⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (fun y => (F' y, u y)) x).toLinearMap)
      (by rw [finrank_prod, finrank_self, hdim])).2 hsur
  obtain ⟨n, a0, a1, σ, hn, hσ, hcov⟩ := h5 X V (C.loc P) (M ^ 8) _ ξ F' u E hN2 hCnt
    (fun l => pol_loc P (.mono (by omega) (hF l))) hLoc fun x hx =>
      ⟨⟨(hE x hx).1, hPE x hx⟩, (hE x hx).2.1⟩
  refine ⟨n, a0, a1, σ, hn.trans (hb (by omega)), hcov, fun j => ?_⟩
  have hpt : ∀ s ∈ Icc (a0 j) (a1 j), σ j s ∈ C.U ∧ P (σ j s) ≠ 0 ∧ F' (σ j s) = 0 ∧ u (σ j s) = s := by
    intro s hs
    obtain ⟨e1, e2⟩ := (hσ j).2 s hs
    exact ⟨e1.1, e1.2, by simpa using congrArg Prod.fst e2, by simpa using congrArg Prod.snd e2⟩
  refine ⟨(hσ j).1, fun s hs => ⟨(hpt s hs).1, (hpt s hs).2.2.1⟩, ?_⟩
  set ζ : ℝ → X := fun s => (Du (σ j s))⁻¹ • T (σ j s) with hζ
  have hder : ∀ s ∈ Ioo (a0 j) (a1 j), HasDerivAt (σ j) (ζ s) s := by
    intro s hs
    obtain ⟨z, hz1, hz2⟩ := (h4a X _ _ _ hLoc).2.1 _ _ _ _ _ (hσ j) s hs
    obtain ⟨e1, e2, -, -⟩ := hpt s (Ioo_subset_Icc_self hs)
    have : z = ζ s := (hLoc.2.2 _ ⟨e1, e2⟩).1 (by
      rw [hz2, hfd _ e1, hζ]
      simp only [map_smul, hT0, smul_zero]
      congr 1
      exact (inv_mul_cancel₀ (hPx _ e2).1).symm)
    exact this ▸ hz1
  obtain ⟨κ'', Φ, Φ', hmaj⟩ := majorant (a0 j) (a1 j) K |Bu| η k (fun s => μ (σ j s))
    (fun s => fderiv ℝ μ (σ j s) (ζ s)) (fun s => a (σ j s)) (fun s => fderiv ℝ a (σ j s) (ζ s))
    (fun s => Du (σ j s)) (fun s => fderiv ℝ Du (σ j s) (ζ s)) w⁻¹ (fun i s => g i (σ j s))
    (fun i s => fderiv ℝ (g i) (σ j s) (ζ s)) hη0.le (inv_ne_zero hw0) hηB fun s hs => by
      obtain ⟨e1, e2, e3, e4⟩ := hpt s (Ioo_subset_Icc_self hs)
      obtain ⟨p1, p2, p3, p4⟩ := hPx _ e2
      refine ⟨(hμd.differentiableAt (hS.1.mem_nhds e1)).hasFDerivAt.comp_hasDerivAt s (hder s hs),
        (isChainPolynomialMap_differentiableAt h1 hS haP e1).hasFDerivAt.comp_hasDerivAt s (hder s hs),
        (isChainPolynomialMap_differentiableAt h1 hS (toV h1 hDuP) e1).hasFDerivAt.comp_hasDerivAt s (hder s hs),
        (hμ _ e1).1, p2, p1, hvar _ e1 _, ?_, ?_, fun i => ⟨(isChainPolynomialMap_differentiableAt h1 hS (toV h1 (hg i).1)
          e1).hasFDerivAt.comp_hasDerivAt s (hder s hs), ?_, (hg i).2 _ e1⟩⟩
      · intro h
        apply p3
        have hn := hns _ p2
        have e : fderiv ℝ a (σ j s) (ζ s) = (Du (σ j s))⁻¹ • Da (σ j s) := map_smul _ _ _
        simp only [e, Complex.div_im, Complex.normSq_apply, Complex.smul_im, Complex.smul_re,
          smul_eq_mul] at h
        simp only [hψ, hχ]
        rw [← h]
        generalize (a (σ j s)).re * (a (σ j s)).re + (a (σ j s)).im * (a (σ j s)).im = n0 at hn ⊢
        field_simp
        ring
      · have := hBu _ (hzK _ e1 e3)
        rw [e4, Real.norm_eq_abs] at this
        exact this.trans (le_abs_self _)
      · intro h
        apply p4 i
        have e : fderiv ℝ (g i) (σ j s) (ζ s) = (Du (σ j s))⁻¹ * Dg i (σ j s) := map_smul _ _ _
        simp only [e] at h
        rw [← h]
        field_simp
        ring
  refine ⟨fun s => w⁻¹ * μ (σ j s) * a (σ j s) / (Du (σ j s) : ℂ), κ'', Φ, Φ', fun s hs => ?_⟩
  obtain ⟨q1, q2, q3, q4, q5⟩ := hmaj s hs
  obtain ⟨e1, e2, -, -⟩ := hpt s (Ioo_subset_Icc_self hs)
  refine ⟨?_, q1, q2, q3, q4, q5.trans ?_⟩
  · have hc : DifferentiableAt ℝ c (σ j s) :=
      (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds e1)
    refine (hc.hasFDerivAt.comp_hasDerivAt s (hder s hs)).congr_deriv ?_
    rw [(hμ _ e1).2, hζ]
    have hq : (Du (σ j s) : ℂ) ≠ 0 := by exact_mod_cast (hPx _ e2).1
    simp only [map_smul, ha, Complex.real_smul, Complex.ofReal_inv]
    field_simp
  · have : (k : ℝ) ≤ α := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) K)
    linarith

end ModularCurvesEffective.K.KhovanskiiArcs
