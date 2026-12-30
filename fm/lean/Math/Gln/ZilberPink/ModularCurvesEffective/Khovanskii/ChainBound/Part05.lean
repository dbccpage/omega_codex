import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.ArcsThroughPoints

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K.KhovanskiiArcs

open Metric Set Module

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem card_common_zeros_le_khovanskii_bound (h1 : K1) (h2a : K2a) (h2b : K2b) (h2c : K2c) (h4a : K4a) (h4b : TransversalRayLifting) (h5 : K5)
    (h6 : K6) (C : KhovanskiiChain X) (M α K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F : X → V)
    (Z : Finset X) (hM : 10 ≤ M) (hX : finrank ℝ X ≤ M) (hα2 : 2 ≤ α) (hα : α ≤ 3 * M ^ 2)
    (hb : Monotone b) (hKH : HasKhovanskiiBound C b) (hN : Nice C α ξ) (hFI : IsFirstIntegral C α ξ K c) (hF : IsChainPolynomialMap C α F)
    (hdim : finrank ℝ V + 2 = finrank ℝ X) (hH : IsLocalDiffeomorphismOn C.U (fun x => (F x, c x)))
    (hZ : ∀ x ∈ Z, x ∈ C.U ∧ (F x, c x) = 0) :
    (Z.card : ℝ) ≤ 2 * (16 * ((α : ℝ) * K + 3) + 4) * b (M ^ 9) := by
  classical
  have hS := hN.smooth
  obtain ⟨ρ, hρ, hρ0, hρc⟩ := hN.existsProperExhaustion
  set R₀ : ℝ := ∑ x ∈ Z, ρ x with hR₀
  have hZR : ∀ x ∈ Z, ρ x ≤ R₀ := fun x hx =>
    Finset.single_le_sum (f := ρ) (fun y hy => hρ0 y (hZ y hy).1) hx
  set Kc : Set X := {x | x ∈ C.U ∧ ρ x ≤ R₀ + 1} with hKc
  have hKU : Kc ⊆ C.U := fun x hx => hx.1
  obtain ⟨ε, hε, hsec⟩ := (h4a X _ _ _ hH).2.2 Kc (hρc _) hKU
  obtain ⟨B, hB⟩ := (hρc (R₀ + 1)).exists_bound_of_continuousOn (f := c)
    (hFI.diff.continuousOn.mono hKU)
  have hcd : ∀ x ∈ C.U, DifferentiableAt ℝ c x := fun x hx =>
    (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds hx)
  have hfd : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ (fun y => (F y, c y)) x ζ = (fderiv ℝ F x ζ, fderiv ℝ c x ζ) := by
    intro x hx ζ
    rw [(isChainPolynomialMap_differentiableAt h1 hS hF hx).fderiv_prodMk (hcd x hx)]; rfl
  set W : ℝ := 16 * ((α : ℝ) * K + 3) + 4 with hW
  have hW0 : 0 ≤ W := by positivity
  have key : ∀ G : ℕ, (G : ℝ) * Z.card ≤ b (M ^ 9) * (W * (2 * G + 16 * |B| / ε + 8)) := by
    intro G
    set d : Fin G → V × ℂ := fun g => (0, Complex.exp (((g : ℝ) / G : ℝ) * Complex.I)) with hd
    obtain ⟨R, -, hR2, hex⟩ := h4b X _ C.U _ ρ R₀ (Z × Fin G) (fun i => i.1.1) (fun i => d i.2) hH
      ((h1 X C).1 hS ℝ α ρ (toV h1 hρ)) hρc fun i => ⟨(hZ _ i.1.2).1, hZR _ i.1.2, fun h =>
        Complex.exp_ne_zero _ (congrArg Prod.snd h)⟩
    choose τ σ hτ hL h0 hρR ζ hζ1 hζ2 using hex
    have hL' : ∀ i, Lift C.U (fun x => (F x, c x)) 0 (d i.2) 0 (τ i) (σ i) := fun i => by
      have := hL i
      simp only [(hZ _ i.1.2).2] at this
      exact this
    set e : Z × Fin G → X := fun i => σ i (τ i) with he
    have heU : ∀ i, e i ∈ C.U ∧ (F (e i), c (e i)) = τ i • d i.2 := fun i => by
      simpa using (hL' i).2 (τ i) ⟨(hτ i).le, le_rfl⟩
    have heF : ∀ i, F (e i) = 0 := fun i => by simpa [hd] using congrArg Prod.fst (heU i).2
    have heK : ∀ i, e i ∈ Kc := fun i => ⟨(heU i).1, by rw [hρR i]; exact hR2.le⟩
    have hρP : IsChainPolynomialMap C α (fun x => ρ x - R) :=
      toV h1 (.congr (fun x _ => by ring) (.add hρ (.mono (Nat.zero_le _) (.const (-R)))))
    have hfd' : ∀ x ∈ C.U, ∀ z, fderiv ℝ (fun y => (F y, ρ y - R)) x z =
        (fderiv ℝ F x z, fderiv ℝ ρ x z) := by
      intro x hx z
      rw [(isChainPolynomialMap_differentiableAt h1 hS hF hx).fderiv_prodMk (isChainPolynomialMap_differentiableAt h1 hS hρP hx), fderiv_sub_const]; rfl
    obtain ⟨n, a, a', s, hn, hcov, harc⟩ := arcs h1 h2a h2b h2c h4a h5 C M α K b ξ c
      (fun x => (F x, ρ x - R)) (Finset.univ.image e) hM hX hα2 hα hb hKH hN hFI (isChainPolynomialMap_prod hF hρP)
      (by rw [finrank_prod, finrank_self]; omega) Kc (hρc _) hKU
      (fun x hx h => ⟨hx, by have := congrArg Prod.snd h; simp only [Prod.snd_zero] at this; linarith⟩)
      (fun x hx z hz1 hz2 => (hH.2.2 x hx).1 (by
        rw [hfd' x hx] at hz1
        rw [hfd x hx, map_zero, hz2, show fderiv ℝ F x z = 0 from congrArg Prod.fst hz1]; rfl))
      (fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        refine ⟨(heU i).1, by rw [heF i, hρR i, sub_self]; rfl, ?_⟩
        rintro ⟨v, r⟩
        obtain ⟨z, hz⟩ := (hH.2.2 _ (heU i).1).2 (v, 0)
        rw [hfd _ (heU i).1] at hz
        have k1 : fderiv ℝ F (e i) (ζ i) = 0 := by
          have := hζ1 i
          rw [hfd _ (heU i).1] at this
          exact congrArg Prod.fst this
        have k2 : fderiv ℝ ρ (e i) (ζ i) ≠ 0 := hζ2 i
        refine ⟨z + ((r - fderiv ℝ ρ (e i) z) / fderiv ℝ ρ (e i) (ζ i)) • ζ i, ?_⟩
        rw [hfd' _ (heU i).1, map_add, map_add, map_smul, map_smul, k1, smul_zero, add_zero,
          show fderiv ℝ F (e i) z = v from congrArg Prod.fst hz, smul_eq_mul]
        congr 1
        field_simp
        ring)
    choose jj tt htt hst using fun i => hcov (e i) (Finset.mem_image_of_mem e (Finset.mem_univ i))
    have hsep : ∀ (p p' : Z) (g : Fin G) (s' : V × ℂ → X),
        ContinuousOn s' (ball (F (e (p, g)), c (e (p, g))) ε) →
        s' (F (e (p, g)), c (e (p, g))) = e (p, g) →
        (∀ v ∈ ball (F (e (p, g)), c (e (p, g))) ε, s' v ∈ C.U ∧ (F (s' v), c (s' v)) = v) →
        (F (e (p', g)), c (e (p', g))) ∈ ball (F (e (p, g)), c (e (p, g))) ε →
        e (p', g) = s' (F (e (p', g)), c (e (p', g))) → p = p' := by
      intro p p' g s' q1 q2 q3 q4 q5
      have := sep h4a hH (hτ (p, g)).le (hτ (p', g)).le (hL' (p, g)) (hL' (p', g)) s' q1 q2 q3 q4 q5
      rw [h0, h0] at this
      exact Subtype.ext this
    set E : Fin n → Fin G → Finset ℝ := fun j g =>
      (Finset.univ.filter fun p : Z => jj (p, g) = j).image fun p => tt (p, g) with hE
    have hEm : ∀ j g, ∀ t ∈ E j g, ∃ p : Z, tt (p, g) = t ∧ t ∈ Ioo (a j) (a' j) ∧ s j t = e (p, g) := by
      intro j g t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
      obtain rfl := (Finset.mem_filter.1 hp).2
      exact ⟨p, rfl, htt _, hst _⟩
    have hcard : ∀ g, ∑ j, (E j g).card = Z.card := by
      intro g
      have : ∀ j, (E j g).card = (Finset.univ.filter fun p : Z => jj (p, g) = j).card := by
        intro j
        refine Finset.card_image_of_injOn fun p hp p' hp' hpp => ?_
        have e1 := (Finset.mem_filter.1 hp).2
        have e2 := (Finset.mem_filter.1 hp').2
        have e3 : e (p', g) = e (p, g) := by
          rw [← hst (p, g), ← hst (p', g), e1, e2]; exact congrArg _ hpp.symm
        obtain ⟨s', q1, q2, q3⟩ := hsec _ (heK (p, g))
        exact hsep p p' g s' q1 q2 q3 (by rw [e3]; exact mem_ball_self hε) (by rw [e3]; exact q2.symm)
      simp only [this]
      rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
      simp
    have hone : ∀ j, (∑ g, ((E j g).card : ℝ)) ≤ W * (2 * G + 16 * |B| / ε + 8) := by
      intro j
      obtain ⟨hc, hp, κ', κ'', Φ, Φ', hk⟩ := harc j
      have hF0 : ∀ t ∈ Icc (a j) (a' j), F (s j t) = 0 := fun t ht => congrArg Prod.fst (hp t ht).2
      refine h6 (a j) (a' j) _ |B| ε G (fun t => c (s j t)) κ' κ'' Φ Φ' (E j) hε (by positivity)
        (abs_nonneg _) (fun t ht => ?_) (fun g t ht => ?_) (fun g t ht t' ht' hlt => ?_)
      · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hk t ht
        obtain ⟨u1, u2⟩ := hp t (Ioo_subset_Icc_self ht)
        refine ⟨k1, k2, k3, k4, k5, k6, le_trans (hB _ ⟨u1, ?_⟩) (le_abs_self _)⟩
        have := congrArg Prod.snd u2
        simp only [Prod.snd_zero] at this
        linarith
      · obtain ⟨p, -, u1, u2⟩ := hEm j g t ht
        refine ⟨u1, ?_⟩
        have u3 : c (e (p, g)) = τ (p, g) • Complex.exp (((g : ℝ) / G : ℝ) * Complex.I) :=
          congrArg Prod.snd (heU (p, g)).2
        show (c (s j t) * _).im = 0
        rw [u2, u3, Complex.real_smul, mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel]
        simp
      · by_contra hcon
        push Not at hcon
        obtain ⟨p, v0, v1, v2⟩ := hEm j g t ht
        obtain ⟨p', w0, w1, w2⟩ := hEm j g t' ht'
        have hsub : Icc t t' ⊆ Icc (a j) (a' j) := Icc_subset_Icc v1.1.le w1.2.le
        obtain ⟨s', q1, q2, q3⟩ := hsec _ (heK (p, g))
        have hball : ∀ x ∈ Icc t t', (F (s j x), c (s j x)) ∈ ball (F (e (p, g)), c (e (p, g))) ε := by
          intro x hx
          rw [mem_ball, Prod.dist_eq, hF0 x (hsub hx), heF, dist_self, ← v2, dist_eq_norm]
          exact max_lt hε (hcon x hx)
        have hcont : ContinuousOn (fun x => (F (s j x), c (s j x))) (Icc t t') :=
          hH.2.1.continuousOn.comp (hc.mono hsub) fun x hx => (hp x (hsub hx)).1
        have := (h4a X _ _ _ hH).1 t t' (s j) (fun x => s' (F (s j x), c (s j x))) (hc.mono hsub)
          (q1.comp hcont hball)
          (fun x hx => ⟨(hp x (hsub hx)).1, (q3 _ (hball x hx)).1, (q3 _ (hball x hx)).2.symm⟩)
          ⟨t, ⟨le_rfl, hlt.le⟩, by show s j t = s' _; rw [v2]; exact q2.symm⟩ t' ⟨hlt.le, le_rfl⟩
        have hpp := hsep p p' g s' q1 q2 q3 (by rw [← w2]; exact hball t' ⟨hlt.le, le_rfl⟩)
          (by rw [← w2]; exact this)
        rw [← v0, ← w0, hpp] at hlt
        exact lt_irrefl _ hlt
    calc (G : ℝ) * Z.card = ∑ g : Fin G, ∑ j, ((E j g).card : ℝ) := by
          simp only [← Nat.cast_sum, hcard]; simp
      _ = ∑ j, ∑ g : Fin G, ((E j g).card : ℝ) := Finset.sum_comm
      _ ≤ ∑ _j : Fin n, W * (2 * G + 16 * |B| / ε + 8) := Finset.sum_le_sum fun j _ => hone j
      _ = n * (W * (2 * G + 16 * |B| / ε + 8)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  by_contra hcon
  push Not at hcon
  obtain ⟨G, hG⟩ := exists_nat_gt (b (M ^ 9) * (W * (16 * |B| / ε + 8)) / (Z.card - 2 * W * b (M ^ 9)))
  rw [div_lt_iff₀ (by linarith)] at hG
  have := key G
  linarith

end ModularCurvesEffective.K.KhovanskiiArcs

namespace ModularCurvesEffective.K

open Module KhovanskiiArcs

theorem complex_khovanskii_step_of (h1 : K1) (h2a : K2a) (h2b : K2b) (h2c : K2c) (h4a : K4a) (h4b : TransversalRayLifting) (h5 : K5)
    (h6 : K6) : K7 := by
  intro X V _ _ _ _ _ _ C M K b ξ c F Z hM hK hX hb hKH hN hFI hF hZ
  rcases Z.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hS := hN.smooth
  have hdim : finrank ℝ (V × ℂ) = finrank ℝ X :=
    (LinearEquiv.ofBijective (fderiv ℝ (fun y => (F y, c y)) x₀).toLinearMap
      (hZ x₀ hx₀).2.2).finrank_eq.symm
  obtain ⟨μ, A, k, g, -, -, hμ, hA, -, -⟩ := hFI.ex
  obtain ⟨J, hJ, hJb⟩ := ((h1 X C).2.2.1 (V × ℂ) (M + M)
    (fun x => ((fderiv ℝ F x).prod (A x)).comp (ξ x))
    (fun e => isChainPolynomialMap_prod (isChainPolynomialMap_fderiv h1 hN hF e) (polV_mono (hA e) (by omega)))).1 hdim
  have hJ2 : Pol C (2 * M ^ 2) J := .mono (by nlinarith) hJ
  have hiff : ∀ x ∈ C.U, J x ≠ 0 ↔ Function.Bijective (fderiv ℝ (fun y => (F y, c y)) x) := by
    intro x hx
    have hcd : DifferentiableAt ℝ c x :=
      (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds hx)
    have e : ⇑(fderiv ℝ (fun y => (F y, c y)) x) =
        (Equiv.prodCongr (Equiv.refl V) (Equiv.mulLeft₀ (μ x) (hμ x hx).1)) ∘
          ((fderiv ℝ F x).prod (A x)) := by
      funext z
      rw [(isChainPolynomialMap_differentiableAt h1 hS hF hx).fderiv_prodMk hcd]
      exact Prod.ext rfl ((hμ x hx).2 z)
    rw [hJb x, e, Equiv.comp_bijective]
    exact Function.Bijective.of_comp_iff (⇑((fderiv ℝ F x).prod (A x))) (hN.bij x hx)
  obtain ⟨hN1, hFI1⟩ := (h2c X X C M ξ (by omega) hN).1 _ J hJ2
  have h100 : 100 ≤ M ^ 2 := by nlinarith
  have hMM : 10 * M ≤ M ^ 2 := by nlinarith
  have hmain := card_common_zeros_le_khovanskii_bound h1 h2a h2b h2c h4a h4b h5 h6 (C.loc J) M (M + 2 * M ^ 2 + 2) K
    (fun m => b (m + 2 * M ^ 2 + 3)) ξ c F Z hM hX (by omega) (by omega)
    (fun _ _ h => hb (by omega)) ((h2b X C b _ hS).2.1 J hJ2 hKH) hN1 (hFI1 K c hFI)
    (fun l => pol_loc J (.mono (by omega) (hF l)))
    (by rw [← hdim, finrank_prod, Complex.finrank_real_complex])
    ⟨hN1.smooth.1, (((h1 X C).1 hS V M F hF).prodMk hFI.diff).mono fun x hx => hx.1,
      fun x hx => (hiff x hx.1).1 hx.2⟩
    fun x hx => ⟨⟨(hZ x hx).1, (hiff x (hZ x hx).1).2 (hZ x hx).2.2⟩, (hZ x hx).2.1⟩
  have hnat : Z.card ≤ 2 * (16 * ((M + 2 * M ^ 2 + 2) * K + 3) + 4) * b (M ^ 9 + 2 * M ^ 2 + 3) := by
    exact_mod_cast hmain
  have h9 : M ^ 2 ≤ M ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h10 : 10 * M ^ 9 ≤ M ^ 10 := by rw [pow_succ' M 9]; exact Nat.mul_le_mul_right _ hM
  refine hnat.trans (Nat.mul_le_mul ?_ (hb (by omega)))
  have e4 : M ^ 4 = M ^ 2 * M ^ 2 := by ring
  have q1 : (M + 2 * M ^ 2 + 2) * K ≤ 3 * M ^ 2 * K := Nat.mul_le_mul_right _ (by omega)
  have q2 : 100 * (M ^ 2 * K) ≤ K * M ^ 4 := by rw [e4]; nlinarith [Nat.zero_le (M ^ 2 * K)]
  have q3 : 100 ≤ M ^ 2 * K := by nlinarith
  nlinarith

end ModularCurvesEffective.K
