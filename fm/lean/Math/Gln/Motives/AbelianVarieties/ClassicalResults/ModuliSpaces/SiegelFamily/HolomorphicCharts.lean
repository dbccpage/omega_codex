import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Matrix Complex Filter Topology MvPolynomial
open AppellHumbert₂ (E Period Principal)

namespace Chart
variable {g n d : ℕ}

theorem same_symm {ι : Type} {P Q : ι → ℂ} (h : Same P Q) : Same Q P := by
  obtain ⟨hP, c, rfl⟩ := h
  exact ⟨right_ne_zero_of_smul hP, c⁻¹, (inv_smul_smul₀ (left_ne_zero_of_smul hP) Q).symm⟩

theorem same_trans {ι : Type} {P Q R : ι → ℂ} (h : Same P Q) (h' : Same Q R) : Same P R := by
  obtain ⟨hP, c, hc⟩ := h
  obtain ⟨-, e, he⟩ := h'
  exact ⟨hP, c * e, by rw [hc, he, smul_smul]⟩

theorem exists_std (hS : AppellHumbert₂.StSymplectic) {Ω : Period g} (h : Principal Ω) : ∃ T, IsUnit T ∧ Std (chg Ω T) := by
  obtain ⟨ψ, hdet, hψ⟩ := h
  have hanti : ψᵀ = -ψ := by
    ext i j
    have h1 := hψ (Pi.single i 1) (Pi.single j 1)
    have h2 := hψ (Pi.single j 1) (Pi.single i 1)
    rw [← inner_conj_symm, conj_im, h1] at h2
    have h3 : -(ψ i j : ℝ) = ψ j i := by simpa using h2
    have h4 : -ψ i j = ψ j i := by exact_mod_cast h3
    simp [h4]
  obtain ⟨Q, hQ, hJ⟩ := hS g ψ hanti (by simp [hdet])
  refine ⟨Q, (Matrix.isUnit_iff_isUnit_det _).2 hQ, fun a b => ?_⟩
  have h1 : intMat ℝ (J (Fin g) ℤ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  have h2 : intMat ℝ (Qᵀ * ψ * Q) = (intMat ℝ Q)ᵀ * intMat ℝ ψ * intMat ℝ Q := by
    ext i j
    simp [mul_apply]
  rw [chg, chg, hψ, ← h1, ← hJ, h2, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]

theorem chg_surjective (Ω : Period g) {T : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} (hT : IsUnit T) : Function.Surjective (chg Ω T) :=
  Ω.surjective.comp (Matrix.mulVec_surjective_iff_isUnit.2 (hT.map (Int.castRingHom ℝ).mapMatrix))

theorem same_zero {F : Frame g n d} {μ : Par g n d} {T} (h : F.Realises μ T) : Same (Pt μ 0) (F.θ 0) := by
  simpa [chg] using h.2.2.2 0

theorem equal_of_realises {F F' : Frame g n d} {μ : Par g n d} {T T'} (h : F.Realises μ T) (h' : F'.Realises μ T') :
    F.Equal F' := by
  refine ⟨fun w => ?_, fun w => ?_, same_trans (same_symm (same_zero h)) (same_zero h')⟩
  · obtain ⟨a, rfl⟩ := chg_surjective F.Ω h.2.1 w
    exact ⟨_, same_trans (same_symm (h.2.2.2 a)) (h'.2.2.2 a)⟩
  · obtain ⟨a, rfl⟩ := chg_surjective F'.Ω h'.2.1 w
    exact ⟨_, same_trans (same_symm (h'.2.2.2 a)) (h.2.2.2 a)⟩

theorem realises_of_equal (hH : StHom) (hd : 0 < d) {F F' : Frame g n d} {μ : Par g n d} {T} (h : F.Realises μ T)
    (he : F.Equal F') : ∃ T', F'.Realises μ T' :=
  hH g n d F' μ hd h.1 (fun a => (he.1 _).imp fun _ hw => same_trans (h.2.2.2 a) hw) (same_trans (same_zero h) he.2.2)

theorem realises_smul {F : Frame g n d} {μ : Par g n d} {T} (h : F.Realises μ T) {s : ℂ} (hs : s ≠ 0) :
    F.Realises (μ.1, μ.2.1, s • μ.2.2) T := by
  refine ⟨⟨h.1.1, h.1.2.units_smul fun _ => Units.mk0 s hs⟩, h.2.1, h.2.2.1, fun a => same_trans ?_ (h.2.2.2 a)⟩
  have : Pt (μ.1, μ.2.1, s • μ.2.2) a = s • Pt μ a := by
    ext i
    simp [Pt, ProjectiveMapComplex, Finset.mul_sum, mul_assoc]
  exact ⟨this ▸ smul_ne_zero hs (h.2.2.2 a).1, s, this⟩

section
variable {k r : ℕ} (f : Fin r → MvPolynomial (Fin k) ℤ) (i₀ : Fin r)

def solve (η : Fin k → ℂ) (w : {i // i ≠ i₀} → ℂ) (i : Fin r) : ℂ :=
  if h : i = i₀ then (1 - ∑ j, w j * aeval η (f j)) / aeval η (f i₀) else w ⟨i, h⟩

variable {f i₀}

theorem solve_ne (η : Fin k → ℂ) (w : {i // i ≠ i₀} → ℂ) (j : {i // i ≠ i₀}) : solve f i₀ η w j = w j := dite_eq_right j.2

theorem solve_rel {η : Fin k → ℂ} (h : aeval η (f i₀) ≠ 0) (w : {i // i ≠ i₀} → ℂ) :
    ∑ i, solve f i₀ η w i * aeval η (f i) = 1 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀]
  simp only [solve_ne]
  rw [solve, dite_eq_left rfl, div_mul_cancel₀ _ h, sub_add_cancel]

theorem solve_eq {η : Fin k → ℂ} (h : aeval η (f i₀) ≠ 0) {y : Fin r → ℂ} (hy : ∑ i, y i * aeval η (f i) = 1) :
    solve f i₀ η (fun j => y j) = y := by
  ext i
  by_cases hi : i = i₀
  · subst hi
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i] at hy
    rw [solve, dite_eq_left rfl, div_eq_iff h, ← hy, add_sub_cancel_right]
  · exact dite_eq_right hi

theorem solve_analytic {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {η : V → Fin k → ℂ}
    {w : V → {i // i ≠ i₀} → ℂ} {v : V} (hη : ∀ i, AnalyticAt ℂ (η · i) v) (hw : ∀ j, AnalyticAt ℂ (w · j) v)
    (h : aeval (η v) (f i₀) ≠ 0) (i : Fin r) : AnalyticAt ℂ (fun u => solve f i₀ (η u) (w u) i) v := by
  by_cases hi : i = i₀
  · simp only [solve, dite_eq_left hi]
    exact (analyticAt_const.fun_sub (Finset.analyticAt_fun_sum _ fun j _ =>
      (hw j).fun_mul (.aeval_mvPolynomial hη _))).fun_div (.aeval_mvPolynomial hη _) h
  · simp only [solve, dite_eq_right hi]
    exact hw _
end

theorem eq_zero_of_fderiv {V ι : Type} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℂ V] {Ψ : V → ι → ℂ} {v u : V}
    (hΨ : AnalyticAt ℂ Ψ v) (hu : fderiv ℂ Ψ v u = 0) (i : ι) (l : V →L[ℂ] ℂ) (hl : ∀ᶠ p in 𝓝 v, Ψ p i = l p) : l u = 0 := by
  have h1 := (hasFDerivAt_pi'.1 hΨ.differentiableAt.hasFDerivAt i).unique (l.hasFDerivAt.congr_of_eventuallyEq hl)
  rw [← h1]
  simp [hu]

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Family ℓ g} (M : Model X d)

theorem scaling (hR : StRigid) (hS : StStill) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {Ψ : Par g X.n d × W → Fin X.m → ℂ} {v u : Par g X.n d × W} (hΨ : AnalyticAt ℂ Ψ v)
    (h : ∀ᶠ p in 𝓝 v, ∃ (z : Pts X) (T : _), Ψ p = z ∧ (M.fr z).Realises p.1 T) (hu : fderiv ℂ Ψ v u = 0) :
    ∃ c : ℂ, u.1 = (0, 0, c • v.1.2.2) := by
  have hc : AnalyticAt ℂ (fun t : ℂ => v + t • u) 0 := by fun_prop
  have hc' : HasDerivAt (fun t : ℂ => v + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add v
  have h1 : HasDerivAt (fun t : ℂ => v.1 + t • u.1) u.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u.1).const_add v.1
  have h0 : v + (0 : ℂ) • u = v := by simp
  have ht : Tendsto (fun t : ℂ => v + t • u) (𝓝 0) (𝓝 v) := by simpa using hc.continuousAt.tendsto
  have hd : HasDerivAt (fun t : ℂ => Ψ (v + t • u)) 0 0 :=
    hu ▸ hΨ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc' h0.symm
  have key := hS ℓ g d X M (fun t => v.1 + t • u.1) (fun t => Ψ (v + t • u)) (by fun_prop)
    (hΨ.comp_of_eq hc h0) (ht.eventually h) hd.deriv
  obtain ⟨z, T, -, hz⟩ := h.self_of_nhds
  refine hR g X.n d ℓ v.1 u.1 M.two (Fact.out : ℓ.Prime).two_le M.card hz.1 fun j a => ?_
  simpa only [h1.deriv, zero_smul, add_zero] using key j a

end Chart
open Chart

theorem chart (hA : AppellHumbertInputs) (hSe : StSeries) (hRe : StRealise) (hH : StHom) (hRi : StRigid) (hD : StDeform)
    (hSt : StStill) (hL : StLimit) : StChart := by
  intro ℓ _ g d X M z
  have hd : 0 < d := zero_lt_two.trans_le M.two
  obtain ⟨T, hT, hstd⟩ := exists_std hA.2.2.2.2.1 (M.fr z).principal
  obtain ⟨m, -, hm, -⟩ := hRe g X.n d (M.fr z) T hd hT hstd
  obtain ⟨h, x, hh, hhm, hxm, hx, hreal⟩ := hD ℓ g d X M z m T hm
  obtain ⟨k, r, f, e, rel, move, unique⟩ := M.fib
  have hdom : dom g X.n d ∈ 𝓝 m := ((hSe g).1.preimage continuous_fst).mem_nhds hm.1.1
  have hxa : ∀ i, AnalyticAt ℂ (x · i) m := analyticAt_pi_iff.1 (hx m ⟨hm.1.1, hhm⟩)
  obtain ⟨j₀, hj⟩ : ∃ j, z.1 (e (.inl j)) ≠ 0 := Function.ne_iff.1 (unique z z (equal_of_realises hm hm)).1
  obtain ⟨c₀, hc⟩ : ∃ c, m.2.2 0 c ≠ 0 := Function.ne_iff.1 (hm.1.2.ne_zero 0)
  obtain ⟨i₀, hi⟩ : ∃ i, aeval (z.1 ∘ e ∘ .inl) (f i) ≠ 0 := by
    by_contra! hn
    simpa [hn] using rel z
  obtain ⟨l, hl⟩ : ∃ l : Par g X.n d →L[ℂ] ℂ, ∀ μ, l μ = z.1 (e (.inl j₀)) / m.2.2 0 c₀ * μ.2.2 0 c₀ :=
    ⟨⟨⟨⟨fun μ => z.1 (e (.inl j₀)) / m.2.2 0 c₀ * μ.2.2 0 c₀, fun _ _ => mul_add ..⟩,
      fun _ _ => mul_left_comm ..⟩, by fun_prop⟩, fun _ => rfl⟩
  have hlm : l m = z.1 (e (.inl j₀)) := by rw [hl, div_mul_cancel₀ _ hc]
  obtain ⟨η, hη⟩ : ∃ η : Par g X.n d → Fin (k + 1) → ℂ, η = fun μ => (l μ / x μ (e (.inl j₀))) • x μ ∘ e ∘ .inl :=
    ⟨_, rfl⟩
  have hxj : x m (e (.inl j₀)) ≠ 0 := by rwa [hxm]
  have hηa : ∀ i, AnalyticAt ℂ (η · i) m := fun i => by
    rw [hη]
    exact ((l.analyticAt m).fun_div (hxa _) hxj).fun_mul (hxa _)
  have hηm : η m = z.1 ∘ e ∘ .inl := by simp only [hη, hlm, hxm, div_self hj, one_smul]
  have hgood : ∀ᶠ μ in 𝓝 m, (∃ (z' : Pts X) (T' : _), x μ = z' ∧ (M.fr z').Realises μ T') ∧ l μ ≠ 0 ∧
      x μ (e (.inl j₀)) ≠ 0 ∧ aeval (η μ) (f i₀) ≠ 0 := by
    filter_upwards [hdom, (hh m hm.1.1).continuousAt.eventually_ne hhm,
      l.continuous.continuousAt.eventually_ne (hlm ▸ hj : l m ≠ 0), (hxa _).continuousAt.eventually_ne hxj,
      (AnalyticAt.aeval_mvPolynomial hηa (f i₀)).continuousAt.eventually_ne (hηm ▸ hi : aeval (η m) (f i₀) ≠ 0)]
      with μ h1 h2 h3 h4 h5
    exact ⟨hreal μ h1 h2, h3, h4, h5⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Par g X.n d × ({i // i ≠ i₀} → ℂ) → Fin X.m → ℂ,
      ∀ p q, Ψ p (e q) = Sum.elim (η p.1) (solve f i₀ (η p.1) p.2) q :=
    ⟨fun p => Sum.elim (η p.1) (solve f i₀ (η p.1) p.2) ∘ e.symm, by simp⟩
  have hpt : ∀ (z' : Pts X) (μ), η μ = z'.1 ∘ e ∘ .inl → aeval (η μ) (f i₀) ≠ 0 →
      Ψ (μ, fun j => z'.1 (e (.inr j))) = z' := fun z' μ h1 h2 => by
    refine funext (e.surjective.forall.2 fun q => ?_)
    rw [hΨ, solve_eq (y := fun i => z'.1 (e (.inr i))) h2 (h1 ▸ rel z'), h1]
    cases q <;> rfl
  obtain ⟨v, hv⟩ : ∃ v : Par g X.n d × ({i // i ≠ i₀} → ℂ), v = (m, fun j : {i // i ≠ i₀} => z.1 (e (.inr j))) :=
    ⟨_, rfl⟩
  have hv1 : v.1 = m := by rw [hv]
  have hgood' := (continuous_fst.tendsto' v m hv1).eventually hgood
  have hΨa : AnalyticAt ℂ Ψ v := by
    have h1 : ∀ i, AnalyticAt ℂ (fun p : Par g X.n d × ({i // i ≠ i₀} → ℂ) => η p.1 i) v := fun i =>
      (hηa i).comp_of_eq analyticAt_fst hv1
    refine analyticAt_pi_iff.2 (e.surjective.forall.2 fun q => ?_)
    simp only [hΨ]
    cases q with
    | inl i => exact h1 i
    | inr i => exact solve_analytic h1 (analyticAt_pi_iff.1 analyticAt_snd) hgood'.self_of_nhds.2.2.2 i
  have hΨr : ∀ᶠ p in 𝓝 v, ∃ (z' : Pts X) (T' : _), Ψ p = z' ∧ (M.fr z').Realises p.1 T' := by
    filter_upwards [hgood'] with p ⟨⟨z₁, T₁, h1, h2⟩, h3, h4, h5⟩
    have h6 : η p.1 = (l p.1 / x p.1 (e (.inl j₀))) • z₁.1 ∘ e ∘ .inl := by rw [hη, ← h1]
    obtain ⟨z₂, h7, h8⟩ := move z₁ _ _ (div_ne_zero h3 h4) (h6 ▸ solve_rel h5 p.2)
    obtain ⟨T₂, h9⟩ := realises_of_equal hH hd h2 h8
    refine ⟨z₂, T₂, funext (e.surjective.forall.2 fun q => ?_), h9⟩
    rw [hΨ, h6]
    exact (congrFun h7 q).symm
  refine ⟨_, _, _, inferInstance, Ψ, v, hΨa, hv ▸ hpt z m hηm (hηm ▸ hi), (injective_iff_map_eq_zero _).2 fun u hu => ?_,
    hΨr.mono ?_, ?_⟩
  · obtain ⟨c, hc'⟩ := scaling M hRi hSt hΨa hΨr hu
    have h1 : l u.1 = 0 := eq_zero_of_fderiv hΨa hu (e (.inl j₀)) (l.comp (ContinuousLinearMap.fst ℂ _ _)) <|
      hgood'.mono fun p hp => by simp [hΨ, hη, hp.2.2.1]
    have h2 : c = 0 := by simpa [hl, hc', hv1, hj, hc] using h1
    refine Prod.ext (by simp [hc', h2]) (funext fun j => ?_)
    exact eq_zero_of_fderiv hΨa hu (e (.inr j)) ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℂ _ _)) <|
      .of_forall fun p => (hΨ p _).trans (solve_ne _ _ j)
  · rintro p ⟨z', -, h1, -⟩
    rw [h1]
    exact z'.2
  · have h0 : Tendsto (Subtype.val : Pts X → _) (𝓝 z) (Filter.map Ψ (𝓝 v)) := by
      refine tendsto_of_subseq_tendsto fun y hy => ?_
      obtain ⟨φ, μ, hφ, hμ, hr⟩ := hL ℓ g d X M y z m T hy hm
      have hy' : ∀ i, Tendsto (fun t => (y (φ t)).1 i) atTop (𝓝 (z.1 i)) :=
        tendsto_pi_nhds.1 (((continuous_subtype_val.tendsto z).comp hy).comp hφ.tendsto_atTop)
      obtain ⟨s, hs⟩ : ∃ s : ℕ → ℂ, s = fun t => (y (φ t)).1 (e (.inl j₀)) / l (μ t) := ⟨_, rfl⟩
      have hs1 : Tendsto s atTop (𝓝 1) := by
        have := (hy' (e (.inl j₀))).div ((l.continuous.tendsto' m _ hlm).comp hμ) hj
        rw [div_self hj] at this
        rw [hs]
        exact this
      have hν : Tendsto (fun t => (((μ t).1, (μ t).2.1, s t • (μ t).2.2) : Par g X.n d)) atTop (𝓝 m) := by
        simpa only [one_smul] using hμ.fst_nhds.prodMk_nhds
          (hμ.snd_nhds.fst_nhds.prodMk_nhds (hs1.smul hμ.snd_nhds.snd_nhds))
      have hw := hν.prodMk_nhds (tendsto_pi_nhds.2 fun j : {i // i ≠ i₀} => hy' (e (.inr j)))
      rw [← hv] at hw
      refine ⟨φ, (tendsto_map.comp hw).congr' ?_⟩
      filter_upwards [hν.eventually hgood, hμ.eventually hgood, hs1.eventually_ne one_ne_zero]
        with t ⟨⟨z₁, T₁, h1, h2⟩, _, h4, h5⟩ ⟨_, h6, _⟩ h7
      refine hpt _ _ ?_ h5
      obtain ⟨T', hT'⟩ := hr t
      obtain ⟨-, c, h8⟩ := unique _ _ (equal_of_realises (realises_smul hT' h7) h2)
      have h9 : l ((μ t).1, (μ t).2.1, s t • (μ t).2.2) = s t * l (μ t) := by
        simp only [hl, Pi.smul_apply, smul_eq_mul]
        ring
      have h10 : (y (φ t)).1 (e (.inl j₀)) = c * z₁.1 (e (.inl j₀)) := congrFun h8 j₀
      have h11 : s t * l (μ t) = c * z₁.1 (e (.inl j₀)) := by rw [hs, div_mul_cancel₀ _ h6, h10]
      rw [h1] at h4
      simp only [hη, h9, h11, h1, h8, mul_div_cancel_right₀ _ h4]
    exact (map_nhds_subtype_val (s := zeroLocus ℂ X.base) z).symm.le.trans h0

end AbelianMotives.ClassicalResults₂.SiegelFamily
