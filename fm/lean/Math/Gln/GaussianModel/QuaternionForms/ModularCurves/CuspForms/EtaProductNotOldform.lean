import Gln.GaussianModel.QuaternionForms.ModularCurves.CuspForms.EtaProduct

noncomputable section
namespace QuaternionForms.Modular.Forms
open Filter Function UpperHalfPlane Asymptotics
open scoped NumberTheorySymbols Topology

variable {N p : ℕ} {f g : ℍ → ℂ} {W γ : Mat} {ε c : ℂ}

theorem fricke_mem (hN : 0 < N) (hf : f ∈ cusp N) : sl (fricke N) f ∈ cusp N := by
  refine ⟨sl_tame hf.1 ((atkinLehner_fricke N).pos hN), fun γ h => ?_⟩
  have := IsAtkinLehnerMatrix.mul (M := N) (p := 1) (A := fricke N) (B := γ)
  rw [mul_one] at this
  rw [← sl_mul ((atkinLehner_fricke N).pos hN) h.pos, (this (atkinLehner_fricke N) h).sl_congr (atkinLehner_fricke N) dvd_rfl hN hf]

theorem hecke_tendsto (hp : 0 < p) (i) : Tendsto (gl (heckeMatrix p i) • · : ℍ → ℍ) atImInfty atImInfty :=
  tendsto_smul_atImInfty (by rw [gl_apply (by simpa)]; cases i <;> simp [heckeMatrix])

theorem tendsto_div_etaFour_atImInfty (hp : p.Prime) (hf : f ∈ cusp N) (h : f + ε • up p f = c • etaFour p) : Tendsto (fun τ => f τ / etaFour 1 τ) atImInfty (𝓝 0) := by
  have h2 := hp.two_le
  have ne (τ) : nome τ ≠ 0 := Complex.exp_ne_zero _
  have mono {j k : ℕ} (h : k ≤ j) : (nome · ^ j) =O[atImInfty] (nome · ^ k) := isBigO_of_le _ fun τ => by
    simpa only [norm_pow] using pow_le_pow_of_le_one (norm_nonneg (nome τ)) (Periodic.norm_qParam_lt_one one_pos τ.2).le h
  have hF : etaFour p =O[atImInfty] (nome · ^ (p + 1)) := isBigO_of_div_tendsto_nhds (by simp [ne]) _ (etaFour_tendsto hp.pos)
  have step (k : ℕ) (h1 : 1 ≤ k) (hk : k ≤ p) (hO : f =O[atImInfty] (nome · ^ k)) : f =O[atImInfty] (nome · ^ (k + 1)) := by
    have := hO.comp_tendsto (hecke_tendsto hp.pos none)
    simp only [comp_def, nome_heckeMatrix_smul hp.pos, ← pow_mul] at this
    refine (((hF.trans (mono (by omega))).const_mul_left c).sub ((this.trans (mono (by nlinarith))).const_mul_left (ε * p))).congr_left fun τ => ?_
    simpa [up_apply, sub_eq_iff_eq_add, mul_assoc] using (congrFun h τ).symm
  have h1 : f =O[atImInfty] (nome · ^ 1) := .of_norm_right (by
    simpa [nome, Periodic.norm_qParam] using (tame_zero hf.1).exp_decay_atImInfty one_pos (periodic_one hf) hf.1.1 (tame_zero hf.1).isBoundedAtImInfty)
  have := ((step 2 one_le_two h2 (step 1 le_rfl hp.pos h1)).trans_isLittleO
    ((isLittleO_pow_pow (lt_add_one 2)).comp_tendsto tendsto_nome_atImInfty)).tendsto_div_nhds_zero.div (etaFour_tendsto one_pos) one_ne_zero
  simpa [Pi.div_def, div_div_div_cancel_right₀ (pow_ne_zero 2 (ne _))] using this

theorem sl_div (h : 0 < γ.det) (τ : ℍ) : sl γ f τ / sl γ g τ = f (gl γ • τ) / g (gl γ • τ) :=
  mul_div_mul_right _ _ (div_ne_zero (mod_cast h.ne') (pow_ne_zero _ (den_ne h τ)))

theorem two_cusps (hp : p.Prime) (h : γ.det = 1) (hc : ¬ (p : ℤ) ∣ γ 1 0) : ∃ i, ∀ f ∈ cusp p, sl γ f = sl (heckeMatrix p i) (sl (fricke p) f) := by
  obtain ⟨k, ⟨b, hb⟩, -⟩ := exists_slope (b := γ 1 1) (c := 0) (d := 0) hp hc (by simp)
  have pos : 0 < γ.det := by simp [h]
  rw [Matrix.det_fin_two] at h
  have hB : IsAtkinLehnerMatrix p 1 !![-γ 1 0, -b; p * γ 0 0, γ 0 1 - γ 0 0 * k.1] := .of_det (by simp; grind) (by simp)
  refine ⟨some k, fun f hf => ?_⟩
  conv_lhs => rw [← (atkinLehner_fricke p).sl_sl dvd_rfl hp.pos hf, ← sl_mul ((atkinLehner_fricke p).pos hp.pos) pos]
  conv_rhs => rw [← (fricke_mem hp.pos hf).2 _ hB, ← sl_mul hB.pos (hecke_pos hp _)]
  congr 2
  simp only [mat_ext, mul_entry]; simp [heckeMatrix, fricke]; grind

theorem eq_zero_of_add_smul_up_eq_smul_etaFour (hp : p.Prime) (hf : f ∈ cusp 23) (hε : ε * ε = 1) (h : f + ε • up p f = c • etaFour p) : f = 0 := by
  have h23 : Nat.Prime 23 := by decide
  have hG : etaFour 1 ∈ cusp 23 := etaFour_mem one_pos
  have hg := fricke_mem h23.pos hf
  obtain ⟨κ, hκ⟩ := etaFour_fricke hp.pos
  obtain ⟨μ, hμ⟩ := etaFour_fricke one_pos
  have e1 (g) : sl (fricke (23 * p)) g = up p (sl (fricke 23) g) := by
    rw [← sl_mul (atkinLehner_fricke 23).pos (hecke_pos hp _)]; simp [fricke, heckeMatrix]
  have e2 := (atkinLehner_fricke (23 * p)).sl_sl dvd_rfl (by simp [hp.pos]) (cusp_mono (by simp) hg)
  rw [e1 (sl (fricke 23) f), (atkinLehner_fricke 23).sl_sl dvd_rfl h23.pos hf] at e2
  have t1 := tendsto_div_etaFour_atImInfty hp hf h
  have t2 := tendsto_div_etaFour_atImInfty (ε := ε) (c := ε * (c * κ)) hp hg (by
    have := congrArg (ε • sl (fricke (23 * p)) ·) h
    simpa only [map_add, map_smul, e2, hκ, e1 f, smul_add, smul_smul, hε, one_smul, add_comm] using this)
  obtain ⟨u, hu⟩ := const_of_bounded (N := 23) (P := fun τ => f τ / etaFour 1 τ) (hf.1.1.div hG.1.1 (etaFour_ne one_pos))
    (fun γ τ => by rw [← sl_div (atkinLehner_one_coe_gamma0 γ).pos, hf.2 _ (atkinLehner_one_coe_gamma0 γ), hG.2 _ (atkinLehner_one_coe_gamma0 γ)]) fun γ hγ => by
      simp only [← sl_div (γ := γ) (by simp [hγ])]
      by_cases hc : ((23 : ℕ) : ℤ) ∣ γ 1 0
      · rw [hf.2 _ (.of_det hγ hc), hG.2 _ (.of_det hγ hc)]
        exact t1.isBigO_one ℝ
      obtain ⟨i, hi⟩ := two_cusps h23 hγ hc
      simp only [hi _ hf, hi _ hG, sl_div (hecke_pos h23 i)]
      rw [show sl (fricke 23) _ = _ from hμ]
      exact (((t2.comp (hecke_tendsto h23.pos i)).div_const μ).congr fun τ => (div_mul_eq_div_div_swap ..).symm).isBigO_one ℝ
  obtain rfl : u = 0 := tendsto_nhds_unique tendsto_const_nhds (t1.congr (congrFun hu))
  exact funext fun τ => by simpa [etaFour_ne] using congrFun hu τ

theorem exists_new (hp : p.Prime) (h23 : ¬ p ∣ 23) (hW : IsAtkinLehnerMatrix (23 * p) p W) :
    ∃ ε : ℂ, ∃ f ∈ cusp (23 * p), f ≠ 0 ∧ sl W f = ε • f ∧ hecke (23 * p) p f + sl W f = 0 := by
  obtain ⟨ε, hε, hF⟩ : ∃ ε : ℂ, ε * ε = 1 ∧ sl W (etaFour p) = ε • etaFour p :=
    ⟨J(p | 23), by rw [← sq]; exact_mod_cast jacobiSym.sq_one (a := p) (b := 23) (hp.coprime_iff_not_dvd.2 h23),
      funext fun τ => by simp [hW.sl_etaFour hp.pos dvd_rfl, etaFour, Nat.div_self hp.pos]; ring⟩
  let L : cusp 23 × ℂ →ₗ[ℂ] ℍ → ℂ := ((1 + ε • up p) ∘ₗ (cusp 23).subtype).coprod (LinearMap.toSpanSingleton ℂ _ (etaFour p))
  have hL (x) : L x = x.1.1 + ε • up p x.1 + x.2 • etaFour p := rfl
  have old (f : cusp 23) : f.1 ∈ cusp (23 * p) := cusp_mono (by simp) f.2
  have mem (x) : L x ∈ cusp (23 * p) :=
    add_mem (add_mem (old x.1) (Submodule.smul_mem _ _ (up_mem hp x.1.2))) (Submodule.smul_mem _ _ (etaFour_mem hp.pos))
  obtain ⟨x, hx, h0⟩ := (Submodule.ne_bot_iff _).1 <| LinearMap.ker_ne_bot_of_finrank_lt
    (f := ((hecke (23 * p) p + sl W) ∘ₗ L).codRestrict (cusp 23) fun x => trace_mem hp hW (mem x)) (by simp)
  refine ⟨ε, L x, mem x, fun h => h0 ?_, ?_, congrArg Subtype.val hx⟩
  · have := eq_zero_of_add_smul_up_eq_smul_etaFour (c := -x.2) hp x.1.2 hε (by rwa [_root_.neg_smul, eq_neg_iff_add_eq_zero])
    exact Prod.ext (Subtype.ext this) (by simpa [hL, this, etaFour_ne hp.pos] using congrFun h I)
  · have := hW.sl_sl (by simp) hp.pos (old x.1)
    rw [hW.sl_eq_up_of_mem_cusp hp x.1.2] at this
    simp only [hL, map_add, map_smul, this, hW.sl_eq_up_of_mem_cusp hp x.1.2, hF, smul_add, smul_smul, hε]
    module

end QuaternionForms.Modular.Forms
