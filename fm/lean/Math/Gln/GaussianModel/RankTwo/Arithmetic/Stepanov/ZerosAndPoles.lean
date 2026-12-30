import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.AuxiliaryPolynomials
import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.DisjointPlaces
import Gln.GaussianModel.RankTwo.Square.Kernels.SharpLiouville

noncomputable section
namespace RankTwoForms.Arithmetic.Stepanov.LayerParameters₂
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Integers GaussianFoundations.Graphs Square Lin.Sub Filter Topology MeasureTheory Real Finset

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} (s : LayerParameters₂ Q) {ξ η ε δ ρ w : ℝ} {σ : Posn} {U X Y Z : L.Sub Unit}

structure Fine (δ : ℝ) : Prop where
  probe : sideOf s.ℓ ≤ δ
  thick : 1 ≤ δ * s.τ
  many : 1 ≤ δ * s.n

variable {s} in
theorem Fine.mono (f : s.Fine δ) (l : δ ≤ ε) : s.Fine ε := ⟨f.1.trans l, by have := s.τ_pos; grw [f.2, l], by grw [f.3, l]⟩

variable {s} in
theorem Fine.volume (f : s.Fine δ) : s.ℓ ≤ δ := (le_sideOf _).trans f.probe

def target (σ : Posn) (Z : L.Sub Unit) : L.Sub Unit := (Z ⊔ s.F.K (s.probe σ)) ⊓ s.F.T s.μ

theorem rankModulo_target_eq_share_mul_jets (l : X ≤ s.F.T s.μ) : exc X (s.target σ Z) = s.share * s.F.jets (s.probe σ) X Z := by
  rw [share_mul_jets, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, target]; congr 2; order

variable (Q) in
theorem exists_height_testElement_le (e : 0 < η) : ∃ δ > 0, ∀ s : LayerParameters₂ Q, s.Fine δ → ∀ σ,
    ht (s.F.K (s.probe σ) ⊓ s.F.T s.μ) ≤ s.share * (s.μ * exp σ.1) * (1 + η) := by
  obtain ⟨C, c, energy⟩ := Q.exists_E_strip
  obtain ⟨δ, p, d⟩ := ((show Continuous fun δ => exp δ + C * δ by fun_prop).continuousAt (x := 0).eventually_lt_const (u := 1 + η) (by simpa)).exists_gt
  refine ⟨δ, p, fun s f σ => le_of_mul_le_mul_left ?_ s.F.width_pos⟩
  have l := s.ℓ_pos; have m := s.τ_pos.trans_le s.τ_le_μ; have := s.F.width_pos; have := s.share_pos
  grw [s.F.ht_K_T_le (Q.tame_strip l.le) s.μ_le_width, comass_strip_le l.le l.le, energy _ _ _ l.le (by linarith [s.ℓ_le]) l.le,
    max_le (sub_le_self _ (s.profile_testElement σ).mass_nonneg) m.le, ← d]
  calc _ ≤ s.μ * (exp (σ.1 + δ) * (s.ℓ * s.ℓ)) + C * exp σ.1 * s.ℓ ^ 2 * (δ * s.μ) := by
        refine add_le_add (by have := f.probe; gcongr) (le_mul_of_one_le_right (by positivity) (by grw [f.thick, s.τ_le_μ]))
    _ = _ := by rw [exp_add, share]; field_simp

variable (Q) in
theorem exists_poles (e : 0 < η) : ∃ δ > 0, ∀ s : LayerParameters₂ Q, s.Fine δ → ∀ σ X Z, Bdl X → X ≤ s.F.T s.μ → Bdl Z → On s.F.sitesᶜ Z →
    ht (s.target σ Z) - ht (X ⊔ s.target σ Z) ≤ s.share * (ht Z + s.μ * exp σ.1 * (s.F.jets (s.probe σ) X Z + 2 * η)) := by
  obtain ⟨δ, p, slopes⟩ := Q.exists_slopesGe e
  obtain ⟨δ', p', high⟩ := exists_height_testElement_le Q e
  refine ⟨min δ δ', by positivity, fun s f σ X Z x l z o => ?_⟩
  have m := s.thick.trans s.τ_le_μ; have d := (f.mono (min_le_left ..)).volume
  have t := s.F.bundle_T s.μ; have k := Bdl.inf (s.bdl_K_testElement σ) t
  have oT := s.F.on_T s.μ; have oK := (On _).inf (s.F.on_K (s.probe σ)) oT
  have r : rk (s.F.K (s.probe σ) ⊓ s.F.T s.μ) = rk (s.F.T s.μ) - s.share := mul_left_cancel₀ s.F.width_ne_zero <| by
    rw [s.F.rk_K_T (s.profile_testElement σ) (by simpa using s.ell_mul_self_le_mu) s.μ_le_width, mul_sub, s.F.rk_T (by linarith) s.μ_le_width, share,
      mul_div_cancel₀ _ s.F.width_ne_zero, mass_testElement]
  have eq : s.target σ Z = s.F.K (s.probe σ) ⊓ s.F.T s.μ ⊔ Z ⊓ s.F.T s.μ := by
    have := inf_sup_pow (s.F.indep_K o (s.probe σ)).symm (s.F.indep_T o s.μ).symm
    rw [pow_unit] at this
    rw [← sup_inf_assoc_of_le _ inf_le_right, this, target]; order
  have low := slopes s.F s.μ σ s.ℓ s.ℓ (by linarith) s.μ_le_width s.ℓ_pos d s.ℓ_pos (by nlinarith) (X ⊔ s.target σ Z)
    (eq ▸ Bdl.sup x (Bdl.sup k (Bdl.inf z t))) (eq ▸ le_sup_left.trans le_sup_right) (sup_le l inf_le_right)
  have hb := (adds_layer (isSubbundlePair_bot z) ⟨k, t, inf_le_right⟩ (On.indep_compl ((On _).prod oK oT) ((On _).prod (On _).bot o)).symm).ht_eq
  have rb := rk_layer_pow (On.indep_compl oT o).symm (On.indep_compl oK o).symm inf_le_right
  have j := s.rankModulo_target_eq_share_mul_jets (σ := σ) (Z := Z) l
  simp [← eq, r] at hb rb
  rw [exc, sub_eq_iff_eq_add, rb] at j
  simp [j] at low
  have a := mul_le_mul_of_nonneg_left (high s (f.mono (min_le_right ..)) σ) (sub_nonneg.2 (rk_le_one Z))
  have := s.F.jets_nonneg (s.profile_testElement σ) X Z; have := rk_nonneg Z; have := s.share_pos
  linarith [show 0 ≤ s.share * (s.μ * exp σ.1) * η * (2 * rk Z + s.F.jets (s.probe σ) X Z) by positivity]

variable [Q.Crossings] {x : PrimePlace L}

theorem vanishes (u : 0 < Q.unit x) (m : x.1 ∈ primesIn 2 (σ.1 - ξ - 2)) (p : 0 ≤ ρ) (l : s.ℓ + ρ ≤ s.τ) (k : w ≤ s.F.width) (i : ℕ) :
    excessUpToDepth (s.F.K (s.layerStrip ξ i) ⊓ s.F.T w) (s.F.K (s.probe σ) ⊓ s.F.T w) x.2 (i * (ρ * exp σ.1 / x.1) * Q.unit x) = 0 := by
  rcases i.eq_zero_or_pos with rfl | one
  · simp
  refine Eq.trans (by simp only [zero_add]) (Crossings.vanishes s.F (τ := i * (ρ * exp σ.1 / x.1)) 1 u .zero (s.profile_layerStrip ξ i) (s.profile_testElement σ) k
    (.of_forall fun t h => ?_))
  rw [probe, strip_of_mem (mem_boxAt_of_strip h)]
  have h := mem_of_strip h
  simp only [one_smul, Prod.fst_add, RayPrime.frob_fst, mem_primesIn, Set.mem_Ico] at h m ⊢
  have e : exp σ.1 / x.1 * exp (-t.1) ≤ 1 := by rw [← exp_log (prime_pos x.1), ← exp_sub, ← exp_add, exp_le_one_iff]; linarith
  rw [layerStrip_apply, len, ite_eq_left ⟨by linarith, by linarith⟩, min_eq_left (by linarith [log_prime_pos x.1])]
  have one : (1 : ℝ) ≤ i := mod_cast one
  have := s.ℓ_pos; linear_combination (i : ℝ) * ρ * e + (i : ℝ) * l + s.ℓ * one

theorem reductionRankModulo_chain_le {θ} (u : 0 < Q.unit x) (p : 0 < θ) (h : Q.reductionRankModulo x θ (s.F.K (s.layerStrip 0 s.n)) (s.F.K (s.probe σ)) = 0)
    (y : On s.F.sitesᶜ Y) (z : On s.F.sitesᶜ Z) (U i) : Q.reductionRankModulo x θ (s.chain U i) (s.target σ Z) ≤
      s.share * (s.F.jets (s.probe σ) U Y + Q.reductionRankModulo x θ Y Z) + Q.loss x θ U (s.F.K (s.layerStrip 0 s.n)) + Q.loss x θ (s.F.T s.μ) (s.F.K (s.layerStrip 0 s.n)) := by
  have cork := s.F.corank_kernel_eq_mass_div_width (s.profile_testElement σ) (by simpa using s.ell_mul_self_le_mu.trans s.μ_le_width)
  have b := Q.reductionRankModulo_sup_pow x θ y z (s.F.on_K (s.probe σ))
  rw [pow_unit, cork, mass_testElement, ← share] at b
  rw [mul_add, ← b, share_mul_jets, target]
  set B := Z ⊔ s.F.K (s.probe σ)
  have zero := (Q.reductionRankModulo_mono x θ le_rfl (show _ ≤ B from le_sup_right)).trans h.le
  have onto := Q.reductionRankModulo_sup_le x θ (s.F.T s.μ) (s.F.K (s.layerStrip 0 s.n)) B
  rw [s.F.T_sup_K (s.profile_layerStrip ..) s.mass_layerStrip.le, Q.reductionRankModulo_of_ge _ _ u p le_top, ← excess_of_ge₂ le_top] at onto
  grw [Q.reductionRankModulo_inf_le, Q.reductionRankModulo_of_le x θ (s.chain_le U i), Q.reductionRankModulo_mono x θ (show s.chain U i ≤ _ from inf_le_left) le_rfl, Q.reductionRankModulo_sup_le,
    Q.reductionRankModulo_le_add x θ U B (Y ⊔ s.F.K (s.probe σ)) B, excess_self₃, Square.loss.eq_1 Q x θ B, Q.reductionRankModulo_swap _ B u p, excess_swap₂ _ B]
  linarith [excess_mono₃ (le_top (a := s.F.T s.μ)) (le_refl B)]

variable (Q) in
theorem integrable_excAt (Y Z : L.Sub Unit) (θ σ : ℝ) : Integrable (fun x => excessAtDepth Y Z x.2 (θ * Q.unit x)) (weights Q σ) := by
  have : Measurable Q.unit := measurable_from_prod_countable_right Crossings.measurable_unit
  exact .of_mem_Icc 0 (exc Y Z) (by fun_prop) (.of_forall fun _ => ⟨excAt_nonneg .., excessAt_le_excess ..⟩)

theorem zeros {θ} (p : 0 < ρ) (l : s.ℓ + ρ ≤ s.τ) (deep : s.n * s.τ * exp 2 ≤ θ) (u : Bdl U) (b : Bdl Z) (y : On s.F.sitesᶜ Y) (z : On s.F.sitesᶜ Z) :
    2 * s.share * ρ * exp σ.1 * (s.n * ((weights Q σ.1).real .univ * (s.F.jets (s.probe σ) (s.chain U 0) Z - s.F.jets (s.probe σ) U Y) -
      ∫ x, excessAtDepth Y Z x.2 (θ * Q.unit x) ∂weights Q σ.1) + (weights Q (σ.1 - 2)).real .univ * ∑ i ∈ range s.n, s.F.jets (s.probe σ) (s.chain U (i + 1)) Z) ≤
    ∑ i ∈ range s.n, ht (s.chain U i) + (ht (s.target σ Z) - ht (s.chain U 0 ⊔ s.target σ Z)) + ht U + 2 * ht (s.F.K (s.layerStrip 0 s.n)) := by
  have t := s.F.bundle_T s.μ; have k := s.bdl_K_band 0 s.n; have := s.n_pos; have := s.share_pos
  obtain ⟨g, g0, i, small, h⟩ := liouville_chain (Y := s.target σ Z) (s.bdl_chain_of_bdl u) (Bdl.inf (Bdl.sup b (by simp)) t) (s.chain_succ U) (s.chain_last.trans_le bot_le)
  have e := integrable_excAt Q Y Z θ σ.1
  have key := DivisorDominates.add_le (Q := Q) (σ := σ.1) (g := fun v => g v + colength U (s.F.K (s.layerStrip 0 s.n)) v + colength (s.F.T s.μ) (s.F.K (s.layerStrip 0 s.n)) v)
    (f := fun x => 2 * s.share * ρ * exp σ.1 * s.n * (s.F.jets (s.probe σ) (s.chain U 0) Z - s.F.jets (s.probe σ) U Y - excessAtDepth Y Z x.2 (θ * Q.unit x)))
    (f' := fun _ => 2 * s.share * ρ * exp σ.1 * ∑ i ∈ range s.n, s.F.jets (s.probe σ) (s.chain U (i + 1)) Z)
    ⟨by fun_prop, ?_⟩ ⟨by fun_prop, ?_⟩ (by fun_prop) fun v => add_nonneg (add_nonneg (g0 v) (by simp)) (by simp)
  · rw [integral_const_mul, integral_sub (by fun_prop) e, integral_add (by fun_prop) (by fun_prop), integral_add i (by fun_prop)] at key
    simp only [integral_const, smul_eq_mul] at key
    linarith [integral_colength_le u k, integral_colength_le t k, s.F.ht_T s.μ,
      ht_nonneg (Bdl.inf u k), ht_nonneg (Bdl.sup u k), ht_nonneg (Bdl.inf t k), ht_nonneg (Bdl.sup t k)]
  · filter_upwards [h, ae_le_excTo u k, ae_le_excTo t k] with v h h₁ h₂ q m o
    have q0 := prime_pos q
    have zero := s.vanishes (ξ := 0) (σ := σ) o (by rwa [sub_zero]) p.le l le_rfl s.n
    have le : s.n * (ρ * exp σ.1 / q) ≤ θ := by
      have := s.τ_pos
      rw [mul_div_assoc, ← exp_log q0, ← exp_sub, ← mul_assoc]; refine le_trans ?_ deep
      gcongr <;> linarith [s.ℓ_pos, (mem_primesIn.1 m).1]
    have d0 : 0 < s.n * (ρ * exp σ.1 / q) := by positivity
    generalize hd : s.n * (ρ * exp σ.1 / q) = d at zero le d0
    have a := mul_pos d0 o
    have main := mul_le_mul_of_nonneg_left (s.reductionRankModulo_chain_le (σ := σ) o d0 (by simpa [Q.reductionRankModulo_eq] using .inr (by simpa using zero)) y z U 0) a.le
    have deeper : excessUpToDepth Y Z v (d * Q.unit (q, v)) ≤ d * Q.unit (q, v) * excessAtDepth Y Z v (θ * Q.unit (q, v)) :=
      (excessUpToDepth_le_mul Y Z v a.le).trans (mul_le_mul_of_nonneg_left (monotone_excAt Y Z v (by gcongr)) a.le)
    replace h := (h _ a.le).1; specialize h₁ _ a.le; specialize h₂ _ a.le
    rw [Q.excTo_eq_reductionRankModulo (q, v)] at h h₁ h₂ deeper
    rw [s.rankModulo_target_eq_share_mul_jets (s.chain_le ..)] at h
    rw [← mul_assoc, show Q.unit (q, v) / (2 * q) * (2 * s.share * ρ * exp σ.1 * s.n) = s.share * (d * Q.unit (q, v)) by rw [← hd]; ring]
    unfold Square.loss at main
    linarith [mul_le_mul_of_nonneg_left deeper this.le]
  · filter_upwards [h] with v h q m o
    have := (h (ρ * exp σ.1 / q * Q.unit (q, v)) (by positivity)).2.trans <| sum_nonpos fun i _ =>
      (Crossings.excTo_mono inf_le_right (inf_le_inf_right _ le_sup_right)).trans (mul_assoc (i : ℝ) .. ▸ s.vanishes o m p.le l s.μ_le_width i).le
    simp only [s.rankModulo_target_eq_share_mul_jets (s.chain_le ..), ← mul_sum] at this
    linear_combination this + colength_nonneg U (s.F.K (s.layerStrip 0 s.n)) v + colength_nonneg (s.F.T s.μ) (s.F.K (s.layerStrip 0 s.n)) v

variable (Q) in
theorem stepanov (e : 0 < ε) : ∃ δ > 0, ∀ᶠ σ in Posn.atTop, ∀ s : LayerParameters₂ Q, s.Fine δ → ∀ θ ≥ s.n * s.τ * exp 2, ∀ U Y Z, Bdl U → Bdl Z → On s.F.sitesᶜ Y →
    On s.F.sitesᶜ Z → ht U + s.F.width ≤ δ * s.share * exp σ.1 → ht Z ≤ δ * s.τ * exp σ.1 →
      s.mean σ U Z ≤ ∫ x, excessAtDepth Y Z x.2 (θ * Q.unit x) ∂weights Q σ.1 + s.F.jets (s.probe σ) U Y + ε := by
  obtain ⟨η, p, η₁, η₂⟩ := ((eventually_le_nhds one_half_pos).and (eventually_le_nhds (show 0 < ε / 12 by positivity))).exists_gt
  obtain ⟨δ', p', poles⟩ := exists_poles Q p
  obtain ⟨C, c, band⟩ := exists_height_band_le_mul_width Q
  obtain ⟨δ, d, δ₁, δ₂⟩ := ((eventually_le_nhds p').and (eventually_le_nhds (show 0 < η / C by positivity))).exists_gt
  rw [le_div_iff₀ (by positivity)] at δ₂
  have δ₃ : δ ≤ η := by nlinarith
  have pnt := (tendsto_weights Q).eventually (Icc_mem_nhds (show 1 - η < 1 by linarith) (show 1 < 1 + η by linarith))
  refine ⟨δ, d, ?_⟩
  filter_upwards [Posn.tendsto_fst_atTop.eventually pnt, (tendsto_atTop_add_const_right _ (-2) Posn.tendsto_fst_atTop).eventually pnt]
    with σ w₁ w₂ s f θ deep U Y Z u b y z hU hZ
  replace poles := poles s (f.mono δ₁) σ _ Z (s.bdl_chain_of_bdl u 0) (s.chain_le ..) b z
  replace f := f.mono δ₃
  have n : (1 : ℝ) ≤ s.n := mod_cast s.n_pos
  have t := s.thick; have m := s.share_pos
  have j (X Y : L.Sub Unit) : 0 ≤ s.F.jets (s.probe σ) X Y ∧ s.F.jets (s.probe σ) X Y ≤ 1 :=
    ⟨s.F.jets_nonneg (s.profile_testElement σ) .., by simpa using s.F.jets_le_card (s.profile_testElement σ) X Y⟩
  have low {ξ i} (x : ξ ≤ 2) (l : i ≤ s.n) : ht U + ht (s.F.K (s.layerStrip 0 s.n)) + ht (s.F.K (s.layerStrip ξ i)) ≤ 2 * η * s.share * exp σ.1 * s.τ := by
    grw [band s _ x _ l, band s _ zero_le_two _ le_rfl, ← t, ← δ₂]; nlinarith [ht_nonneg u]
  have key := s.zeros (σ := σ) (ρ := (1 - η) * s.τ) (by nlinarith) (by nlinarith [f.volume]) deep u b y z
  obtain ⟨r, hr⟩ : ∃ r, ∑ i ∈ range s.n, s.F.jets (s.probe σ) (s.chain U (i + 1)) Z = s.n * r := ⟨_, (mul_div_cancel₀ _ (by positivity)).symm⟩
  have r₀ : 0 ≤ r := nonneg_of_mul_nonneg_right (hr ▸ sum_nonneg fun _ _ => (j ..).1) (by positivity)
  have r₁ : r ≤ 1 := le_of_mul_le_mul_left (hr.ge.trans ((sum_le_sum fun _ _ => (j ..).2).trans (by simp))) (by positivity)
  have mean : s.mean σ U Z ≤ r + η := by
    have := sum_range_sub' (fun i => s.F.jets (s.probe σ) (s.chain U i) Z) s.n
    rw [sum_sub_distrib, hr, chain_last, s.F.bot_jets] at this
    rw [mean, div_le_iff₀ (by positivity)]; linarith [j (s.chain U 0) Z, f.many]
  have i₀ : 0 ≤ ∫ x, excessAtDepth Y Z x.2 (θ * Q.unit x) ∂weights Q σ.1 := integral_nonneg fun _ => excAt_nonneg ..
  have sum := sum_le_card_nsmul (range s.n) _ _ fun i k => (s.ht_chain_le u i).trans (low le_rfl (mem_range.1 k).le)
  have last := (low zero_le_two le_rfl).trans (le_mul_of_one_le_left (by positivity) n)
  obtain ⟨a₀, a₁⟩ := j (s.chain U 0) Z; obtain ⟨j₀, j₁⟩ := j U Y
  replace hZ : ht Z ≤ η * (s.n * s.τ) * exp σ.1 := by grw [hZ, δ₃, ← s.τ_le]
  have hμ : s.μ ≤ (2 + 2 * η) * (s.n * s.τ) := by unfold μ len; gcongr; linarith [f.probe]
  grw [hZ, hμ] at poles
  rw [card_range, nsmul_eq_mul] at sum
  rw [hr] at key
  simp only [← sub_eq_add_neg] at w₂
  generalize ∫ x, excessAtDepth Y Z x.2 (θ * Q.unit x) ∂weights Q σ.1 = I, s.F.jets (s.probe σ) (s.chain U 0) Z = a, s.F.jets (s.probe σ) U Y = e,
    (weights Q σ.1).real .univ = w, (weights Q (σ.1 - 2)).real .univ = w' at *
  have count : (1 - η) * (w * (a - e) - I + w' * r) ≤ (1 + η) * (a + 2 * η) + 5 / 2 * η :=
    le_of_mul_le_mul_left (a := 2 * s.share * s.τ * exp σ.1 * s.n) (by linarith only [key, sum, last, poles]) (by positivity)
  have : a - e - I + r - 2 * η ≤ w * (a - e) - I + w' * r := by nlinarith only [w₁.1, w₁.2, w₂.1, a₀, a₁, j₀, j₁, r₀, r₁, p]
  have := (mul_le_mul_of_nonneg_left this (by linarith only [η₁])).trans count
  nlinarith only [this, mean, a₁, j₀, r₁, i₀, p, η₁, η₂]

end RankTwoForms.Arithmetic.Stepanov.LayerParameters₂
