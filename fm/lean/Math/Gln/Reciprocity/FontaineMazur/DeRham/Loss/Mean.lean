import Gln.Reciprocity.FontaineMazur.DeRham.Loss.TameExtension

noncomputable section

open Filter Topology MeasureTheory MetricLattice RealFiltration Finset
open scoped BigOperators NNReal

namespace FontaineMazurTheory.DeRham

variable {Λ : DepthSpace} {G : Ground Λ} {K : Type} [Fintype K] {Δ : ℝ} {ϖ : Λ}

theorem Loss.integrable_contact (h : 0 ≤ ϖ) (x y : RealFiltration G.Sub) : Integrable fun s => contact ϖ (x.step s) (y.step s) := by
  refine ((integrable_gap x y).const_mul (size ϖ)).mono' ((show Continuous fun p : G.Sub × G.Sub => contact ϖ p.1 p.2 by fun_prop).comp_stronglyMeasurable
    (x.antitone_step.stronglyMeasurable_of_val.prodMk y.antitone_step.stronglyMeasurable_of_val)).aestronglyMeasurable (.of_forall fun s => ?_)
  simpa [contact_of_le] using abs_contact_sub_le h (x.step s) (y.step s) (y.step s) (y.step s)

variable [G.Perms]

namespace Energy

theorem eventually_submodular (L : Energy G K ϖ Δ) {a : ℝ} {y y' : K → RealFiltration G.Sub} (p : ∀ κ, (y κ).IsBounded a)
    (q : ∀ κ, (y' κ).IsBounded a) : ∀ᶠ δ : ℝ in atTop, size ϖ * (L (y ⊓ y') + L (y ⊔ y') - L y - L y') ≤
      𝔼 κ, ∫ s, contact (δ • ϖ) ((y κ).step s) ((y' κ).step s) := by
  obtain ⟨δ, hδ, le⟩ := L.isEnergy.submodular p q
  have pos := L.isEnergy.pos.le
  filter_upwards [eventually_ge_atTop δ] with η ge
  exact le.trans <| expect_le_expect fun κ _ => integral_mono (Loss.integrable_contact (smul_nonneg hδ pos) _ _)
    (Loss.integrable_contact (smul_nonneg (hδ.trans ge) pos) _ _) fun s =>
      contact_mono (smul_nonneg hδ pos) (smul_le_smul_of_nonneg_right ge pos) _ _

@[simps] def mono (L : Energy G K ϖ Δ) {Δ' : ℝ} (le : Δ ≤ Δ') : Energy G K ϖ Δ' :=
  ⟨L, { L.isEnergy with toIsTame := L.isEnergy.mono le }, L.continuous⟩

@[simps] def rescale (L : Energy G K ϖ Δ) {e : ℝ} (pos : 0 < e) : Energy G K (e • ϖ) (Δ / e) where
  toFun y := L y / e
  continuous := L.continuous.div_const e
  isEnergy :=
  { const_nonneg := div_nonneg L.isEnergy.const_nonneg pos.le
    of_le ha p q le := by
      rw [← sub_div, abs_div, abs_of_pos pos]
      exact (div_le_div_of_nonneg_right (L.isEnergy.of_le ha p q le) pos.le).trans_eq (by ring)
    pos := (smul_nonneg pos.le L.isEnergy.pos.le).lt_of_ne' (smul_ne_zero pos.ne' L.isEnergy.pos.ne')
    fixed p := by simp [L.isEnergy.fixed p]
    translate p c := by rw [L.isEnergy.translate p]
    perm p g := by rw [L.isEnergy.perm p]
    rename p f := by rw [L.isEnergy.rename p]
    submodular p q := by
      obtain ⟨δ, hδ, le⟩ := L.isEnergy.submodular p q
      refine ⟨δ / e, by positivity, ?_⟩
      rw [smul_smul, div_mul_cancel₀ _ pos.ne']
      refine le_of_eq_of_le ?_ le
      simp; field_simp }

@[simps] def overClusters {ι : Type} [Fintype ι] [Nonempty ι] {S : ι → Type} [∀ i, Fintype (S i)] (L : ∀ i, Energy G (S i) ϖ Δ)
    (c : ∀ i, S i → K) (even : ∀ f : K → ℝ, 𝔼 i, 𝔼 s, f (c i s) = 𝔼 κ, f κ) : Energy G K ϖ Δ where
  toFun y := 𝔼 i, L i fun s => y (c i s)
  continuous := by
    simp only [expect_eq_sum_div_card]
    exact (continuous_finset_sum _ fun i _ => (L i).continuous.comp (by fun_prop)).div_const _
  isEnergy :=
  { const_nonneg := (L Classical.ofNonempty).isEnergy.const_nonneg
    of_le ha p q le := by
      rw [← expect_sub_distrib, ← even, mul_expect]
      exact (abs_expect_le _ _).trans (expect_le_expect fun i _ => (L i).isEnergy.of_le ha (fun _ => p _) (fun _ => q _) fun _ => le _)
    pos := (L Classical.ofNonempty).isEnergy.pos
    fixed p := expect_eq_zero fun i _ => (L i).isEnergy.fixed p
    translate p b := expect_congr rfl fun i _ => (L i).isEnergy.translate (fun _ => p _) b
    perm p g := expect_congr rfl fun i _ => (L i).isEnergy.perm (fun s => p (c i s)) g
    rename p f := expect_congr rfl fun i _ => (L i).isEnergy.rename (fun _ => p _) f
    submodular p q := by
      obtain ⟨δ, hδ, le⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i =>
        (L i).eventually_submodular (fun s => p (c i s)) fun s => q (c i s))).exists
      refine ⟨δ, hδ, ?_⟩
      rw [← expect_add_distrib, ← expect_sub_distrib, ← expect_sub_distrib, ← even, mul_expect]
      exact expect_le_expect fun i _ => le i }

theorem exists_overPrimes {ι : Type*} {s : Finset ι} (ne : s.Nonempty) {d : ι → Λ} (apart : Depth.Apart s d) (sum : ∑ i ∈ s, d i = ϖ)
    {f : ι → (K → RealFiltration G.Sub) → ℝ} (h : ∀ i ∈ s, ∃ L : Energy G K (d i) Δ, L.toFun = f i) :
    ∃ L : Energy G K ϖ Δ, L.toFun = fun y => (∑ i ∈ s, size (d i) * f i y) / size ϖ := by
  have E (i) (hi : i ∈ s) : IsEnergy (d i) Δ (f i) := (h i hi).elim fun L e => e ▸ L.isEnergy
  have cont (i) (hi : i ∈ s) : Continuous (f i) := (h i hi).elim fun L e => e ▸ L.continuous
  have pos : 0 < ϖ := sum ▸ sum_pos (fun i hi => (E i hi).pos) ne
  have pos' : 0 < size ϖ := size_pos pos
  have same {y y'} (e : ∀ i ∈ s, f i y = f i y') :
      (∑ i ∈ s, size (d i) * f i y) / size ϖ = (∑ i ∈ s, size (d i) * f i y') / size ϖ := by
    rw [sum_congr rfl fun i hi => by rw [e i hi]]
  refine ⟨⟨fun y => (∑ i ∈ s, size (d i) * f i y) / size ϖ,
    ⟨⟨(E _ ne.choose_spec).const_nonneg, fun ha p q le => ?_⟩, pos, fun p => ?_, fun p c => same fun i hi => (E i hi).translate p c,
    fun p g => same fun i hi => (E i hi).perm p g, fun p g => same fun i hi => (E i hi).rename p g, fun {a y y'} p q => ?_⟩,
    (continuous_finset_sum _ fun i hi => continuous_const.mul (cont i hi)).div_const _⟩, rfl⟩
  · rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos pos', div_le_iff₀' pos', ← sum, size_sum, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    have := size_pos (E i hi).pos
    rw [← mul_sub, abs_mul, abs_of_pos this]
    exact mul_le_mul_of_nonneg_left ((E i hi).of_le ha p q le) this.le
  · rw [sum_eq_zero fun i hi => by rw [(E i hi).fixed p, mul_zero], zero_div]
  · obtain ⟨δ, hδ, le⟩ := ((eventually_ge_atTop 0).and ((eventually_all_finset s).2 fun i hi =>
      show ∀ᶠ δ : ℝ in atTop, size (d i) * (f i (y ⊓ y') + f i (y ⊔ y') - f i y - f i y') ≤
        𝔼 κ, ∫ t, contact (δ • d i) ((y κ).step t) ((y' κ).step t) from eventually_submodular ⟨_, E i hi, cont i hi⟩ p q)).exists
    refine ⟨δ, hδ, le_of_eq_of_le ?_ ((sum_le_sum le).trans_eq ?_)⟩
    · simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_div_cancel₀ _ pos'.ne']
    · rw [← expect_sum_comm]
      refine expect_congr rfl fun κ _ => ?_
      rw [← integral_finset_sum _ fun i hi => Loss.integrable_contact (smul_nonneg hδ (E i hi).pos.le) _ _]
      simp only [← sum, smul_sum, contact_sum (apart.smul fun _ _ => hδ)]

end Energy

end FontaineMazurTheory.DeRham
