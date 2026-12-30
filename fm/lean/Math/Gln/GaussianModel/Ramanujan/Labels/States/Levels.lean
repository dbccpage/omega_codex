import Gln.GaussianModel.Ramanujan.Labels.States.RescaledCopies
import Gln.GaussianModel.Ramanujan.Labels.Mixtures.Basic

noncomputable section

namespace RamanujanBound.Labels

open GaussianFoundations Maass Lin.Sub MeasureTheory Finset Real
open GaussianFoundations.Flag (Integrates)

variable {L : Lin} [Tensor L] {Γ Ω J ι κ : Type} [Group Γ] [MulAction Γ Ω] [MeasurableSpace Ω] [Fintype J] [Finite ι] [Fintype κ]
  (μ : Measure Ω) (P : SimpleFunc Ω κ) (ψ ψ' : SimpleFunc Ω (J → L.Sub ι))

def massOf (Z : L.Sub ι) : ℝ := ∫ ω, ∑ r, rk (ψ ω r ⊓ Z) ∂μ

structure Densities [Complete L] (T : Finset Γ) (g : Γ → κ → L.Map ι ι) (m ε : ℝ) : Prop where
  pos : 0 < m
  le (ω) : ∑ r, rk (ψ ω r) ≤ m
  large : m - ε * m ≤ massOf μ ψ' ⊤
  gain : gibbs (massOf μ ψ) - ∑ A, gibbs (massOf (μ.restrict (P ⁻¹' {A})) ψ) ≤ ε * m
  one_mem : 1 ∈ T
  one : g 1 = 1
  injective (γ A) : Function.Injective (g γ A)
  move : ∀ γ ∈ T, ∀ ω r, ∀ v ∈ ψ' ω r, g γ (P ω) v ∈ ψ (γ • ω) r
  mul : ∀ γ ∈ T, ∀ δ ∈ T, γ * δ ∈ T → ∀ ω r, ∀ v ∈ ψ' ω r, g γ (P (δ • ω)) (g δ (P ω) v) = g (γ * δ) (P ω) v

def defect (ρ' : L.Sub ι) (σ σ' : κ → L.Sub ι) : ℝ := ∑ A, rk (σ A) - rk (univ.sup σ) + (rk ρ' - ∑ A, rk (σ' A))

structure Levels (T : Finset Γ) (g : Γ → κ → L.Map ι ι) (m ε : ℝ) (n : ℕ) (t : ℕ → ℝ) (ρ : ℕ → L.Sub ι) (σ : ℕ → κ → L.Sub ι) : Prop where
  pos (i) : 0 < t i
  ratio (i) : t (i + 1) ≤ (1 + ε) * t i
  whole : ∃ τ > 0, ∀ i : Fin n, ∃ k : ℕ, t (i + 1) = τ * k
  first : t 0 * (Fintype.card κ * Nat.card ι) ≤ ε * m
  last : ρ n = ⊥
  anti (i) : ρ (i + 1) ≤ ρ i
  anti' (i A) : σ (i + 1) A ≤ σ i A
  move : ∀ γ ∈ T, ∀ i A, ∀ v ∈ σ i A, g γ A v ∈ ρ i
  slope (i Z) : massOf μ ψ Z - massOf μ ψ (ρ i) ≤ t i * (rk Z - rk (ρ i))
  slope' (i A Z) : massOf (μ.restrict (P ⁻¹' {A})) ψ' Z - massOf (μ.restrict (P ⁻¹' {A})) ψ' (σ i A) ≤ t i * (rk Z - rk (σ i A))
  small : ∑ i : Fin n, t (i + 1) * defect (ρ (i + 1)) (σ i) (σ (i + 1)) ≤ ε * m

variable [IsFiniteMeasure μ]

theorem sum_integral_parts {α : Type} (s : SimpleFunc Ω α) (F : κ → α → ℝ) : ∑ A, ∫ ω in P ⁻¹' {A}, F A (s ω) ∂μ = ∫ ω, F (P ω) (s ω) ∂μ := by
  classical
  simp only [← integral_indicator (P.measurableSet_fiber _)]
  rw [← integral_finsetSum _ fun A _ => (integrable_step μ s (F A)).indicator (P.measurableSet_fiber _)]; simp [Set.indicator_apply]

theorem sum_massOf (Z) : ∑ A, massOf (μ.restrict (P ⁻¹' {A})) ψ Z = massOf μ ψ Z := sum_integral_parts μ P ψ fun _ X => ∑ r, rk (X r ⊓ Z)

theorem massOf_sub (X Y) : massOf μ ψ Y - massOf μ ψ X = ∫ ω, ∑ r, (rk (ψ ω r ⊓ Y) - rk (ψ ω r ⊓ X)) ∂μ := by
  simp only [sum_sub_distrib]
  exact (integral_sub (integrable_step μ ψ fun A => ∑ r, rk (A r ⊓ Y)) (integrable_step μ ψ fun A => ∑ r, rk (A r ⊓ X))).symm

theorem isMass_massOf : IsMass (massOf μ ψ) := by
  classical
  convert IsMass.sum ψ.range fun X => (IsMass.sum univ fun r => .meet (X r)).mul (measureReal_nonneg (μ := μ) (s := ψ ⁻¹' {X})) with Z
  simp only [← smul_eq_mul, ← integral_indicator_const _ (ψ.measurableSet_fiber _)]
  rw [← integral_finsetSum _ fun A _ => (integrable_const _).indicator (ψ.measurableSet_fiber _)]; simp [Set.indicator_apply, massOf]

theorem exists_sum_le {E : ℝ → ℝ} {v h : ℝ} (i : Integrates E v) (l : 0 ≤ E) (pos : 0 < h) (a : ℝ) (n : ℕ) :
    ∃ s ∈ Set.Ioc a (a + h), ∑ k ∈ range n, E (s + k * h) ≤ v / h := by
  have j (k : ℕ) (_ : k ∈ range n) := (i.integrable.comp_add_right (k * h)).integrableOn (s := .Ioc a (a + h))
  obtain ⟨s, m, le⟩ := exists_le_setAverage (by simpa) (by simp) (integrable_finsetSum _ j)
  refine ⟨s, m, le.trans ?_⟩
  have := intervalIntegral.sum_integral_adjacent_intervals (n := n) (a := fun k => a + k * h) fun _ _ => i.integrable.intervalIntegrable
  rw [setAverage_eq, integral_finsetSum _ j, volume_real_Ioc_of_le (by linarith), add_sub_cancel_left, smul_eq_mul, inv_mul_eq_div, ← i.eq]; gcongr
  refine le_trans (le_of_eq (.trans (sum_congr rfl fun k _ => ?_) this)) ?_
  · rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_add_right]; congr 1; push_cast; ring
  · rw [intervalIntegral.integral_of_le (by simp; positivity)]; exact setIntegral_le_integral i.integrable (.of_forall l)

variable [Complete L] [IsRich L]

theorem exists_kernel {ρ' : L.Sub ι} {σ σ' : κ → L.Sub ι} (l : ∀ A, σ' A ≤ σ A) (l' : ∀ A, σ' A ≤ ρ') :
    ∃ K : L.Sub (κ × ι), (∀ u, u ∈ K ↔ u ∈ pi σ ∧ ∑ A, (u ⟨A, ·⟩) ∈ ρ') ∧ exc K (pi σ') ≤ defect ρ' σ σ' := by
  classical
  let s : L.Map (κ × ι) ι := .cotuple 1
  have e (u) : s u = ∑ A, (u ⟨A, ·⟩) := by ext; simp [s]
  refine ⟨pi σ ⊓ s.preimage ρ', by simp [e], ?_⟩
  have a : univ.sup σ ≤ s.image (pi σ) := Finset.sup_le fun A _ v m => Lin.Map.mem_image.2
    ⟨fun x => if x.1 = A then v x.2 else 0, mem_pi.2 fun B => by by_cases h : B = A <;> simp [h, m], by simp [s]⟩
  have b := s.rk_exact (pi σ ⊓ s.preimage ρ')
  rw [inf_assoc, inf_eq_right.2 (s.preimage_mono bot_le), s.image_inf_preimage] at b
  rw [excess_of_ge₂ fun u m => mem_inf.2 ⟨mem_pi.2 fun A => l A (mem_pi.1 m A), by simpa [e] using sum_mem fun A _ => l' A (mem_pi.1 m A)⟩, defect, ← rk_pi, ← rk_pi]
  linarith [s.rk_exact (pi σ), rk_mono a, rk_mono (inf_le_right (a := s.image (pi σ)) (b := ρ'))]

theorem sum_le_defect {ρ' : L.Sub ι} {σ σ' : κ → L.Sub ι} (l : ∀ A, σ' A ≤ σ A) (l' : ∀ A, σ' A ≤ ρ') : ∑ A, exc (σ A ⊓ ρ') (σ' A) ≤ defect ρ' σ σ' := by
  obtain ⟨K, h, k⟩ := exists_kernel l l'
  rw [← exc_pi_pi_eq_sum]
  exact (excess_mono₃ (a := Lin.Sub.pi fun A => σ A ⊓ ρ') (fun u m =>
    (h u).2 ⟨Lin.Sub.mem_pi.2 fun A => (Lin.Sub.mem_inf.1 (Lin.Sub.mem_pi.1 m A)).1, sum_mem fun A _ => (Lin.Sub.mem_inf.1 (Lin.Sub.mem_pi.1 m A)).2⟩) le_rfl).trans k

variable {μ P ψ ψ'} [MeasurableConstSMul Γ Ω] [SMulInvariantMeasure Γ Ω μ] [IsProbabilityMeasure μ] {T : Finset Γ} {g : Γ → κ → L.Map ι ι} {m δ : ℝ}

theorem Densities.mass_le (h : Densities μ P ψ ψ' T g m δ) : massOf μ ψ ⊤ ≤ m := by
  simpa [massOf] using integral_mono (integrable_step μ ψ fun X => ∑ r, rk (X r)) (integrable_const m) h.le

theorem Densities.exists_levels (h : Densities μ P ψ ψ' T g m δ) {N : ℕ} (pos : 0 < N) (small : 3 * δ ≤ 1 / N * log (1 + 1 / N)) (δ0 : 0 ≤ δ) :
    ∃ n > 0, ∃ t ρ σ, Levels μ P ψ ψ' T g m (1 / N) n t ρ σ := by
  have f := isMass_massOf μ ψ
  have fA (A) := isMass_massOf (μ.restrict (P ⁻¹' {A})) ψ
  have f' (A) := isMass_massOf (μ.restrict (P ⁻¹' {A})) ψ'
  let ρ (s : ℝ) := mixture (massOf μ ψ) (exp s)
  let σ (s : ℝ) (A : κ) := mixture (massOf (μ.restrict (P ⁻¹' {A})) ψ') (exp s)
  have int (ν : Measure Ω) [IsFiniteMeasure ν] (ψ : SimpleFunc Ω (J → L.Sub ι)) (X Y) := integrable_step ν ψ fun A => ∑ r, (rk (A r ⊓ Y) - rk (A r ⊓ X))
  have comp {γ} (i : γ ∈ T) (A X Y) (l : X ≤ Y) : massOf (μ.restrict (P ⁻¹' {A})) ψ' Y - massOf (μ.restrict (P ⁻¹' {A})) ψ' X ≤
      ∫ ω in P ⁻¹' {A}, ∑ r, (rk (ψ (γ • ω) r ⊓ (g γ A).image Y) - rk (ψ (γ • ω) r ⊓ (g γ A).image X)) ∂μ := by
    rw [massOf_sub]
    refine setIntegral_mono_on (int ..) (int _ (ψ.comp _ (measurable_const_smul γ)) ..) (P.measurableSet_fiber A) fun ω (e : P ω = A) => sum_le_sum fun r _ => ?_
    simp only [inf_comm (ψ _ r), ← Lin.Map.image_inf_preimage, (g γ A).rk_image_eq _ (h.injective γ A), inf_comm X, inf_comm Y]
    exact piece_le l (le_sup_of_le_left fun v m => Lin.Map.mem_preimage.2 (e ▸ h.move γ i ω r v m.1))
  have move (γ) (i : γ ∈ T) (s A) : ∀ v ∈ σ s A, g γ A v ∈ ρ s := fun v m => (f' A).image_le f (h.injective γ A) (fun X Y l => (comp i A X Y l).trans (by
    rw [massOf_sub, ← integral_smul_eq_self (μ := μ) (g := γ)]
    exact setIntegral_le_integral (int _ (ψ.comp _ (measurable_const_smul γ)) ..) (.of_forall fun ω => sum_nonneg fun r _ => sub_nonneg.2 (by gcongr)))) _
      (Lin.Map.mem_image.2 ⟨v, m, rfl⟩)
  have part (s A) : σ s A ≤ mixture (massOf (μ.restrict (P ⁻¹' {A})) ψ) (exp s) := by
    simpa [h.one] using (f' A).image_le (fA A) (h.injective 1 A) (fun X Y l => (comp h.one_mem A X Y l).trans (by simp only [massOf_sub, one_smul, le_refl])) (exp s)
  obtain ⟨d, d0, ed, ld⟩ : ∃ d > 0, exp d = 1 + 1 / N ∧ log (1 + 1 / N) = d := ⟨_, log_pos (by simpa), exp_log (by positivity), rfl⟩
  have anti (s A) : σ (s + d) A ≤ σ s A := (f' A).antitone (by simp [d0.le])
  have i := f.integrates_mixture.sub (.sum univ fun A => (f' A).integrates_mixture)
  have j := ((integrates_gain fA univ).mul (exp d)).add ⟨i.integrable.comp_add_right d, (integral_add_right_eq_self
    (fun s => exp s * rk (ρ s) - ∑ A, exp s * rk (σ s A)) d).trans i.eq⟩
  simp only [sum_massOf, ← mul_sum] at j
  obtain ⟨E, j, le⟩ : ∃ E, Integrates E (exp d * (gibbs (massOf μ ψ) - ∑ A, gibbs (massOf (μ.restrict (P ⁻¹' {A})) ψ)) + (massOf μ ψ ⊤ - massOf μ ψ' ⊤)) ∧
      ∀ s, exp (s + d) * defect (ρ (s + d)) (σ s) (σ (s + d)) ≤ E s := by
    refine ⟨_, j, fun s => ?_⟩
    have a := overlap_le fA univ (exp s)
    have b := (sub_le_iff_le_add'.2 (rk_le_rk_add_excess ..)).trans (excess_iSup_iSup_le (fun A => (excess_of_ge₂ (part s A)).le) (hasSum_fintype _))
    simp only [sum_massOf, ← sup_univ_eq_iSup, sum_sub_distrib] at a b
    grw [← a]; rw [defect, mul_add, mul_sub _ (rk (ρ _)), ← mul_assoc, ← exp_add, add_comm d]; gcongr _ * ?_ + _; linarith
  have m0 := h.pos
  obtain ⟨a, low⟩ := ((tendsto_exp_atBot.mul_const (Fintype.card κ * Nat.card ι : ℝ)).eventually_le_const (u := 1 / N * m) (by rw [zero_mul]; positivity)).exists
  obtain ⟨n, n0, top⟩ := ((Filter.eventually_gt_atTop 0).and ((tendsto_exp_atTop.comp (Filter.tendsto_atTop_add_const_left _ (a - d)
    (tendsto_natCast_atTop_atTop.atTop_mul_const d0))).eventually f.eventually_bot)).exists
  obtain ⟨s, mem, sum⟩ := exists_sum_le j (fun s => le_trans (mul_nonneg (exp_pos _).le ((sum_nonneg fun _ _ => exc_nonneg ..).trans
    (sum_le_defect (anti s) fun A v m => by simpa [h.one] using move 1 h.one_mem _ A v m))) (le s)) d0 (a - d) n
  have succ (i : ℕ) : s + (i + 1 : ℕ) * d = s + i * d + d := by push_cast; ring
  refine ⟨n, n0, fun i => exp (s + i * d), fun i => ρ (s + i * d), fun i => σ (s + i * d), fun _ => exp_pos _, fun i => by rw [succ, exp_add _ d, ed, mul_comm],
    ⟨exp s / N ^ n, by positivity, fun i => ⟨(N + 1) ^ (i.1 + 1) * N ^ (n - (i + 1)), ?_⟩⟩, le_trans (by gcongr; simpa using mem.2) low,
    le_bot_iff.1 (top ▸ f.antitone (by simpa using mem.1.le)), fun i => f.antitone (by gcongr; simp), fun i => succ i ▸ anti _,
    fun γ i _ => move γ i _, fun _ => f.sub_le _, fun _ A => (f' A).sub_le _, ?_⟩
  · rw [exp_add, exp_nat_mul, ed, one_add_div (by positivity), div_pow]; push_cast; rw [pow_sub₀ _ (by positivity) i.2]; field_simp
  simp only [succ]; rw [sum_range] at sum
  refine ((sum_le_sum fun _ _ => le _).trans sum).trans ((div_le_iff₀ d0).2 ?_)
  grw [h.gain, h.mass_le, ← h.large, show exp d ≤ 2 by linarith [div_le_self zero_le_one (Nat.one_le_cast (α := ℝ).2 pos)]]
  rw [ld] at small; nlinarith

end RamanujanBound.Labels
