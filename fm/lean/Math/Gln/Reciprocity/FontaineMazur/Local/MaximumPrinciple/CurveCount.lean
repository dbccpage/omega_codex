import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.GreenFunction
import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.OneLevelCount

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.Principle

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {T : Sites K Λ} {g : Gauge K}
  {𝒱 : Set T.Place} {D E : Pt K → ℝ} {B Ψ : Set (Pt K)} {s r d A θ : ℝ} {S : ℝ → (Pt K → ℝ) → G.Sub}

theorem Path.le (p : Path g A θ D) {j : ℕ} (h : j ≤ p.length) : p.divisor j ≤ D := by
  induction h using Nat.decreasingInduction with
  | self => exact p.last.le
  | of_succ j hj ih => exact (sub_nonneg.1 (p.isThin j hj).nonneg).trans ih

theorem tsupport_mono (nonneg : 0 ≤ D) (le : D ≤ E) : tsupport D ⊆ tsupport E :=
  closure_mono fun w h => (((nonneg w).lt_of_ne' h).trans_le (le w)).ne'

namespace HasMeasures

variable (hS : HasMeasures T g S)
include hS

theorem span (pos : 0 < d) (hD : g.IsDivisor D) (hE : g.IsDivisor E) (apart : Disjoint (tsupport D) (tsupport E))
    (le : (∫ w, D w) + ∫ w, E w ≤ d) : S d D ⊔ S d E = ⊤ := by
  have sum := integral_add' hD.integrable hE.integrable
  have D0 : 0 ≤ ∫ w, D w := integral_nonneg hD.nonneg
  have E0 : 0 ≤ ∫ w, E w := integral_nonneg hE.nonneg
  have := val_sup_add_val_inf (S d D) (S d E)
  rw [← hS.add pos hD hE apart, hS.val pos (hD.add hE) (sum.trans_le le), hS.val pos hD (by linarith),
    hS.val pos hE (by linarith), sum, add_div] at this
  exact eq_of_le_of_val_le le_top (by rw [val_top_eq_one]; linarith)

theorem val_step (pos : 0 < d) (hD : g.IsDivisor D) (le : ∫ w, D w ≤ d) (p : Path g A θ D) {j : ℕ} (hj : j < p.length) :
    ValuedLattice.val (S d (p.divisor j)) - ValuedLattice.val (S d (p.divisor (j + 1))) =
      (∫ w, (p.divisor (j + 1) - p.divisor j) w) / d := by
  have int j hj := (p.isLip j hj).isDivisor.integrable
  have v j hj := hS.val pos (p.isLip j hj).isDivisor ((integral_mono (int j hj) hD.integrable (p.le hj)).trans le)
  rw [v j hj.le, v _ hj, integral_sub' (int _ hj) (int j hj.le)]
  ring

theorem above (hD : g.IsDivisor D) (hE : g.IsDivisor E) (apart : Disjoint (tsupport D) (tsupport E)) (A : ℝ) :
    ∀ᶠ d in atTop, ∀ ε > (0 : ℝ), ∀ᶠ θ in 𝓝[>] 0, ∀ (p : Path g A θ D) {𝒱 : Set T.Place}, IsBand 𝒱 → ∀ {Δ : ℝ} (Γ : ℕ → ℝ),
      0 ≤ Δ → (∀ j < p.length, Γ j ∈ Icc 0 Δ ∧ (Γ j = Δ ∨ ∀ v ∈ 𝒱, T.green E (p.point j) v ≤ Γ j)) → ∀ (Y : ℕ → G.Sub) (V U : G.Sub),
      covol (V.red (Δ • T.depth 𝒱) ⊔ (G.tensor.left (S d E)).red (Δ • T.depth 𝒱) ⊔
        (G.tensor.left (S d D)).red (Δ • T.depth 𝒱)) (G.tensor.right U) ≤ ∑ j ∈ Finset.range p.length,
        ((ValuedLattice.val (S d (p.divisor j)) - ValuedLattice.val (S d (p.divisor (j + 1)))) *
          covol ((Y j).red (Γ j • T.depth 𝒱)) U + shortfall G (Γ j • T.depth 𝒱) (S d (p.divisor j)) (S d (p.divisor (j + 1))) (Y j)
            (V ⊓ G.tensor.left (S d (p.divisor j)))) + ε := by
  obtain ⟨A', lD, lE, leA⟩ := ((eventually_isLip hD).and ((eventually_isLip hE).and (eventually_ge_atTop A))).exists
  filter_upwards [hS.thin lD lE apart, eventually_gt_atTop 0, eventually_ge_atTop (∫ w, D w),
    eventually_ge_atTop ((∫ w, E w) + ∫ w, D w)] with d thin d0 dD large ε ε0
  obtain ⟨θ₀, pos, thin⟩ := thin _ (half_pos ε0)
  filter_upwards [Ioc_mem_nhdsGT pos] with θ ⟨_, le⟩ p 𝒱 band Δ Γ Δ0 hΓ Y V U
  have depth := band.depth_pos.le
  have first : S d (p.divisor 0) = ⊤ := by rw [p.first, hS.zero d0]
  have count := covol_le_sum (smul_nonneg Δ0 depth) (X := fun j => S d (p.divisor j)) (E := S d E) (Γ := fun j => Γ j • T.depth 𝒱)
    first (hS.path_anti d0 p) (fun j hj => top_unique ((hS.span d0 hE hD apart.symm large).ge.trans
      (sup_le_sup_left (hS.anti d0 (p.isLip _ hj).isDivisor hD (p.le hj)) _)))
    (fun j hj => ⟨smul_nonneg (hΓ j hj).1.1 depth, smul_le_smul_of_nonneg_right (hΓ j hj).1.2 depth⟩) Y V U
  rw [p.last, Finset.sum_add_distrib] at count
  refine count.trans (add_le_add le_rfl (le_trans ?_ (mul_le_of_le_one_right ε0.le
    ((sum_flag (X := fun j => S d (p.divisor j)) first p.length).trans_le (sub_le_self _ (CompleteMetricLattice.val_nonneg _))))))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_range] at hj
  have t := p.isThin j hj
  have lL := p.isLip j hj.le
  have ξ0 : 0 ≤ ∫ w, (p.divisor (j + 1) - p.divisor j) w := integral_nonneg t.nonneg
  rw [hS.val_step d0 hD dD p hj, ← mul_div_assoc, le_div_iff₀' d0]
  obtain ⟨⟨Γ0, -⟩, same | green⟩ := hΓ j hj
  · rw [same, sub_self, mul_zero]; positivity
  replace thin := thin (lL.mono leA) ⟨t.toIsLip.mono le, fun w => (t.le w).trans le,
    fun w hw => lt_of_lt_of_le (α := ℝ) (t.support_subset hw) le⟩ (by simpa using p.le hj) (p.point_mem j hj)
  rw [add_sub_cancel, hS.add d0 lL.isDivisor hE (apart.mono_left (tsupport_mono lL.nonneg (p.le hj.le)))] at thin
  have int := integrable_green (T := T) hE (apart.notMem_of_mem_left (p.point_mem j hj))
  have sizes : size (Δ • T.depth 𝒱 ⊓ T.chart (T.green E (p.point j))) ≤ size (Γ j • T.depth 𝒱 ⊓ T.chart (T.green E (p.point j))) := by
    refine size_mono (le_inf ?_ inf_le_right)
    rw [band.smul_depth, band.smul_depth, ← T.chart.map_inf (band.integrable _) int]
    refine T.chart.mono ((band.integrable _).inf int) (band.integrable _) fun v => ?_
    by_cases hv : v ∈ 𝒱 <;> simp [hv, green]
  linarith [(abs_le.1 (thin _ (smul_nonneg Δ0 depth))).2, (abs_le.1 (thin _ (smul_nonneg Γ0 depth))).1,
    mul_le_mul_of_nonneg_left sizes ξ0]

end HasMeasures

theorem Source.exists_levels (P : Source g B Ψ s r) (hS : HasMeasures T g S) (band : IsBand 𝒱) {Γ τ ρ ω r' e F c : ℝ}
    {B' : Set (Pt K)} {η : Pt K → RealFiltration G.Sub} {x : Pt K} (Γ0 : 0 < Γ) (τ0 : 0 < τ) (τ1 : τ ≤ 1 / 2) (ρ0 : 0 < ρ)
    (sections : HasSections g S η ω r' B' D (Γ • T.depth 𝒱) e) (sub : B ⊆ B') (hs : s ≤ r') (hr : r ≤ r')
    (hD : g.IsDivisor D) (pos : 0 < ∫ w, D w) (far : ∀ z ∈ B, r + 2 * ρ ≤ g.dist x z) (near : ∀ y ∈ tsupport D, g.dist x y < ρ)
    (green : ∀ y ∈ tsupport D, ∀ v ∈ 𝒱, T.green P.total y v ∈ Icc ((1 - τ) * Γ) Γ)
    (half : r ≤ 1 / 2) (freq : ∀ z ∈ B, z.freq ≤ F) (hc : 0 ≤ c) (mass : ∀ v ∈ 𝒱, T.kernel v Ψ ≤ .ofReal c)
    (thick : (∫ w, P.total w) * (2 * F * (s * c)) ≤ τ * Γ * ∫ w, D w) (error : e ≤ τ * (Γ * volume.real 𝒱 * ∫ w, D w)) :
    ∃ m n, IsMean B m ∧ IsMean (tsupport D) n ∧ ∀ U c, (m fun z => 1 - val (U ⊔ (η z).step (c - ω))) ≤
      (n fun y => covol (((η y).step (c + ω)).red (Γ • T.depth 𝒱)) U / size (Γ • T.depth 𝒱)) + 5 * τ := by
  obtain ⟨A, sections⟩ := sections
  have v0 := band.pos
  have apart {E : Pt K → ℝ} (h : ∀ w ∈ tsupport E, 2 * ρ ≤ g.dist x w) : Disjoint (tsupport D) (tsupport E) :=
    disjoint_left.2 fun y hy => notMem_of_far h (near y hy)
  have pieces := (eventually_all_finset (Finset.range P.length)).2 fun l hl =>
    have lip := ((eventually_isLip hD).and (eventually_isLip (P.isDivisor l (Finset.mem_range.1 hl)))).exists.choose_spec
    (hS.thick lip.1 lip.2 (apart (P.far_piece far (Finset.mem_range.1 hl)))).and
      (eventually_ge_atTop ((∫ w, P.sum l w) + ∫ w, P.piece l w))
  obtain ⟨d, sections, pieces, above, contacts, dD⟩ := (sections.and_eventually (pieces.and
    ((hS.above hD (P.isDivisor_sum le_rfl) (apart (P.far_total far)) A).and
    ((P.contacts hS band half freq hc mass).and (eventually_ge_atTop (∫ w, D w)))))).exists
  have d0 := pos.trans_le dD
  set W := Γ * volume.real 𝒱 * ∫ w, D w with hW
  have W0 : 0 < W := by positivity
  obtain ⟨θ, above, θ0⟩ := ((above (τ * W / d) (by positivity)).and eventually_mem_nhdsWithin).exists
  obtain ⟨p, sections⟩ := sections θ θ0
  obtain ⟨Δ, total, deep⟩ := (((tendsto_finsetSum _ fun l hl => (pieces l hl).1 band.measurable band.ne_top).eventually_const_lt
    (u := (1 - 2 * τ) * W) (lt_of_lt_of_le (by nlinarith [mul_pos τ0 W0])
      (P.le_sum_integral hD ρ0 far near band fun y hy v hv => (green y hy v hv).1))).and (eventually_ge_atTop Γ)).exists
  have Δ0 := Γ0.le.trans deep
  have hΔ := smul_nonneg Δ0 band.depth_pos.le
  rw [← Finset.mul_sum] at total
  have k0 := pos_of_mul_pos_right ((mul_nonneg (by linarith) W0.le).trans_lt total) d0.le
  have vD : 1 - val (S d (p.divisor p.length)) = (∫ w, D w) / d := by rw [p.last, hS.val d0 hD dD, sub_sub_cancel]
  have lt := sub_pos.1 ((div_pos pos d0).trans_eq vD.symm)
  have hm := isMean_div k0 (fun l hl => ⟨contact_nonneg hΔ _ _, P.mem l (Finset.mem_range.1 hl)⟩) rfl
  have hn := isMean_flagMean (X := fun j => S d (p.divisor j)) (by rw [p.first, hS.zero d0]) (hS.path_anti d0 p) lt p.point_mem
  refine ⟨_, _, hm, hn, fun U c => ?_⟩
  obtain ⟨V, values, short⟩ := sections c
  have count := (sum_contact_le_covol (E := fun l => S d (P.sum l)) hΔ (P.next hS d0)
    (fun l hl => hS.span d0 (P.isDivisor_sum hl.le) (P.isDivisor l hl) (P.disjoint hl) (pieces l (Finset.mem_range.2 hl)).2)
    (P.values sub hs hr values) (S d D) U).trans (above p band (fun _ => Γ) Δ0
      (fun j hj => ⟨⟨Γ0.le, deep⟩, .inr fun v hv => (green _ (p.point_mem j hj) v hv).2⟩)
      (fun j => (η (p.point j)).step (c + ω)) V U)
  have m0 := hm.const_le fun z _ => sub_nonneg.2 (val_le_one (U ⊔ (η z).step (c - ω)))
  have m1 := hm.le_const fun z _ => sub_le_self 1 (CompleteMetricLattice.val_nonneg (U ⊔ (η z).step (c - ω)))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_eq_flagMean (X := fun j => S d (p.divisor j)) (x := p.point) lt
    (fun y => Γ * volume.real 𝒱 * (covol (((η y).step (c + ω)).red (Γ • T.depth 𝒱)) U / size (Γ • T.depth 𝒱)))
    (fun j _ => by rw [size_smul, band.size_depth]; field_simp), hn.const_mul, vD] at count
  replace count := mul_le_mul_of_nonneg_left count d0.le
  rw [mul_add, mul_add, ← mul_assoc d, mul_div_cancel₀ _ d0.ne', mul_div_cancel₀ _ d0.ne'] at count
  have h₁ := mul_le_mul_of_nonneg_right total.le m0
  rw [mul_assoc d, mul_div_cancel₀ _ k0.ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_left m1 (mul_pos τ0 W0).le
  refine le_of_mul_le_mul_left ?_ W0
  rw [hW] at h₁ h₂ count error ⊢
  linarith [contacts Δ Δ0, mul_le_mul_of_nonneg_right thick v0.le]

end FontaineMazurTheory.Local.Principle
