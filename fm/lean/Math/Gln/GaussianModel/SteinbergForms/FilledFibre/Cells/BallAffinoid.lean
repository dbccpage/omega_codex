import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.TwoVariableFunctions
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.Defs

noncomputable section
namespace SteinbergForms.Filling.Cells
open Filter Set Topology SteinbergForms.Leaf
open SteinbergRankThree.Half (Cl Coef)
open SteinbergRankThree.Datum (ℓ)
open scoped Pointwise
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {ι : Type} [Finite ι] {V W : Set (Pt n)} {r : ℝ}

omit [NeZero n] in
theorem Fixed.inter (h : Fixed V) (k : Fixed W) : Fixed (V ∩ W) := (h.and k).mono fun _ m _ _ _ e => congrArg₂ And (m.1 e) (m.2 e)

theorem fixed_apart (z : Pt n) (p : 0 < r) : Fixed {w | apart z w ≤ r} := by
  obtain ⟨k, l⟩ := ((Local.tendsto_pow_pow Local.inv_p_pos.le Local.inv_p_lt).eventually_le_const p).exists
  obtain ⟨𝕜, m⟩ := (eventually_all.2 fun q => Coef.eventually_mem (zeta k q z)).exists
  have root {x} (o : 0 ≤ x) : x ≤ r ^ ((ℓ ^ k : ℕ) : ℝ)⁻¹ ↔ x ^ ℓ ^ k ≤ r := by
    rw [Real.le_rpow_inv_iff_of_pos o p.le (by simpa using pow_pos Local.p_pos _), Real.rpow_natCast]
  have E (w) : apart z w ≤ r ↔ ∀ q, ‖zeta k q w - zeta k q z‖ ≤ r ^ ((ℓ ^ k : ℕ) : ℝ)⁻¹ := by
    simp only [apart, pi_norm_le_iff_of_nonempty, Prod.forall, zeta, ← Roots.norm_sub_apply, Local.apply_le_iff ((root Local.inv_p_pos.le).2 l),
      root (norm_nonneg (_ : Roots Cl)), Local.norm_root_pow, Pi.sub_apply]
  refine (eventually_ge_atTop (𝕜, k)).mono fun _ => Stage.Fixes.mono fun τ x y e => ?_
  have this (q) : ‖zeta k q y - zeta k q z‖ = ‖zeta k q x - zeta k q z‖ :=
    (congrArg norm (by rw [map_sub, e q]; exact congrArg _ (τ.commutes ⟨_, m q⟩).symm)).trans (spectralNorm_eq_of_equiv (τ.restrictScalars ℚ_[ℓ]) _).symm
  simp only [mem_ofPred, E, this]

omit [NeZero n] in
theorem Fixed.iInter {V : ι → Set (Pt n)} (h : ∀ i, Fixed (V i)) : Fixed (⋂ i, V i) :=
  (eventually_all.2 h).mono fun _ m _ _ _ e => by simp only [mem_iInter]; exact forall_congr (m · e)

omit [NeZero n] in
theorem Fixed.iUnion {V : ι → Set (Pt n)} (h : ∀ i, Fixed (V i)) : Fixed (⋃ i, V i) :=
  (eventually_all.2 h).mono fun _ m _ _ _ e => by simp only [mem_iUnion]; exact congrArg _ (funext (m · e))

omit [NeZero n] in
theorem Fixed.sep {f} (h : Fixed V) (a : Analytic V f) (p : ℝ → Prop) : Fixed {z ∈ V | p ‖f z‖} := by
  obtain ⟨k, a⟩ := a
  filter_upwards [h, eventually_ge_atTop k] with s h l τ x y e
  have i : (y ∈ V) = (x ∈ V) := h e
  have this (x) : ‖τ x‖ = ‖x‖ := (spectralNorm_eq_of_equiv (τ.restrictScalars ℚ_[ℓ]) x).symm
  have j := (a.mono l).indicator_mem h e
  by_cases m : x ∈ V <;> simp_all

theorem Fixed.smul (h : Fixed V) (γ : Matrix.SpecialLinearGroup (Fin n) ℚ_[ℓ]) : Fixed (γ • V) := by
  classical
  obtain ⟨s, h⟩ := h.exists
  obtain ⟨t, -, k⟩ := Labelled.exists_comp_translate_mem_functions s γ⁻¹.1 1
  refine (eventually_ge_atTop t).mono fun _ => Stage.Fixes.mono fun τ x y e => ?_
  have := k (V.indicator 1) (fun τ x y e => by simp [indicator_apply, show (y ∈ V) = (x ∈ V) from h e]) e
  simp only [Shtuka.translate_one] at this
  change V.indicator 1 (γ⁻¹ • y) = τ (V.indicator 1 (γ⁻¹ • x)) at this
  simp only [mem_smul_set_iff_inv_smul_mem]; simpa using congr($this ≠ 0)

theorem HasMass.fixed {ι : Type} [Fintype ι] {ρ : ι → _} {μ} (h : HasMass V ρ μ) (f : Fixed V) {r : ι → ℝ} (p : ∀ i, 0 < r i) : Fixed (inner V ρ r) := by
  convert f.inter (.iInter (V := fun i => {z ∈ V | ρ i z ≤ r i}) fun i => ?_) using 1; · ext; simp +contextual [inner]
  obtain ⟨Z, a, k⟩ := h _ (p i)
  obtain ⟨k, _, ⟨_, _, _, _, _, s⟩, -⟩ := k.exists
  convert f.sep ⟨_, (mem_ofLevel.1 (ring_le_ofLevel V (s.Z_mem i))).choose_spec⟩ (· ≤ r i) using 3 with z
  exact and_congr_right fun m => by simpa using congr($((a i z m).symm) ≤ r i)

theorem exists_analytic_norm (h : Affinoid V) {x : Pt n → Roots ℂ_[ℓ]} (k : Family (Local.ring (integral V)) V x) (p : 0 < r) :
    ∃ g, Analytic V g ∧ ∀ z ∈ V, max ‖g z‖ r = max ‖x z‖ r :=
  ((Local.isAbs_family k).exists_mem p).imp fun _ => .imp_left fun m => (regular_integral V).le (ring_le_regular (moving_integral h).saturated.le m)

theorem family_base_sub (h : Affinoid V) (y) : Family (Local.ring (integral V)) V (·.base - y) :=
  Local.family_sub (Shtuka.family_base (moving_integral h).family) (.const y)

theorem fixed_base (h : Affinoid V) (y) (p : 0 < r) : Fixed {w ∈ V | ‖w.base - y‖ ≤ r} := by
  obtain ⟨g, a, e⟩ := exists_analytic_norm h (family_base_sub h y) p
  convert Fixed.sep h.fixes a (· ≤ r) using 3 with z
  exact and_congr_right fun m => by simpa using congr($((e z m).symm) ≤ r)

theorem affinoid_hole (h : Affinoid V) (y) (q : ℚ) : Affinoid {w ∈ V | pw q ≤ ‖w.base - y‖₊} := by
  have p := NNReal.coe_pos.2 (negPower_pos q)
  obtain ⟨g, a, e⟩ := exists_analytic_norm h (family_base_sub h y) (half_pos p)
  convert h.sep (g := fun (_ : Unit) _ => scalar q) a (fun _ => (analytic V).algebraMap_mem _) (negPower_pos q) (by simp) using 3 with z
  exact and_congr_right fun m => by simpa [← NNReal.coe_le_coe, (half_lt_self p).not_ge] using congr((pw q : ℝ) ≤ $((e z m).symm))

theorem affinoid_le (h : Affinoid V) {x : ι → Pt n → Roots ℂ_[ℓ]} (k : ∀ i, Family (Local.ring (integral V)) V (x i)) (q : ℚ) :
    Affinoid {z ∈ V | ∀ i, ‖x i z‖ ≤ pw q} := by
  choose g m e using fun i => (Local.isAbs_family (k i)).exists_mem (NNReal.coe_pos.2 (negPower_pos q))
  convert h.sep (f := fun _ => scalar q) (g := g) ((analytic V).algebraMap_mem _)
    (fun i => (regular_integral V).le (ring_le_regular (moving_integral h).saturated.le (m i))) (negPower_pos q) (by simp) using 3 with z
  exact and_congr_right fun m => forall_congr' fun i => by simpa [← NNReal.coe_le_coe] using congr($((e i z m).symm) ≤ (pw q : ℝ))

theorem affinoid_apart (h : Affinoid V) (z) (q : ℚ) : Affinoid {w ∈ V | apart z w ≤ pw q} := by
  simpa only [apart, pi_norm_le_iff_of_nonempty, Prod.forall, ← map_sub, Roots.norm_up, Pi.sub_apply, id] using
    affinoid_le h (fun p : Fin n × Fin n => Local.family_sub ((moving_integral h).family p.1 p.2) (.const (Roots.up (z.entry p.1 p.2)))) q

theorem affinoid_base (h : Affinoid V) (y) (q : ℚ) : Affinoid {w ∈ V | ‖w.base - y‖ ≤ pw q} := by
  simpa using affinoid_le h (fun _ : Unit => Local.family_sub (Shtuka.family_base (moving_integral h).family) (.const y)) q

end SteinbergForms.Filling.Cells
