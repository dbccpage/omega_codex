import Gln.GaussianModel.QuaternionForms.Disc.Potential.Defs

set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {F D B B' R R' ι : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing B] [NRing B'] [NRing R] [NRing R']
  [HasConst B] [HasConst B'] {c : Const F →ᵣ B} {c' : Const F →ᵣ B'} {d : Const F →ᵣ R} {d' : Const F →ᵣ R'} {y : Pt B} {K : Set (Pt B)}
  {s m n : ℝ} {u w : Pt R → ℝ≥0∞}

variable {V : Vars c d Unit}

namespace DiscPotential

theorem isPot_t {U : Set (Pt R)} : IsPot U V.t := by
  obtain ⟨a, w⟩ := exists_within (E := F) one_lt_two
  lift a to 𝒪 F using le_trans (by simp) w.le
  have p : len (a : F) ≠ 0 := (lt_of_lt_of_le (by simp) (le_len w.le)).ne'
  have q : len (a : F) ≠ ∞ := ne_top_of_le_ne_top (by simp) w.len_le
  refine ((IsPot.len (V.var () a)).const_mul (ENNReal.inv_ne_top.2 p)).congr fun x _ => ?_
  have : x.len (V.var () a) = V.t x * len (a : F) := (x.len_hom _).symm.trans (((V.var ()).map x.hom).hom.len_depth (.inr w.unit))
  simp only [this, mul_comm (V.t x), ENNReal.inv_mul_cancel_left p q]

@[fun_prop] theorem measurable_t : Measurable V.t := (V.var ()).continuous_depthAt.measurable
theorem t_pos {p} (h : p ∈ V.spaces K) : 0 < V.t p := h.2 ()

variable (V K) in
def edge : Filter (Pt R) := comap V.t (𝓝 0) ⊓ 𝓟 (V.spaces K)

theorem eventually_edge {P : Pt R → Prop} : (∀ᶠ p in edge K V, P p) ↔ ∃ δ > 0, ∀ p ∈ V.spaces K, V.t p ≤ δ → P p := by
  rw [edge, eventually_inf_principal, (ENNReal.nhds_zero_basis_Iic.comap V.t).eventually_iff]
  exact exists_congr fun δ => and_congr_right fun _ => ⟨fun h p a b => h b a, fun h p a b => h p b a⟩

theorem tendsto_edge : Tendsto V.t (edge K V) (𝓝 0) := tendsto_comap.mono_left inf_le_left

theorem edge_mem : ∀ᶠ p in edge K V, p ∈ V.spaces K ∧ V.t p ≠ 0 ∧ V.t p ≠ ∞ :=
  eventually_edge.2 ⟨1, one_pos, fun _ m l => ⟨m, (t_pos m).ne', ne_top_of_le_ne_top (by simp) l⟩⟩

theorem ratio (h : V.HasMass K w n) : Tendsto (fun p => w p / V.t p) (edge K V) (𝓝 (.ofReal n)) := by
  refine (ENNReal.tendsto_nhds (by simp)).2 fun ε e => ?_
  obtain ⟨r, r0, p, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 e
  filter_upwards [edge_mem, eventually_edge.2 (h.tendsto r (by simpa using p))] with x ⟨_, a, b⟩ k
  rw [mem_Icc, ENNReal.le_div_iff_mul_le (.inl a) (.inl b), ENNReal.div_le_iff a b]
  rw [ENNReal.ofReal_sub _ r0, ENNReal.ofReal_add h.nonneg r0] at k
  exact ⟨le_trans (by gcongr) k.1, k.2.trans (by gcongr)⟩

theorem of_ratio (p : 0 ≤ n) (k : IsPot (V.spaces K) w) (h : Tendsto (fun p => w p / V.t p) (edge K V) (𝓝 (.ofReal n))) : V.HasMass K w n := by
  refine ⟨p, k, fun ε e => eventually_edge.1 ?_⟩
  have l : ∀ᶠ x in edge K V, ENNReal.ofReal (n - ε) ≤ w x / V.t x := by
    rcases p.eq_or_lt with rfl | p
    · simp [ENNReal.ofReal_of_nonpos (neg_nonpos.2 e.le)]
    · exact h.eventually_const_le ((ENNReal.ofReal_lt_ofReal_iff p).2 (by linarith))
  filter_upwards [edge_mem, l, h.eventually_le_const ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg p).2 (lt_add_of_pos_right n e))] with x ⟨_, a, b⟩ l r
  exact ⟨(ENNReal.le_div_iff_mul_le (.inl a) (.inl b)).1 l, (ENNReal.div_le_iff a b).1 r⟩

end DiscPotential

open DiscPotential

namespace Vars

theorem hasMass_t : V.HasMass K V.t 1 :=
  of_ratio zero_le_one isPot_t (tendsto_const_nhds.congr' (edge_mem.mono fun _ h => by simp [ENNReal.div_self h.2.1 h.2.2]))

theorem HasMass.mono {L} (h : V.HasMass K w n) (l : L ⊆ K) : V.HasMass L w n :=
  ⟨h.1, h.2.mono fun _ m => ⟨l m.1, m.2⟩, fun ε e => (h.3 ε e).imp fun _ k => ⟨k.1, fun p m => k.2 p ⟨l m.1, m.2⟩⟩⟩

theorem _root_.QuaternionForms.DiscPotential.mass_congr (h : V.HasMass K u n) (e : EqOn u w (V.spaces K)) : V.HasMass K w n :=
  ⟨h.1, h.2.congr e, fun ε p => (h.3 ε p).imp fun _ k => ⟨k.1, fun p m => e m ▸ k.2 p m⟩⟩

theorem HasMass.add (h : V.HasMass K u m) (k : V.HasMass K w n) : V.HasMass K (fun p => u p + w p) (m + n) :=
  of_ratio (add_nonneg h.1 k.1) (h.2.add k.2) (by simpa only [ENNReal.add_div, ENNReal.ofReal_add h.1 k.1] using (ratio h).add (ratio k))

theorem HasMass.const_mul (h : V.HasMass K w n) (k : 0 ≤ s) : V.HasMass K (fun p => .ofReal s * w p) (s * n) :=
  of_ratio (mul_nonneg k h.1) (h.2.const_mul (by simp)) <| by
    simpa only [mul_div_assoc, ENNReal.ofReal_mul k] using ENNReal.Tendsto.const_mul (a := .ofReal s) (ratio h) (by simp)

private theorem min_div (a b t : ℝ≥0∞) : min a b / t = min (a / t) (b / t) := Monotone.map_min fun _ _ h => ENNReal.div_le_div_right h t

protected theorem HasMass.min (h : V.HasMass K u m) (k : V.HasMass K w n) : V.HasMass K (fun p => min (u p) (w p)) (min m n) :=
  of_ratio (le_min h.1 k.1) (h.2.min k.2) (by simpa only [min_div, ENNReal.ofReal_min] using (ratio h).min (ratio k))

theorem HasMass.hasMass_min_potential (h : V.HasMass K w n) (k : IsPot (V.spaces K) u) (p : 0 < s) (l : ∀ p ∈ V.spaces K, .ofReal s ≤ u p) :
    V.HasMass K (fun p => min (w p) (u p)) n := by
  have a : Tendsto (fun p => ENNReal.ofReal s / V.t p) (edge K V) (𝓝 ∞) := by
    simpa [ENNReal.div_zero, p] using ENNReal.Tendsto.const_div (a := .ofReal s) (tendsto_edge (V := V) (K := K)) (by simp)
  have b : Tendsto (fun p => u p / V.t p) (edge K V) (𝓝 ∞) := tendsto_nhds_top_mono a (edge_mem.mono fun x m => ENNReal.div_le_div_right (l x m.1) _)
  exact of_ratio h.1 (h.2.min k) (by simpa [min_div] using (ratio h).min b)

theorem HasMass.min_const (h : V.HasMass K w n) (p : 0 < s) : V.HasMass K (fun p => min (w p) (.ofReal s)) n :=
  h.hasMass_min_potential (.const _) p fun _ _ => le_rfl

theorem hasMass_of_proper {n : ℝ≥0} (h : IsProper (V.spaces K) V.t n w) : V.HasMass K w n := by
  obtain ⟨ε, p, u, k, e⟩ := h.out
  have := (hasMass_t.const_mul n.coe_nonneg).hasMass_min_potential ((IsPot.const ε).add k) (s := ε) p (by simp)
  exact mass_congr (by simpa using this) fun x m => (e x m).symm

end Vars

namespace DiscPotential

variable {ψ : Pt R → ℝ≥0∞} {N ε : ℝ≥0}

variable (V y) in
structure Test (N : ℝ≥0) (ψ : Pt R → ℝ≥0∞) : Prop where
  proper : IsProper (V.space y) V.t N ψ
  bounded : ∃ M : ℝ≥0, ∀ p ∈ V.space y, ψ p ≤ M

theorem Test.hasMass (h : Test y V N ψ) : V.HasMass {y} ψ N := Vars.hasMass_of_proper h.1
theorem test_min (p : 0 < ε) : Test y V 1 fun p => min (V.t p) ε := ⟨isProper_min p, ε, fun _ _ => min_le_right ..⟩
theorem test_one : Test y V 1 fun p => min (V.t p) 1 := test_min one_pos

theorem test_min_add (p : 0 < N) (q : 0 < ε) (h : IsPot (V.space y) u) {M : ℝ≥0} (l : ∀ p ∈ V.space y, u p ≤ M) :
    Test y V N fun p => min (N * V.t p) (ε + u p) :=
  ⟨isProper_min_add p q h, ε + M, fun x m => min_le_of_right_le (by push_cast; grw [l x m])⟩

theorem mass_smul (h : V.HasMass K w n) (a : ℝ≥0) : V.HasMass K (fun p => a * w p) (a * n) := by simpa using h.const_mul a.coe_nonneg

theorem mass_min_nat (h : V.HasMass K w n) (k : ℕ) : V.HasMass K (fun p => min (w p) (k + 1)) n :=
  h.hasMass_min_potential (.const _) one_pos (by simp)

theorem exists_sandwich (h : V.HasMass {y} w N) {M : ℝ≥0} (l : ∀ p ∈ V.space y, w p ≤ M) (e : 0 < ε) : ∃ a b ψ χ, Test y V a ψ ∧ Test y V b χ ∧
    ∀ p ∈ V.space y, w p + χ p ≤ ψ p + ε * min (V.t p) 1 ∧ ψ p ≤ w p + χ p + ε * min (V.t p) 1 := by
  obtain ⟨δ', d', k⟩ := h.tendsto ε e
  obtain ⟨δ, d, q⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_min d' one_pos)
  replace d : 0 < δ := by simpa using d
  obtain ⟨C, p, hC⟩ : ∃ C : ℝ≥0, 0 < C ∧ (C : ℝ≥0∞) * δ = 1 + M := ⟨(1 + M) / δ, by positivity, mod_cast div_mul_cancel₀ _ d.ne'⟩
  refine ⟨_, _, _, _, test_min_add (N := C + N) (by positivity) one_pos h.isPot l, test_min_add p one_pos (.const 0) (M := 0) (by simp), fun x m => ?_⟩
  simp only [ENNReal.coe_one, add_zero, ENNReal.coe_add, add_mul]
  rcases le_total (V.t x) δ with t | t
  · obtain ⟨t, t'⟩ := le_min_iff.1 (t.trans q.le)
    obtain ⟨a, b⟩ := k x m t
    replace a : N * V.t x ≤ w x + ε * V.t x := by
      grw [← a, ← add_mul]; gcongr; simpa [ENNReal.ofReal_sub] using le_tsub_add
    replace b : w x ≤ N * V.t x + ε * V.t x := by simpa [ENNReal.ofReal_add, add_mul] using b
    simp only [min_eq_left t', ← min_add_add_left, ← min_add_add_right]
    refine ⟨min_le_min ?_ (by simp [add_comm]), min_le_min ?_ (by simp [add_comm])⟩
    · grw [b]; exact le_of_eq (by ring)
    · grw [a]; exact le_of_eq (by ring)
  · have a : 1 + w x ≤ C * V.t x := by grw [← t, hC, l x m]
    rw [min_eq_right (le_self_add.trans a), min_eq_right (a.trans le_self_add), add_comm 1]
    simp

variable (V y) in
structure Functional (L : (Pt R → ℝ≥0∞) → ℝ≥0∞) : Prop where
  add : ∀ {u w m n}, V.HasMass {y} u m → V.HasMass {y} w n → L (fun p => u p + w p) = L u + L w
  smul : ∀ {w n}, V.HasMass {y} w n → ∀ a : ℝ≥0, L (fun p => a * w p) = a * L w
  mono : ∀ {u w m n}, V.HasMass {y} u m → V.HasMass {y} w n → (∀ p ∈ V.space y, u p ≤ w p) → L u ≤ L w
  sup : ∀ {w n}, V.HasMass {y} w n → L w = ⨆ k : ℕ, L fun p => min (w p) (k + 1)

variable {L L' : (Pt R → ℝ≥0∞) → ℝ≥0∞}

theorem Functional.le (h : Functional y V L) (k : Functional y V L') (e : ∀ N ψ, Test y V N ψ → L ψ = L' ψ ∧ L' ψ ≠ ∞) (m : V.HasMass {y} w n)
    {M : ℝ≥0} (l : ∀ p ∈ V.space y, w p ≤ M) : L w ≤ L' w := by
  lift n to ℝ≥0 using m.nonneg
  have o := (test_one (V := V) (y := y)).hasMass
  obtain ⟨e₁, f⟩ := e _ _ test_one
  set A := L' fun p => min (V.t p) 1
  have t : Tendsto (fun ε : ℝ≥0 => L' w + ε * (2 * A)) (𝓝[>] 0) (𝓝 (L' w + (0 : ℝ≥0) * (2 * A))) :=
    (ENNReal.Tendsto.mul_const (ENNReal.continuous_coe.continuousWithinAt.tendsto) (.inr (by finiteness))).const_add _
  refine ge_of_tendsto (by simpa using t) (eventually_mem_nhdsWithin.mono fun ε p => ?_)
  obtain ⟨_, _, ψ, χ, a, b, q⟩ := exists_sandwich m l p
  have i := h.mono (m.add b.hasMass) (a.hasMass.add (mass_smul o ε)) fun x m => (q x m).1
  have j := k.mono a.hasMass ((m.add b.hasMass).add (mass_smul o ε)) fun x m => (q x m).2
  rw [h.add m b.hasMass, h.add a.hasMass (mass_smul o ε), h.smul o, e₁, (e _ _ a).1, (e _ _ b).1] at i
  rw [k.add (m.add b.hasMass) (mass_smul o ε), k.add m b.hasMass, k.smul o] at j
  refine ENNReal.le_of_add_le_add_right (e _ _ b).2 ?_
  grw [i, j]; exact le_of_eq (by ring)

theorem Functional.ext (h : Functional y V L) (k : Functional y V L') (e : ∀ N ψ, Test y V N ψ → L ψ = L' ψ ∧ L ψ ≠ ∞) (m : V.HasMass {y} w n) :
    L w = L' w := by
  rw [h.sup m, k.sup m]
  exact iSup_congr fun j => (h.le k (fun N ψ t => ⟨(e N ψ t).1, (e N ψ t).1 ▸ (e N ψ t).2⟩) (mass_min_nat m j) (M := j + 1) (by simp)).antisymm
    (k.le h (fun N ψ t => (e N ψ t).imp_left .symm) (mass_min_nat m j) (M := j + 1) (by simp))

end DiscPotential
end QuaternionForms
