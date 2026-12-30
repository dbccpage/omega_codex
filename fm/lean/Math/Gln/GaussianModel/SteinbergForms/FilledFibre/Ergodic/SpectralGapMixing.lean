import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.SpectralGap

noncomputable section
namespace SteinbergForms.Filling.Ergodic
open Filter Topology MeasureTheory Set
open IsLattice (Periodic prob Gap domain)
open scoped Pointwise BigOperators

variable {Λ X : Type} [Group Λ] [Countable Λ] [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasureSpace X] [BorelSpace X] [T2Space X]
  [SecondCountableTopology X] {d : Λ →* X} [IsLattice d] {f F : X → ℝ} {α : Type} [Fintype α] {ε δ : ℝ} {V : Set X}
set_option linter.unusedSectionVars false

def avg (g : α → X) (f : X → ℝ) (x : X) : ℝ := 𝔼 j, f (x * g j)

variable (d) in
structure Nice (f : X → ℝ) : Prop where
  periodic : Periodic d f
  meas : Measurable f
  mem (x) : f x ∈ Icc 0 1

variable (d) in
def Steady (V : Set X) (δ : ℝ) (f : X → ℝ) : Prop := ∀ γ x y, (d γ * x)⁻¹ * y ∈ V → |f y - f x| ≤ δ

theorem Steady.exists_nice (h : Steady d V δ f) (o : IsOpen V) (v : 1 ∈ V) (m : ∀ x, f x ∈ Icc 0 1) :
    ∃ F, Nice d F ∧ (∀ x, F x ≤ f x + δ) ∧ ∀ x, ∀ u ∈ V, f x ≤ F (x * u) := by
  let φ (p : Λ × X) := {x | (d p.1 * p.2)⁻¹ * x ∈ V}.indicator fun _ => f p.2
  have i (p x) : φ p x ∈ Icc 0 1 := ⟨indicator_nonneg (fun _ _ => (m _).1) _, indicator_le' (fun _ _ => (m _).2) (fun _ _ => zero_le_one) x⟩
  have b (x) : BddAbove (range (φ · x)) := ⟨1, forall_mem_range.2 fun p => (i p x).2⟩
  refine ⟨fun x => ⨆ p, φ p x, ⟨fun γ x => ?_, (lowerSemicontinuous_ciSup b fun p =>
    (o.preimage (by fun_prop)).lowerSemicontinuous_indicator (m _).1).measurable, fun x => ⟨Real.iSup_nonneg (i · x |>.1), ciSup_le (i · x |>.2)⟩⟩,
    fun x => ciSup_le fun p => indicator_apply_le' (fun k => by linarith [(abs_le.1 (h _ _ _ k)).1]) fun _ => ?_, fun x u k => le_ciSup_of_le (b _) (1, x) (by simp [φ, k])⟩
  · exact (((Equiv.mulLeft γ).prodCongr (.refl X)).iSup_congr fun p => 
      congrArg (V.indicator fun _ => f p.2) (show (d (γ * p.1) * p.2)⁻¹ * (d γ * x) = (d p.1 * p.2)⁻¹ * x by simp [mul_assoc])).symm
  · exact add_nonneg (m x).1 ((abs_nonneg _).trans (h 1 x x (by simpa)))

namespace Nice
variable (h : Nice d f)
include h

theorem abs_le (x) : |f x| ≤ 1 := (abs_of_nonneg (h.mem x).1).trans_le (h.mem x).2
theorem integrable {μ : Measure X} [IsFiniteMeasure μ] : Integrable f μ := .of_bound h.meas.aestronglyMeasurable 1 (.of_forall h.abs_le)
theorem right (a) : Nice d fun x => f (x * a) := ⟨fun γ x => by simp only [mul_assoc, h.periodic γ], h.meas.comp (by fun_prop), fun _ => h.mem _⟩
theorem compl : Nice d (1 - f ·) := ⟨fun γ x => by simp only [h.periodic γ], h.meas.const_sub 1, fun x => Icc.mem_iff_one_sub_mem.1 (h.mem x)⟩

theorem mul (k : Nice d F) : Nice d fun x => f x * F x :=
  ⟨fun γ x => by simp only [h.periodic γ, k.periodic γ], h.meas.mul k.meas, fun x => unitInterval.mul_mem (h.mem x) (k.mem x)⟩

protected theorem avg [Nonempty α] (g : α → X) : Nice d (avg g f) :=
  ⟨fun γ x => by simp only [avg, mul_assoc, h.periodic γ], by have := h.meas; unfold avg; simp only [Fintype.expect_eq_sum_div_card]; fun_prop,
    fun _ => ⟨Finset.expect_nonneg fun _ _ => (h.mem _).1, Finset.expect_le Finset.univ_nonempty fun _ _ => (h.mem _).2⟩⟩

end Nice

variable [(volume : Measure X).IsHaarMeasure]

theorem Nice.mean_mem (h : Nice d f) : ∫ x, f x ∂prob d ∈ Icc 0 1 :=
  ⟨integral_nonneg fun x => (h.mem x).1, by simpa using integral_mono (μ := prob d) h.integrable (integrable_const 1) fun x => (h.mem x).2⟩

variable (d) in
theorem exists_local {B : Set X} (c : IsCompact B) : ∃ C, ∀ f, Nice d f → ∀ x, ∫ u in B, f (x * u) ≤ C * ∫ x, f x ∂prob d := by
  obtain ⟨A, a, k⟩ := IsLattice.cocompact (d := d)
  obtain ⟨m, cd, e⟩ := (IsLattice.exists_domain d).choose_spec
  have t := IsLattice.finite (d := d) (cd.mul (a.mul c).inv)
  have z : volume (domain d) ≠ ⊤ := measure_ne_top_of_subset subset_closure cd.measure_ne_top
  refine ⟨t.toFinset.card * volume.real (domain d), fun f h x => ?_⟩
  obtain ⟨γ, k⟩ := k x
  have := isFiniteMeasure_restrict.2 z
  have i (y) : Integrable fun u => (domain d).indicator f (y * u) := ((integrable_indicator_iff (s := domain d) m).2 h.integrable).comp_mul_left y
  have p (y) : 0 ≤ (domain d).indicator f y := indicator_nonneg (fun _ _ => (h.mem _).1) _
  rw [← integral_indicator c.measurableSet]
  refine (integral_mono_of_nonneg (.of_forall (indicator_nonneg fun _ _ => (h.mem _).1)) (integrable_finsetSum t.toFinset fun δ _ => i (d δ * (d γ * x)))
    (.of_forall (indicator_le' (fun u b => ?_) fun _ _ => Finset.sum_nonneg fun _ _ => p _))).trans_eq ?_
  · obtain ⟨δ, q, -⟩ := e (d γ * x * u)
    refine le_of_eq_of_le ?_ (Finset.single_le_sum (a := δ) (fun _ _ => p _) (t.mem_toFinset.2 ⟨_, subset_closure q, _, inv_mem_inv.2 (mul_mem_mul k b), by group⟩))
    rw [mul_assoc, indicator_of_mem (s := domain d) q, h.periodic, mul_assoc, h.periodic]
  · have := ENNReal.toReal_ne_zero.2 ⟨(IsLattice.isFundamentalDomain d).measure_ne_zero (NeZero.ne _), z⟩
    simp only [integral_finsetSum _ fun δ _ => i _, integral_mul_left_eq_self, integral_indicator (s := domain d) m]
    simp [prob, Measure.real]; field_simp

theorem integral_expect {μ : Measure X} {f : α → X → ℝ} (h : ∀ j, Integrable (f j) μ) : ∫ x, 𝔼 j, f j x ∂μ = 𝔼 j, ∫ x, f j x ∂μ := by
  simp only [Fintype.expect_eq_sum_div_card, integral_div, integral_finsetSum _ fun j _ => h j]

theorem exists_weights (μ : Measure X) [IsProbabilityMeasure μ] {O : α → Set X} (m : ∀ j, MeasurableSet (O j)) (c : ∀ᵐ x ∂μ, ∃ j, x ∈ O j) :
    ∃ p : α → ℝ, 0 ≤ p ∧ ∑ j, p j = 1 ∧ ∀ (a : α → ℝ) F, Integrable F μ → (∀ j, ∀ x ∈ O j, a j ≤ F x) → ∑ j, p j * a j ≤ ∫ x, F x ∂μ := by
  obtain ⟨P, l, e, n, k⟩ : ∃ P : α → Set X, P ≤ O ∧ ⋃ j, P j = ⋃ j, O j ∧ (∀ j, MeasurableSet (P j)) ∧ Pairwise (Function.onFun Disjoint P) := by
    let _ := LinearOrder.lift' _ (Fintype.equivFin α).injective
    let _ := LocallyFiniteOrderBot.ofIic α (fun a => {b | b ≤ a}) (by simp)
    exact ⟨_, disjointed_le O, iUnion_disjointed, fun j => disjointedRec (fun _ i h => h.diff (m i)) (m j), disjoint_disjointed O⟩
  have s {F : X → ℝ} (i : Integrable F μ) : ∑ j, ∫ x in P j, F x ∂μ = ∫ x, F x ∂μ := by
    rw [← integral_iUnion_fintype n k fun _ => i.integrableOn, Measure.restrict_eq_self_of_ae_mem (by simpa [e] using c)]
  refine ⟨fun j => μ.real (P j), fun _ => measureReal_nonneg, by simpa using s (integrable_const 1), fun a F i h => s i ▸ Finset.sum_le_sum fun j _ => ?_⟩
  simpa using setIntegral_mono_on (integrable_const (a j)).integrableOn i.integrableOn (n j) fun x k => h j x (l j k)

variable [(volume : Measure X).IsMulRightInvariant] {G : Type} [Group G] {ι : G →* X}

theorem Nice.mean_avg [Nonempty α] (h : Nice d f) (g : α → X) : ∫ x, avg g f x ∂prob d = ∫ x, f x ∂prob d := by
  simp [avg, integral_expect fun j => (h.right (g j)).integrable, h.periodic.integral_mul_right]

theorem exists_square (gap : Gap d ι) (e : 0 < ε) : ∃ q ∈ Ico (0 : ℝ) 1, ∀ k : ℕ, ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (g : α → G), ∀ f, Nice d f →
    ∫ x, avg (ι ∘ g) f x * avg (ι ∘ g) f x ∂prob d ≤ (∫ x, f x ∂prob d) ^ 2 + ε + q ^ k := by
  classical
  obtain ⟨S, H⟩ := gap ε e
  obtain ⟨s, m, -⟩ := H 0 0 (fun _ _ => rfl) measurable_const measurable_const (by simp) (by simp)
  have : Nonempty S := ⟨s, m⟩
  have c : (1 : ℝ) ≤ S.card := mod_cast Finset.card_pos.2 ⟨s, m⟩
  have l : (1 : ℝ) / 2 / S.card ≤ 1 := by grw [← c]; norm_num
  refine ⟨1 - 1 / 2 / S.card, ⟨by linarith, sub_lt_self _ (by positivity)⟩, Nat.rec ⟨Unit, inferInstance, inferInstance, 1, fun f h => ?_⟩ ?_⟩
  · rw [Nat.zero_eq]
    linarith [((h.avg (ι ∘ (1 : Unit → G))).mul (h.avg (ι ∘ (1 : Unit → G)))).mean_mem.2, sq_nonneg (∫ x, f x ∂prob d), pow_zero (1 - 1 / 2 / S.card : ℝ)]
  rintro k ⟨α, _, _, g, K⟩
  refine ⟨S × Bool × α, inferInstance, inferInstance, fun p => (bif p.2.1 then p.1.1 else 1) * g p.2.2, fun f h => ?_⟩
  have n := h.avg (ι ∘ g); replace K := K f h
  have eq (x) : avg (ι ∘ fun p : S × Bool × α => (bif p.2.1 then p.1.1 else 1) * g p.2.2) f x = 𝔼 s : S, (avg (ι ∘ g) f (x * ι s) + avg (ι ∘ g) f x) / 2 := by
    simp only [avg, ← Finset.univ_product_univ, Finset.expect_product]
    simp only [Fintype.expect_eq_sum_div_card (ι := Bool)]; simp [mul_assoc]
  simp only [eq]; rw [← h.mean_avg (ι ∘ g)] at K ⊢
  generalize avg (ι ∘ g) f = F at n K
  obtain ⟨s, m, H⟩ := H F F n.periodic n.meas n.meas n.abs_le n.abs_le
  have a (s : G) := ((n.right (ι s)).mul (n.right (ι s))).integrable (μ := prob d)
  have b := (n.mul n).integrable (μ := prob d); have x := ((n.right (ι s)).mul n).integrable (μ := prob d)
  have i (t : S) : Integrable (fun x => ((F (x * ι t) + F x) / 2) ^ 2) (prob d) := .of_bound (by have := n.meas; fun_prop) 1 <| .of_forall fun x => by
    obtain ⟨_, _⟩ := n.mem x; obtain ⟨_, _⟩ := n.mem (x * ι t)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (by linarith) (by linarith)
  have v (t : S) : ∫ x, ((F (x * ι t) + F x) / 2) ^ 2 ∂prob d ≤ (∫ x, F x ∂prob d) ^ 2 + ε + (1 - 1 / 2 / S.card) ^ k * (1 - if t = ⟨s, m⟩ then 1 / 2 else 0) := by
    have r := (n.mul n).periodic.integral_mul_right (ι t)
    split_ifs with q
    · subst q
      have := integral_mono (i ⟨s, m⟩) ((((a s).fun_add b).fun_add (x.const_mul 2)).div_const 4) fun _ => le_of_eq (by simp only; ring)
      rw [integral_div, integral_add ((a s).fun_add b) (x.const_mul 2), integral_add (a s) b, integral_const_mul] at this
      linarith [(abs_le.1 H).2]
    · have := integral_mono (i t) (((a t).fun_add b).div_const 2) fun x => by simp only; linarith [sq_nonneg (F (x * ι t) - F x)]
      rw [integral_div, integral_add (a t) b] at this; linarith
  refine (integral_mono_of_nonneg (g := fun x => 𝔼 t : S, ((F (x * ι t) + F x) / 2) ^ 2) (.of_forall fun _ => mul_self_nonneg _) ?_ (.of_forall fun x => ?_)).trans ?_
  · simp only [Fintype.expect_eq_sum_div_card]; exact (integrable_finsetSum _ fun t _ => i t).div_const _
  · simpa only [mul_one, one_pow, Fintype.expect_const, ← sq] using Finset.expect_mul_sq_le_sq_mul_sq .univ (fun t : S => (F (x * ι t) + F x) / 2) fun _ => 1
  · rw [integral_expect i]
    refine (Finset.expect_le_expect fun t _ => v t).trans_eq ?_
    simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib, Fintype.expect_const]
    simp only [Fintype.expect_eq_sum_div_card]; simp [pow_succ]

theorem exists_avg (gap : Gap d ι) (e : 0 < ε) : ∃ (k : ℕ) (g : Fin (k + 1) → G), ∀ f, Nice d f →
    Nice d (fun x => |avg (ι ∘ g) f x - ∫ x, f x ∂prob d|) ∧ ∫ x, |avg (ι ∘ g) f x - ∫ x, f x ∂prob d| ∂prob d ≤ ε := by
  obtain ⟨q, m, h⟩ := exists_square gap (half_pos (mul_pos e e))
  obtain ⟨k, l⟩ := exists_pow_lt_of_lt_one (half_pos (mul_pos e e)) m.2
  obtain ⟨α, _, _, g, h⟩ := h k
  obtain ⟨k, c⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := α))
  refine ⟨k, g ∘ (Fintype.equivFinOfCardEq c).symm, fun f n => ?_⟩
  rw [show avg (ι ∘ g ∘ (Fintype.equivFinOfCardEq c).symm) f = avg (ι ∘ g) f from funext fun x => Fintype.expect_equiv _ _ _ fun _ => rfl]
  replace h := h f n; have a := n.avg (ι ∘ g)
  rw [← n.mean_avg (ι ∘ g)] at h ⊢; generalize avg (ι ∘ g) f = F at h a
  have b : Nice d fun x => |F x - ∫ x, F x ∂prob d| := ⟨fun γ x => by simp only [a.periodic γ], (a.meas.sub_const _).abs, fun x =>
    ⟨abs_nonneg _, abs_sub_le_of_nonneg_of_le (a.mem x).1 (a.mem x).2 a.mean_mem.1 a.mean_mem.2⟩⟩
  have i := (a.mul a).integrable (μ := prob d); have j := (a.integrable (μ := prob d)).const_mul (-2 * ∫ x, F x ∂prob d)
  have := integral_mono (b.integrable.const_mul (2 * ε)) ((i.fun_add j).fun_add (integrable_const ((∫ x, F x ∂prob d) ^ 2 + ε * ε))) fun x => by
    simp only; linarith [sq_nonneg (|F x - ∫ x, F x ∂prob d| - ε), sq_abs (F x - ∫ x, F x ∂prob d)]
  simp only [integral_add (i.fun_add j) (integrable_const _), integral_add i j, integral_const_mul, integral_const, probReal_univ, one_smul] at this
  exact ⟨b, le_of_mul_le_mul_left (by linarith) e⟩

variable [LocallyCompactSpace X]

theorem exists_walk (gap : Gap d ι) {π : X → G} (cont : Continuous (ι ∘ π)) (one : π 1 = 1) (comm : ∀ x g, Commute ((ι (π x))⁻¹ * x) (ι g)) (o : IsOpen V)
    (v : 1 ∈ V) (e : 0 < ε) : ∃ (S : Finset G) (p : G → ℝ), 0 ≤ p ∧ ∑ g ∈ S, p g = 1 ∧ ∀ (f F : X → ℝ) δ, Nice d F →
      (∀ x, ∀ u ∈ V, f x ≤ F (x * u) + δ) → ∀ x, ∑ g ∈ S, p g * f (x * ι g) ≤ ∫ x, F x ∂prob d + δ + ε := by
  classical
  obtain ⟨B, nB, sB, cB⟩ := local_compact_nhds (x := (1 : X)) ((o.preimage (cont.inv.mul continuous_id)).mem_nhds (by simpa [one]))
  have z := (volume.measure_pos_of_mem_nhds nB).ne'
  have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite z cB.measure_ne_top
  obtain ⟨C, hC⟩ := exists_local d cB
  obtain ⟨η, pη, lη⟩ := exists_pos_mul_lt e ((volume B)⁻¹.toReal * |C|)
  obtain ⟨k, g, hg⟩ := exists_avg gap pη
  let O (q : G) := ⋂ j, {b | (ι (q * g j))⁻¹ * (b * ι (g j)) ∈ V}
  have oO (q) : IsOpen (O q) := isOpen_iInter_of_finite fun j => o.preimage (by fun_prop)
  obtain ⟨T, hT⟩ := cB.elim_finite_subcover O oO fun b m => mem_iUnion_of_mem (π b) <| mem_iInter.2 fun j => by
    rw [mem_ofPred, map_mul, mul_inv_rev, mul_assoc, ← mul_assoc _ b, (comm b _).eq, inv_mul_cancel_left]; exact sB m
  obtain ⟨p, p0, p1, hp⟩ := exists_weights (ProbabilityTheory.cond volume B) (O := fun q : T => O q) (fun _ => (oO _).measurableSet)
    ((ProbabilityTheory.ae_cond_mem cB.measurableSet).mono fun b m => by simpa using hT m)
  let φ (a : T × Fin (k + 1)) := a.1.1 * g a.2
  have s (f : G → ℝ) : ∑ h ∈ .image φ .univ, (∑ a with φ a = h, p a.1 / (k + 1)) * f h = ∑ q, p q * 𝔼 j, f (q * g j) := by
    rw [Finset.sum_image' (fun a => p a.1 / (k + 1) * f (φ a)) fun a _ => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b m => by rw [(Finset.mem_filter.1 m).2]]
    simp [Fintype.sum_prod_type, Fintype.expect_eq_sum_div_card, φ, ← Finset.mul_sum, div_mul_eq_mul_div, ← Finset.sum_div, ← mul_div_assoc]
  refine ⟨.image φ .univ, fun h => ∑ a with φ a = h, p a.1 / (k + 1), fun _ => Finset.sum_nonneg fun a _ => div_nonneg (p0 _) (by positivity),
    by simpa only [mul_one, Fintype.expect_const, p1] using s fun _ => 1, fun f F δ n l x => ?_⟩
  obtain ⟨a, b⟩ := hg F n
  have := hp (fun q => 𝔼 j, f (x * ι (q * g j)) - (∫ x, F x ∂prob d + δ)) (fun u => |avg (ι ∘ g) F (x * u) - ∫ x, F x ∂prob d|)
    (.of_bound (a.meas.comp (by fun_prop)).aestronglyMeasurable 1 (.of_forall fun _ => a.abs_le _)) fun q u m => by
      have := Finset.expect_le_expect (s := .univ) fun j _ => l (x * ι (q * g j)) _ (mem_iInter.1 m j)
      simp only [mul_assoc, mul_inv_cancel_left, Finset.expect_add_distrib, Fintype.expect_const] at this
      simp only [avg, Function.comp, mul_assoc]; exact le_trans (by linarith) (le_abs_self _)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p1] at this
  have m := a.mean_mem.1
  grw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, hC _ a x, le_abs_self C, b] at this
  rw [s]; linarith

theorem exists_mix (gap : Gap d ι) {π : X → G} (cont : Continuous (ι ∘ π)) (one : π 1 = 1) (comm : ∀ x g, Commute ((ι (π x))⁻¹ * x) (ι g)) (e : 0 < ε) :
    ∃ (k : ℕ) (g : Fin (k + 1) → G), ∀ δ > 0, ∀ V ∈ 𝓝 (1 : X), ∃ (S : Finset G) (p : G → ℝ), 0 ≤ p ∧ ∑ h ∈ S, p h = 1 ∧
      ∀ f, (∀ x, f x ∈ Icc 0 1) → Steady d V δ f → ∃ m, ∀ x, |∑ h ∈ S, p h * f (x * ι h) - m| ≤ 3 * δ ∧
        ∀ c, ∑ h ∈ S, p h * max (avg (ι ∘ g) f (x * ι h) - c) 0 ≤ max (m - c) 0 + ε + δ := by
  obtain ⟨k, g, hg⟩ := exists_avg gap e
  refine ⟨k, g, fun δ pos W w => ?_⟩
  obtain ⟨V, l, o, v⟩ := mem_nhds_iff.1 w
  obtain ⟨S, p, p0, p1, h⟩ := exists_walk gap cont one comm (V := V ∩ ⋂ j, {u | (ι (g j))⁻¹ * (u * ι (g j)) ∈ V})
    (o.inter (isOpen_iInter_of_finite fun j => o.preimage (by fun_prop))) (by simp [v]) pos
  refine ⟨S, p, p0, p1, fun f m s => ?_⟩
  obtain ⟨F, n, a, b⟩ := Steady.exists_nice (fun γ x y k => s γ x y (l k)) o v m
  refine ⟨∫ x, F x ∂prob d, fun x => ⟨abs_le.2 ⟨?_, by linarith [h f F 0 n (fun x u k => by simpa using b x u k.1) x]⟩, fun c => ?_⟩⟩
  · have := h (1 - f ·) _ (2 * δ) n.compl (fun x u k => by linarith [a (x * u), (abs_le.1 (s 1 x (x * u) (by simpa using l k.1))).2]) x
    simp [mul_sub, p1, integral_sub (integrable_const _) n.integrable] at this; linarith
  · obtain ⟨i, j⟩ := hg F n
    have := h (fun x => max (avg (ι ∘ g) f x - c) 0) _ (max (∫ x, F x ∂prob d - c) 0) i (fun x u k => by
      have : avg (ι ∘ g) f x ≤ avg (ι ∘ g) F (x * u) := Finset.expect_le_expect fun j _ => by simpa [mul_assoc] using b (x * ι (g j)) _ (mem_iInter.1 k.2 j)
      exact max_le (by linarith [le_abs_self (avg (ι ∘ g) F (x * u) - ∫ x, F x ∂prob d), le_max_left (∫ x, F x ∂prob d - c) 0]) (by positivity)) x
    linarith

end SteinbergForms.Filling.Ergodic
