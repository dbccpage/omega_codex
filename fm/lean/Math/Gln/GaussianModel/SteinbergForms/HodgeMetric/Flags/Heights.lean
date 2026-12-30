import Gln.GaussianModel.SteinbergForms.HodgeMetric.Flags.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.GaussVertex

noncomputable section

namespace SteinbergForms.Cover.Flags
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Matrix Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (deg)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G) (v : Y.Vertex)
  {k : Fin 2} {s t : ℝ} {f g : Fin n → ℚ_[ℓ]} {b b' : SL(n, ℚ_[ℓ])} {r r' : Fin 2 → Fin n → ℝ} {D : Divisor n}

def ht (l : Wall n) : ℝ := v.height (.single l 1)

theorem height_single (l s) : v.height (.single l s) = s * ht v l := by
  rw [ht, ← smul_eq_mul, ← _root_.map_smul]; simp

theorem ae_ord (l) : ∀ᶠ y in v.mean.ae, Y.ord y l + v.metric l.side y = ht v l :=
  (v.ae_weight (.single l 1)).mono fun y e => by simpa [Frames.List.weight, Forms.weight, Pi.single_apply, ht] using e

@[simp] theorem ht_basis (b r k i) : ht (T.vertex b r) (b • .coord k i) = r k i := T.height_eq ..

def Above (k : Fin 2) (s : ℝ) (f : Fin n → ℚ_[ℓ]) : Prop := ∀ h : f ≠ 0, s ≤ ht v ⟨k, f, h⟩

theorem above_iff (b : SL(n, ℚ_[ℓ])) (i) : Above v k s (Wall.mat k b *ᵥ Pi.single i 1) ↔ s ≤ ht v (b • .coord k i) :=
  ⟨fun h => h (b • Wall.coord k i).ne_zero, fun h _ => h⟩

namespace Above
variable {v}

theorem zero : Above v k s 0 := fun h => (h rfl).elim

include T in
theorem add (p : Above v k s f) (q : Above v k s g) : Above v k s (f + g) := by
  obtain rfl | x := eq_or_ne f 0
  · simpa
  obtain rfl | y := eq_or_ne g 0
  · simpa
  intro z
  obtain ⟨_, h, e₁, e₂, e₃⟩ := (((T.ord_add (l := ⟨k, f, x⟩) (l' := ⟨k, g, y⟩) (l'' := ⟨k, _, z⟩) rfl rfl rfl).filter_mono v.ae_le).and
    ((ae_ord v ⟨k, f, x⟩).and ((ae_ord v ⟨k, g, y⟩).and (ae_ord v ⟨k, _, z⟩)))).exists
  obtain h | h := min_le_iff.1 h <;> linarith [p x, q y]

theorem smul {c : ℚ_[ℓ]} (p : Above v k s f) (m : ℤ) (h : ‖c‖ ≤ (ℓ : ℝ) ^ (-m)) (l : t ≤ s + m * T.size k) : Above v k t (c • f) := fun z => by
  obtain ⟨c0, x⟩ := smul_ne_zero_iff.1 z
  obtain ⟨_, e, e₁, e₂⟩ := (((T.ord_smul (l := ⟨k, f, x⟩) (l' := ⟨k, _, z⟩) rfl rfl).filter_mono v.ae_le).and
    ((ae_ord v ⟨k, f, x⟩).and (ae_ord v ⟨k, _, z⟩))).exists
  rw [Padic.norm_eq_zpow_neg_valuation c0, zpow_le_zpow_iff_right₀ Bop.one_lt, neg_le_neg_iff] at h
  nlinarith [p x, T.size_pos k, Int.cast_le (R := ℝ).2 h]

end Above

theorem above_mulVec (h : ∀ j, f j ≠ 0 → ∃ m : ℤ, ‖f j‖ ≤ (ℓ : ℝ) ^ (-m) ∧ s ≤ r k j + m * T.size k) : Above (T.vertex b r) k s (Wall.mat k b *ᵥ f) := by
  rw [pi_eq_sum_univ' f, mulVec_sum]
  refine Finset.sum_induction _ _ (fun _ _ => .add T) .zero fun j _ => ?_
  by_cases z : f j = 0
  · simpa [z] using .zero
  obtain ⟨m, p, q⟩ := h j z
  rw [mulVec_smul]
  exact ((above_iff _ b j).2 (ht_basis T b r k j).ge).smul T m p q

def ToricMetricLe (b : SL(n, ℚ_[ℓ])) (r : Fin 2 → Fin n → ℝ) (b' : SL(n, ℚ_[ℓ])) (r' : Fin 2 → Fin n → ℝ) : Prop :=
  ∀ k i, r k i ≤ ht (T.vertex b' r') (b • .coord k i)

theorem le_of_le (b) (h : r ≤ r') : ToricMetricLe T b r b r' := fun k i => by simpa using h k i

theorem le_of_entries (g) (e : b' * g = b)
    (h : ∀ k i j, Wall.mat k g j i ≠ 0 → ∃ m : ℤ, ‖Wall.mat k g j i‖ ≤ (ℓ : ℝ) ^ (-m) ∧ r k i ≤ r' k j + m * T.size k) : ToricMetricLe T b r b' r' := fun k i => by
  rw [← above_iff, ← e, _root_.map_mul, ← mulVec_mulVec]
  exact above_mulVec T fun j => by simpa only [mulVec_single_one, col_apply] using h k i j

variable {T} in
theorem ToricMetricLe.integral {a} (h : ToricMetricLe T b r b' r') (d : 0 ≤ deg D) (m : (T.vertex b r).Integral D a) : (T.vertex b' r').Integral D a := by
  refine ((T.vertex b' r').vanishes_of_ae m.mem ?_).integral
  filter_upwards [(T.vertex b' r').full_le m.le, T.ae_weight b r (T.vertex b' r').toList D] with y l e
  refine l.trans (Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le ?_)
  rw [e, sub_zero, add_le_iff_nonpos_right]
  exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (d k) (Real.iSup_nonpos fun i => sub_nonpos.2 (h k i))

variable [n.AtLeastTwo]

theorem lattice_le_twist (c : Fin 2 → ℝ) (h : ∀ k i, r k i ≤ c k + ht (T.vertex b' r') (b • .coord k i)) (D) :
    (T.vertex b r).lattice D ≤ twist (-∑ k, deg D k * c k) ((T.vertex b' r').lattice D) := by
  by_cases p : D.Ample
  · refine (T.lattice_le_twist b r b' r' D).trans (twist_le_twist ?_ le_rfl)
    gcongr with k
    exacts [(p k).le, ciSup_le fun i => sub_le_iff_le_add.2 (h k i)]
  · exact ((T.vertex b r).lattice_le_sub D).trans (by simp [Y.frame_eq_bot p])

variable {T} in
theorem ToricMetricLe.lattice (h : ToricMetricLe T b r b' r') (D) : (T.vertex b r).lattice D ≤ (T.vertex b' r').lattice D := by
  simpa using lattice_le_twist T 0 (fun k i => by simpa using h k i) D

omit [n.AtLeastTwo] in
theorem lattice_within (b r b' r' D) : (T.vertex b r).lattice D ≲ (T.vertex b' r').lattice D :=
  (T.lattice_le_twist b r b' r' D).trans_within (twist_within ..)

variable (n) in
def near (L : ℕ) : Submonoid SL(n, ℚ_[ℓ]) where
  carrier := {b | ∀ k i j, ‖(Wall.mat k b - 1) i j‖ ≤ (ℓ : ℝ) ^ (-L : ℤ)}
  one_mem' _ _ _ := by simp
  mul_mem' {b c} p q k i j := by
    rw [show Wall.mat k (b * c) - 1 = (Wall.mat k b - 1) * (Wall.mat k c - 1) + ((Wall.mat k b - 1) + (Wall.mat k c - 1)) by rw [_root_.map_mul]; noncomm_ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (p k i j) (q k i j))))
    rw [Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_nonneg (Nat.cast_nonneg _) _) fun u _ => ?_
    exact (norm_mul_le_of_le (p k i u) ((q k u j).trans (zpow_le_one_of_nonpos₀ Bop.one_lt.le (by simp)))).trans (mul_one _).le

omit [n.AtLeastTwo]

theorem near_anti : Antitone (near n) := fun _ _ l _ h k i j => (h k i j).trans (zpow_le_zpow_right₀ Bop.one_lt.le (by simpa))

theorem norm_entry {L} (h : b ∈ near n L) (k i j) : ‖Wall.mat k b i j‖ ≤ 1 := by
  rw [← sub_add_cancel (Wall.mat k b) 1]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simpa using near_anti L.zero_le h k i j) ?_)
  rw [Matrix.one_apply]; split <;> simp

theorem continuous_mat (k) : Continuous (Wall.mat (n := n) k) := by
  have : Continuous fun b : SL(n, ℚ_[ℓ]) => b.1 := continuous_subtype_val
  fin_cases k
  exacts [this, (this.comp continuous_inv).matrix_transpose]

theorem isCompact_near (L) : IsCompact (near n L : Set SL(n, ℚ_[ℓ])) := by
  refine (SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage (isCompact_closedBall (0 : ℚ_[ℓ]) 1).matrix).of_isClosed_subset ?_
    fun b h i j => mem_closedBall_zero_iff.2 (norm_entry h 0 i j)
  simp only [near, Submonoid.coe_set_mk, Subsemigroup.coe_set_mk, Set.ofPred_forall]
  exact isClosed_iInter fun k => isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le (((continuous_mat k).sub continuous_const).matrix_elem i j).norm continuous_const

theorem near_mem_nhds (L) : ∀ᶠ b in 𝓝 1, b ∈ near n L :=
  eventually_all.2 fun k => eventually_all.2 fun i => eventually_all.2 fun j =>
    ((((continuous_mat k).sub continuous_const).matrix_elem i j).norm.tendsto' 1 0 (by simp)).eventually_le_const (zpow_pos (one_pos.trans Bop.one_lt) _)

theorem exists_near_subset {U} (h : U ∈ 𝓝 (1 : SL(n, ℚ_[ℓ]))) : ∃ L, (near n L : Set _) ⊆ U := by
  refine exists_subset_nhds_of_isCompact (Antitone.directed_ge fun _ _ l => near_anti l) isCompact_near (mem_nhdsSet_iff_forall.2 fun b m => ?_)
  suffices b = 1 by rwa [this]
  ext i j
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_gt fun ε p => ?_))
  obtain ⟨L, l⟩ := PadicInt.exists_pow_neg_lt ℓ p
  exact (Set.mem_iInter.1 m L 0 i j).trans_lt l

theorem eventually_le (b r) : ∀ᶠ b' in 𝓝 b, ToricMetricLe T b r b' r := by
  obtain ⟨L, l⟩ := (eventually_all.2 fun k => eventually_all.2 fun i => eventually_all.2 fun j =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const (T.size_pos k)).eventually_ge_atTop (r k i - r k j)).exists
  filter_upwards [((continuous_inv.mul (continuous_const (y := b))).tendsto' b 1 (by simp)).eventually (near_mem_nhds L)] with b' h
  refine le_of_entries T (b'⁻¹ * b) (by simp) fun k i j _ => ?_
  obtain rfl | e := eq_or_ne j i
  · exact ⟨0, norm_entry h k j j, by simp⟩
  · exact ⟨L, by simpa [e] using h k j i, by push_cast; linarith [l k i j]⟩

theorem exists_finset {H : Set SL(n, ℚ_[ℓ])} (c : IsCompact H) (r : SL(n, ℚ_[ℓ]) → Fin 2 → Fin n → ℝ) :
    ∃ S : Finset SL(n, ℚ_[ℓ]), (∀ b ∈ S, b ∈ H) ∧ ∀ b' ∈ H, ∃ b ∈ S, ToricMetricLe T b (r b) b' (r b) :=
  (c.elim_nhds_subcover _ fun b _ => eventually_le T b (r b)).imp fun _ h => ⟨h.1, fun _ m => by simpa using h.2 m⟩

end SteinbergForms.Cover.Flags
