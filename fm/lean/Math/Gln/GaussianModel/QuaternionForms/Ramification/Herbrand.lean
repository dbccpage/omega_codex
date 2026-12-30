import Gln.GaussianModel.QuaternionForms.Ramification.Defs

noncomputable section
namespace QuaternionForms.Local
open Subgroup Filter Topology
open scoped Pointwise
variable {D D' : Type*} [Group D] [Group D'] {R : ℝ → Subgroup D} {H J K : Subgroup D} {b r s t : ℝ} {g : D}

theorem mem_sup_iff (n : J ≤ normalizer (H : Set D)) : g ∈ H ⊔ J ↔ ∃ a ∈ H, ∃ b ∈ J, a * b = g := by
  rw [← SetLike.mem_coe, coe_mul_of_right_le_normalizer_left _ _ n]; rfl

theorem mem_sup_iff' (n : J ≤ normalizer (H : Set D)) : g ∈ J ⊔ H ↔ ∃ a ∈ J, ∃ b ∈ H, a * b = g := by
  rw [← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right _ _ n]; rfl

theorem conj_mem {a : D} (n : g ∈ normalizer (H : Set D)) (m : a ∈ H) : g * a * g⁻¹ ∈ H := (mem_normalizer_iff.1 n a).1 m

theorem le_normalizer_of_conj (h : ∀ g ∈ J, ∀ a ∈ H, g * a * g⁻¹ ∈ H) : J ≤ normalizer (H : Set D) := fun g m =>
  mem_normalizer_iff.2 fun a => ⟨h g m a, fun k => by simpa [mul_assoc] using h _ (inv_mem m) _ k⟩

theorem relIndex_eq_of_cosets (le : H ≤ J) (h : ∀ g ∈ J, ∃ a ∈ H, a⁻¹ * g ∈ K) : K.relIndex H = K.relIndex J := by
  refine Nat.card_congr (.ofBijective _ ⟨(quotientSubgroupOfEmbeddingOfLE K le).injective, QuotientGroup.mk_surjective.forall.2 fun g => ?_⟩)
  obtain ⟨a, m, k⟩ := h g g.2
  exact ⟨QuotientGroup.mk ⟨a, m⟩, QuotientGroup.eq.2 k⟩

theorem relIndex_sup (n : J ≤ normalizer (H : Set D)) : J.relIndex (H ⊔ J) = J.relIndex H :=
  .symm <| relIndex_eq_of_cosets le_sup_left fun g j => by
    obtain ⟨a, m, b, k, rfl⟩ := (mem_sup_iff n).1 j
    exact ⟨a, m, by simpa⟩

theorem up_le : up R J t ≤ J := inf_le_left

theorem Below.mono (h : Below R K b) (l : b ≤ s) : Below R K s := fun r k => h r (l.trans_lt k)
theorem Below.le (h : Below R K b) (n : ¬R s ≤ K) : s ≤ b := not_lt.1 (mt (h s) n)
theorem Below.inf (h : Below R K b) (k : Below R J b) : Below R (K ⊓ J) b := fun s l => le_inf (h s l) (k s l)

@[simp] theorem psi_zero : psi R J 0 = 0 := by simp [psi]

variable [TopologicalSpace D]

theorem OneBreak.le (k : OneBreak R K b) : K ≤ R 0 := k.sup ▸ le_sup_right

theorem IsFiltration.le (h : IsFiltration R) (s) : R s ≤ R 0 :=
  (le_total s 0).elim (fun l => (h.start (by linarith)).le) fun l => h.anti l

theorem IsFiltration.mem_sup (h : IsFiltration R) (le : J ≤ R 0) : g ∈ R s ⊔ J ↔ ∃ a ∈ R s, ∃ b ∈ J, a * b = g :=
  mem_sup_iff (le.trans (h.normal s))

theorem IsFiltration.index_mul (h : IsFiltration R) (le : J ≤ R 0) (s) : J.relIndex (R s) * (R s ⊔ J).relIndex (R 0) = J.relIndex (R 0) := by
  rw [← relIndex_sup (le.trans (h.normal s)), relIndex_mul_relIndex _ _ _ le_sup_right (sup_le (h.le s) le)]

theorem OneBreak.relIndex (k : OneBreak R K b) (h : IsFiltration R) : K.relIndex (R b) = K.relIndex (R 0) := by
  simpa [k.sup] using h.index_mul k.le b

theorem IsFiltration.psi_eq_self (h : IsFiltration R) (e : R 0 ≤ R s ⊔ J) : psi R J s = s := by
  rw [psi, intervalIntegral.integral_congr (g := fun _ => 1) fun r m => ?_]; simp
  refine Nat.cast_eq_one.2 (relIndex_eq_one.2 ?_)
  obtain l | l := le_max_iff.1 m.2
  exacts [le_sup_of_le_left (h.anti l), e.trans (sup_le_sup_right (h.anti l) _)]

theorem IsFiltration.psi_start (h : IsFiltration R) (l : s ≤ 1) : psi R J s = s := h.psi_eq_self (h.start l ▸ le_sup_left)

variable [IsTopologicalGroup D]

theorem relIndex_ne_zero_of_isOpen (o : IsOpen (J : Set D)) (c : IsCompact (H : Set D)) : J.relIndex H ≠ 0 :=
  have : CompactSpace H := isCompact_iff_compactSpace.1 c
  have := quotient_finite_of_isOpen _ (subgroupOf_isOpen H J o)
  index_ne_zero_of_finite

namespace IsFiltration
variable (h : IsFiltration R) (o : IsOpen (J : Set D))
include h o

theorem index_ne (s) : J.relIndex (R s) ≠ 0 := relIndex_ne_zero_of_isOpen o (h.compact s)

theorem slope_mono : Monotone fun r => ((R r ⊔ J).relIndex (R 0) : ℝ) := fun _ _ l =>
  Nat.cast_le.2 (relIndex_le_of_le_left (sup_le_sup_right (h.anti l) _) (h.index_ne (isOpen_mono le_sup_right o) 0))

theorem psi_sub : psi R J t - psi R J s = ∫ r in s..t, ((R r ⊔ J).relIndex (R 0) : ℝ) :=
  intervalIntegral.integral_interval_sub_left (h.slope_mono o).intervalIntegrable (h.slope_mono o).intervalIntegrable

theorem psi_bounds (l : s ≤ t) :
    (t - s) * (R s ⊔ J).relIndex (R 0) ≤ psi R J t - psi R J s ∧ psi R J t - psi R J s ≤ (t - s) * (R t ⊔ J).relIndex (R 0) := by
  simp only [h.psi_sub o, ← smul_eq_mul, ← intervalIntegral.integral_const]
  have m := h.slope_mono o
  exact ⟨intervalIntegral.integral_mono_on l (by simp) m.intervalIntegrable fun _ k => m k.1,
    intervalIntegral.integral_mono_on l m.intervalIntegrable (by simp) fun _ k => m k.2⟩

theorem sub_le_psi (l : s ≤ t) : t - s ≤ psi R J t - psi R J s :=
  (le_mul_of_one_le_right (sub_nonneg.2 l) (Nat.one_le_cast_iff_ne_zero.2 (h.index_ne (isOpen_mono le_sup_right o) 0))).trans (h.psi_bounds o l).1

theorem psi_sub_le (l : s ≤ t) : psi R J t - psi R J s ≤ (t - s) * J.relIndex (R 0) :=
  (h.psi_bounds o l).2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (relIndex_le_of_le_left le_sup_right (h.index_ne o 0))) (sub_nonneg.2 l))

theorem le_psi (l : 0 ≤ s) : s ≤ psi R J s := by simpa using h.sub_le_psi o l

theorem psi_strictMono : StrictMono (psi R J) := fun _ _ l => by linarith [h.sub_le_psi o l.le]

theorem continuous_psi : Continuous (psi R J) := intervalIntegral.continuous_primitive (fun _ _ => (h.slope_mono o).intervalIntegrable) 0

theorem psi_surjective : Function.Surjective (psi R J) := fun t => (le_total t 0).elim (fun l => ⟨t, h.psi_start (by linarith)⟩) fun l =>
  intermediate_value_univ 0 t (h.continuous_psi o) ⟨by simpa, h.le_psi o l⟩

theorem up_psi (s) : up R J (psi R J s) = J ⊓ R s := by
  simp only [up, (h.psi_strictMono o).le_iff_le]
  exact congrArg _ (le_antisymm (iInf₂_le (f := fun r (_ : r ≤ s) => R r) s le_rfl) (le_iInf₂ fun _ l => h.anti l))

theorem up_start (le : J ≤ R 0) (l : s ≤ 1) : up R J s = J := by rw [← h.psi_start (J := J) l, h.up_psi o, h.start l, inf_eq_left.2 le]

theorem up_zero (le : J ≤ R 0) : up R J 0 = J := h.up_start o le zero_le_one

protected theorem up (le : J ≤ R 0) : IsFiltration (up R J) := by
  have m := h.psi_strictMono o
  have z := h.up_zero o le
  refine ⟨(h.psi_surjective o).forall₂.2 fun s t l => ?_, fun l => by rw [z, h.up_start o le l], z.symm ▸ o,
    (h.psi_surjective o).forall.2 fun s => ?_, (h.psi_surjective o).forall.2 fun s => ?_, fun {s g} k => ?_,
    fun k => h.eq_one fun s => (h.up_psi o s ▸ k _).2⟩
  · simp only [h.up_psi o]; exact inf_le_inf_left _ (h.anti (m.le_iff_le.1 l))
  · rw [h.up_psi o]; exact (h.compact s).inter_left (J.isClosed_of_isOpen o)
  · rw [z, h.up_psi o]; exact (le_inf le_normalizer (le.trans (h.normal s))).trans inf_normalizer_le_normalizer_inf
  · obtain ⟨s, rfl⟩ := h.psi_surjective o s
    have (r) (l : r < s) : g ∈ J ⊓ R r := h.up_psi o r ▸ k _ (m l)
    rw [h.up_psi o]; exact ⟨(this (s - 1) (by simp)).1, h.left fun r l => (this r l).2⟩

theorem slope_mul (le : J ≤ R 0) (o' : IsOpen (K : Set D)) (le' : K ≤ J) (s) :
    (R s ⊔ J).relIndex (R 0) * (up R J (psi R J s) ⊔ K).relIndex (up R J 0) = (R s ⊔ K).relIndex (R 0) := by
  have a := (h.up o le).index_mul (J := K) (by rwa [h.up_zero o le]) (psi R J s)
  rw [h.up_zero o le, h.up_psi o] at a ⊢
  refine mul_left_cancel₀ (h.index_ne o' s) ?_
  have b := relIndex_inf_mul_relIndex K J (R s)
  rw [inf_eq_left.2 le'] at b
  rw [h.index_mul (le'.trans le), ← relIndex_mul_relIndex _ _ _ le' le, ← a, ← b, ← h.index_mul le s]; ring

theorem psi_psi (le : J ≤ R 0) (o' : IsOpen (K : Set D)) (le' : K ≤ J) (s) : psi (up R J) K (psi R J s) = psi R K s := by
  obtain l | l := le_total s 0
  · have l : s ≤ 1 := by linarith
    rw [h.psi_start l, h.psi_start l, (h.up o le).psi_start l]
  let f (s) : ℝ := (R s ⊔ K).relIndex (R 0)
  let d (s) := psi (up R J) K (psi R J s) - psi R K s
  have key (n : ℕ) : ∀ s t, s ≤ t → |d t - d s| ≤ (f t - f s) * (t - s) * 2⁻¹ ^ n := by
    induction n with
    | zero =>
      intro s t l
      obtain ⟨a, a'⟩ := h.psi_bounds o l
      obtain ⟨b, b'⟩ := (h.up o le).psi_bounds o' ((h.psi_strictMono o).monotone l)
      obtain ⟨c, c'⟩ := h.psi_bounds o' l
      grw [← a] at b; grw [a'] at b'
      rw [mul_assoc, ← Nat.cast_mul, h.slope_mul o le o' le'] at b b'
      exact abs_le.2 ⟨by simp only [d, f]; linarith, by simp only [d, f]; linarith⟩
    | succ n ih =>
      intro s t l
      grw [abs_sub_le _ (d ((s + t) / 2)), ih _ _ (by linarith), ih _ _ (by linarith)]
      exact le_of_eq (by ring)
  have := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _) fun n => key n 0 s l
  simpa [d, sub_eq_zero] using this

theorem up_up (le : J ≤ R 0) (o' : IsOpen (K : Set D)) (le' : K ≤ J) : up (up R J) K = up R K := by
  refine funext ((h.psi_surjective o').forall.2 fun s => ?_)
  rw [h.up_psi o', ← h.psi_psi o le o' le', (h.up o le).up_psi o', h.up_psi o, ← inf_assoc, inf_eq_left.2 le']

omit o

theorem up_self : up R (R 0) = R := funext fun s => by
  simpa [h.psi_eq_self le_sup_right, inf_eq_right.2 (h.le s)] using h.up_psi h.isOpen s

variable [T2Space D]

omit [IsTopologicalGroup D] in
theorem exists_mem {C : Set D} (c : IsClosed C) {A : Set ℝ} (n : A.Nonempty) (k : ∀ r ∈ A, ∃ g ∈ R r, g ∈ C) : ∃ g ∈ C, ∀ r ∈ A, g ∈ R r := by
  have := n.to_subtype
  obtain ⟨g, m⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun r : A => (R r : Set D) ∩ C)
    (Antitone.directed_ge fun _ _ l => Set.inter_subset_inter_left _ (h.anti l)) (fun r => k r r.2) (fun r => (h.compact r).inter_right c)
    fun r => (h.compact r).isClosed.inter c
  exact ⟨g, (Set.mem_iInter.1 m this.some).2, fun r a => (Set.mem_iInter.1 m ⟨r, a⟩).1⟩

theorem left_sup (c : IsClosed (J : Set D)) (le : J ≤ R 0) (k : ∀ r < s, g ∈ R r ⊔ J) : g ∈ R s ⊔ J := by
  obtain ⟨a, j, m⟩ := h.exists_mem (C := {a | a⁻¹ * g ∈ J}) (c.preimage (by fun_prop)) (Set.nonempty_Iio (a := s)) fun r l => by
    obtain ⟨a, m, b, j, rfl⟩ := (h.mem_sup le).1 (k r l)
    exact ⟨a, m, by simpa⟩
  exact (h.mem_sup le).2 ⟨a, h.left m, _, j, by simp⟩

omit [IsTopologicalGroup D]

theorem exists_subset {V : Set D} (n : V ∈ 𝓝 1) : ∃ s, ↑(R s) ⊆ V := by
  by_contra! k
  obtain ⟨g, j, m⟩ := h.exists_mem (isOpen_interior (s := V)).isClosed_compl Set.univ_nonempty fun r _ =>
    (Set.not_subset.1 (k r)).imp fun _ a => ⟨a.1, mt (interior_subset ·) a.2⟩
  exact j (h.eq_one (m · trivial) ▸ mem_interior_iff_mem_nhds.2 n)

theorem exists_last (o : IsOpen (K : Set D)) (n : ¬R 0 ≤ K) : ∃ b ≥ 1, ¬R b ≤ K ∧ Below R K b := by
  obtain ⟨t, l⟩ := h.exists_subset (o.mem_nhds K.one_mem)
  have bdd : BddAbove {s | ¬R s ≤ K} := ⟨t, fun s m => le_of_not_ge fun k => m ((h.anti k).trans l)⟩
  have one : 1 ∈ {s | ¬R s ≤ K} := by simpa [h.start le_rfl]
  refine ⟨_, le_csSup bdd one, ?_, fun s l => not_not.1 (notMem_of_csSup_lt l bdd)⟩
  obtain ⟨g, j, m⟩ := h.exists_mem o.isClosed_compl (Set.nonempty_Iio (a := sSup {s | ¬R s ≤ K})) fun r l => by
    obtain ⟨s, m, l⟩ := exists_lt_of_lt_csSup ⟨1, one⟩ l
    exact SetLike.not_le_iff_exists.1 fun k => m ((h.anti l.le).trans k)
  exact fun l => j (l (h.left m))

end IsFiltration

namespace OneBreak
variable (k : OneBreak R K b) (h : IsFiltration R)
include k h

omit [IsTopologicalGroup D] in
theorem psi_low (l : s ≤ b) : psi R K s = s := h.psi_eq_self (k.sup.ge.trans (sup_le_sup_right (h.anti l) _))

theorem psi_high (l : b ≤ s) : psi R K s = b + K.relIndex (R 0) * (s - b) := by
  have := h.psi_sub k.isOpen (s := b) (t := s)
  rw [k.psi_low h le_rfl, intervalIntegral.integral_congr_ae (g := fun _ => (K.relIndex (R 0) : ℝ)) (.of_forall fun r m => by
    rw [sup_eq_right.2 (k.below r (Set.uIoc_of_le l ▸ m).1)])] at this
  simp at this; linarith

theorem up_low (l : s ≤ b) : up R K s = K ⊓ R s := by rw [← h.up_psi k.isOpen, k.psi_low h l]

theorem up_high (l : b < s) : up R K (b + K.relIndex (R 0) * (s - b)) = R s := by
  rw [← k.psi_high h l.le, h.up_psi k.isOpen, inf_eq_right.2 (k.below s l)]

end OneBreak

variable {q : D →* D'} {R' : ℝ → Subgroup D'} (e : ∀ s, (R s).map q = R' s) {J : Subgroup D'}
include e

omit [TopologicalSpace D] [IsTopologicalGroup D] in
theorem sup_comap (le : J ≤ R' 0) (s) : R s ⊔ J.comap q = (R' s ⊔ J).comap q := by
  rw [← comap_map_eq_self (le_sup_of_le_right (ker_le_comap q J) : q.ker ≤ R s ⊔ _), Subgroup.map_sup, e,
    map_comap_eq_self (le.trans (e 0 ▸ map_le_range _ _))]

omit [TopologicalSpace D] [IsTopologicalGroup D] in
theorem psi_comap (le : J ≤ R' 0) : psi R (J.comap q) = psi R' J := by
  ext; simp only [psi, sup_comap e le, relIndex_comap, e]

theorem IsFiltration.map_up (h : IsFiltration R) (o : IsOpen (J.comap q : Set D)) (le : J ≤ R' 0) (t) : (up R (J.comap q) t).map q = up R' J t := by
  obtain ⟨s, rfl⟩ := h.psi_surjective o t
  have : ⨅ r ≤ s, R' r = R' s := 
    le_antisymm (iInf₂_le (f := fun r (_ : r ≤ s) => R' r) s le_rfl) (le_iInf₂ fun r l => by simpa only [e] using map_mono (f := q) (h.anti l))
  rw [h.up_psi o]
  simp only [up, ← psi_comap e le, (h.psi_strictMono o).le_iff_le, this]
  ext; simp only [← e, Subgroup.mem_map, mem_inf, Subgroup.mem_comap]; grind

end QuaternionForms.Local
