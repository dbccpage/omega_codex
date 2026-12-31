import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.RegularQuotient

namespace SteinbergRankThree.Picard.Modules.Flat

open GaussianFoundations Lin.Sub Maass Filter Finset Topology

noncomputable section

variable {Ω : Lin} [Tensor Ω] {h l J a p : ℕ} {μ : ℕ → ℝ} {c : Fin J} {k k₀ : Fin J → ℕ} {o : ℕ → Ops Ω h l J} {X : ℕ → Pieces Ω J}

def Pieces.rank (X : Pieces Ω J) (e : Deg J) : ℝ := exc (X.top e) (X.bot e)

def Pieces.ker (X : Pieces Ω J) (c : Fin J) (x : Ω.Map Unit Unit) (e : Deg J) : Ω.Sub Unit := X.top e ⊓ x.preimage (X.bot (e.up c))

def length (μ : ℕ → ℝ) (X : ℕ → Pieces Ω J) (e : Deg J) : ℝ := limUnder (hyperfilter ℕ) fun n => (X n).rank e / μ n

structure Coherent (o : ℕ → Ops Ω h l J) (X : ℕ → Pieces Ω J) (μ : ℕ → ℝ) (k₀ : Fin J → ℕ) : Prop where
  pos : ∀ᶠ n in hyperfilter ℕ, 0 < μ n
  regular : (graded μ X).Regular o k₀
  bounded {a : ℕ} (k : Fin J → ℕ) : a ≤ h → ∃ C, ∀ᶠ n in hyperfilter ℕ, (X n).rank (a, k) ≤ C * μ n

variable (h X μ k₀ p) in
def Grows : Prop := ∀ a ≤ h, ∃ C ≥ 0, ∀ k ≥ k₀, (1 + ∑ c, k c : ℕ) * length μ X (a, k) ≤ C * (1 + ∑ c, k c : ℕ) ^ p

omit [Tensor Ω] in
theorem el_const_intCast (i : ℤ) : (el fun _ => (i : Ω.Map Unit Unit)) = i := map_intCast el i

theorem mem_bots_of_zsmul_mem [IsAddTorsionFree Ω.M] {s : ℤ} {y : UltrafilterGermRing Ω} {Z} (z : s ≠ 0) (m : s • y ∈ nearlyInSubgroup μ Z) : y ∈ nearlyInSubgroup μ Z := by
  obtain ⟨y, rfl⟩ := ultraproduct_el_surjective y
  rw [← map_zsmul, el_mem_bots_iff_tiny_excess] at m
  refine el_mem_bots_iff_tiny_excess.2 (m.of_le fun n => excess_mono₃ (range_le_iff.2 fun v => ?_) le_rfl)
  obtain ⟨v, rfl⟩ := (Lin.Map.injective_iff_surjective (s • 1 : Ω.Map Unit Unit) rfl).1 (zsmul_right_injective z) v
  exact Lin.Map.mem_image.2 ⟨v, mem_top, (map_zsmul (y n) s v).symm⟩

theorem Elements.Regular.mem_of_moments [IsAddTorsionFree Ω.M] (r : (graded μ X).Regular o k₀) (b : a ≤ h) (lo : k₀ ≤ k) {s : Finset ℕ} {m : ℕ → UltrafilterGermRing Ω}
    (t : ∀ i ∈ s, m i ∈ (graded μ X).T (a, k) ∧ comb o c (fun _ => i) (k c) * m i ∈ (graded μ X).B (a, k + Pi.single c 1))
    (z : ∀ p < l, ∑ i ∈ s, (i : ℤ) ^ p • m i ∈ (graded μ X).B (a, k)) : ∀ i ∈ s, m i ∈ (graded μ X).B (a, k) := by
  have sat {e} {s : ℤ} {y} : s ≠ 0 → s • y ∈ (graded μ X).B e → y ∈ (graded μ X).B e := mem_bots_of_zsmul_mem
  generalize graded μ X = M at *
  replace r (d) := r.leaf (k := k + Pi.single c d) c b (le_add_right lo)
  simp only [add_assoc, ← Pi.single_add, Pi.add_apply, Pi.single_eq_same] at r
  have := mem_of_combinations (t := fun d => Flat.leaf o c (k c + d)) (T := fun d => M.T (a, k + Pi.single c d))
    (B := fun d => M.B (a, k + Pi.single c d)) (s := s) (m := m) (a := 0) (fun {d _} j => (r d).1.top (a := 0) j j.pos)
    (fun {d _} j => (r d).1.bot (a := 0) j j.pos) (fun {d _} => (r d).1.comm (a := 0)) (fun {d _} => (r d).2.mem) sat
  simp only [Pi.single_zero, add_zero] at this
  exact this (by simpa only [comb_eq, scalar, el_const_intCast, sum_mul, zsmul_eq_mul, mul_assoc] using t) z

namespace Coherent

variable (x : Coherent o X μ k₀)

include x

theorem tendsto (k) (b : a ≤ h) : Tendsto (fun n => (X n).rank (a, k) / μ n) (hyperfilter ℕ) (𝓝 (length μ X (a, k))) := by
  obtain ⟨C, l⟩ := x.bounded k b
  obtain ⟨r, -, t⟩ := (isCompact_Icc (a := 0) (b := C)).ultrafilter_le_nhds' ((hyperfilter ℕ).map fun n => (X n).rank (a, k) / μ n)
    ((l.and x.pos).mono fun n h => ⟨div_nonneg (exc_nonneg ..) h.2.le, (div_le_iff₀ h.2).2 h.1⟩)
  exact tendsto_nhds_limUnder ⟨r, t⟩

theorem nonneg (k) (b : a ≤ h) : 0 ≤ length μ X (a, k) := ge_of_tendsto (x.tendsto k b) (x.pos.mono fun _ h => div_nonneg (exc_nonneg ..) h.le)

variable [Complete Ω] [IsRich Ω]

theorem cut {s} (inj : (graded μ X).Injective h k₀ c (comb o c s)) : Coherent o (fun n => (X n).cut c ((o n).comb c (s n))) μ (k₀ + Pi.single c 1) :=
  ⟨x.pos, graded_cut (X := X) s ▸ x.regular.cut inj, fun k b => (x.bounded k b).imp fun _ l => l.mono fun _ => (excess_mono₃ le_rfl le_sup_right).trans⟩

variable [IsAddTorsionFree Ω.M]

theorem sum_ker (c) (s : Finset ℕ) (b : a ≤ h) (lo : k₀ ≤ k) :
    Tiny μ fun n => ∑ i : s, exc ((X n).ker c ((o n).comb c i (k c)) (a, k)) ((X n).bot (a, k)) - l * (X n).rank (a, k) := by
  let g (p : Fin l) (i : s) : Ω.Map Unit Unit := ((i : ℤ) ^ p.1 : ℤ)
  refine ((tiny_kernelImageRank (α := Empty) (t := 1) (g := fun _ => g) (p := 0) (Y := fun n i => (X n).ker c ((o n).comb c i (k c)) (a, k))
    (Z := fun n _ => (X n).bot (a, k)) (Z' := fun n _ => (X n).bot (a, k)) (Y' := fun _ _ => ⊥)).2 fun m t z => ⟨0, nofun, ?_⟩).of_le fun n => ?_
  · obtain ⟨m, rfl⟩ := (Subtype.val_injective (p := (· ∈ s))).surjective_comp_right m
    have := x.regular.mem_of_moments (c := c) (s := s) (m := m) b lo
      (fun i w => ⟨tops_le_tops_of_le₂ (fun _ => inf_le_left) (t ⟨i, w⟩), tops_le_bots_self
        (el_mul_mem_tops (t := fun n => (o n).comb c i (k c)) (.of_forall fun _ => Lin.Map.image_le_iff.2 inf_le_right) (t ⟨i, w⟩))⟩)
      fun p w => by rw [← sum_coe_sort]; simpa only [g, graded, el_const_intCast, zsmul_eq_mul, Function.comp_apply] using z ⟨p, w⟩
    simpa [graded] using this
  rw [kernelImageRank, show Lin.Map.right _ ((1 : ℕ → Ω.Map Unit Unit) n) = 1 by ext; simp, Lin.Map.image_one, pi_bot, Lin.Map.image_bot, bot_sup_eq,
    sub_le_iff_le_add', ← excess_pi₂]
  refine (excess_triangle₄ ..).trans (add_le_add ((excess_inf_preimage_le _ le_rfl _).trans ?_) le_rfl)
  refine (excess_mono₃ (c := .pi fun _ => (X n).top (a, k)) (Lin.Map.image_le_iff.2 fun v m => ?_) le_rfl).trans (by simp [Pieces.rank])
  simp only [Lin.Map.mem_preimage, Lin.Sub.mem_pi, Lin.Map.matrix_apply] at m ⊢
  exact fun _ => fun_sum_mem fun i _ => image_intCast _ _ (Lin.Map.mem_image.2 ⟨_, (m i).1, rfl⟩)

theorem slow_ker (c) : ∀ᶠ s in slow (hyperfilter ℕ).1, ∀ a ≤ h, ∀ k ≥ k₀,
    Tiny μ fun n => exc ((X n).ker c ((o n).comb c (s n) (k c)) (a, k)) ((X n).bot (a, k)) := by
  simp only [eventually_countable_forall]
  refine fun a b k lo => slow_forall_pos (fun ε e => slow_of_eventually
    (p := fun i n => exc ((X n).ker c ((o n).comb c i (k c)) (a, k)) ((X n).bot (a, k)) ≤ ε * |μ n|) ?_)
    fun _ _ _ _ l h => h.mono fun _ h => by grw [h, l]
  obtain ⟨C, bd⟩ := x.bounded k b
  obtain ⟨N, big⟩ := exists_lt_nsmul e (l * C + 1)
  by_contra bad
  obtain ⟨s, bad, rfl⟩ := (Nat.frequently_atTop_iff_infinite.1 (not_eventually.1 bad)).exists_subset_card_eq N
  obtain ⟨n, p, bd, u, z⟩ := (x.pos.and (bd.and ((x.sum_ker c s b lo 1 one_pos).and
    (eventually_all.2 fun i : s => Ultrafilter.eventually_not.2 (bad i.2))))).exists
  have := card_nsmul_le_sum univ _ _ fun i _ => (not_le.1 (z i)).le
  simp only [abs_of_pos p, card_univ, Fintype.card_coe, nsmul_eq_mul] at this u big
  linarith [mul_lt_mul_of_pos_right big p, mul_le_mul_of_nonneg_left bd l.cast_nonneg]

theorem slow_injective (c) : ∀ᶠ s in slow (hyperfilter ℕ).1, (graded μ X).Injective h k₀ c (comb o c s) :=
  (x.slow_ker c).mono fun _ z a b k lo _ => mem_bots_of_el_mul_mem (z a b k lo)

theorem slow_length (c) : ∀ᶠ s in slow (hyperfilter ℕ).1, ∀ a ≤ h, ∀ k ≥ k₀,
    length μ (fun n => (X n).cut c ((o n).comb c (s n))) (a, k + Pi.single c 1) + length μ X (a, k) ≤ length μ X (a, k + Pi.single c 1) := by
  filter_upwards [x.slow_ker c, x.slow_injective c] with s z inj a b k lo
  choose f e using fun n => exists_range ((X n).top (a, k))
  have m := x.regular.comb_top s c b lo (mem_exactlyInSubgroup.2 (.of_forall fun n => range_le_iff.1 (e n).le))
  refine le_of_forall_pos_le_add fun ε p => le_of_tendsto_of_tendsto (((x.cut inj).tendsto _ b).add (x.tendsto _ b)) ((x.tendsto _ b).add_const ε) ?_
  rw [comb, ← map_mul] at m
  filter_upwards [x.pos, z a b k lo ε p, mem_exactlyInSubgroup.1 m] with n p z m
  rw [← range_le_iff, Lin.Map.range, Pi.mul_apply, Lin.Map.mul_eq_comp, Lin.Map.image_comp, ← Lin.Map.range, e] at m
  rw [← add_div, div_add' _ _ _ p.ne', div_le_div_iff_of_pos_right p]
  simp only [Pieces.rank, Pieces.cut, Pieces.ker, Deg.down, Deg.up, add_tsub_cancel_right, Pi.add_apply, Pi.single_eq_same, abs_of_pos p] at z ⊢
  have := (excess_triangle₄ ..).trans (add_le_add (excess_inf_preimage_le _ le_rfl _) z)
  simp only [exc, ← sup_assoc, sup_of_le_left m] at this ⊢
  linarith

theorem length_le (c d) (b : a ≤ h) (lo : k₀ ≤ k) : length μ X (a, k) ≤ length μ X (a, k + Pi.single c d) := by
  obtain ⟨s, l, inj⟩ := ((x.slow_length c).and (x.slow_injective c)).exists
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Pi.single_add, ← add_assoc]; exact ih.trans ((le_add_of_nonneg_left ((x.cut inj).nonneg _ b)).trans (l a b _ (le_add_right lo)))

theorem slow_grows (g : Grows h (p + 1) μ k₀ X) (c) :
    ∀ᶠ s in slow (hyperfilter ℕ).1, Grows h p μ (k₀ + Pi.single c 1) fun n => (X n).cut c ((o n).comb c (s n)) := by
  filter_upwards [x.slow_length c, x.slow_injective c] with s l inj a b
  obtain ⟨C, z, g⟩ := g a b
  refine ⟨C * 2 ^ p, by positivity, fun _ hi => ?_⟩
  obtain ⟨k, lo, rfl⟩ := exists_below hi
  have key (d : ℕ) : d * length μ (fun n => (X n).cut c ((o n).comb c (s n))) (a, k + Pi.single c 1) ≤ length μ X (a, k + Pi.single c d) := by
    induction d with
    | zero => simpa using x.nonneg k b
    | succ d ih =>
      grw [Pi.single_add, ← add_assoc, ← l a b _ (le_add_right lo), ← ih, add_right_comm k, ← (x.cut inj).length_le c d b hi]
      push_cast; linarith
  have e (d) : 1 + ∑ i, (k + Pi.single c d : Fin J → ℕ) i = 1 + ∑ i, k i + d := by simp [sum_add_distrib, add_assoc]
  have := g (k + Pi.single c (1 + ∑ i, k i + 1)) (le_add_right lo)
  rw [pow_succ', mul_left_comm, mul_le_mul_iff_right₀ (by positivity), e] at this
  grw [e, key, this, mul_assoc, ← mul_pow]
  gcongr; push_cast; linarith

theorem le_of_grows (g : Grows h 0 μ k₀ X) (c : Fin J) (b : a ≤ h) (lo : k₀ ≤ k) : (graded μ X).T (a, k) ≤ (graded μ X).B (a, k) := by
  obtain ⟨C, -, g⟩ := g a b
  refine tiny_iff_le.1 ((almost_iff x.pos).1 fun ε e => ?_)
  obtain ⟨d, big⟩ := exists_lt_nsmul e C
  filter_upwards [x.pos, (x.tendsto k b).eventually_le_const (u := ε) (not_le.1 fun l => big.not_ge <| by
    refine le_trans ?_ ((g (k + Pi.single c d) (le_add_right lo)).trans_eq (by simp))
    rw [nsmul_eq_mul]; gcongr
    · simp [sum_add_distrib, ← add_assoc]
    · exact l.trans (x.length_le c d b lo))] with n p using (div_le_iff₀ p).1

end Coherent

variable [Complete Ω] [IsRich Ω] (x : Standard o X μ)

include x

theorem Standard.coherent : Coherent o X μ 0 := ⟨x.pos, x.regular, fun k b => let ⟨_, l⟩ := x.size b; ⟨_, l k⟩⟩

theorem Standard.grows : Grows h 3 μ 0 X := fun a b => by
  obtain ⟨C, l⟩ := x.size b
  refine ⟨|C|, abs_nonneg C, fun k _ => ?_⟩
  grw [le_of_tendsto (x.coherent.tendsto k b) (((l k).and x.pos).mono fun _ h => (div_le_iff₀ h.2).2 h.1), ← le_abs_self]
  push_cast; linarith

end

end SteinbergRankThree.Picard.Modules.Flat
