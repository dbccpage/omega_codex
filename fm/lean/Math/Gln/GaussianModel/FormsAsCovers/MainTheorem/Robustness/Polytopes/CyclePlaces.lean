import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.NullSets

namespace FormsAsCovers.Summit.Robustness.Polytopes
open Grand.Limit FormsAsCovers.Graph Filter Topology Finset

variable {P ι : Type} {d : ℕ} [Meets d P] (w : Graph.Cycle P)

structure Misses (D : P → ℝ) : Prop where
  divisor : IsDivisor D
  nonneg : 0 ≤ D
  eq (x) : deg (cl D * (w * x)) = 0

def along : Filter P := .countableGenerate ((fun D : P → ℝ => {p | D p = 0}) '' {D | Misses w D})

instance : CountableInterFilter (along w) := inferInstanceAs (CountableInterFilter (.countableGenerate _))

variable {w} {x : Graph.Cycle P} {u v : P → ℝ} {D : ℕ → P → ℝ}

theorem Misses.eventually (h : Misses w u) : ∀ᶠ p in along w, u p = 0 := CountableGenerateSets.basic ⟨u, h, rfl⟩

theorem exists_misses {S} (h : S ∈ along w) : ∃ N : ℕ → P → ℝ, (∀ k, Misses w (N k)) ∧ ∀ p, (∀ k, N k p = 0) → p ∈ S := by
  obtain ⟨T, sub, count, le⟩ := mem_countableGenerate_iff.1 h
  obtain ⟨f, e⟩ := (count.insert {p | (0 : P → ℝ) p = 0}).exists_eq_range (Set.insert_nonempty ..)
  choose N m eq using Set.range_subset_iff.1 (e ▸ Set.insert_subset (Set.mem_image_of_mem _ (show Misses w 0 from ⟨.zero, le_rfl, by simp⟩)) sub)
  refine ⟨N, m, fun p z => le fun s i => ?_⟩
  obtain ⟨k, rfl⟩ := e.le (.inr i)
  exact eq k ▸ z k

theorem made_mul {Q : (P → ℝ) → Prop} (a : Made Q w) (b : Made Q x) : Made Q (w * x) := by
  induction a with
  | one => rwa [one_mul]
  | cons h _ k => rw [mul_assoc]; exact k.cons h

theorem made_pow {Q : (P → ℝ) → Prop} (a : Q u) : ∀ k : ℕ, Made Q (cl u ^ k)
  | 0 => pow_zero (cl u) ▸ .one
  | k + 1 => pow_succ' (cl u) k ▸ (made_pow a k).cons a

variable (poly : Made IsPoly w)
include poly

theorem tendsto_of_antitone (div : ∀ k, IsDivisor (D k)) (pos : ∀ k p, 0 ≤ D k p) (anti : Antitone D) (h : ∀ᶠ p in along w, ∃ k, D k p ≤ 0) (m : Made IsPoly x) :
    Tendsto (fun k => deg (cl (D k) * (w * x))) atTop (𝓝 0) := by
  obtain ⟨N, miss, h⟩ := exists_misses h
  have z (l p) : 0 ≤ N l p := (miss l).nonneg p
  have y (k p) : 0 ≤ ∑ l ∈ range k, N l p := sum_nonneg fun _ _ => z ..
  have a (k : ℕ) : IsDivisor fun p => D k p - k * ∑ l ∈ range k, N l p := (div k).sub (.const_mul (.sum (miss · |>.1)) _)
  have n := (made_mul poly m).nef
  refine squeeze_zero (fun k => n.nonneg (div k) (pos k)) (fun k => le_of_eq_of_le ?_ (n.mono (a k) ((a k).max .zero) fun _ => le_max_left ..))
    (tendsto_deg (fun k => (a k).max .zero) (fun _ _ => le_max_right ..) (fun k l le p => max_le_max_right _ (sub_le_sub (anti le p) ?_))
      (.of_forall fun p => tendsto_nhds_of_eventually_eq ?_) (made_mul poly m))
  · rw [show (fun p => D k p - k * ∑ l ∈ range k, N l p) = D k - (k : ℝ) • ∑ l ∈ range k, N l by ext; simp]
    simp [sub_mul, sum_mul, (miss _).eq]
  · exact mul_le_mul (Nat.cast_le.2 le) (sum_le_sum_of_subset_of_nonneg (range_mono le) fun _ _ _ => z ..) (y ..) l.cast_nonneg
  simp only [max_eq_right_iff, sub_nonpos]
  by_cases! e : ∀ l, N l p = 0
  · exact eventually_atTop.2 ((h p e).imp fun k b l le => (anti le p).trans (b.trans (mul_nonneg l.cast_nonneg (y ..))))
  obtain ⟨l, e⟩ := e
  filter_upwards [eventually_gt_atTop l, (tendsto_natCast_atTop_atTop.atTop_mul_const ((z l p).lt_of_ne' e)).eventually_ge_atTop (D 0 p)] with k lt le
  exact (anti k.zero_le p).trans (le.trans (mul_le_mul_of_nonneg_left (single_le_sum (fun l _ => z l p) (mem_range.2 lt)) k.cast_nonneg))

theorem misses_of (a : IsDivisor u) (pos : 0 ≤ u) (h : ∀ᶠ p in along w, u p ≤ 0) : Misses w u := by
  refine ⟨a, pos, eq_zero_of_poly (deg ∘ₗ .mulLeft ℝ (cl u) ∘ₗ .mulLeft ℝ w) (fun x m => tendsto_const_nhds_iff.1 <|
    tendsto_of_antitone poly (fun _ => a) (fun _ => pos) antitone_const (h.mono fun _ e => ⟨0, e⟩) m) fun x H n c => ?_⟩
  obtain ⟨U, a⟩ := a
  obtain ⟨C, z, b⟩ := exists_bound_two (made_mul poly.nef n)
  obtain ⟨M, zM, l⟩ := a.convex_add.isDivisor.le_weak
  obtain ⟨N, zN, l'⟩ := a.convex.isDivisor.le_weak
  refine ⟨C * M + C * N, fun ε e one K k near => ?_⟩
  replace near (p) : |H p - K p| ≤ ε * weak p := (near p).trans (by have := weak_pos p; gcongr; nlinarith)
  have div := c.isDivisor.sub k.isDivisor
  refine le_trans ?_ (((abs_sub _ _).trans (add_le_add (b e zM div a.convex_add near l) (b e zN div a.convex near l'))).trans_eq (by ring))
  simp [cl_add, add_mul, mul_add, mul_left_comm]

theorem deg_le_deg (a : IsDivisor u) (b : IsDivisor v) (h : ∀ᶠ p in along w, u p ≤ v p) (n : Nef x) : deg (cl u * (w * x)) ≤ deg (cl v * (w * x)) := by
  have e := (a.sub b).max .zero
  simpa [sub_mul] using (Made.mono (made_mul poly.nef n) (u := u - v) (a.sub b) e fun _ => le_max_left ..).trans_eq
    ((misses_of poly e (fun _ => le_max_right ..) (by simpa using h)).eq x)

theorem tendsto_along {l : Filter ι} {E : ι → P → ℝ} (e : ∀ i, IsDivisor (E i)) (pos : 0 ≤ E) (div : ∀ k, IsDivisor (D k)) (h : ∀ᶠ p in along w, ∃ k, D k p ≤ 0)
    (le : ∀ k, ∀ᶠ i in l, ∀ᶠ p in along w, E i p ≤ max (D k p) 0) (m : Made IsPoly x) : Tendsto (fun i => deg (cl (E i) * (w * x))) l (𝓝 0) := by
  have a (k : ℕ) := (IsDivisor.inf' (nonempty_Iic (a := k)) div).max .zero
  refine tendsto_order.2 ⟨fun _ lt => .of_forall fun i => lt.trans_le ((made_mul poly m).nef.nonneg (e i) (pos i)), fun ε z => ?_⟩
  obtain ⟨k, lt⟩ := ((tendsto_of_antitone poly a (fun _ _ => le_max_right ..) (fun _ _ l p => max_le_max_right _ (inf'_mono _ (Iic_subset_Iic.2 l) _))
    (h.mono fun p => .imp fun k l => max_le ((inf'_le _ (mem_Iic.2 le_rfl)).trans l) le_rfl) m).eventually_lt_const z).exists
  refine ((Iic k).eventually_all.2 fun j _ => le j).mono fun i b => (deg_le_deg poly (e i) (a k) (((Iic k).eventually_all.2 b).mono fun p b => ?_) m.nef).trans_lt lt
  obtain ⟨j, m, eq⟩ := exists_mem_eq_inf' (nonempty_Iic (a := k)) (D · p)
  exact eq ▸ b j m

end FormsAsCovers.Summit.Robustness.Polytopes
