import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.NullSets
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.ToricNumberLimits

noncomputable section
namespace FormsAsCovers.Summit.Square
open Grand Grand.Limit FormsAsCovers.Graph Filter Topology Finset

variable {P E α ι : Type} {d m : ℕ} [Meets d P] {w z u : P → ℝ} {x : Graph.Cycle P}

theorem deg_barrier (m : Made Graph.IsPoly x) (a : IsDivisor w) (pos : 0 ≤ w) {F : ℕ → P → ℝ} (b : ∀ k, IsDivisor (F k)) (z : 0 ≤ F)
    (s : Summable fun k => deg (cl (F k) * x)) (h : ∀ p, Summable (F · p) → w p ≤ 0) : deg (cl w * x) = 0 := by
  refine le_antisymm (le_zero_of_small (C := ∑' k, deg (cl (F k) * x)) fun ε e _ => ?_) (m.nef.nonneg a pos)
  have lim := tendsto_deg (D := fun k p => max (w p - ε * ∑ j ∈ range k, F j p) 0) (by fun_prop) (by simp)
    (fun i j l p => by dsimp; gcongr; exact fun _ _ _ => z _ p) (.of_forall fun p => tendsto_const_nhds.congr' ?_) m
  · refine ge_of_tendsto' (by simpa using lim.const_add (ε * ∑' k, deg (cl (F k) * x))) fun k => ?_
    grw [← s.sum_le_tsum (range k) fun j _ => m.nef.nonneg (b j) (z j),
      m.nef.mono (v := fun p => ε * ∑ j ∈ range k, F j p + max (w p - ε * ∑ j ∈ range k, F j p) 0) a (by fun_prop) (by grind), cl_add, cl_mul, ← sum_fn]
    simp [add_mul, sum_mul]
  by_cases s : Summable (F · p)
  · exact .of_forall fun k => (max_eq_right (by linarith [h p s, mul_nonneg e.le (sum_nonneg (s := range k) fun j _ => z j p)])).symm
  · exact ((((not_summable_iff_tendsto_nat_atTop_of_nonneg (z · p)).1 s).const_mul_atTop e).eventually_ge_atTop (w p)).mono (by simp)

theorem almost_of_null (a : IsDivisor w) (pos : 0 ≤ w) (h : ∀ x, Made Graph.IsPoly x → deg (cl w * x) ≤ 0) : ∀ᶠ p in almost P, w p ≤ 0 :=
  almost_nonpos fun _ k _ e => ⟨w, a, pos, fun _ => le_rfl, (h _ (.prod k)).trans e.le⟩

theorem almost_apart (a : IsDivisor w) (pos : 0 ≤ w) (b : IsDivisor u) (h : ∀ᶠ p in almost P, w p = 0 ∨ u p = 0) (x) : deg (cl w * (cl u * x)) = 0 := by
  have key {u} (b : IsDivisor u) (h : ∀ᶠ p in almost P, w p = 0 ∨ u p = 0) : deg (cl w * (cl (fun p => max (u p) 0) * x)) = 0 := by
    have z := deg_eq_zero (a.min (b.max .zero)) (fun p => le_min (pos p) (by simp)) (h.mono fun p e => by have : 0 ≤ w p := pos p; grind)
    have := congr(deg ($(cl_mul_cl (a.sub (a.min (b.max .zero))) ((b.max .zero).sub (a.min (b.max .zero))) (by grind)) * x))
    rwa [cl_sub, cl_sub, mul_assoc, sub_mul, map_sub, z, sub_mul, mul_sub, map_sub, mul_left_comm _ (cl fun p => min _ _), z, sub_zero, sub_zero, zero_mul,
      map_zero] at this
  rw [cl_parts u, sub_mul, mul_sub, map_sub, key b h, key b.neg (by simpa), sub_self]

theorem map_inf'_nonpos [Fintype α] [Nonempty α] (Λ : (P → ℝ) →ₗ[ℝ] ℝ) (pos : ∀ u, IsConvex u → 0 ≤ Λ u) {A : α → P → ℝ} (c : ∀ a, IsConvex (A a)) (z : ∀ a, Λ (A a) = 0) :
    Λ (fun p => univ.inf' univ_nonempty (A · p)) ≤ 0 := by
  obtain ⟨B, -, z, k⟩ := inf'_induction univ_nonempty A (p := fun u => ∃ B, IsConvex B ∧ Λ B = 0 ∧ IsConvex (B - u))
    (fun u ⟨B, b, e, k⟩ v ⟨C, c, f, l⟩ => ⟨B + C, b.add c, by simp [e, f], ((k.add c).max (l.add b)).congr fun p => by dsimp; grind⟩)
    fun a _ => ⟨A a, c a, z a, by simpa using! IsConvex.zero⟩
  simpa [z, ← Finset.inf'_apply] using pos _ k

theorem deg_sup'_nonpos [Fintype α] [Nonempty α] [Fintype ι] (n : Nef x) (div : IsDivisor w) (pos : 0 ≤ w) (unit : z ∈ units P) {φ : α → ι → P → ℝ}
    (m : ∀ a i, φ a i ∈ units P) {k : ℕ} (le : ∀ p, w p ≠ 0 → 0 < z p ∧ ∀ a i, |φ a i p| ≤ k * z p)
    (h : ∀ a i (c : ℝ), deg (cl w * (cl (fun p => |φ a i p - c * z p|) * x)) = 0) : deg (cl w * (cl (fun p => univ.sup' univ_nonempty fun a => ∑ i, φ a i p) * x)) ≤ 0 := by
  classical
  set K := fun p => univ.sup' univ_nonempty fun a => ∑ i, φ a i p
  obtain ⟨⟨C, bound⟩, M, M0, size⟩ := And.intro (exists_bound (cl w * x)) (IsDivisor.of_unit unit).exists_le
  refine ge_of_tendsto (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 * (Fintype.card (α × ι) * M))).mul_const C) ((eventually_gt_atTop 0).mono fun N N0 => ?_)
  have : Nonempty (Icc (-(k * N : ℕ) : ℤ) (k * N : ℕ)) := ⟨⟨0, mem_Icc.2 (by omega)⟩⟩
  let T (g : α × ι → Icc (-(k * N : ℕ) : ℤ) (k * N : ℕ)) (j : α × ι) p := |φ j.1 j.2 p - (g j).1 / N * z p|
  let A g p := (univ.sup' univ_nonempty fun a => ∑ i, ((g (a, i) : Icc (_ : ℤ) _).1 / N : ℝ)) * z p + ∑ j, T g j p
  have c (g) : IsConvex (A g) := (IsConvex.of_unit (Submodule.smul_mem _ _ unit)).add <| .sum fun j _ =>
    have u := sub_mem (m j.1 j.2) (Submodule.smul_mem _ ((g j).1 / N : ℝ) unit); (IsConvex.of_unit u).max (.of_unit (neg_mem u))
  have low := map_inf'_nonpos (deg ∘ₗ LinearMap.mulLeft ℝ (cl w) ∘ₗ LinearMap.mulRight ℝ x ∘ₗ cl) (fun u c => Made.nonneg (n.cons c) div pos) c fun g => by
    change deg (cl w * (cl (A g) * x)) = 0
    rw [cl_add, cl_mul, cl_unit unit, smul_zero, ← sum_fn, map_sum]; simp [sum_mul, mul_sum, T, h]
  have e : IsDivisor fun p => K p - univ.inf' univ_nonempty (A · p) :=
    (IsConvex.sup' _ fun a _ => .sum fun i _ => .of_unit (m a i)).isDivisor.sub (.inf' _ (c · |>.isDivisor))
  have near (p) (ne : w p ≠ 0) : |K p - univ.inf' univ_nonempty (A · p)| ≤ 2 * (Fintype.card (α × ι) * M) / N * majorant p := by
    obtain ⟨o, le⟩ := le p ne
    have row (g a) : |∑ i, φ a i p - (∑ i, ((g (a, i) : Icc (_ : ℤ) _).1 / N : ℝ)) * z p| ≤ ∑ j, T g j p := by
      grw [sum_mul, ← sum_sub_distrib, abs_sum_le_sum_abs, Fintype.sum_prod_type, ← single_le_sum (fun _ _ => by positivity) (mem_univ a)]
    obtain ⟨g, small⟩ : ∃ g, ∀ j, T g j p ≤ z p / N := by
      have r (j : α × ι) : |φ j.1 j.2 p / z p * N| ≤ (k * N : ℕ) := by
        rw [abs_mul, abs_div, abs_of_pos o, Nat.abs_cast, Nat.cast_mul]; gcongr; exact (div_le_iff₀ o).2 (le ..)
      refine ⟨fun j => ⟨⌊φ j.1 j.2 p / z p * N⌋, mem_Icc.2 ⟨Int.le_floor.2 (mod_cast (abs_le.1 (r j)).1), Int.cast_le.1 ((Int.floor_le _).trans (mod_cast (abs_le.1 (r j)).2))⟩⟩,
        fun j => ?_⟩
      refine le_of_eq_of_le (b := |Int.fract (φ j.1 j.2 p / z p * N) * (z p / N)|) 
        (congrArg (fun t : ℝ => |t|) (by simp only [← Int.self_sub_floor]; generalize ⌊φ j.1 j.2 p / z p * N⌋ = t; field_simp)) ?_
      grw [abs_of_nonneg (by positivity), Int.fract_lt_one, one_mul]
    replace small := sum_le_card_nsmul univ _ _ fun j _ => small j
    obtain ⟨a, -, top⟩ := exists_mem_eq_sup' univ_nonempty fun a => ∑ i, ((g (a, i)).1 / N : ℝ)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (le_inf' _ _ fun g _ => sup'_le _ _ fun a _ => by
      dsimp only [A]; grw [← le_sup' _ (mem_univ a)]; linarith [(abs_le.1 (row g a)).2]))]
    grw [inf'_le _ (mem_univ g)]; dsimp only [A, K]
    grw [top, ← le_sup' _ (mem_univ a)]
    grw [nsmul_eq_mul, card_univ, le_of_abs_le (size p)] at small
    linear_combination 2 * small + (abs_le.1 (row g a)).1
  have b := (IsDivisor.majorant.const_mul (2 * (Fintype.card (α × ι) * M) / N)).clip e
  have := le_of_abs_le (bound (a := 2 * (Fintype.card (α × ι) * M) / N) b fun p => by have := majorant_pos p; exact abs_le.2 ⟨le_max_left .., max_le (neg_le_self (by positivity)) (min_le_right ..)⟩)
  have same := cl_mul_cl (b.sub e) div fun p => or_iff_not_imp_right.2 fun ne => sub_eq_zero.2 (clamp_eq_self_of_abs_le (near p ne))
  rw [cl_sub, sub_mul, sub_eq_zero] at same
  rw [← mul_assoc, same, mul_assoc, mul_left_comm, cl_sub, sub_mul, mul_sub, map_sub] at this
  exact (le_sub_self_iff _).2 low |>.trans (by simpa using this)

theorem almost_of_split [Fintype ι] {Q : (P → ℝ) → Prop} (poly : ∀ x, Made Q x → Made Graph.IsPoly x) (div : IsDivisor w) (pos : 0 ≤ w) (unit : z ∈ units P)
    (split : ∀ u ∈ units P, ∃ φ : ι → P → ℝ, (∀ p, ∑ i, φ i p = u p) ∧ ∀ i, φ i ∈ units P ∧ ∀ c : ℝ, Q fun p => |φ i p - c * z p|)
    (on : ∀ p, w p ≠ 0 → 0 < z p) (h : ∀ x, Made Q x → deg (cl w * x) = 0) : ∀ᶠ p in almost P, w p ≤ 0 := by
  suffices ∀ x, Made Graph.IsPoly x → ∀ y, Made Q y → deg (cl w * (x * y)) ≤ 0 from almost_of_null div pos fun x m => by simpa using this x m 1 .one
  intro x m
  induction m with
  | one => simp +contextual [h]
  | @cons K x k m ih =>
  intro y q
  have old := m
  replace m := m.mul (poly y q)
  obtain ⟨s, ne, units, e⟩ := id k
  have := ne.to_subtype
  choose φ sum mem pencil using fun u : s => split u (units u u.2)
  have b (a i) := IsDivisor.of_unit (mem a i); have b' := IsDivisor.of_unit unit
  let c (k : ℕ) p := min (w p) (max (k * z p - ∑ j : s × ι, |φ j.1 j.2 p|) 0)
  have d (k) : IsDivisor (c k) := by fun_prop
  have o (k) : 0 ≤ c k := fun p => le_min (pos p) (by simp)
  refine ge_of_tendsto' (tendsto_deg (D := fun k p => w p - c k p) (fun k => div.sub (d k)) (by simp [c]) (fun i j l p => ?_) (.of_forall fun p => ?_) (m.cons k)) fun k => ?_
  · obtain e | e := eq_or_ne (w p) 0
    · simp [c, e]
    have := on p e; dsimp only [c]; gcongr
  · obtain e | e := eq_or_ne (w p) 0
    · simp [c, e]
    exact tendsto_const_nhds.congr' (((tendsto_natCast_atTop_atTop.atTop_mul_const (on p e)).eventually_ge_atTop (w p + ∑ j : s × ι, |φ j.1 j.2 p|)).mono
      fun k l => (sub_eq_zero.2 (min_eq_left (le_max_of_le_left (by linarith))).symm).symm)
  have := deg_sup'_nonpos (k := k) m.nef (d k) (o k) unit mem (fun p ne => by
    obtain ⟨x, y⟩ := lt_min_iff.1 ((o k p).lt_of_ne' ne)
    exact ⟨on p x.ne', fun a i => (single_le_sum (f := fun j : s × ι => |φ j.1 j.2 p|) (by simp) (mem_univ (a, i))).trans (le_of_lt (by simpa using y))⟩) fun a i t => by
      have n : Nef (x * (cl _ * y)) := (old.mul (poly _ (q.cons (pencil a i t)))).nef
      rw [mul_left_comm _ x]
      exact ((n.mono (d k) div fun _ => min_le_left ..).trans (ih _ (q.cons (pencil a i t)))).antisymm (n.nonneg (d k) (o k))
  rw [cl_congr (u := fun p => univ.sup' _ _) (v := K) fun p => eq_of_forall_ge_iff (by simp [sum, e])] at this
  rwa [cl_sub, sub_mul, map_sub, mul_assoc, le_sub_self_iff]

variable [AddCommGroup E] {val : P → Val E} {Y : Numbers E m}

section
variable {P : Type} [Divisors P] {val : P → Val E} {u : P → ℝ}

theorem isPoly_iff (mem : ∀ u, u ∈ units P ↔ ∃ φ, (val · φ) = u) : Graph.IsPoly u ↔ ∃ Δ, IsPolytope Δ ∧ (fun p => Δ (val p)) = u := by
  classical
  refine ⟨fun ⟨s, ne, m, e⟩ => ?_, ?_⟩
  · choose φ k using fun v : s => (mem v).1 (m v v.2)
    exact ⟨fun G => s.attach.sup' ne.attach (G <| φ ·), .fun_finsetSup' _ fun _ _ => by fun_prop, funext fun p => eq_of_forall_ge_iff (by simp [e, congrFun (k _) p])⟩
  rintro ⟨_, ⟨s, ne, rfl⟩, rfl⟩
  exact ⟨s.image fun φ => (val · φ), ne.image _, forall_mem_image.2 fun φ _ => (mem _).2 ⟨φ, rfl⟩, by simp⟩

theorem isDivisor_toric (mem : ∀ u, u ∈ units P ↔ ∃ φ, (val · φ) = u) {D} : IsToric D → IsDivisor fun p => D (val p)
  | ⟨_, _, a, b, e⟩ => e ▸ ((isPoly_iff mem).2 ⟨_, a, rfl⟩).convex.isDivisor.sub ((isPoly_iff mem).2 ⟨_, b, rfl⟩).convex.isDivisor

end

theorem exists_chow (mem : ∀ u, u ∈ units P ↔ ∃ φ, (val · φ) = u) (h : Computes Y val) :
    ∃ κ : Chow E →ₐ[ℝ] Graph.Cycle P, (∀ {D}, IsToric D → κ (.of D) = cl fun p => D (val p)) ∧ ∀ x, deg (κ x) = Y.num x := by
  have o : Chow.Obeys fun D : Val E → ℝ => cl fun p => D (val p) :=
    ⟨fun _ _ => cl_add .., fun φ => cl_unit ((mem _).2 ⟨φ, rfl⟩), fun D t p z => prod_eq_zero (isDivisor_toric mem <| t ·) (fun i _ => p i _) fun _ => z _⟩
  refine ⟨o.lift, o.lift_of, LinearMap.congr_fun (Chow.linearMap_ext (f := deg ∘ₗ o.lift.toLinearMap) fun k D p => ?_)⟩
  simpa [o.lift_of (p _).toric] using h (p · |>.toric)

end FormsAsCovers.Summit.Square
