import Gln.GaussianModel.TensorProducts.CutsAndConvexity.BoundedFrames
import Gln.GaussianModel.AllRanks.EntryTimes.Divisors
import Gln.GaussianModel.AllRanks.EntryTimes.StoppingTime

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit Real Set Filter Topology Ages
open Grand.Entry (Estimates Atoms entry entry_one Within bump gap shell spread_of_sharp)

namespace Ages
variable {n N C : ℕ} {c : Chain n} {w x y h r ε : ℝ} {v : Fin n → 𝔸} {W : Window}

theorem le_entry (E : Estimates c C h) {a : W.Point n} (two : 2 ≤ r) (size : W.size ≤ r) (l : ‖a.1‖ + 2 ≤ r) (pos : 0 < ε) (one : ε ≤ 1) (far : 2 * ε < ‖a.1‖) :
    -((r ^ C + C + C * C + C * log ε⁻¹) * h) ≤ entry c W 1 ε a := by
  obtain ⟨A⟩ : Nonempty (Atoms c W) := inferInstance
  have hp := E.pos
  have L : 0 ≤ log ε⁻¹ := log_nonneg ((one_le_inv₀ pos).2 one)
  have l₁ : -((r ^ C + C) * h) ≤ -(r ^ C * h) := by gcongr; simp
  have l₂ : -((r ^ C + C) * h) ≤ -(C * h) := by gcongr; exact le_add_of_nonneg_left (by positivity)
  have miss {x : W.Point n} (h : ‖x.1‖ + 2 ≤ r) : A.Misses _ (2 * ε) x := fun a ne near =>
    l₁.trans (E.le_time A two size ne (by linarith [near.2, norm_le_insert' (A.addr a).1 x.1]))
  have h₁ := E.le_entry A one_ne_zero pos (fun t l => c.isLowerSet_times _ (l.le.trans l₁) (E.early_times two size)) (miss (by simpa)) (miss l)
    fun k => far.not_ge (by simpa using k.2)
  grw [← Entry.sub_le_cap pos one ((Entry.spread_mono _ l₂).trans E.early_spread), Entry.fibreWeight_one, add_zero, one_div, E.z_le, E.z_le] at h₁
  linarith

theorem entry_le (o : Off c W.mod) (k : Clean c ε x) (pos : 0 < ε) {a} (m : a ∈ c.atoms W x) (far : ¬Within ε a 0) : entry c W 1 ε a ≤ x := by
  refine Entry.entry_le_of_sharp o.sharp pos (fun t l _ b ⟨y, i, m⟩ ⟨e, s⟩ => Prod.ext ((k t l).2 _ ⟨_, o.group ▸ m, rfl, ?_⟩ (by simpa using s)) e) m far
  rw [e] at i; exact lattice_le_one (Window.inCell_zero.1 i)

theorem off_one (s : c.z = 0) : Off c 1 := ⟨s, c.leg_prime.not_dvd_one⟩

theorem stop_spec (E : Estimates c C h) (s : c.z = 0) (pos : 0 < w) (glb : IsGLB (entry c (.of 6 1) 1 (w / 12) '' shell n _ w) x) :
    Clean c w x ∧ Dirty c (2 * w) x := by
  obtain ⟨A⟩ : Nonempty (Atoms c (.of 6 1)) := inferInstance
  obtain ⟨T, -, miss⟩ := (A.le_stop pos).1 le_rfl
  have k : Clean c w (A.stop w) := fun t l => ⟨T l, fun u ⟨v, m, e, i⟩ => e ▸ (A.misses_of_sharp s).1 miss t l (T l) v m i⟩
  refine ⟨k.mono le_rfl ?_, Dirty.mono (x := A.stop (2 * w)) (fun T => ?_) le_rfl (glb.2 (forall_mem_image.2 fun a m => ?_))⟩
  · obtain ⟨a, m, e⟩ := A.exists_entered (by decide) pos
    refine (glb.1 (mem_image_of_mem _ m)).trans (entry_le (off_one s) (k.mono (by linarith) le_rfl) (by positivity) ?_ (Entry.not_within_of_shell m (by linarith)))
    cases e with
    | atom _ l => exact (A.addr_mem_atoms s).2 fun _ => l
    | sharp _ m => exact m
    | axis _ => simp [Entry.blur_of_sharp s, Prod.mk_zero_zero]
  · obtain e | e | ⟨a, ne, ⟨z, l⟩, e⟩ := A.stop_cases (mul_pos two_pos pos)
    · exact (e T).elim
    · rw [spread_of_sharp s] at e; linarith
    obtain ⟨y, i, m⟩ := (A.addr_mem_atoms s).2 fun _ => e.le
    rw [z] at i
    exact ⟨(A.addr a).1, ⟨vec (A.addr a).1 y, m, rfl, by simpa using Window.inCell_zero.1 i⟩, fun e => ne (A.injective s ((Prod.ext e z).trans (map_zero _).symm)), by simpa using l⟩
  simpa [Entry.cap, s] using E.le_entry_shell A (δ := w / 12) one_ne_zero (by positivity) (by linarith) m

structure IsPlateau (c : Chain n) (x : ℝ) (N : ℕ) (ε : ℝ) (v : Fin n → 𝔸) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  le {u} : Close N ε (located c u) v → ageOf c x u ≤ a
  ge : 0 < a → ∃ u, Close N (2 * ε) (located c u) v ∧ a ≤ ageOf c x u

theorem isPlateau_zero (k : Clean c (4 * ε) x) (no : ¬(finite v ∈ lattice (Fin n) 1 ∧ 3 * ε < ‖real v‖)) : IsPlateau c x N ε v 0 := by
  refine ⟨le_rfl, fun {u} h => le_of_not_gt fun a => no ⟨?_, ?_⟩, by simp⟩
  · simpa using sub_mem (located_mem_of_ageOf a).1 (lattice_le_one h.mem)
  linarith [k.lt a, show ‖u - real v‖ ≤ ε from h.le, norm_le_insert' u (real v)]

theorem isPlateau [NeZero N] (o : Off c N) (k : Clean c (4 * ε) x) (pos : 0 < ε) (far : 3 * ε < ‖real v‖) {a} (i : (Window.int N).InCell (finite v) a)
    (glb : IsGLB (entry c (.int N) 1 ε '' Metric.closedBall (real v) ε ×ˢ {a}) y) : IsPlateau c x N ε v (max (x - y) 0) := by
  refine ⟨le_max_right .., fun {u} h => (le_or_gt _ 0).elim le_max_of_le_right fun p => le_max_of_le_left (le_sub_comm.1 ?_), fun p => ?_⟩
  · refine (glb.1 ⟨(u, a), ⟨mem_closedBall_iff_norm.2 h.le, rfl⟩, rfl⟩).trans (entry_le (W := .int N) o (k.mono (by linarith) (by linarith)) pos
      ⟨_, i.of_sub h.mem, o.group ▸ (located_mem_of_ageOf p).2⟩ fun l => ?_)
    linarith [k.lt p, show ‖u‖ ≤ ε by simpa using l.2]
  replace p : 0 < x - y := by simpa using p
  have key {b} (z : 0 ≤ b) (H : ∀ u, Close N (2 * ε) (located c u) v → 0 < ageOf c x u → ageOf c x u ≤ b) : x - b ≤ y := by
    refine glb.2 (forall_mem_image.2 ?_)
    rintro ⟨e, _⟩ ⟨m, rfl⟩
    refine (Entry.le_entry_of_sharp o.sharp one_ne_zero pos fun t l => ?_).trans_eq (by rw [Entry.fibreWeight_one, add_zero])
    have T := (k t (by linarith)).1
    refine ⟨o.times ▸ T, ?_⟩
    rintro ⟨u, _⟩ ⟨f, j, g⟩ ⟨rfl, s⟩
    rw [o.group] at g
    have near : Close N (2 * ε) (vec u f) v :=
      ⟨(norm_sub_le_norm_sub_add_norm_sub u e _).trans (by linarith [mem_closedBall_iff_norm.1 m]), j.sub_mem i⟩
    have z : u ≠ 0 := by rintro rfl; linarith [show ‖real v‖ ≤ 2 * ε by simpa using near.le]
    have int : f ∈ lattice (Fin n) 1 := by simpa using j.mem
    have le := le_ageOf (x := x) z ⟨_, g, rfl, int⟩
    linarith [H u (by simpa using (o.located T g int z).trans near) (by linarith)]
  by_cases! ex : ∃ u, Close N (2 * ε) (located c u) v ∧ 0 < ageOf c x u
  · obtain ⟨u, h, a⟩ := ex
    exact ⟨u, h, max_le (sub_le_comm.1 (key a.le fun u' h' a' => by rw [k.eq a' a ((h'.trans h.symm).le.trans (by linarith))])) a.le⟩
  linarith [key le_rfl fun u h _ => ex u h]

end Ages

variable {ι P : Type} {n : ℕ} [Divisors P] {R Q B : ι → ℝ} {c : ι → P → Chain n}

theorem Ages.exists_least {c : P → Chain n} (h : IsChains c) {W : Window} (w) {K : Set (W.Point n)} (hK : IsCompact K) (ne : K.Nonempty) :
    ∃ y : P → ℝ, (IsConvex fun p => -y p) ∧ ∀ p, IsGLB (entry (c p) W 1 w '' K) (y p) := by
  obtain ⟨k, C, -, pos, bd⟩ := (h.family fun _ : Unit => 0).exists_pos
  have cont : SizeContinuousOn (fun x p => -entry (c p) W 1 w x) K := by
    rintro ⟨u, a⟩ - ε hε
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    rw [nhds_prod_eq, nhds_discrete (W.Cell n), prod_pure, eventually_map]
    set φ := bump (Entry.round _ w) W.mod (vec u (W.lift a))
    have : Tendsto (fun u' => (φ.level : ℝ) ^ k * ((1 + ‖u' - u‖) ^ (k + 1) * φ.seminorm (k + 1) * ‖u' - u‖) * C ()) (𝓝 u) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [this.eventually_le_const hε] with u' l p
    have := majorant_pos p
    have := pos ()
    grw [← l, ← Test.gauge_le (Test.level_sub_dvd (Test.level_translate_dvd dvd_rfl (zero_mem _)) dvd_rfl) φ.level_ne_zero
      (Entry.seminorm_translate_sub_le φ k (u' - u)), mul_assoc, ← bd]
    simp [φ, entry_one, Window.point, ← Entry.bump_add, ← vec_add, Entry.gap_eq]
  refine ⟨fun p => -sSup ((fun x => -entry (c p) W 1 w x) '' K), ?_, fun p => ?_⟩
  · simpa using IsConvex.sSup (fun x _ => by simpa only [entry_one] using! IsConvex.of_unit (neg_mem (h.unit _))) cont hK
  simpa only [← image_neg_eq_neg, image_image, neg_neg] using (isLUB_csSup (ne.image _) (cont.bddAbove hK p)).neg

theorem Chains.estimates (h : Chains R c) : ∃ (C : ℕ) (M : ι → ℝ), Bounded R M ∧ ∀ i p, Estimates (c i p) C (M i * majorant p) :=
  let ⟨k, M, a, pos, b⟩ := h.exists_pos
  let ⟨C, E⟩ := (Entry.eventually_estimates n k 1).exists
  ⟨C, M, a, fun i p => E _ _ (mul_pos (pos i) (majorant_pos p)) fun φ => by simpa using b i φ p⟩

theorem Chains.exists_stop (h : Chains R c) (b : Bounded R Q) (pos : ∀ i, 0 < Q i) : ∃ x, IsStop R c Q x := by
  obtain ⟨C, _, -, E⟩ := h.estimates
  obtain ⟨k, M, hM, M0, bd⟩ := h.exists_pos
  obtain ⟨D, -, le⟩ := Entry.exists_abs_entry_le n k
  have one (i) : 1 ≤ 2 * Q i + 1 := by linarith [pos i]
  have w (i) : 0 < (2 * Q i + 1)⁻¹ := inv_pos.2 (one_pos.trans_le (one i))
  have : Nonempty P := Divisors.nonempty P
  have w1 (i) := inv_le_one_of_one_le₀ (one i)
  choose x cv glb using fun i => exists_least (h.isChains i) (W := .of 6 1) ((2 * Q i + 1)⁻¹ / 12) (Entry.isCompact_shell _)
    (Entry.nonempty_shell (c i (Classical.arbitrary P)) (w i).le)
  refine ⟨x, h, cv, ⟨fun i => D * (12 * (2 * Q i + 1)) ^ (3 * k) * M i, by bounded, fun i p => ?_⟩,
    ⟨fun i => 2 * Q i + 1, by bounded, one, fun i p s => (stop_spec (E i p) s (w i) (glb i p)).1⟩,
    fun i p s => (stop_spec (E i p) s (w i) (glb i p)).2.mono (by have := pos i; field_simp; linarith) le_rfl⟩
  have H {a} (m : a ∈ shell n (.of 6 1) (2 * Q i + 1)⁻¹) := abs_le.1 <| le (c := c i p) (x := a) (w := (2 * Q i + 1)⁻¹ / 12) (R := 12 * (2 * Q i + 1))
    ⟨mul_pos (M0 i) (majorant_pos p), (bd i · p)⟩ one_ne_zero (by linarith [w i]) (by linarith [w1 i]) (by simp) (by norm_num; linarith [one i])
    (by linarith [Entry.norm_le_of_shell m, w1 i, one i])
  dsimp only; rw [mul_assoc _ (M i)]
  exact abs_le.2 ⟨(glb i p).2 (forall_mem_image.2 fun _ m => (H m).1),
    let ⟨_, m⟩ := Entry.nonempty_shell (N := .of 6 1) (c i p) (w i).le; ((glb i p).1 (mem_image_of_mem _ m)).trans (H m).2⟩

theorem Chains.exists_isPlateau_entryTime (h : Chains R c) {N : ι → ℕ} (z : ∀ i, N i ≠ 0) (bN : Bounded R fun i => (N i : ℝ)) {v : ι → Fin n → 𝔸}
    (bv : Bounded R fun i => ‖real (v i)‖) (b : Bounded R B) (B0 : ∀ i, 0 ≤ B i) :
    ∃ M : ι → ℝ, Bounded R M ∧ ∀ i, finite (v i) ∈ lattice (Fin n) 1 ∧ 3 * exp (-B i) < ‖real (v i)‖ → ∃ y : P → ℝ, (IsConvex fun p => -y p) ∧
      ∀ p, -(M i * majorant p) ≤ y p ∧ ∀ x, Off (c i p) (N i) → Clean (c i p) (4 * exp (-B i)) x → IsPlateau (c i p) x (N i) (exp (-B i)) (v i) (max (x - y p) 0) := by
  obtain ⟨C, M, hM, E⟩ := h.estimates
  refine ⟨fun i => ((N i + ‖real (v i)‖ + 3) ^ C + C + C * C + C * B i) * M i, by bounded, fun i ⟨int, far⟩ => ?_⟩
  have : NeZero (N i) := ⟨z i⟩
  have one : exp (-B i) ≤ 1 := by simpa using B0 i
  obtain ⟨a, cell⟩ := (Window.exists_inCell (N := .int (N i)) (y := finite (v i))).2 (by simpa)
  obtain ⟨y, cv, glb⟩ := exists_least (h.isChains i) (exp (-B i)) ((isCompact_closedBall (real (v i)) (exp (-B i))).prod (isCompact_singleton (x := a)))
    (by simp [exp_nonneg])
  refine ⟨y, cv, fun p => ⟨(glb p).2 (forall_mem_image.2 fun e m => ?_), fun x o k => isPlateau o k (exp_pos _) far cell (glb p)⟩⟩
  have := abs_le.1 ((abs_norm_sub_norm_le _ _).trans (mem_closedBall_iff_norm.1 m.1))
  have := (N i).cast_nonneg (α := ℝ)
  have := norm_nonneg (real (v i))
  simpa [mul_assoc] using le_entry (E i p) (a := e) (r := N i + ‖real (v i)‖ + 3) (by linarith) (by dsimp only; linarith) (by linarith) (exp_pos _) one (by linarith)

end GaussianTensorProducts
