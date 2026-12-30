import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.PatchesAnyRank

noncomputable section
namespace FormsAsCovers.Tests.Flat
open Grand Grand.𝔸 Grand.Limit Grand.Entry Tube Set Metric Filter Topology WithLp
variable {n N : ℕ} [NeZero N] {t : ℝ}

variable (N) in
def mark (k : Fin n → ℤ) (v : Fin n → ℝ) : (Window.int N).Point n := (toLp 2 v, fun i => k i)

section
variable {c : Chain n} {g : Label n} {k : Fin n → ℤ} {v : Fin n → ℝ}

theorem mark_mem {H} : mark N k v ∈ (Window.int N).image H ↔ ∃ x ∈ H, real x = toLp 2 v ∧ finite (x - diag k) ∈ lattice (Fin n) N := by
  have a : (Window.int N).InCell (finite (diag k)) fun i => k i := by simpa [diag_eq] using (Window.int N).inCell_int k
  exact Window.mem_image.trans ⟨fun ⟨y, b, m⟩ => ⟨_, m, rfl, b.sub_mem a⟩, fun ⟨x, m, e, b⟩ => ⟨finite x, a.of_sub b, show vec (toLp 2 v) _ ∈ H from e ▸ m⟩⟩

omit [NeZero N] in
theorem integral_of_address {x} (h : finite (x - diag k) ∈ lattice (Fin n) N) : finite x ∈ lattice (Fin n) 1 := by
  simpa using add_mem (lattice_le_one h) (finite_diag_mem k)

theorem accurate_of_basis (s : Stays c) (l : c.zp N < duration c)
    (h : ∀ i, ∃ t < stop c - c.zp N, mark N (Pi.single i 1) (int (Pi.single i 1)) ∈ (Window.int N).image (c.group 1 t)) : Accurate c N := by
  have ex i : ∃ x ∈ c.group 1 (start c), real x = ι (Pi.single i 1) ∧ finite (x - diag (Pi.single i 1)) ∈ lattice (Fin n) N := by
    obtain ⟨t, k, m⟩ := h i
    obtain ⟨y, m, e, f⟩ := mark_mem.1 m
    obtain ⟨x, m', e', f'⟩ := s.start_mem.2.ge (ι_mem (Pi.single i 1))
    have := s.mem_lattice (x := x - y) (NeZero.ne N) l (max_lt k (lt_sub_comm.1 l))
      (sub_mem (c.group_mono 1 (le_max_right ..) m') (c.group_mono 1 (le_max_left ..) m)) (by rw [map_sub, e, e']; exact sub_self _)
      (sub_mem f' (integral_of_address f))
    exact ⟨x, m', e', by simpa using add_mem this f⟩
  choose x m e f using ex
  refine fun v => ⟨∑ i, v i • x i, sum_mem fun i _ => zsmul_mem (m i) _, ?_, ?_⟩
  · simpa only [map_sum, map_zsmul, e] using congrArg ι (pi_eq_sum_univ' v).symm
  · simpa only [congrArg diag (pi_eq_sum_univ' v), map_sum, map_zsmul, ← Finset.sum_sub_distrib, ← smul_sub] using
      sum_mem (t := .univ) fun i _ => zsmul_mem (f i) (v i)

theorem entry_mark {a : ℝ} (s : Stays (seen c g)) (d : n * dist g std ≤ 8⁻¹) (l : c.zp N < duration (seen c g))
    (e : ∀ t ≠ 0, arrive c (comb g (int t)) = a - age (seen c g) t) :
    (Accurate (seen c g) N → ∀ i, entry c _ 1 8⁻¹ (mark N (Pi.single i 1) (g i)) ≤ a) ∧
    ((∀ i, ∃ v, dist v (g i) ≤ 4⁻¹ ∧ entry c _ 1 8⁻¹ (mark N (Pi.single i 1) v) < a + duration (seen c g) - c.zp N) → Accurate (seen c g) N) := by
  have eq : Chain.join (frame g) 1 • seen c g = c := smul_inv_smul ..
  obtain ⟨a', S, e'⟩ := exists_spans s d
  obtain ⟨k, z⟩ : ∃ k : Fin n → ℤ, k ≠ 0 := ⟨Pi.single ⟨0, Nat.pos_of_ne_zero c.dim_ne_zero⟩ 1, by simp⟩
  obtain rfl : a = a' := by linarith [e k z, e' k z]
  generalize seen c g = c' at *
  have sharp : c.z = 0 := by simp [← eq, s.sharp]
  have L i := ((S 1).lone sharp le_rfl d (Finset.mem_univ i)).1
  rw [show c.zp N = c'.zp N by simp [← eq]] at l ⊢
  have r : c'.G ((Chain.join (frame g) 1)⁻¹ • Chain.origin n) = start c' - a := by
    have := enter_smul (frame g) 1 (ι_eq_zero.not.2 z) (s.start_mem.2.ge (ι_mem k))
    rw [eq, frame_mulVec d] at this
    linarith [this.symm.trans (e k z), age_eq (c := c') z]
  have zp := c'.fibreWeight_nonneg N
  have early {t} (k : t < a + duration c' - c'.zp N) : t ∈ c.times N ∧ c.group N t = c.group 1 t := by
    have m := c'.mem_times_smul 1 .. |>.1 (eq.symm ▸ (S 1).atomic (t := t) (by linarith))
    have q := s.clock_one_eq_self l (by rw [duration] at k; linarith) m
    subst eq
    refine ⟨(c'.mem_times_smul ..).2 (q ▸ c'.timeChange_mem_times 1 N m), AddSubgroup.ext fun x => ?_⟩
    rw [← mulVec_inv (Chain.join (frame g) 1) x, Chain.mem_group_smul, Chain.mem_group_smul, ← c'.group_timeChange 1 N m, q]
  have move {t k} : mark N k (comb g (int k)) ∈ (Window.int N).image (c.group 1 t) ↔
      mark N k (int k) ∈ (Window.int N).image (c'.group 1 (t + (start c' - a))) := by
    simp [Window.mem_image, ← r, ← Chain.mem_group_smul, eq, Chain.join_mulVec, frame_mulVec d, mark]
  have point {t k v} (q : t < a + duration c' - c'.zp N) (m : mark N k v ∈ c.atoms _ t) : v ∈ pts c t :=
    let ⟨x, m, e, f⟩ := mark_mem.1 m; ⟨x, (early q).2 ▸ m, e, integral_of_address f⟩
  refine ⟨fun A i => entry_le_of_sharp sharp (by norm_num) (fun t q _ y m w => Prod.ext (ofLp_injective 2 ?_) w.1) ?_ fun w => ?_,
    fun h => accurate_of_basis s l fun i => ?_⟩
  · have : y = mark N 0 y.1 := Prod.ext rfl (w.1.trans (by ext; simp [mark]))
    exact ((L i).clear t (by linarith)).2 _ (point (by linarith) (this ▸ m)) (by simpa using ((norm_ofLp_le _).trans w.2).trans_lt (c := 2⁻¹) (by norm_num))
  · rw [Chain.atoms, (early (by linarith)).2]
    have := (move (t := a)).2 (by rw [add_sub_cancel]; exact mark_mem.2 (A (Pi.single i 1)))
    rwa [int_single, comb_single] at this
  · have a : 7 / 8 ≤ ‖g i‖ := by simpa using le_norm_comb (k := Pi.single i 1) d
    have b : ‖g i‖ ≤ 8⁻¹ := by simpa [mark] using (norm_ofLp_le _).trans w.2
    linarith
  obtain ⟨v, near, lt⟩ := h i
  contrapose! lt
  refine (le_entry_of_sharp (N := .int N) sharp one_ne_zero (w := 8⁻¹) (by norm_num) fun t q => ⟨(early q).1, fun y m w => ?_⟩).trans
    (by rw [c.fibreWeight_eq_zero c.leg_prime.not_dvd_one, add_zero])
  rw [show y = mark N (Pi.single i 1) y.1 from Prod.ext rfl w.1] at m
  have b : dist y.1.ofLp v ≤ 8⁻¹ := (dist_eq_norm ..).trans_le ((norm_ofLp_le _).trans w.2)
  rw [(L i).clear.eq (point q m) (L i).mem (by linarith) (L i).lt (by linarith [dist_triangle y.1.ofLp v (g i)]), Chain.atoms, (early q).2] at m
  exact lt (t + (start c' - a)) (by rw [duration] at q; linarith) (move.1 (by simpa using m))

end

variable {P : Type} [Divisors P] {c : P → Chain n}

theorem IsUnits.isConvex_zp₂ (U : IsUnits c) (N) : IsConvex fun p => (c p).zp N := .max (.of_unit (U.unit _)) .zero

structure IsLevel (c : P → Chain n) (N : ℕ) (ε : ℝ) (e : P → ℝ) (g : P → Label n) : Prop where
  dominated : ∃ H, Dominates H e
  nonneg (p : P) : 0 ≤ e p
  near : Near c (2 * ε) {p | (c p).z = 0 ∧ 0 < e p} g
  accurate {p : P} : (c p).z = 0 → 0 < e p → Accurate (seen (c p) (g p)) N
  le {p : P} : (c p).z = 0 → 0 < e p → e p ≤ duration (seen (c p) (g p)) - (c p).zp N
  label_eq {p : P} {h} : dist h std ≤ ε → Stays (seen (c p) h) → g p = h
  eq {p : P} {h} : dist h std ≤ ε → Stays (seen (c p) h) → Accurate (seen (c p) h) N → e p = max (duration (seen (c p) h) - (c p).zp N) 0

theorem tendsto_double : Tendsto (2 * · : ℝ → ℝ) (𝓝[>] 0) (𝓝[>] 0) := by simpa using TendstoNhdsWithinIoi.const_mul (two_pos (α := ℝ)) (tendsto_id (x := 𝓝[>] 0))

variable (N) in
theorem IsUnits.exists_level (U : IsUnits c) : ∀ᶠ ε in 𝓝[>] 0, ∃ e g, IsLevel c N ε e g := by
  filter_upwards [U.exists_patch, tendsto_double.eventually (U.exists_depth (univ_ne c) le_rfl), tendsto_double.eventually (eventually_small n (r := 8⁻¹)),
    eventually_small 2 (r := 8⁻¹)] with ε ⟨A, g, ⟨_, dA⟩, near, le, eq⟩ ⟨X, Y, _, D⟩ ε₁ ε₂
  choose F cF eF using fun i => ((U.fam_entry (.int N) 8⁻¹ univ).2.comp (k := mark N (Pi.single i 1)) (by unfold mark; fun_prop)).exists_sup
    (isCompact_closedBall (std i) 8⁻¹) (by simp)
  set B := Finset.univ.sup' (univ_ne c) fun i p => -X p - F i p
  obtain ⟨_, dB⟩ := dominated_max ⟨_, dA.neg⟩ (v := B) <|
    Finset.sup'_induction (p := fun u => ∃ H, Dominates H u) _ _ (fun _ a _ => dominated_max a) fun i _ => ⟨_, D.concave.dominates.sub (cF i).dominates⟩
  have pos {p} (l : 0 < max (-max (-A p) (B p) - (c p).zp N) 0) : (c p).zp N < A p ∧ 0 < A p ∧ B p < -(c p).zp N := by
    have := (c p).fibreWeight_nonneg N; grind
  refine ⟨fun p => max (-max (-A p) (B p) - (c p).zp N) 0, g, dominated_max ⟨_, dB.neg.sub (U.isConvex_zp₂ N).dominates⟩ ⟨_, IsConvex.zero.dominates⟩,
    fun _ => le_max_right .., ⟨fun m => near.dist_le ⟨m.1, (pos m.2).2.1⟩, fun m => near.stays ⟨m.1, (pos m.2).2.1⟩⟩, fun {p} z l => ?_, fun {p} z l => ?_,
    fun d s => (eq _ _ d s).1, fun {p h} d s acc => ?_⟩
  · obtain ⟨a, b, b'⟩ := pos l
    have d := near.dist_le ⟨z, b⟩
    obtain ⟨-, x, y⟩ := D.eq le_rfl ε₁ d (near.stays ⟨z, b⟩)
    refine (entry_mark (near.stays ⟨z, b⟩) (by grw [d, ε₁]) (a.trans_le (le p z b)) y).2 fun i => (eF i p trivial).1.imp fun v ⟨(m : dist _ _ ≤ _), k⟩ =>
      ⟨by linarith [dist_triangle_right v (g p i) (std i), dist_le_pi_dist (g p) std i], ?_⟩
    linarith [show _ ≤ B p from Finset.le_sup' (fun i p => -X p - F i p) (Finset.mem_univ i) p]
  · have := pos l
    have := le p z this.2.1
    grind only [= max_def]
  obtain ⟨-, x, y⟩ := D.eq le_rfl ε₁ (by linarith [dist_nonneg.trans d]) s
  obtain l | l := le_or_gt (duration (seen (c p) h)) ((c p).zp N)
  · rw [(eq p h d s).2, max_eq_right (sub_nonpos.2 l), max_eq_right (by linarith [le_max_left (-duration (seen (c p) h)) (B p)])]
  rw [max_eq_left (b := B p), neg_neg, (eq p h d s).2]
  refine (Finset.sup'_apply ..).trans_le (Finset.sup'_le _ _ fun i _ => ?_)
  linarith [(entry_mark s (le_trans (by gcongr; linarith [dist_nonneg.trans d]) ε₁) l y).1 acc i, (eq p h d s).2,
    (eF i p trivial).2 ⟨h i, (dist_le_pi_dist h std i).trans (by linarith), rfl⟩]

end FormsAsCovers.Tests.Flat
