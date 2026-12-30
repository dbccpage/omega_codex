import Gln.Reciprocity.FontaineMazur.Local.Lattice.CellScheme.SmallDefects
import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.Main

noncomputable section

open Real MeasureTheory Set Filter CatZeroCone EuclideanCone FontaineMazurTheory.Registers

namespace FontaineMazurTheory.Local.Lattice.Scheme

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {T : Sites K Λ} {G : Ground Λ} {V V' : Type} [Fintype V] [Fintype V']
  {g : Gauge K} {bad bad' : Finset ℕ} {z : SimpleFunc (Pt K) (RealFiltration G.Sub)} {h : Pt K → RealFiltration G.Sub}
  {u u₀ t far M L Y : ℝ} {C : Probe T V} {C' : Probe T V'}

theorem rep_le (fits : C.Fits bad g 1 u) {k v} (ne : C.fn k v ≠ 0) : (C.rep k).u - 1 ≤ log (T.prime v) := by
  simpa [Sites.frob] using (Gauge.u_mem_of_dist_le (fits k v ne).2.2.2.le).1

theorem volume_not_agreesOn (H : StepFibres T bad' z (u₀ - t) (u - t) M L h) (sub : bad' ⊆ bad) (hL : 0 ≤ L) {c : ℝ} (hc : 0 < c)
    (deep : L * c * exp t ≤ exp far) (large : L * exp 1 ≤ exp far) (fits : C.Fits bad g 1 (u - far))
    (high : ∀ k, u₀ + far ≤ (C.rep k).u + u) (total : exp (far + max u u₀) ≤ totalSize C.depth) (ge : 0 ≤ far) :
    volume {x ∈ strip (u - t) (u - t + 1) | ¬T.AgreesOn (∑ k, c • C.fn k) (h x) (fun v => T.stepEta z (T.frob v * x)) M⁻¹} ≤
      .ofReal M⁻¹ := by
  have eq : ∑ k, c • C.fn k = fun v => c * ∑ k, C.fn k v := by ext; simp [Finset.mul_sum]
  have := H.agrees (δ := fun v => c * ∑ k, C.fn k v) (j := fun _ => 1) (δ₀ := c * exp (u - far))
    ((Finset.measurable_sum _ fun k _ => C.measurable k).const_mul c) ((integrable_finset_sum _ fun k _ => C.integrable k).const_mul c)
    measurable_const (fun v => ⟨mul_nonneg hc.le (Finset.sum_nonneg fun k _ => C.nonneg k v), ?_⟩) ?_ (fun v pos => ?_) (.inl ?_)
  · simpa only [eq, pow_one] using this
  · gcongr
    by_cases! zero : ∀ k, C.fn k v = 0
    · simp [zero, exp_nonneg]
    obtain ⟨k, ne⟩ := zero
    rw [Fintype.sum_eq_single k fun l n => not_not.1 fun ne' => n (C.disjoint ne' ne)]
    exact (fits k v ne).2.2.1
  · simp only [exp_sub]; field_simp; linarith
  · obtain ⟨k, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul pos.ne')
    obtain ⟨hp, good, -⟩ := fits k v ne
    refine ⟨hp, fun m => good (sub m), le_rfl, ?_⟩
    rw [pow_one, ← exp_log (Nat.cast_pos.2 hp.pos)]
    grw [(le_div_iff₀ (exp_pos 1)).2 large]
    simp only [← exp_sub, ← exp_add, exp_le_exp]
    linarith [rep_le fits ne, high k]
  · rw [integral_const_mul, integral_finset_sum _ fun k _ => C.integrable k]
    simp only [totalSize, T.chart.size_eq (C.integrable _)] at total
    calc _ = c * (L / exp far * (exp u + exp u₀)) := by simp only [exp_sub]; field_simp
      _ ≤ c * (1 / 2 * (exp (far + max u u₀) + exp (far + max u u₀))) := by
        gcongr c * (?_ * (exp ?_ + exp ?_))
        · rw [div_le_iff₀ (exp_pos _)]; nlinarith [add_one_le_exp 1]
        all_goals linarith [le_max_left u u₀, le_max_right u u₀]
      _ ≤ _ := by gcongr; linarith

variable [Registers G] {A : Type} [Finite A] [Nonempty A]

theorem exists_fibre {η : Pt K → Point G A} {x₀ : Pt K} {sub : Set K} {B : ℝ}
    (H : StepFibres T bad' z (u₀ - t) (x₀.u - t) (Y ^ 5) L h) (le : bad' ⊆ bad) (points : ∀ w, IsPoint (.std A 0) (z w))
    (hY : 200 ≤ Y) (hL : 1 ≤ L) (ht : 0 ≤ t) (ht' : exp t ≤ Y) (large : L * Y ^ 3 ≤ exp far) (hB : B ≤ Y ^ 2)
    (vol : .ofReal Y⁻¹ ≤ volume {w : Pt K | w.sheet ∈ sub ∧ w.u ∈ Icc 0 1}) (norm : ∀ X, ‖η X‖ ≤ Y - 1)
    (near : ∀ X : Pt K, u₀ + far - 1 ≤ X.u → dist (η X).filt (T.stepEta z (X * .central (-t))) ≤ (Y ^ 5)⁻¹)
    (fits : C.Fits bad g 1 (x₀.u - far)) (high : ∀ k, u₀ + far ≤ (C.rep k).u + x₀.u) (total : exp (far + max x₀.u u₀) ≤ totalSize C.depth)
    (fits' : C'.Fits bad g 1 (x₀.u - far)) (high' : ∀ k, u₀ + far ≤ (C'.rep k).u + x₀.u)
    (total' : exp (far + max x₀.u u₀) ≤ totalSize C'.depth) :
    ∃ (x : Pt K) (h : Point G A), (x₀⁻¹ * x).sheet ∈ sub ∧ x.u ∈ Icc x₀.u (x₀.u + 1) ∧
      (∀ B, (∀ X : Pt K, u₀ + far ≤ X.u → ‖η X‖ ^ 2 ≤ B) → ‖h‖ ^ 2 ≤ B + 1) ∧ (u₀ + far ≤ x₀.u → dist h (η x) ≤ 1) ∧
      C.IsFibre B h (fun v => η (T.frob v * x)) ∧ C'.IsFibre B h fun v => η (T.frob v * x) := by
  have one : 1 ≤ Y := by linarith
  have big : L * 200 ≤ exp far := by grw [← large, ← le_self_pow₀ one three_ne_zero, ← hY]
  have tiny : 200 * Y ^ 4 * (Y ^ 5)⁻¹ ≤ 1 := by field_simp; exact hY
  have small : 200 * Y * (Y ^ 5)⁻¹ ≤ 1 := le_trans (by gcongr; exact le_self_pow₀ one (by norm_num)) tiny
  have pos : 0 < (Y ^ 5)⁻¹ := by positivity
  have few {V : Type} [Fintype V] {C : Probe T V} {c} (c₁ : 1 ≤ c) (c₂ : c ≤ Y ^ 2) (fits : C.Fits bad g 1 (x₀.u - far)) high total :=
    volume_not_agreesOn H le (by linarith) (c := c) (by linarith) (by grw [c₂, ht']; linarith)
      (by nlinarith [exp_one_lt_d9]) fits high total (one_le_exp_iff.1 (by linarith))
  have sq : 1 ≤ Y ^ 2 := one_le_pow₀ one
  have union {s s' : Set (Pt K)} {a b} (h : volume s ≤ a) (h' : volume s' ≤ b) := (measure_union_le s s').trans (add_le_add h h')
  have all := union H.norm (union (union (few le_rfl sq fits high total) (few sq le_rfl fits high total))
    (union (few le_rfl sq fits' high' total') (few sq le_rfl fits' high' total')))
  rw [← measure_preimage_mul_right _ (.central (-t)), ← measure_preimage_mul _ x₀] at all
  obtain ⟨w, ⟨mem, lo, hi⟩, good⟩ := not_subset.1 fun n => (vol.trans ((measure_mono n).trans all)).not_gt (by
    simp (disch := positivity) only [← ENNReal.ofReal_add]
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), ← one_div Y, lt_div_iff₀ (by positivity)]
    linarith)
  have shell : x₀ * w * .central (-t) ∈ strip (x₀.u - t) (x₀.u - t + 1) := by simp [strip]; grind
  simp only [mem_preimage, mem_union, mem_setOf_eq, shell, true_and, not_or, not_not, one_smul, ← mul_assoc (T.frob _) (x₀ * w)] at good
  obtain ⟨limit, ⟨a, b⟩, a', b'⟩ := good
  obtain ⟨p, hp⟩ : ∃ p : Point G A, p.filt = h (x₀ * w * .central (-t)) := ⟨.mk _ (H.isPoint points _), rfl⟩
  rw [← hp] at limit a b a' b'
  obtain ⟨X, hX, bound⟩ : ∃ X : Pt K, u₀ + far ≤ X.u ∧ ‖p‖ ≤ ‖η X‖ + 2 * (Y ^ 5)⁻¹ := by
    obtain ⟨r, limit⟩ := eventually_atTop.1 (eventually_comap.1 limit)
    obtain ⟨X, e⟩ : ∃ X : Pt K, X.u = max (u₀ + far) (r + t) := ⟨.central _, rfl⟩
    have k₁ := abs_le.1 (limit _ (by simp [e]) (X * .central (-t)) rfl)
    have k₂ := abs_le.1 ((abs_dist_sub_le _ _ 0).trans (near X (by linarith [le_max_left (u₀ + far) (r + t)])))
    simp only [show ∀ y : RealFiltration G.Sub, dist y 0 = ‖y‖ from fun _ => rfl, Point.norm_filt] at k₁ k₂
    exact ⟨X, by simp [e], by linarith [k₁.2, k₂.1]⟩
  have small' : 2 * (Y ^ 5)⁻¹ ≤ 1 := by nlinarith
  have fibre {V : Type} [Fintype V] {C : Probe T V} (fits : C.Fits bad g 1 (x₀.u - far)) (high : ∀ k, u₀ + far ≤ (C.rep k).u + x₀.u)
      (total : exp (far + max x₀.u u₀) ≤ totalSize C.depth) a b :=
    isFibre_of_agreesOn C (h := p) (F := fun v => η (T.frob v * (x₀ * w)))
      (F' := fun v => T.stepEta z (T.frob v * (x₀ * w) * .central (-t))) a b pos.le one tiny hB ((exp_pos _).trans_le total)
      (hp ▸ (H.htLE _ shell).mono (by
        grw [← total, exp_add, ← big, show x₀.u - t ≤ max x₀.u u₀ by linarith [le_max_left x₀.u u₀],
          show u₀ - t ≤ max x₀.u u₀ by linarith [le_max_right x₀.u u₀]]
        nlinarith [exp_pos (max x₀.u u₀)]))
      fun k v ne => ⟨near _ (by change _ ≤ log (T.prime v) + (x₀.u + w.u); linarith [rep_le fits ne, high k]),
        (dist_triangle_right _ _ 0).trans (by
          simp only [show ∀ y : RealFiltration G.Sub, dist y 0 = ‖y‖ from fun _ => rfl, Point.norm_filt]
          linarith [norm X, norm (T.frob v * (x₀ * w))])⟩
  refine ⟨x₀ * w, p, by simpa using mem, by simp [lo, hi], fun B hB => ?_, fun far' => ?_, fibre fits high total a b, fibre fits' high' total' a' b'⟩
  · have := pow_le_pow_left₀ (EuclideanCone.norm_nonneg p) bound 2
    nlinarith [hB X hX, norm X]
  · rw [← Point.dist_filt, hp, dist_comm, H.eq_stepEta (by grw [show L ≤ exp far by linarith, ← exp_add, exp_le_exp]; linarith)]
    exact (near _ (by change _ ≤ x₀.u + w.u; linarith)).trans (by linarith)

theorem exists_node {η : Pt K → Point G A} {x₀ : Pt K} {sub : Set K} {B top : ℝ} {j : ℕ}
    (H : StepFibres T bad' z (u₀ - t) (x₀.u - t) (Y ^ 5) L h) (le : bad' ⊆ bad)
    (hY : 200 ≤ Y) (hL : 1 ≤ L) (ht' : exp t ≤ Y) (large : L * Y ^ 1 ≤ exp far) (hB : B ≤ Y)
    (vol : .ofReal Y⁻¹ ≤ volume {w : Pt K | w.sheet ∈ sub ∧ w.u ∈ Icc 0 1}) (norm : ∀ X, ‖η X‖ ≤ Y - 1)
    (near : ∀ X : Pt K, u₀ + far - 1 ≤ X.u → dist (η X).filt (T.stepEta z (X * .central (-t))) ≤ (Y ^ 5)⁻¹)
    (hj : 0 < j) (fits : C.Fits bad g j top) (high : u₀ + far ≤ x₀.u) (low : top + far ≤ x₀.u) (total : exp top ≤ B * totalSize C.depth) :
    ∃ x : Pt K, (x₀⁻¹ * x).sheet ∈ sub ∧ x.u ∈ Icc x₀.u (x₀.u + 1) ∧ ∀ (w : V → Point G A) (e : ℝ),
      (∀ k v, C.fn k v ≠ 0 → dist (w k) (η (T.frob v ^ j * x)) ≤ e) → C.Agree (e + 1) (η x).filt fun k => (w k).filt := by
  have one : 1 ≤ Y := by linarith
  rw [pow_one] at large
  have tiny : 200 * Y ^ 4 * (Y ^ 5)⁻¹ ≤ 1 := by field_simp; exact hY
  have up : Y < Y ^ 5 := lt_self_pow₀ (by linarith) (by norm_num)
  have half : (Y ^ 5)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith)
  have nonneg : 0 ≤ totalSize C.depth := Finset.sum_nonneg fun k m => size_nonneg (C.apart.nonneg k m)
  have shell : L * exp (u₀ - t) ≤ exp (x₀.u - t) := by grw [show L ≤ exp far by nlinarith, ← exp_add, exp_le_exp]; linarith
  have all := H.agrees (δ := fun v => ∑ k, C.fn k v) (j := fun _ => j) (δ₀ := exp top) (Finset.measurable_sum _ fun k _ => C.measurable k)
    (integrable_finset_sum _ fun k _ => C.integrable k) measurable_const (fun v => ⟨Finset.sum_nonneg fun k _ => C.nonneg k v, by
      by_cases! zero : ∀ k, C.fn k v = 0
      · simp [zero, exp_nonneg]
      obtain ⟨k, ne⟩ := zero
      rw [Fintype.sum_eq_single k fun l n => not_not.1 fun ne' => n (C.disjoint ne' ne)]
      exact (fits k v ne).2.2.1⟩)
    (by grw [exp_sub, le_div_iff₀ (exp_pos _), ht', mul_right_comm, large, ← exp_add, exp_le_exp]; linarith)
    (fun v pos => by
      obtain ⟨k, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero pos.ne'
      obtain ⟨hp, good, -⟩ := fits k v ne
      exact ⟨hp, fun m => good (le m), hj, shell.trans (le_mul_of_one_le_left (exp_nonneg _) (one_le_pow₀ (mod_cast hp.pos)))⟩)
    (.inr ⟨shell, by
      simpa only [integral_finset_sum _ fun k _ => C.integrable k, totalSize, T.chart.size_eq (C.integrable _)] using
        total.trans (mul_le_mul_of_nonneg_right (hB.trans up.le) nonneg)⟩)
  rw [← measure_preimage_mul_right _ (.central (-t)), ← measure_preimage_mul _ x₀, ← Finset.sum_fn, H.eq_stepEta shell] at all
  obtain ⟨a, ⟨mem, lo, hi⟩, good⟩ := not_subset.1 fun n => (vol.trans ((measure_mono n).trans all)).not_gt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (inv_strictAnti₀ (by positivity) up))
  have inside : x₀ * a * .central (-t) ∈ strip (x₀.u - t) (x₀.u - t + 1) := by simp [strip]; grind
  simp only [mem_preimage, mem_setOf_eq, inside, true_and, not_not, ← mul_assoc (T.frob _ ^ j) (x₀ * a)] at good
  have close := (near (x₀ * a) (by rw [Pt.mul_u]; linarith)).trans half
  refine ⟨x₀ * a, by simpa using mem, by simp [lo, hi], fun w e bound u hu => ?_⟩
  refine (sum_le_of_agreesOn C.nonneg C.integrable C.disjoint (F := fun v => (η (T.frob v ^ j * (x₀ * a))).filt) good (by positivity) one tiny
    (fun k v _ => ⟨near _ ?_, ?_⟩) (fun k => (hu k).trans one) (a := e + 2⁻¹)
    (Ψ := fun k δ => |pairing δ (u k) (η (x₀ * a)).filt - pairing δ (u k) (w k).filt|) (by simp)
    (fun k _ _ e => by simp only [pairing_add_depth e, add_sub_add_comm, abs_add_le]) fun k v ne δ hδ => ?_).trans
    (mul_le_mul_of_nonneg_right (by linarith) nonneg)
  · have : 0 ≤ (T.frob v ^ j).u := by simp [Sites.frob]; positivity
    rw [Pt.mul_u, Pt.mul_u]; linarith
  · have := dist_triangle_right (η (x₀ * a)).filt (η (T.frob v ^ j * (x₀ * a))).filt 0
    simp only [show ∀ y : RealFiltration G.Sub, dist y 0 = ‖y‖ from fun _ => rfl, Point.norm_filt] at this
    exact (dist_triangle_left _ _ (η (x₀ * a)).filt).trans (by linarith [norm (x₀ * a), norm (T.frob v ^ j * (x₀ * a))])
  · have := size_nonneg hδ
    have p := abs_pairing_sub_le_dist hδ (u k) (η (x₀ * a)).filt (T.stepEta z (x₀ * a * .central (-t)))
    have q := abs_pairing_sub_le_dist hδ (u k) (w k).filt (η (T.frob v ^ j * (x₀ * a))).filt
    grw [hu k, one_mul, close] at p
    grw [hu k, one_mul, Point.dist_filt, bound k v ne, abs_sub_comm] at q
    grw [abs_sub_le _ (pairing δ (u k) (η (T.frob v ^ j * (x₀ * a))).filt), q, abs_sub_le _ (pairing δ (u k) (T.stepEta z (x₀ * a * .central (-t)))), p]
    linarith

end FontaineMazurTheory.Local.Lattice.Scheme
