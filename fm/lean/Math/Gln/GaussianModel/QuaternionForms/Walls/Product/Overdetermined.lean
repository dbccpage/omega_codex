import Gln.GaussianModel.QuaternionForms.Walls.Product.WallFamily

noncomputable section
namespace QuaternionForms.Walls.Product
open Set Filter Topology MeasureTheory Brackets Asymptotics
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {X X' α : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] (H : Set (X → ℝ≥0∞)) [Boxed H]
  [TopologicalSpace X'] [MeasurableSpace X'] [BorelSpace X'] [T2Space X'] (H' : Set (X' → ℝ≥0∞)) [Boxed H'] (π : X → X')

def Fibred (μ : Multiset (X → ℝ) → Measure X) (e : ℕ) : Prop := ∀ x, ∀ K ∈ boxes H x, ∀ K' ∈ boxes H' (π x), ∃ V ∈ 𝓝 x,
  ∀ p : Multiset (X' → ℝ), p.card = e → (∀ f ∈ p, PolyhedralOn H' f K') → ∃ ν : Measure X', IsFiniteMeasure ν ∧
    ∀ c, (∀ f ∈ c, PolyhedralOn H f K) → ∀ N, MeasurableSet N → ν N = 0 → μ (p.map (· ∘ π) + c) (π ⁻¹' N ∩ V) = 0

def Has (φ : X → ℝ) (m : ℕ) (r : Multiset (Form X)) : Prop :=
  ∃ c : Multiset (Form X'), c.card = m ∧ (∀ q ∈ c, ∀ x ∈ tsupport φ, q.SmoothAt H' (π x)) ∧ c.map (.comap π) ≤ r

def IsLeg (φ : X → ℝ) (p : (X' → ℝ) × (X → ℝ)) : Prop := (∀ x ∈ tsupport φ, SmoothAt H' p.1 (π x)) ∧ SmoothOn H p.2 (tsupport φ)

def tilt (s : ℝ) (p : (X' → ℝ) × (X → ℝ)) : Form X := .sq (s • p.1 ∘ π + p.2)

variable {H H' π} {d e m : ℕ} {μ : Multiset (X → ℝ) → Measure X} {I : (X → ℝ) → Multiset (Form X) → ℝ} {K : Set X} {φ f g : X → ℝ}
  {r : Multiset (Form X)} {l u : Multiset ((X' → ℝ) × (X → ℝ))}

theorem forall_add {P : α → Prop} {s t : Multiset α} (a : ∀ x ∈ s, P x) (b : ∀ x ∈ t, P x) : ∀ x ∈ s + t, P x :=
  fun x m => (Multiset.mem_add.1 m).elim (a x) (b x)

section
variable (W : IsWalls H d μ) (t : Inside H K φ) {c : Multiset (X → ℝ)} (k : ∀ f ∈ c, PolyhedralLimitOn H f K)
include W t k

theorem zero_of_near (z : ∀ ε > 0, ∃ g, PolyhedralLimitOn H g K ∧ (∀ x ∈ K, |f x - g x| ≤ ε) ∧ pair μ φ (g ::ₘ c) = 0) : pair μ φ (f ::ₘ c) = 0 := by
  choose g a b z using fun n : ℕ => z (1 / (n + 1)) (by positivity)
  exact tendsto_nhds_unique (tendsto_pair W t k a tendsto_one_div_add_atTop_nhds_zero_nat b) (by simp [z])

theorem zero_of_approx (T : α → X → ℝ) (Q : α → Prop) {m : Multiset α} (C : ∀ a, Q a → PolyhedralLimitOn H (T a) K)
    (n : ∀ a ∈ m, ∀ ε > 0, ∃ b, Q b ∧ ∀ x ∈ K, |T a x - T b x| ≤ ε)
    (z : ∀ p : Multiset α, p.card = m.card → (∀ b ∈ p, Q b) → pair μ φ (p.map T + c) = 0) : pair μ φ (m.map T + c) = 0 := by
  induction m using Multiset.induction generalizing c with
  | empty => exact z 0 rfl (by simp)
  | cons a m ih =>
    rw [Multiset.forall_mem_cons] at n
    rw [Multiset.map_cons, Multiset.cons_add]
    refine zero_of_near W t (forall_add (Multiset.forall_mem_map_iff.2 fun a i => .of_approx fun ε p => ?_) k) fun ε p => ?_
    · obtain ⟨b, q, l⟩ := n.2 a i ε p
      exact ⟨_, C b q, l⟩
    obtain ⟨b, q, l⟩ := n.1 ε p
    refine ⟨_, C b q, l, ?_⟩
    simpa using ih (Multiset.forall_mem_cons.2 ⟨C b q, k⟩) n.2 fun p e a => by
      simpa using z (b ::ₘ p) (by simpa) (Multiset.forall_mem_cons.2 ⟨q, a⟩)

end

theorem exists_level (ν : Measure X) [IsFiniteMeasure ν] (k : IsCompact K) (c : ContinuousOn f K) (s : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∃ r, ν (K ∩ f ⁻¹' {r}) = 0 ∧ |s - r| < ε := by
  have := Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν) (As := fun r => K ∩ f ⁻¹' {r})
    (fun r => (c.preimage_isClosed_of_isClosed k.isClosed isClosed_singleton).measurableSet)
    fun a b n => disjoint_left.2 fun x i j => n (i.2.symm.trans j.2)
  simpa [Real.dist_eq] using (this.dense_compl ℝ).exists_dist_lt s p

theorem Fibred.local (F : Fibred H H' π μ e) (W : IsWalls H d μ) (P : Pulls π H H') {x K'} (b : K ∈ boxes H x) (b' : K' ∈ boxes H' (π x))
    (k : IsCompact K') (s : K ⊆ π ⁻¹' K') : ∃ V ∈ 𝓝 x, ∀ φ h (p : Multiset (X' → ℝ)) c, Inside H K φ → tsupport φ ⊆ V → AffineOn H' h K' →
      e ≤ p.card → (∀ f ∈ p, PolyhedralLimitOn H' f K') → (∀ f ∈ c, PolyhedralLimitOn H f K) → pair μ φ ((fun x => -h (π x) ^ 2 / 2) ::ₘ (p.map (· ∘ π) + c)) = 0 := by
  obtain ⟨V, v, F⟩ := F x K b K' b'
  refine ⟨V, v, fun φ h p c t v a n C D => ?_⟩
  have pull {p : Multiset (X' → ℝ)} (C : ∀ f ∈ p, PolyhedralLimitOn H' f K') : ∀ f ∈ p.map (· ∘ π), PolyhedralLimitOn H f K :=
    Multiset.forall_mem_map_iff.2 fun f m => (P.concOn (C f m)).mono s
  wlog n' : p.card = e generalizing p c
  · obtain ⟨q, i⟩ := Multiset.card_pos_iff_exists_mem.1 (Multiset.card_powersetCard e p ▸ Nat.choose_pos n)
    obtain ⟨l, m⟩ := Multiset.mem_powersetCard.1 i
    obtain ⟨r, rfl⟩ := Multiset.le_iff_exists_add.1 l
    rw [Multiset.map_add, add_assoc]
    exact this _ _ m.ge (fun f m => C f (by simp [m])) (forall_add (pull fun f m => C f (by simp [m])) D) m
  refine (pair_sq W t (forall_add (pull C) D) ((P.affineOn a).mono s)).trans (integral_eq_zero_of_ae (.of_forall fun r => ?_))
  have w := concOn_wall ((P.affineOn a).mono s) r
  simp only [Pi.zero_apply, ← Multiset.add_cons]
  refine zero_of_approx W t (Multiset.forall_mem_cons.2 ⟨w, D⟩) _ (PolyhedralOn H' · K') (fun f q => (P.concOn q.concOn).mono s)
    (fun f m ε l => (C f m ε l).imp fun g q => ⟨q.1, fun x m => q.2 _ (s m)⟩) fun p n C => ?_
  have C' := pull fun f m => (C f m).concOn
  rw [Multiset.add_cons, add_comm, ← Multiset.add_cons, ← c.map_id]
  refine zero_of_approx W t (Multiset.forall_mem_cons.2 ⟨w, C'⟩) id (PolyhedralOn H · K) (fun f q => q.concOn) D fun c _ D => ?_
  rw [c.map_id, Multiset.add_cons, add_comm]
  refine zero_of_near W t (forall_add C' fun f m => (D f m).concOn) fun ε l => ?_
  obtain ⟨ν, _, F⟩ := F p (n.trans n') C
  obtain ⟨g, m, near⟩ := a _ (half_pos l)
  have con := Elem.continuousOn_linear m
  obtain ⟨r', z, close⟩ := exists_level ν k con r (half_pos l)
  have lin := Elem.linearOn_mono s (P.linearOn m)
  have poly {f} (m : f ∈ linearOn H K) : PolyhedralOn H f K := ⟨0, fun _ => f, fun _ => m, by simp⟩
  refine ⟨_, concOn_wall (affineOn_linear lin) r', fun x m => (abs_min_sub_min_le_max ..).trans
    (max_le ((near _ (s m)).trans (by linarith)) (by linarith)), integral_eq_zero_of_ae ?_⟩
  have := F (_ ::ₘ c) (Multiset.forall_mem_cons.2 ⟨Elem.polyhedralOn_min (poly lin) (poly (Submodule.smul_mem _ r' Elem.one_mem_linearOn)), D⟩) _
    (con.preimage_isClosed_of_isClosed k.isClosed isClosed_singleton).measurableSet z
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Multiset.add_cons] at this
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 this, ae_wall W (affineOn_linear lin) r' (p.map (· ∘ π) + c)] with x i j
  exact image_eq_zero_of_notMem_tsupport fun m => i ⟨⟨s (mem_of_mem_boxes (t.box m)), j (t.box m)⟩, v m⟩

theorem zero_of_squares (C : IsCurrent H I) (P : Pulls π H H') {c : Multiset (Form X')} {l} (t : Tests H φ (c.map (.comap π) + l + r))
    (a : ∀ q ∈ c, ∀ x ∈ tsupport φ, q.SmoothAt H' (π x))
    (k : ∀ ψ (h : Multiset (X' → ℝ)) g, TestOn (tsupport φ) ψ → h.card = c.card → (∀ f ∈ h, ∀ x ∈ tsupport ψ, AffineAt H' f (π x)) →
      (∀ f ∈ h.map (· ∘ π) + g, ∀ x ∈ tsupport ψ, AffineAt H f x) → I ψ (l + (h.map (· ∘ π) + g).map .sq) = 0) :
    I φ (c.map (.comap π) + l + r) = 0 := by
  refine (eq_of_squares C (C.const_mul 0) t fun ψ g u _ G => ?_).trans (zero_mul _)
  have K := u.1.compact.isCompact.image P.continuous
  have i := testOn_indicator K
  have e : ψ * (π '' tsupport ψ).indicator 1 ∘ π = ψ :=
    (Elem.mul_eq_mul (g := 1) fun x m => indicator_of_mem (mem_image_of_mem π m) _).trans (mul_one ψ)
  have D := C.map P (tests_add_iff.2 ⟨u.tests_of_testOn_tsupport (tests_add_iff.1 (tests_add_iff.1 t).1).2, tests_map_sq_of_affineAt u.1 G⟩)
  have := eq_of_squares D (D.const_mul 0) (e := 0) (c := c) ⟨i.1, fun q m y n => by
    obtain ⟨x, j, rfl⟩ := i.2 n; exact a q (by simpa using m) x (u.2 j)⟩ fun χ h v n A => by
      obtain ⟨b, B⟩ := v.1.bounded
      have s := tsupport_mul_subset_left (f := ψ) (g := χ ∘ π)
      have A' (f m x) (i : x ∈ tsupport (ψ * χ ∘ π)) := A f m (π x) (tsupport_comp_subset_preimage χ P.continuous (tsupport_mul_subset_right i))
      simpa [add_left_comm, Function.comp_def] using k (ψ * χ ∘ π) h g ⟨u.1.mul_bounded (v.1.measurable.comp P.continuous.measurable) fun _ _ => B _, s.trans u.2⟩ n A'
        (forall_add (Multiset.forall_mem_map_iff.2 fun f m x i => P.affineAt (A' f m x i)) fun f m x i => G f m x (s i))
  simpa only [e, zero_add, zero_mul, add_assoc] using this

theorem Fibred.claim (F : Fibred H H' π μ e) (W : IsWalls H d μ) (P : Pulls π H H') (B : IsBrackets H d μ I) (t : Tests H φ r)
    (h : Has H' π φ m r) (n : e < m) : I φ r = 0 := by
  have := Boxed.locallyCompact H
  obtain ⟨c, rfl, a, l⟩ := h
  obtain ⟨r, rfl⟩ := Multiset.le_iff_exists_add.1 l
  rw [← add_zero (c.map _)] at t ⊢
  refine zero_of_squares B.1 P t a fun ψ h g u N A G => ?_
  rw [zero_add]
  refine (B.measure _).ext .zero isRegion_smoothForms.isOpen u.1 (fun x i q m => (tests_map_sq_of_affineAt u.1 G).smooth q m x i) fun x i => ?_
  obtain ⟨K', b', k', A⟩ := exists_compact (h.finite_toSet.eventually_all.2 fun f m => affineAt_iff.1 (A f m x i))
  obtain ⟨K, b, k, s, G⟩ := exists_compact ((eventually_smallSets_subset.2 (mem_map.1 (P.tendsto x b'))).and
    ((Multiset.finite_toSet _).eventually_all.2 fun f m => affineAt_iff.1 (G f m x i)))
  obtain ⟨V, v, F⟩ := F.local W P b b' k' s
  refine ⟨V ∩ inner H K, inter_mem v (boxes_nhds b), fun χ c K _ v => ?_⟩
  rw [B.eq_sq (.of_continuous c K) fun f m x i => ⟨_, (v i).2, G f m⟩]
  obtain ⟨f, m⟩ := Multiset.card_pos_iff_exists_mem.1 (show 0 < h.card by lia)
  obtain ⟨h, rfl⟩ := Multiset.exists_cons_of_mem m
  simpa [pair, Function.comp_def] using F χ f (h.map fun f x => -f x ^ 2 / 2) (g.map fun f x => -f x ^ 2 / 2) ⟨k, c, fun _ i => (v i).2⟩
    (fun _ i => (v i).1) (A f m) (by simp at N ⊢; lia) (Multiset.forall_mem_map_iff.2 fun f m => concOn_sq k' (A f (by simp [m])))
    (Multiset.forall_mem_map_iff.2 fun f m => concOn_sq (h := f) k (G f (by simp [m])))

theorem sq_add (C : IsCurrent H I) (t : Tests H φ r) (a : SmoothOn H f (tsupport φ)) (b : SmoothOn H g (tsupport φ)) (s : ℝ) :
    I φ (.sq (s • f + g) ::ₘ r) = s ^ 2 * I φ (.sq f ::ₘ r) + 2 * s * I φ (.mul f g ::ₘ r) + I φ (.sq g ::ₘ r) := by
  have c : SmoothOn H (s • f) (tsupport φ) := fun x m => smoothAt_const.mul (a x m)
  have d : SmoothOn H (s • f + g) (tsupport φ) := fun x m => (c x m).add (b x m)
  rw [C.mul_add t c b d, C.mul_smul t a d, C.mul_comm (testCondition_mul t a d), C.mul_comm (testCondition_mul t b d), C.mul_add t c b a, C.mul_add t c b b,
    C.mul_smul t a a, C.mul_smul t a b, C.mul_comm (testCondition_mul t b a)]
  ring

theorem IsLeg.smooth {p} (a : IsLeg H H' π φ p) (P : Pulls π H H') (s : ℝ) : SmoothOn H (s • p.1 ∘ π + p.2) (tsupport φ) :=
  fun x m => (smoothAt_const.mul (P.smoothAt (a.1 x m))).add (a.2 x m)

theorem isCut_tilt (P : Pulls π H H') (a : ∀ p ∈ u, IsLeg H H' π φ p) (c : IsCut H r (tsupport φ)) (s) : IsCut H (u.map (tilt π s) + r) (tsupport φ) :=
  forall_add (Multiset.forall_mem_map_iff.2 fun p m x i => ⟨rfl, (a p m).smooth P s x i⟩) c

variable (F : Fibred H H' π μ e) (W : IsWalls H d μ) (P : Pulls π H H') (B : IsBrackets H d μ I)
include F W P B

theorem Fibred.degree (t : IsTest φ) (p : 0 ≤ φ) (a : ∀ p ∈ u, IsLeg H H' π φ p) (c : IsCut H r (tsupport φ)) (h : Has H' π φ m r) :
    (fun s => s ^ (2 * m) * I φ (u.map (tilt π s) + r)) =O[atTop] fun s => s ^ (2 * e) := by
  induction u using Multiset.induction generalizing r m with
  | empty =>
    obtain n | n := lt_or_ge e m
    · simpa [F.claim W P B (tests_of_isCut t c) h n] using isBigO_zero ..
    · refine .of_bound ‖I φ r‖ ((eventually_ge_atTop 1).mono fun s l => ?_)
      rw [Multiset.map_zero, zero_add, norm_mul, mul_comm, norm_pow, norm_pow]
      gcongr
      exact l.trans (le_abs_self s)
  | cons q u ih =>
    obtain ⟨b, a⟩ := Multiset.forall_mem_cons.1 a
    obtain ⟨k, n, S, l⟩ := h
    have f : SmoothOn H (q.1 ∘ π) (tsupport φ) := fun x m => P.smoothAt (b.1 x m)
    refine .trans (.of_bound 2 ((eventually_ge_atTop 0).mono fun s o => ?_)) <| (ih (m := m + 1) a (isCut_cons f c)
      ⟨.sq q.1 ::ₘ k, by simpa, Multiset.forall_mem_cons.2 ⟨fun x m => ⟨b.1 x m, b.1 x m⟩, S⟩, by simpa⟩).add
        (ih a (isCut_cons b.2 c) ⟨k, n, S, l.trans (Multiset.le_cons_self ..)⟩)
    have c := isCut_tilt P a c s
    have N {f} (a : SmoothOn H f (tsupport φ)) := B.nonneg t p (isCut_cons a c)
    have E := sq_add B.1 (tests_of_isCut t c) f b.2
    have := N (b.smooth P (-s))
    simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons]
    rw [mul_add 2, pow_add, mul_assoc, ← mul_add, norm_mul, norm_mul, mul_left_comm 2, tilt, Real.norm_of_nonneg (N (b.smooth P s))]
    gcongr
    grw [← Real.le_norm_self]
    rw [E] at this
    rw [E, mul_one]
    linarith

theorem Fibred.polarise (t : IsTest φ) (p : 0 ≤ φ) (a : ∀ p ∈ u, IsLeg H H' π φ p) (b : ∀ p ∈ l, IsLeg H H' π φ p) (c : IsCut H r (tsupport φ))
    (h : Has H' π φ m r) : (fun s => s ^ (2 * m + l.card) * I φ (l.map (fun p => .mul (p.1 ∘ π) p.2) + (u.map (tilt π s) + r))) =O[atTop]
      fun s => s ^ (2 * e) := by
  induction l using Multiset.induction generalizing u with
  | empty => simpa using F.degree W P B t p a c h
  | cons q l ih =>
    obtain ⟨k, b⟩ := Multiset.forall_mem_cons.1 b
    refine (((ih (Multiset.forall_mem_cons.2 ⟨k, a⟩) b).sub (ih (u := (-q.1, q.2) ::ₘ u)
      (Multiset.forall_mem_cons.2 ⟨⟨fun x m => (k.1 x m).neg, k.2⟩, a⟩) b)).const_mul_left 4⁻¹).congr_left fun s => ?_
    have T : Tests H φ (l.map fun p => .mul (p.1 ∘ π) p.2) :=
      ⟨t, Multiset.forall_mem_map_iff.2 fun p m x i => ⟨P.smoothAt ((b p m).1 x i), (b p m).2 x i⟩⟩
    have E := sq_add B.1 (tests_add_iff.2 ⟨T, tests_of_isCut t (isCut_tilt P a c s)⟩) (fun x m => P.smoothAt (k.1 x m)) k.2
    simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons, Multiset.card_cons]
    rw [show tilt π s (-q.1, q.2) = tilt π (-s) q from congrArg Form.sq (by ext; simp), tilt, tilt, E, E]
    ring

theorem Fibred.legs {c : Multiset (Form X')} (t : Tests H φ r) (s : c.map (.comap π) + l.map (fun p => .mul (p.1 ∘ π) p.2) ≤ r)
    (a : ∀ q ∈ c, ∀ x ∈ tsupport φ, q.SmoothAt H' (π x)) (b : ∀ p ∈ l, ∀ x ∈ tsupport φ, SmoothAt H' p.1 (π x))
    (n : 2 * e < 2 * c.card + l.card) : I φ r = 0 := by
  obtain ⟨r, rfl⟩ := Multiset.le_iff_exists_add.1 s
  refine zero_of_squares B.1 P t a fun ψ h g u N A G => ?_
  have T := u.tests_of_testOn_tsupport (tests_add_iff.1 (tests_add_iff.1 t).1).2
  refine eq_of_nonneg (isMeasureOn_of_tests B.1 (tests_add_iff.2 ⟨T, tests_map_sq_of_affineAt u.1 G⟩)) .zero (testOn_self u.1) fun χ v p => by_contra fun z => ?_
  have := F.polarise W P B (u := 0) (l := l) (r := (h.map (· ∘ π) + g).map .sq) (m := c.card) v.1 p (by simp)
    (fun p m => ⟨fun x i => b p m x (u.2 (v.2 i)), fun x i => (T.smooth _ (Multiset.mem_map_of_mem _ m) x (v.2 i)).2⟩)
    (Multiset.forall_mem_map_iff.2 fun f m x i => ⟨rfl, (G f m x (v.2 i)).smoothAt⟩)
    ⟨h.map .sq, by simpa, Multiset.forall_mem_map_iff.2 fun f m x i => and_self_iff.2 (A f m x (v.2 i)).smoothAt, by simp [Function.comp_def]⟩
  simp only [Multiset.map_zero, zero_add, mul_comm _ (I _ _), isBigO_const_mul_left_iff z] at this
  exact (isLittleO_pow_pow_atTop_of_lt n).not_isBigO ((eventually_ne_atTop (0 : ℝ)).mono fun _ => pow_ne_zero _).frequently this

end QuaternionForms.Walls.Product
