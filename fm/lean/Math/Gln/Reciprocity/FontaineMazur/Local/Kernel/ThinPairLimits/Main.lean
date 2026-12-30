import Gln.Reciprocity.FontaineMazur.Local.Kernel.ThinPairLimits.Jets

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.Kernel.Value

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {G : Ground Λ} {V : Places P law} {Q Q' : Form K} {C a ε : ℝ} {L D f f₀ g : Pt K → ℝ} {x : Pt K}
  {q q' : Λ} {A A' B : G.Sub}

theorem contact_le_of_near (n : Near A B q ε) {δ : Λ} (hδ : 0 ≤ δ) : contact δ A B ≤ (size q + ε) * relVal A B := by
  linarith [(abs_le.1 (n δ hδ)).2, mul_le_mul_of_nonneg_left (size_mono (inf_le_right : δ ⊓ q ≤ q)) (relVal_nonneg A B)]

theorem near_add (n : Near A B q ε) (n' : Near A' (A ⊓ B) q' ε) (h0 : 0 ≤ q) (h0' : 0 ≤ q') (le : A' ≤ A)
    (e : relVal A' B = relVal A B) : Near A' B (q' + q) (4 * ε) := fun δ hδ => by
  have e' : relVal A' (A ⊓ B) = relVal A B := by rw [inf_comm, relVal_inf_eq_of_le le, e]
  have up : 0 ≤ δ ⊔ (q' + q) := le_sup_of_le_left hδ
  have c := (contact_le_add_inf up le B).trans (add_le_add (contact_le_of_near n up) (contact_le_of_near n' up))
  have l := (lengthMod_add_le h0' h0 le B).trans (add_le_add (n'.lengthMod_le h0') (n.lengthMod_le h0))
  have m := lengthMod_modular δ (q' + q) A' B
  have a := lengthMod_mono (inf_le_right : δ ⊓ (q' + q) ≤ _) (le_refl A') (le_refl B)
  have b := lengthMod_nonneg (δ ⊓ (q' + q)) A' B
  simp only [lengthMod_eq, eq_sub_of_add_eq (size_sup_add_size_inf δ (q' + q)), size_add, e, e'] at c l m a b ⊢
  exact abs_le.2 ⟨by linarith [contact_mono (le_inf hδ (add_nonneg h0' h0)) inf_le_left A' B], by linarith⟩

variable (G V Q) in
structure IsValue (f : Pt K → ℝ) (q : Λ) : Prop where
  nonneg : 0 ≤ q
  near : ∀ ε > 0, ∀ᶠ j in jets G V Q, Near (j.S f) (j.S j.ξ) q ε

variable (G V Q) in
def value (f : Pt K → ℝ) : Λ := Classical.epsilon (IsValue G V Q f)

structure Approx (f χ : Pt K → ℝ) (F : ℝ → Pt K → ℝ) : Prop where
  off : Off χ
  test : IsTest χ
  each : ∀ t > 0, IsTestDivisor (F t) ∧ F t ≤ f ∧ f ≤ F t + t • χ

theorem exists_approx (hf : Off f) : ∃ χ F, Approx f χ F := by
  obtain ⟨χ, hχ, -, one, supp⟩ := exists_plateau hf.hasCompactSupport.isCompact (isOpen_compl_singleton (x := 1))
    (subset_compl_singleton_iff.2 hf.2)
  choose! F test le near _ using fun (t : ℝ) (pos : 0 < t) => hf.1.exists_test_below pos
  refine ⟨χ, F, ⟨hχ.isBump, fun mem => supp mem rfl⟩, hχ.toIsTest, fun t pos => ⟨test t pos, le t pos, fun y => ?_⟩⟩
  by_cases z : f y = 0
  · exact z.le.trans (((test t pos).add (hχ.smul pos.le)).nonneg y)
  · simpa [one y (subset_tsupport _ z)] using near t pos y

theorem Approx.near {χ F} (H : Approx f χ F) (hf : Off f) (pos : 0 < ε) : ∀ᶠ t in 𝓝[>] 0, Off (F t) ∧ IsTest (F t) ∧
    ∀ᶠ j in jets G V Q, ∀ {q : Λ} {e}, Near (j.S (F t)) (j.S j.ξ) q e → Near (j.S f) (j.S j.ξ) q (e + ε) := by
  filter_upwards [eventually_mul_lt (Q χ 1) pos, self_mem_nhdsWithin] with t lt t0
  obtain ⟨test, le, ge⟩ := H.each t t0
  exact ⟨off_of_le hf test.isBump le, test.toIsTest,
    jets_squeeze hf test (off_smul H.off (le_of_lt t0)) (H.test.smul t) le ge (by rwa [Q.map_smul H.test])⟩

variable (h : G.HasCurve V Q)
include h

theorem dist_le (hf : Off f) {ε'} (h0 : 0 ≤ q) (h0' : 0 ≤ q') (n : ∀ᶠ j in jets G V Q, Near (j.S f) (j.S j.ξ) q ε)
    (n' : ∀ᶠ j in jets G V Q, Near (j.S f) (j.S j.ξ) q' ε') : dist q q' ≤ 2 * (ε + ε') := by
  have := neBot_jets h
  obtain ⟨j, e, n, n'⟩ := ((jets_relVal hf).and (n.and n')).exists
  exact n.dist_le n' (e ▸ j.dim_pos) h0 h0'

theorem value_eq (hf : Off f) (v : IsValue G V Q f q) : value G V Q f = q := by
  have w : IsValue G V Q f (value G V Q f) := Classical.epsilon_spec ⟨q, v⟩
  exact eq_of_forall_dist_le fun ε pos => (dist_le h hf w.1 v.1 (w.2 (ε / 4) (by positivity)) (v.2 (ε / 4) (by positivity))).trans (by linarith)

theorem isValue_of_forall (hf : Off f) (H : ∀ ε > 0, ∃ q : Λ, 0 ≤ q ∧ ∀ᶠ j in jets G V Q, Near (j.S f) (j.S j.ξ) q ε) :
    IsValue G V Q f (value G V Q f) := by
  obtain ⟨e, anti, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose q h0 near using fun n => H (e n) (pos n)
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_tendsto_0' (s := q) (fun n => 4 * e n)
    (fun n m le => by linarith [dist_le h hf (h0 n) (h0 m) (near n) (near m), anti.antitone le]) (by simpa using lim.const_mul 4)
  refine Classical.epsilon_spec ⟨r, ge_of_tendsto' hr h0, fun ε hε => ?_⟩
  obtain ⟨n, a, b⟩ := ((lim.eventually (gt_mem_nhds (half_pos hε))).and (Metric.tendsto_nhds.1 hr _ (half_pos hε))).exists
  exact (near n).mono fun j n => (n.move b.le).mono (by linarith)

variable [G.SplitPlaces]

theorem isValue_of_test (hf : Off f) (tf : IsTest f) : IsValue G V Q f (value G V Q f) := by
  have := neBot_jets h
  refine isValue_of_forall h hf fun ε pos => ?_
  obtain ⟨C, tame, one⟩ := ((eventually_tame h ⟨tf, hf.nonneg⟩).and (eventually_ge_atTop 1)).exists
  obtain ⟨d₀, H⟩ := exists_close h C
  obtain ⟨g, hg, -, -, H⟩ := H tame hf.2 (ε / 18) (by positivity)
  obtain ⟨j', H, e'⟩ := (H.and (jets_relVal (off_add (off_reflect (off_right hf.1 hf.2)) hg))).exists
  have close := H.eventually one (.zero tame.zero_le)
  simp only [zero_add] at close
  obtain ⟨j, c, e⟩ := (close.and (jets_relVal hf)).exists
  obtain ⟨q, h0, n⟩ := c.exists_near (by positivity) (e ▸ j.dim_pos) (e' ▸ j'.dim_pos)
  exact ⟨q, h0, close.mono fun j c => (c.near (e' ▸ j'.dim_pos) n).mono (by linarith)⟩

theorem isValue (hf : Off f) : IsValue G V Q f (value G V Q f) := by
  refine isValue_of_forall h hf fun ε pos => ?_
  obtain ⟨χ, F, H⟩ := exists_approx hf
  obtain ⟨t, off, test, H⟩ := (H.near (G := G) (V := V) (Q := Q) hf (half_pos pos)).exists
  have v := isValue_of_test h off test
  exact ⟨_, v.1, by filter_upwards [H, v.2 _ (half_pos pos)] with j H n using (H n).mono (by linarith)⟩

theorem tendsto_value {χ F} (H : Approx f χ F) (hf : Off f) : Tendsto (fun t => value G V Q (F t)) (𝓝[>] 0) (𝓝 (value G V Q f)) := by
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  have pos' : 0 < ε / 7 := by positivity
  filter_upwards [H.near (G := G) (V := V) (Q := Q) hf pos'] with t ⟨off, _, H⟩
  have v := isValue h off
  have w := isValue h hf
  linarith [dist_le h hf v.1 w.1 ((H.and (v.2 _ pos')).mono fun j H => H.1 H.2) (w.2 _ pos')]

theorem exists_near (C : ℝ) : ∃ d₀, ∀ {D x}, Tame Q C D → x ∉ tsupport D → ∀ ε > 0,
    ThinPairs V Q C d₀ D x fun A B : G.Sub => Near A B (value G V Q (reflect (right x D))) ε := by
  have := neBot_jets h
  refine (exists_close h C).imp fun d₀ H D x hD hx ε pos => ?_
  have pos' : 0 < ε / 5 := by positivity
  obtain ⟨g, hg, tg, small, H⟩ := H hD hx _ pos'
  have off := off_reflect (off_right hD.isBump hx)
  obtain ⟨j, H, e, n, sq⟩ := (H.and ((jets_relVal (off_add off hg)).and (((isValue h off).2 _ pos').and
    (jets_squeeze (off_add off hg) (hD.1.right x).reflect hg tg (le_add_of_nonneg_right hg.nonneg) le_rfl small)))).exists
  exact H.mono fun A B c => (c.near (e ▸ j.dim_pos) (sq n)).mono (by linarith)

theorem near_twisted (hL : IsTestDivisor L) (hf : Off f) (tf : IsTest f) (pos : 0 < ε) :
    ∀ᶠ j in jets G V Q, Near (j.S (L + f)) (j.S (L + j.ξ)) (value G V Q (reflect f)) ε := by
  obtain ⟨C, tame, tL, one⟩ := ((eventually_tame h ⟨tf, hf.nonneg⟩).and ((eventually_tame h hL).and (eventually_ge_atTop 1))).exists
  obtain ⟨d₀, H⟩ := exists_near h C
  simpa only [right_one] using (H tame hf.2 ε pos).eventually one tL

theorem value_reflect (hf : Off f) : value G V Q (reflect f) = value G V Q f := by
  obtain ⟨χ, F, H⟩ := exists_approx hf
  have H' : Approx (reflect f) (reflect χ) fun t => reflect (F t) := ⟨off_reflect H.off, H.test.reflect, fun t pos =>
    have ⟨a, b, c⟩ := H.each t pos
    ⟨a.reflect, reflect_mono b, by simpa only [reflect_add, reflect_smul] using reflect_mono c⟩⟩
  refine tendsto_nhds_unique (tendsto_value h H' (off_reflect hf)) ((tendsto_value h H hf).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t t0
  obtain ⟨test, le, -⟩ := H.each t t0
  have off := off_of_le hf test.isBump le
  exact value_eq h off ⟨(isValue h (off_reflect off)).1, fun ε pos => by
    simpa only [zero_add] using near_twisted h .zero off test.toIsTest pos⟩

theorem value_add_of_test (hf : Off f) (hg : Off g) (tf : IsTest f) (tg : IsTest g) :
    value G V Q (f + g) = value G V Q f + value G V Q g := by
  have v := isValue h hf
  have w := isValue h hg
  refine (value_eq h (off_add hf hg) ⟨add_nonneg w.1 v.1, fun ε pos => ?_⟩).trans (add_comm ..)
  have pos' : 0 < ε / 4 := by positivity
  filter_upwards [v.2 _ pos', near_twisted h ⟨tf, hf.nonneg⟩ hg tg pos', jets_inf hf, jets_relVal hf, jets_relVal (off_add hf hg)]
    with j n n' inf e e'
  rw [inf, value_reflect h hg] at n'
  exact (near_add n n' v.1 w.1 (j.curve.add_le_left hf.isDivisor hg.isDivisor) (e'.trans e.symm)).mono (by linarith)

theorem value_add (hf : Off f) (hg : Off g) : value G V Q (f + g) = value G V Q f + value G V Q g := by
  obtain ⟨χ, F, H⟩ := exists_approx hf
  obtain ⟨χ', F', H'⟩ := exists_approx hg
  have both : Approx (f + g) (χ + χ') fun t => F t + F' t := ⟨off_add H.off H'.off, H.test.add H'.test, fun t pos =>
    have ⟨a, b, c⟩ := H.each t pos
    have ⟨a', b', c'⟩ := H'.each t pos
    ⟨a.add a', add_le_add b b', (add_le_add c c').trans_eq (by module)⟩⟩
  refine tendsto_nhds_unique ((tendsto_value h both (off_add hf hg)).congr' ?_) ((tendsto_value h H hf).add (tendsto_value h H' hg))
  filter_upwards [self_mem_nhdsWithin] with t t0
  obtain ⟨a, b, -⟩ := H.each t t0
  obtain ⟨a', b', -⟩ := H'.each t t0
  exact value_add_of_test h (off_of_le hf a.isBump b) (off_of_le hg a'.isBump b') a.toIsTest a'.toIsTest

theorem value_smul (hf : Off f) (ha : 0 ≤ a) : value G V Q (a • f) = a • value G V Q f := by
  set φ := fun a : ℝ => value G V Q (a • f) - a • value G V Q f with hφ
  have sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) := add_smul a b f ▸ value_add h (off_smul hf ha) (off_smul hf hb)
  have add {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) : φ (a + b) = φ a + φ b := by simp only [hφ, sum ha hb]; module
  have mul {a} (ha : 0 ≤ a) (n : ℕ) : φ (n * a) = (n : ℝ) • φ a := by
    induction n with
    | zero => simpa using add le_rfl le_rfl
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, add (by positivity) ha, ih, add_smul, one_smul]
  have unit {a} (ha : 0 ≤ a) (le : a ≤ 1) : ‖φ a‖ ≤ 2 * size (value G V Q f) := by
    have e := congrArg size (sum ha (sub_nonneg.2 le))
    rw [add_sub_cancel, one_smul, size_add] at e
    refine (norm_sub_le ..).trans ?_
    rw [norm_eq_size (isValue h (off_smul hf ha)).1, norm_eq_size (smul_nonneg ha (isValue h hf).1), size_smul]
    nlinarith [size_nonneg (isValue h (off_smul hf (sub_nonneg.2 le))).1, size_nonneg (isValue h hf).1]
  have bound {a} (ha : 0 ≤ a) : ‖φ a‖ ≤ 2 * size (value G V Q f) := by
    have fr : 0 ≤ a - ⌊a⌋₊ * 1 := by linarith [Nat.floor_le ha]
    rw [← sub_add_cancel a (⌊a⌋₊ * 1), add fr (by positivity), mul zero_le_one, show φ 1 = 0 by simp [hφ], smul_zero, add_zero]
    exact unit fr (by linarith [Nat.lt_floor_add_one a])
  by_contra ne
  obtain ⟨n, hn⟩ := exists_lt_nsmul (norm_pos_iff.2 (sub_ne_zero.2 ne : φ a ≠ 0)) (2 * size (value G V Q f))
  have := bound (a := n * a) (by positivity)
  rw [mul ha, norm_smul, Real.norm_natCast, ← nsmul_eq_mul] at this
  exact this.not_gt hn

theorem size_value_le (hf : Off f) (tf : IsTest f) : size (value G V Q f) ≤ Q f 1 := by
  have := neBot_jets h
  have v := isValue h hf
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨j, n, e, fin, small⟩ := ((v.2 _ (half_pos pos)).and ((jets_relVal hf).and ((jets_finDeg ⟨tf, hf.nonneg⟩).and
    (jets_gap hf tf (lt_add_of_pos_right _ (half_pos pos)))))).exists
  have l := n.lengthMod_le v.1
  rw [lengthMod_eq, e] at l
  exact le_of_mul_le_mul_right (by linarith [contact_le_gap fin.1 fin.2 v.1]) j.dim_pos

theorem isKernel_value : IsKernel G V Q (value G V Q) where
  split := ‹_›
  hasCurve := h
  nonneg hf := (isValue h hf).1
  map_add := value_add h
  map_smul := value_smul h
  map_reflect := value_reflect h
  size_le := size_value_le h
  thin C := by
    obtain ⟨d₀, H⟩ := exists_near h C
    filter_upwards [eventually_ge_atTop d₀, eventually_gt_atTop (2 * (C + C + C) * (C + C + C))] with d le large S c D x hD hx ε pos
    obtain ⟨θ, H, apart, θ0⟩ := ((H hD hx ε pos d S le c).and ((eventually_apart hx).and eventually_mem_nhdsWithin)).exists
    refine ⟨θ, θ0, fun {L ξ} hL hξ thin δ hδ => ?_⟩
    rw [← pair_relVal c hL.isDivisor hD.isDivisor hξ.isDivisor (apart ξ thin) (((hL.add hD).add hξ).admissible large),
      ← value_reflect h (off_right hD.isBump hx), mul_assoc, ← mul_sub, abs_mul, abs_of_pos c.pos, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (H L ξ hL hξ thin δ hδ) c.pos.le

end FontaineMazurTheory.Local.Kernel.Value
