import Gln.GaussianModel.Foundations.Motives.Averages.Properties
import Gln.GaussianModel.Foundations.Sheaves.Slopes.Product

noncomputable section
namespace GaussianFoundations.Motives.Averages
open GaussianFoundations.Flag Sheaf MeasureTheory Set Places Filter Topology RampLaws
open Integers (PrimePlace placesOver)
open scoped Pointwise
variable {L : Lin} [World L] [Sheaves L] {X : L.Sub Unit} {β : Type*}

theorem height_finsetInf {I : Finset β} {V : β → L.Div} {F : β → L.Sheaf Unit} (n : ∀ i, 0 ≤ V i) (d : Pairwise fun i j => ddeg (V i ⊓ V j) = 0)
    (l : ∀ i ∈ I, ideal (V i) ≤ F i) (x : Bdl X) :
    ideal (∑ i ∈ I, V i) ≤ I.inf F ∧ Sheaf.height (sheaf X ⊓ I.inf F) = ht X + ∑ i ∈ I, (Sheaf.height (sheaf X ⊓ F i) - ht X) := by
  have p (I : Finset β) : 0 ≤ ∑ i ∈ I, V i := Finset.sum_nonneg fun i _ => n i
  induction I using Finset.cons_induction with
  | empty => simp [x]
  | cons i I m ih =>
    refine ⟨Finset.le_inf fun j k => (ideal_anti (Finset.single_le_sum (fun i _ => n i) k)).trans (l j k), ?_⟩
    rw [Finset.forall_mem_cons] at l
    obtain ⟨k, e⟩ := ih l.2
    have z : ddeg (V i ⊓ ∑ j ∈ I, V j) ≤ 0 := by
      refine (Finset.sum_induction V (fun U => 0 ≤ U ∧ ddeg (V i ⊓ U) ≤ 0) (fun U U' a b => ⟨add_nonneg a.1 b.1, ?_⟩) (by simp [n i])
        fun j k => ⟨n j, (d (ne_of_mem_of_not_mem k m).symm).le⟩).2
      refine (divisor_degree_mono (V := V i ⊓ U + V i ⊓ U') fun q => ?_).trans (by rw [_root_.map_add]; linarith [a.2, b.2])
      have : 0 ≤ (V i).1 q ∧ 0 ≤ U.1 q ∧ 0 ≤ U'.1 q := ⟨n i q, a.1 q, b.1 q⟩
      change min ((V i).1 q) (U.1 q + U'.1 q) ≤ min ((V i).1 q) (U.1 q) + min ((V i).1 q) (U'.1 q)
      clear * - this; grind
    have t : ideal (V i) ⊔ ideal (∑ j ∈ I, V j) = ⊤ := by
      rw [← ideal_inf (n i) (p I)]; exact Sheaf.eq_of_le le_top (by simp) (by simpa [height_ideal (le_inf (n i) (p I))])
    have a (U : L.Div) : Sheaf.Apart (sheaf X) (ideal U) := ⟨univ, by simp⟩
    have f : sheaf X ⊓ F i ⊔ sheaf X ⊓ I.inf F = sheaf X := le_antisymm (by simp) <| by
      grw [← k, ← l.1]; rw [← sheaf_mul (a _), ← sheaf_mul (a _), ← (a _).mul_sup (a _), t, Sheaf.mul_top]
    have := height_sup_add_inf (sheaf X ⊓ F i) (sheaf X ⊓ I.inf F)
    rw [f, ← inf_inf_distrib_left, height_sheaf x] at this
    rw [Finset.inf_cons, Finset.sum_cons]; linarith

variable [Places L] {D : PrimeDivisors L Nat.Primes} {w : Nat.Primes →₀ ℝ} {s b c : ℝ} {m m' : PrimePlace L → L.SubspaceFlag} {y : L.SubspaceFlag} {T : Finset ℝ}
  {V : L.Div} {E : L.Sheaf Unit} {S : Set Site}

theorem height_rampSheaf (n : 0 ≤ V) (h : Fits T b y) (x : Bdl X) :
    Sheaf.height (sheaf X ⊓ rampSheaf V T b y) - ht X = b * ddeg V * rk X - ∫ v, order V v * response v (order V v) y (ind X) := by
  have p := (add_pos h.pos h.pos).le
  have e := lenMod_order (smul_div_nonneg p n) (sheaf X ⊓ rampSheaf V T b y)
  rw [len_eq, inf_assoc, inf_of_le_right (b := (ideal _).pow Unit) (by simpa using h.ideal_le n le_rfl), height_inf_ideal (smul_div_nonneg p n) x, lenMod,
    integral_congr_ae (g := fun v => order V v * (b * rk X) + order V v * response v (order V v) y (ind X))
      (by filter_upwards [order_smul n p, ae_hasOrder n] with v e o; rw [e, h.lenTo_eq o x, mul_add]),
    integral_add ((integrable_order V).mul_const _) ((integrable_order V).mul_bdd
      (measurable_id'.response (measurable_order V)).aestronglyMeasurable (.of_forall fun _ => abs_rampPairing_le ..)),
    integral_mul_const, integral_order n, _root_.map_smul, smul_eq_mul] at e
  linarith

theorem exists_pieces (h : Avg D w s m) {μ : PrimePlace L → β} (k : IsMarks D μ) : ∃ (I : Finset (Σ _ : Nat.Primes, β)) (V : _ → L.Div),
    (∀ i ∈ I, i.2 ∈ range μ) ∧ (∀ i, 0 ≤ V i) ∧ (∀ c ≥ (0 : ℝ), Pairwise fun i j => ddeg (c • V i ⊓ c • V j) = 0) ∧
      ∀ (f : β → L.SubspaceFlag) z, s * gain D w s (fun ω => f (μ ω)) z = ∑ i ∈ I, ∫ v, order (V i) v * response v (order (V i) v) (f i.2) z := by
  classical
  have (i : Σ _ : Nat.Primes, β) : ∃ V : L.Div, 0 ≤ V ∧ ∀ᵐ v, order V v = if μ (i.1, v) = i.2 then s * w i.1 * D.ord i.1 v else 0 := by
    obtain ⟨V, n, e⟩ := (k.isPart i.1 {i.2}).exists_div
    have p := mul_nonneg h.pos.le (h.nonneg i.1)
    exact ⟨_, smul_div_nonneg p n, by filter_upwards [e, order_smul n p] with v a b; simp [a, b, indicator_apply]⟩
  choose V n e using this
  refine ⟨w.support.sigma fun p => (k.finite p).toFinset, V, fun i m => ?_, n, fun c p i j d => ?_, fun f z => ?_⟩
  · obtain ⟨v, e⟩ := (k.finite _).mem_toFinset.1 (Finset.mem_sigma.1 m).2; exact ⟨_, e⟩
  · have a (i) := smul_div_nonneg p (n i)
    have o : ∀ᵐ v, i.1 ≠ j.1 → D.ord i.1 v = 0 ∨ D.ord j.1 v = 0 := by
      filter_upwards [ae_hasOrder (D.div_nonneg i.1), ae_hasOrder (D.div_nonneg j.1)] with v a b d
      exact (min_eq_iff.1 ((D.div_inf d ▸ a.inf b).unique (.zero v))).imp And.left And.left
    refine (integral_order (le_inf (a i) (a j))).symm.trans (integral_eq_zero_of_ae ?_)
    filter_upwards [order_inf (a i) (a j), order_smul (n i) p, order_smul (n j) p, e i, e j, o] with v x y z e f o
    have : order (V i) v = 0 ∨ order (V j) v = 0 := by
      rw [e, f]; split_ifs with g g' <;> try simp only [true_or, or_true]
      exact (o fun q => d (Sigma.ext q (heq_of_eq (by rw [← g, ← g', q])))).imp (mul_eq_zero_of_right _) (mul_eq_zero_of_right _)
    obtain g | g := this <;> simp [x, y, z, g, mul_nonneg p (order_nonneg _ v)]
  · rw [gain, integral_loads h.nonneg le_rfl (integrable_gain (h.of_marks (k.map f)) _), Finset.mul_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_assoc, placesOver, integral_withDensity_eq_integral_toReal_smul (measurable_order _).ennreal_ofReal (by simp), ← integral_const_mul,
      ← integral_finsetSum _ fun b _ => (integrable_order _).mul_bdd (measurable_id'.response (measurable_order _)).aestronglyMeasurable
        (.of_forall fun _ => abs_rampPairing_le _ _ (f b) z)]
    refine integral_congr_ae (((k.finite p).toFinset.eventually_all.2 fun b _ => e ⟨p, b⟩).mono fun v e => ?_)
    dsimp only
    rw [Finset.sum_eq_single_of_mem (μ (p, v)) (by simp) fun b m d => by simp [e b m, d.symm], e _ (by simp)]
    simp [order_nonneg, markOrder, mul_assoc]

variable (D w s m) in
structure IsBundle (E : L.Sheaf Unit) (c : ℝ) : Prop where
  sat_eq : sat E = ⊤
  height_eq {X : L.Sub Unit} : Bdl X → Sheaf.height (sheaf X ⊓ E) = ht X + c * rk X - s * gain D w s m (ind X)

theorem IsBundle.law_eq (h : Avg D w s m) (k : IsBundle D w s m E c) : Law ⊥ E = ((s • average D w s m).shift (-c)).law := by
  refine lattice.law_eq (toPair bot_le) (toSaturated (by simp)) (Flag.integrable _) fun r => ?_
  have p := h.pos
  obtain ⟨t, rfl⟩ : ∃ t, r = c - s * t := ⟨(c - r) / s, by field_simp; ring⟩
  obtain ⟨b, l⟩ := isSteps_average h t
  have e := gain_step h t
  rw [meanOn_apply_eq_mul_rk_add_excess, excess, ← Flag.const_zero, integral_joint_const _ _ _] at e
  rw [← H0_eq, Flag.shift, Flag.integral_comp _ _ _, smul_eq _ p.le, Flag.integral_comp _ _ _]
  have f (x : ℝ) : max (s * x + -c + (c - s * t)) 0 = s * max (x - 0 - t) 0 := by rw [mul_max_of_nonneg _ _ p.le]; ring_nf
  simp only [f, integral_const_mul]
  have g {X} (x : Bdl X) : Sheaf.height (sheaf X ⊓ E) = c * rk X - s * (gain D w s m (ind X) - ht X / s) := by rw [k.height_eq x]; field_simp; ring
  replace e := congrArg (s * ·) e
  refine le_antisymm (H0_le bot_le fun G _ i => ?_) (le_of_eq_of_le ?_ (le_H0 bot_le (inf_le_right (a := sheaf (average D w s m t))) _))
  · simp only [height_bot, Lax.map_bot, rk_bot] at e ⊢
    linarith [mul_le_mul_of_nonneg_left (l _ (isBundle_sat G)) p.le, g (isBundle_sat G), height_anti (le_inf (le_sheaf_sat G) i) (by simp)]
  · simp only [height_bot, Lax.map_bot, rk_bot, g b, Hom.map_inf, k.sat_eq, inf_top_eq, sat_sheaf b] at e ⊢; linarith

theorem norm_average_add (h : Avg D w s m) (k : IsMarks D m') (o : ∀ ω, (m ω).Simple ∧ (m ω).In (On S ·)) (o' : ∀ ω, (m' ω).Simple ∧ (m' ω).In (On Sᶜ ·)) :
    ‖average D w s fun ω => m ω + m' ω‖ = ‖average D w s m + average D w s m'‖ := by
  classical
  obtain ⟨I, V, r, n, d, e⟩ := exists_pieces h (h.marks.prod k)
  replace r (i) (x : i ∈ I) : (i.2.1.Simple ∧ i.2.1.In (On S ·)) ∧ i.2.2.Simple ∧ i.2.2.In (On Sᶜ ·) := let ⟨ω, e⟩ := r i x; e ▸ ⟨o ω, o' ω⟩
  obtain ⟨T, b, f⟩ := exists_fits ((I.finite_toSet.image (·.2.1)).union (I.finite_toSet.image (·.2.2)))
    (by rintro _ (⟨i, x, rfl⟩ | ⟨i, x, rfl⟩); exacts [(r i x).1.1, (r i x).2.1])
  have f₁ (i) (x : i ∈ I) : Fits T b i.2.1 := f _ (.inl ⟨i, x, rfl⟩)
  have f₂ (i) (x : i ∈ I) : Fits T b i.2.2 := f _ (.inr ⟨i, x, rfl⟩)
  have key {T b} (g : L.SubspaceFlag × L.SubspaceFlag → L.SubspaceFlag) (f : ∀ i ∈ I, Fits T b (g i.2)) :
      IsBundle D w s (fun ω => g (m ω, m' ω)) (I.inf fun i => rampSheaf (V i) T b (g i.2)) (b * ∑ i ∈ I, ddeg (V i)) := by
    have l {X} := height_finsetInf (X := X) (fun i => smul_div_nonneg (abs_nonneg (b + b)) (n i)) (d _ (abs_nonneg _)) fun i x => (f i x).ideal_le (n i) (le_abs_self _)
    refine ⟨sat_of_ideal_le (l Bdl.top).1, fun x => ?_⟩
    rw [(l x).2, Finset.sum_congr rfl fun i m => height_rampSheaf (n i) (f i m) x, e g, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, add_sub_assoc]
  have A := key Prod.fst f₁
  have B := key Prod.snd f₂
  have C := key (fun y => y.1 + y.2) fun i x => (f₁ i x).add (f₂ i x)
  have l₁ := (Lies S).finsetInf fun i x => lies_rampSheaf (V := V i) (T := T) (c := b) (r i x).1.2
  have l₂ := (Lies Sᶜ).finsetInf fun i x => lies_rampSheaf (V := V i) (T := T) (c := b) (r i x).2.2
  have le := Finset.le_inf fun i x => ((Apart.mul_le_mul_left ⟨S, lies_rampSheaf (r i x).1.2, l₂⟩ (Finset.inf_le (f := fun i => rampSheaf (V i) T b i.2.1) x)).trans
    (Apart.mul_le_mul_right ⟨S, lies_rampSheaf (r i x).1.2, lies_rampSheaf (r i x).2.2⟩ (Finset.inf_le x))).trans
      (rampSheaf_mul_le (n i) (f₁ i x) (f₂ i x) (r i x).1.2 (r i x).2.2 le_rfl le_rfl)
  dsimp only at A B C
  generalize (I.inf fun i => rampSheaf (V i) T b i.2.1) = E, (I.inf fun i => rampSheaf (V i) T b i.2.2) = E', ∑ i ∈ I, ddeg (V i) = c at *
  have ap := Lies.apart_compl l₁ l₂
  have h' := h.of_marks k
  have top {m E c} (k : IsBundle D w s m E c) : Sheaf.height E = c - s * ∫ ω, (m ω).mean ∂loads D w := by simpa [gain, ht_top] using k.height_eq Bdl.top
  rw [← Sheaf.eq_of_le le (by simp [sat_mul ap, A.sat_eq, B.sat_eq]) (by
    simp [height_mul ap, A.sat_eq, B.sat_eq, top A, top B, top C, integral_add (h.marks.integrable Flag.mean) (k.integrable Flag.mean)]; linarith)] at C
  have law : Law ⊥ (E * E') = Law ⊥ (E ⊠ E') := lattice.law_eq (toPair bot_le) (toSaturated (by simp)) (integrable_Law (by simp)) fun r => by
    rw [← H0_eq, ← H0_eq_integral (by simp)]; exact H0_smul ..
  rw [Law_product ap, A.law_eq h, B.law_eq h', C.law_eq (h.of_marks (h.marks.map₂ k _)), Measure.conv, ← (factors_on disjoint_compl_right).joint_eq
    (((on_of h fun ω => (o ω).2).smul (isLat_class _) s).shift _) (((on_of h' fun ω => (o' ω).2).smul (isLat_class _) s).shift _), ← law_add,
    shift_add, add_shift, shift_shift, ← Flag.smul_add _ _ h.pos.le, ← neg_add, ← add_mul] at law
  have q (y : L.SubspaceFlag) (c : ℝ) : ‖y‖ = √(∫ x, ((x + c) / s) ^ 2 ∂((s • y).shift (-c)).law) := by
    rw [Flag.shift, Flag.integral_comp _ _ _, smul_eq _ h.pos.le, Flag.integral_comp _ _ _]; simp [h.pos.ne', ← Flag.norm_sq]
  rw [q, law, ← q]

end GaussianFoundations.Motives.Averages
