import Gln.GaussianModel.MaassForms.Curve.RiemannRoch.Approximation
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers

noncomputable section

namespace Maass.Roch

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Divisor

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} (v : C.Var) {T : Frame Ω G P} {A B X : Ω.Sub ι} {ε w w' : ℝ} {M N : Marking Ω G P ι}

theorem h0m_empty (A : Ω.Sub ι) : v.h0m ∅ A = v.h0 A := by ext w; simp [Curve.Var.h0m, Curve.Var.h0, Γ_le]

theorem markedHeight_empty_eq (A : Ω.Sub ι) : v.htm ∅ A = v.ht A := by rw [Curve.Var.htm, Curve.Var.ht, h0m_empty]

theorem stepm_empty (A : Ω.Sub ι) : v.markedStep ∅ A = v.step A := by funext w; simp only [Curve.Var.markedStep, Curve.Var.step, h0m_empty]

theorem h0m_perm (g) (M : Marking Ω G P ι) (A) : v.h0m ((fun m => (m.1, perm g m.2)) '' M) (perm g A) = v.h0m M A := by
  have e (g) (T : Frame Ω G P) : (T.move g).move g⁻¹ = T := by apply Frame.ext <;> simp [funext_iff, Set.image_image]
  have s : Surjective fun T : Frame Ω G P => T.move g := fun T => ⟨_, e g⁻¹ T⟩
  have m (T : Frame Ω G P) : T.move g ∈ v.frames ↔ T ∈ v.frames := ⟨fun h => e g T ▸ v.move_mem h _, (v.move_mem · g)⟩
  ext w; rw [Curve.Var.h0m, Curve.Var.h0m]; congr with r
  rw [s.exists]
  simp only [m, Set.forall_mem_image, Frame.move_sites, ← g.image_compl, on_image_perm, Γ_move, marks_move, ← Hom.map_inf, Emb.rk_eq,
    Frame.move_width, Frame.move_unit]

theorem h0m_fixed {g} (h : ∀ m ∈ M, perm g m.2 = m.2) (A) : v.h0m M (perm g A) = v.h0m M A := by
  rw [← h0m_perm v g M A, Set.EqOn.image_eq_self fun m i => by simp [h m i]]

theorem h0m_nonneg (M : Marking Ω G P ι) (A w) : 0 ≤ v.h0m M A w := by
  rw [Curve.Var.h0m]; exact Real.sSup_nonneg fun _ ⟨T, _, _, _, _, e⟩ => e ▸ div_nonneg (rk_nonneg _) T.unit_pos.le

theorem h0m_of_nonpos (M : Marking Ω G P ι) (A) (l : w ≤ 0) : v.h0m M A w = 0 := by
  refine le_antisymm ?_ (h0m_nonneg ..)
  rw [Curve.Var.h0m]; refine Real.sSup_nonpos ?_
  rintro _ ⟨T, -, rfl, -, -, rfl⟩; simp [eq_bot_of_nonpos (Γ_le v T A) l]

theorem stepm_le_of_eq (x : v.field X) (l : X ≤ A) (h : v.h0m M X w = v.h0m M A w) : v.markedStep M A w ≤ X := by
  rw [Curve.Var.markedStep]; exact sInf_le ⟨x, l, h⟩

theorem stepm_le (a : v.field A) (w) : v.markedStep M A w ≤ A := stepm_le_of_eq v a le_rfl rfl

theorem stepm_of_nonpos (l : w ≤ 0) : v.markedStep M A w = ⊥ := bot_unique (stepm_le_of_eq v (Class.bot _) bot_le (by simp [h0m_of_nonpos, l]))

variable (k : v.IsMarking M)
include k

theorem exists_free (l : w ≤ w') : ∃ E, v.Div E ∧ w' - E.mass = w ∧ ∀ m ∈ M, Disjoint m.1 E := by
  obtain ⟨B, -, b⟩ := exists_above k
  obtain ⟨E, d, e, f⟩ := v.exists_div B (sub_nonneg.2 l)
  exact ⟨E, d, by simp [e], fun m i => f.symm.mono_left (b m i)⟩

theorem h0m_mono (s : N ⊆ M) (l : A ≤ B) (h : w ≤ w') : v.h0m M A w ≤ v.h0m N B w' := by
  obtain ⟨E, d, rfl, f⟩ := exists_free v k h
  obtain ⟨T, m, rfl, a, b, o⟩ := exists_off k A B w'
  rw [← mul_le_mul_iff_right₀ T.unit_pos, ← rk_Γ_marks_inf v m a k o d f, ← rk_Γ_marks v m b (marking_mono k s) fun m i => o m (s i)]
  exact rk_mono (inf_le_left.trans (inf_le_inf (Γ_mono v T l) (marks_anti s)))

theorem h0m_sup_inf (A B : Ω.Sub ι) (w) : v.h0m M A w + v.h0m M B w ≤ v.h0m M (A ⊔ B) w + v.h0m M (A ⊓ B) w := by
  obtain ⟨T, m, rfl, a, b, o⟩ := exists_off k A B w
  have e {A} (a : On T.sitesᶜ A) := (rk_Γ_marks v m a k o).symm
  rw [← mul_le_mul_iff_right₀ T.unit_pos, mul_add, mul_add, e a, e b, e (Class.sup _ a b), e (Class.inf _ a b), ← rk_sup_add_inf,
    ← inf_inf_distrib_right, Γ_inf v m a b]
  gcongr rk ?_ + _
  exact sup_le (inf_le_inf_right _ (Γ_mono v T le_sup_left)) (inf_le_inf_right _ (Γ_mono v T le_sup_right))

theorem markedH0_le_add_of_excess (A : Ω.Sub ι) (w) (p : 0 < ε) : ∃ δ > 0, ∀ B, exc B A ≤ δ → v.h0m M B w ≤ v.h0m M A w + ε := by
  obtain ⟨R, c, a, o⟩ := exists_sites k.finite A
  obtain ⟨T, m, rfl, d⟩ := v.exists_frame w c
  refine (excess_sections_sections_le v m (On.compl a d) (mul_pos T.unit_pos p)).imp fun δ => .imp_right fun h B l => ?_
  obtain ⟨g, L, fix, -, -, f, b⟩ := exists_perm_fresh c T.countable B
  have b := On.compl b (d.union_right f)
  have e {A} (a : On T.sitesᶜ A) := (rk_Γ_marks v m a k fun n i => On.compl (o n i) d).symm
  rw [← h0m_fixed v fun n i => On.fixed (o n i) fix, ← mul_le_mul_iff_right₀ T.unit_pos, mul_add, e b, e (On.compl a d)]
  exact (rk_le_rk_add_excess _ _).trans (add_le_add le_rfl ((excess_inf_right_le ..).trans (h _ b (by rwa [← On.fixed a fix, Emb.excess_hom_eq]))))

theorem isClosed_h0m (w) {f : Ω.Sub ι → ℝ} (c : Continuous f) : IsClosed {A | f A ≤ v.h0m M A w} := by
  refine isSeqClosed_iff_isClosed.1 fun X A x t => le_of_forall_pos_le_add (a := f A) fun ε p => ?_
  obtain ⟨δ, d, h⟩ := markedH0_le_add_of_excess v k A w p
  exact le_of_tendsto ((c.tendsto A).comp t) (((tendsto_iff_excess.1 t).1.eventually_le_const d).mono fun n l => (x n).out.trans (h _ l))

theorem supermodular (A : Ω.Sub ι) (w) : Supermodular (fun X => v.field X ∧ X ≤ A) (v.h0m M · w) :=
  ⟨⟨⊥, Class.bot _, bot_le⟩, fun x y => ⟨Class.sup _ x.1 y.1, sup_le x.2 y.2⟩, fun x y => ⟨Class.inf _ x.1 y.1, inf_le_left.trans x.2⟩,
    fun _ _ => h0m_sup_inf v k .., fun _ => ((v.field.closed ι).inter isClosed_Iic).inter (isClosed_h0m v k w continuous_const),
    ⟨_, fun _ x => h0m_mono v k le_rfl x.2 le_rfl⟩⟩

variable (a : v.field A)
include a

theorem stepm_eq (w) : v.markedStep M A w = leastMax (fun X => v.field X ∧ X ≤ A) (v.h0m M · w) := by
  have top : IsMaximiser (fun X => v.field X ∧ X ≤ A) (v.h0m M · w) A := ⟨⟨a, le_rfl⟩, fun _ x => h0m_mono v k le_rfl x.2 le_rfl⟩
  have l := (supermodular v k A w).least
  refine le_antisymm (stepm_le_of_eq v l.mem.1 l.mem.2 (l.apply_eq top)) ?_
  rw [Curve.Var.markedStep]; exact le_sInf fun X x => (top.of_le ⟨x.1, x.2.1⟩ x.2.2.ge).leastMax_le

theorem field_stepm (w) : v.field (v.markedStep M A w) := stepm_eq v k a w ▸ (supermodular v k A w).least.mem.1

theorem h0m_stepm (w) : v.h0m M (v.markedStep M A w) w = v.h0m M A w :=
  le_antisymm (h0m_mono v k le_rfl (stepm_le v a w) le_rfl) (stepm_eq v k a w ▸ (supermodular v k A w).least.le ⟨a, le_rfl⟩)

theorem on_stepm {R : Set Site} (o : On R A) (o' : ∀ m ∈ M, On R m.2) (w) : On R (v.markedStep M A w) := by
  obtain ⟨L, c, b, b'⟩ := exists_sites k.finite A
  rw [stepm_eq v k a]
  refine On.mono ((supermodular v k A w).on_leastMax (S := R ∩ L) (c.mono Set.inter_subset_right) fun g f X x => ?_) Set.inter_subset_left
  rw [h0m_fixed v fun m i => On.fixed (On.inter (o' m i) (b' m i)) f]
  exact ⟨⟨v.field.perm_mem g x.1, ((perm g).mono x.2).trans_eq (On.fixed (On.inter o b) f)⟩, le_rfl⟩

section

variable (m : T ∈ v.frames) (f : On T.sitesᶜ A) (o : ∀ m ∈ M, On T.sitesᶜ m.2)
include m f o

theorem le_Γ_stepm : v.Γ T A ⊓ T.marks M ≤ v.Γ T (v.markedStep M A T.width) :=
  (eq_of_le_of_rk_le (inf_le_inf_right _ (Γ_mono v T (stepm_le v a _))) (by
    rw [rk_Γ_marks v m f k o, rk_Γ_marks v m (on_stepm v k a f o _) k o, h0m_stepm v k a])).ge.trans inf_le_left

theorem val_Γ : Val T v.pt (v.Γ T A ⊓ T.marks M) (v.markedStep M A T.width) := by
  have s := on_stepm v k a f o T.width
  have l := level_Γ v m f k o
  refine .of_rk l.le s ((sec_Γ v m s).mono (le_Γ_stepm v k a m f o) le_rfl) fun ε q => ?_
  obtain p | p := le_or_gt T.width 0
  · exact .of_forall fun α => by rw [stepm_of_nonpos v p, rk_bot]; exact add_nonneg deviation_nonneg₂ q.le
  obtain ⟨δ, z, stable⟩ := (supermodular v k A T.width).stable q
  simp only [← stepm_eq v k a, h0m_stepm v k a] at stable
  obtain ⟨η, y, h⟩ := markedH0_le_add_of_excess v k A T.width (half_pos z)
  filter_upwards [thin_value v m f k o p (half_pos z), (sec_Γ v m f).small y] with α e b
  obtain ⟨V, x, big, e, r⟩ := e _ l.const inf_le_right
  rw [rk_Γ_marks v m f k o, mul_div_cancel_left₀ _ T.unit_pos.ne'] at big
  have j := h (V ⊔ A) (by rw [excess_sup_of_le₂ le_rfl, e]; exact (valueExcess_mono inf_le_left le_rfl).trans b)
  have := (stable (V ⊓ A) ⟨Class.inf _ x a, inf_le_right⟩ (by linarith [h0m_sup_inf v k V A T.width])).1
  linarith [rk_le_rk_add_excess (v.markedStep M A T.width) (V ⊓ A), rk_mono (inf_le_left : V ⊓ A ≤ V)]

theorem stepm_le_of_sec (x : On T.sitesᶜ X) (s : Sec T v.pt (v.Γ T A ⊓ T.marks M) X) : v.markedStep M A T.width ≤ X := by
  obtain p | p := le_or_gt T.width 0
  · simp [stepm_of_nonpos v p]
  · exact excess_eq_zero₂.1 (tendsto_nhds_unique ((val_Γ v k a m f o).tendsto p x) s)

theorem stepm_le_of_le (x : On T.sitesᶜ X) (l : v.Γ T A ⊓ T.marks M ≤ v.Γ T X) : v.markedStep M A T.width ≤ X :=
  stepm_le_of_sec v k a m f o x ((sec_Γ v m x).mono l le_rfl)

theorem stepm_le_stepm (n : v.IsMarking N) (b : v.field B) (f' : On T.sitesᶜ B) (o' : ∀ m ∈ N, On T.sitesᶜ m.2) {E : Divisor G P} (d : v.Div E)
    (free : ∀ m ∈ M, Disjoint m.1 E) (l : v.Γ T A ⊓ T.marks M ⊓ (T.K E).pow ι ≤ v.Γ T B ⊓ T.marks N) :
    v.markedStep M A (T.width - E.mass) ≤ v.markedStep N B T.width := by
  have x := on_stepm v n b f' o' T.width
  refine stepm_le_of_le v k a (v.sub_mem m d) f o x ?_
  rw [Γ_marks_sub v m f o d free, Γ_sub v m x d]
  exact le_inf (l.trans (le_Γ_stepm v n b m f' o')) inf_le_right

end

theorem stepm_mono (b : v.field B) (s : N ⊆ M) (l : A ≤ B) (h : w ≤ w') : v.markedStep M A w ≤ v.markedStep N B w' := by
  obtain ⟨E, d, rfl, f⟩ := exists_free v k h
  obtain ⟨T, m, rfl, x, y, o⟩ := exists_off k A B w'
  exact stepm_le_stepm v k a m x o (marking_mono k s) b y (fun m i => o m (s i)) d f (inf_le_left.trans (inf_le_inf (Γ_mono v T l) (marks_anti s)))

theorem rank_step_subgradient (w w') : v.h0m M A w + (w' - w) * rk (v.markedStep M A w) ≤ v.h0m M A w' := by
  obtain p | p := le_or_gt w 0
  · simp [stepm_of_nonpos, h0m_of_nonpos, p, h0m_nonneg]
  obtain ⟨T, m, rfl, f, -, o⟩ := exists_off k A A w
  have val := val_Γ v k a m f o
  obtain l | l := lt_or_ge w' T.width
  · have := (level_Γ v m f k o).le_rk val.sec val.off (sub_pos.2 l)
    rw [sub_sub_cancel] at this; linarith
  have t := ((tendsto_mass_thin.const_sub (w' - T.width)).mul (val.tendsto p (Class.bot _))).const_add (v.h0m M A T.width)
  rw [sub_zero, excess_bot₂] at t
  refine le_of_tendsto t (thin_mass_pos.mono fun α q => ?_)
  have one {t} (h : T.width ≤ t) : dev T v.pt (v.Γ T A ⊓ T.marks M) ⊥ α * α.mass ≤ v.h0m M A t - v.h0m M A (t - α.mass) := by
    obtain ⟨U, u, rfl, f', -, o'⟩ := exists_off k A A t
    obtain ⟨E, d, e, free⟩ := exists_free v k h
    have := (level_Γ v (v.sub_mem u d) f' k o').deviation_bot_eq α
    rw [Frame.sub_width, e, Γ_marks_sub v u f' o' d free, valueExcess_subframe inf_le_right (by simp) (v.disjoint_about d α)] at this
    rw [← le_div_iff₀ q, (level_Γ v m f k o).deviation_bot_eq, ← this, ← (level_Γ v u f' k o').deviation_bot_eq]
    exact valueExcess_mono inf_le_left le_rfl
  have z : 0 ≤ dev T v.pt (v.Γ T A ⊓ T.marks M) ⊥ α := deviation_nonneg₂
  generalize dev T v.pt (v.Γ T A ⊓ T.marks M) ⊥ α = r at *
  have many (n : ℕ) : v.h0m M A T.width + n * α.mass * r ≤ v.h0m M A (T.width + n * α.mass) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := one (t := T.width + n * α.mass + α.mass) (by rw [add_assoc, le_add_iff_nonneg_right]; positivity)
      rw [add_sub_cancel_right] at this; rw [Nat.cast_succ, add_one_mul, ← add_assoc]; linarith
  have lo := (le_div_iff₀ q).1 (Nat.floor_le (div_nonneg (sub_nonneg.2 l) q.le))
  have hi := (div_lt_iff₀ q).1 (Nat.lt_floor_add_one ((w' - T.width) / α.mass))
  exact le_trans (by gcongr; linarith) ((many ⌊(w' - T.width) / α.mass⌋₊).trans (h0m_mono v k le_rfl le_rfl (by linarith)))

theorem h0m_le_add (l : w ≤ w') : v.h0m M A w' ≤ v.h0m M A w + (w' - w) * rk A := by
  nlinarith [rank_step_subgradient v k a w' w, rk_mono (stepm_le v (M := M) a w')]

theorem h0m_le_step (w) : v.h0m M A w ≤ w * rk (v.markedStep M A w) := by linarith [rank_step_subgradient v k a w 0, h0m_of_nonpos v M A le_rfl]

theorem convexOn_h0m : ConvexOn ℝ .univ (v.h0m M A) := ⟨convex_univ, fun x _ y _ s t p q e => by
  obtain rfl := eq_sub_of_add_eq e
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (rank_step_subgradient v k a ((1 - t) * x + t * y) x) p, mul_le_mul_of_nonneg_left (rank_step_subgradient v k a ((1 - t) * x + t * y) y) q]⟩

theorem monotone_defect : Monotone fun w => w * rk A - v.h0m M A w := fun _ _ l => by linarith [h0m_le_add v k a l]

theorem h0m_stepm_of_le (l : w ≤ w') : v.h0m M (v.markedStep M A w') w = v.h0m M A w :=
  le_antisymm (h0m_mono v k le_rfl (stepm_le v a w') le_rfl)
    ((h0m_stepm v k a w).ge.trans (h0m_mono v k le_rfl (stepm_mono v k a a le_rfl le_rfl l) le_rfl))

theorem stepm_stepm (w w') : v.markedStep M (v.markedStep M A w) w' = v.markedStep M A (min w w') := by
  have x := field_stepm v k a w
  apply le_antisymm
  · obtain l | l := le_total w w'
    · rw [min_eq_left l]; exact stepm_le v x w'
    · rw [min_eq_right l]; exact stepm_mono v k x a le_rfl (stepm_le v a w) le_rfl
  · exact (stepm_le_of_eq v (field_stepm v k x _) ((stepm_le v x _).trans (stepm_le v a w))
      ((h0m_stepm v k x _).trans (h0m_stepm_of_le v k a (min_le_left ..)))).trans (stepm_mono v k x x le_rfl le_rfl (min_le_right ..))

theorem defect_stepm_le (w w') : w' * rk (v.markedStep M A w) - v.h0m M (v.markedStep M A w) w' ≤ w * rk (v.markedStep M A w) - v.h0m M (v.markedStep M A w) w := by
  have := rank_step_subgradient v k (field_stepm v k a w) w w'
  rw [stepm_stepm v k a, min_self] at this; linarith

theorem h0m_stepm_of_ge (l : w ≤ w') : v.h0m M (v.markedStep M A w) w' = w' * rk (v.markedStep M A w) - v.htm M (v.markedStep M A w) := by
  have h (t) := (defect_stepm_le v k a w t).trans (monotone_defect v k (field_stepm v k a w) l)
  rw [Curve.Var.htm, le_antisymm (ciSup_le h) (le_ciSup ⟨_, Set.forall_mem_range.2 h⟩ w'), sub_sub_cancel]

theorem tendsto_stepm (b : BddAbove (.range fun w => w * rk A - v.h0m M A w)) : Tendsto (v.markedStep M A) atTop (𝓝 A) := by
  obtain ⟨c, b⟩ := b
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (tendsto_id.const_div_atTop c))
  filter_upwards [eventually_gt_atTop 0] with w p
  rw [dist_of_le (stepm_le v a w), id, le_div_iff₀ p]; linarith [b ⟨w, rfl⟩, h0m_le_step v k a w]

end Maass.Roch
