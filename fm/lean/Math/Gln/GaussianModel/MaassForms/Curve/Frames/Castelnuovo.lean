import Gln.GaussianModel.MaassForms.Curve.Frames.Basic

noncomputable section

namespace Maass.Frames

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Divisor

variable {k : Lin} [Tensor k] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P]
  {T T' : Frame k G P} {E E' A B : Divisor G P} {ψ φ β : Profile G} {Y : k.Sub Unit}

theorem exists_divisor_excess_le (l : Y ≤ T.K 0) {c : ℝ} (h : ∃ᶠ x in far G P, exc Y (T.K (β.about x)) ≤ c) (n : ℕ) :
    ∃ E : Divisor G P, E.mass = n * β.mass ∧ exc Y (T.K E) ≤ n * c := by
  induction n with
  | zero => exact ⟨0, by simp [excess_eq_zero₂.2 l]⟩
  | succ n i =>
    obtain ⟨E, m, e⟩ := i
    obtain ⟨x, a, d⟩ := (h.and_eventually (eventually_disjoint β E)).exists
    refine ⟨β.about x + E, by simp [m]; ring, ?_⟩
    rw [K_add T d]; push_cast; linarith [excess_inf_le₂ Y (T.K (β.about x)) (T.K E)]

theorem eq_bot_of_cells (l : Y ≤ T.K 0) (p : 0 < β.mass) (h : ∀ ε > 0, ∃ᶠ x in far G P, exc Y (T.K (β.about x)) ≤ ε) : Y = ⊥ := by
  obtain ⟨n, w⟩ := exists_nat_ge (T.width / β.mass)
  refine rk_eq_zero.1 ((le_of_forall_gt_imp_ge_of_dense fun ε e => ?_).antisymm (rk_nonneg _))
  obtain ⟨E, m, a⟩ := exists_divisor_excess_le l (h (ε / (n + 1 : ℕ)) (by positivity)) (n + 1)
  rwa [(K_eq_bot T).2 (by rw [div_le_iff₀ p] at w; push_cast at m; linarith), excess_bot₂, mul_div_cancel₀ _ (by positivity)] at a

variable (T T') in
def Boxed (ψ : Profile G) (Y : k.Sub Unit) : Prop :=
  ∀ δ > 0, ∃ᶠ β in thin G, ∀ ε > 0, ∃ᶠ x in far G P, exc Y (T.box T' ((ψ.lower δ).about x) (β.about x)) ≤ ε

theorem Boxed.le (h : Boxed T T' ψ Y) : Y ≤ T.K 0 ⊓ T'.K 0 := by
  obtain ⟨β, h⟩ := (h 1 one_pos).exists
  refine excess_eq_zero₂.1 ((le_of_forall_gt_imp_ge_of_dense fun ε e => ?_).antisymm (exc_nonneg ..))
  obtain ⟨x, h⟩ := (h ε e).exists
  exact (excess_mono₃ le_rfl (box_le ..)).trans h

theorem Boxed.inf_K (h : Boxed T T' ψ Y) (d : Disjoint T.sites T'.sites) {δ} (p : 0 < δ) (w : T.width ≤ E.mass + (ψ.lower δ).mass) :
    Y ⊓ T.K E = ⊥ := by
  obtain ⟨β, b, m⟩ := ((h δ p).and_eventually thin_mass_pos).exists
  have l := h.le.trans inf_le_right
  refine eq_bot_of_cells (inf_le_left.trans l) m fun ε e => ((b ε e).and_eventually (eventually_disjoint (ψ.lower δ) E)).mono fun x ⟨a, o⟩ => ?_
  refine le_trans (excess_mono₃ (by order) ?_) ((excess_inf_right_le _ _ (T.K E ⊓ T'.K 0)).trans a)
  refine (inf_le_inf_right _ (box_le_sup ..)).trans ?_
  rw [sup_inf_K d, sup_eq_add o.symm, (K_eq_bot T (E := E + _)).2 (by simpa), Frame.K_sup]; order

theorem Boxed.rk_le (h : Boxed T T' ψ Y) (h' : Boxed T' T φ Y) (d : Disjoint T.sites T'.sites) :
    rk Y ≤ T.unit * T'.unit * (max (T.width - ψ.mass) 0 * max (T'.width - φ.mass) 0) := by
  have t (ψ : Profile G) (w : ℝ) := ((tendsto_mass_lower ψ).const_sub w).max (tendsto_const_nhds (x := 0))
  have := (((t ψ T.width).mul ((t φ T'.width).add tendsto_id)).const_mul (T.unit * T'.unit)).add tendsto_id
  simp only [add_zero, id] at this
  refine ge_of_tendsto (x := 𝓝[>] 0) (this.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun δ (p : 0 < δ) => ?_)
  obtain ⟨β, b, m, s⟩ := ((h δ p).and_eventually (thin_mass_pos.and (tendsto_mass_thin.eventually_le_const p))).exists
  set a := max (T.width - (ψ.lower δ).mass) 0
  set a' := max (T'.width - (φ.lower δ).mass) 0
  obtain ⟨n, n₀, n₁, n₂⟩ : ∃ n : ℕ, 0 < n ∧ a' ≤ n * β.mass ∧ n * β.mass ≤ a' + δ := by
    have l := (div_lt_iff₀ m).1 (Nat.lt_floor_add_one (a' / β.mass))
    have u := (le_div_iff₀ m).1 (Nat.floor_le (a := a' / β.mass) (by positivity))
    exact ⟨⌊a' / β.mass⌋₊ + 1, by simp, by push_cast; linarith, by push_cast; linarith⟩
  obtain ⟨E, w, e⟩ := exists_divisor_excess_le (h.le.trans inf_le_right) (β := β) (c := δ / n + T.unit * a * (T'.unit * β.mass))
    ((b (δ / n) (by positivity)).mono fun x e =>
    (excess_triangle₄ ..).trans (add_le_add e ((excess_box_kernel_le d ..).trans_eq (by rw [T.rk_K, mass_about, mass_about])))) n
  rw [excess_eq_rank_sub_rank_inf₂, h'.inf_K d.symm p (by linarith [le_max_left (T'.width - (φ.lower δ).mass) 0]), rk_bot, mul_add, mul_div_cancel₀ _ (by positivity)] at e
  have := T.unit_pos; have := T'.unit_pos
  linear_combination e + T.unit * T'.unit * a * n₂

theorem boxed_zero (l : Y ≤ T.K 0 ⊓ T'.K 0) : Boxed T T' 0 Y := fun δ _ => .of_forall fun β ε e => .of_forall fun x => by
  rw [show (0 : Profile G).lower δ = 0 by ext; simp, about_zero]
  exact (excess_eq_zero₂.2 (l.trans le_sup_left)).trans_le e.le

variable [Complete k]

variable (d : Disjoint T.sites T'.sites)
include d

theorem boxed_D (ψ) (E E' : Divisor G P) : Boxed (T.sub E) (T'.sub E') ψ (T.D T' ψ ⊓ (T.K E ⊓ T'.K E')) := by
  refine fun δ p => (thin_isBox (P := P) ψ p).frequently.mono fun β b ε e => Eventually.frequently ?_
  filter_upwards [eventually_disjoint (ψ.lower δ) E, eventually_disjoint β E'] with x o o'
  refine (excess_eq_zero₂.2 ((inf_le_inf_right _ ((D_le_box T T' (b x)).trans (box_le_sup ..))).trans ?_)).trans_le e.le
  rw [sup_inf_K d, sup_eq_add o.symm, sup_eq_add o'.symm]; simp [Frame.box]

theorem rk_D_inf_le (ψ) (E E' : Divisor G P) : rk (T.D T' ψ ⊓ (T.K E ⊓ T'.K E')) ≤
    T.unit * T'.unit * (max (T.width - E.mass - ψ.mass) 0 * max (T'.width - E'.mass - ψ.mass) 0) := by
  have := boxed_D d.symm ψ.star E' E
  rw [D_symm, inf_comm (T'.K E')] at this
  simpa using (boxed_D d ψ E E').rk_le this d

theorem le_excess_diagonal {ε : ℝ} (p : 0 ≤ ε) (l : ε ≤ ψ.mass) (h : E.mass + ε ≤ T.width) (h' : E'.mass + ε ≤ T'.width) :
    T.unit * T'.unit * (ε * (T.width - E.mass + (T'.width - E'.mass)) - ε ^ 2) ≤ exc (T.K E ⊓ T'.K E') (T.D T' ψ) := by
  have := T.unit_pos; have := T'.unit_pos
  have r : _ ≤ T.unit * T'.unit * ((T.width - E.mass - ε) * (T'.width - E'.mass - ε)) := (rk_D_inf_le d ψ E E').trans (by gcongr <;> grind)
  rw [excess_eq_rank_sub_rank_inf₂, inf_comm _ (T.D T' ψ), (indep_K d ..).rk_inf, rk_K_of_le T (by linarith), rk_K_of_le T' (by linarith)]
  linarith

variable {C : Curve k G P} (m : T ∈ C.frames) (m' : T' ∈ C.frames)
include m m'

theorem exists_rules (ψ) (h : E.mass < T.width) (h' : E'.mass < T'.width) :
    ∃ D, Frame.Rules C.bound C.nhd (T.sub E) (T'.sub E') ψ D ∧ ∀ X ≤ T.K 0 ⊓ T'.K 0, exc X (T.D T' ψ) ≤ exc X D := by
  obtain ⟨D, r⟩ := C.compatible m m' d ψ
  refine ⟨D, r E E' h h', fun X l => ?_⟩
  have : T.K 0 ⊓ T'.K 0 ⊓ D ≤ T.D T' ψ := (le_D T T').2 fun A B b => by
    simpa [Frame.box] using (r 0 0 (by simpa using E.mass_nonneg.trans_lt h) (by simpa using E'.mass_nonneg.trans_lt h')).le_box b
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; exact sub_le_sub_left (rk_mono (le_inf inf_le_left ((inf_le_inf_right _ l).trans this))) _

theorem excess_inf_diagonal_le (ψ) (h : E.mass ≤ T.width) (h' : E'.mass ≤ T'.width) : exc (T.K E ⊓ T'.K E') (T.D T' ψ) ≤
    T.unit * T'.unit * (ψ.mass * (T.width - E.mass + (T'.width - E'.mass)) + C.bound * ∫ g, ψ g ^ 2) := by
  by_cases z : T.K E = ⊥ ∨ T'.K E' = ⊥
  · have := T.unit_pos; have := T'.unit_pos; have := C.bound_nonneg; have := ψ.mass_nonneg
    rw [← sub_nonneg] at h h'
    rw [excess_eq_zero₂.2 (by rcases z with z | z <;> simp [z])]; positivity
  simp only [K_eq_bot, not_or, not_le] at z
  obtain ⟨D, r, e⟩ := exists_rules d m m' ψ z.1 z.2
  exact (e _ (inf_le_inf (K_le ..) (K_le ..))).trans (by simpa using r.exc_le)

end Maass.Frames
