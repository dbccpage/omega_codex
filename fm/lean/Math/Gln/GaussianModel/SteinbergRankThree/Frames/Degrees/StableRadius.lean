import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.SingleScaleInequalities
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Radius

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology Hodge

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) [v.Pointed]
  {X Y Z Z' : Sys Ω} {N A A' : Ω.Sub Unit} {T : Frame Ω G P} {α : Profile G} {r s b b' η η' d ε : ℝ}

def stableRadius (X : Sys Ω) (r : ℝ) : ℝ := sSup {c | ∃ Y, v.variety.Finite Y ∧ ∃ T ∈ v.frames, ∃ᶠ α in thin G,
  c + v.H ⬝ v.variety.cls Y + T.width ≤ v.rad α r (v.pad T α * (X * Y))}

structure Flat (Z : Sys Ω) (b η : ℝ) : Prop where
  nonneg : 0 ≤ b
  finite : v.variety.Finite Z
  dot_le : v.H ⬝ v.variety.cls Z ≤ b + η
  le_stableRadius : b - η ≤ v.stableRadius Z b

variable {v}

omit [IsRich Ω] [v.Pointed] in
private theorem thin_pad (m : T ∈ v.frames) : ∀ᶠ α : Profile G in thin G, 0 < 1 / α.area ∧ (v.pad T α).Over v.const v.field :=
  ((v.tower.thin_fits m).filter_mono Level.thin_bot.ge).mono fun _ f => ⟨one_div_pos.2 (Divisor.area_pos.2 f.ne_zero), f.over⟩

private theorem H_dot_cls_nonneg (X : Sys Ω) : 0 ≤ v.H ⬝ v.variety.cls X := v.tower.nef_H.dot_nonneg (Variety.nef_cls X)

private theorem thin_dot_pad_le (m : T ∈ v.frames) (e : 0 < ε) :
    ∀ᶠ α in thin G, v.variety.Finite (v.pad T α) ∧ v.H ⬝ v.variety.cls (v.pad T α) ≤ T.width + ε :=
  (((v.tower.thin_fits m).and ((v.tower.tendsto_width T.width).eventually_le_const (lt_add_of_pos_right _ e))).filter_mono Level.thin_bot.ge).mono
    fun _ ⟨f, l⟩ => ⟨f.finite, (v.tower.degree_le f.width).trans l⟩

private theorem stableRadius_bound (x : X.Over v.const v.field) (l : 0 ≤ r) (c : ℝ) : (∃ Y, v.variety.Finite Y ∧ ∃ T ∈ v.frames, ∃ᶠ α in thin G,
    c + v.H ⬝ v.variety.cls Y + T.width ≤ v.rad α r (v.pad T α * (X * Y))) → c ≤ r := fun ⟨Y, y, T, m, h⟩ => by
  obtain ⟨α, h, p, o⟩ := (h.and_eventually (thin_pad m)).exists
  linarith [h.trans ((o.mul (x.mul y.over)).rad_le p l), H_dot_cls_nonneg (v := v) Y, T.width_pos]

private theorem stableRadius_nonempty (l : 0 ≤ r) : ∃ c Y, v.variety.Finite Y ∧ ∃ T ∈ v.frames, ∃ᶠ α in thin G,
    c + v.H ⬝ v.variety.cls Y + T.width ≤ v.rad α r (v.pad T α * (X * Y)) :=
  let ⟨T, m, _⟩ := v.exists_frame one_pos
  ⟨-T.width, 1, .one, T, m, ((thin_pad m).mono fun _ h => (Sys.rad_nonneg h.1 l).trans_eq' (by simp [Variety.cls_one])).frequently⟩

theorem le_stableRadius {c : ℝ} (x : X.Over v.const v.field) (l : 0 ≤ r) (y : v.variety.Finite Y) (m : T ∈ v.frames)
    (h : ∃ᶠ α in thin G, c + v.H ⬝ v.variety.cls Y + T.width ≤ v.rad α r (v.pad T α * (X * Y))) : c ≤ v.stableRadius X r :=
  le_csSup ⟨r, stableRadius_bound x l⟩ ⟨Y, y, T, m, h⟩

theorem stableRadius_le_of (l : 0 ≤ r) (h : ∀ c Y, v.variety.Finite Y → ∀ T ∈ v.frames,
    (∃ᶠ α in thin G, c + v.H ⬝ v.variety.cls Y + T.width ≤ v.rad α r (v.pad T α * (X * Y))) → c ≤ d) : v.stableRadius X r ≤ d :=
  csSup_le (stableRadius_nonempty l) fun c ⟨Y, y, T, m, f⟩ => h c Y y T m f

theorem stableRadius_nonneg (x : X.Over v.const v.field) (l : 0 ≤ r) : 0 ≤ v.stableRadius X r := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨T, m, rfl⟩ := v.exists_frame e
  refine neg_le_iff_add_nonneg.1 (le_stableRadius x l .one m ((thin_pad m).mono fun α h => ?_).frequently)
  exact (Sys.rad_nonneg h.1 l).trans_eq' (by simp [Variety.cls_one])

theorem stableRadius_le (x : X.Over v.const v.field) (l : 0 ≤ r) : v.stableRadius X r ≤ r :=
  csSup_le (stableRadius_nonempty l) (stableRadius_bound x l)

theorem stableRadius_le_dot (x : v.variety.Finite X) (l : 0 ≤ r) : v.stableRadius X r ≤ v.H ⬝ v.variety.cls X := by
  obtain rfl | p := l.eq_or_lt
  · exact (stableRadius_le x.over l).trans (H_dot_cls_nonneg X)
  refine stableRadius_le_of l fun c Y y T m h => le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨α, a, b⟩ := (h.and_eventually ((v.bogomolov (x.mul y)).rad_le m p e)).exists
  rw [Variety.cls_mul x y, dot_add] at b
  linarith

theorem stableRadius_le_of_covers (x : X.Over v.const v.field) (_ : Y.Over v.const v.field) (c : Sys.Covers v.const ε X Y) (l : 0 ≤ r) :
    v.stableRadius Y r ≤ v.stableRadius X r + ε * r := by
  refine stableRadius_le_of l fun a Z z T m h => sub_le_iff_le_add.1 (le_stableRadius x l z m (h.mp ((thin_pad m).mono fun α ⟨p, o⟩ h => ?_)))
  linarith [show v.rad α r _ ≤ v.rad α r _ + _ from ((c.mul_right z.over).mul_left o).rad_le p l]

theorem stableRadius_le_mul (x : X.Over v.const v.field) (y : Y.Over v.const v.field) (l : 0 ≤ r) : v.stableRadius X r ≤ v.stableRadius (X * Y) r := by
  simpa using stableRadius_le_of_covers (x.mul y) x (Sys.covers_mul v.rich x y) l

theorem stableRadius_mul (x : X.Over v.const v.field) (y : Y.Over v.const v.field) (l : 0 ≤ r) (m : 0 ≤ s) :
    v.stableRadius X r + v.stableRadius Y s ≤ v.stableRadius (X * Y) (r + s) := by
  obtain rfl | p := l.eq_or_lt
  · rw [zero_add, mul_comm]; linarith [stableRadius_le x l, stableRadius_le_mul y x m]
  obtain rfl | q := m.eq_or_lt
  · rw [add_zero]; linarith [stableRadius_le y m, stableRadius_le_mul x y l]
  refine le_sub_iff_add_le.1 <| stableRadius_le_of l fun c₁ Y₁ y₁ T₁ m₁ h₁ => le_sub_comm.1 <| stableRadius_le_of m fun c₂ Y₂ y₂ T₂ m₂ h₂ =>
    le_of_forall_pos_le_add fun ε e => ?_
  have e : 0 < ε / 4 := by positivity
  obtain ⟨T, t, w⟩ := v.exists_frame e
  obtain ⟨u, thin, add⟩ := v.radiiAdd (x.mul y₁.over) (y.mul y₂.over) t m₁ m₂ p q (lt_min e one_pos)
  obtain ⟨α₁, h₁, ⟨f₁, d₁⟩, u₁⟩ := (h₁.and_eventually ((thin_dot_pad_le m₁ e).and thin)).exists
  obtain ⟨α₂, h₂, ⟨f₂, d₂⟩, u₂⟩ := (h₂.and_eventually ((thin_dot_pad_le m₂ e).and thin)).exists
  suffices c₁ + c₂ - ε ≤ v.stableRadius (X * Y) (r + s) by linarith
  refine le_stableRadius (x.mul y) (add_nonneg l m) ((f₁.mul y₁).mul (f₂.mul y₂)) t ((add α₁ u₁ α₂ u₂ _ (.refl (f₂.over.mul (y.mul y₂.over)).source)
    (mul_le_of_le_one_left (Sys.rank_nonneg _) (min_le_right ..)) _ (.inl ⟨rfl, rfl⟩)).mono fun α h => ?_).frequently
  rw [show X * Y * (v.pad T₁ α₁ * Y₁ * (v.pad T₂ α₂ * Y₂)) = v.pad T₁ α₁ * (X * Y₁) * (v.pad T₂ α₂ * (Y * Y₂)) by ac_rfl,
    Variety.cls_mul (f₁.mul y₁) (f₂.mul y₂), Variety.cls_mul f₁ y₁, Variety.cls_mul f₂ y₂]
  simp only [dot_add]
  linarith [min_le_left (ε / 4) 1]

theorem eventually_rad_le_stableRadius (y : Y.Over v.const v.field) (m : T ∈ v.frames) (l : 0 < r) (e : 0 < ε) : ∀ᶠ α in thin G, ∀ Z : Sys Ω,
    Z.IsSub v.const (v.pad T α * Y) → ε * (v.pad T α * Y).rank ≤ Z.rank → v.rad α r Z ≤ v.stableRadius Z (r + r ^ 2 / (ε / 5)) + ε := by
  have p : 0 < ε / 5 := by positivity
  have l' : 0 ≤ r + r ^ 2 / (ε / 5) := by positivity
  obtain ⟨T₁, t, w⟩ := v.exists_frame p
  obtain ⟨u, thin, add⟩ := v.radiiAdd .one y t t m p l p
  obtain ⟨α₁, ⟨f, d⟩, ⟨κ₁, o₁⟩, u₁⟩ := ((thin_dot_pad_le t p).and ((thin_pad t).and thin)).exists
  filter_upwards [thin, thin_pad m] with α u₂ ⟨_, o⟩ Z sub share
  have pos := mul_pos e (o.mul y).pos
  have z := sub.over (o.mul y) (pos.trans_le share)
  refine sub_le_iff_le_add.1 (le_stableRadius z l' f t (Eventually.frequently ?_))
  filter_upwards [add α₁ u₁ α u₂ Z sub (by linarith) _ (.inr rfl), thin_pad t] with β h ⟨κ, o⟩
  rw [mul_one, mul_comm _ Z] at h
  linarith [show 0 ≤ v.rad α₁ (ε / 5) (v.pad T₁ α₁) from Sys.rad_nonneg κ₁ p.le,
    show v.rad β _ _ ≤ v.rad β _ _ + _ from (o.mul (z.mul o₁)).rad_le_add κ l' (le_add_of_nonneg_left p.le)]

theorem stableRadius_quot (n : v.const N) (a : v.field A) (a' : v.field A') (l : 0 ≤ r) :
    exc N A' * (r - v.stableRadius (sys N A') r) ≤ exc N A * (r - v.stableRadius (sys N A) r) + 2 * r * exc (N ⊓ A) A' := by
  have δ := mul_nonneg l (exc_nonneg (N ⊓ A) A')
  obtain z | q := (exc_nonneg N A').eq_or_lt
  · rw [← z]
    obtain z | p := (exc_nonneg N A).eq_or_lt
    · rw [← z]; linarith
    · linarith [mul_le_mul_of_nonneg_left (stableRadius_le (Sys.over_sys.2 ⟨n, a, p⟩) l) p.le]
  have x := Sys.over_sys.2 ⟨n, a', q⟩
  have rank := excess_le_add_inf₂ N A' A
  have crude : exc N A' * (r - v.stableRadius (sys N A') r) ≤ exc N A * r + 2 * r * exc (N ⊓ A) A' := by
    linear_combination r * rank + δ + mul_nonneg q.le (stableRadius_nonneg x l)
  obtain z | p := (exc_nonneg N A).eq_or_lt
  · simpa [← z] using crude
  rw [← sub_le_iff_le_add, ← div_le_iff₀' p, le_sub_comm]
  refine stableRadius_le_of l fun c Y y T m h => ?_
  rw [le_sub_comm, div_le_iff₀' p]
  obtain z | z := le_total c 0
  · linarith [mul_le_mul_of_nonneg_left z p.le]
  rw [sub_le_iff_le_add, ← le_div_iff₀' q, sub_le_comm]
  refine le_stableRadius x l y m (h.mp ((thin_pad m).mono fun α ⟨κ, o⟩ h => ?_))
  rw [mul_left_comm, add_assoc, rad] at h ⊢
  have cost := add_nonneg (H_dot_cls_nonneg (v := v) Y) T.width_pos.le
  generalize v.H ⬝ v.variety.cls Y + T.width = e at *
  have le : e ≤ r := by linarith [((Sys.over_sys.2 ⟨n, a, p⟩).mul (o.mul y.over)).rad_le κ l]
  rw [sub_add_eq_add_sub, sub_le_comm, le_div_iff₀' q]
  linarith [Sys.rad_mul_deficit_le n (o.mul y.over) κ l A A', mul_le_mul_of_nonneg_left h p.le, mul_le_mul_of_nonneg_left rank cost,
    mul_le_mul_of_nonneg_left le (exc_nonneg (N ⊓ A) A')]

theorem degLe_of_stableRadius (x : X.Over v.const v.field) (h : ∀ r > 0, v.stableRadius X r ≤ d) : v.DegLe X d := by
  refine ⟨x, fun {T r ε} m p e => ?_⟩
  by_contra! n
  linarith [h r p, le_stableRadius (c := d + ε) x p.le .one m (n.mono fun α h => by rw [mul_one, Variety.cls_one, dot_zero]; linarith)]

namespace Flat

theorem error_nonneg (z : v.Flat Z b η) : 0 ≤ η := by linarith [z.le_stableRadius, stableRadius_le (v := v) z.finite.over z.nonneg]

theorem mono (z : v.Flat Z b η) (l : η ≤ η') : v.Flat Z b η' := ⟨z.1, z.2, by linarith [z.3], by linarith [z.4]⟩

theorem const (z : Z.Over v.const v.const) : v.Flat Z 0 0 :=
  have f : v.variety.Finite Z := .const z
  ⟨le_rfl, f, by simp [v.variety.cls_const z], by simpa using stableRadius_nonneg (v := v) f.over le_rfl⟩

theorem mul (z : v.Flat Z b η) (z' : v.Flat Z' b' η') : v.Flat (Z * Z') (b + b') (η + η') :=
  ⟨add_nonneg z.1 z'.1, z.2.mul z'.2, by rw [Variety.cls_mul z.2 z'.2, dot_add]; linarith [z.3, z'.3],
    by linarith [z.4, z'.4, stableRadius_mul (v := v) z.2.over z'.2.over z.1 z'.1]⟩

theorem pow (z : v.Flat Z b η) (n : ℕ) : v.Flat (Z ^ n) (n * b) (n * η) := by
  induction n with
  | zero => simpa using const .one
  | succ n h => simpa [pow_succ, add_mul] using h.mul z

end Flat

theorem flat_pad (m : T ∈ v.frames) (f : S.Fits T α) (z : α ≠ 0) : v.Flat (v.pad T α) T.width (30 * S.bound * α.peak) := by
  have x : v.tower.Fits T α := ⟨m, f, Level.bot_fixes, z⟩
  have b := T.width_pos
  have p := mul_pos S.bound_pos (Divisor.peak_pos.2 z)
  obtain ⟨T₁, t, w⟩ := v.exists_frame p
  have h := Leaves.le_hull (v := v) (ι := Unit) (L := fun _ => T) (α := fun _ => α) v.tower.small p
    ⟨fun _ => m, fun _ => f, fun _ => x.fixes, fun _ => z⟩ rfl rfl (by simp) (mul_pos b p)
  refine ⟨b.le, x.finite, by linarith [show v.H ⬝ _ ≤ _ from v.tower.degree_le x.width], le_stableRadius x.over b.le .one t (Eventually.frequently ?_)⟩
  filter_upwards [h.filter_mono Level.thin_bot.ge, thin_pad t] with β h ⟨κ, o⟩
  have h := h T₁ t w (T.width ^ 2) (sq_nonneg _)
  simp only [Fintype.sum_unique, Fintype.prod_unique] at h
  rw [min_eq_left (by gcongr; linarith)] at h
  have c : _ ≤ _ * v.rad β _ _ := (o.mul x.over).hull_le_mul_rad κ b.le
  rw [one_div_mul_eq_div, one_div, div_inv_eq_mul] at c
  rw [mul_one, Variety.cls_one, dot_zero, w]
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left f.wide p.le]) b

theorem eventually_flat_pad {w : ℝ} (p : 0 < w) (e : 0 < η) : ∀ᶠ α in thin G, ∀ T ∈ v.frames, T.width = w → v.Flat (v.pad T α) w η := by
  filter_upwards [(v.thin_fits_all v.tower.small p).filter_mono Level.thin_bot.ge, (Level.thin_ne_zero ⊥).filter_mono Level.thin_bot.ge,
    (tendsto_peak_thin.const_mul (30 * S.bound)).eventually_le_const (u := η) (by simpa)] with α f z l T m h
  exact h ▸ (flat_pad m (f T m h) z).mono l

end SteinbergRankThree.Surface.Var
