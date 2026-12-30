import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.SingleSlice.SubspaceValueBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.SingleSlice.FlandersInterval
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Filtration.FiltrationLengths

noncomputable section
namespace FormsAsCovers.Summit.Products.Lat.SingleSlice
open Grand.Limit Filter Topology Finset Stage Flight
open Order.Ideal (principal)
set_option linter.unusedSectionVars false

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W W' : Stage F} {𝒟 : Family W} {𝒟' : Family W'}
  {K : Rounding F.first} {K' : Rounding F.second} {E E' E'' : Stage F} {Δ : Deform F} {g o : Point}
  {A B Y : W.Part} {w : Weight} {R q : ℕ} {f : ℚ≥0} {C μ ν τ : ℝ} (b : Bridge 𝒟 R (Dir.fast.by (R * f)))

structure Inside (g : Point) (A B Y : W.Part) : Prop where
  left : 𝒟.Def g A
  right : 𝒟.Def g B
  roof : 𝒟.Def g b.roof
  le : A ≤ B
  isDef : 𝒟.Def g Y
  lower : A ≤ Y
  upper : Y ≤ b.roof ⊓ B ⊔ A

def rows (R : ℕ) (f : ℚ≥0) (q : ℕ) : Finset Point := image₂ (fun (n j : ℕ) => Dir.fast.by (n * f) + grid q 0 j 0) (Iic R) (Iic (2 * q))

theorem plain_rows (h : o ∈ rows R f q) : Plain o := by obtain ⟨_, -, _, -, rfl⟩ := mem_image₂.1 h; exact plain_row ..

def Light (g : Point) (q : ℕ) (B : W.Part) (C : ℝ) : Prop := mass 𝒟 g B ≤ C ∧ ∀ o ∈ rows R f q, mass 𝒟 (g + Dir.fast.by (R * f) + o) (𝒟.span o (b.moved B)) ≤ C

theorem exists_light (g q B) : ∃ C, Light b g q B C := ((eventually_ge_atTop _).and ((eventually_all_finset _).2 fun _ _ => eventually_ge_atTop _)).exists

variable (Δ) in
def score (w : Weight) (μ : ℝ) (g : Point) (q : ℕ) (Y : W.Part) : ℝ :=
  value Δ 𝒟 w g Y + μ * ∑ o ∈ rows R f q, value Δ 𝒟 w.up (g + Dir.fast.by (R * f) + o) (𝒟.span o (b.moved Y))

variable (Δ) in
structure Best (w : Weight) (g : Point) (q : ℕ) (A B Y : W.Part) (ν τ : ℝ) : Prop where
  le : value Δ 𝒟 w g Y ≤ value Δ 𝒟 w g (b.roof ⊓ B ⊔ A) + ν
  low : ∀ o ∈ rows R f q, IsLow Δ 𝒟 w (g + Dir.fast.by (R * f) + o) (𝒟.span o (b.moved A)) (𝒟.span o (b.moved Y)) τ

variable {b} [fits : Δ.Fits 𝒟]

theorem Inside.whole (h : Inside b g A B Y) : Inside b g A B (b.roof ⊓ B ⊔ A) := { h with isDef := (h.roof.inf h.right).sup h.left, lower := le_sup_right, upper := le_rfl }

theorem Inside.light (h : Inside b g A B Y) (k : Light b g q B C) : Light b g q Y C := have l := h.upper.trans (sup_le inf_le_right h.le)
  ⟨(mass_mono l).trans k.1, fun o m => (mass_mono (𝒟.span_mono _ (Flight.moved_mono l))).trans (k.2 o m)⟩

variable (Δ b) in
include fits in
theorem def_row (y : 𝒟.Def g Y) (m : o ∈ rows R f q) : 𝒟.Def (g + Dir.fast.by (R * f) + o) (𝒟.span o (b.moved Y)) := (Slices.moved_def b y).span fits.fine (plain_rows m).1

variable (Δ) in
theorem Inside.abs_score_sub_value_le (h : Inside b g A B Y) (k : Light b g q B C) (w) (p : 0 ≤ μ) :
    |score Δ b w μ g q Y - value Δ 𝒟 w g Y| ≤ #(rows R f q) * (w.up.norm * (2 * C)) * μ := by
  rw [score, add_sub_cancel_left, abs_mul, abs_of_nonneg p, mul_comm μ]
  exact mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun o m =>
    abs_value (def_row Δ b h.isDef m) ((h.light k).2 o m) w.up).trans_eq (nsmul_eq_mul ..))) p

variable (F) in
theorem exists_slack (R q) (f : ℚ≥0) (C : ℝ) (slope : 0 ≤ w.l) (νp : 0 < ν) (τp : 0 < τ) : ∃ μ > 0, ∃ t > 0, ∀ {W : Stage F} {𝒟 : Family W} {Δ : Deform F} [Δ.Fits 𝒟]
    {b : Bridge 𝒟 R (Dir.fast.by (R * f))} {g A B Y}, Inside b g A B Y → Light b g q B C →
      (∀ ⦃N⦄, Inside b g A B N → score Δ b w μ g q Y ≤ score Δ b w μ g q N + t) → Best Δ b w g q A B Y ν τ := by
  obtain ⟨μ, μp, hμ⟩ := pick (tiny (#(rows R f q) * (w.up.norm * (2 * C))) (show 0 < ν / 3 by positivity))
  have room : 0 < μ * τ / 4 := by positivity
  obtain ⟨ζ, ζp, hζ⟩ := pick (tiny (w.l * (R + 1)) room)
  obtain ⟨k, hk⟩ := exists_nat_gt (C / ζ)
  obtain ⟨t, tp, t₁, t₂, t₃⟩ := pick ((tiny 3 νp).and ((tiny 1 room).and (tiny (k * (R + 1) : ℕ) (half_pos τp))))
  refine ⟨μ, μp, t, tp, fun {W 𝒟 Δ fits b g A B Y} h light best => ⟨?_, fun o m => ?_⟩⟩
  · linarith [best h.whole, (abs_le.1 (h.abs_score_sub_value_le Δ light w μp.le)).1, (abs_le.1 (h.whole.abs_score_sub_value_le Δ light w μp.le)).2]
  have z := (plain_rows m).1
  have mono : Monotone (Slices.moved (Δ := Δ) (g := g) b) := fun _ _ l => Flight.moved_mono (b := b) l
  have le : (⟨A, h.left⟩ : Δ.At 𝒟 g) ≤ ⟨Y, h.isDef⟩ := h.lower
  have cover := ((Slices.isGeneral (Δ := Δ) (𝒟 := 𝒟) z rfl).coversAt (k := k) (ζ := ζ) (mono le)
    ((sub_le_self _ (excess_nonneg₃ ..)).trans_lt (((le_mass _).trans ((h.light light).2 o m)).trans_lt ((div_lt_iff₀ ζp).1 hk)))).comp le (Slices.span_mono z rfl)
    (fun i => Δ.map (b.op_γ i) h.left.has rfl rfl) fun I J => by simp only [Slices.le_iff, Slices.moved, Bridge.moved, iSup_sup, iSup_le_iff]; rfl
  refine low_iff.1 ((cover.low (w := w) (t := t) (e := τ / 2) ((Slices.span_mono z rfl).comp mono) le slope μp (fun ⟨N, n⟩ x y => ?_) (by linarith)).mono le_rfl (by linarith))
  have := best { h with isDef := n, lower := x, upper := le_trans (α := W.Part) y h.upper }
  let v N o := value Δ 𝒟 w.up (g + Dir.fast.by (R * f) + o) (𝒟.span o (b.moved N))
  have one := mul_le_mul_of_nonneg_left (single_le_sum (f := fun o => v Y o - v N o)
    (fun o m => sub_nonneg.2 (w.up_mono (Slices.span_mono (plain_rows m).1 rfl (mono y)))) m) μp.le
  change value Δ 𝒟 w g Y + μ * v Y o ≤ value Δ 𝒟 w g N + μ * v N o + t
  simp only [score, sum_sub_distrib, v] at this one ⊢; linarith only [this, one]

end FormsAsCovers.Summit.Products.Lat.SingleSlice
