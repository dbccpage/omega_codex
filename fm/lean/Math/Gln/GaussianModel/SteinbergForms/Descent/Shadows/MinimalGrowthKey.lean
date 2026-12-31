import Gln.GaussianModel.SteinbergForms.Descent.Shadows.BoundedSequences
import Gln.GaussianModel.SteinbergForms.Descent.Shadows.GradedSubmodules

noncomputable section
namespace SteinbergForms.Descent.Shadow.Probe
open GaussianFoundations Filter Topology

variable {Ω : ℕ → Lin} [∀ i, Tensor (Ω i)] {I Λ : Type} [DecidableEq I] [DecidableEq Λ] {X : Scene Ω I} (p : Probe Λ X) (l : Λ) (n : ℤ)
  {A E Q : Obj X} {a v m : ℕ → ℕ} {ε κ δ : ℝ}

abbrev move (m : ℕ → ℤ) : Probe Λ X := { p with j i := p.j i + Pi.single l (m i) }

structure Along (v : ℕ → ℕ) : Prop where
  window (R : ℝ) : ∀ᶠ i in X.𝒰, ∀ m : ℤ, |(m : ℝ)| ≤ R * v i → (p.K i).Exact (p.j i + Pi.single l m) l
  good (m : ℕ → ℤ) (R : ℝ) : (∀ᶠ i in X.𝒰, |(m i : ℝ)| ≤ R * v i) → (p.move l m).Good

abbrev Rays (E : Obj X) : Type := ∀ i, Ray (value (p.K i) (E.cx i)) l (p.j i) n p.S

variable {p l n}

def size (a : ℕ → ℕ) : p.Rays l n E → ℝ := limRank X.𝒰 fun i U => p.c i * U.rank (a i)

def push (f : A.Hom E) : p.Rays l n A → p.Rays l n E := Pi.map fun i => Ray.push (onMap _ (f i))

def pull (f : A.Hom E) : p.Rays l n E → p.Rays l n A := Pi.map fun i => Ray.pull (onMap _ (f i))

theorem push_comp (f : A.Hom E) (g : E.Hom Q) (U : p.Rays l n A) : push (g.comp f) U = push g (push f U) := funext fun _ => Ray.push_comp ..

theorem pull_comp (f : A.Hom E) (g : E.Hom Q) (U : p.Rays l n Q) : pull (g.comp f) U = pull f (pull g U) := funext fun _ => Ray.pull_comp ..

theorem pull_inr (f : A.Hom E) : pull f.inr ⊥ = push f (⊤ : p.Rays l n A) := funext fun _ => Ray.pull_inr _

theorem push_ofFibre (f : A.Hom E) : push f.ofFibre ⊤ = pull f (⊥ : p.Rays l n E) := funext fun _ => Ray.push_ofFibre _

def IsImage (U : p.Rays l n E) : Prop := ∃ (A : Obj X) (f : A.Hom E), push f ⊤ = U

theorem isImage_kernel (f : A.Hom E) : IsImage (pull f (⊥ : p.Rays l n E)) := ⟨_, _, push_ofFibre f⟩

theorem IsImage.push {U : p.Rays l n A} (h : IsImage U) (f : A.Hom E) : IsImage (push f U) :=
  let ⟨_, g, e⟩ := h; ⟨_, f.comp g, by rw [push_comp, e]⟩

theorem IsImage.pull {U : p.Rays l n E} (h : IsImage U) (f : A.Hom E) : IsImage (pull f U) := by
  obtain ⟨_, g, rfl⟩ := h
  rw [← pull_inr, ← pull_comp]; exact isImage_kernel _

theorem isImage_top : IsImage (⊤ : p.Rays l n E) := ⟨E, fun _ => .id _, funext fun _ => Ray.push_id⟩

theorem isImage_bot : IsImage (⊥ : p.Rays l n E) := ⟨E, fun _ => .zero _ _, le_bot_iff.1 fun _ _ =>
  sup_le (Lin.Sub.map_le_iff.2 fun _ _ => by simp [onMap_zero]) le_rfl⟩

variable (p l n E) in
def images : Sublattice (p.Rays l n E) where
  carrier := {U | IsImage U}
  supClosed' U u := by
    rintro _ ⟨_, f, rfl⟩
    rw [← pull_inr, ← show pull f.inr (push f.inr U) = U ⊔ pull f.inr ⊥ from funext fun _ => Ray.pull_push ..]; exact (IsImage.push u _).pull _
  infClosed' := by
    rintro _ ⟨_, f, rfl⟩ U u
    rw [← show push f (pull f U) = push f ⊤ ⊓ U from funext fun _ => Ray.push_pull ..]; exact (IsImage.pull u _).push _

namespace Along

theorem mono (h : p.Along l v) (C : ℝ) (le : ∀ᶠ i in X.𝒰, (a i : ℝ) ≤ C * v i) : p.Along l a :=
  have k (R : ℝ) : ∀ᶠ i in X.𝒰, R * a i ≤ |R| * C * v i := le.mono fun i h => by grw [mul_assoc, ← h, ← le_abs_self]
  ⟨fun R => ((k R).and (h.window _)).mono fun _ h _ b => h.2 _ (b.trans h.1), fun m R b => h.good m _ ((b.and (k R)).mono fun _ h => h.1.trans h.2)⟩

variable (h : p.Along l a)
include h

theorem zero : p.Along l 0 := h.mono 0 (by simp)

theorem now : (p.move l (a ·)).Good := h.good _ 1 (by simp)

theorem areRanks : AreRanks X.𝒰 fun i (U : Ray (value (p.K i) (E.cx i)) l (p.j i) n p.S) => p.c i * U.rank (a i) :=
  ⟨fun i => ⟨by simp [(Ray.isRank _).bot], fun l => by grw [(Ray.isRank _).mono l], fun _ _ => by rw [← mul_add, (Ray.isRank _).modular, mul_add]⟩,
    _, (h.now.tame n E).congr fun i => congrArg _ (Ray.rank_top (F := value (p.K i) (E.cx i)) _).symm⟩

theorem tendsto (U : p.Rays l n E) : Tendsto (fun i => p.c i * (U i).rank (a i)) X.𝒰 (𝓝 (size a U)) := h.areRanks.tendsto U

theorem isRank : IsRank (size a : p.Rays l n E → ℝ) := h.areRanks.isRank

theorem isLinear (f : A.Hom E) : IsLinear (size a : p.Rays l n A → ℝ) (size a) (push f) (pull f) :=
  h.areRanks.isLinear h.areRanks fun i => ⟨Ray.gc _, fun _ _ => by rw [← mul_add, (Ray.isLinear ..).exact, mul_add]⟩

end Along

theorem size_top (a) : size a (⊤ : p.Rays l n E) = (p.move l (a ·)).h n E := congrArg (limUnder _) (funext fun _ => congrArg _ (Ray.rank_top _))

theorem size_push (a) (f : A.Hom E) : size a (push f (⊤ : p.Rays l n A)) = (p.move l (a ·)).rank n f := rfl

namespace Along
variable (h : p.Along l a) (large : Tendsto (fun i => (a i : ℝ)) X.𝒰 atTop)
include h large

theorem after (h' : p.Along l m) (le : ∀ i, a i ≤ m i) (t : Tendsto (fun i => (a i / m i : ℝ)) X.𝒰 (𝓝 ε)) (U : p.Rays l n E) :
    (1 - ε) * size 0 U - size a U ≤ ε * (p.move l (m ·)).h (n - 1) E ∧
      size a (⊤ : p.Rays l n E) - size a U - (1 - ε) * (size 0 (⊤ : p.Rays l n E) - size 0 U) ≤ ε * (p.move l (m ·)).h n E := by
  have r := h.zero.tendsto (n := n) (E := E); have s := h.tendsto (n := n) (E := E)
  refine ⟨le_of_tendsto_of_tendsto (((t.const_sub 1).mul (r U)).sub (s U)) (t.mul (h'.now.tame ..)) ?_,
    le_of_tendsto_of_tendsto (((s ⊤).sub (s U)).sub ((t.const_sub 1).mul ((r ⊤).sub (r U)))) (t.mul (h'.now.tame ..)) ?_⟩
  all_goals
    filter_upwards [h'.window 1, large.eventually_gt_atTop 0] with i w z
    replace z := z.trans_le (Nat.cast_le.2 (le i))
    have := (U i).after (fun m b => exact_value (w m b) _) (le i) (one_mul _).ge
    refine le_of_mul_le_mul_left ?_ z
  · exact le_of_eq_of_le (by simp only [Pi.zero_apply]; field_simp) ((mul_le_mul_of_nonneg_left this.1 (p.c i).coe_nonneg).trans_eq (by field_simp))
  · exact le_of_eq_of_le (by simp only [Pi.zero_apply, Pi.top_apply]; field_simp)
      ((mul_le_mul_of_nonneg_left this.2 (p.c i).coe_nonneg).trans_eq (by field_simp))

omit large in
theorem before (h' : p.Along l m) (z : ∀ᶠ i in X.𝒰, (0 : ℝ) < m i) (t : Tendsto (fun i => (a i / m i : ℝ)) X.𝒰 (𝓝 ε)) (U : p.Rays l n E) :
    (1 + ε) * size 0 U - size a U ≤ ε * (p.move l (-m ·)).h n E ∧
      size a (⊤ : p.Rays l n E) - size a U - (1 + ε) * (size 0 (⊤ : p.Rays l n E) - size 0 U) ≤ ε * (p.move l (-m ·)).h (n + 1) E := by
  have r := h.zero.tendsto (n := n) (E := E); have s := h.tendsto (n := n) (E := E)
  have g := (h'.good (-m ·) 1 (by simp)).tame
  refine ⟨le_of_tendsto_of_tendsto (((t.const_add 1).mul (r U)).sub (s U)) (t.mul (g ..)) ?_,
    le_of_tendsto_of_tendsto (((s ⊤).sub (s U)).sub ((t.const_add 1).mul ((r ⊤).sub (r U)))) (t.mul (g ..)) ?_⟩
  all_goals
    filter_upwards [h.window 1, h'.window 1, z] with i w w' z
    have := (U i).before (m := m i) (a := a i) (N := max _ _) (fun m b => exact_value ((le_max_iff.1 b).elim (w m) (w' m)) _) (by simp) (by simp)
    refine le_of_mul_le_mul_left ?_ z
  · exact le_of_eq_of_le (by simp only [Pi.zero_apply]; field_simp; ring) ((mul_le_mul_of_nonneg_left this.1 (p.c i).coe_nonneg).trans_eq (by field_simp))
  · exact le_of_eq_of_le (by simp only [Pi.zero_apply, Pi.top_apply]; field_simp; ring)
      ((mul_le_mul_of_nonneg_left this.2 (p.c i).coe_nonneg).trans_eq (by field_simp))

theorem exists_time (n) (k0 : 0 ≤ κ) (k1 : κ ≠ 1) : ∃ (q : Probe Λ X) (n' : ℤ), q.Good ∧ ∀ E (U : p.Rays l n E),
    κ * size 0 U - size a U ≤ |κ - 1| * q.h n' E ∧
      size a (⊤ : p.Rays l n E) - size a U - κ * (size 0 (⊤ : p.Rays l n E) - size 0 U) ≤ |κ - 1| * q.h (n' + 1) E := by
  have pos := abs_sub_pos.2 k1
  have t := (tendsto_nat_ceil_mul_div_atTop (inv_pos.2 pos).le).comp large
  have z := large.eventually_gt_atTop 0
  have h' : p.Along l fun i => ⌈|κ - 1|⁻¹ * a i⌉₊ :=
    h.mono _ (((t.eventually_le_const (lt_add_one _)).and z).mono fun _ h => (div_le_iff₀ h.2).1 h.1)
  replace t := t.inv₀ (inv_pos.2 pos).ne'
  simp only [Function.comp, inv_div, inv_inv] at t
  obtain k | k := k1.lt_or_gt
  · have e : |κ - 1| = 1 - κ := by grind
    refine ⟨_, n - 1, h'.now, fun E U => ?_⟩
    simpa only [sub_add_cancel, show 1 - |κ - 1| = κ by linarith] using h.after large h' (fun i => Nat.cast_le.1 <|
      (le_mul_of_one_le_left (a i).cast_nonneg ((one_le_inv₀ pos).2 (by linarith))).trans (Nat.le_ceil _)) t U
  refine ⟨_, n, h'.good (fun i => -⌈|κ - 1|⁻¹ * a i⌉₊) 1 (by simp), fun E U => ?_⟩
  simpa only [show 1 + |κ - 1| = κ by grind] using h.before h' (z.mono fun i z => by positivity) t U

theorem exists_least (n E) (k0 : 0 ≤ κ) (d : 0 < δ) :
    ∃ Y : p.Rays l n E, IsImage Y ∧ ∀ U : p.Rays l n E, size a Y - κ * size 0 Y ≤ size a U - κ * size 0 U + δ := by
  wlog k1 : κ ≠ 1 generalizing κ δ
  · obtain ⟨η, e, small⟩ := exists_pos_mul_lt (half_pos d) (size 0 (⊤ : p.Rays l n E))
    obtain ⟨Y, y, m⟩ := this (κ := κ + η) (by positivity) (half_pos d) (by grind)
    exact ⟨Y, y, fun U => by linear_combination m U + small + η * (h.zero.isRank.nonneg U + h.zero.isRank.mono (le_top (a := Y)))⟩
  obtain ⟨q, n', g, b⟩ := h.exists_time large n k0 k1
  obtain ⟨η, e, small⟩ := exists_pos_mul_lt (half_pos d) |κ - 1|
  obtain ⟨Q, f, x, y⟩ := g.gap n' E e
  refine ⟨_, isImage_kernel f, fun U => ?_⟩
  have up := (b _ (push f U)).1
  have low := (b _ (pull f.ofFibre U)).2
  rw [(h.isLinear f).push h.isRank, (h.zero.isLinear f).push h.zero.isRank] at up
  rw [(h.isLinear _).pull, (h.zero.isLinear _).pull, push_ofFibre, h_shift, add_neg_cancel_right, sup_comm] at low
  linear_combination up + low + |κ - 1| * (x + y) + 2 * small - h.isRank.modular U (pull f ⊥) + κ * h.zero.isRank.modular U (pull f ⊥)

theorem nearly (n E) : Nearly (size 0) (size a) (p.images l n E) := by
  refine ⟨h.zero.isRank, h.isRank, isImage_bot, isImage_top, ?_⟩
  rintro ε e _ ⟨C, c, rfl⟩ D d le κ k
  obtain ⟨δ, pos, rfl⟩ : ∃ δ > 0, (κ + 2) * δ = ε := ⟨ε / (κ + 2), by positivity, by field_simp⟩
  have s := h.zero.now.tame; have t := h.now.tame
  obtain ⟨B, b, low, onto⟩ := h.zero.now.exists_onto n C pos
  obtain ⟨_, f, e⟩ := IsImage.push d (c.comp b).inr
  obtain ⟨Q, q, x, y⟩ := h.now.gap (n + -1) f.cone pos
  obtain ⟨Y, m, min⟩ := h.exists_least large n ((q.comp f.inr).cone.shift (-1)) k pos
  have gc {A E : Obj X} (f : A.Hom E) := (h.isLinear (n := n) f).gc
  obtain ⟨x, y, z⟩ := cut_between h.zero.isRank h.isRank h.zero.isRank h.isRank h.zero.isRank h.isRank (h.zero.isLinear (c.comp b).inr) (h.isLinear _)
    (h.zero.isLinear (q.comp f.inr).ofFibre) (h.isLinear _) k le (by rw [pull_inr, push_comp]; exact (gc c).monotone_l le_top)
    (by rw [pull_inr, size_push, size_push]; linarith [s.le_comp n b c])
    (by rw [size_top, size_push]; linarith [s.h_cone n (c.comp b), s.rank_inr n (c.comp b), s.rank_nonneg (n + 1) (c.comp b)])
    (by rw [← e, ← pull_inr f, push_ofFibre, pull_comp]; exact (gc _).monotone_u bot_le)
    (by
      have := t.h_cone (n + -1) q
      rw [neg_add_cancel_right] at this
      rw [← e, size_push, size_push, t.rank_ofFibre]; linarith [t.le_comp n f.inr q, t.rank_inr n f, t.le_target (n + -1) q])
    (by
      rw [(h.isLinear _).pull, sup_bot_eq, h.isRank.bot, size_top, size_push, h_shift, t.h_cone, neg_add_cancel_right, t.rank_ofFibre]
      linarith [t.rank_nonneg (n + -1) (q.comp f.inr)]) min
  exact ⟨_, (m.push _).pull _, x.trans (by nlinarith), y.trans (by nlinarith), z⟩

end Along
end SteinbergForms.Descent.Shadow.Probe
