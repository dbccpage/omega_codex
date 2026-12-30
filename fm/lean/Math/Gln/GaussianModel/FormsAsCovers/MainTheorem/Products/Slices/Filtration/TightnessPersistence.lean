import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Filtration.TightIntervals
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.RegularStepBound

noncomputable section
namespace FormsAsCovers.Summit.Products.Lat.Flight
open Grand.Limit Stage Finset

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {Δ : Deform F} {g g' t o : Point}
  {I J N T A B I' T' A' B' : W.Part} {w : Weight} {e τ τ' μ ν : ℝ} {z : W.Scalar t} {O O' : Set Point} {i : Dir}
local notation "𝐞" => Dir.by Dir.one 1
local notation "𝐟" => Dir.by Dir.two 1
set_option linter.unusedSectionVars false

theorem exists_unit (W : Stage F) (t) : ∃ z : W.Scalar (Dir.fast.by t), z.IsFixed :=
  ⟨_, Scalar.isFixed_monomial W ⟨_, fun n p => (F.fast.val_le (α := Pi.single 0 t) (t := t) (by simp) n p).trans_eq (by rw [F.deg_by]; rfl)⟩⟩

theorem lasts_mono (h : 𝒟.Lasts i μ g I J e) (a : ν ≤ μ) (b : e ≤ τ) : 𝒟.Lasts i ν g I J τ :=
  fun N n x y => by linarith [h n x y, mul_le_mul_of_nonneg_right a (excess_nonneg₃ g N I)]

theorem firm_four_mul_of_lasts (h : 𝒟.Lasts .one (3 * (d + 1))⁻¹ g I ⊤ e) : 𝒟.NoLowSlopeAbove g I (4 * (d + 1) * e) := fun N n l =>
  ((inv_mul_le_iff₀ (by positivity)).1 (lasts_mono (ν := (4 * (d + 1))⁻¹) h (by gcongr; norm_num) le_rfl n l le_top)).trans_eq (mul_add ..)

theorem lasts_congr (h : 𝒟.Lasts i μ g I J e) (a : 𝒟.Def g I) (b : 𝒟.Def g J) (l : I ≤ J) (s : Same g I I') (k : Sits g B J) : 𝒟.Lasts i μ g I' B e := fun N n x y => by
  have r : Same g (N ⊓ J ⊔ I) N := ⟨(Sits.of_le inf_le_left).sup_le (s.1.mono le_rfl x), ((Sits.of_le le_rfl).inf k).mono (le_inf le_rfl y) le_sup_left⟩
  rw [← r.exc s, ← (r.span _).exc (s.span _)]
  exact h ((n.inf b).sup a) le_sup_right (sup_le inf_le_right l)

theorem lasts_cut (h : 𝒟.Lasts i μ g J ⊤ e) (b : 𝒟.Def g J) (n : 𝒟.Def g N) : μ * exc g N (N ⊓ J) ≤ 𝒟.grow i g N - 𝒟.grow i g (N ⊓ J) + e := by
  have k := h (n.sup b) le_sup_right le_top
  rw [𝒟.span_sup, excess_sup_self₂, excess_sup_self₂, excess_eq_size_sub_size_inf g] at k
  rw [excess_eq_size_sub_size_of_le inf_le_left, 𝒟.grow_sub inf_le_left]
  exact k.trans (add_le_add (excess_mono₂ le_rfl (𝒟.span_mono _ inf_le_right) _) le_rfl)

theorem lasts_trans (h : 𝒟.Lasts i μ g I J e) (k : 𝒟.Lasts i μ g J ⊤ τ) (b : 𝒟.Def g J) (l : I ≤ J) : 𝒟.Lasts i μ g I ⊤ (e + τ) := fun N n x _ => by
  have a := h (n.inf b) (le_inf x l) inf_le_right
  have c := lasts_cut k b n
  rw [excess_eq_sub_of_le (le_inf x l) inf_le_left] at c
  linarith [𝒟.grow_sub x i g, 𝒟.grow_sub (le_inf x l) i g]

structure Follows (𝒟 : Family W) (z : W.Scalar t) (g g' : Point) (O : Set Point) (T I I' : W.Part) (τ : ℝ) : Prop where
  fine : 𝒟.IsFine
  eq : g + t = g'
  flat : t .slow = 0
  top : 𝒟.Def g T
  left : 𝒟.Def g I
  right : 𝒟.Def g' I'
  sits : Sits g I T
  le : z.endo.map I ≤ I'
  lag : ∀ o ∈ O, exc (g' + o) (𝒟.span o I') (z.endo.map (𝒟.span o I) ⊔ 𝒟.bot) ≤ τ
  leak : ∀ o ∈ O, exc (g + o) (𝒟.span o T ⊓ z.endo.comap 𝒟.bot) 𝒟.bot ≤ τ

namespace Follows
variable (h : Follows 𝒟 z g g' O T I I' τ)
include h

theorem row (o) : g' + o = g + o + t := by rw [← h.eq, add_right_comm]

theorem mono (l : τ ≤ τ') : Follows 𝒟 z g g' O T I I' τ' := { h with lag o m := (h.lag o m).trans l, leak o m := (h.leak o m).trans l }

theorem sup (n : 𝒟.Def g' N) (k : ∀ o ∈ O, exc (g' + o) (𝒟.span o N) (𝒟.span o I') ≤ τ) : Follows 𝒟 z g g' O T I (N ⊔ I') (2 * τ) := { h with
  right := n.sup h.right
  le := h.le.trans le_sup_right
  lag o m := (excess_triangle₃ _ _ (𝒟.span o I') _).trans (by rw [𝒟.span_sup, excess_sup_self₂]; linarith [k o m, h.lag o m])
  leak o m := by linarith [h.leak o m, (excess_nonneg₃ ..).trans (k o m)] }

theorem span (flat : o .slow = 0) (k : ∀ s ∈ O', o + s ∈ O) : Follows 𝒟 z (g + o) (g' + o) O' (𝒟.span o T) (𝒟.span o I) (𝒟.span o I') τ := by
  refine ⟨h.fine, (h.row o).symm, h.flat, h.top.span h.fine flat, h.left.span h.fine flat, h.right.span h.fine flat, (h.sits.span o).sup (.of_le le_rfl),
    h.fine.map_span_le (h.fine.scalar z) h.le o, fun s m => le_trans ?_ (h.lag _ (k s m)), fun s m => le_trans ?_ (h.leak _ (k s m))⟩ <;> rw [add_assoc]
  · exact (same_spans h.fine h.right rfl rfl).1.excess_le_excess₂ (.sup (h.row _ ▸ (same_spans h.fine h.left rfl rfl).2.map z) (.of_le le_rfl))
  · exact ((same_spans h.fine h.top rfl rfl).1.inf (.of_le le_rfl)).excess_le_excess₂ (.of_le le_rfl)

theorem upper (m : o ∈ O) : exc (g' + o) (𝒟.span o I') 𝒟.bot ≤ exc (g + o) (𝒟.span o I) 𝒟.bot + τ := by
  refine (excess_triangle₃ ..).trans ((add_le_add (h.lag o m) ?_).trans_eq (add_comm ..))
  rw [excess_sup_self₂, h.row]
  exact (excess_mono₂ le_rfl (z.map_le _) _).trans (z.excess_scalar_map_le ..)

theorem lower (m : o ∈ O) (s : Sits g J T) (l : z.endo.map J ≤ N) : exc (g + o) (𝒟.span o J) 𝒟.bot ≤ exc (g' + o) (𝒟.span o N) 𝒟.bot + τ := by
  refine (excess_mono₂ le_rfl (inf_le_right (a := z.endo.comap 𝒟.bot)) _).trans ?_
  rw [excess_inf_right₂, ← z.scalar_excess_map_eq_comap, h.row]
  exact add_le_add (excess_mono₂ (h.fine.map_span_le (h.fine.scalar z) l o) le_rfl _)
    (((((s.span o).sup (.of_le le_rfl)).inf (.of_le le_rfl)).excess_le_excess₂ (.of_le le_rfl)).trans (h.leak o m))

theorem len_le (m : 0 ∈ O) : exc g I 𝒟.bot ≤ exc g' I' 𝒟.bot + τ := by
  simpa only [add_zero, h.left.span_zero h.fine, h.right.span_zero h.fine] using h.lower m h.sits h.le

theorem le_comap (m : 0 ∈ O) (n : 𝒟.Def g' N) (l : N ≤ I') : exc g' N 𝒟.bot ≤ exc g (I ⊓ z.endo.comap N) 𝒟.bot + τ := by
  have a := h.upper m
  simp only [add_zero, h.left.span_zero h.fine, h.right.span_zero h.fine] at a
  have b := excess_mono₂ (le_refl I) (inf_le_right (a := z.endo.comap N) (b := 𝒟.bot)) g
  rw [excess_inf_right₂, ← z.scalar_excess_map_eq_comap, h.eq] at b
  linarith [excess_mono₂ h.le (le_refl N) g', excess_eq_sub_of_le (n.bot_le h.fine) l g']

theorem comap (n : 𝒟.Def g' N) : 𝒟.Def g (I ⊓ z.endo.comap N) := h.left.inf (.comap h.flat (h.fine.scalar z) h.left.has (h.eq ▸ n))

theorem lasts (k : Follows 𝒟 z g g' O T T T' τ) (zero : 0 ∈ O) (m : i.by 1 ∈ O) (p : μ ∈ Set.Icc 0 1) (l : 𝒟.Lasts i μ g I ⊤ e) (top : 𝒟.Lasts i μ g' T' ⊤ 0) :
    𝒟.Lasts i μ g' I' ⊤ (e + 4 * τ) := fun N n x _ => by
  have d := n.inf k.right
  have s : Same g (T ⊓ z.endo.comap (N ⊓ T') ⊔ I) (T ⊓ z.endo.comap (N ⊓ T')) := ⟨(Sits.of_le le_rfl).sup_le (((Sits.of_le le_rfl).inf h.sits).mono (le_inf le_rfl le_rfl)
    (le_inf inf_le_right (z.endo.gc.le_u (le_inf ((z.endo.gc.monotone_l inf_le_left).trans (h.le.trans x)) ((z.endo.gc.monotone_l inf_le_right).trans k.le))))), .of_le le_sup_left⟩
  have a := l ((k.comap d).sup h.left) le_sup_right le_top
  rw [← 𝒟.grow_sub le_sup_right, excess_eq_sub_of_le (h.left.bot_le h.fine) le_sup_right, s.exc (.refl _), Family.grow, (s.span _).exc (.refl _)] at a
  have b := lasts_cut top k.right n
  rw [excess_eq_sub_of_le (d.bot_le h.fine) inf_le_left] at b
  rw [← 𝒟.grow_sub x, excess_eq_sub_of_le (h.right.bot_le h.fine) x]
  simp only [Family.grow] at a b ⊢
  linarith [h.upper m, k.lower (J := T ⊓ z.endo.comap (N ⊓ T')) m (.of_le inf_le_left) (z.endo.gc.l_le inf_le_right), mul_le_mul_of_nonneg_left (h.len_le zero) p.1,
    mul_le_mul_of_nonneg_left (k.le_comap zero d inf_le_right) p.1, mul_le_mul_of_nonneg_right p.2 ((excess_nonneg₃ ..).trans (h.lag _ m))]

variable [fits : Δ.Fits 𝒟]

theorem φ_le (m : 𝐞 ∈ O) : Δ.φ 𝒟 g' I' ≤ Δ.φ 𝒟 g I + 2 * τ := by
  have zero {g} (p : 𝒟.Has g) : Δ.φ 𝒟 g 𝒟.bot = 0 := by simpa [Family.grow, 𝒟.span_bot] using Δ.abs_phi_sub_le_of_firm (.bot p) fits.reg.slopes.noLowSlopeAbove_bot
  obtain rfl := h.eq
  have b := Family.Def.bot h.right.has
  have op := h.fine.scalar z
  have a := Δ.φ_sub_le (h.left.map h.flat op) h.right
  rw [h.fine.span_map_sup op, 𝒟.span_bot] at a
  linarith [h.lag _ m, Δ.φ_map op h.flat h.left b, zero h.left.has, zero b.has, (excess_nonneg₃ ..).trans (Δ.le_φ_sub (.bot h.left.has) (h.comap b) ((h.comap b).bot_le h.fine))]

theorem taut (b : Follows 𝒟 z g g' O T B B' τ) (k : Follows 𝒟 z g g' O T T T' τ) (zero : 0 ∈ O) (one : 𝐞 ∈ O) (two : w.s = 0 ∨ 𝐟 ∈ O) (p : 0 ≤ w.l) (le : I' ≤ B')
    (firm : 𝒟.NoLowSlopeAbove g T 0) (firm' : 𝒟.NoLowSlopeAbove g' T' 0) (t : Taut Δ 𝒟 w g I B e) : Taut Δ 𝒟 w g' I' B' (2 * e + 12 * ((w.m + w.s + w.l) * τ)) := by
  have τp := (excess_nonneg₃ ..).trans (h.lag _ zero)
  have wide {x y : ℝ} (l : 𝐟 ∈ O → x ≤ y) : w.s * x ≤ w.s * y := two.elim (by simp [·]) fun m => mul_le_mul_of_nonneg_left (l m) w.s_nonneg
  have up {I I'} (h : Follows 𝒟 z g g' O T I I' τ) : value Δ 𝒟 w g' I' ≤ value Δ 𝒟 w g I + 2 * ((w.m + w.s + w.l) * τ) := by
    simp only [value, Family.grow]
    linarith [mul_le_mul_of_nonneg_left (h.φ_le (Δ := Δ) one) w.m_nonneg, wide h.upper, mul_le_mul_of_nonneg_left (h.len_le zero) p, mul_nonneg p τp, mul_nonneg w.s_nonneg τp]
  have down {N} (n : 𝒟.Def g' N) (x : I' ≤ N) (y : N ≤ B') : value Δ 𝒟 w g I ≤ value Δ 𝒟 w g' N + e + 10 * ((w.m + w.s + w.l) * τ) := by
    have a := t.least (b.comap n) (le_inf t.le (z.endo.gc.le_u (h.le.trans x))) inf_le_left
    have φ : Δ.φ 𝒟 g (B ⊓ z.endo.comap N) ≤ Δ.φ 𝒟 g' N + 10 * τ := by
      have defect {o} (m : o ∈ O) : 𝒟.defect z.endo g o 𝒟.bot T 𝒟.bot T' ≤ τ + τ := by rw [Family.defect, 𝒟.span_bot, ← k.row]; exact add_le_add (k.leak o m) (k.lag o m)
      obtain rfl := h.eq
      have s : exc _ (𝒟.span 𝐞 _) (𝒟.span 𝐞 _) ≤ 0 := ((b.sits.inf (.of_le (le_refl (z.endo.comap N)))).span 𝐞).sup (.of_le le_rfl)
      linarith [Δ.φ_comap (h.fine.scalar z) h.flat k.left k.right n firm firm' k.le, defect zero, defect one, Δ.φ_sub_le (k.comap n) (b.comap n)]
    simp only [value, Family.grow] at a ⊢
    linarith [mul_le_mul_of_nonneg_left φ w.m_nonneg, wide (b.lower (J := B ⊓ z.endo.comap N) · (b.sits.mono inf_le_left le_rfl) (z.endo.gc.l_le inf_le_right)),
      mul_le_mul_of_nonneg_left (b.le_comap zero n y) p, mul_nonneg p τp, mul_nonneg w.s_nonneg τp]
  exact ⟨h.right, b.right, le, fun N n x y => by linarith [up h, down n x y, t.nonneg], by linarith [up b, t.top, down h.right le_rfl le]⟩

end Follows

def mesh (q : ℕ) : Set Point := {o | ∃ a ≤ q, ∃ b ≤ 2 * q, grid q a b 0 = o}

theorem zero_mem_mesh (q) : 0 ∈ mesh q := ⟨0, q.zero_le, 0, Nat.zero_le _, grid_nil q⟩

theorem grow_compl (m : I ⊔ J ≤ B) (i g A) :
    𝒟.grow i g I + 𝒟.grow i g J ≤ 𝒟.grow i g A + 𝒟.grow i g B + exc (g + i.by 1) (𝒟.span (i.by 1) I ⊓ 𝒟.span (i.by 1) J) (𝒟.span (i.by 1) A) := by
  have k := (Sits.of_le (g := g + i.by 1) ((𝒟.span_sup ..).ge.trans (𝒟.span_mono (i.by 1) m))).size_le
  simp only [𝒟.grow_eq]
  generalize 𝒟.span (i.by 1) = S at *
  generalize g + i.by 1 = g at *
  linarith [size_mod g (S I) (S J), size_sub g (S I ⊓ S J) (S A), excess_nonneg₃ g (S A) (S I ⊓ S J)]

theorem tight_grow [Δ.Fits 𝒟] {l} (t : Δ.IsTight 𝒟 l g I J e) (n : 𝒟.Def g N) (j : 𝒟.Def g J) (a : I ≤ N) (b : N ≤ J) :
    exc (g + 𝐞) (𝒟.span 𝐞 J) (𝒟.span 𝐞 N) ≤ 2 * (l * exc g J N + 2 * e) := by
  rw [excess_eq_sub_of_le a b]; linarith [Δ.le_φ_sub n j b, t.top, t.least n a b]

theorem ready_row [fits : Δ.Fits 𝒟] {q M l κ m b} (r : Δ.Ready 𝒟 g q M l κ A B m e) (le : b ≤ 2 * q) :
    Taut Δ 𝒟 (θ r.one_le l) (g + grid q 0 b 0) (𝒟.span (grid q 0 b 0) A) (𝒟.span (grid q 0 b 0) B) e :=
  .of_isTight _ (r.rows b le) (r.left.isDef.span fits.fine (grid_flat ..)) (r.right.isDef.span fits.fine (grid_flat ..)) (𝒟.span_mono _ r.sum.le)

theorem ready_size [Δ.Fits 𝒟] {q M l κ m b} (r : Δ.Ready 𝒟 g q M l κ A B m e) (le : b ≤ 2 * q) :
    exc (g + grid q 0 b 0) (𝒟.span (grid q 0 b 0) B) (𝒟.span (grid q 0 b 0) A) ≤ m := r.size 0 q.zero_le b le

theorem follows {q v u} {z : W.Scalar (Dir.fast.by u)} (s : 𝒟.Still g q A B T v τ) (fine : 𝒟.IsFine) (l : u ≤ v) (unit : z.IsFixed) (eq : g + Dir.fast.by u = g')
    (m : I ∈ [𝒟.bot, A, B, T]) (h : 𝒟.Def g I) (k : Sits g I T) : Follows 𝒟 z g g' (mesh q) T I (𝒟.span (Dir.fast.by u) I) τ := by
  subst eq
  refine ⟨fine, rfl, rfl, s.isDef, h, h.span fine rfl, k, (map_le_span z I).trans le_sup_left, ?_, ?_⟩ <;> rintro _ ⟨a, x, b, y, rfl⟩
  · rw [spans_comm, add_right_comm]; exact (s.steady I m a x b y).onto z l unit
  · simpa only [𝒟.span_bot] using (s.steady 𝒟.bot (by simp) a x b y).into z l unit

end FormsAsCovers.Summit.Products.Lat.Flight
