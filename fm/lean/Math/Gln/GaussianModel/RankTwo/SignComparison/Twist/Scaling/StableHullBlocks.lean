import Gln.GaussianModel.RankTwo.SignComparison.Twist.Scaling.StableHullDegrees
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.BoundedLegs
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Frames.BezoutBound
import Gln.GaussianModel.RankTwo.Descent.DirectImage.AuxiliarySystems.FlatProducts

namespace RankTwoForms.Same.Twist.Scale
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology Points Heights Heights.ExactFrameFilter
open Bases (over_family)
open Descent (late blocksOf)

variable {Ω K : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {a b y Λ ε : ℝ}

section
variable {V : Variety Ω (Fin 2)} {d : Fin 2 → ℝ} {X Z : Sys Ω} {α : Type*} {F : Filter α} [F.IsCountablyGenerated] {B : α → Sys Ω}

theorem eventually_of_seq {P : α → Prop} (h : ∀ p : ℕ → α, Tendsto p (hyperfilter ℕ) F → ∀ᶠ n in hyperfilter ℕ, P (p n)) : ∀ᶠ p in F, P p := by
  by_contra no
  obtain ⟨p, t, no⟩ := exists_seq_forall_of_frequently (not_eventually.1 no)
  exact (h p (t.mono_left Nat.hyperfilter_le_atTop)).exists.elim no

omit [GaussianFoundations.Complete Ω] in
theorem tendsto_hull {Z} (z : V.family.Over Z) (p : 0 < y) (l : 0 ≤ Λ) :
    Tendsto (fun n => V.hull (Z n) (fun _ => y) Λ) (hyperfilter ℕ) (𝓝 (V.family.hullAt Z (fun _ => y) Λ)) :=
  (V.family.tendsto_lim (z.mono fun _ o => termHull_mem o p l)).congr (by simp [Stable.termHull])

theorem hull_le_mul (x : X.Over V.const V.field) (z : Z.Over V.const V.field) (p : ∀ i, 0 < d i) (l : 0 ≤ Λ) : V.hull Z d Λ ≤ V.hull (X * Z) d Λ := by
  obtain ⟨B, b⟩ := V.family.exists_box fun i => (p i).le
  have o := b.even.over.mul (over_family z)
  rw [hull_eq_family z b p l, hull_eq_family (x.mul z) b p l, mul_comm X]
  exact ((covers_mul o (over_family x)).hull_le (o.mul (over_family x)) o l).trans_eq (by rw [mul_assoc]; rfl)

variable (V d) in
structure Near (ζ ε : ℝ) (Z : Sys Ω) (Λ : ℝ) (W : Sys Ω) (κ : ℝ) : Prop where
  hull : |(W * Z).hull V.const (Λ * κ) / κ - V.hull Z d Λ| ≤ ε
  later : |V.hull (W * Z) (fun _ => ζ) Λ - V.hull Z d Λ| ≤ ε

variable (box : ∀ p : ℕ → α, Tendsto p (hyperfilter ℕ) F → V.family.Box (B ∘ p) d) (d0 : ∀ i, 0 < d i) (z : Z.Over V.const V.field) (l : 0 ≤ Λ) (e : 0 < ε)
include box d0 z l e

theorem le_hull_box (y0 : 0 < y) : ∀ᶠ p in F, ∀ D : Sys Ω, D.Over V.const V.field → V.hull Z d Λ - ε ≤ V.hull (D * (B p * Z)) (fun _ => y) Λ :=
  eventually_of_seq fun p t => by
    have o := (box p t).even.over.mul (over_family z)
    have k := (hull_eq_family z (box p t) d0 l).trans_le (hull_le_hullAt o (fun _ => y0) l)
    filter_upwards [(tendsto_hull o y0 l).eventually_const_le ((sub_lt_self _ e).trans_le k), o] with n h o D x
    exact h.trans (hull_le_mul x o (fun _ => y0) l)

theorem hull_box_le : ∀ᶠ ζ in 𝓝[>] 0, ∀ᶠ p in F, (B p * Z).Over V.const V.field ∧ ∀ D : Sys Ω, D.Over V.const V.field → (∀ i, ∀ Λ ≥ 0, (V.height i).tilt D Λ ≤ ζ) →
    V.hull (D * (B p * Z)) (fun _ => ζ) Λ ≤ V.hull Z d Λ + ε := by
  have curry {P : ℝ → α → Prop} (h : ∀ᶠ q in 𝓝[>] 0 ×ˢ F, P q.1 q.2) : ∀ᶠ y in 𝓝[>] 0, ∀ᶠ p in F, P y p := h.curry
  refine curry (eventually_of_seq fun q t => ?_)
  have o := (box _ t.snd).even.over.mul (over_family z)
  obtain ⟨η, η0, le⟩ := exists_pos_mul_lt (half_pos e) Λ
  have const : Tendsto (fun (c : ℝ) (_ : Fin 2) => c) (𝓝[>] 0) (𝓝[{a | ∀ i, 0 < a i}] 0) :=
    (continuous_pi fun _ => continuous_id).continuousWithinAt.tendsto_nhdsWithin fun _ p _ => p
  obtain ⟨c, h, p⟩ := ((((tendsto_hullAt o l).comp const).eventually_lt_const
    ((hull_eq_family z (box _ t.snd) d0 l).ge.trans_lt (lt_add_of_pos_right _ (half_pos e)))).and self_mem_nhdsWithin).exists
  obtain ⟨δ, δ0, drop⟩ := Bases.hull_mul_le_hull V η0
  filter_upwards [(tendsto_hull o p l).eventually_le_const h, t.fst (Ioc_mem_nhdsGT (mul_pos δ0 p)), o] with n h m o
  exact ⟨o, fun D x t => (drop (a := fun _ => c) o x (fun _ => m) (fun i Λ l => (t i Λ l).trans m.2) l).trans (by linarith)⟩

theorem eventually_near : ∀ᶠ ζ in 𝓝[>] 0, ∀ y > 0, ∀ᶠ p in F, ∀ ⦃O D κ t⦄, V.IsBaseAt t y (ζ / 2) ζ O κ → Sys.Over D V.const V.field →
    (∀ i, ∀ Λ ≥ 0, (V.height i).tilt D Λ ≤ ζ / 2) → D * (B p * Z) ∈ t → Near V d ζ ε Z Λ (O * D * B p) κ := by
  filter_upwards [hull_box_le box d0 z l (half_pos e), self_mem_nhdsWithin, ExactFrameFilter.small (· * Λ) (ε / 2)] with ζ h (ζ0 : 0 < ζ) small y y0
  filter_upwards [h, le_hull_box box d0 z l (half_pos e) y0, le_hull_box box d0 z l (half_pos e) ζ0] with p ⟨o, hi⟩ lo lo' O D κ t b x tilt m
  have := b.lower (a := fun _ => y) (x.mul o) (fun _ => ⟨y0, le_rfl⟩) l
  have := b.upper (a := fun _ => ζ) m (x.mul o) (fun _ => by linarith) l
  have := lo D x; have := lo' _ (b.over.mul x)
  have := hi D x fun i Λ l => (tilt i Λ l).trans (by linarith)
  have := hi _ (b.over.mul x) fun i Λ l => (Descent.Image.tilt_mul_le b.over x (b.tilt i) (tilt i) l).trans (add_halves _).le
  constructor <;> simp only [mul_assoc, abs_le] at * <;> constructor <;> linarith

end

variable (S) in
theorem box_blocksOf {A : ℝ} {p : ℕ → ℝ × ℝ} (t : Tendsto p (hyperfilter ℕ) (𝓝[>] 0 ×ˢ atTop)) (a0 : 0 < A) (b0 : 0 < b) :
    S.variety.family.Box (fun n => S.prod (blocksOf (p n) A b)) ![A, b] := by
  have pos (i) : 0 < ![A, b] i := by fin_cases i <;> simpa
  refine (S.box_members (𝓕 := S.variety.family) (fun _ => rfl) (m := fun i n => ![skew (p n).1 (p n).2, (skew (p n).1 (p n).2).mirror] i)
    (k := fun i n => ⌊![A, b] i / (p n).1⌋₊) (fun i => tendsto_nat_floor_atTop.comp (t.fst.inv_tendsto_nhdsGT_zero.const_mul_atTop (pos i)))
    fun i j => ?_).congr (.of_forall (by simp [blocksOf, blocks]))
  have h := (Leaf.Near.tendsto_floor_mul (pos i).le).comp t.fst
  by_cases e : j = i <;> simp only [e, ↓reduceIte]
  on_goal 1 => refine h.congr' ?_
  on_goal 2 => refine (h.div_atTop t.snd).congr' ?_
  all_goals
    filter_upwards [t.fst self_mem_nhdsWithin, t.snd.eventually_gt_atTop 0] with n (d : 0 < (p n).1) r
    fin_cases i <;> fin_cases j <;> simp [mul_div_assoc, d, r] at e ⊢

theorem frequently_near (a0 : 0 < a) (b0 : 0 < b) (e : 0 < ε) {ι : Type*} (t : Finset ι) {Z : ι → Sys (Fun K)} {Λ : ι → ℝ}
    (h : ∀ i ∈ t, (Z i).Over (var S f).const (var S f).field ∧ 0 ≤ Λ i) : ∀ᶠ ζ in 𝓝[>] 0, ∃ᶠ x in stages S,
      ∀ i ∈ t, Near (var S f) ![b, a] ζ ε (Z i) (Λ i) (sysOver S f (x.base S * S.prod (blocksOf (x.δ, x.r) b a))) x.κ := by
  classical
  filter_upwards [t.eventually_all.2 fun i m => eventually_near (V := var S f) (F := 𝓝[>] 0 ×ˢ atTop) (B := fun p => sysOver S f (S.prod (blocksOf p b a)))
    (fun p t => box_up (box_blocksOf S t b0 a0)) (by simp [a0, b0]) (h i m).1 (h i m).2 e, self_mem_nhdsWithin] with ζ near (ζ0 : 0 < ζ) no
  obtain ⟨w, no, w0, w1⟩ := ((Exact.exists_stage (S.toMap f) no).and (Exact.small (c := ζ / 4) (by positivity))).exists
  obtain ⟨η, ⟨σ, σ0, no⟩, -, e1⟩ := (no.and (Exact.small ζ0)).exists
  obtain ⟨z, no, z0, z1⟩ := (no.and (Exact.small (half_pos ζ0))).exists
  obtain ⟨δ, ⟨no, near⟩, δ0⟩ := ((no.and (t.eventually_all.2 fun i m => near i m _ (mul_pos σ0 z0)).curry).and self_mem_nhdsWithin).exists
  obtain ⟨r, ⟨no, near⟩, r1⟩ := ((no.and near).and (eventually_ge_atTop 1)).exists
  obtain ⟨O, κ, base, no⟩ := no (t.image fun i => sysOver S f (S.prod (blocks δ r ⌊w / δ⌋₊ ⌊w / δ⌋₊)) * (sysOver S f (S.prod (blocksOf (δ, r) b a)) * Z i))
  refine no fun i m => ?_
  rw [toMap_eq_sysOver] at base
  rw [Stage.base, sysOver_mul, sysOver_mul]
  refine near i m (base.mono le_rfl le_rfl z1 e1) ?_ (fun i Λ l => ?_) (Finset.mem_image_of_mem _ m) <;> rw [← toMap_eq_sysOver]
  · exact (S.toMap f).over_sys (S.over_prod _)
  · exact ((S.toMap f).tilt_sys i (S.over_prod _) l).trans_le ((S.tilt_prod _ i l).trans ((degree_blocks_le_two_mul δ0 r1 w0 i).trans (by linarith)))

end RankTwoForms.Same.Twist.Scale
