import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Basic
import Gln.GaussianModel.MaassForms.Variety.Roof.Gluing

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y X' Y' Z V : ∀ n, Sys (Ω n)} {ξ η : 𝓕.Cl} {ε δ : ℝ} {a : ι → ℝ} {k l : I → ℕ} {m : ℕ}

namespace Roofs

def bundle (k : I → ℕ) : (∀ n, Sys (Ω n)) →* ∀ n, Sys (Ω n) where
  toFun X n := X n ^ k n
  map_one' := funext fun _ => one_pow _
  map_mul' _ _ := funext fun _ => mul_pow ..

theorem bundle_def (k) (X : ∀ n, Sys (Ω n)) : (fun n => X n ^ k n) = bundle k X := rfl

theorem bundle_mul (k l) (X : ∀ n, Sys (Ω n)) : bundle (k * l) X = bundle l (bundle k X) := funext fun _ => pow_mul ..

theorem bundle_smul (m : ℕ) (k) (X : ∀ n, Sys (Ω n)) : bundle (m • k) X = bundle k X ^ m := funext fun _ => pow_mul' ..

theorem tendsto_smul_slow (𝓕 : Varieties Ω ι) (p : 0 < m) : Tendsto (m • ·) 𝓕.slow 𝓕.slow :=
  tendsto_comp_slow (φ := (m * ·)) (fun _ => Nat.mul_pos p) (tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ p) tendsto_id)

theorem eventually_scale (P : Varieties Ω ι → (I → ℕ) → Prop) (h : ∀ᶠ k in 𝓕.slow, P (𝓕.scale k) k) :
    ∀ᶠ k in 𝓕.slow, ∀ᶠ l in 𝓕.slow, P ((𝓕.scale k).scale l) (k * l) := by
  filter_upwards [slow_mul h, slow_pos] with k h p
  filter_upwards [h, slow_pos] with l h q
  rwa [𝓕.scale_scale p q]

theorem frequently_scale_smul (P : Varieties Ω ι → (I → ℕ) → Prop) (m0 : 0 < m)
    (h : ∃ᶠ k in 𝓕.slow, ∃ᶠ l in 𝓕.slow, P ((𝓕.scale (m • k)).scale l) (k * l)) : ∃ᶠ k in 𝓕.slow, P (𝓕.scale (m • k)) k :=
  frequently_slow_of_mul <| h.mp <| slow_pos.mono fun k p h => h.mp <| slow_pos.mono fun l q h => by
    rwa [𝓕.scale_scale (k := m • k) (fun n => Nat.mul_pos m0 (p n)) q, smul_mul_assoc] at h

theorem frequently_scale (P : Varieties Ω ι → (I → ℕ) → Prop) (h : ∃ᶠ k in 𝓕.slow, ∃ᶠ l in 𝓕.slow, P ((𝓕.scale k).scale l) (k * l)) :
    ∃ᶠ k in 𝓕.slow, P (𝓕.scale k) k := by
  simpa only [one_smul] using frequently_scale_smul (𝓕 := 𝓕) P one_pos (by simpa only [one_smul] using h)

structure Lifts (𝓕 : Varieties Ω ι) (k : I → ℕ) (X : ∀ n, Sys (Ω n)) : Prop where
  even : (𝓕.scale k).Even (bundle k X) (𝓕.deg X)
  cls : (𝓕.scale k).cls (bundle k X) = 𝓕.up k (𝓕.cls X)

theorem Lifts.rational (h : Lifts 𝓕 k X) : (𝓕.scale k).Rational (bundle k X) := h.even.rational
theorem Lifts.deg (h : Lifts 𝓕 k X) : (𝓕.scale k).deg (bundle k X) = 𝓕.deg X := h.even.deg_eq

theorem lifts (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, Lifts 𝓕 k X := (x.slow.and (up_cls x)).mono fun _ h => ⟨h.1, h.2.symm⟩

theorem lift_rulings (𝓕 : Varieties Ω ι) : ∀ᶠ k in 𝓕.slow, 𝓕.up k 𝓕.rulings = (𝓕.scale k).rulings :=
  (eventually_all.2 𝓕.up_ruling).mono fun k h => by simp only [rulings, map_sum, h]

theorem roots (x : 𝓕.Rational X) (p : 0 < m) : ∀ᶠ k in 𝓕.slow, (𝓕.scale (m • k)).Even (bundle k X) ((m : ℝ)⁻¹ • 𝓕.deg X) ∧
    (𝓕.scale (m • k)).cls (bundle k X) = (m : ℝ)⁻¹ • 𝓕.up (m • k) (𝓕.cls X) := by
  filter_upwards [(tendsto_smul_slow 𝓕 p).eventually (x.slow_ray.and (lifts x)), slow_pos] with k ⟨r, u⟩ q
  have e : (𝓕.scale (m • k)).Even (bundle k X) _ := r k (m : ℝ)⁻¹ (tendsto_const_nhds.congr fun n => by have := q n; simp; field_simp)
  exact ⟨e, by rw [← u.cls, bundle_smul, cls_pow e.rational, inv_smul_smul₀ (by positivity)]⟩

theorem lift_moving {c : 𝓕.Chow} (m : Moving c) : ∀ᶠ k in 𝓕.slow, Moving (𝓕.upChow k c) := by
  induction m with
  | one => exact .of_forall fun _ => by simpa using .one
  | of h => exact h.up.mono fun _ h => by simpa using .of h
  | add _ _ a b => exact (a.and b).mono fun _ h => by simpa using h.1.add h.2
  | mul _ _ a b => exact (a.and b).mono fun _ h => by simpa using h.1.mul h.2
  | smul t _ a => exact a.mono fun _ h => by simpa using h.smul t

theorem cls_box {b : ℝ} (v : 𝓕.Box V fun _ => b) : 𝓕.cls V = b • 𝓕.rulings := by rw [v.cls_eq, rulings, Finset.smul_sum]

theorem smul_rulings_le (l : ε ≤ δ) : ε • 𝓕.rulings ≤ δ • 𝓕.rulings := smul_le_smul_of_nonneg_right l 𝓕.nef_rulings.nonneg

def Reaches (𝓕 : Varieties Ω ι) (ε : ℝ) (X Y : ∀ n, Sys (Ω n)) : Prop := ∃ᶠ k in 𝓕.slow, (𝓕.scale k).Roof ε (bundle k X) (bundle k Y)

theorem Reaches.of_frequently (h : ∃ᶠ k in 𝓕.slow, Reaches (𝓕.scale k) ε (bundle k X) (bundle k Y)) : Reaches 𝓕 ε X Y :=
  frequently_scale (fun 𝓖 k => 𝓖.Roof ε (bundle k X) (bundle k Y)) (by simp only [bundle_mul]; exact h)

theorem precedes_iff : 𝓕.Precedes X Y ↔ ∀ ε > 0, ∀ᶠ k in 𝓕.slow, Reaches (𝓕.scale k) ε (bundle k X) (bundle k Y) :=
  forall₂_congr fun _ _ => eventually_congr <| slow_pos.mono fun k p => frequently_congr <| slow_pos.mono fun l q => by
    rw [𝓕.scale_scale p q, ← bundle_mul, ← bundle_mul]; rfl

end Roofs

namespace Varieties
open Roofs

theorem Roof.mono (h : 𝓕.Roof ε X Y) (l : ε ≤ δ) : 𝓕.Roof δ X Y :=
  h.imp fun _ ⟨r, i, j, c⟩ => ⟨r, i, j, c.trans (add_le_add le_rfl (smul_rulings_le l))⟩

theorem Roof.cls_le (h : 𝓕.Roof ε X Y) (x : 𝓕.Over X) : 𝓕.cls X ≤ 𝓕.cls Y + ε • 𝓕.rulings :=
  h.elim fun _ ⟨r, i, _, c⟩ => (i.cls_le x r).trans c

theorem Incl.roof_zero_of_incl (h : 𝓕.Incl X Y) (y : 𝓕.Rational Y) : 𝓕.Roof 0 X Y := ⟨Y, y, h, .refl y.over, by simp⟩

theorem Roof.of_mul_left (h : 𝓕.Roof ε (X * Z) Y) (x : 𝓕.Over X) (z : 𝓕.Over Z) : 𝓕.Roof ε X Y :=
  h.imp fun _ ⟨r, i, j, c⟩ => ⟨r, (incl_mul x z).trans i x (x.mul z) r.over, j, c⟩

theorem Roof.of_mul_right (h : 𝓕.Roof ε X (Y * Z)) (y : 𝓕.Rational Y) (z : 𝓕.Rational Z) (l : 𝓕.cls Z ≤ δ • 𝓕.rulings) : 𝓕.Roof (δ + ε) X Y :=
  h.imp fun _ ⟨r, i, j, c⟩ => ⟨r, i, (incl_mul y.over z.over).trans j y.over (y.mul z).over r.over, by
    grw [c, cls_mul y z, l, add_smul, add_assoc]⟩

theorem Roof.slow (h : 𝓕.Roof ε X Y) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) :
    ∀ᶠ k in 𝓕.slow, (𝓕.scale k).Roof ε (fun n => X n ^ k n) fun n => Y n ^ k n := by
  obtain ⟨R, r, i, j, c⟩ := h
  filter_upwards [lifts r, lifts y, i.slow x.over r.over, j.slow y.over r.over, up_mono c, lift_rulings 𝓕] with k r y i j c o
  exact ⟨_, r.rational, i, j, by simpa only [bundle_def, r.cls, y.cls, map_add, map_smul, o] using c⟩

theorem Roof.trans (h : 𝓕.Roof ε X Y) (h' : 𝓕.Roof δ Y Z) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (z : 𝓕.Rational Z) : 𝓕.Roof (ε + δ) X Z := by
  obtain ⟨R, r, i, j, c⟩ := h
  obtain ⟨R', r', i', j', c'⟩ := h'
  obtain ⟨P, p, u, v, l⟩ := exists_pushout j i' y.over r r'
  refine ⟨P, p, i.trans u x.over r.over p.over, j'.trans v z.over r'.over p.over, le_of_add_le_add_right (l.trans ?_)⟩
  exact (add_le_add c c').trans_eq (by module)

theorem Roof.mul_right (h : 𝓕.Roof ε X Y) (y : 𝓕.Rational Y) (z : 𝓕.Rational Z) : 𝓕.Roof ε (X * Z) (Y * Z) := by
  obtain ⟨R, r, i, j, c⟩ := h
  exact ⟨_, r.mul z, i.mul_right z.over, j.mul_right z.over, by grw [cls_mul r z, cls_mul y z, c, add_right_comm]⟩

theorem Roof.root (h : 𝓕.Roof (m * ε) (X ^ m) (Y ^ m)) (p : 0 < m) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : Reaches 𝓕 ε X Y := by
  obtain ⟨R, r, i, j, c⟩ := h
  rw [cls_pow y, mul_smul, ← smul_add, ← inv_smul_le_iff_of_pos (by positivity)] at c
  refine (tendsto_smul_slow 𝓕 p).frequently (Eventually.frequently ?_)
  filter_upwards [roots r p, i.slow (x.pow m).over r.over, j.slow (y.pow m).over r.over,
    (tendsto_smul_slow 𝓕 p).eventually ((lifts y).and ((up_mono c).and (lift_rulings 𝓕)))] with k r i j ⟨y, c, o⟩
  refine ⟨_, r.1.rational, ?_, ?_, by simpa only [r.2, y.cls, map_add, map_smul, o] using c⟩ <;> rwa [bundle_smul, ← map_pow]

theorem Precedes.frequently (h : 𝓕.Precedes X Y) (e : 0 < ε) :
    ∃ᶠ k in 𝓕.slow, (𝓕.scale k).Roof ε (fun n => X n ^ k n) fun n => Y n ^ k n := Reaches.of_frequently (precedes_iff.1 h ε e).frequently

theorem Precedes.slow (h : 𝓕.Precedes X Y) : ∀ᶠ k in 𝓕.slow, (𝓕.scale k).Precedes (fun n => X n ^ k n) fun n => Y n ^ k n := by
  simp only [precedes_iff, bundle_def] at h ⊢
  refine slow_forall_pos (fun ε e => ?_) fun ε δ k _ l h => h.mono fun _ h => h.mono fun _ h => h.mono l
  have := eventually_scale (fun 𝓖 k => Reaches 𝓖 ε (bundle k X) (bundle k Y)) (h ε e)
  simp only [bundle_mul] at this
  exact this

theorem Incl.precedes (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Rational Y) : 𝓕.Precedes X Y := fun _ e =>
  (slow_mul (((h.roof_zero_of_incl y).mono e.le).slow (h.rational x y) y)).mono fun _ => Eventually.frequently

theorem Precedes.refl (x : 𝓕.Rational X) : 𝓕.Precedes X X := (Incl.refl x.over).precedes x.over x

theorem Precedes.trans (h : 𝓕.Precedes X Y) (h' : 𝓕.Precedes Y Z) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (z : 𝓕.Rational Z) : 𝓕.Precedes X Z := by
  refine precedes_iff.2 fun ε e => ?_
  filter_upwards [h.slow, h'.slow, lifts x, lifts y, lifts z] with k h h' x y z
  refine .of_frequently ((h.frequently (half_pos e)).mp ?_)
  filter_upwards [h'.slow, lifts x.rational, lifts y.rational, lifts z.rational] with l h' x y z h
  refine (h'.frequently (half_pos e)).mp ?_
  filter_upwards [h.slow x.rational y.rational, lifts x.rational, lifts y.rational, lifts z.rational] with u h x y z h'
  exact (h.trans h' x.rational y.rational z.rational).mono (add_halves ε).le

theorem Precedes.mul_right (h : 𝓕.Precedes X Y) (y : 𝓕.Rational Y) (z : 𝓕.Rational Z) : 𝓕.Precedes (X * Z) (Y * Z) := fun ε e => by
  filter_upwards [h ε e, slow_mul ((lifts y).and (lifts z))] with k h u
  exact h.mp (u.mono fun l u h => by simpa only [bundle_def, map_mul] using h.mul_right u.1.rational u.2.rational)

theorem Precedes.iterate (h : 𝓕.Precedes (X * V) (Y * V)) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (v : 𝓕.Rational V) (m : ℕ) :
    𝓕.Precedes (X ^ m * V) (Y ^ m * V) := by
  induction m with
  | zero => simpa using .refl v
  | succ m i =>
    refine .trans (Y := Y ^ m * V * X) ?_ ?_ ((x.pow _).mul v) (((y.pow _).mul v).mul x) ((y.pow _).mul v)
    · rw [pow_succ, mul_right_comm]; exact i.mul_right ((y.pow _).mul v) x
    · convert h.mul_right (y.mul v) (y.pow m) using 1 <;> simp only [pow_succ, mul_assoc, mul_comm, mul_left_comm]

theorem Precedes.pow (h : 𝓕.Precedes X Y) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (m : ℕ) : 𝓕.Precedes (X ^ m) (Y ^ m) := by
  simpa only [mul_one] using Precedes.iterate (V := 1) (by simpa only [mul_one]) x y .one m

theorem Precedes.cancel (h : 𝓕.Precedes (X * V) (Y * V)) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (v : 𝓕.Box V a) : 𝓕.Precedes X Y := by
  refine precedes_iff.2 fun ε e => ?_
  obtain ⟨m, p, b⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos e)).eventually_ge_atTop (a i))).exists
  filter_upwards [(h.iterate x y v.even.rational m).slow, lifts x, lifts y, v.slow] with k h x y v
  refine .of_frequently ((h.frequently (ε := m * (ε / 2)) (by positivity)).mp ?_)
  filter_upwards [lifts x.rational, lifts y.rational, v.slow] with l x y v h
  change Roof _ _ (bundle l (bundle k _)) (bundle l (bundle k _)) at h
  simp only [map_mul, map_pow] at h
  refine Roof.root (((h.of_mul_left (x.rational.pow m).over v.even.over).of_mul_right (δ := m * (ε / 2)) (y.rational.pow m) v.even.rational
    (v.cls_eq.trans_le ?_)).mono (by linarith)) p x.rational y.rational
  rw [rulings, Finset.smul_sum]
  exact Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_right (b i) (nef_ruling _ i).nonneg

theorem _root_.Maass.Roofs.inter_le_of_reaches [Nonempty ι] {c : 𝓕.Chow} (h : ∀ ε > 0, Reaches 𝓕 ε X Y) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (m : Moving c) :
    𝓕.inter (𝓕.cls X * c) ≤ 𝓕.inter (𝓕.cls Y * c) := by
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => 𝓕.inter (𝓕.cls Y * c) + ε * 𝓕.inter (𝓕.rulings * c))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall fun ε e => ?_)
  obtain ⟨k, r, x, y, m, o, u, v⟩ := ((h ε e).and_eventually ((lifts x).and ((lifts y).and ((lift_moving m).and ((lift_rulings 𝓕).and
    ((inter_up ((𝓕.cls X : 𝓕.Chow) * c)).and (inter_up ((𝓕.cls Y + ε • 𝓕.rulings).toChow * c)))))))).exists
  have := inter_mul_mono (r.cls_le x.even.over) m
  rw [x.cls, y.cls, ← o, ← map_smul, ← map_add, ← upChow_coe, ← upChow_coe, ← map_mul, ← map_mul, u, v] at this
  simpa [add_mul] using this

theorem Precedes.inter_le [Nonempty ι] {c : 𝓕.Chow} (h : 𝓕.Precedes X Y) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (m : Moving c) :
    𝓕.inter (𝓕.cls X * c) ≤ 𝓕.inter (𝓕.cls Y * c) := inter_le_of_reaches (fun _ => h.frequently) x y m

end Varieties
end
end Maass
