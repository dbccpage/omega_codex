import Gln.GaussianModel.TensorProducts.Polarisation.Stumps.Defs
import Gln.GaussianModel.TensorProducts.Polarisation.Stumps.Products
import Gln.GaussianModel.TensorProducts.Polarisation.QuadraticErrorBoundsCost.Rules
import Gln.GaussianModel.TensorProducts.Base.Annihilation

noncomputable section
namespace GaussianTensorProducts.Polar.StumpDivisorAction
open Grand.Limit Finset Theory

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R Q : ι → ℝ} {𝒮 : Theory R P} {ϑ B Y Z V e w : ι → P → ℝ} {X : ι → Loc P}
  {s t : ι → Finset (P → ℝ)} {tube : ι → Set P} {x y : ι → Cls P}

variable (𝒮) in
def Cuts (s : ι → Finset (P → ℝ)) : Prop := Bounded R (fun i => (#(s i) : ℝ)) ∧
  ∃ K B, 𝒮.Standard K ∧ 𝒮.Vertical B ∧ BoundedSize R B ∧ ∀ i, ∀ U ∈ s i, Dominates (K i) U ∧ ∀ p, |U p| ≤ B i p

namespace Cuts

theorem empty : Cuts 𝒮 fun _ => ∅ := ⟨.const _, _, _, .zero, .zero, (Standard.zero (𝒯 := 𝒮)).size, by simp⟩

open Classical in
theorem union : Cuts 𝒮 s → Cuts 𝒮 t → Cuts 𝒮 fun i => s i ∪ t i
  | ⟨c, _, _, k, v, b, h⟩, ⟨c', _, _, k', v', b', h'⟩ => ⟨(c.add c').of_nonneg (fun _ => Nat.cast_nonneg _) fun _ => mod_cast card_union_le ..,
    _, _, k.add k', v.max v', b.max b', fun i => forall_mem_union.2 ⟨fun U m => ⟨(h i U m).1.add_convex (k'.convex i), fun p => le_max_of_le_left ((h i U m).2 p)⟩,
      fun U m => ⟨(k.convex i).add_dominates (h' i U m).1, fun p => le_max_of_le_right ((h' i U m).2 p)⟩⟩⟩

open Classical in
theorem scale (q : Bounded R Q) (z : ∀ i, 0 ≤ Q i) : Cuts 𝒮 s → Cuts 𝒮 fun i => (s i).image fun U p => Q i * U p
  | ⟨c, _, _, k, v, b, h⟩ => ⟨c.of_nonneg (fun _ => Nat.cast_nonneg _) fun _ => mod_cast card_image_le, _, _, k.const_mul q z, v.const_mul q, b.mul q,
    fun i => forall_mem_image.2 fun U m => ⟨(h i U m).1.const_mul (z i), fun p => by rw [abs_mul, abs_of_nonneg (z i)]; gcongr; exacts [z i, (h i U m).2 p]⟩⟩

theorem actual : Cuts 𝒮 s → (𝒮.terms s).Actual (·.2.1)
  | ⟨_, _, _, k, _, b, h⟩ => ⟨(b.comp _).of_le fun x p => ((h _ _ x.2.2).2 p).trans (le_abs_self _), _, k.comp _, fun x => (h _ _ x.2.2).1⟩

theorem vertical : Cuts 𝒮 s → (𝒮.terms s).Vertical (·.2.1) | ⟨_, _, _, _, v, _, h⟩ => (v.comp _).of_le fun x p _ => (h _ _ x.2.2).2 p

end Cuts

variable (𝒮) in
def Moves (Y : ι → P → ℝ) (y : ι → Cls P) : Prop := ∃ K s, 𝒮.Standard K ∧ Cuts 𝒮 s ∧ Admits R K y ∧ Based R K Y (fun i => cl (𝒮.hodge i) * y i) ∧
  ∀ H u : ι → P → ℝ, (∀ i, IsConvex fun p => H i p - K i p) → Normed R u → (∀ i p, 0 ≤ u i p) → 𝒮.IsNegligibleAtGoodPlaces (fun i p => max (u i p - |𝒮.roof i p|) 0) →
    (∀ i, ∀ U ∈ s i, Dominates (H i) fun p => min (u i p) (U p)) → Based R H Y fun i => cl (u i) * y i

namespace Moves

theorem acts : Moves 𝒮 Y y → Acts 𝒮 Y y
  | ⟨K, s, k, c, a, b, h⟩ => ⟨K, s, k, c.1, c.actual, c.vertical, fun H _ l => ⟨a.mono l, b.mono l, fun u => h H u l⟩⟩

theorem zero : Moves 𝒮 Y fun _ => 0 := ⟨_, _, .zero, .empty, .zero, by simp [Based.zero]⟩

theorem near (o : Normed R 𝒮.hodge) (e : IsNegligibleClass R fun i => y i - x i) : Moves 𝒮 Y x → Moves 𝒮 Y y
  | ⟨K, s, k, c, a, b, h⟩ => ⟨K, s, k, c, a.near e, b.near ((e.mul_left (.cl o)).congr fun _ => mul_sub ..),
    fun H u l m z v d => (h H u l m z v d).near ((e.mul_left (.cl m)).congr fun _ => mul_sub ..)⟩

theorem smul {r : ι → ℂ} (q : Bounded R r) : Moves 𝒮 Y x → Moves 𝒮 Y fun i => r i • x i
  | ⟨K, s, k, c, a, b, h⟩ => ⟨K, s, k, c, a.smul q, (b.smul q).congr (by simp), fun H u l m z v d => ((h H u l m z v d).smul q).congr (by simp)⟩

open Classical in
theorem add : Moves 𝒮 Y x → Moves 𝒮 Y y → Moves 𝒮 Y fun i => x i + y i
  | ⟨K, s, k, c, a, b, h⟩, ⟨K', s', k', c', a', b', h'⟩ =>
    have l (i) : IsConvex fun p => K i p + K' i p - K i p := by simpa using k'.convex i
    have l' (i) : IsConvex fun p => K i p + K' i p - K' i p := by simpa using k.convex i
    ⟨_, _, k.add k', c.union c', (a.mono l).add (a'.mono l'), ((b.mono l).add (b'.mono l')).congr fun _ => (mul_add ..).symm, fun H u l m z v d =>
      ((h H u (fun i => ((l i).add (k'.convex i)).congr fun _ => by ring) m z v fun i U m => d i U (mem_union_left _ m)).add
        (h' H u (fun i => ((l i).add (k.convex i)).congr fun _ => by ring) m z v fun i U m => d i U (mem_union_right _ m))).congr fun _ => (mul_add ..).symm⟩

end Moves

theorem idle_of_abs_le_negligible_mul_majorant {δ : ι → ℝ} (d : Negligible R δ) (l : ∀ i, ∀ p ∈ 𝒮.good i, |w i p| ≤ δ i * majorant p) : 𝒮.IsNegligibleAtGoodPlaces w :=
  Below.idle ⟨fun _ => 0, δ, .const _, d, by simpa using l⟩ IsNegligibleAtGoodPlaces.zero

theorem exists_le (h : 𝒮.Below w V) : ∃ Q δ : ι → ℝ, Bounded R Q ∧ Negligible R δ ∧ (∀ i, 0 < Q i) ∧ (∀ i, 0 ≤ δ i) ∧
    ∀ i, ∀ p ∈ 𝒮.good i, |w i p| ≤ Q i * |V i p| + δ i * majorant p :=
  let ⟨_, _, q, d, l⟩ := h
  ⟨_, _, q.big, d.abs, fun _ => big_pos _, fun _ => abs_nonneg _, fun i p m => (l i p m).trans (by gcongr; exacts [le_big _, (majorant_pos p).le, le_abs_self _])⟩

variable (c : 𝒮.IsCycle ϑ B tube X)
include c

theorem vertical_standardDivisor_band : 𝒮.Vertical B := c.test.slim.vertical.near c.near.symm
theorem below_standardDivisor_band : 𝒮.Below B ϑ := Below.refl.near c.near.symm

theorem exists_eval : ∃ (K : _) (s : ι → Finset _), (∀ i, ∀ U ∈ s i, U ≤ B i) ∧ 𝒮.Standard K ∧ Cuts 𝒮 s ∧ ∀ V, Normed R V → (∀ i p, 0 ≤ V i p) → (∀ i p, V i p ≤ B i p) →
    ∃ y, Evals R 𝒮.good V X V y ∧ (∀ i, y i ∈ grade P (half n)) ∧ ∀ H : ι → P → ℝ, (∀ i, IsConvex fun p => H i p - K i p) →
      (∀ i, ∀ U ∈ s i, Dominates (H i) fun p => min (V i p) (U p)) → Admits R H y := by
  obtain ⟨X', solid, null, homog⟩ := c.test.tame.exists_solid
  obtain ⟨K, Q, s, k, q, h⟩ := solid.exists_products c.actual (vertical_standardDivisor_band c) c.nonneg
  obtain ⟨L, lin, le⟩ := c.le
  replace null : 𝒮.Null fun i => cut (ϑ i) * (X i - X' i) := (null.mul_left (.cut c.test.slim)).congr fun i => by simp [mul_sub, ← mul_assoc]
  refine ⟨K, s, fun i U m => ((h i).2.1 U m).2.1, k, ⟨q.of_nonneg (fun _ => Nat.cast_nonneg _) fun i => (h i).1, K, B, k, vertical_standardDivisor_band c, c.actual.size, fun i U m =>
    let ⟨z, l, d⟩ := (h i).2.1 U m; ⟨d, fun p => (abs_of_nonneg (z p)).trans_le (l p)⟩⟩, fun V v z l => ⟨fun i => eval (V i) (X' i), ?_, fun i => ?_, fun H sum d => ?_⟩⟩
  · have near : 𝒮.Near (fun i p => min (V i p) (ϑ i p)) V := (Near.refl.min c.near).trans (.of_eq fun i p _ => min_eq_left (l i p))
    exact (solid.evals c.test null v z near fun _ _ _ => min_le_right ..).near near
  · convert solid.mem_grade (homog _ (fun i => (Homog.cut _).mul (c.homog i)) i) (v.divisor i) using 2
    simp [half, add_comm]
  · exact .of_sums (.const 1) (by simp) q lin (fun i p => (c.nonneg i p).trans (le i p)) fun i => by
      simp only [one_mul]
      exact ((h i).2.2 (H i) (V i) (z i) (l i) (fun u k => .of_dominates (k.mono (sum i))) (d i)).mono fun _ ⟨W, x, a, b, e⟩ =>
        ⟨W, x, a, fun p => (b p).trans ((l i p).trans (le i p)), e⟩

theorem exists_class_truncated_divisor (a : 𝒮.Actual e) (v : 𝒮.Vertical fun i p => min (e i p) 0) (q : Bounded R Q) (one : ∀ i, 1 ≤ Q i) :
    ∃ y K, Evals R 𝒮.good e X (fun i p => clip (Q i * B i p) (e i p)) y ∧ (∀ i, y i ∈ grade P (half n)) ∧ 𝒮.Standard K ∧ Admits R K y := by
  obtain ⟨K, s, -, k, cuts, h⟩ := exists_eval c
  have pos (i) := one_pos.trans_le (one i)
  have inv : Bounded R fun i => (Q i)⁻¹ := .inv_of_le one_pos one
  have top := c.actual.const_mul q
  have zero (i p) : 0 ≤ Q i * B i p := mul_nonneg (pos i).le (c.nonneg i p)
  have key {u} (a : 𝒮.Actual u) (z : ∀ i p, 0 ≤ u i p) (l : ∀ i p, u i p ≤ |e i p|) : 𝒮.Below (fun i p => min (u i p) (Q i * B i p)) ϑ ∧
      ∃ y K, Evals R 𝒮.good e X (fun i p => min (u i p) (Q i * B i p)) y ∧ (∀ i, y i ∈ grade P (half n)) ∧ 𝒮.Standard K ∧ Admits R K y := by
    have o (i p) : 0 ≤ min ((Q i)⁻¹ * u i p) (B i p) := le_min (mul_nonneg (inv_pos.2 (pos i)).le (z i p)) (c.nonneg i p)
    have eq (i p) : Q i * min ((Q i)⁻¹ * u i p) (B i p) = min (u i p) (Q i * B i p) := by rw [mul_min_of_nonneg _ _ (pos i).le, mul_inv_cancel_left₀ (pos i).ne']
    have below := (below_standardDivisor_band c).of_le fun i p _ => (abs_of_nonneg (o i p)).trans_le (min_le_right ..)
    have vert := below.trans c.test.slim.vertical
    have act := (a.const_mul inv).min c.actual vert
    obtain ⟨y, ev, gr, adm⟩ := h _ act.normed o fun _ _ => min_le_right ..
    obtain ⟨K', k', d⟩ := exists_dominates cuts.1 ((act.comp _).min cuts.actual ((vert.comp _).min cuts.vertical))
    refine ⟨(below.const_mul q).congr fun i p _ => eq i p, _, _, ((ev.const_mul q).mono ⟨_, _, inv, .zero, fun i p => ?_⟩).congr (fun _ => rfl) (fun i p _ => eq i p) fun _ => rfl,
      fun i => Submodule.smul_mem _ _ (gr i), k.add k', (adm _ (by simpa using k'.convex) fun i U m => (k.convex i).add_dominates (d ⟨i, U, m⟩)).smul q.ofReal⟩
    rw [abs_of_nonneg (o i p), zero_mul, add_zero]
    exact min_le_of_left_le (mul_le_mul_of_nonneg_left (l i p) (inv_pos.2 (pos i)).le)
  have neg := a.min .zero v
  obtain ⟨b, y, K, ev, gr, k, adm⟩ := key (a.sub neg) (by simp) (by grind)
  obtain ⟨b', y', K', ev', gr', k', adm'⟩ := key neg.neg (by simp) (by grind)
  refine ⟨_, _, (Evals.sub_right c.test b b' ev ev').congr (fun _ => rfl) (fun i p _ => ?_) fun _ => rfl, fun i => sub_mem (gr i) (gr' i), k.add k',
    (adm.mono (by simpa using k'.convex)).sub (adm'.mono (by simpa using k.convex))⟩
  have := zero i p
  generalize Q i * B i p = d at this; clear * - this; grind [clip]

variable (l : 𝒮.full.Lives tube X) (sh : 𝒮.Shallow Y ϑ tube e)
include l sh

omit sh in
theorem carried : Base.Carried 𝒮 ϑ tube X :=
  ⟨(c.test.mono (c.test.slim.div_const (.const _) (by simp)) l.tame.step fun i p m => half_le_self (c.test.slim.nonneg i p m)).full, l⟩

omit l in
theorem base_fit_tube : Base.Fit 𝒮 ϑ tube e := let ⟨Q, q, h⟩ := sh.le; ⟨sh.actual.good.full, _, q.abs, fun i p m t => by
  have := c.test.slim.nonneg i p m
  obtain z | ne := eq_or_ne (e i p) 0
  · rw [z, abs_zero]; positivity
  · grw [(h i p m t ne).1, ← le_abs_self]⟩

variable (u : Under R e Z) (o : Over R 𝒮.good Z) (h : Evals R 𝒮.good Z X e y)
include u o h

theorem swap {r : ι → ℝ} (b : Bounded R r) (z : ∀ i, 0 ≤ r i) : ∃ Q : ι → ℝ, Bounded R Q ∧ (∀ i, 1 ≤ Q i) ∧ ∀ {w Z' y'} {δ : ι → ℝ}, Normed R w → Negligible R δ →
    (∀ i, 0 ≤ δ i) → (∀ i, ∀ p ∈ 𝒮.good i, |w i p| ≤ r i * |𝒮.roof i p| + δ i * majorant p) → Under R w Z' →
    Evals R 𝒮.good Z' X (fun i p => clip (Q i * B i p) (w i p)) y' → IsNegligibleClass R fun i => cl (w i) * y i - cl (e i) * y' i := by
  obtain ⟨M, m, le⟩ := sh.le
  obtain ⟨ε, small, pos, near⟩ := NegligibleOn.exists_pos c.near
  obtain ⟨Q, q, one, big⟩ : ∃ Q : ι → ℝ, Bounded R Q ∧ (∀ i, 1 ≤ Q i) ∧ ∀ i, r i * M i ≤ Q i := ⟨_, (b.mul m).big, fun _ => one_le_big _, fun _ => le_big _⟩
  refine ⟨Q, q, one, fun {w Z' y' δ} norm d dz bound under ev => ?_⟩
  have x := carried c l
  have qz (i) := zero_le_one.trans (one i)
  have zero (i p) : 0 ≤ Q i * B i p := mul_nonneg (qz i) (c.nonneg i p)
  have clipped {D} (k : Normed R D) : Normed R fun i p => clip (D i p) (w i p) := k.neg.max (norm.min k)
  have top := c.actual.normed.const_mul q
  have tol := d.add (q.mul_negligible small)
  have tz (i) (p : P) : 0 ≤ (δ i + Q i * ε i) * majorant p := mul_nonneg (add_nonneg (dz i) (mul_nonneg (qz i) (pos i).le)) (majorant_pos p).le
  have wide := clipped (top.add ((Normed.const .majorant).const_mul tol.bounded))
  have first := x.kill_zero (base_fit_tube c sh) h o (norm.sub wide) fun i p m t ne => sub_eq_zero.2 (clamp_eq_self_of_abs_le (by
    nlinarith [bound i p m, mul_le_mul_of_nonneg_left (le i p m t ne).2 (z i), mul_le_mul_of_nonneg_right (big i) (c.test.slim.nonneg i p m),
      mul_le_mul_of_nonneg_left (le_of_abs_le (near i p m)) (qz i)])).symm
  have second := IsNegligibleClass.small (wide.sub (clipped top)) (((Normed.const (R := R) .majorant).size.negligible_mul tol).of_le fun i p => by
    have a := tz i p; have b := zero i p
    simp only [Real.norm_eq_abs]
    generalize Q i * B i p = d at b; generalize (δ i + Q i * ε i) * majorant p = d' at a; clear * - a b; grind [clip])
  obtain ⟨U, test, low, -, high⟩ := x.domain (base_fit_tube c sh) (base_fit_tube c sh)
  have third := Evals.symm test low (Below.trans (((below_standardDivisor_band c).const_mul q).of_le fun i p _ => abs_clip_le (zero i p)) high) h ev sh.actual.normed .refl u
    (clipped top) .refl (.trans ⟨_, _, .const 1, .zero, fun i p => by simpa using abs_clamp_le_abs (zero i p)⟩ under)
  refine ((first.add (second.mul h.bdd)).add (third.negligible_of_error_of_over (NegligibleOn.of_le o fun i p _ =>
    (Real.norm_of_nonneg (by positivity)).trans_le (min_le_left ..)))).congr fun i => by simp only [cl_sub]; ring

theorem moves (hodge : Normed R 𝒮.hodge) : Moves 𝒮 Y y ∧ ∃ x : ι → Cls P, (∀ i, x i ∈ grade P (half n)) ∧ IsNegligibleClass R fun i => x i - y i := by
  have x := carried c l
  have st := l.tame.step
  obtain ⟨M, m, dom⟩ := sh.dominated
  obtain ⟨y₁, K₁, near, gr, k₁, adm⟩ : ∃ y₁ K₁, IsNegligibleClass R (fun i => y i - y₁ i) ∧ (∀ i, y₁ i ∈ grade P (half n)) ∧ 𝒮.Standard K₁ ∧ Admits R K₁ y₁ := by
    obtain ⟨Q, q, le⟩ := (base_fit_tube c sh).le
    obtain ⟨y₁, K₁, ev, rest⟩ := exists_class_truncated_divisor c sh.actual sh.vertical q.big fun _ => one_le_big _
    have near := c.near.symm.const_mul q.big
    have top := (c.actual.normed.const_mul q.big)
    have near : 𝒮.Near (fun i p => clip (big (Q i) * B i p) (e i p)) fun i p => clip (big (Q i) * ϑ i p) (e i p) := near.neg.max (.min .refl near)
    exact ⟨y₁, K₁, (h.unique (x.congr (base_fit_tube c sh) (((top.neg.max (sh.actual.normed.min top)).actual 𝒮).good.near near.symm) ((ev.near near).mono u) fun i p m t =>
      clamp_eq_self_of_abs_le ((le i p m t).trans (mul_le_mul_of_nonneg_right (le_big _) (c.test.slim.nonneg i p m))))).negligible_of_error_of_over o, rest⟩
  obtain ⟨K₂, k₂, based⟩ : ∃ K, 𝒮.Standard K ∧ Based R K Y fun i => cl (𝒮.hodge i) * y i := by
    obtain ⟨v, ⟨w, a, near⟩, vert, null⟩ := c.hodge
    replace vert := vert.near near.symm
    obtain ⟨r, δ, b, d, pos, z, le⟩ := exists_le vert
    obtain ⟨Q, q, one, sw⟩ := swap c l sh u o h b fun i => (pos i).le
    obtain ⟨y', K, ev, -, k, adm⟩ := exists_class_truncated_divisor c a (vert.min .zero) q one
    have kill := x.kill (base_fit_tube c sh) h o (hodge.sub a.normed) (Null.lower (U := ϑ) ((null.add ((Null.near near).mul_left c.test.tame)).full.congr fun i => by rw [divisor_sub₂]; ring)
      ((Base.slim_abs_of_good sh.actual.good.full).min x.test.slim) (fun i => .mul (.dv _) (st i)) fun i p m => min_le_of_right_le (half_le_self (c.test.slim.nonneg i p m)))
    exact ⟨K, k, (Based.mul m sh.actual.size dom adm).near ((kill.add (sw a.normed d z le .refl ev)).congr fun i => by rw [cl_sub]; ring)⟩
  obtain ⟨K, s, low, k, cuts, eval⟩ := exists_eval c
  obtain ⟨Q, q, one, sw⟩ := swap c l sh u o h (.const 1) (by simp)
  have pos (i) := one_pos.trans_le (one i)
  have inv (i) := (inv_pos.2 (pos i)).le
  refine ⟨⟨_, _, (k₁.add k₂).add k, cuts.scale q fun i => (pos i).le, (adm.near near).mono fun i => ((k₂.add k).convex i).congr fun _ => by ring,
    based.mono fun i => ((k₁.add k).convex i).congr fun _ => by ring, fun H w sum norm z idle d => ?_⟩, y₁, gr, near.symm⟩
  have zero (i p) : 0 ≤ min ((Q i)⁻¹ * w i p) (B i p) := le_min (mul_nonneg (inv i) (z i p)) (c.nonneg i p)
  obtain ⟨y', ev, -, adm⟩ := eval _ ((norm.const_mul (.inv_of_le one_pos one)).min c.actual.normed) zero fun _ _ => min_le_right ..
  obtain ⟨δ, small, dz, le⟩ := NegligibleOn.exists_pos idle
  refine (Based.mul m sh.actual.size dom ((adm H (fun i => ((sum i).add ((k₁.add k₂).convex i)).congr fun _ => by ring) fun i U m => ?_).smul q.ofReal)).near
    (sw norm small (fun i => (dz i).le) (fun i p m => ?_) .refl (((ev.const_mul q).mono (.of_le_mul (.inv_of_le one_pos one) fun i p =>
      (abs_of_nonneg (zero i p)).trans_le (min_le_left ..))).congr (fun _ => rfl) (fun i p _ => ?_) fun _ => rfl))
  · classical
    exact ((d i _ (mem_image_of_mem _ m)).shrink (c := (Q i)⁻¹) ((abs_of_nonneg (inv i)).trans_le (inv_le_one_of_one_le₀ (one i)))).congr (fun _ => rfl)
      fun p => by rw [mul_min_of_nonneg _ _ (inv i), inv_mul_cancel_left₀ (pos i).ne', min_assoc, min_eq_right (low i U m p)]
  · linarith [abs_of_nonneg (z i p), le_of_max_le_left (le_of_abs_le (le i p m))]
  · rw [mul_min_of_nonneg _ _ (pos i).le, mul_inv_cancel_left₀ (pos i).ne']
    have a := z i p; have b := mul_nonneg (pos i).le (c.nonneg i p)
    generalize Q i * B i p = d at b; clear * - a b; grind [clip]

omit c l sh u o h in
theorem _root_.GaussianTensorProducts.Theory.IsDivisorClassCombination.exists_acts (h : 𝒮.IsDivisorClassCombination Y y) (hodge : Normed R 𝒮.hodge) :
    ∃ x : ι → Cls P, Acts 𝒮 Y x ∧ Bdd R x ∧ (∀ i, x i ∈ grade P (half n)) ∧ IsNegligibleClass R fun i => x i - y i := by
  suffices Bdd R y ∧ Moves 𝒮 Y y ∧ ∃ x : ι → Cls P, (∀ i, x i ∈ grade P (half n)) ∧ IsNegligibleClass R fun i => x i - y i from
    let ⟨b, m, x, g, e⟩ := this; ⟨x, (m.near hodge e).acts, (e.bdd.add b).congr (by simp), g, e⟩
  induction h with
  | of h => obtain ⟨_, _, _, _, _, _, c, l, sh, u, o, h⟩ := h; exact ⟨h.bdd, moves c l sh u o h hodge⟩
  | negl h => exact ⟨h.bdd, Moves.zero.near hodge (by simpa), 0, by simp, by simpa using h.neg⟩
  | add _ _ a b =>
    obtain ⟨⟨b, m, _, g, e⟩, b', m', _, g', e'⟩ := And.intro a b
    exact ⟨b.add b', m.add m', _, fun i => add_mem (g i) (g' i), (e.add e').congr fun _ => by ring⟩
  | smul _ q a =>
    obtain ⟨b, m, _, g, e⟩ := a
    exact ⟨b.smul q, m.smul q, _, fun i => Submodule.smul_mem _ _ (g i), (e.smul q).congr fun _ => smul_sub ..⟩

end GaussianTensorProducts.Polar.StumpDivisorAction
