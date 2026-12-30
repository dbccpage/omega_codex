import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.PencilInverse

noncomputable section

namespace SteinbergRankThree.Hodge.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

attribute [local irreducible] Family.vol Family.inter Family.hull

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {W X G K L N O S : ℕ → Sys Ω} {a c e h θ σ Λ : ℝ} {B i : ℕ} {k : ℕ → ℕ}

variable (𝓕) in
structure Good (N L : ℕ → Sys Ω) (a : ℝ) : Prop where
  pos : 0 < a
  rational : 𝓕.Rational L
  full (j : ℕ) : (a + j) ^ 2 ≤ 𝓕.hull (L * N ^ j) ((a + j) ^ 2)
  degree : 𝓕.inter N L ≤ a

namespace Good
variable (g : Good 𝓕 N L a)
include g

omit [Complete Ω] in
theorem le_hull : a ^ 2 ≤ 𝓕.hull L (a ^ 2) := by simpa using g.full 0

variable (n : 𝓕.Rational N) (v : 𝓕.vol N = 1)
include n v

theorem mul (j : ℕ) : Good 𝓕 N (L * N ^ j) (a + j) :=
  ⟨by have := g.pos; positivity, g.rational.mul (n.pow j), fun i => by simpa [pow_add, mul_assoc, add_assoc] using g.full (j + i),
    by simpa [inter_mul n g.rational (n.pow j), inter_pow n n, inter_self n, v] using g.degree⟩

theorem vol : 𝓕.vol L = a ^ 2 := (le_vol g.rational g.le_hull).antisymm' (by
  simpa [v] using (vol_mul_vol_le n g.rational).trans (pow_le_pow_left₀ (inter_nonneg n g.rational) g.degree 2))

theorem pure : 𝓕.Pure L := pure_of_le g.rational (by simpa only [g.vol n v] using g.le_hull)

theorem boundedBy (w : Within 𝓕 K L σ) (p : 0 < σ) (l : a ^ 2 ≤ Λ) : 𝓕.BoundedBy K Λ :=
  w.boundedBy g.rational.over p ((sq_nonneg a).trans l) (pure_boundedBy (g.pure n v) ((g.vol n v).trans_le l))

end Good

variable (𝓕) in
def Factor (L X : ℕ → Sys Ω) : Prop := ∃ U, 𝓕.Over U ∧ 𝓕.HasShare (L * U) X 1

theorem Factor.incl (f : Factor 𝓕 L X) : 𝓕.Incl L X := let ⟨_, u, s⟩ := f; (incl_mul L u).trans s.incl

theorem Factor.le_hull (f : Factor 𝓕 L X) (g : Good 𝓕 N L a) (x : 𝓕.Over X) : a ^ 2 ≤ 𝓕.hull X (a ^ 2) :=
  g.le_hull.trans ((f.incl.covers g.rational.over x).hull_le x g.rational.over (sq_nonneg a))

theorem Cuts.inter_le (h : Cuts 𝓕 W k i X S 1) (t : Tendsto k 𝓕.𝒰 atTop) (x : 𝓕.Rational X) (b : Thin 𝓕 N (fun n => W n ^ k n) θ) :
    𝓕.Rational S ∧ 𝓕.inter N S + i * (1 - θ) ≤ 𝓕.inter N X + 1 := by
  have o := h.over one_pos
  obtain _ | i := i
  · have s : 𝓕.HasShare S X 1 := ⟨by simpa using h.isSub, by simpa using h.share⟩
    exact ⟨s.rational x one_pos, by push_cast; linarith [(within s).inter_le x b.left]⟩
  have w := b.right.pow i
  have s := (covers_mul o w.over).rational ((h.covers t).rational x (o.mul w.over)) o
  have := (h.covers t).inter_le b.left x (o.mul w.over)
  rw [inter_mul b.left s w, inter_pow b.left b.right] at this
  exact ⟨s, by push_cast; linear_combination this + (i + 1 : ℝ) * b.degree + b.le_one⟩

variable (𝓕) in
structure Divides (N W G : ℕ → Sys Ω) (k : ℕ → ℕ) (B : ℕ) (θ : ℝ) : Prop extends Blade 𝓕 N (fun n => W n ^ k n) G B θ where
  large : Tendsto k 𝓕.𝒰 atTop
  inverse : Has 𝓕 W k B (N ^ B * G) 1

namespace Divides
variable (d : Divides 𝓕 N W G k B θ) (g : Good 𝓕 N L a) (o : 𝓕.Null O) (s : Cuts 𝓕 W k (i * B) (O * L) S σ)
include d g o s

theorem exists_rational_roof_inter_le : ∃ R P, 𝓕.Rational R ∧ 𝓕.Rational P ∧ Factor 𝓕 L R ∧ 𝓕.HasShare (S * P * N ^ (i * B)) R σ ∧
    𝓕.inter N R ≤ a + (2 * i + 1) * θ * B := by
  obtain ⟨P, U, τ, p, u, l⟩ := d.inverse.pow s.pencil i
  obtain rfl := u.le_one.antisymm l
  obtain ⟨R, ρ, r, -, l, x, y⟩ := (s.mul_right u.whole).sup (u.mul_left s.whole) one_pos
  obtain rfl := r.le_one.antisymm l
  rw [div_one] at x y
  have n := d.left
  have h := (n.pow B).mul d.extra
  obtain ⟨r, le⟩ := r.inter_le d.large ((o.rational.mul g.rational).mul (p.rational.mul (h.pow i))) d.toThin
  refine ⟨R, P * G ^ i, r, p.rational.mul (d.extra.pow i), ⟨_, o.over.mul (u.over one_pos), ?_⟩, ?_, ?_⟩
  · rwa [mul_left_comm, ← mul_assoc]
  · convert x using 1; simp only [mul_pow, pow_mul', mul_assoc, mul_comm (G ^ i)]
  rw [inter_mul n (o.rational.mul g.rational) (p.rational.mul (h.pow i)), inter_mul n o.rational g.rational, inter_mul n p.rational (h.pow i),
    o.inter_eq n, p.inter_eq n, inter_pow n h, inter_mul n (n.pow B) d.extra, inter_pow n n, inter_self n, d.vol] at le
  push_cast at le
  linear_combination le + g.degree + (i : ℝ) * d.cost + d.long

theorem rational (p : 0 < σ) : 𝓕.Rational S := by
  obtain ⟨R, P, r, q, -, x, -⟩ := d.exists_rational_roof_inter_le g o s
  rw [mul_assoc] at x
  exact (covers_mul (s.over p) (q.mul (d.left.pow _)).over).rational (x.rational r p) (s.over p)

theorem inter_le (p : 0 < σ) : σ * (𝓕.inter N S - (a - i * B)) ≤ (2 * i + 1) * θ * B := by
  obtain ⟨R, P, r, q, l, x, le⟩ := d.exists_rational_roof_inter_le g o s
  have n := d.left
  replace s := d.rational g o s p
  have := (Pads.within x).stable n d.vol r (l.le_hull g r.over)
  rw [inter_mul n (s.mul q) (n.pow _), inter_mul n s q, inter_pow n n, inter_self n, d.vol] at this
  push_cast at this
  linear_combination this + le + σ * inter_nonneg n q

theorem hull_le (p : 0 < σ) (c0 : i * B ≤ a) (l : 0 ≤ Λ) : σ * (𝓕.hull S Λ - (a - i * B + B) ^ 2) ≤ (2 * i + 1) * θ * Λ := by
  obtain ⟨K, τ, ⟨P, q, t⟩, full, le⟩ := exists_layer (s.over p) (sq_nonneg (a - i * B + B)) l
  obtain ⟨θ0, b0⟩ : 0 < θ ∧ (0 : ℝ) < B := (pos_and_pos_or_neg_and_neg_of_mul_pos (one_pos.trans_le d.long)).resolve_right (by simp)
  obtain rfl | z := t.nonneg.eq_or_lt
  · exact (mul_nonpos_of_nonneg_of_nonpos p.le (by linarith)).trans (by positivity)
  have c := (s.mul_left q.over).right t
  rw [← mul_assoc] at c
  have r := d.rational g (q.mul o) c (mul_pos z p)
  have : τ * σ ≤ (2 * i + 1) * θ := le_of_mul_le_mul_right
    (by linear_combination d.inter_le g (q.mul o) c (mul_pos z p) + τ * σ * le_inter d.left d.vol r (le_vol r (full z))) b0
  linear_combination σ * le + Λ * this + τ * σ * (price_hull_le_parameter₄ r.over l + sq_nonneg (a - i * B + B))

theorem hull_mul_le (p : 0 < σ) (c0 : i * B ≤ a) (θ1 : θ < 1) (l : 0 ≤ Λ) (t : ℕ) :
    (1 - θ) * (a + t) * (σ * 𝓕.hull (S * (fun n => W n ^ k n) ^ t) Λ) ≤
      2 * (a + t) ^ 2 * (a - i * B + (2 * i + 1) * θ * B + t * θ) + (1 - θ) * Λ * ((2 * i + 1) * θ * B) := by
  have n := d.left
  have w := d.right
  have r := d.rational g o s p
  have θ0 := (vol_nonneg w).trans d.small
  have a0 := g.pos
  have h := hull_le_inter (c := a + t) (e := (2 * i + 1) * θ * B / σ) n w (r.mul (w.pow t)) (sub_pos.2 θ1) d.degree (by positivity) l (by positivity)
    fun T τ ⟨P, q, x⟩ z => by
      obtain ⟨Q, q', y⟩ := d.within.pow n.over t
      have c := (((s.mul_right (w.pow t).over).left (y.mul_left s.whole) (s.whole.mul (q'.over.mul (n.pow t).over))).mul_left q.over).right x
      rw [show P * (O * L * (Q * N ^ t)) = P * O * Q * (L * N ^ t) by ac_rfl, one_pow, mul_one] at c
      rw [le_div_iff₀ p]
      linarith [d.inter_le (g.mul n d.vol t) ((q.mul o).mul q') c (mul_pos z p), show 0 ≤ τ * σ * (i * B) by positivity]
  rw [inter_mul w r (w.pow t), inter_pow w w, inter_self w, inter_comm w r] at h
  have b := d.within.inter_le n r
  rw [inter_comm r n] at b
  have := sub_nonneg.2 c0
  linear_combination σ * h + (1 - θ) * Λ * mul_div_cancel₀ ((2 * i + 1) * θ * B) p.ne' +
    2 * (a + t) ^ 2 * (σ * b + σ * t * d.small + d.inter_le g o s p + (a - i * B + t * θ) * s.le_one)

end Divides
end SteinbergRankThree.Hodge.Pads
