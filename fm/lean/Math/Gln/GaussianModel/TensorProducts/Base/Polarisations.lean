import Gln.GaussianModel.TensorProducts.Base.Site
import Gln.GaussianModel.TensorProducts.Base.IntervalClusters

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.Limit Real Theory Finset Base

variable {I P ι A : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ρ σ : ℝ} {p : P}

section
variable {q : ℕ} {c L Q ω : ℝ} {α : A → ℝ} {S : Finset ℕ}

def bridge (q : ℕ) (c : ℝ) (p : P) : ℝ := 2 * curve q c p - curve q (c / 2) p

def outer (q : ℕ) (c : ℝ) (p : P) : ℝ := 2 * (zp q p + zp' q p) - curve q c p

def tilt (c α : ℝ) (p : P) : ℝ := -2 * c * (1 + exp (-spot α p))

def Stumps.stump (s : Stumps P ρ α L S Q ω) (q : ℕ) (c : ℝ) (a : A) (p : P) : ℝ := s.own a p + s.rest a p - s.shift a q * bridge q c p

def Stumps.polar (s : Stumps P ρ α L S Q ω) (q : ℕ) (c : ℝ) (p : P) : ℝ :=
  2 * Q * (z p + z' p + ω * zs S p) - s.total p + outer q c p + outer q (c / 2) p

theorem bridge_spec (h : 0 < c) (p : P) : 0 ≤ bridge q c p ∧ bridge q c p ≤ curve q c p ∧ (bridge q c p ≠ 0 → c / 2 * zp q p < zp' q p) ∧
    (c * zp q p ≤ zp' q p → bridge q c p = zp q p) := by
  have a := fibreWeight_nonneg q p; have b := div_nonneg (zp'_nonneg q p) h.le
  simp only [← lt_div_iff₀' (half_pos h), ← le_div_iff₀' h, bridge, curve, show zp' q p / (c / 2) = 2 * (zp' q p / c) by ring]
  generalize zp q p = x at a; generalize zp' q p / c = y at b
  exact ⟨by grind, by grind, by grind, by grind⟩

theorem Base.convex_curve (h : 1 ≤ c) : IsConvex fun p : P => zp q p + zp' q p - curve q c p :=
  ((convex_zp' q).max ((isConvex_zp₃ q).add ((convex_zp' q).const_mul (sub_nonneg.2 (inv_le_one_of_one_le₀ h))))).congr fun p => by
    rw [curve, ← max_sub_sub_left]; congr 1 <;> ring

theorem outer_dominates (h : 1 ≤ c) : Dominates (outer q c) (curve q c : P → ℝ) :=
  (((isConvex_zp₃ q).add (convex_zp' q)).dominates.sub (convex_curve (q := q) h).dominates).congr (fun _ => by rw [outer]; ring) fun _ => by ring

theorem outer_dominates_fibreAt (h : 1 ≤ c) : Dominates (outer q c) (zp q : P → ℝ) :=
  ((isConvex_zp₃ q).dominates.add_convex ((convex_zp' q).add (convex_curve (q := q) h))).congr (fun _ => by rw [outer]; ring) fun _ => rfl

theorem outer_dominates_zp' (h : 1 ≤ c) : Dominates (outer q c) (zp' q : P → ℝ) :=
  ((convex_zp' q).dominates.add_convex ((isConvex_zp₃ q).add (convex_curve (q := q) h))).congr (fun _ => by rw [outer]; ring) fun _ => rfl

namespace Stumps
variable (s : Stumps P ρ α L S Q ω) (h : 2 ≤ c)
include h

theorem polarisation_dominates_component (a) : Dominates (s.polar q c) (s.own a) :=
  ((s.dominates_localWeight a).add_convex (outer_dominates (by linarith)).convex).add_convex (outer_dominates (by linarith)).convex

theorem dominates_bridge (a : A) : Dominates (fun p => 2 * s.polar q c p) (bridge q c) :=
  have k := outer_dominates (P := P) (q := q) (c := c / 2) (by linarith)
  ((((outer_dominates (q := q) (c := c) (by linarith)).const_mul zero_le_two).sub k).add_convex (((s.dominates_localWeight a).convex.const_mul zero_le_two).add k.convex)).congr
    (fun _ => by rw [polar]; ring) fun _ => rfl

theorem dominates_stump (w : 2 ≤ ω) (l : Q ≤ ω) (a) : Dominates (fun p => 4 * s.polar q c p) (s.stump q c a) := by
  have z : 0 < ω := by linarith
  have r : Dominates (s.polar q c) (s.rest a) := (s.rest_dom a).mono <| ((((s.dominates_localWeight a).convex.const_mul (sub_nonneg.2 ((div_le_one z).2 w))).add
    (outer_dominates (q := q) (c := c) (by linarith)).convex).add (outer_dominates (q := q) (c := c / 2) (by linarith)).convex).congr fun _ => by rw [polar]; ring
  exact (((s.polarisation_dominates_component (q := q) h a).add r).sub ((s.dominates_bridge (q := q) h a).shrink ((s.shift_le a q).trans ((div_le_one z).2 l)))).congr (fun _ => by ring) fun _ => rfl

end Stumps
end

variable {R L Q ω c : ι → ℝ} {𝒯 : Theory R P} {α : ι → A → ℝ} {S : ι → Finset ℕ} {q : ι → ℕ} {a : A} {B : ι → P → ℝ} {i : ι}

variable (𝒯) in
structure Ready (s : ∀ i, Stumps P ρ (α i) (L i) (S i) (Q i) (ω i)) (q : ι → ℕ) (c : ι → ℝ) (a : A) (B : ι → P → ℝ) : Prop where
  site : Site 𝒯 ρ (fun i => α i a) S B
  range : ∀ i, |α i a| ≤ L i
  big : ∀ i, exp (L i + 1) ≤ Q i
  le : ∀ i, Q i ≤ ω i
  far : ∀ i, 2 * Q i ≤ c i
  bω : Bounded R ω
  bc : Bounded R c
  mem : ∀ i, q i ∈ S i

namespace Ready
variable {s : ∀ i, Stumps P ρ (α i) (L i) (S i) (Q i) (ω i)} (h : Ready 𝒯 s q c a B)
include h

theorem exp_le (i) : exp (|α i a| + 1) ≤ Q i := by grw [h.range, h.big]
theorem two_le (i) : 2 ≤ Q i := by linarith [h.exp_le i, add_one_le_exp (|α i a| + 1), abs_nonneg (α i a)]
theorem one_le (i) : 1 ≤ ω i := by linarith [h.two_le i, h.le i]
theorem four_le (i) : 4 ≤ c i := by linarith [h.two_le i, h.far i]
theorem pos (i) : 0 < c i := by linarith [h.four_le i]
theorem first (i) : exp (|α i a| + 1) ≤ c i := by linarith [h.exp_le i, h.two_le i, h.far i]
theorem second (i) : exp (|α i a| + 1) ≤ c i / 2 := by linarith [h.exp_le i, h.far i]
theorem bQ : Bounded R Q := h.bω.of_nonneg (fun i => by linarith [h.two_le i]) h.le
theorem shift_le (i) : |(s i).shift a (q i)| ≤ 1 := ((s i).shift_le ..).trans (div_le_one_of_le₀ (h.le i) (by linarith [h.one_le i]))
theorem bshift : Bounded R fun i => (s i).shift a (q i) := .of_le_const 1 h.shift_le

theorem bridge_le (i) (p : P) : |bridge (q i) (c i) p| ≤ zs (S i) p :=
  let ⟨x, y, _⟩ := bridge_spec (q := q i) (h.pos i) p; (abs_of_nonneg x).trans_le (y.trans ((min_le_left ..).trans (primeFibre_le_setFibre (h.mem i) p)))

theorem stump_le (i) (p : P) : |(s i).stump (q i) (c i) a p| ≤ (ω i + Q i + 1) * zs (S i) p := by
  grw [Stumps.stump, abs_sub, abs_add_le, abs_mul, h.shift_le, h.bridge_le, (s i).rest_le, abs_of_nonneg ((s i).localWeight_nonneg ..), (s i).auxiliary_le]; linarith

theorem of_bridge (ne : bridge (q i) (c i) p ≠ 0) : Q i * zp (q i) p < zp' (q i) p :=
  ((bridge_spec (h.pos i) p).2.2.1 ne).trans_le' (mul_le_mul_of_nonneg_right (by linarith [h.far i]) (fibreWeight_nonneg ..))

theorem fibre : Fibre R fun i (p : P) => z p + z' p + ω i * zs (S i) p := (Fibre.z.add .z').add (h.site.fibre_fibreSum.const_mul h.bω)

theorem fibre_outer : Fibre R fun i (p : P) => 2 * (zp (q i) p + zp' (q i) p) := ((h.site.fibre h.mem).add (h.site.fibre' h.mem)).const_mul (.const 2)

theorem normed_total : Normed R fun i => (s i).total :=
  have f := (h.fibre.const_mul h.bQ).normed
  (f.sub (.of_convex (s · |>.convex) (f.size.sub (((h.site.fibre_fibreSum.const_mul h.bω).const_mul h.bQ).normed.size.of_le
    fun i p => abs_le_abs_of_nonneg ((s i).total_nonneg p) ((s i).total_le p))))).congr fun _ _ => sub_sub_cancel ..

theorem normed_bridge : Normed R fun i (p : P) => bridge (q i) (c i) p :=
  ((h.site.normed_curve h.mem (Site.one_le h.first)).const_mul (.const 2)).sub (h.site.normed_curve h.mem (Site.one_le h.second))

theorem normed_outer : Normed R fun i (p : P) => outer (q i) (c i) p := h.fibre_outer.normed.sub (h.site.normed_curve h.mem (Site.one_le h.first))

theorem normed_polar : Normed R fun i => (s i).polar (q i) (c i) :=
  (((h.fibre.const_mul ((Bounded.const 2).mul h.bQ)).normed.sub h.normed_total).add h.normed_outer).add
    (h.fibre_outer.normed.sub (h.site.normed_curve h.mem (Site.one_le h.second)))

theorem dominates_stump (i) : Dominates (fun p => 4 * (s i).polar (q i) (c i) p) ((s i).stump (q i) (c i) a) :=
  (s i).dominates_stump (by linarith [h.four_le i]) ((h.two_le i).trans (h.le i)) (h.le i) a

theorem normed_stump : Normed R fun i => (s i).stump (q i) (c i) a :=
  have k := h.normed_polar.const_mul (.const 4)
  (Actual.of_dominates (k.actual 𝒯).good k.size h.dominates_stump
    ((h.site.fibre_fibreSum.const_mul ((h.bω.add h.bQ).add (.const 1))).normed.size.of_le fun i p => (h.stump_le i p).trans (le_abs_self _))).normed

theorem bridge_le_tau (k : OnGraph ρ (α i a) p σ) : |bridge (q i) (c i) p| ≤ tau p σ :=
  let ⟨x, y, _⟩ := bridge_spec (q := q i) (h.pos i) p
  (abs_of_nonneg x).trans_le (y.trans (curve_le_tau (h.site.prime (h.mem i)) k.ne ((h.site.exp_le k).trans (h.first i))))

theorem stump_le_tau (k : OnGraph ρ (α i a) p σ) : |(s i).stump (q i) (c i) a p| ≤ (Q i + 2) * tau p σ := by
  grw [Stumps.stump, abs_sub, abs_add_le, abs_mul, h.shift_le, h.bridge_le_tau k, (s i).rest_le_tau k, abs_of_nonneg ((s i).localWeight_nonneg ..), (s i).associatedObject_eq k, min_le_left]
  linarith

theorem fit_strip_near_bridge : Fit 𝒯 (fun i => strip ρ (α i a)) (fun i => near ρ (α i a)) fun i => bridge (q i) (c i) :=
  h.site.fits_of_abs_le_mul_tau h.normed_bridge (.const 1) fun _ _ _ _ k _ => (h.bridge_le_tau k).trans (one_mul _).ge

theorem fit_strip_polarisationPart : Fit 𝒯 (fun i => strip ρ (α i a)) (fun i => near ρ (α i a)) fun i => (s i).stump (q i) (c i) a :=
  h.site.fits_of_abs_le_mul_tau h.normed_stump (h.bQ.add (.const 2)) fun _ _ _ _ k _ => h.stump_le_tau k

theorem support (ne : (s i).stump (q i) (c i) a p ≠ 0 ∨ bridge (q i) (c i) p ≠ 0) : (s i).own a p + (s i).rest a p ≠ 0 ∨ Q i * zp (q i) p < zp' (q i) p :=
  (eq_or_ne (bridge (q i) (c i) p) 0).imp (fun e => by simpa [Stumps.stump, e] using ne) h.of_bridge

theorem ceiling_le (k : OnGraph ρ (α i a) p σ) (ne : (s i).stump (q i) (c i) a p ≠ 0 ∨ bridge (q i) (c i) p ≠ 0) :
    ceiling (L i) p ≤ 4 * Q i * ω i * tau p σ := by
  have t := tau_nonneg p σ; have := h.two_le i; have := h.one_le i
  obtain ne | far := h.support ne
  · grw [(s i).ceiling_le k ne]; gcongr; linarith
  have trunk {x} (l : x ≤ L i + 1) (ne : tau p x ≠ 0) : tau p x = zp (q i) p :=
    tau_of_trunk (h.site.prime (h.mem i)) ne (far.trans_le' (mul_le_mul_of_nonneg_right (by grw [l, h.big]) (fibreWeight_nonneg ..)))
  grw [GaussianTensorProducts.ceiling_le ((abs_nonneg _).trans (h.range i)) t fun x l ne => ?_]
  · gcongr; nlinarith [h.big i, add_one_le_exp (L i + 1)]
  rw [trunk (abs_lt.1 l).2.le ne, trunk (by linarith [exp_le_exp.1 (h.site.exp_le k), h.range i]) k.ne]

theorem bridge_deep (ne : deep (S i) (ω i) (B i) p ≠ 0) : bridge (q i) (c i) p = 0 :=
  by_contra fun k => ((bridge_spec (h.pos i) p).2.2.1 k).not_ge (h.site.le_of_deep (h.one_le i) ne (h.mem i) (h.second i))

theorem exists_fibres : ∃ u v, Fibre R u ∧ Fibre R v ∧ ∀ i p, deep (S i) (ω i) (B i) p ≠ 0 → (s i).total p = u i p ∧ (s i).stump (q i) (c i) a p = v i p := by
  choose! x y bx by' e using fun i => (s i).deep a
  refine ⟨_, _, h.site.fibre_sum (h.bQ.mul h.bω) bx, (h.site.fibre_fibreSum.const_mul h.bω).add (h.site.fibre_sum h.bQ by'), fun i p ne => ?_⟩
  rw [Stumps.stump, h.bridge_deep ne, mul_zero, sub_zero]
  obtain ⟨k, z⟩ | ⟨r, m, o, z⟩ := setFibre_eq_zero_or_eq_primeFibre (S := S i) (fun _ => h.site.prime) p
  · have sum (x : ℕ → ℝ) : ∑ q ∈ S i, x q * zp q p = 0 := sum_eq_zero fun q m => by rw [k q m, mul_zero]
    have e := (s i).eq_zero z
    rw [sum, sum, z, e.1, (e.2 a).1, (e.2 a).2]; simp
  obtain ⟨σ, k, -, l, -⟩ := (h.site.of_deep (h.one_le i) ne m).resolve_left (o.ne' ·.1)
  have sum (x : ℕ → ℝ) : ∑ q ∈ S i, x q * zp q p = x r * zp r p :=
    sum_eq_single_of_mem r m fun q k ne => mul_eq_zero_of_right _ (primeFibre_eq_zero_of_ne (h.site.prime m) o (h.site.prime k) ne)
  rw [sum, sum, (s i).associatedObject_eq k, z, min_eq_right l.le, add_right_inj]; exact e i r m k o l

theorem outer_deep {c : ι → ℝ} (l : ∀ i, exp (|α i a| + 1) ≤ c i) : ∃ u, Fibre R u ∧ ∀ i p, deep (S i) (ω i) (B i) p ≠ 0 → outer (q i) (c i) p = u i p :=
  ⟨_, h.fibre_outer.sub ((h.site.fibre' h.mem).div_const (.inv_of_le one_pos (Site.one_le l))), fun i p ne => by
    rw [outer, curve_of_le (by linarith [Site.one_le l i]) (h.site.le_of_deep (h.one_le i) ne (h.mem i) (l i))]⟩

theorem polar_deep : ∃ u, Fibre R u ∧ ∀ i p, deep (S i) (ω i) (B i) p ≠ 0 → (s i).polar (q i) (c i) p = u i p :=
  let ⟨_, _, u, _, x⟩ := h.exists_fibres; let ⟨_, v, y⟩ := h.outer_deep h.first; let ⟨_, w, z⟩ := h.outer_deep h.second
  ⟨_, (((h.fibre.const_mul ((Bounded.const 2).mul h.bQ)).sub u).add v).add w, fun i p ne => by rw [Stumps.polar, (x i p ne).1, y i p ne, z i p ne]⟩

end Ready
end GaussianTensorProducts
