import Gln.GaussianModel.TensorProducts.IntersectionNumbers.Rules
import Gln.GaussianModel.TensorProducts.IntersectionNumbers.Profiles
import Gln.GaussianModel.TensorProducts.Base.Label
import Gln.GaussianModel.TensorProducts.Base.OnePrime

noncomputable section
namespace GaussianTensorProducts.Number
open Grand Grand.Limit Real Theory Finset

variable {I P ι κ : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R α β ω c : ι → ℝ} {𝒯 : Theory R P} {ρ : ℝ} {W B f : ι → P → ℝ} {X X' : ι → Loc P}
  {y : ι → Cls P} {S : ι → Finset ℕ} {A : Set ℕ} {a : ι → ℝ → ℝ}

def profile (α : ℝ) (a : ℝ → ℝ) (p : P) : ℂ := (exp (half n / 2 * spot α p) * a (spot α p) : ℝ)

def shaped (ρ α : ℝ) (a : ℝ → ℝ) (X : Loc P) : Loc P := cut (fun p => strip ρ α p / 2) * (lab (profile α a) * X)

def own (S : Finset ℕ) (ω : ℝ) (B : P → ℝ) (p : P) : ℝ := min (B p) (ω * zs S p)

theorem deep_add_own_eq (S ω B) (p : P) : deep S ω B p + own S ω B p = B p := by unfold deep own; grind

@[simp] theorem zs_singleton_eq_zp (q) (p : P) : zs {q} p = zp q p := sum_singleton ..

theorem curve_le {q : ℕ} {c σ : ℝ} {p : P} (pr : q.Prime) (z : 1 ≤ c) (h : tau p σ ≠ 0) : |curve q c p| ≤ exp |σ| * tau p σ := by
  have e : tau p σ ≤ exp |σ| * tau p σ := le_mul_of_one_le_left (tau_nonneg ..) (one_le_exp (abs_nonneg σ))
  rw [curve, abs_of_nonneg (le_min (fibreWeight_nonneg ..) (div_nonneg (zp'_nonneg ..) (zero_le_one.trans z)))]
  obtain l | l := le_or_gt (zp q p) (tau p σ)
  · exact (min_le_left ..).trans (l.trans e)
  have : tau p σ = exp (-σ) * zp' q p := by have := tau_eq_min pr ((tau_nonneg ..).trans_lt l) h l.le; grind
  rw [this, ← mul_assoc, ← exp_add]
  exact (min_le_right ..).trans ((div_le_self (zp'_nonneg ..) z).trans (le_mul_of_one_le_left (zp'_nonneg ..) (one_le_exp (by linarith [le_abs_self σ]))))

structure Primes (𝒯 : Theory R P) (A : Set ℕ) (S : ι → Finset ℕ) : Prop where
  le : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i, ∀ q ∈ S i, (q : ℝ) ≤ Q i
  prime (i) : ∀ q ∈ S i, q.Prime
  mem (i) : ∀ q ∈ S i, q ∈ A
  good (i) : ∀ q ∈ S i, ∀ p, 0 < zp q p → p ∈ 𝒯.good i

namespace Primes
variable (s : Primes 𝒯 A S)
include s

theorem card : Bounded R fun i => (#(S i) : ℝ) := let ⟨_, b, h⟩ := s.le; Base.bounded_card b h

theorem normed : Normed R fun i (p : P) => zs (S i) p := let ⟨_, b, h⟩ := s.le; .of_convex (fun _ => isConvex_zs _) (boundedSize_zs b h)

theorem eq_zero {i p} (h : p ∉ 𝒯.good i) : zs (S i) p = 0 := (setFibre_eq_zero_or_eq_primeFibre (s.prime i) p).elim And.right fun ⟨q, m, z, _⟩ => (h (s.good i q m p z)).elim

theorem isOver : Over R 𝒯.good fun i => zs (S i) := .of_zero fun _ _ => s.eq_zero

theorem comp (e : κ → ι) {S' : κ → Finset ℕ} (l : ∀ k, S' k ⊆ S (e k)) : Primes (𝒯.comp e) A S' :=
  let ⟨_, b, h⟩ := s.le
  ⟨⟨_, b.comp e, fun k q m => h _ q (l k m)⟩, fun k q m => s.prime _ q (l k m), fun k q m => s.mem _ q (l k m), fun k q m => s.good _ q (l k m)⟩

theorem terms : Primes (𝒯.terms S) A fun x => {x.2.1} := s.comp _ fun x => singleton_subset_iff.2 x.2.2

theorem good_own_of_bounded (w : Bounded R ω) (g : 𝒯.full.Good B) : 𝒯.full.Good fun i => own (S i) (ω i) (B i) := good_min g ((s.normed.actual 𝒯).good.const_mul w)

theorem good_deep (w : Bounded R ω) (g : 𝒯.full.Good B) : 𝒯.full.Good fun i => deep (S i) (ω i) (B i) :=
  good_max (g.sub ((s.normed.actual 𝒯).good.const_mul w)) .zero

end Primes

structure Placed (𝒯 : Theory R P) (ρ : ℝ) (α : ι → ℝ) (X : ι → Loc P) : Prop where
  pos : 0 < ρ
  short : ρ ≤ 1 / 8
  primes (i) : 𝒯.good i ⊆ placesOver {q | 5 ≤ q}
  bounded : Bounded R fun i => exp |α i|
  supportedTest : IsSupportedTest 𝒯 (fun i => near ρ (α i)) (fun i p => strip ρ (α i) p / 2) X

structure IsBand (𝒯 : Theory R P) (ρ : ℝ) (α : ι → ℝ) (B : ι → P → ℝ) : Prop where
  normed : Normed R B
  nonneg (i p) : 0 ≤ B i p
  near : 𝒯.Near (fun i => strip ρ (α i)) B

namespace IsBand
variable (b : IsBand 𝒯 ρ α B)
include b

theorem comp (e : κ → ι) : IsBand (𝒯.comp e) ρ (fun k => α (e k)) fun k => B (e k) := ⟨b.normed.comp e, fun _ => b.nonneg _, b.near.comp e⟩

theorem abs_own_eq_self (z : ∀ i, 1 ≤ ω i) (i p) : |own (S i) (ω i) (B i) p| = own (S i) (ω i) (B i) p :=
  abs_of_nonneg (le_min (b.nonneg i p) (mul_nonneg (zero_le_one.trans (z i)) (setFibre_nonneg ..)))

theorem under_positionTest (z : ∀ i, 1 ≤ ω i) : GaussianTensorProducts.Under R (fun i => own (S i) (ω i) (B i)) B := .of_le fun i p => (b.abs_own_eq_self z i p).trans_le (min_le_left ..)

theorem under_own_zs (w : Bounded R ω) (z : ∀ i, 1 ≤ ω i) : GaussianTensorProducts.Under R (fun i => own (S i) (ω i) (B i)) fun i => zs (S i) :=
  .of_le_mul w fun i p => (b.abs_own_eq_self z i p).trans_le (min_le_right ..)

theorem deep_under (z : ∀ i, 1 ≤ ω i) : GaussianTensorProducts.Under R (fun i => deep (S i) (ω i) (B i)) B := .of_le fun i p => by
  rw [abs_of_nonneg (a := deep ..) (le_max_right ..)]; linarith [deep_add_own_eq (S i) (ω i) (B i) p, abs_eq_self.1 (b.abs_own_eq_self (S := S) z i p)]

end IsBand

namespace Placed
variable (x : Placed 𝒯 ρ α X)
include x

theorem comp (e : κ → ι) : Placed (𝒯.comp e) ρ (fun k => α (e k)) fun k => X (e k) := ⟨x.pos, x.short, fun _ => x.primes _, x.bounded.comp e, x.supportedTest.comp e⟩

theorem conj : Placed 𝒯 ρ α fun i => Loc.conj (X i) := { x with supportedTest := x.supportedTest.conj }

theorem roofed : 𝒯.full.HasVerticalGraphs fun i => |α i| + 1 :=
  hasVerticalGraphs_full (fun i _ m => z_of_over (x.primes i m)) (fun _ => by positivity) (bounded_exp x.bounded 1 1 (by simp))

theorem good : 𝒯.full.Good fun i => strip ρ (α i) := (x.roofed.slim_strip_of_le x.pos fun _ => by linarith [x.short]).good

theorem exists_isBand₂ : ∃ B, IsBand 𝒯 ρ α B := let ⟨B, a, e, z⟩ := x.good.exists_nonneg fun _ p _ => strip_nonneg x.pos p; ⟨B, a.normed, z, e⟩

theorem label (l : Lip R a) : 𝒯.full.Label (fun i => strip ρ (α i)) fun i p => a i (spot (α i) p) := by
  obtain ⟨K, k, h⟩ := l
  refine label_full (χ := fun i σ => a i σ) x.bounded x.primes x.pos x.short ⟨K, k, fun i σ _ => ⟨by simpa using (h i σ).1, fun s _ => ?_⟩⟩
  rw [← Complex.ofReal_sub, Complex.norm_real]
  exact ((h i σ).2 s).trans (by gcongr; linarith [add_one_le_exp (K i)])

theorem profile (s : Shape R (ρ / 2) α a) : 𝒯.full.Label (fun i p => strip ρ (α i) p / 2) fun i => profile (α i) (a i) :=
  (x.label (s.exp_mul (by linarith [x.short]) (half n / 2)).lip).mono x.supportedTest.test.slim (.const 2⁻¹) fun _ _ _ => by linarith

theorem shaped (s : Shape R (ρ / 2) α a) : Placed 𝒯 ρ α fun i => shaped ρ (α i) (a i) (X i) := by
  have l := x.profile s
  refine { x with supportedTest := ⟨(l.isTest.mul x.supportedTest.test).congr_null (Null.zero.congr fun i => ?_) fun i => (Step.cut _).mul ((Step.lab _).mul (x.supportedTest.tame.step i)),
    (x.supportedTest.lives.mul_left l.isTest.tame).congr fun _ => mul_assoc ..⟩ }
  simp [Number.shaped, mul_sub, ← mul_assoc]

theorem fits_of_le {Q : ι → ℝ} (g : 𝒯.full.Good W) (b : Bounded R Q) (z : ∀ i, 0 ≤ Q i) (l : ∀ i p σ, tau p σ ≠ 0 → |W i p| ≤ Q i * exp |σ| * tau p σ) :
    Fits 𝒯 (fun i => near ρ (α i)) (fun i p => strip ρ (α i) p / 2) W := by
  refine ⟨g, _, (b.mul (bounded_exp x.bounded 1 1 fun _ => le_rfl)).mul (.const 2), fun i p _ ⟨σ, e, h⟩ => (l i p σ h).trans ?_⟩
  have := tau_nonneg p σ
  have := z i
  rw [strip_eq x.pos x.short h e, mul_assoc _ 2, mul_div_cancel₀ _ two_ne_zero]
  gcongr; linarith [abs_sub_abs_le_abs_sub σ (α i), x.short]

theorem fits_own_strip (x' : Placed 𝒯 ρ β X') (s : Primes 𝒯 A S) (w : Bounded R ω) (z : ∀ i, 1 ≤ ω i) :
    Fits 𝒯 (fun i => near ρ (α i)) (fun i p => strip ρ (α i) p / 2) fun i => own (S i) (ω i) (strip ρ (β i)) := by
  have pos (i) := zero_le_one.trans (z i)
  refine x.fits_of_le (s.good_own_of_bounded w x'.good) (w.mul (bounded_exp x'.bounded 1 1 fun _ => le_rfl)) (fun i => mul_nonneg (pos i) (exp_nonneg _)) fun i p σ h => ?_
  have := pos i
  have := tau_nonneg p σ
  rw [own, abs_of_nonneg (le_min (strip_nonneg x.pos p) (mul_nonneg (pos i) (setFibre_nonneg ..)))]
  by_cases k : strip ρ (β i) p = 0
  · exact (min_le_left ..).trans (k.trans_le (by positivity))
  obtain ⟨-, e⟩ | ⟨q, m, o, e⟩ := setFibre_eq_zero_or_eq_primeFibre (s.prime i) p
  · rw [e, mul_zero]; exact (min_le_right ..).trans (by positivity)
  obtain ⟨t, l, -, le⟩ := exists_of_strip x.pos x.short k
  rw [e, mul_assoc (ω i), mul_assoc (ω i), ← exp_add]
  refine (min_le_min_right _ le).trans (min_tau_le (s.prime i q m) o h (z i) (one_le_exp (by positivity)) (exp_le_exp.2 ?_))
  linarith [(abs_lt.1 l).1, le_abs_self σ, neg_abs_le (β i), x.short]

theorem fits_curve {q : ℕ} (pr : q.Prime) (z : ∀ i, 1 ≤ c i) (g : 𝒯.full.Good fun i => curve q (c i)) :
    Fits 𝒯 (fun i => near ρ (α i)) (fun i p => strip ρ (α i) p / 2) fun i => curve q (c i) :=
  x.fits_of_le g (.const 1) (by simp) fun i _ _ h => by simpa using curve_le pr (z i) h

theorem fits_mul {S S'} (h : Fits 𝒯 S (fun i p => strip ρ (α i) p / 2) W) (k : Fits 𝒯 S' (fun i p => strip ρ (β i) p / 2) W) :
    Fits 𝒯 (fun i => S i ∩ S' i) (fun i p => min (strip ρ (α i) p / 2) (strip ρ (β i) p / 2)) W := by
  obtain ⟨Q, q, l⟩ := h.le
  obtain ⟨Q', q', l'⟩ := k.le
  have z (α) (p : P) := div_nonneg (strip_nonneg (α := α) x.pos p) zero_le_two
  exact ⟨h.good, _, q.max q', fun i p m s => min_rec' (|W i p| ≤ _ * ·) ((l i p m s.1).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (z _ p)))
    ((l' i p m s.2).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (z _ p)))⟩

theorem null (s : Shape R (ρ / 2) α a) {q : ℕ} (ne : q ≠ 0) (r r' : ℝ) (b : Bounded R c) :
    𝒯.full.Null fun i => dv (fun p => r * strip ρ (α i) p + r' * zp q p + c i * zp' q p) * Number.shaped ρ (α i) (a i) (X i) := by
  have u := x.supportedTest.test.slim
  have fin (i) (p : P) (_ : p ∈ 𝒯.full.good i) (h : strip ρ (α i) p / 2 ≠ 0) := (z_eq_zero_of_band_ne_zero (div_ne_zero_iff.1 h).1).2
  refine (((((x.roofed.null_strip (α := α) x.pos (fun _ => by linarith [x.short]) u fin).smul (.const (r : ℂ))).add
    (((x.roofed.null_dv_zp (.const _) fun _ => ne).mul_left (.cut u)).smul (.const (r' : ℂ)))).add
    ((x.roofed.null_zp' (.const _) (fun _ => ne) u fin).smul b.ofReal)).mul (x.shaped s).supportedTest.tame).congr fun i => ?_
  rw [divisor_add₂, divisor_add₂, divisor_const_mul, divisor_const_mul, divisor_const_mul, Number.shaped]
  conv_rhs => rw [← cut_mul_self]
  simp only [Algebra.smul_def]; ring

theorem split (b : IsBand 𝒯 ρ α B) (s : Primes 𝒯 A S) (w : Bounded R ω) (z : ∀ i, 1 ≤ ω i) (h : Evals R 𝒯.good B X (fun i => strip ρ (α i)) y) :
    ∃ (d : ι → Cls P) (o : ι → ℕ → Cls P), Evals R 𝒯.good (fun i => deep (S i) (ω i) (B i)) X (fun i => deep (S i) (ω i) (strip ρ (α i))) d ∧
      Evals (fun k : Σ i, S i => R k.1) (𝒯.terms S).good (fun k => zs {k.2.1}) (X ·.1) (fun k => own {k.2.1} (ω k.1) (strip ρ (α k.1))) (fun k => o k.1 k.2) ∧
      Evals R 𝒯.good (fun i => zs (S i)) X (fun i => own (S i) (ω i) (strip ρ (α i))) (fun i => ∑ q ∈ S i, o i q) ∧
      Err R 𝒯.good B fun i => y i - (d i + ∑ q ∈ S i, o i q) := by
  have fo := x.fits_own_strip x s w z
  have pos (S i) (p : P) : 0 ≤ own S (ω i) (strip ρ (α i)) p := le_min (strip_nonneg x.pos p) (mul_nonneg (zero_le_one.trans (z i)) (setFibre_nonneg ..))
  have le (k : Σ i, S i) (B) (p : P) : own {k.2.1} (ω k.1) B p ≤ own (S k.1) (ω k.1) B p :=
    min_le_min_left _ (mul_le_mul_of_nonneg_left (by simpa using primeFibre_le_setFibre k.2.2 p) (zero_le_one.trans (z _)))
  have fd := x.supportedTest.fits.of_le (s.good_deep w x.good) (.const 2) fun i p _ => by
    rw [abs_of_nonneg (a := deep ..) (le_max_right ..)]; linarith [deep_add_own_eq (S i) (ω i) (strip ρ (α i)) p, pos (S i) i p]
  obtain ⟨d, hd⟩ := x.supportedTest.exists_evals (V := fun i => deep (S i) (ω i) (B i)) fd ((b.normed.sub (s.normed.const_mul w)).max (.const .zero))
    ((b.near.sub .refl).max .refl) .refl
  have x' := x.comp (Sigma.fst (β := (S ·)))
  obtain ⟨o, ho⟩ := x'.supportedTest.exists_evals (V := fun k : Σ i, S i => own {k.2.1} (ω k.1) (B k.1)) (x'.fits_own_strip x' s.terms (w.comp Sigma.fst) (z ·.1))
    ((b.normed.comp Sigma.fst).min (s.terms.normed.const_mul (w.comp Sigma.fst))) ((b.near.comp Sigma.fst).min .refl) .refl
  obtain ⟨o, rfl⟩ : ∃ f : ι → ℕ → Cls P, o = fun k => f k.1 k.2 := ⟨fun i q => if m : q ∈ S i then o ⟨i, q, m⟩ else 0, by simp⟩
  obtain ⟨U, t, l, -⟩ := x.supportedTest.exists_domain fo fo
  have all : Evals R 𝒯.good (fun i => own (S i) (ω i) (B i)) X (fun i => own (S i) (ω i) (strip ρ (α i))) fun i => ∑ q ∈ S i, o i q := by
    refine (Evals.sum_right (𝒯 := 𝒯.full) (W := fun i q => own {q} (ω i) (strip ρ (α i))) t s.card
      ((l.comp Sigma.fst).of_le fun k p _ => (abs_of_nonneg (pos ..)).trans_le (le ..))
      (ho.mono (.of_le fun k p => ((b.comp Sigma.fst).abs_own_eq_self (S := fun k : Σ i, S i => {k.2.1}) (z ·.1) k p).trans_le (le ..)))).congr (fun _ => rfl) (fun i p _ => ?_) fun _ => rfl
    have zero {S} (e : zs S p = 0) : own S (ω i) (strip ρ (α i)) p = 0 := by simp [own, e, strip_nonneg x.pos]
    obtain ⟨k, e⟩ | ⟨q, m, k, e⟩ := setFibre_eq_zero_or_eq_primeFibre (s.prime i) p
    · exact (sum_eq_zero fun q m => zero (by simpa using k q m)).trans (zero e).symm
    · rw [sum_eq_single_of_mem q m fun r m' ne => zero (by simpa using primeFibre_eq_zero_of_ne (s.prime i q m) k (s.prime i r m') ne), own, own, e, zs_singleton_eq_zp]
  exact ⟨d, o, hd, ho.mono ((b.comp Sigma.fst).under_own_zs (w.comp _) (z ·.1)), all.mono (b.under_own_zs w z),
    h.unique ((x.supportedTest.evals_add fd fo (hd.mono (b.deep_under z)) (all.mono (b.under_positionTest z))).congr (fun _ => rfl) (fun _ _ _ => deep_add_own_eq ..) fun _ => rfl)⟩

end Placed

end GaussianTensorProducts.Number
