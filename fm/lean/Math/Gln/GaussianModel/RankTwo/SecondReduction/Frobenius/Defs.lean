import Gln.GaussianModel.RankTwo.Lattices.DegreeOnePrimes
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.CoordinateRanks
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps
import Mathlib.Data.Matrix.Composition

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Polynomial
open GaussianFoundations.Motives (Qbar)

def subst {A : Type} [Semiring A] (m : ℕ) (ξ : A) : Matrix (Fin m) (Fin m) A := .of fun k l => l.1.choose k • ξ ^ (l.1 - k)

def mulMod (n : ℕ) (f g : Fld[X]) : Matrix (Fin n) (Fin n) Fld := .of fun u v => (g * X ^ v.1 %ₘ f).coeff u

def shiftMatrix (m n : ℕ) (f g : Fld[X]) : Matrix (Fin m × Fin n) (Fin m × Fin n) Fld := Matrix.comp _ _ _ _ Fld ((subst m g).map (mulMod n f))

def fermat (q : ℕ) (t a : Fld) : Fld[X] := C t⁻¹ * ((X - C a) ^ q + C a - X ^ q)

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] (W : AllFields τ L)

abbrev act {ι : τ → Type} (R : Chart ι) (a : ∀ i, Matrix (ι i) (ι i) Fld) : L.Map Unit Unit := Legs.Exact.op (W.wide datum.emb).toMatrices R a

variable {W} in
def shift {m n : Width τ} (F : Frame W m) (G : Frame W n) (f : τ → Fld[X]) (g : Fld[X]) : L.Map Unit Unit :=
  if d : Disjoint F.chart.sites G.chart.sites then act W (F.chart.tens G.chart d) fun i => shiftMatrix (m i) (n i) (f i) g else 0

variable {W} in
def IsProj {n : Width τ} (F : Frame W n) (b : Fld) (v c : ℝ) (f : L.Map Unit Unit) : Prop :=
  ∀ x, f x ∈ F.kernel Unit (v + c) (datum.emb b) v ∧ x - f x ∈ F.kernel Unit 1 (datum.emb b + 1) c

def Divisible {J : Type} {ι : J → τ → Type} (𝒰 : Ultrafilter J) (q : J → RayPrime) (θ : ℝ) (a : ∀ j i, Matrix (ι j i) (ι j i) Fld) : Prop :=
  ∀ᶠ j in 𝒰, ∀ᶠ i in τ.𝒰, ∀ u v, (q j).abv (a j i u v) ≤ ((q j : ℕ) : ℝ) ^ (-θ * τ.N i)

variable (Ω) in
structure Huge where
  J : Type
  [countable : Countable J]
  𝒰 : Ultrafilter J
  q : J → RayPrime
  tendsto_q : Tendsto (fun j => (q j : ℕ)) 𝒰 atTop
  point : Galois.Point (FieldUltrapower 𝒰 L) Ω
  exists_value {n : J → Width τ} (F : ∀ j, Frame W (n j)) {a : ∀ j i, Matrix (Fin (n j i)) (Fin (n j i)) Fld} : (∀ j, Adic.Admissible (a j)) →
    (∀ θ < 0, Divisible 𝒰 q θ a) → ∃ g : Ω.Map Unit Unit, point (ulim 𝒰 fun j => (act W (F j).chart (a j)).graph) = g.graph
  value_zero {n : J → Width τ} (F : ∀ j, Frame W (n j)) {a : ∀ j i, Matrix (Fin (n j i)) (Fin (n j i)) Fld} {θ} : (∀ j, Adic.Admissible (a j)) →
    0 < θ → Divisible 𝒰 q θ a → point (ulim 𝒰 fun j => (act W (F j).chart (a j)).graph) = (0 : Ω.Map Unit Unit).graph

attribute [instance] Huge.countable

namespace Huge
variable {W} (H : Huge Ω W)

def lim {ι : Type} [Finite ι] (X : H.J → L.Sub ι) : Ω.Sub ι := H.point (ulim H.𝒰 X)

abbrev old {ι : Type} [Finite ι] (X : L.Sub ι) : Ω.Sub ι := H.lim fun _ => X

def HasValue (f : H.J → L.Map Unit Unit) (g : Ω.Map Unit Unit) : Prop := (H.lim fun j => (f j).graph) = g.graph

def value (f : H.J → L.Map Unit Unit) : Ω.Map Unit Unit := Classical.epsilon (H.HasValue f)

end Huge

variable (Ω) in
structure Setting extends Huge Ω W where
  t : J → Fld
  val_t (j) : (q j).abv (t j) = ((q j).1 : ℝ)⁻¹
  n : J → ℕ
  tendsto_n : Tendsto n 𝒰 atTop
  (M Mc Mz : Width τ)
  Mq : J → Width τ
  [linear : M.Linear]
  scale_pos : 0 < M.scale
  level (j) : ∀ᶠ i in τ.𝒰, Mq j i = (q j).1 * M i
  (m ε ζ : ℝ)
  ratio_c : M.Ratio Mc m
  ratio_z : M.Ratio Mz ζ
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 2
  lt_ζ : 2 * ε < ζ
  P : Frame W M
  C : Frame W Mc
  Z : Frame W Mz
  (Q Q' : ∀ j, Frame W (Mq j))
  lines : Set Site
  sources : Set Site
  countable_lines : lines.Countable
  countable_sources : sources.Countable
  Q_le (j) : (Q j).sites ⊆ lines
  Q'_le (j) : (Q' j).sites ⊆ lines
  Q_Q' (j) : Disjoint (Q j).sites (Q' j).sites
  apart : [P.sites, C.sites, Z.sites, lines, sources].Pairwise Disjoint

attribute [instance] Setting.linear

namespace Setting
variable {W} (S : Setting Ω W)

inductive Letter (p : RayPrime) (T : Set Site) : (S.J → L.Map Unit Unit) → Prop
  | matrix {n : Width τ} (F : Frame W n) {a : ∀ i, Matrix (Fin (n i)) (Fin (n i)) Fld} : F.sites ⊆ T → Adic.Admissible a → (∀ i u v, p.abv (a i u v) ≤ 1) →
    Letter p T fun _ => act W F.chart a
  | left {b : Fld} {v c f} : p.abv b ≤ 1 → 0 ≤ v → 0 ≤ c → v + c ≤ 1 → (∀ j, IsProj (S.Q j) b v c (f j)) → Letter p T f
  | right {b : Fld} {v c f} : p.abv b ≤ 1 → 0 ≤ v → 0 ≤ c → v + c ≤ 1 → (∀ j, IsProj (S.Q' j) b v c (f j)) → Letter p T f

def scaling (s : ℤ) (j : S.J) : L.Map Unit Unit := act W S.C.chart fun _ => .diagonal fun k => S.t j ^ (s * k.1)

def Intrinsic (p : RayPrime) (T : Set Site) (U : Ω.Map Unit Unit) : Prop := ∃ Ψ : ℕ → S.J → L.Map Unit Unit,
  (∀ n, Ψ n ∈ Subring.closure {f | S.Letter p T f}) ∧ S.HasValue (fun j => S.scaling 1 j * Ψ (S.n j) j * S.scaling (-1) j) U

def ev (a : Fld) : Ω.Map Unit Unit :=
  S.value fun j => shift S.C (S.Q j) (fun i => (X - Polynomial.C a) ^ (S.Mq j).len S.ε i) (fermat (S.q j).1 (S.t j) a)

def blur : Ω.Map Unit Unit := S.value fun _ => shift S.C S.Z (fun i => X ^ S.Mz i) X

abbrev step (a : Fld) : Ω.Sub Unit := S.old (S.P.kernel Unit 1 (datum.emb a) S.ε)

structure Derivatives where
  sites : Set Site
  countable : sites.Countable
  apart : Disjoint sites (S.lines ∪ S.sources)
  U : Fld → (Ω.Map Unit Unit)ˣ
  on (a) : (On (sites ∪ S.lines)).HasMap (U a).1
  intrinsic {p : RayPrime} {a : Fld} : p.abv a ≤ 1 → S.Intrinsic p sites (U a).1 ∧ S.Intrinsic p sites (U a)⁻¹.1
  image_step (a) : (U a).1.image (S.step a) = S.step a
  image_polys (a) {s} : 0 ≤ s → (U a).1.image (S.old (S.C.polys Unit s)) = S.old (S.C.polys Unit s)
  bound (s : Finset Fld) {N : Ω.Sub Unit} {K : Fld → Ω.Sub Unit} {v w : ℝ} : On S.sources N → (∀ a ∈ s, On (S.C.sites ∪ S.sources) (K a)) →
    0 ≤ v → v + S.m < w → w ≤ 1 / 2 →
    exc (S.old (S.P.polys Unit v) ⊓ N) (s.inf fun a => (U a).1.preimage (S.step a ⊔ K a)) ≤
      exc ((S.lim fun j => (S.Q j).polys Unit w) ⊓ N) (s.inf fun a => (S.ev a).preimage (K a)) + 2 * S.ε * ∑ a ∈ s, dist (S.blur.image (K a)) (K a)

end Setting

class HasDerivatives : Prop where
  out {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] {W : AllFields τ L} (S : Setting Ω W) : Nonempty S.Derivatives

end RankTwoForms.Integers.Frobenius
