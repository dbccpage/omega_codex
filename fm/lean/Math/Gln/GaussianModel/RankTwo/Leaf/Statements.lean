import Gln.GaussianModel.RankTwo.Leaf.Defs
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset ValuedField
open GaussianFoundations.Motives (Qbar)
open scoped BigOperators

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {𝒜 : Line τ F} {𝓕 : Functions 𝒜}

def target (A : Pt → F.Sub ι) : ℝ := Nat.card ι - rank A

def Line.times (𝒜 : Line τ F) (v : ℕ) (ε : ℝ) (A : Pt → F.Sub ι) (z : Pt) : F.Sub (Fin v × ι) := (𝒜.zeros v z.2 ε).left ι ⊔ (A z).right (Fin v)

variable (𝓕) in
structure Heights where
  ht {ι : Type} [Finite ι] : (Pt → F.Sub ι) → ℝ
  nonneg {ι : Type} [Finite ι] {A : Pt → F.Sub ι} : 𝓕.Fn A → 0 ≤ ht A
  const {ι : Type} [Finite ι] (X : F.Sub ι) : ht (fun _ => X) = 0
  le_size {b} {A : Pt → F.Sub Unit} : 𝓕.Size b A → ht A ≤ b
  inf {ι : Type} [Finite ι] {A B : Pt → F.Sub ι} : 𝓕.Fn A → 𝓕.Fn B → ht (fun z => A z ⊓ B z) ≤ ht A + ht B
  map {ι κ : Type} [Finite ι] [Finite κ] {A : Pt → F.Sub ι} (f : Mat ι κ) : 𝓕.Fn A → ht (fun z => (A z).map f) ≤ ht A
  comap {ι κ : Type} [Finite ι] [Finite κ] {A : Pt → F.Sub ι} (f : Mat κ ι) : 𝓕.Fn A → ht (fun z => (A z).comap f) ≤ ht A
  perm {ι : Type} [Finite ι] {A : Pt → F.Sub ι} (g) : 𝓕.Fn A → ht (fun z => GaussianFoundations.perm g (A z)) ≤ ht A
  affine {ι : Type} [Finite ι] {A : Pt → F.Sub ι} {k : FldInt} (w : Pt) : k ≠ 0 → 𝓕.Fn A → ht (fun z => A (dilate k z + w)) ≤ ht A
  poly (v : ℕ) {ε} : 0 < ε → ht (fun z => 𝒜.zeros v z.2 ε) ≤ ε * v
  mul {ι κ : Type} [Finite ι] [Finite κ] {A : Pt → F.Sub ι} {B : Pt → F.Sub κ} {S} : 𝓕.Fn A → 𝓕.Fn B → (∀ z, On S (A z)) → (∀ z, On Sᶜ (B z)) →
    ht (fun z => (A z).left κ ⊔ (B z).right ι) ≤ target B * ht A + target A * ht B
  move (C : ℝ) {η : ℝ} : 0 < η → ∃ v M, ∀ (A n) (S : Set Site), n ≤ C → 𝓕.Fn A → 𝓕.Nearly A n v M → S.Countable → (∀ z, On (𝒜.sites ∪ S)ᶜ (A z)) →
    ∃ B, 𝓕.Fn B ∧ (∀ z, On (𝒜.sites ∪ S)ᶜ (B z)) ∧ (∀ᶠ z in generic, dist (A z) (B z) ≤ η) ∧ ht B ≤ corank A * n + η

namespace Place
variable (V : Place 𝓕 K) (A : Pt → F.Sub ι) (P : Ultrafilter Pt)

def Over (w : Qbar) (t : ℚ) : Prop := Tendsto Prod.snd (P : Filter Pt) (disc V.abs V.p w t)

def length (L L' : K.Mod ι) (θ : Angle) : ℝ := ultrafilterLimitMean P fun z => len L (L' ⊔ sub (V.emb (A (z + (θ, 0)))))

def exponent (M M' : K.Mod ι) (θ : Angle) : ℝ := V.length A P M' M θ - V.length A P M M' θ

def level (w : Qbar) (t : ℚ) (x : Qbar) : ℝ := -Real.logb V.p (max ((V.p : ℝ) ^ (-t : ℝ)) (V.abs (w - x)))

def Jensen (H : Heights 𝓕) : Prop := ∀ {ι α β : Type} [Finite ι] {A : Pt → F.Sub ι} {M : K.Mod ι} (M' : β → K.Mod ι) (u : Finset β) (s : Finset α)
  (P : α → Ultrafilter Pt) (w : α → Qbar) (t : α → ℚ) (c : β → α → ℝ) (a : β → ℝ) (b : ℝ), 𝓕.Fn A → ValuedField.span M = ⊤ → (∀ X, sub X ≤ M → X = ⊥) →
    (∀ j, M' j ≲ M ∧ M ≲ M' j) → (∀ i ∈ s, V.Over (P i) (w i) (t i)) → (∀ j ∈ u, ∑ i ∈ s, c j i = 0) →
    (∀ j ∈ u, ∀ x, a j ≤ ∑ i ∈ s, c j i * V.level (w i) (t i) x) → (∀ x, ∑ j ∈ u, ∑ i ∈ s, c j i * V.level (w i) (t i) x ≤ b) →
    ∑ j ∈ u, ∑ i ∈ s, c j i * ∫ θ, V.exponent A (P i) M (M' j) θ ≤ H.ht A * (b - ∑ j ∈ u, a j)

end Place

structure Origin (V : Place 𝓕 K) where
  point : ℕ → Ultrafilter Pt
  «over» (t : ℕ) : V.Over (point t) 0 t
  𝒱 : Ultrafilter ℕ
  le : (𝒱 : Filter ℕ) ≤ atTop

namespace Origin
variable {V : Place 𝓕 K} (O : Origin V)

def short (A : Pt → F.Sub ι) (Y : F.Sub ι) (o : ℝ) (θ : Angle) : ℝ :=
  ultrafilterLimitMean O.𝒱 fun t => V.length A (O.point t) (lat (V.emb Y)) (ball (o * t)) θ / t

structure Linked {𝓛 : Leaf 𝒜} {V : Place 𝓛.toFunctions K} (O : Origin V) : Prop where
  jets (X : Marked 𝓛) (g) (m : ℕ) : ∀ η > 0, ∀ᶠ ε : ℚ in 𝓝[>] 0, ∀ θ, O.short (𝒜.times m ε (X.fn g)) (X.jets g m θ) (m - ε) θ ≤ η * ε
  orders (X : Marked 𝓛) (g) {Y o} : On 𝒜.sitesᶜ Y → 0 ≤ o → O.short (X.fn g) Y o 0 ≤ X.shortOf Y o g

end Origin

structure Generators (H : Heights 𝓕) (α : Type) (v : ℝ) where
  ι : Type
  [finite : Finite ι]
  A : Pt → F.Sub ι
  Y : α → F.Sub ι
  fn : 𝓕.Fn A
  pos : 0 < target A
  ht_le : H.ht A ≤ v * target A
  generates (i) : rank (fun z => Y i ⊔ A z) = Nat.card ι
attribute [instance] Generators.finite

def Generators.HasOrders {H : Heights 𝓕} {α v} (E : Generators H α v) {V : Place 𝓕 K} (O : Origin V) (ψ : α → C(Angle, ℝ)) (η : ℝ) : Prop :=
  ∀ i, ∫ θ, O.short E.A (E.Y i) (ψ i θ) θ ≤ η * target E.A

structure Links (𝓛 : Leaf 𝒜) (H : Heights 𝓛.toFunctions) where
  origin {K : Lin} [Tensor K] [ValuedField K] (V : Place 𝓛.toFunctions K) : Origin V
  linked {K : Lin} [Tensor K] [ValuedField K] (V : Place 𝓛.toFunctions K) : (origin V).Linked
  units {α : Type} [Finite α] (ψ : α → C(Angle, ℝ)) {v : ℕ} {η : ℝ} : 0 < v → 0 < η → (∀ i θ, 0 ≤ ψ i θ) → (∀ i, ∫ θ, ψ i θ < v) →
    ∃ E : Generators H α v, ∀ {K : Lin} [Tensor K] [ValuedField K] (V : Place 𝓛.toFunctions K), E.HasOrders (origin V) ψ η

def fold (p : RayPrime) (i : ℕ) (f : Angle → ℝ) (θ : Angle) : ℝ := 𝔼 b ∈ range (p.1 ^ i), f (θ + (b * p.inv ^ i : Adele))

def laplace (p : RayPrime) (j : ℕ) (r : ℝ) (f : Angle → ℝ) (θ : Angle) : ℝ :=
  ∑' i : ℕ, (f θ - fold p (i + j + 1) f θ) / ((r + i + j) * (r + i + j + 1))

structure Term (F K : Lin) [Tensor K] [ValuedField K] (ι : Type) [Finite ι] where
  (M L : K.Mod ι)
  Y : F.Sub ι
  o : ℝ
  nonneg : 0 ≤ o
  lattice_M : M ≲ ball 0 ∧ ball 0 ≲ M
  lattice_L : L ≲ ball 0 ∧ ball 0 ≲ L

namespace Term
variable (T : Term F K ι) {V : Place 𝓕 K} (O : Origin V) (A : Pt → F.Sub ι)

def order (θ : Angle) : ℝ := T.o * target A - O.short A T.Y T.o θ

def inner (V : Place 𝓕 K) (d : ℝ) : K.Mod ι := T.L ⊓ sub (V.emb T.Y) ⊔ twist (T.o * d) T.L

def rise (V : Place 𝓕 K) (P P' : Ultrafilter Pt) (d : ℝ) (θ : Angle) : ℝ := V.exponent A P T.L T.M θ - V.exponent A P' (T.inner V d) T.M θ

end Term

structure Sheets (H : Heights 𝓕) {V : Place 𝓕 K} (O : Origin V) where
  critical : ℝ
  point : ℚ → Ultrafilter Pt
  «over» (t) : V.Over (point t) 0 t
  periodic {ι : Type} [Finite ι] {A : Pt → F.Sub ι} {L L' : K.Mod ι} {t : ℚ} : 𝓕.Fn A → L ≲ ball 0 → L' ≲ ball 0 ∧ ball 0 ≲ L' → t < critical →
    Function.Periodic (V.length A (point t) L L') (V.p.inv : Angle)
  inside {ι α : Type} [Finite ι] [Finite α] [Nonempty α] {A : Pt → F.Sub ι} (T : α → Term F K ι) {t t' : ℚ} : 𝓕.Fn A → critical < t → t < t' →
    ∫ θ, ⨆ i, ((T i).order O A θ + (T i).rise A V (point t) (point t') (t' - t) θ / (t' - t) -
      laplace V.p 0 (t - critical) (V.exponent A (point t) (T i).M (ball 0)) θ) ≤ H.ht A
  outside {ι α : Type} [Finite ι] [Finite α] [Nonempty α] {A : Pt → F.Sub ι} (T : α → Term F K ι) {t t' : ℚ} : 𝓕.Fn A →
    critical - 1 < t → t < critical → t < t' →
    ∫ θ, ⨆ i, (fold V.p 1 (fun θ => (T i).order O A θ + (T i).rise A V (point t) (point t') (t' - t) θ / (t' - t)) θ -
      laplace V.p 1 (t - critical) (V.exponent A (point t) (T i).M (ball 0)) θ) ≤ H.ht A
  lipschitz {ι : Type} [Finite ι] {A : Pt → F.Sub ι} {M M' : K.Mod ι} {t t' : ℚ} : 𝓕.Fn A → M ≲ ball 0 ∧ ball 0 ≲ M → M' ≲ ball 0 ∧ ball 0 ≲ M' →
    critical - 1 < t → t ≤ t' →
    ∫ θ, |V.exponent A (point t') M M' θ - V.exponent A (point t) M M' θ| ≤ 2 * H.ht A * (t' - t)

class HeightClaims : Prop where
  out {τ : Scale} {F : Lin} [Tensor F] [Complete F] [IsRich F] {𝒜 : Line τ F} (𝓕 : Functions 𝒜) :
    ∃ H : Heights 𝓕, ∀ {K : Lin} [Tensor K] [ValuedField K] (V : Place 𝓕 K), V.Jensen H

class LinkClaims : Prop where
  out {τ : Scale} {F : Lin} [Tensor F] [Complete F] [IsRich F] {𝒜 : Line τ F} (𝓛 : Leaf 𝒜) (H : Heights 𝓛.toFunctions) :
    (∀ {K : Lin} [Tensor K] [ValuedField K] (V : Place 𝓛.toFunctions K), V.Jensen H) → Nonempty (Links 𝓛 H)

class GreenClaims : Prop where
  sheets {τ : Scale} {F K : Lin} [Tensor F] [Complete F] [IsRich F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {H} (l : Links 𝓛 H)
    (V : Place 𝓛.toFunctions K) : V.Jensen H → Nonempty (Sheets H (l.origin V))
  critical {τ : Scale} {F : Lin} [Tensor F] [Complete F] [IsRich F] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {H} (l : Links 𝓛 H) {I : Type} {K : I → Lin}
    [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] (V : ∀ i, Place 𝓛.toFunctions (K i)) (f : Filter I) : (∀ i, (V i).Jensen H) → Liouville V f →
    ∃ S : ∀ i, Sheets H (l.origin (V i)), ∀ η > 0, ∀ᶠ i in f, -η ≤ (S i).critical

end RankTwoForms.Leaf
