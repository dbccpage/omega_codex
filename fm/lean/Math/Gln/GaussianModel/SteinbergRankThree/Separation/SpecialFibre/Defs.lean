import Gln.GaussianModel.SteinbergRankThree.Shimura.Points
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalPlaces
import Gln.GaussianModel.MaassForms.RichFields.Mixture
import Gln.GaussianModel.MaassForms.RichFields.HallStatement

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois Maass NumberField Filter Topology MeasureTheory Finset
open scoped Pointwise

variable [Datum] {K : Lin} [Tensor K] {ι : Type}

abbrev RealAddress := InfinitePlace E → Fin 3 → Fin 3 → ℝ

def re : RealAddress →+ Addr := (realAddr : (InfinitePlace E → M3 ℝ) →+ Addr).comp (.mk' (fun v w => .of (v w)) fun _ _ => rfl)

def size (u : Addr) : ℝ := ‖(fun w i j => realMat u w i j : RealAddress)‖

def mean (R : ℝ) (f : Addr → ℝ) : ℝ := ⨍ v in Metric.closedBall (0 : RealAddress) 1, f (re (R • v))

def unitCell : Set Addr := {u | u ∈ Addr.multiples 1 ∧ size u < 1}

structure IsDilation (β : Eˣ) : Prop where
  small (w : InfinitePlace E) : w β ≤ 1 / 2
  unit (v : Ideles.Place E) : v ≠ lam → v.valuation E β = 1

@[irreducible] def beta : Eˣ := Classical.epsilon IsDilation

def shell : Set RealAddress := {v | ‖v‖ ≤ 1 ∧ 1 ≤ size (addr (algebraMap E D beta⁻¹.1) * re v)}

variable (K) in
structure Coords where
  A : Type
  val : A → CMPoint → (s : ℝ) → Addr → K.Sub Unit
  «on» (a) : ∃ S : Set Site, S.Countable ∧ ∀ y s u, On S (val a y s u)
  continuous (a) {ε : ℝ} : 0 < ε → ∀ᶠ v in 𝓝 0, ∀ y s u, dist (val a y s (u + v)) (val a y s u) ≤ ε
  periodic (a) : ∃ N ≠ 0, ∀ v ∈ Addr.lattice N, ∀ y s u, val a y s (u + v) = val a y s u
  affine (a) (d : Dˣ) (v) : ∃ b, ∀ y s u, val b y s u = val a y s (addr d * u + v)
  ruler : A
  ruler_add : ∀ v ∈ Addr.lattice 1, ∀ y s u, val ruler y s (u + v) = val ruler y s u

namespace Coords
variable (𝒞 : Coords K)

def periods (a : 𝒞.A) : Set Addr := {v | ∀ y s u, 𝒞.val a y s (u + v) = 𝒞.val a y s u}

structure Letter (ι : Type) where
  side : ι
  coord : 𝒞.A
  isogeny : Gt := 1
  scale : ℝ := 0
  shift : Addr := 0

namespace Letter
variable {𝒞} (l : 𝒞.Letter ι)

def val (y : ι → CMPoint) (u : ι → Addr) (v : Addr) : K.Sub Unit :=
  𝒞.val l.coord (l.isogeny⁻¹ • y l.side) l.scale (u l.side * l.isogeny.1 + l.shift + v)

def degree : ℝ := Real.exp l.scale / modulus l.isogeny

def IsMean (Q₀ : ∀ n, Partition K (Fin (n + 1))) (y : ι → CMPoint) (S : Set Site) (X : (ι → Addr) → K.Sub Unit) : Prop :=
  ∃ (n : ℕ) (Q : Partition K (Fin (n + 1))) (v : Fin (n + 1) → Addr) (g : Equiv.Perm Site), ∃ T ⊆ g ⁻¹' S, (∀ y s u, On T (𝒞.val l.coord y s u)) ∧
    Q.In (On (g ⁻¹' S \ T)) ∧ (∀ u, X u = perm g (Q.mix fun i => l.val y u (v i))) ∧ ∃ h, Q = (Q₀ n).image (perm h)

end Letter

def _root_.SteinbergRankThree.Separation.Dependent {I : Type} {n : ℕ} (S : I → Set Site) (α : I → ℝ) (r : ℝ) (O : Fin n → K.Sub Unit) : Prop :=
  ∀ B : Finset (Finset I), ∀ ε > 0, n * #B * ε < r → ∃ N ≤ Lin.Sub.pi O ⊓ .ker (.sumFst (Fin n)), N ≠ ⊥ ∧
    ∀ J ∈ B, N ≤ Hall.crowd (⋃ i ∈ J, S i) (ε * ∏ i ∈ J, α i) N

def Bezout (ι : Type) [Fintype ι] (C : ℝ) (k : 𝒞.A → ℝ → ℝ) (V : 𝒞.A → ℝ → Set Addr) (Q : ∀ n, Partition K (Fin (n + 1))) : Prop :=
  ∀ (y : ι → CMPoint) (I : Type) [Fintype I] (l : I → 𝒞.Letter ι) (X : I → (ι → Addr) → K.Sub Unit) (S : I → Set Site) (α η : I → ℝ),
    (∀ i, (l i).IsMean Q y (S i) (X i) ∧ (S i).Countable ∧ 0 < α i ∧ 0 < η i ∧ ∀ u, On (S i) (X i u) ∧ α i + η i ≤ rk (X i u)) →
    Pairwise (fun i j => Disjoint (S i) (S j)) → ∀ c ⊆ unitCell, IsOpen c → ∀ t > 0, ∀ (n : ℕ) (u : Fin n → ι → Addr) (O : Fin n → K.Sub Unit),
      (∀ m, ∀ v ∈ Set.univ.pi fun _ : ι => c, ∃ u₀ : I → ι → Addr, (∀ i, (u m + v - u₀ i) (l i).side * (l i).isogeny.1 ∈ V (l i).coord (η i)) ∧
        ∀ Y, (∀ J : Finset I, t ≤ ∑ i ∈ J, Real.exp (l i).scale / k (l i).coord (η i) → Y ≤ J.sup fun i => X i (u₀ i)) → Y ≤ O m) →
      Dependent S α (n * volume.real c ^ Fintype.card ι / C - (1 + ∑ i, k (l i).coord (η i) * (l i).degree / t) ^ (3 * Fintype.card ι)) O

structure IsAlgebraic : Prop where
  even_sup (a) {ε : ℝ} : 0 < ε → ∀ᶠ R in atTop, ∀ y s u u' v,
    rk (𝒞.val a y s u' ⊔ 𝒞.val a y s (u' + v)) ≤ mean R (fun t => rk (𝒞.val a y s (u + t) ⊔ 𝒞.val a y s (u + v + t))) + ε
  bezout (ι : Type) [Fintype ι] [Nonempty ι] : ∃ C > 0, ∃ (k V : _) (Q : ∀ n, Partition K (Fin (n + 1))),
    (∀ a, ∀ η > 0, 0 < k a η ∧ IsOpen (V a η) ∧ 0 ∈ V a η) ∧ (∀ n i, rk (Q n i) = (n + 1 : ℝ)⁻¹) ∧ 𝒞.Bezout ι C k V Q
  existsCountableSites (a) {ε : ℝ} : 0 < ε → ∃ S : Set Site, S.Countable ∧ ∀ᶠ m : ℕ in atTop, ∀ y, ∀ α ≥ ε, (∀ u, rk (𝒞.val a y 0 u) ≤ α) →
    ∀ (g : Fin m → Equiv.Perm Site) (v : Fin m → Addr) (s : Finset Addr), Pairwise (fun i j => Disjoint (g i '' S) (g j '' S)) →
      rk (s.sup fun u => univ.inf fun i => perm (g i) (𝒞.val a y 0 (u + v i))) ≤ (Real.exp (ε * m) + ε * #s) * α ^ m

variable {𝒞} in
theorem IsAlgebraic.even (h : 𝒞.IsAlgebraic) (a) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ R in atTop, ∀ y s u u', rk (𝒞.val a y s u') ≤ mean R (fun v => rk (𝒞.val a y s (u + v))) + ε :=
  (h.even_sup a e).mono fun _ k y s u u' => by simpa using k y s u u' 0

def HasLaw {Z : Flow} (W : Weil Z) (σ : Action Z K) : Prop := ∀ a, ∀ ε > 0, ∀ᶠ h : Addrˣ in 𝓝 1, ∀ z y y', W.Moves (z, h⁻¹) y y' →
  ∀ u, dist (σ z (𝒞.val a y 0 (u * h))) (𝒞.val a y' (Z.pos z) u) ≤ ε

def Measures (l : Filter CMPoint) : Prop := ∃ δ > 0, ∀ᶠ R in atTop, ∀ u, ∀ v ∈ shell, ∀ᶠ y in l,
  δ ≤ mean R fun t => dist (𝒞.val 𝒞.ruler y 0 (u + t)) (𝒞.val 𝒞.ruler y 0 (u + re v + t))

end Coords
end SteinbergRankThree.Separation
