import Gln.Reciprocity.FontaineMazur.Local.Lattice.Digits
import Gln.Reciprocity.FontaineMazur.Local.Lattice.NormalisedBarycentre
import Gln.Reciprocity.FontaineMazur.Local.Defs

noncomputable section

open Real MeasureTheory FontaineMazurTheory.Fine
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Local.Lattice

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} (T : Sites K Λ) (G : Ground Λ) [Registers G]
  {ι V A : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [Finite A] [Nonempty A]

structure Probe (V : Type) [Fintype V] where
  fn : V → T.Place → ℝ
  nonneg : ∀ k v, 0 ≤ fn k v
  measurable : ∀ k, Measurable (fn k)
  integrable : ∀ k, Integrable (fn k)
  disjoint : ∀ {k l v}, fn k v ≠ 0 → fn l v ≠ 0 → k = l
  apart : Depth.Apart Finset.univ fun k => T.chart (fn k)
  rep : V → Pt K

namespace Probe

variable {T G} (C : Probe T V)

abbrev depth (k : V) : Λ := T.chart (C.fn k)

def Fits (bad : Finset ℕ) (g : Gauge K) (j : ℕ) (top : ℝ) : Prop :=
  ∀ k v, C.fn k v ≠ 0 → (T.prime v).Prime ∧ T.prime v ∉ bad ∧ C.fn k v ≤ exp top ∧ g.dist (C.rep k) (T.frob v ^ j) < 1

structure IsFibre (B : ℝ) (h : G.points.Point A) (F : T.Place → G.points.Point A) : Prop where
  test : ∀ (u : V → G.points.Point A) (m : ℝ), (∀ k, ‖u k‖ ^ 2 ≤ B) →
    (∀ k v, C.fn k v ≠ 0 → m ≤ ⟪u k, F v⟫) → m - 1 ≤ ⟪h, bary C.apart u⟫
  agree : ∀ (u w : V → G.points.Point A) (e : ℝ), 0 ≤ e → (∀ k, ‖u k‖ ^ 2 ≤ B) →
    (∀ k v, C.fn k v ≠ 0 → ‖u k‖ * dist (w k) (F v) ≤ e) →
    ∑ k, share C.depth k * |(G.pairingAt (C.depth k)).pair (u k) h - (G.pairingAt (C.depth k)).pair (u k) (w k)| ≤ e + 1

def Agree (e : ℝ) (h : RealFiltration G.Sub) (w : V → RealFiltration G.Sub) : Prop :=
  ∀ u : V → RealFiltration G.Sub, (∀ k, ‖u k‖ ≤ 1) →
    ∑ k, |pairing (C.depth k) (u k) h - pairing (C.depth k) (u k) (w k)| ≤ e * totalSize C.depth

end Probe

variable (K ι) in
structure Classes where
  sub : Subgroup K
  coarse : Subgroup K
  le : coarse ≤ sub
  conj_mem : ∀ k ∈ coarse, ∀ g ∈ sub, g⁻¹ * k * g ∈ coarse
  base : ι × ι → K
  base_mem : ∀ j, base j ∈ sub
  exponent : ℕ

structure Scheme (Q : Classes K ι) (A : Type) [Finite A] [Nonempty A] where
  gauge : Gauge K
  bad : Finset ℕ
  far : ℝ
  two_le : 2 ≤ far
  card_le : log (Nat.card A) ≤ exp far
  Cell : Type
  [fintype : Fintype Cell]
  pt : Cell → Pt K
  cls : Cell → ι × ι
  abs_u_le : ∀ k, |(pt k).u| ≤ 2
  cls_mem : ∀ k, (Q.base (cls k))⁻¹ * (pt k).sheet ∈ Q.coarse
  cells : Pt K → Pt K → Probe T Cell
  rep_eq : ∀ x y k, (cells x y).rep k = x * pt k * y⁻¹
  fits : ∀ x y, (cells x y).Fits bad gauge 1 y.u
  total : ∀ {x y}, y.u + far ≤ x.u → |log (totalSize (cells x y).depth) - x.u| ≤ far
  balanced : ∀ {x y}, y.u + far ≤ x.u → IsBalanced (cells x y).depth cls (1 + log (Nat.card A))⁻¹
  fibre : ∀ (kind : Bool) (κ : Cell → A → ℕ) (x₀ y : Pt K) (η : Pt K → G.points.Point A),
    (∀ X, η X = bary (cells X y).apart fun k => datum G.points (Fintype.card (ι × ι)) kind (G.points.noise (κ k))) →
    ∀ {V V' : Type} [Fintype V] [Fintype V'] (C : Probe T V) (C' : Probe T V'),
    C.Fits bad gauge 1 (x₀.u - far) → (∀ k, y.u + far ≤ (C.rep k).u + x₀.u) → exp (far + max x₀.u y.u) ≤ totalSize C.depth →
    C'.Fits bad gauge 1 (x₀.u - far) → (∀ k, y.u + far ≤ (C'.rep k).u + x₀.u) → exp (far + max x₀.u y.u) ≤ totalSize C'.depth →
    ∃ (x : Pt K) (h : G.points.Point A), (x₀⁻¹ * x).sheet ∈ Q.sub ∧ x.u ∈ Set.Icc x₀.u (x₀.u + 1) ∧
      (∀ B, (∀ X, y.u + far ≤ X.u → ‖η X‖ ^ 2 ≤ B) → ‖h‖ ^ 2 ≤ B + 1) ∧ (y.u + far ≤ x₀.u → dist h (η x) ≤ 1) ∧
      C.IsFibre ((2 * Fintype.card (ι × ι)) ^ 2 * log (Nat.card A)) h (fun v => η (T.frob v * x)) ∧
      C'.IsFibre ((2 * Fintype.card (ι × ι)) ^ 2 * log (Nat.card A)) h fun v => η (T.frob v * x)
  node : ∀ (kind : Bool) (κ : Cell → A → ℕ) (x₀ y : Pt K) (η : Pt K → G.points.Point A),
    (∀ X, η X = bary (cells X y).apart fun k => datum G.points (Fintype.card (ι × ι)) kind (G.points.noise (κ k))) →
    ∀ {V : Type} [Fintype V] (C : Probe T V) (j : ℕ) (top : ℝ), 0 < j → C.Fits bad gauge j top → y.u + far ≤ x₀.u →
    top + far ≤ x₀.u → exp top ≤ (1 + log (Nat.card A)) * totalSize C.depth →
    ∃ x : Pt K, (x₀⁻¹ * x).sheet ∈ Q.sub ∧ x.u ∈ Set.Icc x₀.u (x₀.u + 1) ∧ ∀ (w : V → G.points.Point A) (e : ℝ),
      (∀ k v, C.fn k v ≠ 0 → dist (w k) (η (T.frob v ^ j * x)) ≤ e) → C.Agree (e + 1) (η x).filt fun k => (w k).filt

attribute [instance] Scheme.fintype

structure Setting (Q : Classes K ι) (R : Type) [CommRing R] [Finite R] (M : ℕ) [NeZero M] extends
    Scheme T G Q (Reg ι R M) where
  ρ : Pt K → Mat ι R
  map_one : ρ 1 = 1
  map_mul : ∀ {g g' : Pt K}, g.sheet ∈ Q.sub → g'.sheet ∈ Q.sub → ρ (g * g') = ρ g * ρ g'
  norm_le : ∀ {g : Pt K}, g.sheet ∈ Q.sub → ∀ j l, ‖(ρ g j l).2‖ ≤ exp (far + Q.exponent * |g.u|)
  near_one : ∀ {g}, gauge.len g < 1 → g.sheet ∈ Q.sub ∧
    ∀ j l, ((ρ g - 1) j l).1 = 0 ∧ M * ‖((ρ g - 1) j l).2‖ ≤ exp far
  ϖ : R
  nil : IsNilpotent ϖ
  d : R
  index_le : log (Nat.card (R ⧸ Ideal.span {d})) ≤ far
  spans : ∀ m, d • m ∈ Submodule.span R (Set.range fun j => (ρ ⟨0, Q.base j⟩).map Prod.fst)
  coarse_eq : ∀ {g : Pt K}, g.sheet ∈ Q.coarse → ∃ m, (ρ g).map Prod.fst = 1 + (ϖ * d) • m

variable {T G} {Q : Classes K ι} {I : Type} (S : Scale I) {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
  {M : I → ℕ} [∀ i, NeZero (M i)] (X : ∀ i, Setting T G Q (R i) (M i))

def TracesMap (q : I → ℝ) (D D' : ∀ i, Set (Digit (R i) (M i))) : Prop :=
  ∀ (J : Type) (S' : Scale J) (p : J → I), (∀ {f}, S.Small f → S'.Small fun j => f (p j)) →
    ∀ (v : J → T.Place) (x g : J → Pt K), (∀ j, (T.prime (v j)).Prime ∧ T.prime (v j) ∉ (X (p j)).bad) →
    (∀ j, g j = (x j * .central (q (p j)))⁻¹ * T.frob (v j) * x j) → (∀ j, (g j).sheet ∈ Q.sub) →
    (S'.Small fun j => |(g j).u|) → S'.Maps (fun j => scale ((X (p j)).ρ (g j)).trace) (fun j => D (p j)) fun j => D' (p j)

end FontaineMazurTheory.Local.Lattice
