import Gln.GaussianModel.Ramanujan.Lattice.RegularFamilies
import Gln.GaussianModel.Ramanujan.Variety.ZariskiCovering

noncomputable section

namespace RamanujanBound

open scoped MatrixGroups

variable {F : Local} {k : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n : ℕ} (Γ : Subgroup SL(n, F.K))

structure Uniformisation (X : Variety k) (I : Ideal X.A) where
  pt : Pair F k n → X.Point
  pt_eq {z w : Pair F k n} : pt z = pt w ↔ ∃ γ ∈ Γ, γ • z = w
  range {x : X.Point} : (∃ z, pt z = x) ↔ x ∈ X.zeros I ∧ IsMax x
  closed {A B : Lat F.O F.K n} : B.scale 1 ≤ A → ∃ T, IsClosed T ∧ ∀ z, pt z ∈ T ↔ ∃ γ ∈ Γ, (γ • z).Between A B

variable (k) in
structure Locus (a b : ℕ) where
  ample : a < b ∧ b < F.q * a
  X : Variety k
  [projective : X.Projective]
  H : X.G
  polarises : X.Polarises H
  generated : X.Generated H
  exists_deg (f : X.Form) : f.val ≠ 0 → ∃ j : ℕ, f.deg = j • H
  adjoin_eq : Algebra.adjoin k (X.deg H : Set X.A) = ⊤
  d : ℕ
  pos : 0 < d
  val : X.A →ₐ[k] Marked F k n → k
  injective : Function.Injective val
  val_smul (f : X.A) : ∀ γ ∈ Γ, ∀ m, val f (γ • m) = val f m
  isForm {j : ℕ} {f : X.A} : f ∈ X.deg (j • H) → Pair.IsForm .univ (j * d * a) (j * d * b) (val f)
  exists_val {j : ℕ} {s : Marked F k n → k} : 0 < j → Pair.IsForm .univ (j * d * a) (j * d * b) s → (∀ γ ∈ Γ, ∀ m, s (γ • m) = s m) →
    ∃ e : ℕ, ∃ f ∈ X.deg ((j * F.p ^ e) • H), val f = s ^ F.p ^ e
  exists_marked (x : X.A →ₐ[k] k) : (∃ f ∈ X.deg H, x f ≠ 0) → ∃ m, ∀ f, val f m = x f
  unif : Uniformisation Γ X ⊥
  mem_pt {g : X.G} {f : X.A} (m : Marked F k n) : f ∈ X.deg g → (f ∈ (unif.pt m.pair).ideal ↔ val f m = 0)
  parameters : ∃ j > 0, ∃ f : Fin n → X.A, (∀ i, f i ∈ X.deg ((j : ℕ) • H)) ∧ ∀ m, ∃ i, val (f i) m ≠ 0

attribute [instance] Locus.projective

variable {Γ} {a b : ℕ}

structure Locus.Chart (Z : Locus k Γ a b) where
  deg : ℕ
  pos : 0 < deg
  f : Z.X.A
  mem : f ∈ Z.X.deg (deg • Z.H)
  R : Type
  [ring : CommRing R]
  [algebra : Algebra k R]
  [finiteType : Algebra.FiniteType k R]
  [reduced : IsReduced R]
  pair : (R →ₐ[k] k) → Pair F k n
  injective : Function.Injective fun x => Z.unif.pt (pair x)
  range (m : Marked F k n) : Z.val f m ≠ 0 ↔ ∃ x, ∃ γ ∈ Γ, γ • pair x = m.pair
  exists_fun {j : ℕ} {s : Z.X.A} : s ∈ Z.X.deg ((j * deg) • Z.H) → ∃ r : R, ∀ x m, m.pair = pair x → Z.val s m = x r * Z.val f m ^ j
  exists_form (r : R) : ∃ e j : ℕ, ∃ s ∈ Z.X.deg ((j * deg) • Z.H), ∀ x m, m.pair = pair x → Z.val s m = x r ^ F.p ^ e * Z.val f m ^ j
  N : ℕ
  lower : Matrix (Fin n) (Fin n) (ℕ → R)
  upper : Matrix (Fin n) (Fin n) (ℕ → R)
  lower_eq (x) : ∃ g : GL (Fin n) (F.UnramifiedCompletion k), g • Lat.std _ _ n = (pair x).lower ∧
    ∀ i j, algebraMap (F.W k) _ ⟨fun l => x (lower i j l)⟩ = F.ϖK k ^ N * g i j
  upper_eq (x) : ∃ g : GL (Fin n) (F.UnramifiedCompletion k), g • Lat.std _ _ n = (pair x).upper ∧
    ∀ i j, algebraMap (F.W k) _ ⟨fun l => x (upper i j l)⟩ = F.ϖK k ^ N * g i j
  centre : Pair F k n
  between (x) {A B : Lat F.O F.K n} : B.scale 1 ≤ A → (pair x).Between A B → centre.Between A B

attribute [instance] Locus.Chart.ring Locus.Chart.algebra Locus.Chart.finiteType Locus.Chart.reduced

end RamanujanBound
