import Gln.Motives.AbelianVarieties.Shtukas.Fibre.Defs

noncomputable section
namespace ShtukaTheory
open Filter

class HasDim (E : Type*) [AddCommGroup E] where
  Def : AddSubgroup E → Prop
  dim : AddSubgroup E → ℝ
  def_bot : Def ⊥
  def_sup {A B} : Def A → Def B → Def (A ⊔ B)
  def_inf {A B} : Def A → Def B → Def (A ⊓ B)
  dim_bot : dim ⊥ = 0
  modular {A B} : Def A → Def B → dim (A ⊔ B) + dim (A ⊓ B) = dim A + dim B
  dim_lt {A B} : Def A → Def B → A < B → dim A < dim B

export HasDim (Def dim)

variable {I : Index} {S : I → System}

structure Noises (φ : Fibre I S) where
  E (X : I → Type) [∀ i, AddCommGroup (X i)] : Type 1
  [group : ∀ (X : I → Type) [∀ i, AddCommGroup (X i)], AddCommGroup (E X)]
  [hasDim : ∀ (X : I → Type) [∀ i, AddCommGroup (X i)], HasDim (E X)]
  hom {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] : (∀ i, X i →+ X' i) → E X →+ E X'
  N {X : I → Type} [∀ i, AddCommGroup (X i)] : (∀ i, (S i).Flag (X i)) → AddSubgroup (E X)
  hom_id {X : I → Type} [∀ i, AddCommGroup (X i)] (x : E X) : hom (fun _ => .id _) x = x
  hom_hom {X X' X'' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (X'' i)]
    (g : ∀ i, X' i →+ X'' i) (f : ∀ i, X i →+ X' i) (x : E X) : hom g (hom f x) = hom (fun i => (g i).comp (f i)) x
  hom_add {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] (f g : ∀ i, X i →+ X' i) (x : E X) :
    hom (fun i => f i + g i) x = hom f x + hom g x
  hom_congr {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {f g : ∀ i, X i →+ X' i} :
    (∀ᶠ i in I.𝒰, f i = g i) → hom f = hom g
  exact {X X' X'' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (X'' i)]
    {f : ∀ i, X i →+ X' i} {g : ∀ i, X' i →+ X'' i} :
    (∀ᶠ i in I.𝒰, ∀ y, g i y = 0 → ∃ x, f i x = y) → ∀ y, hom g y = 0 → ∃ x, hom f x = y
  def_map {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] (f : ∀ i, X i →+ X' i)
    {A : AddSubgroup (E X)} : Def A → Def (A.map (hom f))
  def_comap {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] (f : ∀ i, X i →+ X' i)
    {A : AddSubgroup (E X)} {B : AddSubgroup (E X')} : Def A → Def B → Def (A ⊓ B.comap (hom f))
  dim_map {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] (f : ∀ i, X i →+ X' i)
    {A : AddSubgroup (E X)} : Def A → dim (A.map (hom f)) + dim (A ⊓ (hom f).ker) = dim A
  def_N {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} : φ.State Y → Def (N Y)
  dim_N {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)}
    (f : ∀ i, X i →+ X' i) : φ.State Y → dim ((N Y).map (hom f)) = φ.rk Y f
  mor_iff {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)}
    {Y' : ∀ i, (S i).Flag (X' i)} (f : ∀ i, X i →+ X' i) : φ.State Y → φ.State Y' →
    (φ.Mor Y Y' f ↔ ∀ x ∈ N Y, hom f x ∈ N Y')
  mem_oplus {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)}
    {Y' : ∀ i, (S i).Flag (X' i)} (x : E fun i => X i × X' i) : φ.State Y → φ.State Y' →
    (x ∈ N (fun i => (S i).oplus (Y i) (Y' i)) ↔
      hom (fun i => .fst (X i) (X' i)) x ∈ N Y ∧ hom (fun i => .snd (X i) (X' i)) x ∈ N Y')

class NoisesExist : Prop where
  nonempty {I : Index} {S : I → System} (φ : Fibre I S) : Nonempty (Noises φ)

def Index.Null (I : Index) (R : Type) [CommRing R] [Adic R] {M : Type} [AddCommGroup M] [Module R M] (x : I → M) : Prop :=
  ∀ n, I.Modulus n → ∀ᶠ i in I.𝒰, x i ∈ mults R M (n i)

abbrev Index.PowSize (I : Index) (R : Type) [CommRing R] [Adic R] (n : I → ℕ) (ν : ℝ) : Prop :=
  I.HasSize (fun i => (Adic.L R : ℝ) ^ n i) ν

abbrev Index.IntSize (I : Index) (m : I → ℤ) (a : ℝ) : Prop := I.HasSize (fun i => |(m i : ℝ)|) a

namespace Fibre
variable (φ : Fibre I S)

section
variable {R M M' : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

def IsQuasiIntegralBounded (Y : ∀ i, (S i).Boxes R M) (Y' : ∀ i, (S i).Boxes R M') (f : I → M →ₗ[R] M') (a : ℝ) : Prop :=
  ∃ m b, I.IntSize m b ∧ φ.Bdd Y Y' (fun i => m i • f i) (a + b)

def Closed (Y : ∀ i, (S i).Boxes R M) (g : I → M →ₗ[R] M') : Prop :=
  ∃ (P : Type) (_ : AddCommGroup P) (_ : Module R P) (_ : Module.Free R P) (_ : Module.Finite R P)
    (Y' : ∀ i, (S i).Boxes R P) (f : I → M →ₗ[R] P) (a : ℝ), φ.IsLattice Y' ∧ φ.Bdd Y Y' f a ∧
    (∃ h : I → M' →ₗ[R] P, I.Null R fun i => f i - h i ∘ₗ g i) ∧
    ∃ (h : I → P →ₗ[R] M') (m : I → ℤ) (b : ℝ), I.IntSize m b ∧ I.Null R fun i => m i • g i - h i ∘ₗ f i

end

variable [NoisesExist]

@[irreducible] def noises : Noises φ := (NoisesExist.nonempty φ).some

section
variable (X : I → Type) {X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)]

def E : Type 1 := φ.noises.E X

instance : AddCommGroup (φ.E X) := φ.noises.group X
instance : HasDim (φ.E X) := φ.noises.hasDim X

variable {X}

def hom (f : ∀ i, X i →+ X' i) : φ.E X →+ φ.E X' := φ.noises.hom f

def N (Y : ∀ i, (S i).Flag (X i)) : AddSubgroup (φ.E X) := φ.noises.N Y

end

variable (R M : Type) {M' : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

def limitGroup : AddSubgroup (∀ n : {n // I.Modulus n}, φ.E fun i => Res R M (n.1 i)) where
  carrier := {x | ∀ n n' : {n // I.Modulus n}, n'.1 ≤ n.1 → φ.hom (fun i => Res.down R M (n.1 i) (n'.1 i)) (x n) = x n'}
  zero_mem' := by simp
  add_mem' a b n n' h := by simp [a n n' h, b n n' h]
  neg_mem' a n n' h := by simp [a n n' h]

def Hat : Type 1 := φ.limitGroup R M

instance : AddCommGroup (φ.Hat R M) := inferInstanceAs (AddCommGroup (φ.limitGroup R M))

variable {R M}

open Classical in
def proj (n : I → ℕ) : φ.Hat R M →+ φ.E fun i => Res R M (n i) :=
  if h : I.Modulus n then .mk' (fun x => (x : φ.limitGroup R M).1 ⟨n, h⟩) fun _ _ => rfl else 0

def act (f : I → M →ₗ[R] M') : φ.Hat R M →+ φ.Hat R M' :=
  .mk' (fun x : φ.limitGroup R M => (⟨fun n => φ.hom (fun i => Res.map (n.1 i) (f i)) (x.1 n), fun n n' h => by
    dsimp only
    rw [← x.2 n n' h]
    refine (φ.noises.hom_hom ..).trans (.trans ?_ (φ.noises.hom_hom ..).symm)
    congr 2
    funext i
    refine AddMonoidHom.ext fun y => ?_
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    simp [Res.down, Res.map, h i]⟩ : φ.limitGroup R M'))
    fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)

def ball (Y : ∀ i, (S i).Boxes R M) (τ : ℝ) : AddSubgroup (φ.Hat R M) :=
  ⨅ (n : I → ℕ) (t : I → ℕ) (_ : I.Modulus n) (_ : t ≤ n) (_ : I.PowSize R t (max τ 0)),
    (φ.N fun i => Y i (n i) (t i)).comap (φ.proj n)

structure Inside (Y : ∀ i, (S i).Boxes R M) (A : AddSubgroup (φ.Hat R M)) : Prop where
  lattice : φ.IsLattice Y
  le : ∃ τ, A ≤ φ.ball Y τ
  proj (n) : I.Modulus n → Def (A.map (φ.proj n))

def hdim (A : AddSubgroup (φ.Hat R M)) : ℝ := ⨆ n : {n // I.Modulus n}, dim (A.map (φ.proj n.1))

instance : SMul (I → ℤ) (φ.Hat R M) := ⟨fun m => φ.act fun i => m i • .id⟩

structure Balls (Y : ∀ i, (S i).Boxes R M) : Prop where
  mono : Monotone (φ.ball Y)
  nonpos {τ} : τ ≤ 0 → φ.ball Y τ = ⊥
  inside (τ) : φ.Inside Y (φ.ball Y τ)
  map_proj {n t τ} : I.Modulus n → t ≤ n → I.PowSize R t τ → (φ.ball Y τ).map (φ.proj n) = φ.N fun i => Y i (n i) (t i)
  div {n ν τ x} : I.PowSize R n ν → x ∈ φ.ball Y τ → φ.proj n x = 0 →
    ∃ y ∈ φ.ball Y (τ - ν), (fun i => (Adic.L R : ℤ) ^ n i) • y = x
  hdim {τ} : 0 ≤ τ → φ.hdim (φ.ball Y τ) = Module.finrank R M * τ
  dim_range {P : Type} [AddCommGroup P] [Module R P] [Module.Free R P] [Module.Finite R P] (f : I → P →ₗ[R] M) {n t τ} :
    I.Modulus n → t ≤ n → I.PowSize R t τ →
    dim ((φ.N fun i => Y i (n i) (t i)) ⊓ (φ.hom fun i => Res.map (n i) (f i)).range) ≤ Module.finrank R P * τ
  span {ε τ} {B : AddSubgroup (φ.Hat R M)} : 0 < ε → ε ≤ τ →
    (∀ m : I → ℤ, I.SizeLE (fun i => m i) (τ - ε) → ∀ x ∈ φ.ball Y ε, m • x ∈ B) → φ.ball Y τ ≤ B
  divide {m a τ x} : I.IntSize m a → x ∈ φ.ball Y (τ + a) → ∃ y ∈ φ.ball Y a, ∃ z ∈ φ.ball Y τ, x = y + m • z
  cancel {m a τ τ' y} : I.IntSize m a → y ∈ φ.ball Y τ' → m • y ∈ φ.ball Y (τ + a) → y ∈ φ.ball Y τ
  le_of_forall {A τ} : φ.Inside Y A → (∀ ε > 0, A ≤ φ.ball Y (τ + ε)) → A ≤ φ.ball Y τ
  denom {P : Type} [AddCommGroup P] [Module R P] [Module.Free R P] [Module.Finite R P] {f : I → M →ₗ[R] P} {e τ} :
    I.PowSize R e τ → (∀ x ∈ φ.ball Y τ, φ.proj e (φ.act f x) = 0) →
    ∃ (d : I → ℕ) (g : I → M →ₗ[R] P), I.PowSize R d 0 ∧ ∀ i, (Adic.L R : ℤ) ^ d i • f i = (Adic.L R : ℤ) ^ e i • g i
  null {P : Type} [AddCommGroup P] [Module R P] [Module.Free R P] [Module.Finite R P] {f : I → M →ₗ[R] P} {τ} :
    0 < τ → (∀ x ∈ φ.ball Y τ, φ.act f x = 0) → I.Null R f
  closed {P : Type} [AddCommGroup P] [Module R P] [Module.Free R P] [Module.Finite R P] {g : I → M →ₗ[R] P} :
    φ.Closed Y g → ∃ a, ∀ {n t ν τ}, I.PowSize R n ν → t ≤ n → I.PowSize R t τ → τ + a ≤ ν →
    (φ.ball Y τ ⊓ (φ.act g).ker).map (φ.proj n) =
      (φ.N fun i => Y i (n i) (t i)) ⊓ (φ.hom fun i => Res.map (n i) (g i)).ker

end Fibre

class ElementFunctorNoiseTheory : Prop extends NoisesExist where
  balls {I : Index} {S : I → System} {φ : Fibre I S} {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] {Y : ∀ i, (S i).Boxes R M} : φ.IsLattice Y → φ.Balls Y
  eq_zero {I : Index} {S : I → System} {φ : Fibre I S} {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] {m : I → ℤ} {a : ℝ} {x : φ.Hat R M} : I.IntSize m a → m • x = 0 → x = 0
  bdd_iff {I : Index} {S : I → System} {φ : Fibre I S} {R M M' : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] [AddCommGroup M'] [Module R M'] [Module.Free R M'] [Module.Finite R M']
    {Y : ∀ i, (S i).Boxes R M} {Y' : ∀ i, (S i).Boxes R M'} {f : I → M →ₗ[R] M'} {a : ℝ} :
    φ.IsLattice Y → φ.IsLattice Y' → (φ.Bdd Y Y' f a ↔ ∀ τ, ∀ x ∈ φ.ball Y τ, φ.act f x ∈ φ.ball Y' (τ + a))
  slide {I : Index} {S : I → System} {φ : Fibre I S} {R M M' : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] [AddCommGroup M'] [Module R M'] [Module.Free R M'] [Module.Finite R M']
    {Y : ∀ i, (S i).Boxes R M} {Y' : ∀ i, (S i).Boxes R M'} {n t t' s s' : I → ℕ} {ν τ τ' σ σ' : ℝ}
    {f : ∀ i, Res R M (n i) →+ Res R M' (n i)} : φ.IsLattice Y → φ.IsLattice Y' → I.PowSize R n ν →
    t ≤ n → t' ≤ n → I.PowSize R t τ → I.PowSize R t' τ' → s ≤ n → s' ≤ n → I.PowSize R s σ → I.PowSize R s' σ' →
    0 < τ → τ' < ν → τ' - τ ≤ σ' - σ →
    φ.Mor (fun i => Y i (n i) (t i)) (fun i => Y' i (n i) (t' i)) f →
    φ.Mor (fun i => Y i (n i) (s i)) (fun i => Y' i (n i) (s' i)) f
  residue {I : Index} {S : I → System} {φ : Fibre I S} {R : Type} [CommRing R] [Adic R] {n t t' : I → ℕ} {ν τ τ' : ℝ}
    {x : I → R} : I.PowSize R n ν → t ≤ n → t' ≤ n → I.PowSize R t τ → I.PowSize R t' τ' → 0 < τ → τ' < ν →
    φ.Mor (fun i => (S i).β R (n i) (t i)) (fun i => (S i).β R (n i) (t' i))
      (fun i => Res.map (n i) (.toSpanSingleton R R (x i))) →
    ∃ d u : I → ℤ, (∀ i, 0 < d i) ∧ I.IntSize d 0 ∧ I.SizeLE (fun i => u i) (τ' - τ) ∧
      ∀ᶠ i in I.𝒰, (d i : R) * x i - u i ∈ mults R R (n i)
  fraction {I : Index} {S : I → System} {φ : Fibre I S} {R : Type} [CommRing R] [Adic R] {x : I → R} {a : ℝ} :
    φ.Vec (fun i => (S i).β R) x a →
    ∃ d u : I → ℤ, (∀ i, 0 < d i) ∧ I.IntSize d 0 ∧ I.SizeLE (fun i => u i) a ∧ I.Null R fun i => (d i : R) * x i - u i

end ShtukaTheory
