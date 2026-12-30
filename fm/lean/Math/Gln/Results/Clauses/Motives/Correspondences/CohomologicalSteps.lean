import Gln.Results.Clauses.Motives.Correspondences.GeometricSteps
import Gln.Results.Clauses.Motives.Projectors.Steps
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.PoincareDuality
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceExtension

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits Filter Matrix TensorProduct ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open EtaleCohomologyTheory (EtaleHypercohomology done puL DerivedArrowOver Coef IsQuasiCompactSeparated)

namespace MainClauses.ArithmeticGeometry.Chow

section words

variable {ℓ : ℕ} [Fact ℓ.Prime] {T X Y : Scheme.{0}} {κ : Type} [Field κ]

abbrev pull (f : X ⟶ Y) (i : ℕ) : H ℓ Y i →ₗ[ℚ_[ℓ]] H ℓ X i := (EtaleCohomologyTheory.W ℓ).pull f i

abbrev pullInt (f : X ⟶ Y) (i : ℕ) : EtaleCohomologyTheory.IntegralAdicCohomology ℓ Y i →ₗ[ℤ_[ℓ]] EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i := EtaleCohomologyTheory.IntegralAdicCohomology.map fun n => EtaleCohomologyTheory.ConstantSheafCohomology.pull f (EtaleCohomologyTheory.Zn ℓ n) i

def rat {i : ℕ} (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) : H ℓ X i := (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] x

def level {i : ℕ} (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) (n : ℕ) : EtaleHypercohomology (done (ZMod (ℓ ^ (n + 1))) X) i := EtaleCohomologyTheory.levelCohomologyEquiv X (n + 1) i (x.1 (n + 1))

variable (ℓ X) in
def oneInt : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X 0 := Classical.epsilon fun x => ∀ n, level x n = DerivedArrowOver.id _

variable (ℓ X) in
def one : H ℓ X 0 := rat (oneInt ℓ X)

def prod : (d : ℕ) → (Fin d → H ℓ X 2) → H ℓ X (2 * d)
  | 0, _ => one ℓ X
  | d + 1, z => adicCupProduct (2 * (d + 1)) (by omega) (prod d (Fin.init z)) (z (Fin.last d))

variable (ℓ κ) in
structure Hyper where
  h : ∀ n, H ℓ (Space κ n) 2
  linear {T : Scheme.{0}} {n N : ℕ} {f : T ⟶ Space κ n} {k : T ⟶ Space κ N} : IsLinear f k → pull k 2 (h N) = pull f 2 (h n)
  segre {T : Scheme.{0}} {n n' N : ℕ} {σ} {f : T ⟶ Space κ n} {g : T ⟶ Space κ n'} {k : T ⟶ Space κ N} : IsSegre σ f g k →
    pull k 2 (h N) = pull f 2 (h n) + pull g 2 (h n')
  top (d : ℕ) : prod d (fun _ => h d) ≠ 0 ∧ ∀ x, ∃ c : ℚ_[ℓ], x = c • prod d fun _ => h d

abbrev Div (t : T ⟶ Sp κ) : Type := FreeAbelianGroup (Σ n, {f : T ⟶ Space κ n // f ≫ Space.π κ n = t})

def Hyper.cl (h : Hyper ℓ κ) {t : T ⟶ Sp κ} : Div t →+ H ℓ T 2 := FreeAbelianGroup.lift fun f => pull f.2.1 2 (h.h f.1)

structure Dual (d : ℕ) (t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) where
  r : ℕ → ℕ
  e : ∀ i, Module.Basis (Fin (r i)) ℚ_[ℓ] (H ℓ X i)
  e' : ∀ i, Fin (r i) → H ℓ X (2 * d - i)
  dual : ∀ i (h : i ≤ 2 * d) p q, t (adicCupProduct _ (Nat.add_sub_cancel' h) (e i q) (e' i p)) = if p = q then 1 else 0

def Dual.diag {d : ℕ} {t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (D : Dual d t) (a b : T ⟶ X) : H ℓ T (2 * d) :=
  ∑ i : Fin (2 * d + 1), (-1 : ℚ_[ℓ]) ^ i.1 • ∑ p, adicCupProduct _ (Nat.add_sub_cancel' (Nat.le_of_lt_succ i.2)) (pull a i (D.e i p)) (pull b _ (D.e' i p))

variable (ℓ) in
def Cycle.trace {d : ℕ} {t : T ⟶ Sp κ} (C : Cycle d t) : H ℓ T (2 * d) →ₗ[ℚ_[ℓ]] H ℓ (Space κ d) (2 * d) :=
  letI := C.fin
  ∑ i, primeTrace ℓ d (C.ι i ≫ t) ∘ₗ pull (C.ι i) (2 * d)

def HasWeight {Λ : Type} [CommRing Λ] {d : ℕ} {φ : T ⟶ Space κ d} {P : EtaleCohomologyTheory.D Λ (Space κ d)} (u : DerivedArrowOver φ 0 (done Λ T) P) (τ : DerivedArrowOver (𝟙 _) 0 (done Λ _) P) (c : Λ) : Prop :=
  ∃ V : (Space κ d).Opens, Nonempty V ∧ ∀ p : Sp κ ⟶ Space κ d, p ≫ Space.π κ d = 𝟙 _ → Set.range p ⊆ V → EtaleCohomologyTheory.IsWt u τ p fun _ => c

def Pushes {d : ℕ} (φ : T ⟶ Space κ d) (y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ T (2 * d)) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ (Space κ d) (2 * d)) : Prop :=
  ∀ n P (u : DerivedArrowOver φ 0 (done (ZMod (ℓ ^ (n + 1))) T) P) (hu : u.IsPush) τ, HasWeight u τ 1 → EtaleCohomologyTheory.trL hu τ _ (level y n) = level x n

end words

structure St_cup (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  ext {X i} (x y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) : (∀ n, level x n = level y n) → x = y
  level_add {X i} (x y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) (n) : level (x + y) n = level x n + level y n
  level_smul {X i} (c : ℤ_[ℓ]) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) (n) : level (c • x) n = (PadicInt.toZModPow (n + 1) c : ZMod (ℓ ^ (n + 1))) • level x n
  level_pull {X Y i} (f : X ⟶ Y) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ Y i) (n) : level (pullInt f i x) n = puL _ f i (level x n)
  level_cup {X i j k} (h : i + j = k) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) (y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X j) (n) : level (cupInt k h x y) n = (level y n).comp (level x n) (𝟙 X) k
  level_one (X n) : level (oneInt ℓ X) n = DerivedArrowOver.id _
  rat_add {X i} (x y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) : rat (x + y) = rat x + rat y
  rat_smul {X i} (c : ℤ_[ℓ]) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) : rat (c • x) = (c : ℚ_[ℓ]) • rat x
  rat_pull {X Y i} (f : X ⟶ Y) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ Y i) : pull f i (rat x) = rat (pullInt f i x)
  rat_cup {X i j k} (h : i + j = k) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) (y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X j) : adicCupProduct k h (rat x) (rat y) = rat (cupInt k h x y)
  rat_surj {X i} (v : H ℓ X i) : ∃ (m : ℕ) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i), (ℓ : ℚ_[ℓ]) ^ m • v = rat x
  rat_eq {X i} (x y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) : rat x = rat y → ∃ m : ℕ, (ℓ : ℤ_[ℓ]) ^ m • x = (ℓ : ℤ_[ℓ]) ^ m • y
  pull_cup {X Y i j k} (f : X ⟶ Y) (h : i + j = k) (x : H ℓ Y i) (y : H ℓ Y j) : pull f k (adicCupProduct k h x y) = adicCupProduct k h (pull f i x) (pull f j y)
  pull_one {X Y} (f : X ⟶ Y) : pull f 0 (one ℓ Y) = one ℓ X
  one_cup {X i} (h) (x : H ℓ X i) : adicCupProduct i h (one ℓ X) x = x
  comm {X i j k} (h : i + j = k) (h') (x : H ℓ X i) (y : H ℓ X j) : adicCupProduct k h x y = (-1 : ℚ_[ℓ]) ^ (i * j) • adicCupProduct k h' y x
  assoc {X i j k a b c} (ha : i + j = a) (hb : j + k = b) (hc : a + k = c) (hc') (x : H ℓ X i) (y : H ℓ X j) (z : H ℓ X k) :
    adicCupProduct c hc (adicCupProduct a ha x y) z = adicCupProduct c hc' x (adicCupProduct b hb y z)
  pull_prod {X Y} (f : X ⟶ Y) (d) (z : Fin d → H ℓ Y 2) : pull f _ (prod d z) = prod d fun i => pull f 2 (z i)
  multilinear (X d) : ∃ μ : MultilinearMap ℚ_[ℓ] (fun _ : Fin d => H ℓ X 2) (H ℓ X (2 * d)), ∀ z, μ z = prod d z
  symm {X d} (z : Fin d → H ℓ X 2) (σ : Equiv.Perm (Fin d)) : prod d (z ∘ σ) = prod d z
  prod_zero {X d} (z : Fin d → H ℓ X 2) (i j) : i ≠ j → adicCupProduct 4 rfl (z i) (z j) = 0 → prod d z = 0
  empty (X : Scheme.{0}) [IsEmpty X] (i) : Subsingleton (H ℓ X i)
  point (κ : Type) [Field κ] [IsAlgClosed κ] : one ℓ (Sp κ) ≠ 0 ∧ (∀ x, ∃ c : ℚ_[ℓ], x = c • one ℓ (Sp κ)) ∧ ∀ i, 0 < i → Subsingleton (H ℓ (Sp κ) i)

abbrev Cup : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime], St_cup ℓ

def St_vanish : Prop :=
  (∀ (X U F : Scheme.{0}) (j : U ⟶ X) (i : F ⟶ X) [IsOpenImmersion j] [IsClosedImmersion i], (∀ x, x ∈ Set.range j ∨ x ∈ Set.range i) →
    (∀ (Λ : Type) [CommRing Λ] (a b c : ℤ) (h : a + b = c) (u : EtaleHypercohomology (done Λ X) a) (v : EtaleHypercohomology (done Λ X) b), puL Λ j a u = 0 → puL Λ i b v = 0 → u.comp v (𝟙 X) c = 0) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (a b c : ℕ) (h : a + b = c) (u : H ℓ X a) (v : H ℓ X b), pull j a u = 0 → pull i b v = 0 → adicCupProduct c h u v = 0) ∧
  ∀ (T Y : Scheme.{0}) [Y.IsSeparated] (f g : T ⟶ Y), (∀ (L : Type) [Field L] (s : Sp L ⟶ T), s ≫ f = s ≫ g) →
    (∀ (Λ : Type) [CommRing Λ] (a : ℤ), puL Λ f a = puL Λ g a) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (a : ℕ), pull (ℓ := ℓ) f a = pull g a

section levels

variable (Λ : Type) [CommRing Λ] (κ : Type) [Field κ]

def Lift : Prop := ∀ (Y B S U : Scheme.{0}) (y : Y ⟶ Sp κ) [IsProper y] (n : ℕ) (c : B ⟶ pullback y (Space.π κ n)) [IsClosedImmersion c] (γ : S ⟶ Y) [IsClosedImmersion γ]
  (j : U ⟶ Y) [IsOpenImmersion j] (s : U ⟶ B), Set.range j = (Set.range γ)ᶜ → IsPullback s (𝟙 U) (c ≫ pullback.fst _ _) j → ∀ (a : ℤ) (R : EtaleHypercohomology (done Λ B) a),
    puL Λ (pullback.fst (c ≫ pullback.fst _ _) γ) a R = 0 → ∃ δ : EtaleHypercohomology (done Λ Y) a, puL Λ (c ≫ pullback.fst _ _) a δ = R ∧ puL Λ γ a δ = 0

open Classical in
def GraphClass : Prop := ∀ (d : ℕ) (X S Y U : Scheme.{0}) (f : X ⟶ Sp κ), EtaleCohomologyTheory.Good Λ d f → ∀ (b : S ⟶ X) [IsIntegral S] [IsProper b] (p₁ : Y ⟶ X) (p₂ : Y ⟶ S),
  IsPullback p₁ p₂ f (b ≫ f) → ∀ (γ : S ⟶ Y), γ ≫ p₁ = b → γ ≫ p₂ = 𝟙 S → ∀ (j : U ⟶ Y) [IsOpenImmersion j], Set.range j = (Set.range γ)ᶜ →
  ∀ (t : EtaleHypercohomology (done Λ X) (2 * d) →ₗ[Λ] Λ) (ι : ℕ → Type) [∀ i, Fintype (ι i)] (x : ∀ i : ℕ, ι i → EtaleHypercohomology (done Λ X) i) (x' : ∀ i : ℕ, ι i → EtaleHypercohomology (done Λ X) (2 * d - i)) (s : Λ),
    (∀ i ≤ 2 * d, ∀ y : EtaleHypercohomology (done Λ X) i, s • y ∈ Submodule.span Λ (Set.range (x i))) →
    (∀ i ≤ 2 * d, ∀ p q, t ((x' i p).comp (x i q) (𝟙 X) _) = if p = q then s else 0) →
    ∀ η : EtaleHypercohomology (done Λ Y) (2 * d), puL Λ j _ η = 0 → ∃ c : Λ, s ^ (4 * d + 3) • η = c • EtaleCohomologyTheory.kunnethDiagonalClass p₁ (p₂ ≫ b) d ι x x'

def SpaceLevel : Prop := ∀ n : ℕ, EtaleCohomologyTheory.Good Λ n (Space.π κ n) ∧ (∀ a : ℤ, Odd a ∨ a < 0 ∨ 2 * n < a → Subsingleton (EtaleHypercohomology (done Λ (Space κ n)) a)) ∧
  (∀ i : ℕ, i ≤ n → Nonempty (EtaleHypercohomology (done Λ (Space κ n)) (2 * i) ≃ₗ[Λ] Λ)) ∧
  (∀ ι : Space κ n ⟶ Space κ (n + 1), IsStandard ι → ∀ a : ℤ, a ≤ 2 * n → Function.Bijective (puL Λ ι a)) ∧
  ∀ x : EtaleHypercohomology (done Λ (Space κ n)) 2, (∀ y, ∃ c : Λ, y = c • x) → ∀ i : ℕ, i + 1 ≤ n → ∀ (a b : ℤ) (_ : a = 2 * i) (h : 2 + a = b),
    Function.Bijective fun y : EtaleHypercohomology (done Λ (Space κ n)) a => x.comp y (𝟙 _) b

def ProjectiveProductAxesAndTopClasses : Prop := (∀ (n n' : ℕ) (i : Space κ n ⟶ pullback (Space.π κ n) (Space.π κ n')) (i' : Space κ n' ⟶ pullback (Space.π κ n) (Space.π κ n'))
    (p : Sp κ ⟶ Space κ n) (p' : Sp κ ⟶ Space κ n'), i ≫ pullback.fst _ _ = 𝟙 _ → i ≫ pullback.snd _ _ = Space.π κ n ≫ p' → i' ≫ pullback.fst _ _ = Space.π κ n' ≫ p →
    i' ≫ pullback.snd _ _ = 𝟙 _ → ∀ z : EtaleHypercohomology (done Λ (pullback (Space.π κ n) (Space.π κ n'))) 2, puL Λ i 2 z = 0 → puL Λ i' 2 z = 0 → z = 0) ∧
  ∀ (d : ℕ) (p : Sp κ ⟶ Space κ d), p ≫ Space.π κ d = 𝟙 _ → ∀ S : EtaleCohomologyTheory.Loc.RS (Set.range p) (done Λ (Space κ d)),
    Function.Bijective fun θ : EtaleHypercohomology S.R (2 * d) => S.T.a.act θ (2 * d)

def LinearMapsPreserveStableClasses : Prop := (∀ (a : ℤ) (x : ∀ n, EtaleHypercohomology (done Λ (Space κ n)) a), (∀ n (ι : Space κ n ⟶ Space κ (n + 1)), IsStandard ι → puL Λ ι a (x (n + 1)) = x n) →
    ∀ (T : Scheme.{0}) (n N : ℕ) (f : T ⟶ Space κ n) (k : T ⟶ Space κ N), IsLinear f k → puL Λ k a (x N) = puL Λ f a (x n)) ∧
  ∀ (d : ℕ) (g : Space κ d ⟶ Space κ d), IsLinear (𝟙 _) g → ∀ (a : ℤ) x, puL Λ g a x = x

def Generic : Prop := ∀ (d : ℕ) (T : Scheme.{0}) (φ : T ⟶ Space κ d) [IsFinite φ] P (u : DerivedArrowOver φ 0 (done Λ T) P), u.IsPush → ∀ V : (Space κ d).Opens, Nonempty V → Etale (φ ∣_ V) →
  (∃ τ, HasWeight u τ 1) ∧ ∀ τ, HasWeight u τ 0 → τ = 0

def Injective : Prop := ∀ (d : ℕ) (T : Scheme.{0}) [IrreducibleSpace T] (φ : T ⟶ Space κ d) [IsFinite φ] P (u : DerivedArrowOver φ 0 (done Λ T) P) (hu : u.IsPush) (V : (Space κ d).Opens),
  Nonempty V → Etale (φ ∣_ V) → ∀ τ, HasWeight u τ 1 → Function.Injective (EtaleCohomologyTheory.trL hu τ (2 * d))

def FirstOrderChartsLocalClass : Prop := ∀ (d : ℕ) (V : Scheme.{0}) (φ ψ : V ⟶ Space κ d) [Etale φ] (z : Sp κ ⟶ V) (p : Sp κ ⟶ Space κ d), ψ ≫ Space.π κ d = φ ≫ Space.π κ d → p ≫ Space.π κ d = 𝟙 _ →
  z ≫ φ = p → (∀ y, IsVector (φ ≫ Space.π κ d) z y → y ≫ φ = y ≫ ψ) → ∀ (F : Set V), IsClosed F → F.Finite → ∀ (SV : EtaleCohomologyTheory.Loc.RS F (done Λ V)) (SP : EtaleCohomologyTheory.Loc.RS (Set.range p) (done Λ (Space κ d)))
    k₁ k₂ (a : ℤ) (θ : EtaleHypercohomology SP.R a), (SV.map SP (DerivedArrowOver.u φ) k₁).act θ a - (SV.map SP (DerivedArrowOver.u ψ) k₂).act θ a ∈ EtaleCohomologyTheory.Loc.G0 z SV.R a

def Local : Prop := ∀ (d : ℕ) (T : Scheme.{0}) [IrreducibleSpace T] (φ ψ : T ⟶ Space κ d) [IsFinite φ] P (u : DerivedArrowOver φ 0 (done Λ T) P) (hu : u.IsPush) (V : (Space κ d).Opens),
  Nonempty (φ ⁻¹ᵁ V) → Etale (φ ∣_ V) → ψ ≫ Space.π κ d = φ ≫ Space.π κ d → ∀ τ, HasWeight u τ 1 → ∀ m, HasDegree ψ m → ∀ x,
    EtaleCohomologyTheory.trL hu τ (2 * d) (puL Λ ψ (2 * d) x) = (m : Λ) • x

def Additive : Prop := ∀ (d : ℕ) (T : Scheme.{0}) (φ : T ⟶ Space κ d) [IsFinite φ] (C : Cycle d (φ ≫ Space.π κ d)), C.IsSheets → ∀ P (u : DerivedArrowOver φ 0 (done Λ T) P) (hu : u.IsPush) τ,
  HasWeight u τ 1 → ∀ (Q : C.I → _) (v : ∀ i, DerivedArrowOver (C.ι i ≫ φ) 0 (done Λ _) (Q i)) (hv : ∀ i, (v i).IsPush) (σ : ∀ i, DerivedArrowOver (𝟙 _) 0 (done Λ _) (Q i)), (∀ i, HasWeight (v i) (σ i) 1) →
    ∀ (a : ℤ) y, letI := C.fin; EtaleCohomologyTheory.trL hu τ a y = ∑ i, EtaleCohomologyTheory.trL (hv i) (σ i) a (puL Λ (C.ι i) a y)

end levels

def All (p : ∀ (Λ : Type) [CommRing Λ] (κ : Type) [Field κ], Prop) : Prop :=
  ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → p Λ κ

end MainClauses.ArithmeticGeometry.Chow
