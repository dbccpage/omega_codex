import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Operators
import Gln.GaussianModel.Foundations.Galois.Cocycle.Main
import Gln.GaussianModel.Foundations.CompactLieGroups.Defs

noncomputable section
namespace GaussianFoundations.Inertia
open GaussianFoundations.Galois GaussianFoundations.Lie PowerSeries Filter Topology
open Laurent (Op)
open scoped LaurentSeries

def substitute {R : Type} [Ring R] (x τ : R⟦X⟧) : R⟦X⟧ := .mk fun n => ∑ i ∈ Finset.range (n + 1), coeff i x * coeff n (τ ^ i)

section
variable (F L : Lin) [Sited F] [Sited L]

class Rich : Prop where
  out : (⊤ : SubField F).Rich

variable {F} in
def OnConstant (x : (Op F)⸨X⸩) : Prop := ∀ (g : Equiv.Perm Site) (R : Set Site), R.Countable → (∀ s ∈ R, g s = s) → ∀ ε > 0,
  ∃ (θ e : Op F) (a b : (Op F)⸨X⸩), IsUnit θ ∧ On Rᶜ θ.graph ∧ ‖e‖ < ε ∧
    ∀ i, θ * x.coeff i - g • x.coeff i * θ = (a * HahnSeries.C e * b).coeff i

def laurent : Subring (Op F)⸨X⸩ := .closure {x | OnConstant x}

structure LaurentField where
  op : laurent F →+* Op L
  rank (x : laurent F) (a : Op F) : x.1 = HahnSeries.C a → ‖op x‖ = ‖a‖
  copy (g : Equiv.Perm Site) (x y : laurent F) : (∀ i, y.1.coeff i = g • x.1.coeff i) → op y = g • op x

variable {F L} (T : LaurentField F L) {k : Type} [Field k]

def LaurentField.field : SubField L := ⨆ x, .single (T.op x).graph

def LaurentField.Gives (x : (Op F)⸨X⸩) (y : Op L) : Prop := ∃ h, T.op ⟨x, h⟩ = y

def HasPoles (D : ℕ) (x : laurent F) : Prop := ∀ i < (-D : ℤ), x.1.coeff i = 0

def IsScalars (ω : k →+* Op F) : Prop := ∀ x, x ∈ ω.range ↔ ∀ g : Equiv.Perm Site, g • x = x

def LaurentField.ComesFrom (ω : k →+* Op F) (N : SubField L) : Prop :=
  ∃ (S : LaurentField F L) (τ : k⟦X⟧) (φ : k⸨X⸩ →+* k⸨X⸩), S.field = N ∧ constantCoeff τ = 0 ∧
    (∀ (x : (Op F)⟦X⟧) y, T.Gives x y → S.Gives (substitute x (τ.map ω)) y) ∧
    (∀ x : k⟦X⟧, φ x = substitute x τ) ∧ φ.Finite ∧ @IsGalois _ _ _ _ φ.toAlgebra

def LaurentField.IsRoot (p : ℕ) (N : SubField L) : Prop :=
  ∃ (n : ℕ) (s : Op L), ¬p ∣ n ∧ (∀ g : Equiv.Perm Site, g • s = s) ∧ T.Gives (X : (Op F)⟦X⟧) (s ^ n) ∧ N = T.field ⊔ .single s.graph

def LaurentField.Meromorphic : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H) (_ : CompactSpace H) (_ : T2Space H)
    (_ : SecondCountableTopology H) (_ : MeasurableSpace H) (_ : BorelSpace H) (c u : Label L H) (S : Set Site) (g : Equiv.Perm Site) (D : ℕ),
    c.IsCocycle S g ∧ u.Solves c S g ∧ T.field ⊔ (⨆ V, .single (u V)) = ⊤ ∧
      ∀ V, MeasurableSet V → ∃ x, HasPoles D x ∧ (T.op x).range = c V ∧ (1 - T.op x).range = c Vᶜ

def LaurentField.HasFrobenius {G : Type} [Group G] [TopologicalSpace G] (ρ : Action G L) (q : ℕ) : Prop :=
  ∃ φ : SitedFieldEmbedding L L, (∀ (x : (Op F)⟦X⟧) y z, T.Gives x y → T.Gives (substitute x (X ^ q)) z → y.map φ.toHom = z) ∧
    ∀ g, φ.comp (ρ g) = (ρ g).comp φ

end

def SeriesRing : Prop := ∀ (F : Lin) [Tensor F] [Complete F] [Rich F] (x : (Op F)⸨X⸩), (x ∈ laurent F ↔ OnConstant x) ∧
  ((∃ a, HahnSeries.C a = x) ∨ (∀ (g : Equiv.Perm Site) i, g • x.coeff i = x.coeff i) ∨ Laurent.Products F → OnConstant x)

def LaurentExists : Prop := ∀ (F : Lin) [Tensor F] [Complete F] [Rich F],
  ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (_ : Rich K) (T : LaurentField F K), T.field = ⊤ ∧
    (∀ y : Op K, ∀ ε > 0, ∃ x, ‖y - T.op x‖ < ε) ∧
    (∀ (x : ℕ → laurent F) y, (∀ n, HasPoles 0 (x n)) → Tendsto (fun n => ‖T.op (x n) - y‖) atTop (𝓝 0) →
      ∃ z, HasPoles 0 z ∧ T.op z = y ∧ ∀ i, Tendsto (fun n => ‖(x n).1.coeff i - z.1.coeff i‖) atTop (𝓝 0)) ∧
    ∀ A : K.Sub Unit, ∃ (w w' : laurent F) (e : Op F), HasPoles 0 w ∧ HasPoles 0 w' ∧ (w' * w).1 = HahnSeries.C e ∧ w * (w' * w) = w ∧ (T.op w).range = A

def LaurentUnique : Prop := ∀ (F K L : Lin) [Tensor F] [Complete F] [Rich F] [Tensor K] [Complete K] [Tensor L] [Complete L]
  (T : LaurentField F K) (S : LaurentField F L), T.field = ⊤ → ∃ φ : SitedFieldEmbedding K L, φ.range = S.field ∧ ∀ x, (T.op x).map φ.toHom = S.op x

def LaurentSeriesInertiaTheorem : Prop :=
  ∀ (F L : Lin) [Tensor F] [Complete F] [Rich F] [Tensor L] [Complete L] (Ω : Type) [Field Ω] (ω : Ω →+* Op F) (T : LaurentField F L)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] (ρ : Action G L),
    IsClosure (⊤ : SubField F) ⊤ → IsScalars ω → PerfectField Ω → ρ.Faithful → ρ.fixed = T.field → (CharZero Ω → T.Meromorphic) →
      let G₀ := Subgroup.connectedComponentOfOne G
      T.ComesFrom ω (ρ.fixedBy G₀) ∧ IsQuaternionic (commutator G₀)

def TheoremB : Prop :=
  ∀ (F L : Lin) [Tensor F] [Complete F] [Rich F] [Tensor L] [Complete L] (Ω : Type) [Field Ω] (ω : Ω →+* Op F) (T : LaurentField F L)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] (ρ : Action G L) (p q : ℕ) [CharP Ω p],
    IsClosure (⊤ : SubField F) ⊤ → IsScalars ω → ρ.Faithful → ρ.fixed = T.field → 2 ≤ q → T.HasFrobenius ρ q →
      let G₀ := Subgroup.connectedComponentOfOne G
      (p = 0 ∨ q.Coprime p → IsQuaternionic G₀ ∧ T.IsRoot p (ρ.fixedBy G₀)) ∧
      ∀ [Fact p.Prime], (∃ n, q = p ^ n) → IsQuaternionic G₀ ∧ ∃ i : AlgebraicClosure (ZMod p) →+* Ω, T.ComesFrom (ω.comp i) (ρ.fixedBy G₀)

def OneRotationField : Prop :=
  ∀ (F L L' : Lin) [Tensor F] [Complete F] [Rich F] [Tensor L] [Complete L] [Tensor L'] [Complete L'] (T : LaurentField F L)
    (T' : LaurentField F L') (ρ : Action SpecialOrthogonalThree L) (ρ' : Action SpecialOrthogonalThree L'), IsClosure (⊤ : SubField F) ⊤ →
    ρ.Faithful → ρ.fixed = T.field → T.Meromorphic → ρ'.Faithful → ρ'.fixed = T'.field → T'.Meromorphic →
      ∃ φ : SitedFieldEmbedding L L', φ.range = ⊤ ∧ ∀ x, (T.op x).map φ.toHom = T'.op x

end GaussianFoundations.Inertia
