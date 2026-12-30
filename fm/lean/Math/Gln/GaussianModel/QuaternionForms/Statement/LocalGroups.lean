import Gln.GaussianModel.Foundations.Flow.Constructions
import Gln.GaussianModel.Foundations.Integers.Basic
import Gln.GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius
import Gln.GaussianModel.QuaternionForms.Completion.Defs
import Gln.GaussianModel.QuaternionForms.Cover.Completion
import Gln.GaussianModel.QuaternionForms.GlobalCurve.GaloisCovers.Defs
import Gln.GaussianModel.QuaternionForms.Position.Defs
import Gln.GaussianModel.QuaternionForms.Statement.Discs
import Gln.GaussianModel.QuaternionForms.Statement.Factors
import Gln.GaussianModel.QuaternionForms.Statement.Modularity
import Gln.GaussianModel.QuaternionForms.Statement.WeilMeasure

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Quaternion
open GaussianFoundations (Flow)
open GaussianFoundations.Motives (GalQ IsFrobenius)

section
variable {F D : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D}

variable (S) in
structure Scaling.Covering where
  (L G : Type)
  [field : VField L] [group : Group G] [topology : TopologicalSpace G] [measurable : MeasurableSpace G] [scaled : Scaled G]
  T : Scaling L G
  φ : F →ᵥ L
  π : ScaledHom G D
  covers : T.Covers S φ π

namespace Scaling.Covering
attribute [instance] field group topology measurable scaled

instance : Preorder S.Covering where
  le M N := ∃ j : M.L →ₒ N.L, ∀ a, j (M.φ a) = N.φ a
  le_refl _ := ⟨.id _, fun _ => rfl⟩
  le_trans _ _ _ := fun ⟨i, e⟩ ⟨j, f⟩ => ⟨j.comp i, by simp [e, f]⟩

def HasMap (M : S.Covering) (u : M.G → ℍ) : Prop := ∃ (Δ : Disc M.T.hat) (Y : Shape M.G), Δ.Obeys Y ∧ Y.H = ⊥ ∧ ∀ σ, u σ = Y.u σ

end Scaling.Covering
end

instance fact_primes (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

namespace Translations
variable {K L G : Type} [CField K] [CField L] [Group G] [TopologicalSpace G] (α : Translations K Flow.line) {Z : Flow}

def Place.HasPeriods {β : Translations L Z} (o : β.Place) (P : AddSubgroup ℝ) : Prop := range (pos : o.D → ℝ) = P

structure Extends (β : Translations L G) (α : Translations K Flow.line) (i : K →ₒ L) (q : G →* Flow.line) : Prop where
  surjective : Surjective q
  compact : IsCompact (q.ker : Set G)
  mem_consts {c} : c ∈ consts L ↔ ∃ a ∈ consts K, i a = c
  apply_map (σ a) : β σ (i a) = i (α (q σ) a)
  fixed {a} : (∀ σ, q σ = 1 → β σ a = a) → a ∈ range i

def lineHom (Z : Flow) : Z →* Flow.line := Z.posHom

structure Extension (Z : Flow) where
  L : Type
  [field : CField L]
  β : Translations L Z
  i : K →ₒ L
  out : β.Extends α i (lineHom Z)

attribute [instance] Extension.field

variable {α} in
def Extension.Frobenius (E : α.Extension Z) {M : Type} [Monoid M] (f : Z → M) (P : ℕ → M → Prop) : Prop := ∀ᶠ p : ℕ in atTop, p.Prime →
  ∃ o : E.β.Place, o.HasPeriods (.zmultiples (Real.log p)) ∧ (∀ σ ∈ o.D, Z.pos σ = 0 → f σ = 1) ∧ ∃ θ ∈ o.D, Z.pos θ = Real.log p ∧ P p (f θ)

structure Hypothesis : Prop where
  numbers : ∃ E : α.Extension (.prod GalQ), ∀ (U : Subgroup GalQ) [U.Normal], IsOpen (U : Set GalQ) →
    E.Frobenius (fun σ => (Flow.snd GalQ σ : GalQ ⧸ U)) fun p g => ∃ σ, IsFrobenius p σ ∧ σ = g
  curves (W : WeierstrassCurve ℤ) : W.Δ ≠ 0 → ∃ (Z : Flow) (E : α.Extension Z) (n : ℕ) (π : Z →ₜ* Matrix.unitaryGroup (Fin n) ℂ),
    0 < n ∧ (∀ t, π (Z.real t) = 1) ∧ E.Frobenius π fun q g => ∀ z ∈ g.1.charpoly.roots, z + z⁻¹ = frobTrace W q / √q

structure LocalGroups : Prop where
  periodic {E : Type} [OpField E] (z : Special K E) : α.periods z ≠ ⊥ →
    ∃ o : α.Place, o.z.map z.const = z ∧ (o.HasPeriods ⊤ ∨ ∃ p : Nat.Primes, o.HasPeriods (.zmultiples (Real.log p)))
  fixed : ∃! o : α.Place, o.HasPeriods ⊤
  orbit (p : Nat.Primes) : ∃ o : α.Place, ∀ o' : α.Place, o'.HasPeriods (.zmultiples (Real.log p)) ↔ ∃ t : Flow.line, t • o = o'
  completion (o : α.Place) : Nonempty o.Completion
  discs {o : α.Place} (C : o.Completion) : Nonempty (DiscComparison.Disc C.S) ∧ ∀ M : C.S.Covering, Nonempty (DiscComparison.Disc M.T.hat) ∧ Nonempty (Disc M.T.hat)
  large {o : α.Place} (C : o.Completion) : ∃ M : C.S.Covering, ∀ N ≥ M, ∀ (Δ : Disc N.T.hat) Y, Δ.Obeys Y → Y.H = ⊥
  infinity {o : α.Place} (C : o.Completion) : o.HasPeriods ⊤ →
    ∃ (M : C.S.Covering) (w : M.G ≃ₜ* WeilReal), IsTop M ∧ M.HasMap (w · |>.1.1) ∧ AlgClosed M.L
  prime {o : α.Place} (C : o.Completion) (p : Nat.Primes) : o.HasPeriods (.zmultiples (Real.log p)) →
    ∃ (M : C.S.Covering) (w : M.G ≃ₜ* WeilGroup p × S3), IsTop M ∧ M.HasMap (WeilGroup.weilToQuaternion <| w ·)

def IsLocalMap (β : Translations L G) (i : K →ₒ L) (P : AddSubgroup ℝ) {W : Type} [Group W] [TopologicalSpace W] (u : W → ℍ) (ι : W →ₜ* G) : Prop :=
  ∃ (o : α.Place) (C : o.Completion) (M : C.S.Covering) (w : M.G ≃ₜ* W) (e : L →ₒ M.L), o.HasPeriods P ∧ IsTop M ∧ M.HasMap (u <| w ·) ∧
    (∀ a, e (i a) = M.φ (C.ι a)) ∧ ∀ σ a, M.T σ (e a) = e (β (ι (w σ)) a)

structure Decomposes (β : Translations L (Flow.line × G)) (i : K →ₒ L) (ι : WeilReal →ₜ* Flow.line × G)
    (j : ∀ p : Nat.Primes, WeilGroup p × S3 →ₜ* Flow.line × G) : Prop where
  infinity : α.IsLocalMap β i ⊤ (·.1.1) ι
  prime (p : Nat.Primes) : α.IsLocalMap β i (.zmultiples (Real.log p)) WeilGroup.weilToQuaternion (j p)
  stabilisers (D : Subgroup (Flow.line × G)) : (D ≠ ⊥ ∧ ∃ (E : Type) (_ : OpField E) (z : Special L E), β.periods z = D) ↔
    ∃ g, range (g * ι · * g⁻¹) = D ∨ ∃ p, range (g * j p · * g⁻¹) = D
  factors {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {π : Representation ℂ G V} : IsUnitaryRep π →
    let Usual (gamma) (L : Nat.Primes → ℂ → ℂ) := FactorOf WeilReal.Basic (fun w => (π (ι w).2).trace ℂ V) gamma ∧
      ∀ p : Nat.Primes, FactorOf (WeilGroup.Basic p) (fun w => (π (j p w).2).trace ℂ V) (L p)
    (∃ gamma L, Usual gamma L) ∧ ∀ gamma L, Usual gamma L → HasEquation gamma L (Module.finrank ℂ π.invariants)

def LocalGroupsTheorem (P : Set Nat.Primes) : Prop := α.LocalGroups ∧
  ∀ (L G : Type) [CField L] [AlgClosed L] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (β : Translations L (Flow.line × G)) (i),
    β.Extends α i (.fst _ G) → ∃ ι j, α.Decomposes β i ι j ∧ Injective ι ∧ ∀ p ∈ P, Injective (j p)

end Translations
end QuaternionForms
