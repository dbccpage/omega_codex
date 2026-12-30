import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Defs
import Gln.Reciprocity.FontaineMazur.SatoTate.Mean
import Gln.Reciprocity.FontaineMazur.Character.Trace.Defs

set_option autoImplicit false

noncomputable section

open Matrix Filter Topology NumberField IsDedekindDomain FontaineMazurTheory.SatoTate
open FontaineMazurTheory.Character (IsSummand)

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

theorem isUnitaryPart_iff {n : Type} [Fintype n] [DecidableEq n] (M s : Matrix n n ℂ) : IsUnitaryPart M s ↔ IsPart (fun α => α / ‖α‖) M s := Iff.rfl

def St_Weyl : Prop :=
  ∀ (F K m : Type) [Field F] [NumberField F] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [Fintype m] [DecidableEq m]
    (j : K →* GL m ℂ) (x : HeightOneSpectrum (𝓞 F) → K), Continuous j → Function.Injective j →
    (∀ a b : ℕ, ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (Q : ∀ i, Matrix (Fin (d i + 1)) _ ℂ) (J : ∀ i, Matrix _ (Fin (d i + 1)) ℂ),
      IsBlocks (Set.range fun k => tens a b (j k)) Q J ∧ ∀ i, (∃ k, (Q i * tens a b (j k) * J i).trace ≠ 1) →
        HasNaturalMean (fun 𝔭 => (Q i * tens a b (j (x 𝔭)) * J i).trace) 0) → IsEquidistributed x

def St_Good : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (H : Subgroup (GL n ℂ)), IsAlg H →
    (∀ C ≤ H, IsCompact (C : Set (GL n ℂ)) → ∃ K, C ≤ K ∧ IsGood H K) ∧ (∀ K, IsMaximalCompact H K ↔ IsGood H K) ∧
    ∀ K K', IsGood H K → IsGood H K' → ∃ g ∈ H, ∀ k, k ∈ K ↔ g * k * g⁻¹ ∈ K'

def St_Extend : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (H K : Subgroup (GL n ℂ)), IsGood H K → ∀ a b : ℕ,
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (Q : ∀ i, Matrix (Fin (d i + 1)) _ ℂ) (J : ∀ i, Matrix _ (Fin (d i + 1)) ℂ)
      (T : ∀ i, H →* Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ), IsBlocks (tens a b '' (K : Set (GL n ℂ))) Q J ∧ ∀ i, IsReg (T i) ∧
      (∀ k : H, k.val ∈ K → T i k = Q i * tens a b k.val * J i) ∧
      IsSummand ⊤ (fun g => (T i g).trace) fun g : H => g.val.val.trace ^ a * g⁻¹.val.val.trace ^ b

def St_Core : Prop :=
  ∀ (F K n : Type) [Field F] [NumberField F] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [Fintype n] [DecidableEq n]
    (G : Subgroup (GL n ℂ)) (ν : GL n ℂ → ℂ) (j : K →* GL n ℂ) (fr : HeightOneSpectrum (𝓞 F) → G), IsAlg G → ν ∈ regularFunctionsGL n → ν 1 = 1 →
    (∀ g ∈ G, ∀ g' ∈ G, ν (g * g') = ν g * ν g') → Continuous j → Function.Injective j → IsMaximalCompact {g | g ∈ G ∧ ν g = 1} j.range →
    (∀ᶠ 𝔭 in cofinite, ‖ν (fr 𝔭)‖ ≠ 1) →
    (∀ (a b d : ℕ) (T : G →* Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ), IsReg T → Submodule.span ℂ (Set.range T) = ⊤ →
      IsSummand ⊤ (fun g => (T g).trace) (fun g : G => g.val.val.trace ^ a * g⁻¹.val.val.trace ^ b) →
      ∃ c : HeightOneSpectrum (𝓞 F) → ℝ, (∀ᶠ 𝔭 in cofinite, ∀ α ∈ (T (fr 𝔭)).charpoly.roots, ‖α‖ = c 𝔭) ∧
        ((∀ g : G, ν g = 1 → (T g).trace = 1) ∨ HasNaturalMean (fun 𝔭 => (T (fr 𝔭)).trace / c 𝔭) 0)) →
    (∀ k k' : K, (∃ g ∈ G, g * j k * g⁻¹ = j k') → IsConj k k') ∧
    ∀ x : HeightOneSpectrum (𝓞 F) → K, (∀ᶠ 𝔭 in cofinite, ∃ g ∈ G, IsUnitaryPart (fr 𝔭).val.val (g * j (x 𝔭) * g⁻¹).val) → IsEquidistributed x

def St_Pairs : Prop :=
  ∀ (Γ n : Type) [Group Γ] [Fintype n] [DecidableEq n] (P : Γ →* GL n ℂ) (c : Γ →* ℂ),
    ∃ (H : Subgroup (GL n ℂ)) (G : Subgroup (GL (n ⊕ Unit) ℂ)) (e : GL n ℂ →* GL (n ⊕ Unit) ℂ) (R : Γ →* G) (ν : GL (n ⊕ Unit) ℂ → ℂ),
      (∀ g, g ∈ H ↔ ∀ f : MvPolynomial (Option (n × n)) ℂ, (∀ σ, f.eval (coordinates (P σ).val (c σ)) = 0) → f.eval (coordinates g.val 1) = 0) ∧
      IsAlg H ∧ IsAlg G ∧ (G : Set (GL (n ⊕ Unit) ℂ)) ⊆ zariskiClosureGL (Set.range fun σ => (R σ).val) ∧ Continuous e ∧ Function.Injective e ∧
      ν ∈ regularFunctionsGL (n ⊕ Unit) ∧ ν 1 = 1 ∧ (∀ g ∈ G, ∀ g' ∈ G, ν (g * g') = ν g * ν g') ∧ (∀ σ, ν (R σ) = c σ) ∧
      (∀ σ, (R σ).val.val.trace = (P σ).val.trace + c σ) ∧ (∀ σ σ', P σ = P σ' → c σ = c σ' → R σ = R σ') ∧ (∀ h ∈ H, e h ∈ G) ∧
      (∀ K, IsMaximalCompact H K → IsMaximalCompact {g | g ∈ G ∧ ν g = 1} (K.map e)) ∧
      ∀ σ, ∀ t : ℝ, 0 < t → c σ = t → ∃ s ∈ H, IsUnitaryPart (P σ).val s.val ∧ IsUnitaryPart (R σ).val.val (e s).val

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
