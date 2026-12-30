import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.AbstractCongruence
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.FiniteFieldPowerResidues
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.GaloisStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.ThorneLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.AbsolutelyIrreducibleTrace
section
open MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TraceSeparationStatements
def IsNotCongruentOneModPow {p : ℕ} [Fact p.Prime] {H : Type} [Group H] (c : ℕ) (s : H →* ℤ_[p]ˣ) (g : H) : Prop := ¬ Cg p (c + 1) (sQ s g) 1
def traceDifferenceQuotient {p : ℕ} [Fact p.Prime] {H : Type} [Group H] {E' : Cf p} (s : H →* ℤ_[p]ˣ) (t : ℕ → H → OE E') (g : H) : Ql p :=
  ((t 1 g : Ql p) - t 0 g) / (sQ s g - 1)
def bW {p : ℕ} [Fact p.Prime] {H : Type} [Group H] {E' : Cf p} (s : H →* ℤ_[p]ˣ) (t : ℕ → H → OE E') (g : H) : Ql p :=
  (t 0 g : Ql p) - traceDifferenceQuotient s t g
def gram {p : ℕ} [Fact p.Prime] {H : Type} [Group H] {ι : Type} [Fintype ι] [DecidableEq ι] (f : H → Ql p) (σ : H)
    (u : ι → H) : Matrix ι ι (Ql p) := Matrix.of fun l k => f (σ * u l * (σ * u k))
def ext {p : ℕ} [Fact p.Prime] {H : Type} [Group H] {ι : Type} [Fintype ι] [DecidableEq ι] (f : H → Ql p) (σ : H)
    (u : ι → H) (x : H) : Ql p :=
  ∑ k, ∑ l, f (x * (σ * u k)) * (gram f σ u)⁻¹ k l * f (σ * u l)
def auxiliaryFullCondition {p : ℕ} [Fact p.Prime] {H : Type} [Group H] {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℕ) (s : H →* ℤ_[p]ˣ)
    (σ : H) (u : ι → H) (f : H → Ql p) (x : H) : Ql p := if IsNotCongruentOneModPow c s x then f x else ext f σ u x
def toO {p : ℕ} [Fact p.Prime] (E' : Cf p) (z : Ql p) : OE E' := if h : z ∈ OE E' then ⟨z, h⟩ else 0
def TraceSeparationOnNoncongruentSet : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Type) [Group H] (m c : ℕ) (E : Cf p) (s : H →* ℤ_[p]ˣ)
  (R' R₂ : H →* Matrix (Fin m) (Fin m) (OE E)) (M K : ℕ) (E' : Cf p), E ≤ E' → M + c ≤ K → ∀ t : ℕ → H → OE E',
  (∀ i ≤ 2 * m + 1, ∀ g, Cg p K ((1 - sQ s g) * ((t 0 g : Ql p) - t i g)) ((1 - sQ s g ^ i) * ((t 0 g : Ql p) - t 1 g))) →
  (∀ g, ¬ Cg p (c + 1) (sQ s g) 1 → ∃ α β : Ql p, Cg p M α (((R' g).trace : OE E) : Ql p) ∧
      Cg p M β (((R₂ g).trace : OE E) : Ql p) ∧ ∀ i ≤ 1, Cg p K (t i g) (β + sQ s g ^ i * α)) →
  (∀ g, IsNotCongruentOneModPow c s g → traceDifferenceQuotient s t g ∈ OE E' ∧ bW s t g ∈ OE E' ∧ Cg p M (traceDifferenceQuotient s t g) (((R' g).trace : OE E) : Ql p) ∧
    Cg p M (bW s t g) (((R₂ g).trace : OE E) : Ql p) ∧ ∀ i ≤ 2 * m + 1, Cg p (K - c) (t i g) (bW s t g + sQ s g ^ i * traceDifferenceQuotient s t g)) ∧
  ∀ g g', IsNotCongruentOneModPow c s g → IsNotCongruentOneModPow c s g' → Cg p K (sQ s g) (sQ s g') → (∀ i ≤ 1, Cg p K (t i g) (t i g')) →
    Cg p (K - 2 * c) (traceDifferenceQuotient s t g) (traceDifferenceQuotient s t g') ∧ Cg p (K - 2 * c) (bW s t g) (bW s t g')
def TraceGramExtension : Prop := ∀ (p : ℕ) [Fact p.Prime] (m a₀ : ℕ), 0 < m → ∃ d : ℕ, ∀ (H : Type) [Group H] (c : ℕ) (E : Cf p)
  (s : H →* ℤ_[p]ˣ) (σ : H) (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (g : Fin m × Fin m → H),
  IsNotCongruentOneModPow c s σ → IsNotCongruentOneModPow c s (σ * σ) → (∀ k, s (g k) = 1) → GramDetValuationLe R' a₀ g →
  ∀ (N K : ℕ) (E' : Cf p), E ≤ E' → d ≤ N → ∀ f : H → Ql p,
    (∀ x, IsNotCongruentOneModPow c s x → f x ∈ OE E' ∧ Cg p N (f x) (((R' x).trace : OE E) : Ql p)) →
    (∀ x, ¬ IsNotCongruentOneModPow c s x → ext f σ g x ∈ OE E' ∧ Cg p (N - d) (ext f σ g x) (((R' x).trace : OE E) : Ql p)) ∧
    ∀ x x', ¬ IsNotCongruentOneModPow c s x → ¬ IsNotCongruentOneModPow c s x' → (∀ k, Cg p K (f (x * (σ * g k))) (f (x' * (σ * g k)))) →
      Cg p (K - d) (ext f σ g x) (ext f σ g x')
def UltralimitSeparation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m a₀ : ℕ), 0 < m → ∃ e : ℕ, ∀ (H : Type) [Group H] (c : ℕ) (E : Cf p)
  (s : H →* ℤ_[p]ˣ) (σ : H) (R' R₂ : H →* Matrix (Fin m) (Fin m) (OE E)) (g₁ g₂ : Fin m × Fin m → H),
  (∀ e : ℕ, 0 < e → s σ ^ e ≠ 1) → IsNotCongruentOneModPow c s σ → IsNotCongruentOneModPow c s (σ * σ) →
  (∀ k, s (g₁ k) = 1 ∧ s (g₂ k) = 1) → GramDetValuationLe R' a₀ g₁ → GramDetValuationLe R₂ a₀ g₂ →
  ∀ M K'' : ℕ, e ≤ M → ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ (E' : Cf p), E ≤ E' → ∀ t : ℕ → H → OE E',
    (∀ i ≤ 2 * m + 1, IdN (2 * m) K (t i)) →
    (∀ i ≤ 2 * m + 1, ∀ g, Cg p K ((1 - sQ s g) * ((t 0 g : Ql p) - t i g)) ((1 - sQ s g ^ i) * ((t 0 g : Ql p) - t 1 g))) →
    (∀ g, ¬ Cg p (c + 1) (sQ s g) 1 → ∃ α β : Ql p, Cg p M α (((R' g).trace : OE E) : Ql p) ∧
      Cg p M β (((R₂ g).trace : OE E) : Ql p) ∧ ∀ i ≤ 1, Cg p K (t i g) (β + sQ s g ^ i * α)) →
    (∀ x y, Cg p K'' (auxiliaryFullCondition c s σ g₁ (traceDifferenceQuotient s t) (x * y)) (auxiliaryFullCondition c s σ g₁ (traceDifferenceQuotient s t) (y * x))) ∧ Cg p K'' (auxiliaryFullCondition c s σ g₁ (traceDifferenceQuotient s t) 1) m ∧
    (∀ x y : Fin (m ^ 2 + 1) → H, Cg p K'' (Matrix.of fun i j => auxiliaryFullCondition c s σ g₁ (traceDifferenceQuotient s t) (x i * y j)).det 0) ∧
    (∀ x y, Cg p K'' (auxiliaryFullCondition c s σ g₂ (bW s t) (x * y)) (auxiliaryFullCondition c s σ g₂ (bW s t) (y * x))) ∧ Cg p K'' (auxiliaryFullCondition c s σ g₂ (bW s t) 1) m ∧
    (∀ x y : Fin (m ^ 2 + 1) → H, Cg p K'' (Matrix.of fun i j => auxiliaryFullCondition c s σ g₂ (bW s t) (x i * y j)).det 0) ∧
    ∀ i ≤ 2 * m + 1, ∀ g, ¬ IsNotCongruentOneModPow c s g → Cg p K'' (t i g) (auxiliaryFullCondition c s σ g₂ (bW s t) g + sQ s g ^ i * auxiliaryFullCondition c s σ g₁ (traceDifferenceQuotient s t) g)
def SqA : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Type) [Group H] (c : ℕ) (s : H →* ℤ_[p]ˣ) (σ : H), IsNotCongruentOneModPow c s σ →
  (∀ (K : ℕ) (x x' : H), c + 1 ≤ K → Cg p K (sQ s x) (sQ s x') → (IsNotCongruentOneModPow c s x ↔ IsNotCongruentOneModPow c s x')) ∧
  (∀ x u : H, ¬ IsNotCongruentOneModPow c s x → s u = 1 → IsNotCongruentOneModPow c s (x * (σ * u))) ∧
  ∀ (K : ℕ) (x x' h : H), Cg p K (sQ s x) (sQ s x') → Cg p K (sQ s (x * h)) (sQ s (x' * h))
end TraceSeparationStatements
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TraceSeparationAssembly
open MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
open TraceSeparationStatements
theorem cg_mono {p : ℕ} [Fact p.Prime] {N N' : ℕ} {x y : Ql p} (h : Cg p N x y) (hN : N' ≤ N) : Cg p N' x y :=
  le_trans h (pow_le_pow_of_le_one (norm_nonneg _) LocalLiftingRing.norm_l.le hN)
theorem coe_toIntegers_of_mem {p : ℕ} [Fact p.Prime] {E' : Cf p} {z : Ql p} (h : z ∈ OE E') : ((toO E' z : OE E') : Ql p) = z := by
  rw [toO, dif_pos h]
theorem ful_eq_of_inW {p : ℕ} [Fact p.Prime] {H : Type} [Group H] {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ}
    {s : H →* ℤ_[p]ˣ} {σ : H} {u : ι → H} {f : H → Ql p} {x : H} (hx : IsNotCongruentOneModPow c s x) : auxiliaryFullCondition c s σ u f x = f x := if_pos hx
theorem ful_eq_ext_of_not_inW {p : ℕ} [Fact p.Prime] {H : Type} [Group H] {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ}
    {s : H →* ℤ_[p]ˣ} {σ : H} {u : ι → H} {f : H → Ql p} {x : H} (hx : ¬ IsNotCongruentOneModPow c s x) : auxiliaryFullCondition c s σ u f x = ext f σ u x :=
  if_neg hx
theorem sepLim_parts (hW : TraceSeparationOnNoncongruentSet) (hX : TraceGramExtension) (hU : UltralimitSeparation) (hQ : SqA) : SepLim := by
  intro p _ m a₀ hm
  obtain ⟨d, hXd⟩ := hX p m a₀ hm
  obtain ⟨e₀, hUe⟩ := hU p m a₀ hm
  refine ⟨e₀ + d, fun H _ c E s σ R' R₂ g₁ g₂ hs hσ hσ2 hg G1 G2 M K'' hM => ?_⟩
  obtain ⟨K₀, hK₀⟩ := hUe H c E s σ R' R₂ g₁ g₂ hs hσ hσ2 hg G1 G2 M K'' (by omega)
  refine ⟨K₀ + K'' + M + 2 * c + d + 1, fun K hK E' hE t hId h3 hAB => ?_⟩
  obtain ⟨hWa, hWc⟩ := hW p H m c E s R' R₂ M K E' hE (by omega) t h3 hAB
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := hK₀ K (by omega) E' hE t hId h3 hAB
  obtain ⟨q1, q2, q3⟩ := hQ p H c s σ hσ
  have X1 := hXd H c E s σ R' g₁ hσ hσ2 (fun k => (hg k).1) G1 M (K - 2 * c) E' hE (by omega) (traceDifferenceQuotient s t)
    (fun x hx => ⟨(hWa x hx).1, (hWa x hx).2.2.1⟩)
  have X2 := hXd H c E s σ R₂ g₂ hσ hσ2 (fun k => (hg k).2) G2 M (K - 2 * c) E' hE (by omega) (bW s t)
    (fun x hx => ⟨(hWa x hx).2.1, (hWa x hx).2.2.2.1⟩)
  have hA : ∀ x, auxiliaryFullCondition c s σ g₁ (traceDifferenceQuotient s t) x ∈ OE E' ∧ Cg p (M - (e₀ + d)) (auxiliaryFullCondition c s σ g₁ (traceDifferenceQuotient s t) x) (((R' x).trace : OE E) : Ql p) := by
    intro x
    by_cases hx : IsNotCongruentOneModPow c s x
    · rw [ful_eq_of_inW hx]; exact ⟨(hWa x hx).1, cg_mono (hWa x hx).2.2.1 (by omega)⟩
    · rw [ful_eq_ext_of_not_inW hx]; exact ⟨(X1.1 x hx).1, cg_mono (X1.1 x hx).2 (by omega)⟩
  have hB : ∀ x, auxiliaryFullCondition c s σ g₂ (bW s t) x ∈ OE E' ∧ Cg p (M - (e₀ + d)) (auxiliaryFullCondition c s σ g₂ (bW s t) x) (((R₂ x).trace : OE E) : Ql p) := by
    intro x
    by_cases hx : IsNotCongruentOneModPow c s x
    · rw [ful_eq_of_inW hx]; exact ⟨(hWa x hx).2.1, cg_mono (hWa x hx).2.2.2.1 (by omega)⟩
    · rw [ful_eq_ext_of_not_inW hx]; exact ⟨(X2.1 x hx).1, cg_mono (X2.1 x hx).2 (by omega)⟩
  refine ⟨fun x => toO E' (auxiliaryFullCondition c s σ g₁ (traceDifferenceQuotient s t) x), fun x => toO E' (auxiliaryFullCondition c s σ g₂ (bW s t) x), ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x y; dsimp only; rw [coe_toIntegers_of_mem (hA _).1, coe_toIntegers_of_mem (hA _).1]; exact u1 x y
  · dsimp only; rw [coe_toIntegers_of_mem (hA _).1]; exact u2
  · intro x y
    have e1 : (Matrix.of fun i j => ((toO E' (auxiliaryFullCondition c s σ g₁ (traceDifferenceQuotient s t) (x i * y j)) : OE E') : Ql p)) =
        Matrix.of fun i j => auxiliaryFullCondition c s σ g₁ (traceDifferenceQuotient s t) (x i * y j) := Matrix.ext fun i j => coe_toIntegers_of_mem (hA _).1
    dsimp only; rw [e1]; exact u3 x y
  · intro g; dsimp only; rw [coe_toIntegers_of_mem (hA _).1]; exact (hA g).2
  · intro x y; dsimp only; rw [coe_toIntegers_of_mem (hB _).1, coe_toIntegers_of_mem (hB _).1]; exact u4 x y
  · dsimp only; rw [coe_toIntegers_of_mem (hB _).1]; exact u5
  · intro x y
    have e1 : (Matrix.of fun i j => ((toO E' (auxiliaryFullCondition c s σ g₂ (bW s t) (x i * y j)) : OE E') : Ql p)) =
        Matrix.of fun i j => auxiliaryFullCondition c s σ g₂ (bW s t) (x i * y j) := Matrix.ext fun i j => coe_toIntegers_of_mem (hB _).1
    dsimp only; rw [e1]; exact u6 x y
  · intro g; dsimp only; rw [coe_toIntegers_of_mem (hB _).1]; exact (hB g).2
  · intro i hi g
    dsimp only; rw [coe_toIntegers_of_mem (hA _).1, coe_toIntegers_of_mem (hB _).1]
    by_cases hg' : IsNotCongruentOneModPow c s g
    · rw [ful_eq_of_inW hg', ful_eq_of_inW hg']; exact cg_mono ((hWa g hg').2.2.2.2 i hi) (by omega)
    · exact u7 i hi g hg'
  · intro x x' hxx ht
    dsimp only
    rw [coe_toIntegers_of_mem (hA _).1, coe_toIntegers_of_mem (hA _).1, coe_toIntegers_of_mem (hB _).1, coe_toIntegers_of_mem (hB _).1]
    by_cases hx : IsNotCongruentOneModPow c s x
    · have hx' : IsNotCongruentOneModPow c s x' := (q1 K x x' (by omega) hxx).1 hx
      rw [ful_eq_of_inW hx, ful_eq_of_inW hx', ful_eq_of_inW hx, ful_eq_of_inW hx']
      have h5 := hWc x x' hx hx' hxx (fun i hi => by simpa using ht i hi 1)
      exact ⟨cg_mono h5.1 (by omega), cg_mono h5.2 (by omega)⟩
    · have hx' : ¬ IsNotCongruentOneModPow c s x' := fun h => hx ((q1 K x x' (by omega) hxx).2 h)
      rw [ful_eq_ext_of_not_inW hx, ful_eq_ext_of_not_inW hx', ful_eq_ext_of_not_inW hx, ful_eq_ext_of_not_inW hx']
      refine ⟨cg_mono (X1.2 x x' hx hx' fun k => ?_) (by omega), cg_mono (X2.2 x x' hx hx' fun k => ?_) (by omega)⟩
      · exact (hWc _ _ (q2 x (g₁ k) hx (hg k).1) (q2 x' (g₁ k) hx' (hg k).1) (q3 K x x' _ hxx)
          (fun i hi => ht i hi _)).1
      · exact (hWc _ _ (q2 x (g₂ k) hx (hg k).2) (q2 x' (g₂ k) hx' (hg k).2) (q3 K x x' _ hxx)
          (fun i hi => ht i hi _)).2
end TraceSeparationAssembly
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CharacterSquareKernel
open MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
open TraceSeparationStatements
theorem qmono {p : ℕ} [Fact p.Prime] {N N' : ℕ} {x y : Ql p} (h : Cg p N x y) (hN : N' ≤ N) : Cg p N' x y :=
  le_trans h (pow_le_pow_of_le_one (norm_nonneg _) LocalLiftingRing.norm_l.le hN)
theorem norm_sQ {p : ℕ} [Fact p.Prime] {H : Type} [Group H] (s : H →* ℤ_[p]ˣ) (g : H) : ‖sQ s g‖ = 1 := by
  unfold sQ
  rw [PadicAlgCl.norm_extends, ← PadicInt.norm_def]
  exact PadicInt.isUnit_iff.1 (s g).isUnit
theorem sQ_mul {p : ℕ} [Fact p.Prime] {H : Type} [Group H] (s : H →* ℤ_[p]ˣ) (x y : H) :
    sQ s (x * y) = sQ s x * sQ s y := by
  simp [sQ, map_mul]
theorem sQ_ker {p : ℕ} [Fact p.Prime] {H : Type} [Group H] (s : H →* ℤ_[p]ˣ) {u : H} (h : s u = 1) : sQ s u = 1 := by
  simp [sQ, h]
theorem sqA_holds : SqA := by
  intro p _ H _ c s σ hσ
  refine ⟨fun K x x' hK hxx => ?_, fun x u hx hu => ?_, fun K x x' h hxx => ?_⟩
  · have hr : Cg p (c + 1) (sQ s x) (sQ s x') := qmono hxx hK
    unfold IsNotCongruentOneModPow; apply not_congr
    unfold Cg at *
    constructor
    · intro h1
      calc ‖sQ s x' - 1‖ = ‖(sQ s x' - sQ s x) + (sQ s x - 1)‖ := by congr 1; ring
        _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ _ := max_le (by rw [norm_sub_rev]; exact hr) h1
    · intro h1
      calc ‖sQ s x - 1‖ = ‖(sQ s x - sQ s x') + (sQ s x' - 1)‖ := by congr 1; ring
        _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ _ := max_le hr h1
  · unfold IsNotCongruentOneModPow at *; intro h1; apply hσ
    have hx' := not_not.1 hx
    rw [sQ_mul, sQ_mul, sQ_ker s hu, mul_one] at h1
    unfold Cg at *
    calc ‖sQ s σ - 1‖ = ‖(sQ s σ * (1 - sQ s x)) + (sQ s x * sQ s σ - 1)‖ := by congr 1; ring
      _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ _ := max_le (by rw [norm_mul, norm_sQ, one_mul, norm_sub_rev]; exact hx') h1
  · unfold Cg at *; rw [sQ_mul, sQ_mul, ← sub_mul, norm_mul, norm_sQ, mul_one]; exact hxx
end CharacterSquareKernel
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UltrafilterSeparation
open MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
open TraceSeparationStatements
def TraceSeparationHypotheses {p : ℕ} [Fact p.Prime] {H : Type} [Group H] (m c : ℕ) {E : Cf p} (s : H →* ℤ_[p]ˣ)
    (R' R₂ : H →* Matrix (Fin m) (Fin m) (OE E)) (M K : ℕ) {E' : Cf p} (t : ℕ → H → OE E') : Prop :=
  (∀ i ≤ 2 * m + 1, IdN (2 * m) K (t i)) ∧
  (∀ i ≤ 2 * m + 1, ∀ g, Cg p K ((1 - sQ s g) * ((t 0 g : Ql p) - t i g)) ((1 - sQ s g ^ i) * ((t 0 g : Ql p) - t 1 g))) ∧
  (∀ g, ¬ Cg p (c + 1) (sQ s g) 1 → ∃ α β : Ql p, Cg p M α (((R' g).trace : OE E) : Ql p) ∧
      Cg p M β (((R₂ g).trace : OE E) : Ql p) ∧ ∀ i ≤ 1, Cg p K (t i g) (β + sQ s g ^ i * α))
def TraceSeparationConclusion {p : ℕ} [Fact p.Prime] {H : Type} [Group H] (m c : ℕ) (s : H →* ℤ_[p]ˣ) (σ : H) (g₁ g₂ : Fin m × Fin m → H)
    (K'' : ℕ) {E' : Cf p} (t : ℕ → H → OE E') : Prop :=
    (∀ x y, Cg p K'' (auxiliaryFullCondition c s σ g₁ (traceDifferenceQuotient s t) (x * y)) (auxiliaryFullCondition c s σ g₁ (traceDifferenceQuotient s t) (y * x))) ∧ Cg p K'' (auxiliaryFullCondition c s σ g₁ (traceDifferenceQuotient s t) 1) m ∧
    (∀ x y : Fin (m ^ 2 + 1) → H, Cg p K'' (Matrix.of fun i j => auxiliaryFullCondition c s σ g₁ (traceDifferenceQuotient s t) (x i * y j)).det 0) ∧
    (∀ x y, Cg p K'' (auxiliaryFullCondition c s σ g₂ (bW s t) (x * y)) (auxiliaryFullCondition c s σ g₂ (bW s t) (y * x))) ∧ Cg p K'' (auxiliaryFullCondition c s σ g₂ (bW s t) 1) m ∧
    (∀ x y : Fin (m ^ 2 + 1) → H, Cg p K'' (Matrix.of fun i j => auxiliaryFullCondition c s σ g₂ (bW s t) (x i * y j)).det 0) ∧
    ∀ i ≤ 2 * m + 1, ∀ g, ¬ IsNotCongruentOneModPow c s g → Cg p K'' (t i g) (auxiliaryFullCondition c s σ g₂ (bW s t) g + sQ s g ^ i * auxiliaryFullCondition c s σ g₁ (traceDifferenceQuotient s t) g)
def UltralimitSeparationAlongUltrafilter : Prop := ∀ (p : ℕ) [Fact p.Prime] (m a₀ : ℕ), 0 < m → ∃ e : ℕ, ∀ (H : Type) [Group H] (c : ℕ) (E : Cf p)
  (s : H →* ℤ_[p]ˣ) (σ : H) (R' R₂ : H →* Matrix (Fin m) (Fin m) (OE E)) (g₁ g₂ : Fin m × Fin m → H),
  (∀ e : ℕ, 0 < e → s σ ^ e ≠ 1) → IsNotCongruentOneModPow c s σ → IsNotCongruentOneModPow c s (σ * σ) →
  (∀ k, s (g₁ k) = 1 ∧ s (g₂ k) = 1) → GramDetValuationLe R' a₀ g₁ → GramDetValuationLe R₂ a₀ g₂ →
  ∀ M : ℕ, e ≤ M → ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite →
  ∀ (Kn : ℕ → ℕ) (En : ℕ → Cf p) (tn : ∀ n, ℕ → H → OE (En n)), Filter.Tendsto Kn (U : Filter ℕ) Filter.atTop →
    (∀ n, E ≤ En n) → (∀ n, TraceSeparationHypotheses m c s R' R₂ M (Kn n) (tn n)) →
    ∀ K'' : ℕ, ∀ᶠ n in (U : Filter ℕ), TraceSeparationConclusion m c s σ g₁ g₂ K'' (tn n)
theorem ultralimitSeparation_of (h : UltralimitSeparationAlongUltrafilter) : UltralimitSeparation := by
  intro p _ m a₀ hm
  obtain ⟨e, he⟩ := h p m a₀ hm
  refine ⟨e, fun H _ c E s σ R' R₂ g₁ g₂ hs hσ hσ2 hg G1 G2 M K'' hM => ?_⟩
  by_contra hne
  have hne' : ∀ K₀ : ℕ, ∃ K, K₀ ≤ K ∧ ∃ E' : Cf p, E ≤ E' ∧ ∃ t : ℕ → H → OE E',
      TraceSeparationHypotheses m c s R' R₂ M K t ∧ ¬ TraceSeparationConclusion m c s σ g₁ g₂ K'' t := by
    intro K₀
    by_contra h1
    exact hne ⟨K₀, fun K hK E' hE t h1' h2' h3' => by_contra fun h4 => h1 ⟨K, hK, E', hE, t, ⟨h1', h2', h3'⟩, h4⟩⟩
  choose Kf hKf Ef hEf tf hH hC using hne'
  have hT : Filter.Tendsto Kf (Filter.hyperfilter ℕ : Filter ℕ) Filter.atTop :=
    (Filter.tendsto_atTop_mono hKf Filter.tendsto_id).mono_left
      (Nat.cofinite_eq_atTop ▸ Filter.hyperfilter_le_cofinite)
  obtain ⟨n, hn⟩ := (he H c E s σ R' R₂ g₁ g₂ hs hσ hσ2 hg G1 G2 M hM (Filter.hyperfilter ℕ)
    Filter.hyperfilter_le_cofinite Kf Ef tf hT hEf hH K'').exists
  exact hC n hn
end UltrafilterSeparation
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
namespace WeightedShifting
theorem sepLim_of (hS : WeightedShifting.SeqRepH) (hU : WeightedShifting.UltraO) (hD : WeightedShifting.Div) (hW : WeightedShifting.TraceSeparationStatements.TraceSeparationOnNoncongruentSet) (hX : WeightedShifting.TraceSeparationStatements.TraceGramExtension)
    (hL : WeightedShifting.UltrafilterSeparation.UltralimitSeparationAlongUltrafilter) : WeightedShifting.SepLim :=
  WeightedShifting.TraceSeparationAssembly.sepLim_parts hW hX (WeightedShifting.UltrafilterSeparation.ultralimitSeparation_of hL) WeightedShifting.CharacterSquareKernel.sqA_holds
end WeightedShifting
end
section
open MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IntegralPolynomialLipschitz

variable {p : ℕ} [Fact p.Prime]

lemma nle (y : Ol p) : ‖(y : Ql p)‖ ≤ 1 := UnitarySimilitudeShimura.Cl.mem_Ol.1 y.2

lemma approx {E : Cf p} {σ : Type} (Q : MvPolynomial σ (OE E)) (a a' : σ → Ol p) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ s, ‖((a s : Ol p) : Ql p) - a' s‖ ≤ r) :
    ‖((eval₂ (integersInclusion E) a Q : Ol p) : Ql p) - eval₂ (integersInclusion E) a' Q‖ ≤ r := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [hr]
  | add P Q hP hQ =>
    simp only [eval₂_add]
    have e : (((eval₂ (integersInclusion E) a P + eval₂ (integersInclusion E) a Q : Ol p) : Ql p) -
        ((eval₂ (integersInclusion E) a' P + eval₂ (integersInclusion E) a' Q : Ol p) : Ql p)) =
        (((eval₂ (integersInclusion E) a P : Ol p) : Ql p) - eval₂ (integersInclusion E) a' P) +
        (((eval₂ (integersInclusion E) a Q : Ol p) : Ql p) - eval₂ (integersInclusion E) a' Q) := by
      push_cast; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP hQ)
  | mul_X P s hP =>
    simp only [eval₂_mul, eval₂_X]
    have e : (((eval₂ (integersInclusion E) a P * a s : Ol p) : Ql p) - ((eval₂ (integersInclusion E) a' P * a' s : Ol p) : Ql p)) =
        ((eval₂ (integersInclusion E) a P : Ol p) : Ql p) * ((a s : Ql p) - a' s) +
        (((eval₂ (integersInclusion E) a P : Ol p) : Ql p) - eval₂ (integersInclusion E) a' P) * (a' s : Ql p) := by
      push_cast; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (nle _)).trans (h s)
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (nle _)).trans hP

lemma x_bind {σ τ R S : Type} [CommRing R] [CommRing S] (x : MvPolynomial τ R →+* S)
    (φ : σ → MvPolynomial τ R) (Q : MvPolynomial σ R) :
    x (bind₁ φ Q) = eval₂ (x.comp C) (fun s => x (φ s)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P s hP => simp [hP]

end IntegralPolynomialLipschitz
end WeightedShifting
end
end
section
open MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace PolynomialEvaluationAtPoints

variable {p : ℕ} [Fact p.Prime]

lemma norm_prime_eq_padic_norm : ‖(p : Ql p)‖ = ‖(p : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] (Ql p)), norm_algebraMap']

def ev {E : Cf p} {I J : Type} (b : J → I → Ol p) : MvPolynomial I (OE E) →+* (J → Ql p) :=
  RingHom.pi fun j => (Ol p).toSubring.subtype.comp (eval₂Hom (integersInclusion E) (b j))

lemma ev_apply {E : Cf p} {I J : Type} (b : J → I → Ol p) (Q : MvPolynomial I (OE E)) (j : J) :
    ev b Q j = ((eval₂ (integersInclusion E) (b j) Q : Ol p) : Ql p) := rfl

lemma ev_X {E : Cf p} {I J : Type} (b : J → I → Ol p) (i : I) (j : J) :
    ev (E := E) b (X i) j = (b j i : Ql p) := by
  rw [ev_apply, eval₂_X]

lemma mem_sup {E E'' : Cf p} {I : Type} (c : I → Ol p) (hc : ∀ i, (c i : Ql p) ∈ E'') (Q : MvPolynomial I (OE E)) :
    ((eval₂ (integersInclusion E) c Q : Ol p) : Ql p) ∈ E ⊔ E'' := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C]
    exact le_sup_left (a := E) (Subring.mem_inf.1 a.2).1
  | add P Q hP hQ =>
    rw [eval₂_add]
    exact add_mem hP hQ
  | mul_X P s hP =>
    rw [eval₂_mul, eval₂_X]
    exact mul_mem hP (le_sup_right (a := E) (hc s))

end PolynomialEvaluationAtPoints
end WeightedShifting
end
end
section
open MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GaloisClosureCondition
open PolynomialEvaluationAtPoints

theorem galoisClosureOfFinitePoints_proof : ClosureOfFinitelyManyPoints := by
  intro p _ E E' E'' hE K I J _ H b f D v x hEf hE'' hb hf hDH hHD hfD hxC hxk
  set L : AddSubgroup (J → Ql p) := (ev (E := E) b).toAddMonoidHom.range
  have hL : ∀ (a : ℤ_[p]), ∀ u ∈ L, (a : ℚ_[p]) • u ∈ L := by
    rintro a _ ⟨Q, rfl⟩
    let a' : OE E := ⟨algebraMap ℚ_[p] (Ql p) a, Subring.mem_inf.2 ⟨E.algebraMap_mem _,
      UnitarySimilitudeShimura.Cl.mem_Ol.2 (by rw [norm_algebraMap']; exact a.2)⟩⟩
    refine ⟨C a' * Q, funext fun j => ?_⟩
    simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_mul, Pi.smul_apply, Pi.mul_apply,
      Algebra.smul_def]
    rw [ev_apply, eval₂_C]
    rfl
  have hfd : FiniteDimensional ℚ_[p] (Submodule.span ℚ_[p] (L : Set (J → Ql p))) := by
    let M : Submodule ℚ_[p] (J → Ql p) := LinearMap.range
      (LinearMap.pi fun j => (E ⊔ E'').val.toLinearMap ∘ₗ LinearMap.proj (R := ℚ_[p]) (φ := fun _ : J => ↥(E ⊔ E'')) j)
    have hLM : (L : Set (J → Ql p)) ⊆ M := by
      rintro _ ⟨Q, rfl⟩
      exact ⟨fun j => ⟨_, mem_sup (b j) (hb j) Q⟩, funext fun j => rfl⟩
    exact Submodule.finiteDimensional_of_le (Submodule.span_le.2 hLM)
  obtain ⟨N₁, hN⟩ := LatticeSmallNormDivisibility.lat L hL hfd K
  have hp0 : 0 < ‖(p : Ql p)‖ := by
    rw [norm_pos_iff]; exact_mod_cast (Fact.out : p.Prime).ne_zero
  set r₁ := ‖(p : Ql p)‖ ^ N₁ with hr₁
  have hr0 : 0 ≤ r₁ := by positivity
  have hpK0 : ((p : FramedDeformation.Trc E' K)) ^ K = 0 := by
    rw [show ((p : FramedDeformation.Trc E' K)) ^ K = Ideal.Quotient.mk _ ((p : OE E') ^ K) by rw [map_pow, map_natCast]]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  have KL : ∀ Q₁ Q₂ : MvPolynomial I (OE E), (∀ j, ‖ev b Q₁ j - ev b Q₂ j‖ ≤ r₁) → x Q₁ = x Q₂ := by
    intro Q₁ Q₂ h
    obtain ⟨u', ⟨R, rfl⟩, hu⟩ := hN (ev b (Q₁ - Q₂)) ⟨_, rfl⟩ (by
      rw [← norm_prime_eq_padic_norm]
      refine (pi_norm_le_iff_of_nonneg hr0).2 fun j => ?_
      simpa [map_sub] using h j)
    have hz : ev b (Q₁ - Q₂ - (p : MvPolynomial I (OE E)) ^ K * R) = 0 := by
      rw [map_sub, hu, map_mul, map_pow, map_natCast, Algebra.smul_def, map_pow, map_natCast]
      simp
    have h0 := hxk (Q₁ - Q₂ - (p : MvPolynomial I (OE E)) ^ K * R) fun j => Subtype.ext (congrFun hz j)
    rw [map_sub, map_sub, map_mul, map_pow, map_natCast, hpK0, zero_mul, sub_zero, sub_eq_zero] at h0
    exact h0
  have close : ∀ g ∈ H, ∃ d ∈ D, ∀ j, ‖(f j d : Ql p) - f j g‖ ≤ r₁ := by
    intro g hg
    have hev : ∀ᶠ g' in nhdsWithin g (H : Set G), ∀ j, ‖(f j g' : Ql p) - f j g‖ < r₁ := by
      rw [Filter.eventually_all]
      intro j
      exact ((hf j g hg).tendsto.eventually (Metric.ball_mem_nhds ((f j g : Ql p)) (show 0 < r₁ by positivity))).mono fun g' h => by
        rwa [dist_eq_norm] at h
    have := mem_closure_iff_nhdsWithin_neBot.1 (hHD hg)
    obtain ⟨d, hd1, hd2⟩ := ((hev.filter_mono (nhdsWithin_mono _ hDH)).and self_mem_nhdsWithin).exists
    exact ⟨d, hd2, fun j => (hd1 j).le⟩
  choose! dd hdD hdc using close
  refine ⟨fun g => x (X (v (dd g))), fun d hd => ?_, ⟨N₁, fun g hg g' hg' hc => ?_⟩, fun Q hQ => ?_⟩
  · refine KL _ _ fun j => ?_
    rw [ev_X, ev_X, ← hfD j _ (hdD d (hDH hd)), ← hfD j d hd]
    exact hdc d (hDH hd) j
  · refine KL _ _ fun j => ?_
    rw [ev_X, ev_X, ← hfD j _ (hdD g hg), ← hfD j _ (hdD g' hg')]
    have e : ((f j (dd g) : Ql p) - f j (dd g')) =
        ((f j (dd g) : Ql p) - f j g) + (((f j g : Ql p) - f j g') + ((f j g' : Ql p) - f j (dd g'))) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hdc g hg j) ?_)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hc j) ?_)
    rw [norm_sub_rev]; exact hdc g' hg' j
  · let φ : H ⊕ I → MvPolynomial I (OE E) := Sum.elim (fun g => X (v (dd g))) X
    have e1 : (fun s => x (φ s)) = Sum.elim (fun g : H => x (X (v (dd g)))) fun i => x (X i) := by
      funext s; cases s <;> rfl
    rw [← e1, ← IntegralPolynomialLipschitz.x_bind x φ Q, ← map_zero x]
    refine KL _ _ fun j => ?_
    rw [map_zero, Pi.zero_apply, sub_zero, ev_apply]
    change ‖((eval₂Hom (integersInclusion E) (b j) (bind₁ φ Q) : Ol p) : Ql p)‖ ≤ r₁
    rw [IntegralPolynomialLipschitz.x_bind (eval₂Hom (integersInclusion E) (b j)) φ Q,
      eval₂Hom_comp_C]
    have e2 : (fun s => eval₂Hom (integersInclusion E) (b j) (φ s)) = Sum.elim (fun g : H => b j (v (dd g))) (b j) := by
      funext s; cases s <;> simp [φ]
    rw [e2]
    have h3 := IntegralPolynomialLipschitz.approx Q (Sum.elim (fun g : H => b j (v (dd g))) (b j))
      (Sum.elim (fun g : H => f j g) (b j)) r₁ hr0 (by
        rintro (g | i)
        · simp only [Sum.elim_inl]
          rw [← hfD j _ (hdD g g.2)]; exact hdc g g.2 j
        · simp [hr0])
    rwa [hQ j, ZeroMemClass.coe_zero, sub_zero] at h3

end GaloisClosureCondition
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TraceRelationStatements
abbrev mQ {m p : ℕ} [Fact p.Prime] {E' : Cf p} (M : Matrix (Fin m) (Fin m) (OE E')) : Matrix (Fin m) (Fin m) (Ql p) :=
  M.map ((↑) : OE E' → Ql p)
abbrev chQ {p : ℕ} [Fact p.Prime] (χ : G → (Ol p)ˣ) (n : ℤ) (g : G) : Ql p := (((χ g ^ n : (Ol p)ˣ) : Ol p) : Ql p)
def TrRel : Prop := CharactersWithLocalConditions.Chebotarev → ∀ (m : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (E : Cf p) (χ : G → (Ol p)ˣ), 0 < m → UnitarySimilitudeShimura.Base F E₀ →
  IsHom (Gal F) χ → ContinuousOn (fun g => (((χ g : (Ol p)ˣ) : Ol p) : Ql p)) (Gal F) →
  ∀ (S : Finset (Pl F)) (K : ℕ) (E' : Cf p) (hE : E ≤ E') (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (J : Type)
    (_ : Fintype J) (Y : J → GPt p ι E₀ (2 * m) S) (j' : ℤ) (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K))
    (κ : G → (FramedDeformation.Trc E' K)ˣ) (P : Ideal Zb), P.IsMaximal → (p : Zb) ∈ P →
    (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → (∀ o, x (MvPolynomial.C o) = NormFunctor.mkT E' K (NormFunctor.incO hE o)) →
    (∀ (w : Pl F) (P' : Ideal Zb) (φ : G), w ∉ S → TameTaylorWilesSystems.Ov w P' → IsFrob F P' φ → ((χ φ⁻¹ : (Ol p)ˣ) : Ol p) = Ideal.absNorm w.asIdeal) →
    (∀ i, UnrOff S (Y i).r) →
    KillsContractedIdeal (m := m) (S := S) x ((galoisPointVanishingIdeal p ι Y).map (siegelSatake p m S j')) →
    IsHom (Gal F) ρ → IsHom (Gal F) ρ₂ → IsHom (Gal F) κ → LocalLiftingRing.Sm (Gal F) ρ → LocalLiftingRing.Sm (Gal F) ρ₂ → LocalLiftingRing.Sm (Gal F) κ →
    (∀ g ∈ Gal F, ∃ o : OE E', ((κ g : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) = Ideal.Quotient.mk _ o ∧ (o : Ql p) = (((χ g : (Ol p)ˣ) : Ol p) : Ql p)) →
    (∀ (w : Pl F) (P' : Ideal Zb) (φ : G) (hw : w ∉ S ∧ cP w ≠ w) (hw' : cP w ∉ S ∧ cP (cP w) ≠ cP w),
      UnitarySimilitudeShimura.SplitE E₀ w → TameTaylorWilesSystems.Ov w P' → IsFrob F P' φ →
      x (MvPolynomial.X (⟨w, hw.1, hw.2⟩, ⟨1 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩, true)) *
          (Ideal.absNorm w.asIdeal : FramedDeformation.Trc E' K) ^ m * ((κ φ⁻¹ ^ j' : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) +
        x (MvPolynomial.X (⟨cP w, hw'.1, hw'.2⟩, ⟨1 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩, false)) *
          ((κ φ⁻¹ ^ (-j') : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) =
      (ρ φ⁻¹).trace * (Ideal.absNorm w.asIdeal : FramedDeformation.Trc E' K) ^ m * ((κ φ⁻¹ ^ j' : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) +
        (ρ₂ φ⁻¹).trace * ((κ φ⁻¹ ^ (-j') : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K)) →
    ∀ c : G →₀ ℤ_[p], (∀ g ∈ c.support, g ∈ AutomorphyLiftingStatement.loc F P) →
    (∀ j, (c.sum fun g a => (a : Ql p) • (((χ g ^ (-((m : ℤ) + j')) : (Ol p)ˣ) : Ol p) : Ql p) • (AutomorphyLiftingStatement.gen (Y j).r g).val) = 0) →
    ∀ ρ' ρ₂' : G → Matrix (Fin m) (Fin m) (OE E'), (∀ g ∈ Gal F, (ρ' g).map (NormFunctor.mkT E' K) = ρ g) →
      (∀ g ∈ Gal F, (ρ₂' g).map (NormFunctor.mkT E' K) = ρ₂ g) →
      ∀ h ∈ Gal F, ‖chQ χ ((m : ℤ) + j') h * ((c.sum fun g a => (a : Ql p) • mQ (ρ' g)) * mQ (ρ' h)).trace +
        chQ χ (-j') h * ((c.sum fun g a => ((a : Ql p) * chQ χ (-((m : ℤ) + 2 * j')) g) • mQ (ρ₂' g)) * mQ (ρ₂' h)).trace‖ ≤
        ‖(p : Ql p)‖ ^ K
end TraceRelationStatements
end WeightedShifting
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace EsymmScalarMembership

lemma esymm_smul (s : Multiset ℂ) (c : ℂ) (k : ℕ) : (s.map fun a => c * a).esymm k = c ^ k * s.esymm k := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
  rw [← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun t ht => ?_)
  have := Multiset.prod_map_mul (m := t) (f := fun _ => c) (g := fun a => a)
  simp only [Multiset.map_const', Multiset.prod_replicate, Multiset.map_id'] at this
  simp only [Function.comp_apply]
  rw [this, (Multiset.mem_powersetCard.1 ht).2]

theorem b_mem {F E₀ : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {N : ℕ}
    {S : Finset (Pl F)} (Y : GPt p ι E₀ N S) {w : Pl F} (hw : w ∉ S ∧ cP w ≠ w) (i : Fin (N + 1))
    (hs : UnitarySimilitudeShimura.SplitE E₀ w) {P : Ideal Zb} (hP : TameTaylorWilesSystems.Ov w P) {φ : G} (hφ : IsFrob F P φ) (L : Subfield (Ql p))
    (hL : ∀ a b, (AutomorphyLiftingStatement.gen Y.r φ⁻¹).val a b ∈ L) : ((Y.b (⟨w, hw.1, hw.2⟩, i) : Ol p) : Ql p) ∈ L := by
  have hF := (Y.at'.2.2 w ⟨P, hP.1, hP.2.symm⟩ (by simpa using hw.1) hs).2 φ hφ
  have hE := Y.ev (⟨w, hw.1, hw.2⟩, i)
  set A := (AutomorphyLiftingStatement.gen Y.r φ⁻¹).val
  set k : ℕ := (i : ℕ) with hk
  have hkN : k ≤ N := Nat.lt_succ_iff.1 i.2
  have hc : (Y.lam w).card = N := hE.1
  have hcoef : A.charpoly.coeff (N - k) ∈ L := by
    let A' : Matrix (Fin N) (Fin N) L := fun a b => ⟨A a b, hL a b⟩
    have : A = A'.map L.subtype := by ext a b; rfl
    rw [this, Matrix.charpoly_map, Polynomial.coeff_map]
    exact (A'.charpoly.coeff (N - k)).2
  set q : ℕ := Ideal.absNorm w.asIdeal
  have hq0 : q ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  have hqv : (SymplecticTransfer.qv w : ℂ) = (q : ℂ) := by simp [SymplecticTransfer.qv, q]
  set c : ℂ := (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2)
  have h1 : ι (A.charpoly.coeff (N - k)) = (-1) ^ k * (c ^ k * (Y.lam w).esymm k) := by
    have h2 : ι (A.charpoly.coeff (N - k)) = (A.charpoly.map ι.toRingHom).coeff (N - k) :=
      (Polynomial.coeff_map ι.toRingHom _).symm
    rw [h2, hF, UnitaryTraceFormula.NormalizedHeckePolynomial]
    rw [show (Multiset.map (fun α => X - C (c * α)) (Y.lam w)) =
      Multiset.map (fun a => X - C a) ((Y.lam w).map fun α => c * α) by rw [Multiset.map_map]; rfl]
    rw [Multiset.prod_X_sub_C_coeff _ (by simp [hc]), Multiset.card_map, hc, show N - (N - k) = k by omega, esymm_smul]
  have hb : ι (Y.b (⟨w, hw.1, hw.2⟩, i)) = (q : ℂ) ^ ((((k * (N - k) : ℕ) : ℂ)) / 2) * (Y.lam w).esymm k := by
    rw [hE.2, UnitaryTraceFormula.ev, hqv]
  set T : ℕ := k * (k - 1) / 2
  have hT : (T : ℂ) = ((k : ℂ) * ((k : ℂ) - 1)) / 2 := by
    have h2 : T * 2 = k * (k - 1) := Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
    rw [eq_div_iff (by norm_num)]
    have h3 : ((T * 2 : ℕ) : ℂ) = ((k * (k - 1) : ℕ) : ℂ) := by rw [h2]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp only [h0, Nat.zero_sub, mul_zero, Nat.cast_zero, zero_mul] at h3 ⊢
      push_cast at h3; simpa using h3
    · push_cast [Nat.cast_sub h0] at h3; rw [h3]
  have hq0' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  have key : (q : ℂ) ^ ((((k * (N - k) : ℕ) : ℂ)) / 2) * (q : ℂ) ^ T = c ^ k := by
    rw [← Complex.cpow_natCast (q : ℂ) T, ← Complex.cpow_add _ _ hq0', show c = (q : ℂ) ^ (((N : ℂ) - 1) / 2) by
      rw [← hqv], ← Complex.cpow_nat_mul]
    congr 1
    rw [hT, Nat.cast_mul, Nat.cast_sub hkN]; ring
  have hbq : ((Y.b (⟨w, hw.1, hw.2⟩, i) : Ol p) : Ql p) * (q : Ql p) ^ T = (-1) ^ k * A.charpoly.coeff (N - k) := by
    apply ι.injective
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast, map_neg, map_one, h1, hb]
    rw [mul_right_comm, key, ← mul_assoc, ← mul_assoc, ← mul_pow]
    norm_num
  have hqT : (q : Ql p) ^ T ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq0)
  rw [← eq_div_iff hqT] at hbq
  rw [hbq]
  exact L.div_mem (L.mul_mem (L.pow_mem (L.neg_mem L.one_mem) _) hcoef) (L.pow_mem (natCast_mem L q) T)

end EsymmScalarMembership
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SatakeSupportAnnihilation
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

lemma residueCardUnit_zpow_mem₂ (E : Cf p) (w : Pl F) (n : ℤ) : ((((qu p w ^ n : (Ol p)ˣ)) : Ol p) : Ql p) ∈ E := by
  have h1 : ((qu p w : Ol p) : Ql p) ∈ E := by
    unfold qu; split_ifs with h
    · rw [IsUnit.unit_spec]; simpa using E.natCast_mem _
    · simpa using E.one_mem
  have h2 : ∀ u : (Ol p)ˣ, (((u⁻¹ : (Ol p)ˣ) : Ol p) : Ql p) = ((u : Ol p) : Ql p)⁻¹ := fun u => by
    refine (eq_inv_of_mul_eq_one_left ?_)
    show ((((u⁻¹ : (Ol p)ˣ) : Ol p) * (u : Ol p) : Ol p) : Ql p) = ((1 : Ol p) : Ql p)
    rw [Units.inv_mul]
  rcases n with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    push_cast
    exact pow_mem h1 n
  · rw [zpow_negSucc, h2, Units.val_pow_eq_pow_val]
    push_cast
    exact inv_mem (pow_mem h1 _)

def residueCardPowInIntegers (E : Cf p) (w : Pl F) (n : ℤ) : OE E :=
  ⟨((qu p w ^ n : (Ol p)ˣ) : Ol p), Subring.mem_inf.2 ⟨residueCardUnit_zpow_mem₂ E w n, ((qu p w ^ n : (Ol p)ˣ) : Ol p).2⟩⟩

lemma integersInclusion_qE (E : Cf p) (w : Pl F) (n : ℤ) : integersInclusion E (residueCardPowInIntegers E w n) = ((qu p w ^ n : (Ol p)ˣ) : Ol p) := rfl

variable (E : Cf p) (m : ℕ) (S : Finset (Pl F)) (j : ℤ)

def tvE (w : Pl F) (i : ℕ) (b : Bool) : MvPolynomial (IxG m S) (OE E) :=
  if i = 0 then 1 else if h : w ∉ S ∧ cP w ≠ w ∧ i ≤ m then
    C (residueCardPowInIntegers E w (if b then j * (i : ℕ) else -(j * (i : ℕ)))) * X (⟨w, h.1, h.2.1⟩, ⟨i, by omega⟩, b) else 0

def sE (v : UnitaryTraceFormula.Ix (2 * m) S) : MvPolynomial (IxG m S) (OE E) :=
  ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), if a + b = (v.2 : ℕ) then
    C (residueCardPowInIntegers E v.1.1 ((a * (m - b) : ℕ) : ℤ)) * tvE E m S j v.1.1 a true * tvE E m S j (cP v.1.1) b false else 0

lemma map_integralTwistedHeckeOperator (w : Pl F) (i : ℕ) (b : Bool) :
    (tvE E m S j w i b).map (integersInclusion E) = tw p m S j (tv p m S w i b) := by
  unfold tvE tv
  by_cases h0 : i = 0
  · simp [h0]
  · by_cases h1 : w ∉ S ∧ cP w ≠ w ∧ i ≤ m
    · rw [if_neg h0, if_neg h0, dif_pos h1, dif_pos h1, map_mul, map_C, map_X, integersInclusion_qE]
      simp only [tw, aeval_X]
    · rw [if_neg h0, if_neg h0, dif_neg h1, dif_neg h1]; simp

lemma map_integralSatakeVariable (v : UnitaryTraceFormula.Ix (2 * m) S) : (sE E m S j v).map (integersInclusion E) = siegelSatake p m S j (X v) := by
  simp only [sE, siegelSatake, AlgHom.comp_apply, aeval_X, map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [map_mul, map_mul, map_C, map_integralTwistedHeckeOperator, map_integralTwistedHeckeOperator, integersInclusion_qE, map_mul, map_mul]
    congr 2
    rw [show (tw p m S j) (C ((qu p v.1.1 : Ol p) ^ (a * (m - b)))) = C ((qu p v.1.1 : Ol p) ^ (a * (m - b))) from
      aeval_C _ _, zpow_natCast, Units.val_pow_eq_pow_val]
  · simp

variable (E₀ : Fld)
abbrev SplitPlaceVariables : Type := {v : UnitaryTraceFormula.Ix (2 * m) S // UnitarySimilitudeShimura.SplitE E₀ v.1.1 ∧ UnitarySimilitudeShimura.SplitE E₀ (cP v.1.1)}

def integralUnitarySatake : MvPolynomial (SplitPlaceVariables m S E₀) (OE E) →+* MvPolynomial (IxG m S) (OE E) :=
  (bind₁ fun v : SplitPlaceVariables m S E₀ => sE E m S j v.1).toRingHom

lemma integralUnitarySatake_C (o : OE E) : integralUnitarySatake E m S j E₀ (C o) = C o := by simp [integralUnitarySatake]

lemma integralUnitarySatake_X (v : SplitPlaceVariables m S E₀) : integralUnitarySatake E m S j E₀ (X v) = sE E m S j v.1 := by simp [integralUnitarySatake]

lemma map_integralUnitarySatake (Q : MvPolynomial (SplitPlaceVariables m S E₀) (OE E)) :
    (integralUnitarySatake E m S j E₀ Q).map (integersInclusion E) = siegelSatake p m S j ((rename Subtype.val Q).map (integersInclusion E)) := by
  induction Q using MvPolynomial.induction_on with
  | C o =>
    rw [integralUnitarySatake_C, map_C, rename_C, map_C]
    exact (aeval_C _ _).symm.trans (by rw [siegelSatake, AlgHom.comp_apply, aeval_C]; exact (aeval_C _ _).symm)
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P v hP => rw [map_mul, map_mul, hP, integralUnitarySatake_X, map_integralSatakeVariable, map_mul, rename_X, map_mul, map_X, map_mul]

lemma integralTwistedHeckeOperator_mem_supported {w : Pl F} (hw : UnitarySimilitudeShimura.SplitE E₀ w) (i : ℕ) (b : Bool) :
    tvE E m S j w i b ∈ supported (OE E) {s : IxG m S | UnitarySimilitudeShimura.SplitE E₀ s.1.1} := by
  unfold tvE
  by_cases h0 : i = 0
  · rw [if_pos h0]; exact one_mem _
  · rw [if_neg h0]
    by_cases h1 : w ∉ S ∧ cP w ≠ w ∧ i ≤ m
    · rw [dif_pos h1]
      exact mul_mem (by simpa using (supported (OE E) _).algebraMap_mem _) (X_mem_supported.2 hw)
    · rw [dif_neg h1]; exact zero_mem _

lemma integralUnitarySatake_mem_supported (Q : MvPolynomial (SplitPlaceVariables m S E₀) (OE E)) :
    integralUnitarySatake E m S j E₀ Q ∈ supported (OE E) {s : IxG m S | UnitarySimilitudeShimura.SplitE E₀ s.1.1} := by
  induction Q using MvPolynomial.induction_on with
  | C o => rw [integralUnitarySatake_C]; simpa using (supported (OE E) _).algebraMap_mem o
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P v hP =>
    rw [map_mul, integralUnitarySatake_X]
    refine mul_mem hP (Subalgebra.sum_mem _ fun a _ => Subalgebra.sum_mem _ fun b _ => ?_)
    split_ifs
    · exact mul_mem (mul_mem (by simpa using (supported (OE E) _).algebraMap_mem _) (integralTwistedHeckeOperator_mem_supported E m S j E₀ v.2.1 _ _))
        (integralTwistedHeckeOperator_mem_supported E m S j E₀ v.2.2 _ _)
    · exact zero_mem _

lemma kill {ι : Ql p ≃+* ℂ} {J : Type} (Y : J → GPt p ι E₀ (2 * m) S) {E' : Cf p} {K : ℕ}
    (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (hk : KillP (SpV E₀) x ((galoisPointVanishingIdeal p ι Y).map (siegelSatake p m S j)))
    (Q : MvPolynomial (SplitPlaceVariables m S E₀) (OE E)) (hQ : ∀ i, eval₂ (integersInclusion E) (fun v => (Y i).b v.1) Q = 0) :
    x (integralUnitarySatake E m S j E₀ Q) = 0 := by
  refine hk _ (fun s hs => (mem_supported.1 (integralUnitarySatake_mem_supported E m S j E₀ Q)) hs) ?_
  rw [map_integralUnitarySatake]
  refine Ideal.mem_map_of_mem _ ?_
  simp only [galoisPointVanishingIdeal, Ideal.mem_iInf, RingHom.mem_ker]
  intro i
  rw [eval_map, eval₂_rename]
  exact hQ i

end SatakeSupportAnnihilation
end WeightedShifting
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace EsymmTraceFormula

lemma esymm_one' {R : Type} [CommSemiring R] (s : Multiset R) : s.esymm 1 = s.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one]

theorem trB {F E₀ : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {N : ℕ}
    {S : Finset (Pl F)} (Y : GPt p ι E₀ N S) (hN : 0 < N) {w : Pl F} (hw : w ∉ S ∧ cP w ≠ w) (i : Fin (N + 1))
    (hi : (i : ℕ) = 1) (hs : UnitarySimilitudeShimura.SplitE E₀ w) {P : Ideal Zb} (hP : TameTaylorWilesSystems.Ov w P) {φ : G} (hφ : IsFrob F P φ) :
    ((Y.b (⟨w, hw.1, hw.2⟩, i) : Ol p) : Ql p) = (AutomorphyLiftingStatement.gen Y.r φ⁻¹).val.trace := by
  have hF := (Y.at'.2.2 w ⟨P, hP.1, hP.2.symm⟩ (by simpa using hw.1) hs).2 φ hφ
  have hE := Y.ev (⟨w, hw.1, hw.2⟩, i)
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  apply ι.injective
  have h2 : ∀ (q : Polynomial (Ql p)) n, ι (q.coeff n) = (q.map ι.toRingHom).coeff n := fun q n =>
    (Polynomial.coeff_map ι.toRingHom n).symm
  rw [Matrix.trace_eq_neg_charpoly_coeff, map_neg, h2, hF, hE.2, UnitaryTraceFormula.NormalizedHeckePolynomial, UnitaryTraceFormula.ev, hi]
  rw [show (Multiset.map (fun α => X - C ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α)) (Y.lam w)) =
    Multiset.map (fun a => X - C a) ((Y.lam w).map fun α => (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α) by
      rw [Multiset.map_map]; rfl]
  have hc : (Y.lam w).card = N := hE.1
  rw [Multiset.prod_X_sub_C_coeff _ (by simp [hc])]
  simp only [Multiset.card_map, hc, Fintype.card_fin]
  rw [show N - (N - 1) = 1 by omega, esymm_one', esymm_one', Multiset.sum_map_mul_left]
  have : (((1 * (N - 1) : ℕ) : ℂ) / 2) = (((N : ℂ) - 1) / 2) := by
    rw [one_mul, Nat.cast_sub (by omega)]; simp
  rw [this, Multiset.map_id']; ring

end EsymmTraceFormula
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SplitFrobeniusDensity
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld}

theorem exists_finite_extension_eigenvalues_mem {N : ℕ} {S : Finset (Pl F)} {J : Type} [Finite J] (Y : J → GPt p ι E₀ N S) :
    ∃ E'' : Cf p, FiniteDimensional ℚ_[p] E'' ∧ ∀ i (v : UnitaryTraceFormula.Ix N S), UnitarySimilitudeShimura.SplitE E₀ v.1.1 → ((Y i).b v : Ql p) ∈ E'' := by
  choose Ei hEi hmem using fun i => AutomorphicRepresentationsGL.LB.def_fld (AutomorphicRepresentationsGL.isRep_genericFibre (Y i).at'.1)
  obtain ⟨E'', hE'', hle⟩ := AutomorphicRepresentationsGL.LB.ex_sup hEi
  refine ⟨E'', hE'', fun i v hs => ?_⟩
  obtain ⟨P, hP, hplc⟩ := CharactersWithLocalConditions.exists_over v.1.1
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob F P
  have hOv : TameTaylorWilesSystems.Ov v.1.1 P := ⟨hP, congrArg (fun u : Pl F => u.asIdeal) hplc⟩
  exact EsymmScalarMembership.b_mem (Y i) v.1.2 v.2 hs hOv hφ E''.toSubfield fun a b =>
    hle i (hmem i _ (inv_mem hφ.1) a b)

lemma tr_coe {N : ℕ} (r : Rep N (Ol p)) (g : G) : (((r g).val.trace : Ol p) : Ql p) = (AutomorphyLiftingStatement.gen r g).val.trace := by
  simp [AutomorphyLiftingStatement.gen, Matrix.trace]

def SplitInverseFrobeniusSet (F : Fld) [NumberField F] [IsCMField F] (E₀ : Fld) (S : Finset (Pl F)) : Set G :=
  {d | ∃ (w : Pl F) (P : Ideal Zb) (φ : G), w ∉ S ∧ cP w ∉ S ∧ cP w ≠ w ∧ UnitarySimilitudeShimura.SplitE E₀ w ∧ UnitarySimilitudeShimura.SplitE E₀ (cP w) ∧
    TameTaylorWilesSystems.Ov w P ∧ IsFrob F P φ ∧ d = φ⁻¹}

lemma D_sub (S : Finset (Pl F)) : SplitInverseFrobeniusSet F E₀ S ⊆ (Gal F : Set G) := by
  rintro _ ⟨w, P, φ, -, -, -, -, -, -, hφ, rfl⟩; exact inv_mem hφ.1

lemma D_dense (hF : FrobAp) (hb : UnitarySimilitudeShimura.Base F E₀) (S : Finset (Pl F)) : (Gal F : Set G) ⊆ closure (SplitInverseFrobeniusSet F E₀ S) := by
  intro g hg
  rw [mem_closure_iff_nhds]
  intro t ht
  have c : ContinuousAt (fun x : G => g * x) 1 := by fun_prop
  have := c.tendsto (by rwa [mul_one])
  obtain ⟨N, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 this
  obtain ⟨w, P, φ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hF F E₀ N S g hb hN hg
  refine ⟨φ⁻¹, ?_, w, P, φ, h1, h2, h3, h4, h5, h6, h7, rfl⟩
  have := hs (inv_mem h8)
  simpa [mul_inv_rev] using this

end SplitFrobeniusDensity
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TraceLocallyConstant
variable {p : ℕ} [Fact p.Prime]

lemma small {E' : Cf p} {K : ℕ} (o : OE E') (h : NormFunctor.mkT E' K o = 0) : Cg p K o 0 := by
  rw [NormFunctor.mkT, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h
  obtain ⟨a, rfl⟩ := h
  unfold Cg
  rw [sub_zero]
  have ha : ‖((a : OE E') : Ql p)‖ ≤ 1 := UnitarySimilitudeShimura.Cl.mem_Ol.1 (Subring.mem_inf.1 a.2).2
  have e : (((a * (p : OE E') ^ K : OE E')) : Ql p) = (a : Ql p) * (p : Ql p) ^ K := by push_cast; rfl
  rw [e, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) ha

lemma cg_of_mk {E' : Cf p} {K : ℕ} (o o' : OE E') (h : NormFunctor.mkT E' K o = NormFunctor.mkT E' K o') : Cg p K o o' := by
  have := small (o - o') (by rw [map_sub, h, sub_self])
  unfold Cg at this ⊢
  simpa using this

lemma gen_one {n : ℕ} {H : Subgroup G} {r : Rep n (Ol p)} (hr : IsRep H r) : AutomorphyLiftingStatement.gen r 1 = 1 := by
  have h := hr.1 1 H.one_mem 1 H.one_mem
  rw [one_mul] at h
  have h1 : r 1 = 1 := mul_left_cancel (a := r 1) (by rw [mul_one]; exact h.symm)
  simp [AutomorphyLiftingStatement.gen, h1]

lemma gen_mul {n : ℕ} {H : Subgroup G} {r : Rep n (Ol p)} (hr : IsRep H r) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    (AutomorphyLiftingStatement.gen r (a * b)).val = (AutomorphyLiftingStatement.gen r a).val * (AutomorphyLiftingStatement.gen r b).val := by
  simp [AutomorphyLiftingStatement.gen, hr.1 a ha b hb]

lemma gen_le {n : ℕ} (r : Rep n (Ol p)) (g : G) (a b : Fin n) : ‖(AutomorphyLiftingStatement.gen r g).val a b‖ ≤ 1 := by
  have := UnitarySimilitudeShimura.Cl.mem_Ol.1 ((r g).val a b).2
  simpa [AutomorphyLiftingStatement.gen] using this

theorem lc {F : Fld} {n : ℕ} (r : Rep n (Ol p)) (hr : IsRep (Gal F) r) (N : ℕ) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ Gal F, ∀ g' ∈ Gal F, g⁻¹ * g' ∈ Gal M →
      Cg p N ((r g).val.trace : Ol p) ((r g').val.trace : Ol p) := by
  have hp : 0 < ‖(p : Ql p)‖ ^ N := by
    have : (p : Ql p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    positivity
  have hev : ∀ᶠ h in nhdsWithin 1 (Gal F : Set G), ∀ a b,
      ‖(AutomorphyLiftingStatement.gen r h).val a b - (1 : Matrix (Fin n) (Fin n) (Ql p)) a b‖ < ‖(p : Ql p)‖ ^ N := by
    rw [Filter.eventually_all]; intro a
    rw [Filter.eventually_all]; intro b
    have hc : ContinuousWithinAt (fun h => (AutomorphyLiftingStatement.gen r h).val a b) (Gal F) 1 :=
      (Continuous.continuousAt (f := fun M : Matrix (Fin n) (Fin n) (Ql p) => M a b) (by fun_prop)).comp_continuousWithinAt
        (hr.2 1 (Gal F).one_mem)
    have := hc.tendsto.eventually (Metric.ball_mem_nhds ((AutomorphyLiftingStatement.gen r 1).val a b) hp)
    refine this.mono fun h hh => ?_
    rw [dist_eq_norm, gen_one hr] at hh
    simpa using hh
  obtain ⟨u, hu, h1u, hsub⟩ := mem_nhdsWithin.1 hev
  obtain ⟨M, hM, hMu⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb u).1 (hu.mem_nhds h1u)
  refine ⟨M, hM, fun g hg g' hg' hgg => ?_⟩
  have hh : g⁻¹ * g' ∈ Gal F := mul_mem (inv_mem hg) hg'
  have hb := hsub ⟨hMu hgg, hh⟩
  have e : (AutomorphyLiftingStatement.gen r g').val = (AutomorphyLiftingStatement.gen r g).val * (AutomorphyLiftingStatement.gen r (g⁻¹ * g')).val := by
    rw [← gen_mul hr hg hh, mul_inv_cancel_left]
  unfold Cg
  rw [SplitFrobeniusDensity.tr_coe, SplitFrobeniusDensity.tr_coe, norm_sub_rev, e,
    show ∀ A B : Matrix (Fin n) (Fin n) (Ql p), (A * B).trace - A.trace = (A * (B - 1)).trace by
      intro A B; rw [mul_sub, mul_one, Matrix.trace_sub]]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp.le fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp.le fun k _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (gen_le r g i k)).trans (by simpa using (hb k i).le)

lemma gen_pow {n : ℕ} {H : Subgroup G} {r : Rep n (Ol p)} (hr : IsRep H r) {a : G} (ha : a ∈ H) (k : ℕ) :
    (AutomorphyLiftingStatement.gen r (a ^ k)).val = (AutomorphyLiftingStatement.gen r a).val ^ k := by
  induction k with
  | zero => simp [gen_one hr]
  | succ k ih => rw [pow_succ, gen_mul hr (pow_mem ha k) ha, ih, pow_succ]

end TraceLocallyConstant
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace HeckePowerPolynomialStatement
def FrobeniusPowerNormPolynomial : Prop := ∀ (m : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (S : Finset (Pl F)) (E E' : Cf p) (hE : E ≤ E') (K : ℕ) (j : ℤ) (w : Pl F) (k : ℕ), 0 < m → OkS p S → w ∉ S →
  cP w ∉ S → cP w ≠ w → UnitarySimilitudeShimura.SplitE E₀ w → ∃ Nk : MvPolynomial (UnitaryTraceFormula.Ix (2 * m) S) (OE E), (∀ v ∈ Nk.vars, v.1.1 = w) ∧
  (∀ (Y : GPt p ι E₀ (2 * m) S) (P : Ideal Zb) (φ : G), TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
    ((eval₂ (integersInclusion E) Y.b Nk : Ol p) : Ql p) = ((AutomorphyLiftingStatement.gen Y.r φ⁻¹).val ^ k).trace) ∧
  ∀ (t : MvPolynomial (IxG m S) (OE E)) (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (u : (FramedDeformation.Trc E' K)ˣ),
    t.map (integersInclusion E) = siegelSatake p m S j (Nk.map (integersInclusion E)) → IsIntegersAlgebraMap hE x → (u : FramedDeformation.Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) →
    x t = (u ^ ((k : ℤ) * ((m : ℤ) + j)) : (FramedDeformation.Trc E' K)ˣ) *
        (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x w true)) ^ k).trace +
      (u ^ (-((k : ℤ) * j)) : (FramedDeformation.Trc E' K)ˣ) *
        (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x (cP w) false)) ^ k).trace
end HeckePowerPolynomialStatement
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace PadicIntegerInclusion

variable {p : ℕ} [Fact p.Prime]
def aO (E : Cf p) (a : ℤ_[p]) : OE E :=
  ⟨algebraMap ℚ_[p] (Ql p) a, Subring.mem_inf.2 ⟨E.algebraMap_mem _,
    UnitarySimilitudeShimura.Cl.mem_Ol.2 (by rw [norm_algebraMap']; exact a.2)⟩⟩

lemma padicInt_smul_eq_algebraMap_mul (a : ℤ_[p]) (z : Ql p) : a • z = algebraMap ℚ_[p] (Ql p) a * z := by
  rw [Algebra.smul_def]; rfl

lemma inclusion_padicIntToIntegers {E E' : Cf p} (hE : E ≤ E') (a : ℤ_[p]) : NormFunctor.incO hE (aO E a) = aO E' a := rfl


theorem finOne (hC : ClosureOfFinitelyManyPoints) (hF : FrobAp) (hP : HeckePowerPolynomialStatement.FrobeniusPowerNormPolynomial) : FinOne := by
  intro m F _ _ p _ ι E₀ S E E' hE K x J _ Y j hm hb hEf hS hlin hkill
  let I := SatakeSupportAnnihilation.SplitPlaceVariables m S E₀
  let xj := x.comp (SatakeSupportAnnihilation.integralUnitarySatake E m S j E₀)
  let b' : J → I → Ol p := fun i v => (Y i).b v.1
  let f : J → G → Ol p := fun i g => ((Y i).r g).val.trace
  let D := SplitFrobeniusDensity.SplitInverseFrobeniusSet F E₀ S
  have hD : ∀ d ∈ D, ∃ (w : Pl F) (P : Ideal Zb) (φ : G), w ∉ S ∧ cP w ∉ S ∧ cP w ≠ w ∧ UnitarySimilitudeShimura.SplitE E₀ w ∧
      UnitarySimilitudeShimura.SplitE E₀ (cP w) ∧ TameTaylorWilesSystems.Ov w P ∧ IsFrob F P φ ∧ d = φ⁻¹ := fun d hd => hd
  choose! wf Pf φf hwf using hD
  have h1m : 1 < 2 * m + 1 := by omega
  obtain ⟨w0, P0, φ0, a1, a2, a3, a4, a5, -, -, -⟩ := hF F E₀ ⊥ S 1 hb inferInstance (Gal F).one_mem
  let v0 : I := ⟨(⟨w0, a1, a3⟩, ⟨1, h1m⟩), a4, a5⟩
  let v : G → I := fun d => if h : d ∈ D then
    ⟨(⟨wf d, (hwf d h).1, (hwf d h).2.2.1⟩, ⟨1, h1m⟩), (hwf d h).2.2.2.1, (hwf d h).2.2.2.2.1⟩ else v0
  obtain ⟨E'', hE''fd, hE''⟩ := SplitFrobeniusDensity.exists_finite_extension_eigenvalues_mem Y
  have hbm : ∀ i v, (b' i v : Ql p) ∈ E'' := fun i v => hE'' i v.1 v.2.1
  have hcont : ∀ i, ContinuousOn (fun g => (f i g : Ql p)) (Gal F) := fun i => by
    have e : (fun g => (f i g : Ql p)) = fun g => (AutomorphyLiftingStatement.gen (Y i).r g).val.trace := funext fun g => SplitFrobeniusDensity.tr_coe _ g
    rw [e]
    exact (continuous_id.matrix_trace).comp_continuousOn (Y i).at'.1.2
  have hfD : ∀ i, ∀ d ∈ D, f i d = b' i (v d) := by
    intro i d hd
    apply Subtype.ext
    have h := hwf d hd
    have e1 := EsymmTraceFormula.trB (Y i) (by omega) ⟨h.1, h.2.2.1⟩ ⟨1, h1m⟩ rfl h.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    simp only [f, b', v, dif_pos hd]
    rw [SplitFrobeniusDensity.tr_coe, e1, ← h.2.2.2.2.2.2.2]
  have hxC : ∀ o, xj (C o) = NormFunctor.mkT E' K (NormFunctor.incO hE o) := fun o => by
    simp only [xj, RingHom.comp_apply, SatakeSupportAnnihilation.integralUnitarySatake_C]; exact hlin o
  have hxk : ∀ Q, (∀ i, eval₂ (integersInclusion E) (b' i) Q = 0) → xj Q = 0 := fun Q hQ =>
    SatakeSupportAnnihilation.kill E m S j E₀ Y x hkill Q hQ
  obtain ⟨τ, hτD, ⟨N, hτN⟩, hτQ⟩ := hC p E E' E'' hE K I J (Gal F) b' f D v xj hEf hE''fd (fun i v => hbm i v) hcont
    (SplitFrobeniusDensity.D_sub S) (SplitFrobeniusDensity.D_dense hF hb S) hfD hxC hxk
  choose τ' hτ' using fun g : G => Ideal.Quotient.mk_surjective (τ g)
  refine ⟨fun g => τ' g, ?_, ?_, ?_, ?_⟩
  · intro Q hQ
    let Q₃ : MvPolynomial (↥(Gal F) ⊕ I) (OE E) := rename Sum.inl (Q.map (Int.castRingHom (OE E)))
    have hyp : ∀ i, eval₂ (integersInclusion E) (Sum.elim (fun g : Gal F => f i g) (b' i)) Q₃ = 0 := by
      intro i
      let ρ : Gal F →* Matrix (Fin (2 * m)) (Fin (2 * m)) (Ql p) :=
        { toFun := fun g => (AutomorphyLiftingStatement.gen (Y i).r g).val
          map_one' := by simp [TraceLocallyConstant.gen_one (Y i).at'.1]
          map_mul' := fun a b => TraceLocallyConstant.gen_mul (Y i).at'.1 a.2 b.2 }
      have h0 := hQ (Ql p) ρ
      apply Subtype.ext
      change (Ol p).toSubring.subtype (eval₂ (integersInclusion E) _ Q₃) = 0
      rw [eval₂_comp_left, eval₂_rename, eval₂_map]
      rw [eval_map] at h0
      convert h0 using 1
      congr 1
      all_goals first | exact RingHom.ext_int _ _ | (funext g; exact SplitFrobeniusDensity.tr_coe _ _)
    have hres := hτQ Q₃ hyp
    rw [eval₂_rename, eval₂_map] at hres
    set o : OE E' := eval₂ (Int.castRingHom (OE E')) (fun g : Gal F => τ' g) Q
    have ho : ((o : OE E') : Ql p) = eval (fun g : Gal F => (τ' g : Ql p)) (Q.map (Int.castRingHom (Ql p))) := by
      rw [eval_map]
      change (OE E').subtype (eval₂ _ _ Q) = _
      rw [eval₂_comp_left]
      congr 1
      all_goals first | exact RingHom.ext_int _ _ | rfl
    rw [← ho]
    apply TraceLocallyConstant.small
    rw [NormFunctor.mkT, eval₂_comp_left]
    convert hres using 2
    · exact RingHom.ext_int _ _
    · funext g; exact hτ' g
  · choose Mi hMi hlc using fun i => TraceLocallyConstant.lc (Y i).r (Y i).at'.1 N
    refine ⟨⨆ i, Mi i, inferInstance, fun g g' hgg => ?_⟩
    have e : τ g = τ g' := hτN g g.2 g' g'.2 fun i =>
      hlc i g g.2 g' g'.2 (CharactersWithLocalConditions.Gal_anti (le_iSup Mi i) hgg)
    exact TraceLocallyConstant.cg_of_mk _ _ (by rw [NormFunctor.mkT, hτ', hτ', e])
  · intro y hy
    let Q₃ : MvPolynomial (↥(Gal F) ⊕ I) (OE E) := y.sum fun g a => C (aO E a) * X (Sum.inl g)
    have hyp : ∀ i, eval₂ (integersInclusion E) (Sum.elim (fun g : Gal F => f i g) (b' i)) Q₃ = 0 := by
      intro i
      apply Subtype.ext
      change (Ol p).toSubring.subtype (eval₂Hom (integersInclusion E) _ Q₃) = 0
      simp only [Q₃, map_finsuppSum, map_mul, eval₂Hom_C, eval₂Hom_X', Sum.elim_inl]
      rw [← hy i]
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp only
      rw [padicInt_smul_eq_algebraMap_mul, ← SplitFrobeniusDensity.tr_coe]
      rfl
    have hres := hτQ Q₃ hyp
    change eval₂Hom (xj.comp C) _ Q₃ = 0 at hres
    simp only [Q₃, map_finsuppSum, map_mul, eval₂Hom_C, eval₂Hom_X', Sum.elim_inl, RingHom.comp_apply, hxC, inclusion_padicIntToIntegers] at hres
    set o : OE E' := y.sum fun g a => aO E' a * τ' g
    have ho : ((o : OE E') : Ql p) = y.sum fun g a => a • (τ' g : Ql p) := by
      change (OE E').subtype o = _
      simp only [o, map_finsuppSum, map_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp only
      rw [padicInt_smul_eq_algebraMap_mul]; rfl
    rw [← ho]
    apply TraceLocallyConstant.small
    simp only [o, map_finsuppSum, map_mul, hτ']
    exact hres
  · intro w P φ u k hwS hs hOv hφ hu
    have hne : cP w ≠ w := by
      intro e
      obtain ⟨z, hz, -, hz'⟩ := hs
      exact hz' (by rw [show AutomorphyLiftingStatement.conjPlace F w = w from e]; exact hz)
    have hcS : cP w ∉ S := fun h => hwS (by have := (hS.1 (cP w) h).2; rwa [UnitaryLift.conjPlace_conjPlace₆] at this)
    have hs' : UnitarySimilitudeShimura.SplitE E₀ (cP w) := UnitarySimilitudeShimura.E.splitE_c hb.iq hs
    obtain ⟨Nk, hvars, hval, hx⟩ := hP m F p ι E₀ S E E' hE K j w k hm hS hwS hcS hne hs
    obtain ⟨Nk', hNk'⟩ := exists_rename_eq_of_vars_subset_range Nk (Subtype.val : I → UnitaryTraceFormula.Ix (2 * m) S)
      Subtype.val_injective fun v hv => by
        have e := hvars v hv
        exact ⟨⟨v, by rw [e]; exact hs, by rw [e]; exact hs'⟩, rfl⟩
    let Q₃ : MvPolynomial (↥(Gal F) ⊕ I) (OE E) := X (Sum.inl (φ⁻¹ ^ k)) - rename Sum.inr Nk'
    have hyp : ∀ i, eval₂ (integersInclusion E) (Sum.elim (fun g : Gal F => f i g) (b' i)) Q₃ = 0 := by
      intro i
      apply Subtype.ext
      have h1 := hval (Y i) P φ hOv hφ
      rw [← hNk', eval₂_rename] at h1
      simp only [Q₃, eval₂_sub, eval₂_X, Sum.elim_inl, eval₂_rename]
      change ((f i (φ⁻¹ ^ k : Gal F) : Ol p) : Ql p) - ((eval₂ (integersInclusion E) (b' i) Nk' : Ol p) : Ql p) = 0
      rw [sub_eq_zero, SplitFrobeniusDensity.tr_coe]
      rw [show (b' i) = (Y i).b ∘ Subtype.val from rfl, h1]
      congr 1
      push_cast
      exact TraceLocallyConstant.gen_pow (Y i).at'.1 (inv_mem φ.2) k
    have hres := hτQ Q₃ hyp
    simp only [Q₃, eval₂_sub, eval₂_X, Sum.elim_inl, eval₂_rename, sub_eq_zero] at hres
    have h2 : eval₂ (xj.comp C) ((Sum.elim (fun g : Gal F => τ g) fun i => xj (X i)) ∘ Sum.inr) Nk' = xj Nk' := by
      have h3 := IntegralPolynomialLipschitz.x_bind xj X Nk'
      simp only [bind₁_X_left, AlgHom.id_apply] at h3
      rw [h3]; rfl
    rw [h2] at hres
    rw [NormFunctor.mkT, hτ', hres]
    exact hx _ x u (by rw [SatakeSupportAnnihilation.map_integralUnitarySatake, hNk']) hlin hu

end PadicIntegerInclusion
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ChebotarevPlaceSelection

def primesUnderPlaces₂ {F : Fld} [NumberField F] (S : Finset (Pl F)) : Finset ℕ :=
  S.biUnion fun s => (Ideal.absNorm s.asIdeal).primeFactors

lemma prime_of_mem_primesUnderPlaces {F : Fld} [NumberField F] (S : Finset (Pl F)) : ∀ q ∈ primesUnderPlaces₂ S, q.Prime := by
  intro q hq
  simp only [primesUnderPlaces₂, Finset.mem_biUnion] at hq
  obtain ⟨s, -, hs⟩ := hq
  exact Nat.prime_of_mem_primeFactors hs

lemma not_mem_of {F : Fld} [NumberField F] {S : Finset (Pl F)} {P : Ideal Zb} [hP : P.IsMaximal]
    (hB : ∀ q ∈ primesUnderPlaces₂ S, (q : Zb) ∉ P) {w : Pl F} (hw : ∀ n : ℕ, (n : 𝓞 F) ∈ w.asIdeal → (n : Zb) ∈ P) :
    w ∉ S := by
  intro hs
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  have hm := hw _ (Ideal.absNorm_mem w.asIdeal)
  rw [← Nat.prod_factorization_pow_eq_self h0] at hm
  rw [Nat.cast_finsuppProd] at hm
  obtain ⟨q, hq, hq'⟩ := (hP.isPrime.prod_mem_iff).1 hm
  have hqP : (q : Zb) ∈ P := hP.isPrime.mem_of_pow_mem _ (by simpa using hq')
  refine hB q ?_ hqP
  simp only [primesUnderPlaces₂, Finset.mem_biUnion]
  exact ⟨w, hs, by simpa [Nat.support_factorization] using hq⟩


theorem chebotarev_exists_inv_frobenius_mem_coset {F E₀ : Fld} [NumberField F] [IsCMField F] (hb : UnitarySimilitudeShimura.Base F E₀) (S : Finset (Pl F)) (M : Fld)
    [FiniteDimensional ℚ M] (hFM : F ≤ M) (hM : ∀ x : G, ∀ h ∈ Gal M, x * h * x⁻¹ ∈ Gal M) {g : G} (hg : g ∈ Gal F) :
    ∃ (w : Pl F) (P : Ideal Zb) (φ : G) (hw : w ∉ S ∧ cP w ≠ w) (hw' : cP w ∉ S ∧ cP (cP w) ≠ cP w),
      UnitarySimilitudeShimura.SplitE E₀ w ∧ TameTaylorWilesSystems.Ov w P ∧ IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal M := by
  obtain ⟨P, hP, hB, hs, φ, hφ, hφg⟩ := UnitarySimilitudeShimura.E.chebotarev_degreeOne_split hb hg M hFM hM (primesUnderPlaces₂ S) (prime_of_mem_primesUnderPlaces S)
  have hne : cP (placeUnderMaximalIdeal₃ F P) ≠ placeUnderMaximalIdeal₃ F P := by
    intro e
    obtain ⟨x, hx, -, hx'⟩ := hs
    exact hx' (by rw [show AutomorphyLiftingStatement.conjPlace F (placeUnderMaximalIdeal₃ F P) = placeUnderMaximalIdeal₃ F P from e]; exact hx)
  have m1 : placeUnderMaximalIdeal₃ F P ∉ S := not_mem_of hB fun n hn => (nat_mem_under F P n).1 hn
  have m2 : cP (placeUnderMaximalIdeal₃ F P) ∉ S := not_mem_of hB fun n hn =>
    (nat_mem_under F P n).1 ((UnitarySimilitudeShimura.E.nat_mem_cPl _ n).1 hn)
  refine ⟨placeUnderMaximalIdeal₃ F P, P, φ, ⟨m1, hne⟩, ⟨m2, by rw [UnitaryLift.conjPlace_conjPlace₆]; exact hne.symm⟩, hs, ⟨hP, rfl⟩, hφ, hφg⟩

theorem frobAp : FrobAp := by
  intro F _ _ E₀ M S g hb hM hg
  obtain ⟨M', hM'fd, hle, hn⟩ := CharactersWithLocalConditions.exists_normal (F ⊔ M)
  obtain ⟨w, P, φ, hw, hw', hs, hOv, hφ, hφg⟩ :=
    chebotarev_exists_inv_frobenius_mem_coset hb S M' (le_sup_left.trans hle) hn (inv_mem hg)
  refine ⟨w, P, φ, hw.1, hw'.1, hw.2, hs, UnitarySimilitudeShimura.E.splitE_c hb.iq hs, hOv, hφ, ?_⟩
  have h1 : g * φ ∈ Gal M' := by simpa [mul_inv_rev] using inv_mem hφg
  have h2 : φ * g ∈ Gal M' := by simpa [mul_assoc] using hn g⁻¹ _ h1
  exact CharactersWithLocalConditions.Gal_anti (le_sup_right.trans hle) h2

end ChebotarevPlaceSelection
end WeightedShifting
end
end
section
namespace WeightedShifting

theorem galoisClosureOfFinitePoints_holds : ClosureOfFinitelyManyPoints := GaloisClosureCondition.galoisClosureOfFinitePoints_proof

theorem finOne_of (hC : ClosureOfFinitelyManyPoints) (hF : FrobAp) (hP : HeckePowerPolynomialStatement.FrobeniusPowerNormPolynomial) : FinOne := PadicIntegerInclusion.finOne hC hF hP

theorem frobAp_loc : FrobAp := ChebotarevPlaceSelection.frobAp

theorem finOne_of_powN (hP : HeckePowerPolynomialStatement.FrobeniusPowerNormPolynomial) : FinOne := finOne_of galoisClosureOfFinitePoints_holds frobAp_loc hP
end WeightedShifting
end
section
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace NullSequenceEvaluation

theorem mem_nullSequences_of_norm_le {p : ℕ} [Fact p.Prime] (U : Ultrafilter ℕ) (K : ℕ → ℕ)
    (hK : Filter.Tendsto K (U : Filter ℕ) Filter.atTop) (s : ℕ → Ol p)
    (hs : ∀ᶠ n in (U : Filter ℕ), ‖((s n : Ol p) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K n) : s ∈ ultrafilterNullSequences p U := by
  intro k
  filter_upwards [hs, hK.eventually (Filter.eventually_ge_atTop k)] with n h1 h2
  exact h1.trans (pow_le_pow_of_le_one (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ p) h2)

theorem eval_coord {H : Type} {p : ℕ} [Fact p.Prime] (t : ℕ → H → Ol p) (Q : MvPolynomial (ℕ → H) ℤ) (n : ℕ) :
    MvPolynomial.eval (fun γ : ℕ → H => (fun m => t m (γ m) : ℕ → Ol p)) (Q.map (Int.castRingHom (ℕ → Ol p))) n =
      MvPolynomial.eval (fun γ => t n (γ n)) (Q.map (Int.castRingHom (Ol p))) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map]
  have := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : ℕ => Ol p) n) (Int.castRingHom (ℕ → Ol p))
    (fun γ : ℕ → H => (fun m => t m (γ m) : ℕ → Ol p)) Q
  rw [Pi.evalRingHom_apply] at this
  rw [this]
  congr 1 <;> exact RingHom.ext_int _ _

theorem eval_hom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {σ : Type} (x : σ → R)
    (Q : MvPolynomial σ ℤ) :
    MvPolynomial.eval (fun i => φ (x i)) (Q.map (Int.castRingHom S)) =
      φ (MvPolynomial.eval x (Q.map (Int.castRingHom R))) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map, MvPolynomial.eval₂_comp_left]
  congr 1 <;> exact RingHom.ext_int _ _

end NullSequenceEvaluation

theorem seqRepH_of (hT : TaylorZ) (hU : UltraO) : SeqRepH := by
  intro p _ U H _ N t K hP hcof hK hid
  have := hP
  set A := (ℕ → Ol p) ⧸ ultrafilterNullIdeal p U
  have hA : CharZero A := by
    refine charZero_of_inj_zero fun n hn => ?_
    have h3 := (hU p U hcof).2.2 (n : ℤ)
    have e : (Ideal.Quotient.mk (ultrafilterNullIdeal p U) fun _ => ((n : ℤ) : Ol p)) = (n : A) := by
      simp only [Int.cast_natCast]
      rw [← map_natCast (Ideal.Quotient.mk (ultrafilterNullIdeal p U)) n]
      rfl
    have : (fun _ => ((n : ℤ) : Ol p)) ∈ ultrafilterNullIdeal p U := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, e]
      exact hn
    exact_mod_cast h3 this
  have hF : CharZero (FractionRing A) := charZero_of_injective_algebraMap (IsFractionRing.injective A _)
  have hC : CharZero (AlgebraicClosure (FractionRing A)) :=
    charZero_of_injective_algebraMap (algebraMap (FractionRing A) _).injective
  set φ : (ℕ → Ol p) →+* AlgebraicClosure (FractionRing A) :=
    ((algebraMap (FractionRing A) _).comp (algebraMap A (FractionRing A))).comp (Ideal.Quotient.mk _)
  obtain ⟨ρ, h1, h2⟩ := hT (AlgebraicClosure (FractionRing A)) (ℕ → H) N
    (fun γ => φ (fun n => t n (γ n))) fun Q hQ => by
      have hs := NullSequenceEvaluation.mem_nullSequences_of_norm_le U K hK
        (MvPolynomial.eval (fun γ : ℕ → H => (fun m => t m (γ m) : ℕ → Ol p)) (Q.map (Int.castRingHom (ℕ → Ol p))))
        ((hid Q hQ).mono fun n h => by rw [NullSequenceEvaluation.eval_coord]; exact h)
      refine (NullSequenceEvaluation.eval_hom φ (fun γ : ℕ → H => (fun m => t m (γ m) : ℕ → Ol p)) Q).trans ?_
      simp only [φ, RingHom.comp_apply]
      have hm : _ ∈ ultrafilterNullIdeal p U := Ideal.subset_span hs
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hm]
      simp
  exact ⟨ρ, h2, fun γ => h1 γ⟩

end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace FaceTraceLimitStatements
def FacePick : Prop := ∀ (m : ℕ) (U : Ultrafilter ℕ) (Q : ℕ → Finset ℕ → Prop),
  (∀ᶠ n in (U : Filter ℕ), ∃ σ : Finset ℕ, σ.Nonempty ∧ (∀ j ∈ σ, 0 < j ∧ j < m) ∧ Q n σ) →
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = m ∧ ∀ᶠ n in (U : Filter ℕ), ∃ σ' : Finset ℕ, Q n (insert a (σ'.image (a + ·)))
def FaceKill : Prop := ∀ (a b B : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (cg : ℕ) (j₀ : ℤ) (S : ℕ → Finset (Pl F)) (U : Ultrafilter ℕ) (E E' : Cf p) (hE : E ≤ E') (Kn k : ℕ → ℕ) (mm : ℕ → Pl F → ℕ)
  (A : ∀ n, (hyperspecialAwayLevel p (a + b) (S n)).Act (HeckeRingGLAwayS p (a + b) (S n))) (x : ∀ n, MvPolynomial (IxG (a + b) (S n)) (OE E) →+* FramedDeformation.Trc E' (Kn n)),
  FaceLevi → 0 < a → 0 < b → UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.IsLargeCMField F (2 * (a + b)) → (∀ n, ∀ w ∈ S n, cP w ≠ w ∧ cP w ∈ S n) → (∀ n, UnitaryTraceFormula.ovP F p ⊆ S n) →
  (∀ n, ∀ w ∈ UnitaryTraceFormula.ovP F p, k n * Module.finrank ℚ F ≤ mm n w) → (∀ n, ∀ v ∉ UnitaryTraceFormula.ovP F p, mm n (cP v) = mm n v) → (∀ n, IsSphG p (A n)) →
  Filter.Tendsto Kn (U : Filter ℕ) Filter.atTop →
  (∀ n o, x n (MvPolynomial.C o) = NormFunctor.mkT E' (Kn n) (NormFunctor.incO hE o)) →
  (∀ᶠ n in (U : Filter ℕ), ∃ σ' : Finset ℕ, ∃ q ≤ B,
    KillsContractedIdeal (m := a + b) (S := S n) (x n) (Module.annihilator (HeckeRingGLAwayS p (a + b) (S n))
      (HeckeCohomologyGL p (A n) (cong (a + b) (S n) (mm n) ⊓ AutomorphicCohomology.standardParabolic F (a + b) (insert a (σ'.image (a + ·)))) (k n) q))) →
  (∀ᶠ n in (U : Filter ℕ), ∀ bad : Finset ℕ, ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∉ bad ∧ MiddleDegreeVanishing.SplitsCompletelyIn F ℓ ∧ ∀ j : ℤ, j₀ - (a + b : ℕ) ≤ j → j ≤ j₀ + 2 * (a + b : ℕ) + 1 →
    ∃ g : MvPolynomial (IxG (a + b) (S n)) (OE E), g.map (integersInclusion E) = siegelSatake p (a + b) (S n) j (gen p (2 * (a + b)) (S n) ℓ) ∧
      ∃ o : OE E', Ideal.Quotient.mk _ o = x n g ∧ ‖(p : Ql p)‖ ^ cg ≤ ‖(o : Ql p)‖) →
  ∃ (K' : ℕ → ℕ) (hK : ∀ n, K' n ≤ Kn n) (J₁ J₂ : ℕ → ℤ → Type) (_ : ∀ n j, Fintype (J₁ n j)) (_ : ∀ n j, Fintype (J₂ n j))
    (X₁ : ∀ n j, J₁ n j → GPt p ι E₀ (2 * a) (S n)) (X₂ : ∀ n j, J₂ n j → GPt p ι E₀ (2 * b) (S n)),
    Filter.Tendsto K' (U : Filter ℕ) Filter.atTop ∧
    ∀ᶠ n in (U : Filter ℕ), KillP (SpV E₀) ((truncationReduction₂ E' (hK n)).comp (x n)) (bdI j₀ (k n) (X₁ n) (X₂ n))
def TrLim : Prop := ∀ (a b : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (c : ℕ) (j₀ : ℤ) (S : ℕ → Finset (Pl F)) (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (E E' : Cf p) (hE : E ≤ E')
  (Kn K' k : ℕ → ℕ) (hK : ∀ n, K' n ≤ Kn n) (x : ∀ n, MvPolynomial (IxG (a + b) (S n)) (OE E) →+* FramedDeformation.Trc E' (Kn n))
  (J₁ J₂ : ℕ → ℤ → Type) (_ : ∀ n j, Fintype (J₁ n j)) (_ : ∀ n j, Fintype (J₂ n j))
  (X₁ : ∀ n j, J₁ n j → GPt p ι E₀ (2 * a) (S n)) (X₂ : ∀ n j, J₂ n j → GPt p ι E₀ (2 * b) (S n))
  (ρ : (ℕ → G) → Matrix (Fin (a + b)) (Fin (a + b)) (Ql p)),
  FrobAp → CycEx → LosUniformVanishing → LeviLim → 0 < a → 0 < b → UnitarySimilitudeShimura.Base F E₀ → IsLargePrimeExponent F p c ((2 * (a + b)) ^ 2) → FiniteDimensional ℚ_[p] E →
  (∀ n, ∀ w ∈ S n, cP w ≠ w ∧ cP w ∈ S n) → (∀ n, UnitaryTraceFormula.ovP F p ⊆ S n) → (U : Filter ℕ) ≤ Filter.cofinite →
  Filter.Tendsto Kn (U : Filter ℕ) Filter.atTop → Filter.Tendsto K' (U : Filter ℕ) Filter.atTop →
  (∀ n o, x n (MvPolynomial.C o) = NormFunctor.mkT E' (Kn n) (NormFunctor.incO hE o)) →
  (∀ᶠ n in (U : Filter ℕ), KillP (SpV E₀) ((truncationReduction₂ E' (hK n)).comp (x n)) (bdI j₀ (k n) (X₁ n) (X₂ n))) →
  (∀ γ γ' : ℕ → G, (∀ n, γ n ∈ Gal F) → (∀ n, γ' n ∈ Gal F) → ρ (γ * γ') = ρ γ * ρ γ') →
  Submodule.span (Ql p) (ρ '' {γ | ∀ n, γ n ∈ Gal F}) = ⊤ →
  (∀ K : ℕ, ∃ (ρn : ℕ → G → Matrix (Fin (a + b)) (Fin (a + b)) (Ol p)) (M : ℕ → Fld), (∀ n, FiniteDimensional ℚ (M n)) ∧
    (∀ᶠ n in (U : Filter ℕ), ∀ g ∈ Gal F, ∀ g' ∈ Gal F, g⁻¹ * g' ∈ Gal (M n) →
      ∀ i i', ‖(((ρn n g i i' : Ol p) : Ql p) - ((ρn n g' i i' : Ol p) : Ql p))‖ ≤ ‖(p : Ql p)‖ ^ K) ∧
    ∀ γ : ℕ → G, (∀ n, γ n ∈ Gal F) → ∀ᶠ n in (U : Filter ℕ), ∀ i i',
      ‖((ρn n (γ n) i i' : Ol p) : Ql p) - ρ γ i i'‖ ≤ ‖(p : Ql p)‖ ^ K) →
  (∀ (w : ℕ → Pl F) (hw : ∀ n, w n ∈ ComparisonPlaces₃ p c E₀ (S n)) (P : ℕ → Ideal Zb) (φ : ℕ → G), (∀ n, TameTaylorWilesSystems.Ov (w n) (P n) ∧ IsFrob F (P n) (φ n)) →
    ∀ (i : Fin (a + b + 1)), 0 < (i : ℕ) → ∀ K : ℕ, ∀ᶠ n in (U : Filter ℕ), ∃ o : OE E',
      Ideal.Quotient.mk _ o = x n (MvPolynomial.X (⟨w n, (hw n).1, (hw n).2.1⟩, i, true)) ∧
      ‖((Ideal.absNorm (w n).asIdeal : ℕ) : Ql p) ^ ((i : ℕ) * ((i : ℕ) - 1) / 2) * (o : Ql p) -
        (-1) ^ (i : ℕ) * (ρ fun n => (φ n)⁻¹).charpoly.coeff (a + b - i)‖ ≤ ‖(p : Ql p)‖ ^ K) →
  ∃ (Γ' : Subgroup (ℕ → Gal F)) (a' b' : ℕ) (A₁ : ↥Γ' →* Matrix (Fin a') (Fin a') (UltraproductAlgebraicClosure p U))
    (A₂ : ↥Γ' →* Matrix (Fin b') (Fin b') (UltraproductAlgebraicClosure p U)) (ψ : ↥Γ' →* (UltraproductAlgebraicClosure p U)ˣ) (ι' : Ql p →+* UltraproductAlgebraicClosure p U),
    a' ≤ a ∧ b' ≤ b ∧ AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep A₁ ∧ AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep A₂ ∧ (∀ e : ℕ, 0 < e → e ≤ (2 * (a + b)) ^ 2 → ψ ^ e ≠ 1) ∧
    (∀ γ : ↥Γ', ψ γ ≠ 1 → (A₁ γ).trace + (A₂ γ).trace = ι' (ρ fun n => (((γ : ℕ → Gal F) n : Gal F) : G)).trace) ∧
    ∀ γ : ℕ → Gal F, ∃ γ' ∈ Γ', (ρ fun n => ((γ' n : Gal F) : G)) = ρ fun n => ((γ n : Gal F) : G)
def FinAlg : Prop := ∀ (K Γ : Type) [Field K] [IsAlgClosed K] [CharZero K] [Group Γ] (m a' b' : ℕ) (ψ : Γ →* Kˣ)
  (A₁ : Γ →* Matrix (Fin a') (Fin a') K) (A₂ : Γ →* Matrix (Fin b') (Fin b') K) (R : Γ →* Matrix (Fin m) (Fin m) K),
  TraceEqOfEqOffCharacterKernel → a' + b' ≤ m → a' ^ 2 + b' ^ 2 < m ^ 2 → (∀ e : ℕ, 0 < e → e ≤ (2 * m) ^ 2 → ψ ^ e ≠ 1) → AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep A₁ → AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep A₂ →
  Submodule.span K (Set.range R) = ⊤ → (∀ g, ψ g ≠ 1 → (A₁ g).trace + (A₂ g).trace = (R g).trace) → False
end FaceTraceLimitStatements
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SemisimpleSumStatements
open scoped Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
def LimW : Prop := ∀ (a b : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (c : ℕ) (j₀ : ℤ) (S : ℕ → Finset (Pl F)) (U : Ultrafilter ℕ) (E E' : Cf p) (hE : E ≤ E') (Kn : ℕ → ℕ)
  (x : ∀ n, MvPolynomial (IxG (a + b) (S n)) (OE E) →+* FramedDeformation.Trc E' (Kn n)) (J₁ J₂ : ℕ → ℤ → Type) (_ : ∀ n j, Fintype (J₁ n j))
  (_ : ∀ n j, Fintype (J₂ n j)) (X₁ : ∀ n j, J₁ n j → GPt p ι E₀ (2 * a) (S n)) (X₂ : ∀ n j, J₂ n j → GPt p ι E₀ (2 * b) (S n))
  (ρ : (ℕ → G) → Matrix (Fin (a + b)) (Fin (a + b)) (Ql p)),
  0 < a → 0 < b → UnitarySimilitudeShimura.Base F E₀ → (∀ n, ∀ w ∈ S n, cP w ≠ w ∧ cP w ∈ S n) → (∀ n, UnitaryTraceFormula.ovP F p ⊆ S n) →
  (U : Filter ℕ) ≤ Filter.cofinite → Filter.Tendsto Kn (U : Filter ℕ) Filter.atTop →
  (∀ n o, x n (MvPolynomial.C o) = NormFunctor.mkT E' (Kn n) (NormFunctor.incO hE o)) → (∀ n j i, UnrOff (S n) (X₁ n j i).r) →
  (∀ n j i, UnrOff (S n) (X₂ n j i).r) →
  (∀ γ γ' : ℕ → G, (∀ n, γ n ∈ Gal F) → (∀ n, γ' n ∈ Gal F) → ρ (γ * γ') = ρ γ * ρ γ') →
  Submodule.span (Ql p) (ρ '' {γ | ∀ n, γ n ∈ Gal F}) = ⊤ →
  (∀ K : ℕ, ∃ (ρn : ℕ → G → Matrix (Fin (a + b)) (Fin (a + b)) (Ol p)) (M : ℕ → Fld), (∀ n, FiniteDimensional ℚ (M n)) ∧
    (∀ᶠ n in (U : Filter ℕ), ∀ g ∈ Gal F, ∀ g' ∈ Gal F, g⁻¹ * g' ∈ Gal (M n) →
      ∀ i i', ‖(((ρn n g i i' : Ol p) : Ql p) - ((ρn n g' i i' : Ol p) : Ql p))‖ ≤ ‖(p : Ql p)‖ ^ K) ∧
    ∀ γ : ℕ → G, (∀ n, γ n ∈ Gal F) → ∀ᶠ n in (U : Filter ℕ), ∀ i i',
      ‖((ρn n (γ n) i i' : Ol p) : Ql p) - ρ γ i i'‖ ≤ ‖(p : Ql p)‖ ^ K) →
  (∀ j, j₀ ≤ j → j ≤ j₀ + 2 * ((a + b : ℕ) : ℤ) + 1 → ∀ᶠ n in (U : Filter ℕ),
    KillsContractedIdeal (m := a + b) (S := S n) (x n) ((((galoisPointVanishingIdeal p ι (X₁ n j)).map (siegelSatake p a (S n) j)).map (rename Sum.inl) ⊔
      ((galoisPointVanishingIdeal p ι (X₂ n j)).map (siegelSatake p b (S n) j)).map (rename Sum.inr)).comap (parabolicSatake p a b (S n)))) →
  (∀ (w : ℕ → Pl F) (hw : ∀ n, w n ∈ ComparisonPlaces₃ p c E₀ (S n)) (P : ℕ → Ideal Zb) (φ : ℕ → G), (∀ n, TameTaylorWilesSystems.Ov (w n) (P n) ∧ IsFrob F (P n) (φ n)) →
    ∀ k : ℕ, ∀ᶠ n in (U : Filter ℕ), ∃ o : OE E',
      Ideal.Quotient.mk _ o = x n (MvPolynomial.X (⟨w n, (hw n).1, (hw n).2.1⟩, ⟨1 % (a + b + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩, true)) ∧
      ‖(o : Ql p) - (ρ fun n => (φ n)⁻¹).trace‖ ≤ ‖(p : Ql p)‖ ^ k) →
  ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharZero L) (ι' : Ql p →+* L) (a₁ a₂ : ℕ)
    (A₁ : ↥(Subgroup.pi Set.univ fun _ : ℕ => Gal F) →* Matrix (Fin a₁) (Fin a₁) L) (A₂ : ↥(Subgroup.pi Set.univ fun _ : ℕ => Gal F) →* Matrix (Fin a₂) (Fin a₂) L)
    (D' : ↥(Subgroup.pi Set.univ fun _ : ℕ => Gal F) →* Matrix (Fin (a + b)) (Fin (a + b)) L) (ψ : ↥(Subgroup.pi Set.univ fun _ : ℕ => Gal F) →* Lˣ),
    0 < a₁ ∧ 0 < a₂ ∧ AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep A₁ ∧ AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep A₂ ∧ AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep D' ∧
    (∀ e : ℕ, 0 < e → e ≤ (a₁ + a₂ + (a + b)) ^ 2 → ψ ^ e ≠ 1) ∧
    (∀ g, ψ g ≠ 1 → (A₁ g).trace + (A₂ g).trace = (D' g).trace) ∧
    ∀ g, (D' g).trace = ι' (ρ (g : ℕ → G)).trace
def DirectSumSemisimple₂ : Prop := ∀ (L H : Type) [Field L] [Group H] (a₁ a₂ n : ℕ) (A₁ : H →* Matrix (Fin a₁) (Fin a₁) L)
  (A₂ : H →* Matrix (Fin a₂) (Fin a₂) L), a₁ + a₂ = n → AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep A₁ → AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep A₂ →
  ∃ (D : H →* Matrix (Fin n) (Fin n) L) (I : Matrix (Fin n) (Fin a₁) L) (Pm : Matrix (Fin a₁) (Fin n) L),
    AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep D ∧ (∀ g, (D g).trace = (A₁ g).trace + (A₂ g).trace) ∧ Pm * I = 1 ∧ ∀ g, D g * I = I * A₁ g
end SemisimpleSumStatements
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SemisimpleDirectSumProof
open AutomorphicRepresentationsGL.GaloisRepresentationBasics WeilDeligneTheory
open scoped Matrix

theorem directSumSemisimple_holds : WeightedShifting.SemisimpleSumStatements.DirectSumSemisimple₂ := by
  intro L H _ _ a b n A B h sA sB
  subst h
  let e : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
  let O : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) L := 1
  let I₁ : Matrix (Fin (a + b)) (Fin a) L := O.submatrix e.symm Sum.inl
  let R₁ : Matrix (Fin a) (Fin (a + b)) L := O.submatrix Sum.inl e.symm
  let I₂ : Matrix (Fin (a + b)) (Fin b) L := O.submatrix e.symm Sum.inr
  let R₂ : Matrix (Fin b) (Fin (a + b)) L := O.submatrix Sum.inr e.symm
  have h11 : R₁ * I₁ = 1 := by
    simp only [R₁, I₁, O, Matrix.submatrix_mul_equiv, Matrix.mul_one]
    exact Matrix.submatrix_one _ Sum.inl_injective
  have h22 : R₂ * I₂ = 1 := by
    simp only [R₂, I₂, O, Matrix.submatrix_mul_equiv, Matrix.mul_one]
    exact Matrix.submatrix_one _ Sum.inr_injective
  have h12 : R₁ * I₂ = 0 := by
    simp only [R₁, I₂, O, Matrix.submatrix_mul_equiv, Matrix.mul_one]
    ext i j; simp
  have h21 : R₂ * I₁ = 0 := by
    simp only [R₂, I₁, O, Matrix.submatrix_mul_equiv, Matrix.mul_one]
    ext i j; simp
  have hs : I₁ * R₁ + I₂ * R₂ = 1 := by
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [I₁, R₁, I₂, R₂, O, Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply]
  have k11 : ∀ X : Matrix (Fin a) (Fin (a + b)) L, R₁ * (I₁ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h11, Matrix.one_mul]
  have k22 : ∀ X : Matrix (Fin b) (Fin (a + b)) L, R₂ * (I₂ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h22, Matrix.one_mul]
  have k12 : ∀ X : Matrix (Fin b) (Fin (a + b)) L, R₁ * (I₂ * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, h12, Matrix.zero_mul]
  have k21 : ∀ X : Matrix (Fin a) (Fin (a + b)) L, R₂ * (I₁ * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, h21, Matrix.zero_mul]
  let D : H →* Matrix (Fin (a + b)) (Fin (a + b)) L :=
    { toFun := fun g => I₁ * A g * R₁ + I₂ * B g * R₂
      map_one' := by simp only [map_one, Matrix.mul_one, hs]
      map_mul' := fun g g' => by
        simp only [map_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, k11, k12, k21, k22,
          Matrix.mul_zero, add_zero, zero_add] }
  have hA : ∀ g, D g * I₁ = I₁ * A g := fun g => by
    show (I₁ * A g * R₁ + I₂ * B g * R₂) * I₁ = _
    simp only [Matrix.add_mul, Matrix.mul_assoc, h11, h21, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hB : ∀ g, D g * I₂ = I₂ * B g := fun g => by
    show (I₁ * A g * R₁ + I₂ * B g * R₂) * I₂ = _
    simp only [Matrix.add_mul, Matrix.mul_assoc, h22, h12, Matrix.mul_one, Matrix.mul_zero, zero_add]
  refine ⟨D, I₁, R₁, WeightedShifting.SemisimpleSplitting.semisimple_of_splitting D A B I₁ R₁ I₂ R₂ hs hA hB sA sB, fun g => ?_, h11, hA⟩
  show (I₁ * A g * R₁ + I₂ * B g * R₂).trace = _
  rw [Matrix.trace_add, Matrix.trace_mul_comm (I₁ * A g), Matrix.trace_mul_comm (I₂ * B g), ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, h11, h22, Matrix.one_mul, Matrix.one_mul]
end SemisimpleDirectSumProof
end WeightedShifting
end
end
