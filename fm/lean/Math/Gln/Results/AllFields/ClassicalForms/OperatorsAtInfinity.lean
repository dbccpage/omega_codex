import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.ClassicalForms.CongruenceSubgroups

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix Complex MeasureTheory Topology
open scoped Classical

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Slicing
open RamanujanSelberg (G Pl Ad lie uni blockScalarDiagonal Blk InfAt)
open AutomorphicRepresentation (InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion SmFin UnitaryMatrices height rt AtInf)
open FlathDecomposition (realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsUnitary IsSmooth)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

structure IsOperatorAtInfinity (T : (G F n → ℂ) → G F n → ℂ) : Prop where
  left (φ x) : T (fun g => φ (x * g)) = fun g => T φ (x * g)
  part (φ y) : T (up (slice φ y)) = up (slice (T φ) y)
  smooth (φ) : IsSmooth φ → IsSmooth (T φ)
  add (φ ψ) : IsSmooth φ → IsSmooth ψ → T (φ + ψ) = T φ + T ψ
  smul (c : ℂ) (φ) : IsSmooth φ → T (c • φ) = c • T φ

theorem finite_of_relations {I V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {a : I → V} {b : I → W}
    (h : ∀ (s : Finset I) (c : I → ℂ), ∑ i ∈ s, c i • a i = 0 → ∑ i ∈ s, c i • b i = 0) (f : FiniteDimensional ℂ (Submodule.span ℂ (Set.range a))) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) := by
  rw [← Finsupp.range_linearCombination] at f ⊢
  have := (Finsupp.linearCombination ℂ a).quotKerEquivRange.symm.finiteDimensional
  rw [← Submodule.range_liftQ (LinearMap.ker (Finsupp.linearCombination ℂ a)) (Finsupp.linearCombination ℂ b) fun c hc => h c.support c hc]
  infer_instance

theorem finite_add {I V : Type} [AddCommGroup V] [Module ℂ V] {a b : I → V} (f : FiniteDimensional ℂ (Submodule.span ℂ (Set.range a)))
    (g : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b))) : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun i => a i + b i)) :=
  Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range a) ⊔ Submodule.span ℂ (Set.range b)) (Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨i, rfl⟩)))

theorem kFinite_iff (φ : G F n → ℂ) : KFinite φ ↔ FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun κ : UnitaryMatrices n (InfiniteAdeleSpace F) => rt (jArch κ.1) φ)) := by
  rw [KFinite, show {ψ | ∃ κ ∈ UnitaryMatrices n (InfiniteAdeleSpace F), ψ = rt (jArch κ) φ} = Set.range fun κ : UnitaryMatrices n (InfiniteAdeleSpace F) => rt (jArch κ.1) φ from
    Set.ext fun ψ => ⟨fun ⟨κ, h, e⟩ => ⟨⟨κ, h⟩, e.symm⟩, fun ⟨κ, e⟩ => ⟨κ.1, κ.2, e.symm⟩⟩]

theorem op_id : IsOperatorAtInfinity (F := F) (n := n) fun φ => φ := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ h => h, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem IsOperatorAtInfinity.comp {S T : (G F n → ℂ) → G F n → ℂ} (s : IsOperatorAtInfinity S) (t : IsOperatorAtInfinity T) : IsOperatorAtInfinity fun φ => S (T φ) where
  left φ x := by rw [t.left, s.left]
  part φ y := by rw [t.part, s.part]
  smooth φ h := s.smooth _ (t.smooth _ h)
  add φ ψ h h' := by rw [t.add _ _ h h', s.add _ _ (t.smooth _ h) (t.smooth _ h')]
  smul c φ h := by rw [t.smul _ _ h, s.smul _ _ (t.smooth _ h)]

theorem IsOperatorAtInfinity.iterate {T : (G F n → ℂ) → G F n → ℂ} (t : IsOperatorAtInfinity T) : ∀ m, IsOperatorAtInfinity T^[m]
  | 0 => op_id
  | m + 1 => (t.iterate m).comp t

variable (B : Basic F n)
include B

theorem smooth_zero : IsSmooth (0 : G F n → ℂ) := by
  obtain ⟨S, h, -⟩ := B.linear
  exact (h _).1 S.zero_mem
theorem smooth_add {φ ψ : G F n → ℂ} (a : IsSmooth φ) (b : IsSmooth ψ) : IsSmooth (φ + ψ) := by
  obtain ⟨S, h, -⟩ := B.linear
  exact (h _).1 (S.add_mem ((h _).2 a) ((h _).2 b))
theorem smooth_smul (c : ℂ) {φ : G F n → ℂ} (a : IsSmooth φ) : IsSmooth (c • φ) := by
  obtain ⟨S, h, -⟩ := B.linear
  exact (h _).1 (S.smul_mem c ((h _).2 a))
theorem smooth_left {φ : G F n → ℂ} (a : IsSmooth φ) (x) : IsSmooth fun g => φ (x * g) := by
  obtain ⟨S, h, h', -⟩ := B.linear
  exact (h _).1 (h' _ ((h _).2 a) x).2

theorem IsOperatorAtInfinity.zero {T : (G F n → ℂ) → G F n → ℂ} (t : IsOperatorAtInfinity T) : T 0 = 0 := by simpa using t.smul 0 0 (smooth_zero B)

theorem op_add {S T : (G F n → ℂ) → G F n → ℂ} (s : IsOperatorAtInfinity S) (t : IsOperatorAtInfinity T) : IsOperatorAtInfinity fun φ => S φ + T φ where
  left φ x := by rw [t.left, s.left]; rfl
  part φ y := by rw [t.part, s.part]; rfl
  smooth φ h := smooth_add B (s.smooth _ h) (t.smooth _ h)
  add φ ψ h h' := by rw [t.add _ _ h h', s.add _ _ h h', add_add_add_comm]
  smul c φ h := by rw [t.smul _ _ h, s.smul _ _ h, smul_add]

theorem op_smul (c : ℂ) {T : (G F n → ℂ) → G F n → ℂ} (t : IsOperatorAtInfinity T) : IsOperatorAtInfinity fun φ => c • T φ where
  left φ x := by rw [t.left]; rfl
  part φ y := by rw [t.part]; rfl
  smooth φ h := smooth_smul B c (t.smooth _ h)
  add φ ψ h h' := by rw [t.add _ _ h h', smul_add]
  smul c φ h := by rw [t.smul _ _ h, smul_comm]

theorem op_sum {I : Type} {T : I → (G F n → ℂ) → G F n → ℂ} (t : ∀ i, IsOperatorAtInfinity (T i)) (s : Finset I) : IsOperatorAtInfinity fun φ => ∑ i ∈ s, T i φ := by
  induction s using Finset.induction_on with
  | empty => simpa using op_smul B 0 op_id
  | insert i s h ih => simpa only [Finset.sum_insert h] using op_add B (t i) ih

theorem isOperatorAtInfinity_rightTranslation (h : GL (Fin n) (InfiniteAdeleSpace F)) : IsOperatorAtInfinity (rt (jArch h : G F n)) where
  left φ x := funext fun g => congrArg φ (mul_assoc ..).symm
  part φ y := funext fun g => congrArg φ (by rw [map_mul, infPart_jArch B, map_mul, mul_assoc, mul_assoc, (B.parts.2.1 h y).2.eq])
  smooth φ a := by
    obtain ⟨S, h, h', -⟩ := B.linear
    exact (h _).1 (h' _ ((h _).2 a) _).1
  add _ _ _ _ := rfl
  smul _ _ _ := rfl

omit B in
theorem atInf_mono {P Q R : ∀ (𝕜 : Type) [RCLike 𝕜], (GL (Fin n) 𝕜 →* G F n) → Prop} (p : AtInf P) (q : AtInf Q)
    (h : ∀ (𝕜 : Type) [RCLike 𝕜] j, P 𝕜 j → Q 𝕜 j → R 𝕜 j) : AtInf R :=
  fun w => ⟨fun e => h _ _ ((p w).1 e) ((q w).1 e), fun e c => h _ _ ((p w).2 e c) ((q w).2 e c)⟩

theorem op_lie : AtInf (F := F) (n := n) fun _ _ j => ∀ X, IsOperatorAtInfinity (lie j X) := by
  obtain ⟨S, h, -, -, l⟩ := B.linear
  refine atInf_mono B.place l fun 𝕜 _ j p l X => ?_
  obtain ⟨T, hT⟩ := l.1 X
  refine ⟨fun φ x => funext fun g => by simp only [lie, mul_assoc], fun φ y => p.2.2.1 φ y X, fun φ a => (p.2.2.2.2 φ a).2 X, fun φ ψ a b => ?_, fun c φ a => ?_⟩
  · exact (hT (⟨φ, (h _).2 a⟩ + ⟨ψ, (h _).2 b⟩)).symm.trans (by rw [map_add, Submodule.coe_add, hT, hT])
  · exact (hT (c • ⟨φ, (h _).2 a⟩)).symm.trans (by rw [map_smul, Submodule.coe_smul, hT])

section
variable {𝕜 : Type} [RCLike 𝕜] {j : GL (Fin n) 𝕜 →* G F n} (l : ∀ X, IsOperatorAtInfinity (lie j X))
include l

theorem op_laplacian : IsOperatorAtInfinity (laplacian j) := by
  convert op_smul B (-(1 / 2)) (op_sum B (fun a => op_sum B (fun b => op_add B ((l (single a b 1)).comp (l (single b a 1)))
    (op_smul B (-1) ((l (single a b RCLike.I)).comp (l (single b a RCLike.I))))) .univ) .univ) using 1
  funext φ g
  simp [laplacian, sub_eq_add_neg]

theorem op_capelli (u : ℂ) : IsOperatorAtInfinity (RamanujanSelberg.capelli j u) := by
  have step (a b : Fin n) (c : ℂ) : IsOperatorAtInfinity fun f x => RamanujanSelberg.elementaryLieDerivative j a b f x + if a = b then c * f x else 0 := by
    convert op_add B (op_smul B (Module.finrank ℝ 𝕜 : ℂ)⁻¹ (op_add B (l (single a b 1)) (op_smul B (-I) (l (single a b RCLike.I))))) (op_smul B (if a = b then c else 0) op_id) using 1
    funext φ g
    split_ifs <;> simp [RamanujanSelberg.elementaryLieDerivative, sub_eq_add_neg, div_eq_inv_mul, mul_add]
  have fold (σ : Equiv.Perm (Fin n)) (L : List (Fin n)) :
      IsOperatorAtInfinity fun φ => L.foldr (fun b f x => RamanujanSelberg.elementaryLieDerivative j (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) φ := by
    induction L with
    | nil => exact op_id
    | cons b L ih => exact (step _ _ _).comp ih
  convert op_sum B (fun σ => op_smul B ((Equiv.Perm.sign σ : ℤ) : ℂ) (fold σ (List.finRange n))) .univ using 1
  funext φ g
  simp only [RamanujanSelberg.capelli, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
end

theorem op_total : IsOperatorAtInfinity (total (F := F) (n := n)) :=
  op_add B (op_sum B (fun w => op_laplacian B ((B.named _ (op_lie B)).1 w)) _) (op_sum B (fun w => op_laplacian B ((B.named _ (op_lie B)).2 w)) _)

section
variable {φ ψ : G F n → ℂ} (h : ∀ T, IsOperatorAtInfinity T → T φ = 0 → T ψ = 0)
include h

theorem kFinite_of (a : KFinite φ) : KFinite ψ :=
  (kFinite_iff _).2 (finite_of_relations (fun s c => h _ (op_sum B (fun κ => op_smul B (c κ) (isOperatorAtInfinity_rightTranslation B κ.1)) s)) ((kFinite_iff _).1 a))

theorem laplaceFinite_of (a : LaplaceFinite φ) : LaplaceFinite ψ :=
  finite_of_relations (fun s c => h _ (op_sum B (fun m => op_smul B (c m) ((op_total B).iterate m)) s)) a

theorem eigen_of {T} (t : IsOperatorAtInfinity T) (c : ℂ) (e : T φ = c • φ) : T ψ = c • ψ := by
  have := h _ (op_add B t (op_smul B (-c) op_id)) (by simp [e])
  rwa [neg_smul, add_neg_eq_zero] at this

theorem shares_of (s : IsSmooth ψ) : Shares φ ψ where
  compact κ _ := eigen_of B h (isOperatorAtInfinity_rightTranslation B κ)
  centre _ := eigen_of B h (isOperatorAtInfinity_rightTranslation B _)
  place := atInf_mono (op_lie B) B.place fun _ _ _ l p => ⟨eigen_of B h (op_laplacian B l), fun _ a =>
    ⟨a.1, (p.2.2.2.2 ψ s).1, fun u => congrFun (eigen_of B h (op_capelli B l u) _ (funext (a.2.2 u)))⟩⟩
  all := eigen_of B h (op_total B)
end

end MainClauses.ArithmeticGeometry.Congruence.Slicing
