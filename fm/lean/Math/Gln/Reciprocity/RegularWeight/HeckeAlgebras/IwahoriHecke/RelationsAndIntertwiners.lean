import Mathlib
section

noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriHeckeStatements

structure DiscretelyValuedFieldData (K : Type) [Field K] where
  O : Subring K
  ϖ : Kˣ
  q : ℕ
  rep : Finset K
  ϖ_mem : (ϖ : K) ∈ O
  ϖ_inv : ((ϖ⁻¹ : Kˣ) : K) ∉ O
  val : ∀ x : K, x ≠ 0 → ∃ n : ℤ, ∃ u : Kˣ, (u : K) ∈ O ∧ ((u⁻¹ : Kˣ) : K) ∈ O ∧ x = ((ϖ ^ n : Kˣ) : K) * u
  rep_sub : ∀ r ∈ rep, r ∈ O
  rep_card : rep.card = q
  rep_uniq : ∀ x ∈ O, ∃! r, r ∈ rep ∧ (x - r) * ((ϖ⁻¹ : Kˣ) : K) ∈ O

section defs
variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ)
def diagonalUnitGL (d : Fin m → Kˣ) : GL (Fin m) K :=
  Units.map (Matrix.diagonalRingHom (Fin m) K).toMonoidHom (MulEquiv.piUnits.symm d)
def uniformizerCocharacter (j : ℕ) : GL (Fin m) K := diagonalUnitGL m fun i => if (i : ℕ) < j then L.ϖ else 1
def uniformizerTailDiagonal (b : ℕ) : GL (Fin m) K := diagonalUnitGL m fun i => if (i : ℕ) < b then 1 else L.ϖ
def permutationElementGL (σ : Equiv.Perm (Fin m)) : GL (Fin m) K :=
  ⟨σ⁻¹.permMatrix _, σ.permMatrix _, by rw [← Matrix.permMatrix_mul]; simp,
    by rw [← Matrix.permMatrix_mul]; simp⟩
def simpleReflectionGL (i : ℕ) : GL (Fin m) K :=
  if h : i + 1 < m then permutationElementGL m (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩) else 1
def hasIntegralEntries₂ (g : Matrix (Fin m) (Fin m) K) : Prop := ∀ a b, g a b ∈ L.O
def hasLowerEntriesInMaximalIdeal (g : Matrix (Fin m) (Fin m) K) : Prop := ∀ a b, b < a → g a b * ((L.ϖ⁻¹ : Kˣ) : K) ∈ L.O
theorem hasIntegralEntries_mul₂ {g h : Matrix (Fin m) (Fin m) K} (hg : hasIntegralEntries₂ L m g) (hh : hasIntegralEntries₂ L m h) : hasIntegralEntries₂ L m (g * h) :=
  fun a b => by
    rw [Matrix.mul_apply]
    exact Subring.sum_mem _ fun c _ => Subring.mul_mem _ (hg a c) (hh c b)
theorem hasLowerEntriesInMaximalIdeal_mul {g h : Matrix (Fin m) (Fin m) K} (hg : hasIntegralEntries₂ L m g) (hh : hasIntegralEntries₂ L m h) (lg : hasLowerEntriesInMaximalIdeal L m g)
    (lh : hasLowerEntriesInMaximalIdeal L m h) : hasLowerEntriesInMaximalIdeal L m (g * h) := fun a b hab => by
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Subring.sum_mem _ fun c _ => ?_
  by_cases hc : c < a
  · rw [mul_right_comm]; exact Subring.mul_mem _ (lg a c hc) (hh c b)
  · rw [mul_assoc]; exact Subring.mul_mem _ (hg a c) (lh c b (lt_of_lt_of_le hab (not_lt.mp hc)))
def integralGL₂ : Subgroup (GL (Fin m) K) where
  carrier := {g | hasIntegralEntries₂ L m (g : Matrix (Fin m) (Fin m) K) ∧ hasIntegralEntries₂ L m ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)}
  mul_mem' {g h} hg hh := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]; exact hasIntegralEntries_mul₂ L m hg.1 hh.1
    · rw [mul_inv_rev, Units.val_mul]; exact hasIntegralEntries_mul₂ L m hh.2 hg.2
  one_mem' := by
    refine ⟨fun a b => ?_, fun a b => ?_⟩ <;>
    · simp only [inv_one, Units.val_one, Matrix.one_apply]
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
  inv_mem' {g} hg := by simpa using And.symm hg
def iwahoriSubgroup : Subgroup (GL (Fin m) K) where
  carrier := {g | g ∈ integralGL₂ L m ∧ hasLowerEntriesInMaximalIdeal L m (g : Matrix (Fin m) (Fin m) K) ∧
    hasLowerEntriesInMaximalIdeal L m ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)}
  mul_mem' {g h} hg hh := by
    refine ⟨(integralGL₂ L m).mul_mem hg.1 hh.1, ?_, ?_⟩
    · rw [Units.val_mul]; exact hasLowerEntriesInMaximalIdeal_mul L m hg.1.1 hh.1.1 hg.2.1 hh.2.1
    · rw [mul_inv_rev, Units.val_mul]; exact hasLowerEntriesInMaximalIdeal_mul L m hh.1.2 hg.1.2 hh.2.2 hg.2.2
  one_mem' := by
    refine ⟨(integralGL₂ L m).one_mem, fun a b hab => ?_, fun a b hab => ?_⟩ <;>
    · simp only [inv_one, Units.val_one, Matrix.one_apply, (ne_of_lt hab).symm, if_false, zero_mul]
      exact Subring.zero_mem _
  inv_mem' {g} hg := by
    refine ⟨(integralGL₂ L m).inv_mem hg.1, ?_, ?_⟩
    · exact hg.2.2
    · rw [inv_inv]; exact hg.2.1
variable {L m}
variable {G : Type} [Group G] {A : Type} [CommRing A]
open Classical in
def doubleCosetIndicator₃ (H : Subgroup G) (g : G) : G → A := fun x => if ∃ a ∈ H, ∃ b ∈ H, x = a * g * b then 1 else 0
def cosetKernelConvolution₂ (H : Subgroup G) (f g : G → A) : G → A := fun x => ∑ᶠ y : G ⧸ H, f y.out * g (y.out⁻¹ * x)
def GoodK (H : Subgroup G) (f : G → A) : Prop := (∀ a ∈ H, ∀ b ∈ H, ∀ x, f (a * x * b) = f x) ∧
  ∃ S : Finset G, ∀ x, f x ≠ 0 → ∃ s ∈ S, ∃ a ∈ H, ∃ b ∈ H, x = a * s * b
structure HeckeRingModule (H : Subgroup G) (A : Type) [CommRing A] (M : Type) [AddCommGroup M] [Module A M] where
  rho : (G → A) → Module.End A M
  one : rho (doubleCosetIndicator₃ H 1) = 1
  add : ∀ f g, GoodK H f → GoodK H g → rho (f + g) = rho f + rho g
  smul : ∀ (c : A) f, GoodK H f → rho (c • f) = c • rho f
  mul : ∀ f g, GoodK H f → GoodK H g → rho (cosetKernelConvolution₂ H f g) = rho f * rho g
end defs

section ops
variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ} {A : Type} [CommRing A] {M : Type} [AddCommGroup M]
  [Module A M] (R : HeckeRingModule (iwahoriSubgroup L m) A M)
def iwahoriOperatorU₂ (j : ℕ) : Module.End A M := R.rho (doubleCosetIndicator₃ (iwahoriSubgroup L m) (uniformizerCocharacter L m j))
def simpleReflectionHeckeOperator (i : ℕ) : Module.End A M := R.rho (doubleCosetIndicator₃ (iwahoriSubgroup L m) (simpleReflectionGL m i))
def thM (j : ℕ) : Module.End A M := ((L.q : A) ^ j) • (iwahoriOperatorU₂ L R (j + 1) * Ring.inverse (iwahoriOperatorU₂ L R j))
def iwahoriHeckeIntertwiner (i : ℕ) : Module.End A M :=
  simpleReflectionHeckeOperator L R i * (1 - thM L R (i + 1) * Ring.inverse (thM L R i)) - ((L.q : A) - 1) • 1
def adjacentSwapIndex (i j : ℕ) : ℕ := if j = i then i + 1 else if j = i + 1 then i else j
end ops

def IwahoriHeckeKernelRelations : Prop := ∀ (K : Type) [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) (A : Type) [CommRing A],
  let H := iwahoriSubgroup L m
  (∀ f g : GL (Fin m) K → A, GoodK H f → GoodK H g → GoodK H (cosetKernelConvolution₂ H f g)) ∧
  (∀ j k, cosetKernelConvolution₂ H (doubleCosetIndicator₃ (A := A) H (uniformizerCocharacter L m j)) (doubleCosetIndicator₃ H (uniformizerCocharacter L m k)) = doubleCosetIndicator₃ H (uniformizerCocharacter L m j * uniformizerCocharacter L m k)) ∧
  (∃ V : GL (Fin m) K → A, GoodK H V ∧ cosetKernelConvolution₂ H (doubleCosetIndicator₃ H (uniformizerCocharacter L m 1)) V = ((L.q : A) ^ (m - 1)) • doubleCosetIndicator₃ H 1 ∧
    cosetKernelConvolution₂ H V (doubleCosetIndicator₃ H (uniformizerCocharacter L m 1)) = ((L.q : A) ^ (m - 1)) • doubleCosetIndicator₃ H 1) ∧
  ∀ i, i + 1 < m →
    cosetKernelConvolution₂ H (doubleCosetIndicator₃ (A := A) H (simpleReflectionGL m i)) (doubleCosetIndicator₃ H (simpleReflectionGL m i)) =
      ((L.q : A) - 1) • doubleCosetIndicator₃ H (simpleReflectionGL m i) + (L.q : A) • doubleCosetIndicator₃ H 1 ∧
    (∀ j, j ≠ i + 1 → cosetKernelConvolution₂ H (doubleCosetIndicator₃ (A := A) H (simpleReflectionGL m i)) (doubleCosetIndicator₃ H (uniformizerCocharacter L m j)) =
      cosetKernelConvolution₂ H (doubleCosetIndicator₃ H (uniformizerCocharacter L m j)) (doubleCosetIndicator₃ H (simpleReflectionGL m i))) ∧
    cosetKernelConvolution₂ H (doubleCosetIndicator₃ (A := A) H (uniformizerCocharacter L m (i + 1))) (cosetKernelConvolution₂ H (doubleCosetIndicator₃ H (simpleReflectionGL m i)) (doubleCosetIndicator₃ H (uniformizerCocharacter L m (i + 1)))) +
      cosetKernelConvolution₂ H (doubleCosetIndicator₃ H (uniformizerCocharacter L m (i + 1))) (doubleCosetIndicator₃ H (uniformizerCocharacter L m (i + 1))) =
    (L.q : A) • cosetKernelConvolution₂ H (doubleCosetIndicator₃ H (uniformizerCocharacter L m (i + 1))) (doubleCosetIndicator₃ H (uniformizerCocharacter L m (i + 1))) +
      (L.q : A) • cosetKernelConvolution₂ H (doubleCosetIndicator₃ H (uniformizerCocharacter L m i * uniformizerCocharacter L m (i + 2))) (doubleCosetIndicator₃ H (simpleReflectionGL m i))

def IwahoriHeckeIntegralQuasiInverse : Prop := ∀ (K : Type) [Field K] (L : DiscretelyValuedFieldData K) (m j : ℕ), j ≤ m →
  ∃ V : GL (Fin m) K → ℤ, GoodK (iwahoriSubgroup L m) V ∧ ∀ (A : Type) [CommRing A],
    cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) (uniformizerCocharacter L m j)) (fun g => (V g : A)) =
      ((L.q : A) ^ (j * (m - j))) • doubleCosetIndicator₃ (iwahoriSubgroup L m) 1 ∧
    cosetKernelConvolution₂ (iwahoriSubgroup L m) (fun g => (V g : A)) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) (uniformizerCocharacter L m j)) =
      ((L.q : A) ^ (j * (m - j))) • doubleCosetIndicator₃ (iwahoriSubgroup L m) 1

def IwahoriHeckeIntertwinerRelations : Prop := ∀ (K : Type) [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) (A : Type) [CommRing A] (M : Type)
  [AddCommGroup M] [Module A M] (R : HeckeRingModule (iwahoriSubgroup L m) A M), IsUnit (L.q : A) →
  (∀ j, IsUnit (iwahoriOperatorU₂ L R j)) ∧ (∀ j k, Commute (iwahoriOperatorU₂ L R j) (iwahoriOperatorU₂ L R k)) ∧ ∀ i, i + 1 < m →
    simpleReflectionHeckeOperator L R i * simpleReflectionHeckeOperator L R i = ((L.q : A) - 1) • simpleReflectionHeckeOperator L R i + (L.q : A) • 1 ∧
    (∀ j, j < m → iwahoriHeckeIntertwiner L R i * thM L R j = thM L R (adjacentSwapIndex i j) * iwahoriHeckeIntertwiner L R i) ∧
    iwahoriHeckeIntertwiner L R i * iwahoriHeckeIntertwiner L R i = ((L.q : A) • 1 - thM L R i * Ring.inverse (thM L R (i + 1))) *
      ((L.q : A) • 1 - thM L R (i + 1) * Ring.inverse (thM L R i))

def IwahoriHeckeSphericalGeneration : Prop := ∀ (K : Type) [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) (A : Type) [CommRing A] (M : Type)
  [AddCommGroup M] [Module A M] (R : HeckeRingModule (iwahoriSubgroup L m) A M), IsUnit (L.q : A) →
  IsUnit ((∏ i ∈ Finset.range m, ∑ k ∈ Finset.range (i + 1), L.q ^ k : ℕ) : A) →
  ∃ N : ℕ, ∀ x : M,
    ((((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2).toList.map fun p =>
      thM L R p.1 - (L.q : A) • thM L R p.2).prod ^ N) x ∈
    Submodule.span A {y | ∃ (f : GL (Fin m) K → A) (x' : M), GoodK (iwahoriSubgroup L m) f ∧
      y = R.rho f (R.rho (fun g => open Classical in if g ∈ integralGL₂ L m then 1 else 0) x')}

end IwahoriHeckeStatements
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false

namespace EichlerShimuraIwahori
namespace BernsteinRelationAlgebra

section
variable {R : Type} [Ring R] (q : ℕ) {T a b ai bi : R}

theorem cancelL (hb' : bi * b = 1) {x y : R} (h : b * x = b * y) : x = y := by
  rw [← one_mul x, ← hb', mul_assoc, h, ← mul_assoc, hb', one_mul]

theorem bernstein_relation_second (hb' : bi * b = 1) (hab : a * b = b * a) (hB : T * a = b * T + (q • a - a))
    (hs : T * (a * b) = (a * b) * T) : T * b = a * T - (q • a - a) := by
  refine cancelL hb' ?_
  have e : b * T = T * a - (q • a - a) := by rw [hB]; noncomm_ring
  calc b * (T * b) = (b * T) * b := by noncomm_ring
    _ = (T * a - (q • a - a)) * b := by rw [e]
    _ = T * (a * b) - (q • (a * b) - a * b) := by noncomm_ring
    _ = (a * b) * T - (q • (a * b) - a * b) := by rw [hs]
    _ = (b * a) * T - (q • (b * a) - b * a) := by rw [hab]
    _ = b * (a * T - (q • a - a)) := by noncomm_ring

theorem bernstein_relation_inv (ha : a * ai = 1) (hb : b * bi = 1) (hb' : bi * b = 1) (hB : T * a = b * T + (q • a - a)) :
    T * ai = bi * T - (q • bi - bi) := by
  refine cancelL hb' ?_
  calc b * (T * ai) = (b * T + (q • a - a)) * ai - (q • (a * ai) - a * ai) := by noncomm_ring
    _ = T * a * ai - (q • (1 : R) - 1) := by rw [← hB, ha]
    _ = T * (a * ai) - (q • (1 : R) - 1) := by noncomm_ring
    _ = (b * bi) * T - (q • (b * bi) - b * bi) := by rw [ha, hb]; noncomm_ring
    _ = b * (bi * T - (q • bi - bi)) := by noncomm_ring

theorem bernstein_relation_mul_inv (ha : a * ai = 1) (hb : b * bi = 1) (hb' : bi * b = 1) (hab : a * b = b * a)
    (hB : T * a = b * T + (q • a - a)) (hs : T * (a * b) = (a * b) * T) :
    T * (b * ai) = (a * bi) * T - (q • (a * bi) - a * bi + (q • (1 : R) - 1)) := by
  calc T * (b * ai) = (T * b) * ai := by noncomm_ring
    _ = (a * T - (q • a - a)) * ai := by rw [bernstein_relation_second q hb' hab hB hs]
    _ = a * (T * ai) - (q • (a * ai) - a * ai) := by noncomm_ring
    _ = a * (bi * T - (q • bi - bi)) - (q • (1 : R) - 1) := by rw [bernstein_relation_inv q ha hb hb' hB, ha]
    _ = (a * bi) * T - (q • (a * bi) - a * bi + (q • (1 : R) - 1)) := by noncomm_ring

end
end BernsteinRelationAlgebra
end EichlerShimuraIwahori

namespace EichlerShimuraIwahori
namespace BernsteinRelationAlgebra
section
variable {R : Type} [Ring R] (q : ℕ) {T a b ai bi : R}

theorem intertwiner_mul_fst (ha : a * ai = 1) (ha' : ai * a = 1) (hb : b * bi = 1) (hb' : bi * b = 1) (hab : a * b = b * a)
    (hB : T * a = b * T + (q • a - a)) (hs : T * (a * b) = (a * b) * T) :
    (T * (1 - b * ai) - (q • (1 : R) - 1)) * a = b * (T * (1 - b * ai) - (q • (1 : R) - 1)) := by
  have h1 : (T * (1 - b * ai) - (q • (1 : R) - 1)) * a = b * T - a * T + (q • a - a) := by
    calc (T * (1 - b * ai) - (q • (1 : R) - 1)) * a = T * a - (T * b) * (ai * a) - (q • a - a) := by noncomm_ring
      _ = (b * T + (q • a - a)) - (a * T - (q • a - a)) * 1 - (q • a - a) := by
        rw [hB, bernstein_relation_second q hb' hab hB hs, ha']
      _ = b * T - a * T + (q • a - a) := by noncomm_ring
  have h2 : b * (T * (1 - b * ai) - (q • (1 : R) - 1)) = b * T - a * T + (q • a - a) := by
    calc b * (T * (1 - b * ai) - (q • (1 : R) - 1)) = b * T - b * (T * b) * ai - (q • b - b) := by noncomm_ring
      _ = b * T - b * (a * T - (q • a - a)) * ai - (q • b - b) := by rw [bernstein_relation_second q hb' hab hB hs]
      _ = b * T - (b * a) * (T * ai) + q • (b * (a * ai)) - b * (a * ai) - (q • b - b) := by noncomm_ring
      _ = b * T - (a * b) * (bi * T - (q • bi - bi)) + q • (b * 1) - b * 1 - (q • b - b) := by
        rw [bernstein_relation_inv q ha hb hb' hB, ← hab, ha]
      _ = b * T - a * (b * bi) * T + q • (a * (b * bi)) - a * (b * bi) := by noncomm_ring
      _ = b * T - a * T + (q • a - a) := by rw [hb]; noncomm_ring
  rw [h1, h2]

theorem tauSq (ha : a * ai = 1) (hb : b * bi = 1) (hb' : bi * b = 1) (hab : a * b = b * a)
    (hXY : (a * bi) * (b * ai) = 1)
    (hT2 : T * T = q • T - T + q • (1 : R))
    (hB : T * a = b * T + (q • a - a)) (hs : T * (a * b) = (a * b) * T) :
    (T * (1 - b * ai) - (q • (1 : R) - 1)) * (T * (1 - b * ai) - (q • (1 : R) - 1)) =
      (q • (1 : R) - a * bi) * (q • (1 : R) - b * ai) := by
  have hY := bernstein_relation_mul_inv q ha hb hb' hab hB hs
  have hτT : (T * (1 - b * ai) - (q • (1 : R) - 1)) * T = q • T - T + q • (1 : R) - q • (a * bi) := by
    calc (T * (1 - b * ai) - (q • (1 : R) - 1)) * T = T * T - (T * (b * ai)) * T - (q • T - T) := by noncomm_ring
      _ = (q • T - T + q • (1 : R)) - ((a * bi) * T - (q • (a * bi) - a * bi + (q • (1 : R) - 1))) * T
          - (q • T - T) := by rw [hT2, hY]
      _ = q • (1 : R) - (a * bi) * (T * T) + q • ((a * bi) * T) - (a * bi) * T + q • T - T := by noncomm_ring
      _ = q • T - T + q • (1 : R) - q • (a * bi) := by
        rw [hT2]; simp only [mul_add, mul_sub, mul_smul_comm, mul_one]; abel
  calc (T * (1 - b * ai) - (q • (1 : R) - 1)) * (T * (1 - b * ai) - (q • (1 : R) - 1))
      = ((T * (1 - b * ai) - (q • (1 : R) - 1)) * T) * (1 - b * ai)
        - (q • (1 : R) - 1) * (T * (1 - b * ai) - (q • (1 : R) - 1)) := by
        simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc, smul_add, smul_sub, smul_neg, smul_smul]; abel
    _ = (q • T - T + q • (1 : R) - q • (a * bi)) * (1 - b * ai)
        - (q • (1 : R) - 1) * (T * (1 - b * ai) - (q • (1 : R) - 1)) := by rw [hτT]
    _ = (q * q) • (1 : R) - q • (a * bi) - q • (b * ai) + q • ((a * bi) * (b * ai)) - q • (1 : R) + 1 := by
        simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc, smul_add, smul_sub, smul_neg, smul_smul]; abel
    _ = (q • (1 : R) - a * bi) * (q • (1 : R) - b * ai) := by
        have hXY' : a * (bi * (b * ai)) = 1 := by rw [← mul_assoc]; exact hXY
        simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc, smul_add, smul_sub, smul_neg, smul_smul]; rw [hXY']; abel

end
end BernsteinRelationAlgebra
end EichlerShimuraIwahori

namespace EichlerShimuraIwahori
namespace BernsteinRelationAlgebra
section
variable {R : Type} [Ring R] (q : ℕ) {T a b ai bi : R}

theorem intertwiner_mul_snd (ha : a * ai = 1) (ha' : ai * a = 1) (hb : b * bi = 1) (hb' : bi * b = 1) (hab : a * b = b * a)
    (hB : T * a = b * T + (q • a - a)) (hs : T * (a * b) = (a * b) * T) :
    (T * (1 - b * ai) - (q • (1 : R) - 1)) * b = a * (T * (1 - b * ai) - (q • (1 : R) - 1)) := by
  set τ := T * (1 - b * ai) - (q • (1 : R) - 1) with hτ
  have hA : τ * a = b * τ := intertwiner_mul_fst q ha ha' hb hb' hab hB hs
  have hcs : τ * (a * b) = (a * b) * τ := by
    have e : (b * ai) * (a * b) = (a * b) * (b * ai) := by
      calc (b * ai) * (a * b) = b * (ai * a) * b := by noncomm_ring
        _ = b * b * (a * ai) := by rw [ha', ha, mul_one, mul_one]
        _ = b * (b * a) * ai := by noncomm_ring
        _ = b * (a * b) * ai := by rw [hab]
        _ = (b * a) * b * ai := by noncomm_ring
        _ = (a * b) * b * ai := by rw [hab]
        _ = (a * b) * (b * ai) := by noncomm_ring
    calc τ * (a * b) = T * (a * b) - T * ((b * ai) * (a * b)) - (q • (a * b) - a * b) := by
          rw [hτ]; noncomm_ring
      _ = T * (a * b) - (T * (a * b)) * (b * ai) - (q • (a * b) - a * b) := by rw [e]; noncomm_ring
      _ = (a * b) * T - ((a * b) * T) * (b * ai) - (q • (a * b) - a * b) := by rw [hs]
      _ = (a * b) * τ := by rw [hτ]; noncomm_ring
  have hai : τ * ai = bi * τ := by
    calc τ * ai = bi * (b * τ) * ai := by rw [← mul_assoc, hb', one_mul]
      _ = bi * (τ * a) * ai := by rw [hA]
      _ = bi * τ := by rw [mul_assoc, mul_assoc, ha, mul_one]
  calc τ * b = τ * (ai * (a * b)) := by rw [← mul_assoc ai a b, ha', one_mul]
    _ = bi * (τ * (a * b)) := by rw [← mul_assoc, hai, mul_assoc]
    _ = bi * ((b * a) * τ) := by rw [hcs, hab]
    _ = a * τ := by rw [← mul_assoc, ← mul_assoc, hb', one_mul]

end
end BernsteinRelationAlgebra
end EichlerShimuraIwahori
end
section
set_option linter.unusedSimpArgs false

namespace EichlerShimuraIwahori
namespace HeckeGeneratorUnits

section
variable {R : Type} [Ring R]

theorem natCen (n : ℕ) (x : R) : (n • (1 : R)) * x = x * (n • (1 : R)) := by
  rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

theorem unitOf {x y c : R} (hc : IsUnit c) (descentField1 : ∀ z, c * z = z * c) (h1 : x * y = c) (h2 : y * x = c) :
    IsUnit x := by
  obtain ⟨u, rfl⟩ := hc
  have hx : (↑u⁻¹ : R) * x = x * ↑u⁻¹ := by
    calc (↑u⁻¹ : R) * x = ↑u⁻¹ * (x * ↑u) * ↑u⁻¹ := by simp only [mul_assoc, Units.mul_inv, mul_one]
      _ = ↑u⁻¹ * (↑u * x) * ↑u⁻¹ := by rw [descentField1 x]
      _ = x * ↑u⁻¹ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨⟨x, y * ↑u⁻¹, by rw [← mul_assoc, h1, Units.mul_inv], ?_⟩, rfl⟩
  rw [mul_assoc, hx, ← mul_assoc, h2, Units.mul_inv]

theorem isUnit_of_isUnit_left_of_isUnit_mul {x y : R} (hx : IsUnit x) (h : IsUnit (x * y)) : IsUnit y := by
  obtain ⟨u, rfl⟩ := hx
  exact (Units.isUnit_units_mul u y).mp h

theorem isUnit_of_isUnit_right_of_isUnit_mul {x y : R} (hy : IsUnit y) (h : IsUnit (x * y)) : IsUnit x := by
  obtain ⟨u, rfl⟩ := hy
  exact (Units.isUnit_mul_units x u).mp h

theorem qUnitPow {q : ℕ} (hq : IsUnit (q • (1 : R))) (n : ℕ) : IsUnit (q ^ n • (1 : R)) := by
  have : q ^ n • (1 : R) = (q • (1 : R)) ^ n := by
    rw [smul_pow, one_pow]
  rw [this]; exact hq.pow n

theorem isUnit_of_hecke_quadratic_relation {q : ℕ} (hq : IsUnit (q • (1 : R))) {T : R} (hT2 : T * T = q • T - T + q • (1 : R)) : IsUnit T := by
  refine unitOf hq (natCen q) (y := T - q • (1 : R) + 1) ?_ ?_
  · simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; rw [hT2]; abel
  · simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; rw [hT2]; abel

theorem unitsU (q m : ℕ) (hq : IsUnit (q • (1 : R))) (U T : ℕ → R) (hU0 : U 0 = 1)
    (hUm : ∀ j, m ≤ j → U j = U m)
    (hU1 : ∃ V, U 1 * V = q ^ (m - 1) • (1 : R) ∧ V * U 1 = q ^ (m - 1) • (1 : R))
    (hT2 : ∀ i, i + 1 < m → T i * T i = q • T i - T i + q • (1 : R))
    (hD : ∀ i, i + 1 < m → U (i + 1) * T i * U (i + 1) + U (i + 1) * U (i + 1) =
      q • (U (i + 1) * U (i + 1)) + q • (U i * U (i + 2) * T i)) :
    ∀ j, IsUnit (U j) := by
  have hsmall : ∀ j, j ≤ m → IsUnit (U j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      match j, ih, hj with
      | 0, _, _ => rw [hU0]; exact isUnit_one
      | 1, _, _ =>
        obtain ⟨V, h1, h2⟩ := hU1
        exact unitOf (qUnitPow hq _) (natCen _) h1 h2
      | i + 2, ih, hj =>
        have hi : i + 1 < m := by omega
        have hu := ih (i + 1) (by omega) (by omega)
        have hP := ih i (by omega) (by omega)
        have hT := isUnit_of_hecke_quadratic_relation hq (hT2 i hi)
        have e : q • (U i * U (i + 2) * T i) = U (i + 1) * (T i - q • (1 : R) + 1) * U (i + 1) := by
          have e1 : q • (U i * U (i + 2) * T i) = U (i + 1) * T i * U (i + 1) + U (i + 1) * U (i + 1)
              - q • (U (i + 1) * U (i + 1)) := by rw [hD i hi]; abel
          rw [e1]; simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; abel
        have hT' : IsUnit (T i - q • (1 : R) + 1) := by
          refine unitOf hq (natCen q) (y := T i) ?_ ?_
          · simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; rw [hT2 i hi]; abel
          · simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; rw [hT2 i hi]; abel
        have h3 : IsUnit (q • (U i * U (i + 2) * T i)) := by
          rw [e]; exact (hu.mul hT').mul hu
        have h4 : IsUnit (U i * U (i + 2) * T i) := by
          rw [← one_mul (U i * U (i + 2) * T i), ← smul_mul_assoc] at h3
          exact isUnit_of_isUnit_left_of_isUnit_mul hq h3
        exact isUnit_of_isUnit_left_of_isUnit_mul hP (isUnit_of_isUnit_right_of_isUnit_mul hT h4)
  intro j
  by_cases hj : j ≤ m
  · exact hsmall j hj
  · rw [hUm j (by omega)]; exact hsmall m le_rfl

end
end HeckeGeneratorUnits
end EichlerShimuraIwahori
end
section
set_option linter.unusedSimpArgs false

namespace EichlerShimuraIwahori
namespace BernsteinThetaCommutation

section
variable {R : Type} [Ring R]

theorem commute_ringInverse_of_isUnit {x y : R} (hy : IsUnit y) (h : Commute x y) : Commute x (Ring.inverse y) := by
  obtain ⟨u, rfl⟩ := hy
  rw [Ring.inverse_unit]; exact h.units_inv_right

noncomputable def thR (q : ℕ) (U : ℕ → R) (j : ℕ) : R := q ^ j • (U (j + 1) * Ring.inverse (U j))
noncomputable def bernsteinIntertwiner (q : ℕ) (U T : ℕ → R) (i : ℕ) : R :=
  T i * (1 - thR q U (i + 1) * Ring.inverse (thR q U i)) - (q • (1 : R) - 1)

variable {q : ℕ} {U T : ℕ → R}

theorem commute_hecke_ringInverse (hUu : ∀ j, IsUnit (U j)) (hUc : ∀ j k, U j * U k = U k * U j) (j k : ℕ) :
    Commute (U j) (Ring.inverse (U k)) := commute_ringInverse_of_isUnit (hUu k) (hUc j k)

theorem commute_ringInverse_ringInverse_hecke (hUu : ∀ j, IsUnit (U j)) (hUc : ∀ j k, U j * U k = U k * U j) (j k : ℕ) :
    Commute (Ring.inverse (U j)) (Ring.inverse (U k)) :=
  commute_ringInverse_of_isUnit (hUu k) (commute_hecke_ringInverse hUu hUc k j).symm

theorem commute_bernsteinTheta (hUu : ∀ j, IsUnit (U j)) (hUc : ∀ j k, U j * U k = U k * U j) (j k : ℕ) :
    Commute (thR q U j) (thR q U k) := by
  unfold thR
  refine ((Commute.mul_left ?_ ?_).smul_left _).smul_right _
  · exact Commute.mul_right (hUc _ _) (commute_hecke_ringInverse hUu hUc _ _)
  · exact Commute.mul_right (commute_hecke_ringInverse hUu hUc _ _).symm (commute_ringInverse_ringInverse_hecke hUu hUc _ _)

theorem unitTh (hq : IsUnit (q • (1 : R))) (hUu : ∀ j, IsUnit (U j)) (j : ℕ) : IsUnit (thR q U j) := by
  unfold thR
  rw [← one_mul (U (j + 1) * _), ← smul_mul_assoc]
  obtain ⟨w, hw⟩ := hUu j
  refine (HeckeGeneratorUnits.qUnitPow hq j).mul ((hUu (j + 1)).mul ?_)
  rw [← hw, Ring.inverse_unit]; exact Units.isUnit _

theorem commute_bernsteinTheta_of_commute (hUu : ∀ j, IsUnit (U j)) {x : R} (j : ℕ) (h1 : Commute x (U j)) (h2 : Commute x (U (j + 1))) :
    Commute x (thR q U j) := by
  unfold thR
  exact (h2.mul_right (commute_ringInverse_of_isUnit (hUu j) h1)).smul_right _

end
end BernsteinThetaCommutation
end EichlerShimuraIwahori

namespace EichlerShimuraIwahori
namespace BernsteinThetaCommutation
section
variable {R : Type} [Ring R] {q : ℕ} {U T : ℕ → R}

theorem bernstein_relation_mul_theta (hUu : ∀ j, IsUnit (U j)) (hUc : ∀ j k, U j * U k = U k * U j) (i : ℕ)
    (hTU : ∀ j, j ≠ i + 1 → Commute (T i) (U j))
    (hD : U (i + 1) * T i * U (i + 1) + U (i + 1) * U (i + 1) =
      q • (U (i + 1) * U (i + 1)) + q • (U i * U (i + 2) * T i)) :
    T i * thR q U i = thR q U (i + 1) * T i + (q • thR q U i - thR q U i) := by
  have hui : Ring.inverse (U (i + 1)) * U (i + 1) = 1 := Ring.inverse_mul_cancel _ (hUu _)
  have hPi : U i * Ring.inverse (U i) = 1 := Ring.mul_inverse_cancel _ (hUu _)
  have hTu : T i * U (i + 1) = q • (Ring.inverse (U (i + 1)) * (U i * U (i + 2) * T i)) + (q • U (i + 1) - U (i + 1)) := by
    calc T i * U (i + 1) = (Ring.inverse (U (i + 1)) * U (i + 1)) * T i * U (i + 1)
          + (Ring.inverse (U (i + 1)) * U (i + 1)) * U (i + 1) - U (i + 1) := by rw [hui]; noncomm_ring
      _ = Ring.inverse (U (i + 1)) * (U (i + 1) * T i * U (i + 1) + U (i + 1) * U (i + 1)) - U (i + 1) := by
          noncomm_ring
      _ = Ring.inverse (U (i + 1)) * (q • (U (i + 1) * U (i + 1)) + q • (U i * U (i + 2) * T i)) - U (i + 1) := by
          rw [hD]
      _ = q • ((Ring.inverse (U (i + 1)) * U (i + 1)) * U (i + 1)) + q • (Ring.inverse (U (i + 1)) * (U i * U (i + 2) * T i))
          - U (i + 1) := by simp only [mul_add, mul_smul_comm, mul_assoc]
      _ = _ := by rw [hui, one_mul]; abel
  have hk : Ring.inverse (U (i + 1)) * (U i * U (i + 2) * T i) * Ring.inverse (U i) =
      U (i + 2) * Ring.inverse (U (i + 1)) * T i := by
    have c1 : T i * Ring.inverse (U i) = Ring.inverse (U i) * T i := (commute_ringInverse_of_isUnit (hUu i) (hTU i (by omega))).eq
    calc Ring.inverse (U (i + 1)) * (U i * U (i + 2) * T i) * Ring.inverse (U i)
        = Ring.inverse (U (i + 1)) * (U i * U (i + 2)) * (T i * Ring.inverse (U i)) := by noncomm_ring
      _ = Ring.inverse (U (i + 1)) * (U (i + 2) * U i) * (Ring.inverse (U i) * T i) := by rw [c1, hUc]
      _ = Ring.inverse (U (i + 1)) * U (i + 2) * (U i * Ring.inverse (U i)) * T i := by noncomm_ring
      _ = U (i + 2) * Ring.inverse (U (i + 1)) * T i := by
          rw [hPi, mul_one, (commute_hecke_ringInverse hUu hUc (i + 2) (i + 1)).eq]
  calc T i * thR q U i = q ^ i • ((T i * U (i + 1)) * Ring.inverse (U i)) := by
        unfold thR; rw [mul_smul_comm, mul_assoc]
    _ = q ^ i • ((q • (Ring.inverse (U (i + 1)) * (U i * U (i + 2) * T i)) + (q • U (i + 1) - U (i + 1)))
          * Ring.inverse (U i)) := by rw [hTu]
    _ = q ^ i • (q • (Ring.inverse (U (i + 1)) * (U i * U (i + 2) * T i) * Ring.inverse (U i))
          + (q • (U (i + 1) * Ring.inverse (U i)) - U (i + 1) * Ring.inverse (U i))) := by
        simp only [add_mul, sub_mul, smul_mul_assoc]
    _ = q ^ i • (q • (U (i + 2) * Ring.inverse (U (i + 1)) * T i)
          + (q • (U (i + 1) * Ring.inverse (U i)) - U (i + 1) * Ring.inverse (U i))) := by rw [hk]
    _ = thR q U (i + 1) * T i + (q • thR q U i - thR q U i) := by
        unfold thR
        rw [show i + 1 + 1 = i + 2 from rfl, smul_mul_assoc, smul_add, smul_sub, smul_smul, smul_smul, smul_smul,
          pow_succ]
        simp only [mul_comm q (q ^ i)]

theorem reflection_commute_bernsteinTheta_mul_succ (hUu : ∀ j, IsUnit (U j)) (hUc : ∀ j k, U j * U k = U k * U j) (i : ℕ)
    (hTU : ∀ j, j ≠ i + 1 → Commute (T i) (U j)) :
    T i * (thR q U i * thR q U (i + 1)) = (thR q U i * thR q U (i + 1)) * T i := by
  have e : thR q U i * thR q U (i + 1) = (q ^ i * q ^ (i + 1)) • (Ring.inverse (U i) * U (i + 2)) := by
    unfold thR
    rw [smul_mul_smul_comm, show i + 1 + 1 = i + 2 from rfl]
    congr 1
    have hu : U (i + 1) * Ring.inverse (U (i + 1)) = 1 := Ring.mul_inverse_cancel _ (hUu _)
    calc U (i + 1) * Ring.inverse (U i) * (U (i + 2) * Ring.inverse (U (i + 1)))
        = Ring.inverse (U i) * U (i + 1) * (U (i + 2) * Ring.inverse (U (i + 1))) := by
          rw [(commute_hecke_ringInverse hUu hUc (i + 1) i).eq]
      _ = Ring.inverse (U i) * (U (i + 1) * U (i + 2)) * Ring.inverse (U (i + 1)) := by noncomm_ring
      _ = Ring.inverse (U i) * U (i + 2) * (U (i + 1) * Ring.inverse (U (i + 1))) := by rw [hUc]; noncomm_ring
      _ = Ring.inverse (U i) * U (i + 2) := by rw [hu, mul_one]
  rw [e]
  exact (((commute_ringInverse_of_isUnit (hUu i) (hTU i (by omega))).mul_right (hTU (i + 2) (by omega))).smul_right _).eq

end
end BernsteinThetaCommutation
end EichlerShimuraIwahori

namespace EichlerShimuraIwahori
namespace BernsteinThetaCommutation
section
variable {R : Type} [Ring R] {q : ℕ} {U T : ℕ → R}

theorem tauRing (hq : IsUnit (q • (1 : R))) (hUu : ∀ j, IsUnit (U j)) (hUc : ∀ j k, U j * U k = U k * U j) (i : ℕ)
    (hT2 : T i * T i = q • T i - T i + q • (1 : R))
    (hTU : ∀ j, j ≠ i + 1 → Commute (T i) (U j))
    (hD : U (i + 1) * T i * U (i + 1) + U (i + 1) * U (i + 1) =
      q • (U (i + 1) * U (i + 1)) + q • (U i * U (i + 2) * T i)) :
    (∀ j, bernsteinIntertwiner q U T i * thR q U j = thR q U (IwahoriHeckeStatements.adjacentSwapIndex i j) * bernsteinIntertwiner q U T i) ∧
    bernsteinIntertwiner q U T i * bernsteinIntertwiner q U T i = (q • (1 : R) - thR q U i * Ring.inverse (thR q U (i + 1))) *
      (q • (1 : R) - thR q U (i + 1) * Ring.inverse (thR q U i)) := by
  have ua := unitTh hq hUu i (q := q)
  have ub := unitTh hq hUu (i + 1) (q := q)
  have ha := Ring.mul_inverse_cancel _ ua
  have ha' := Ring.inverse_mul_cancel _ ua
  have hb := Ring.mul_inverse_cancel _ ub
  have hb' := Ring.inverse_mul_cancel _ ub
  have hab := (commute_bernsteinTheta hUu hUc i (i + 1) (q := q)).eq
  have hB := bernstein_relation_mul_theta hUu hUc i hTU hD (q := q)
  have hs := reflection_commute_bernsteinTheta_mul_succ hUu hUc i hTU (q := q)
  refine ⟨fun j => ?_, ?_⟩
  · unfold bernsteinIntertwiner
    by_cases h1 : j = i
    · subst h1
      have : IwahoriHeckeStatements.adjacentSwapIndex j j = j + 1 := by simp [IwahoriHeckeStatements.adjacentSwapIndex]
      rw [this]; exact BernsteinRelationAlgebra.intertwiner_mul_fst q ha ha' hb hb' hab hB hs
    by_cases h2 : j = i + 1
    · subst h2
      have : IwahoriHeckeStatements.adjacentSwapIndex i (i + 1) = i := by simp [IwahoriHeckeStatements.adjacentSwapIndex]
      rw [this]; exact BernsteinRelationAlgebra.intertwiner_mul_snd q ha ha' hb hb' hab hB hs
    have : IwahoriHeckeStatements.adjacentSwapIndex i j = j := by simp [IwahoriHeckeStatements.adjacentSwapIndex, h1, h2]
    rw [this]
    have cT : Commute (T i) (thR q U j) :=
      commute_bernsteinTheta_of_commute hUu j (hTU j (by omega)) (hTU (j + 1) (by omega))
    have cb : Commute (thR q U (i + 1)) (thR q U j) := commute_bernsteinTheta hUu hUc _ _
    have ca : Commute (Ring.inverse (thR q U i)) (thR q U j) :=
      (commute_ringInverse_of_isUnit ua (commute_bernsteinTheta hUu hUc j i)).symm
    have cτ : Commute (T i * (1 - thR q U (i + 1) * Ring.inverse (thR q U i)) - (q • (1 : R) - 1)) (thR q U j) :=
      (cT.mul_left ((Commute.one_left _).sub_left (cb.mul_left ca))).sub_left
        (((Commute.one_left _).smul_left q).sub_left (Commute.one_left _))
    exact cτ.eq
  · unfold bernsteinIntertwiner
    have hXY : (thR q U i * Ring.inverse (thR q U (i + 1))) * (thR q U (i + 1) * Ring.inverse (thR q U i)) = 1 := by
      rw [mul_assoc, ← mul_assoc (Ring.inverse _), hb', one_mul, ha]
    exact BernsteinRelationAlgebra.tauSq q ha hb hb' hab hXY hT2 hB hs

end
end BernsteinThetaCommutation
end EichlerShimuraIwahori
end
section
set_option linter.unusedSimpArgs false

noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriKernelFiniteness
open IwahoriHeckeStatements

section kern
variable {G : Type} [Group G] {A : Type} [CommRing A] (H : Subgroup G)

theorem goodInd (g : G) : GoodK H (doubleCosetIndicator₃ (A := A) H g) := by
  classical
  refine ⟨fun a ha b hb x => ?_, {g}, fun x hx => ?_⟩
  · unfold doubleCosetIndicator₃
    congr 1
    apply propext
    constructor
    · rintro ⟨a', ha', b', hb', e⟩
      exact ⟨a⁻¹ * a', H.mul_mem (H.inv_mem ha) ha', b' * b⁻¹, H.mul_mem hb' (H.inv_mem hb), by
        rw [show x = a⁻¹ * (a * x * b) * b⁻¹ by group, e]; group⟩
    · rintro ⟨a', ha', b', hb', e⟩
      exact ⟨a * a', H.mul_mem ha ha', b' * b, H.mul_mem hb' hb, by rw [e]; group⟩
  · unfold doubleCosetIndicator₃ at hx
    split_ifs at hx with h
    · obtain ⟨a, ha, b, hb, e⟩ := h
      exact ⟨g, Finset.mem_singleton_self g, a, ha, b, hb, e⟩
    · exact absurd rfl hx

theorem goodAdd {f g : G → A} (hf : GoodK H f) (hg : GoodK H g) : GoodK H (f + g) := by
  classical
  obtain ⟨hf1, S, hS⟩ := hf
  obtain ⟨hg1, S', hS'⟩ := hg
  refine ⟨fun a ha b hb x => by simp [hf1 a ha b hb, hg1 a ha b hb], S ∪ S', fun x hx => ?_⟩
  by_cases h : f x = 0
  · have : g x ≠ 0 := by simpa [h] using hx
    obtain ⟨s, hs, r⟩ := hS' x this
    exact ⟨s, Finset.mem_union_right _ hs, r⟩
  · obtain ⟨s, hs, r⟩ := hS x h
    exact ⟨s, Finset.mem_union_left _ hs, r⟩

theorem goodSmul (c : A) {f : G → A} (hf : GoodK H f) : GoodK H (c • f) := by
  obtain ⟨hf1, S, hS⟩ := hf
  refine ⟨fun a ha b hb x => by simp [hf1 a ha b hb], S, fun x hx => hS x ?_⟩
  intro h; apply hx; simp [h]

end kern

section diag
variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ)

theorem diagonalUnitGL_mul (d e : Fin m → Kˣ) : diagonalUnitGL m (d * e) = diagonalUnitGL m d * diagonalUnitGL m e := by
  unfold diagonalUnitGL; rw [map_mul, map_mul]

theorem diagonalUnitGL_one : diagonalUnitGL m (1 : Fin m → Kˣ) = 1 := by
  unfold diagonalUnitGL; rw [map_one, map_one]

theorem lam_comm (j k : ℕ) : uniformizerCocharacter L m j * uniformizerCocharacter L m k = uniformizerCocharacter L m k * uniformizerCocharacter L m j := by
  unfold uniformizerCocharacter; rw [← diagonalUnitGL_mul, ← diagonalUnitGL_mul, mul_comm]

theorem lam_zero : uniformizerCocharacter L m 0 = 1 := by
  unfold uniformizerCocharacter
  rw [← diagonalUnitGL_one m]; congr 1

theorem lam_ge (j : ℕ) (h : m ≤ j) : uniformizerCocharacter L m j = uniformizerCocharacter L m m := by
  unfold uniformizerCocharacter; congr 1; funext i
  have h1 : (i : ℕ) < j := by omega
  have h2 : (i : ℕ) < m := i.2
  simp [h1, h2]

end diag
end IwahoriKernelFiniteness
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false

noncomputable section
namespace EichlerShimuraIwahori
namespace KernelConvolutionRepresentatives
open IwahoriHeckeStatements

variable {G : Type} [Group G] {A : Type} [CommRing A] (H : Subgroup G)

def IsLeftInvariantKernel (ψ : G → A) : Prop := ∀ k ∈ H, ∀ x, ψ (k * x) = ψ x

structure IsDoubleCosetRepresentatives₂ (g : G) {ι : Type} (r : ι → G) : Prop where
  mem : ∀ c, ∃ a ∈ H, ∃ b ∈ H, r c = a * g * b
  inj : ∀ c c', (r c)⁻¹ * r c' ∈ H → c = c'
  cov : ∀ a ∈ H, ∃ c, (r c)⁻¹ * (a * g) ∈ H

variable {H}

theorem ind_mem {g x : G} (h : ∃ a ∈ H, ∃ b ∈ H, x = a * g * b) : doubleCosetIndicator₃ (A := A) H g x = 1 := by
  classical
  unfold doubleCosetIndicator₃; rw [if_pos h]

theorem convolution_indK_eq_sum_representatives {g : G} {ι : Type} [Fintype ι] {r : ι → G} (hR : IsDoubleCosetRepresentatives₂ H g r) (ψ : G → A) (hψ : IsLeftInvariantKernel H ψ) (x : G) :
    cosetKernelConvolution₂ H (doubleCosetIndicator₃ H g) ψ x = ∑ c, ψ ((r c)⁻¹ * x) := by
  classical
  unfold cosetKernelConvolution₂
  have hinj : Function.Injective (fun c => ((r c : G) : G ⧸ H)) := fun c c' h => by
    apply hR.inj
    exact QuotientGroup.eq.mp h
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image (fun c => ((r c : G) : G ⧸ H)))]
  · rw [Finset.sum_image (fun c _ c' _ h => hinj h)]
    refine Finset.sum_congr rfl fun c _ => ?_
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H (r c)
    rw [hh]
    obtain ⟨a, ha, b, hb, e⟩ := hR.mem c
    rw [ind_mem ⟨a, ha, b * h, H.mul_mem hb h.2, by rw [e]; group⟩, one_mul, mul_inv_rev, mul_assoc,
      hψ _ (H.inv_mem h.2)]
  · intro y hy
    rw [Function.mem_support] at hy
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    have h1 : doubleCosetIndicator₃ (A := A) H g y.out ≠ 0 := fun h0 => hy (by rw [h0, zero_mul])
    unfold doubleCosetIndicator₃ at h1
    split_ifs at h1 with hm
    · obtain ⟨a, ha, b, hb, e⟩ := hm
      obtain ⟨c, hc⟩ := hR.cov a ha
      refine ⟨c, ?_⟩
      rw [← QuotientGroup.out_eq' y, QuotientGroup.eq]
      rw [e]
      have : (r c)⁻¹ * (a * g * b) = ((r c)⁻¹ * (a * g)) * b := by group
      rw [this]; exact H.mul_mem hc hb
    · exact absurd rfl h1

theorem cosetRepresentatives_mul {x y : G} {ι κ : Type} {r : ι → G} {r' : κ → G} (hx : IsDoubleCosetRepresentatives₂ H x r) (hy : IsDoubleCosetRepresentatives₂ H y r')
    (hmem : ∀ c c', ∃ a ∈ H, ∃ b ∈ H, r c * r' c' = a * (x * y) * b)
    (hinj : ∀ c c' d d', (r c * r' c')⁻¹ * (r d * r' d') ∈ H → c = d ∧ c' = d') :
    IsDoubleCosetRepresentatives₂ H (x * y) (fun p : ι × κ => r p.1 * r' p.2) where
  mem p := hmem p.1 p.2
  inj p p' h := by
    obtain ⟨h1, h2⟩ := hinj _ _ _ _ h
    exact Prod.ext h1 h2
  cov a ha := by
    obtain ⟨c, hc⟩ := hx.cov a ha
    obtain ⟨c', hc'⟩ := hy.cov _ hc
    refine ⟨(c, c'), ?_⟩
    have : (r c * r' c')⁻¹ * (a * (x * y)) = (r' c')⁻¹ * ((r c)⁻¹ * (a * x) * y) := by group
    rw [this]; exact hc'

theorem lInv_doubleCoset_kernel (g : G) : IsLeftInvariantKernel H (doubleCosetIndicator₃ (A := A) H g) := fun k hk x => by
  have := (IwahoriKernelFiniteness.goodInd (A := A) H g).1 k hk 1 H.one_mem x
  rwa [mul_one] at this

end KernelConvolutionRepresentatives
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false

noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriSubgroupMembership
open IwahoriHeckeStatements

variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ}

def ϖO : L.O := ⟨L.ϖ, L.ϖ_mem⟩

theorem memJ (x : L.O) : x ∈ Ideal.span {ϖO L} ↔ (x : K) * ((L.ϖ⁻¹ : Kˣ) : K) ∈ L.O := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    have : ((a * ϖO L : L.O) : K) * ((L.ϖ⁻¹ : Kˣ) : K) = a := by
      simp only [Subring.coe_mul, ϖO]
      rw [mul_assoc, Units.mul_inv, mul_one]
    rw [this]; exact a.2
  · intro h
    refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
    simp only [Subring.coe_mul, ϖO]
    rw [mul_assoc, Units.inv_mul, mul_one]

theorem mem_iwahoriSubgroup₂ (g : GL (Fin m) K) : g ∈ iwahoriSubgroup L m ↔
    (hasIntegralEntries₂ L m (g : Matrix (Fin m) (Fin m) K) ∧ hasIntegralEntries₂ L m ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) ∧
    hasLowerEntriesInMaximalIdeal L m (g : Matrix (Fin m) (Fin m) K) ∧ hasLowerEntriesInMaximalIdeal L m ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := Iff.rfl

theorem det_ne (g : GL (Fin m) K) : (g : Matrix (Fin m) (Fin m) K).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det g.val_inv
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

theorem mem_iwahoriSubgroup_of_det_inv_mem (g : GL (Fin m) K) (h1 : hasIntegralEntries₂ L m (g : Matrix (Fin m) (Fin m) K)) (h2 : hasLowerEntriesInMaximalIdeal L m (g : Matrix (Fin m) (Fin m) K))
    (h3 : ((g : Matrix (Fin m) (Fin m) K).det)⁻¹ ∈ L.O) : g ∈ iwahoriSubgroup L m := by
  classical
  set M : Matrix (Fin m) (Fin m) L.O := fun a b => ⟨(g : Matrix (Fin m) (Fin m) K) a b, h1 a b⟩ with hM
  have hMg : M.map L.O.subtype = (g : Matrix (Fin m) (Fin m) K) := by ext a b; rfl
  have hdet : ((M.det : L.O) : K) = (g : Matrix (Fin m) (Fin m) K).det := by
    rw [← hMg, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  have hu : IsUnit M.det := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, h3⟩, Subtype.ext ?_⟩
    simp only [Subring.coe_mul, Subring.coe_one]
    rw [hdet, mul_inv_cancel₀ (det_ne g)]
  have hinv : ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = (M⁻¹).map L.O.subtype := by
    have e : (g : Matrix (Fin m) (Fin m) K) * (M⁻¹).map L.O.subtype = 1 := by
      rw [← hMg, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hu, Matrix.map_one _ (map_zero _) (map_one _)]
    calc ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
        = ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * ((g : Matrix (Fin m) (Fin m) K) * (M⁻¹).map L.O.subtype) := by
          rw [e, mul_one]
      _ = (M⁻¹).map L.O.subtype := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hint : hasIntegralEntries₂ L m ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := fun a b => by
    rw [hinv]; exact ((M⁻¹) a b).2
  refine ⟨⟨h1, hint⟩, h2, fun a b hab => ?_⟩
  rw [hinv]
  show (((M⁻¹) a b : L.O) : K) * _ ∈ L.O
  rw [← memJ]
  set π := Ideal.Quotient.mk (Ideal.span {ϖO L})
  set P := M.map π with hP
  have hPt : P.BlockTriangular id := fun i j hij => by
    show π (M i j) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, memJ]
    exact h2 i j hij
  have hPu : IsUnit P.det := by
    rw [hP, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hu.map π
  let _ := Matrix.invertibleOfIsUnitDet P hPu
  have hPi := Matrix.blockTriangular_inv_of_blockTriangular hPt
  have eP : P⁻¹ = (M⁻¹).map π := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hP, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hu, Matrix.map_one _ (map_zero _) (map_one _)]
  have := hPi hab
  rw [eP] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mp this

end IwahoriSubgroupMembership
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false

noncomputable section
namespace EichlerShimuraIwahori
namespace ResidueClassRepresentatives
open IwahoriHeckeStatements

variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K)

def PiD (x : K) : Prop := x * ((L.ϖ⁻¹ : Kˣ) : K) ∈ L.O

variable {L}
theorem uniformizer_dvd_zero : PiD L 0 := by simp [PiD, Subring.zero_mem]
theorem uniformizer_dvd_add {x y : K} (hx : PiD L x) (hy : PiD L y) : PiD L (x + y) := by
  unfold PiD at *; rw [add_mul]; exact Subring.add_mem _ hx hy
theorem uniformizer_dvd_neg {x : K} (hx : PiD L x) : PiD L (-x) := by
  unfold PiD at *; rw [neg_mul]; exact Subring.neg_mem _ hx
theorem uniformizer_dvd_sub {x y : K} (hx : PiD L x) (hy : PiD L y) : PiD L (x - y) := by
  rw [sub_eq_add_neg]; exact uniformizer_dvd_add hx (uniformizer_dvd_neg hy)
theorem uniformizer_dvd_mul_left {a x : K} (ha : a ∈ L.O) (hx : PiD L x) : PiD L (a * x) := by
  unfold PiD at *; rw [mul_assoc]; exact Subring.mul_mem _ ha hx
theorem uniformizer_dvd_mul_right {a x : K} (ha : a ∈ L.O) (hx : PiD L x) : PiD L (x * a) := by
  rw [mul_comm]; exact uniformizer_dvd_mul_left ha hx
theorem uniformizer_dvd_sum {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ c ∈ s, PiD L (f c)) : PiD L (∑ c ∈ s, f c) := by
  unfold PiD at *; rw [Finset.sum_mul]; exact Subring.sum_mem _ h
theorem mem_integers_of_uniformizer_dvd {x : K} (hx : PiD L x) : x ∈ L.O := by
  have : x = (x * ((L.ϖ⁻¹ : Kˣ) : K)) * (L.ϖ : K) := by rw [mul_assoc, Units.inv_mul, mul_one]
  rw [this]; exact Subring.mul_mem _ hx L.ϖ_mem
theorem uniformizer_dvd_self : PiD L (L.ϖ : K) := by
  unfold PiD; rw [Units.mul_inv]; exact Subring.one_mem _
theorem uniformizer_dvd_uniformizer_mul {x : K} (hx : x ∈ L.O) : PiD L ((L.ϖ : K) * x) := by
  unfold PiD; rw [mul_comm, ← mul_assoc, Units.inv_mul, one_mul]; exact hx

def rOf (x : K) : K := open Classical in if h : x ∈ L.O then Classical.choose (L.rep_uniq x h).exists else 0
theorem rOf_mem (x : K) (hx : x ∈ L.O) : rOf (L := L) x ∈ L.rep ∧ PiD L (x - rOf (L := L) x) := by
  unfold rOf; rw [dif_pos hx]; exact Classical.choose_spec (L.rep_uniq x hx).exists
theorem rep_eq {r r' : K} (hr : r ∈ L.rep) (hr' : r' ∈ L.rep) (h : PiD L (r - r')) : r = r' := by
  have hO : r ∈ L.O := L.rep_sub r hr
  obtain ⟨_, _, hu⟩ := L.rep_uniq r hO
  have e1 := hu r ⟨hr, by simp [PiD, Subring.zero_mem]⟩
  have e2 := hu r' ⟨hr', h⟩
  rw [e1, e2]

end ResidueClassRepresentatives
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false

noncomputable section
namespace EichlerShimuraIwahori
namespace DiagonalConjugationEntries
open IwahoriHeckeStatements ResidueClassRepresentatives

variable {K : Type} [Field K] {m : ℕ}

def upperRightBlock₄ (j : ℕ) (X : Fin m → Fin m → K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun a b => if (a : ℕ) < j ∧ j ≤ (b : ℕ) then X a b else 0

theorem upperRightBlock_mul₂ (j : ℕ) (X Y : Fin m → Fin m → K) : upperRightBlock₄ j X * upperRightBlock₄ j Y = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h : (c : ℕ) < j
  · have : ¬ ((a : ℕ) < j ∧ j ≤ (c : ℕ)) := fun h' => by omega
    simp [upperRightBlock₄, this]
  · have : ¬ ((c : ℕ) < j ∧ j ≤ (b : ℕ)) := fun h' => h h'.1
    simp [upperRightBlock₄, this]

theorem upperRightBlock_add₃ (j : ℕ) (X Y : Fin m → Fin m → K) : upperRightBlock₄ j (X + Y) = upperRightBlock₄ j X + upperRightBlock₄ j Y := by
  ext a b; simp only [upperRightBlock₄, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp

theorem upperRightBlock_neg₂ (j : ℕ) (X : Fin m → Fin m → K) : upperRightBlock₄ j (-X) = -upperRightBlock₄ j X := by
  ext a b; simp only [upperRightBlock₄, Matrix.of_apply, Matrix.neg_apply, Pi.neg_apply]; split_ifs <;> simp

def upG (j : ℕ) (X : Fin m → Fin m → K) : GL (Fin m) K :=
  ⟨1 + upperRightBlock₄ j X, 1 - upperRightBlock₄ j X, by rw [mul_sub, add_mul, add_mul, upperRightBlock_mul₂]; simp,
    by rw [sub_mul, mul_add, mul_add, upperRightBlock_mul₂]; simp⟩

theorem blockUnipotent_val (j : ℕ) (X : Fin m → Fin m → K) : ((upG j X : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 + upperRightBlock₄ j X := rfl

theorem blockUnipotent_mul (j : ℕ) (X Y : Fin m → Fin m → K) : upG j X * upG j Y = upG j (X + Y) := by
  refine Units.ext ?_
  rw [Units.val_mul, blockUnipotent_val, blockUnipotent_val, blockUnipotent_val, upperRightBlock_add₃, add_mul, mul_add, mul_add, upperRightBlock_mul₂]; simp; abel

theorem blockUnipotent_zero (j : ℕ) : upG j (0 : Fin m → Fin m → K) = 1 := by
  refine Units.ext ?_
  rw [blockUnipotent_val, Units.val_one]
  have : upperRightBlock₄ j (0 : Fin m → Fin m → K) = 0 := by ext a b; simp [upperRightBlock₄]
  rw [this, add_zero]

theorem blockUnipotent_inv (j : ℕ) (X : Fin m → Fin m → K) : (upG j X)⁻¹ = upG j (-X) := by
  rw [inv_eq_of_mul_eq_one_right]; rw [blockUnipotent_mul, add_neg_cancel, blockUnipotent_zero]

theorem blockUnipotent_inv_val (j : ℕ) (X : Fin m → Fin m → K) :
    (((upG j X)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 - upperRightBlock₄ j X := rfl

def eX (i : ℕ) (c : K) : Fin m → Fin m → K := fun a b => if (a : ℕ) = i ∧ (b : ℕ) = i + 1 then c else 0
def simpleRootUnipotent (i : ℕ) (c : K) : GL (Fin m) K := upG (i + 1) (eX i c)

theorem upperRightBlock_simpleRoot_apply (i : ℕ) (c : K) (a b : Fin m) : upperRightBlock₄ (i + 1) (eX i c) a b = if (a : ℕ) = i ∧ (b : ℕ) = i + 1 then c else 0 := by
  simp only [upperRightBlock₄, eX, Matrix.of_apply]; split_ifs <;> first | rfl | omega

theorem simpleRootUnipotent_mul (i : ℕ) (c c' : K) : simpleRootUnipotent (m := m) i c * simpleRootUnipotent i c' = simpleRootUnipotent i (c + c') := by
  unfold simpleRootUnipotent; rw [blockUnipotent_mul]; congr 1; funext a b; simp only [eX, Pi.add_apply]; split_ifs <;> simp

theorem simpleRootUnipotent_inv (i : ℕ) (c : K) : (simpleRootUnipotent (m := m) i c)⁻¹ = simpleRootUnipotent i (-c) := by
  unfold simpleRootUnipotent; rw [blockUnipotent_inv]; congr 1; funext a b; simp only [eX, Pi.neg_apply]; split_ifs <;> simp

theorem permMatrixGL_mul_apply (σ : Equiv.Perm (Fin m)) (g : Matrix (Fin m) (Fin m) K) (a b : Fin m) :
    (((permutationElementGL m σ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * g) a b = g (σ⁻¹ a) b := by
  show (σ⁻¹.permMatrix K * g) a b = _
  unfold Equiv.Perm.permMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul]; rfl

theorem mul_permMatrix_apply (σ : Equiv.Perm (Fin m)) (g : Matrix (Fin m) (Fin m) K) (a b : Fin m) :
    (g * ((permutationElementGL m σ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) a b = g a (σ b) := by
  show (g * σ⁻¹.permMatrix K) a b = _
  unfold Equiv.Perm.permMatrix
  rw [PEquiv.mul_toMatrix_toPEquiv]; rfl

theorem permMatrixGL_inv (σ : Equiv.Perm (Fin m)) : (permutationElementGL (K := K) m σ)⁻¹ = permutationElementGL m σ⁻¹ := by
  refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
  show σ⁻¹.permMatrix K * σ⁻¹⁻¹.permMatrix K = 1
  rw [← Matrix.permMatrix_mul]; simp

theorem diagonalUnitGL_val (d : Fin m → Kˣ) :
    ((diagonalUnitGL m d : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = Matrix.diagonal fun a => (d a : K) := rfl

theorem diagonalUnitGL_inv (d : Fin m → Kˣ) : (diagonalUnitGL m d)⁻¹ = diagonalUnitGL m d⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← IwahoriKernelFiniteness.diagonalUnitGL_mul, mul_inv_cancel, IwahoriKernelFiniteness.diagonalUnitGL_one]

theorem diag_conj_val (d : Fin m → Kˣ) (g : Matrix (Fin m) (Fin m) K) (a b : Fin m) :
    (((diagonalUnitGL m d⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * g * ((diagonalUnitGL m d : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) a b =
      ((d a)⁻¹ : Kˣ) * g a b * d b := by
  rw [diagonalUnitGL_val, diagonalUnitGL_val, Matrix.mul_diagonal, Matrix.diagonal_mul]; rfl

end DiagonalConjugationEntries
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false

noncomputable section
namespace EichlerShimuraIwahori
namespace ElementaryUnipotentIwahori
open IwahoriHeckeStatements ResidueClassRepresentatives DiagonalConjugationEntries

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ}

theorem det_mem {g : Matrix (Fin m) (Fin m) K} (hg : hasIntegralEntries₂ L m g) : g.det ∈ L.O := by
  classical
  set M : Matrix (Fin m) (Fin m) L.O := fun a b => ⟨g a b, hg a b⟩
  have hMg : M.map L.O.subtype = g := by ext a b; rfl
  rw [← hMg, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact (M.det).2

theorem mem_iwahoriSubgroup_of_inv_integral (g : GL (Fin m) K) (h1 : hasIntegralEntries₂ L m (g : Matrix (Fin m) (Fin m) K))
    (h1' : hasIntegralEntries₂ L m ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) (h2 : hasLowerEntriesInMaximalIdeal L m (g : Matrix (Fin m) (Fin m) K)) :
    g ∈ iwahoriSubgroup L m := by
  refine IwahoriSubgroupMembership.mem_iwahoriSubgroup_of_det_inv_mem L g h1 h2 ?_
  have e : (g : Matrix (Fin m) (Fin m) K).det * ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  rw [← eq_inv_of_mul_eq_one_right e]; exact det_mem h1'

theorem one_int : hasIntegralEntries₂ L m (1 : Matrix (Fin m) (Fin m) K) := fun a b => by
  rw [Matrix.one_apply]; split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

theorem mem_int {g : GL (Fin m) K} (hg : g ∈ iwahoriSubgroup L m) : hasIntegralEntries₂ L m (g : Matrix (Fin m) (Fin m) K) := hg.1.1
theorem mem_int' {g : GL (Fin m) K} (hg : g ∈ iwahoriSubgroup L m) :
    hasIntegralEntries₂ L m ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := hg.1.2
theorem mem_low {g : GL (Fin m) K} (hg : g ∈ iwahoriSubgroup L m) : hasLowerEntriesInMaximalIdeal L m (g : Matrix (Fin m) (Fin m) K) := hg.2.1
theorem mem_low' {g : GL (Fin m) K} (hg : g ∈ iwahoriSubgroup L m) :
    hasLowerEntriesInMaximalIdeal L m ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := hg.2.2

theorem cut_int (j : ℕ) {X : Fin m → Fin m → K} (hX : ∀ a b, X a b ∈ L.O) : hasIntegralEntries₂ L m (upperRightBlock₄ j X) := fun a b => by
  simp only [upperRightBlock₄, Matrix.of_apply]; split_ifs
  · exact hX a b
  · exact Subring.zero_mem _

theorem cut_low (j : ℕ) (X : Fin m → Fin m → K) (a b : Fin m) (h : b < a) : upperRightBlock₄ j X a b = 0 := by
  simp only [upperRightBlock₄, Matrix.of_apply]
  have : ¬ ((a : ℕ) < j ∧ j ≤ (b : ℕ)) := fun h' => by
    have := Fin.lt_def.mp h; omega
  rw [if_neg this]

theorem blockUnipotent_mem_iwahoriSubgroup (j : ℕ) {X : Fin m → Fin m → K} (hX : ∀ a b, X a b ∈ L.O) : upG j X ∈ iwahoriSubgroup L m := by
  have hX' : ∀ a b, (-X) a b ∈ L.O := fun a b => Subring.neg_mem _ (hX a b)
  refine ⟨⟨fun a b => ?_, fun a b => ?_⟩, fun a b h => ?_, fun a b h => ?_⟩
  · rw [blockUnipotent_val, Matrix.add_apply]; exact Subring.add_mem _ (one_int a b) (cut_int j hX a b)
  · rw [blockUnipotent_inv_val, Matrix.sub_apply]; exact Subring.sub_mem _ (one_int a b) (cut_int j hX a b)
  · rw [blockUnipotent_val, Matrix.add_apply, cut_low j X a b h, Matrix.one_apply_ne (ne_of_gt h)]; simp [Subring.zero_mem]
  · rw [blockUnipotent_inv_val, Matrix.sub_apply, cut_low j X a b h, Matrix.one_apply_ne (ne_of_gt h)]; simp [Subring.zero_mem]

theorem simpleRootUnipotent_mem (i : ℕ) {c : K} (hc : c ∈ L.O) : simpleRootUnipotent (m := m) i c ∈ iwahoriSubgroup L m :=
  blockUnipotent_mem_iwahoriSubgroup (i + 1) fun a b => by
    simp only [eX]; split_ifs
    · exact hc
    · exact Subring.zero_mem _

theorem simpleRootUnipotent_mul_apply (i : ℕ) (hi : i + 1 < m) (c : K) (g : Matrix (Fin m) (Fin m) K) (a b : Fin m) :
    (((simpleRootUnipotent i c : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * g) a b =
      g a b + if (a : ℕ) = i then c * g ⟨i + 1, hi⟩ b else 0 := by
  unfold simpleRootUnipotent
  rw [blockUnipotent_val, add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  rw [Finset.sum_eq_single ⟨i + 1, hi⟩]
  · rw [upperRightBlock_simpleRoot_apply]; simp only [and_true]; split_ifs <;> simp
  · intro r _ hr
    rw [upperRightBlock_simpleRoot_apply]
    have : ¬ ((a : ℕ) = i ∧ (r : ℕ) = i + 1) := fun h => hr (Fin.ext h.2)
    rw [if_neg this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end ElementaryUnipotentIwahori
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false

noncomputable section
namespace EichlerShimuraIwahori
namespace SimpleReflectionDoubleCoset
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m)

def iF : Fin m := ⟨i, by omega⟩
def succIndex : Fin m := ⟨i + 1, hi⟩
def sig : Equiv.Perm (Fin m) := Equiv.swap (iF hi) (succIndex hi)

include hi in
theorem simpleReflectionGL_eq : simpleReflectionGL (K := K) m i = permutationElementGL m (sig hi) := by unfold simpleReflectionGL; rw [dif_pos hi]; rfl

include hi in
theorem s_inv : (simpleReflectionGL (K := K) m i)⁻¹ = simpleReflectionGL m i := by
  rw [simpleReflectionGL_eq hi, permMatrixGL_inv]; congr 1

theorem sig_sig (a : Fin m) : sig hi (sig hi a) = a := Equiv.swap_apply_self _ _ _

include hi in
theorem s_int : hasIntegralEntries₂ L m ((simpleReflectionGL (K := K) m i : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := fun a b => by
  rw [simpleReflectionGL_eq hi, ← mul_one ((permutationElementGL m (sig hi) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K), permMatrixGL_mul_apply]
  exact one_int _ _

theorem simpleReflectionGL_conj_apply (g : Matrix (Fin m) (Fin m) K) (a b : Fin m) :
    (((simpleReflectionGL m i : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * g * ((simpleReflectionGL m i : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) a b =
      g (sig hi a) (sig hi b) := by
  rw [simpleReflectionGL_eq hi, mul_permMatrix_apply, permMatrixGL_mul_apply]
  congr 1

theorem sig_val (x : Fin m) : ((sig hi x : Fin m) : ℕ) = if (x : ℕ) = i then i + 1 else if (x : ℕ) = i + 1 then i else x := by
  unfold sig
  by_cases h1 : (x : ℕ) = i
  · have : x = iF hi := Fin.ext h1
    subst this; rw [Equiv.swap_apply_left, if_pos h1]; rfl
  · by_cases h2 : (x : ℕ) = i + 1
    · have : x = succIndex hi := Fin.ext h2
      subst this; rw [Equiv.swap_apply_right, if_neg h1, if_pos h2]; rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (by rw [h]; rfl)) (fun h => h2 (by rw [h]; rfl)), if_neg h1, if_neg h2]

theorem sig_lt {p q : Fin m} (h : q < p) (hn : ¬ (p = succIndex hi ∧ q = iF hi)) : sig hi q < sig hi p := by
  rw [Fin.lt_def] at h ⊢
  rw [sig_val, sig_val]
  have hn' : ¬ ((p : ℕ) = i + 1 ∧ (q : ℕ) = i) := fun h' => hn ⟨Fin.ext h'.1, Fin.ext h'.2⟩
  split_ifs <;> omega

def rS (c : L.rep) : GL (Fin m) K := simpleRootUnipotent i (c : K) * simpleReflectionGL m i

include hi in
theorem piD_key {a : GL (Fin m) K} (ha : a ∈ iwahoriSubgroup L m) :
    PiD L ((a : Matrix (Fin m) (Fin m) K) (iF hi) (succIndex hi) - rOf (L := L) ((a : Matrix (Fin m) (Fin m) K) (iF hi) (succIndex hi) *
      ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) (succIndex hi) (succIndex hi)) * (a : Matrix (Fin m) (Fin m) K) (succIndex hi) (succIndex hi)) := by
  set A := (a : Matrix (Fin m) (Fin m) K)
  set B := ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
  set x := A (iF hi) (succIndex hi) * B (succIndex hi) (succIndex hi)
  have hx : x ∈ L.O := Subring.mul_mem _ (mem_int ha _ _) (mem_int' ha _ _)
  have hBA : B * A = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h1 : PiD L (1 - B (succIndex hi) (succIndex hi) * A (succIndex hi) (succIndex hi)) := by
    have e := congrFun (congrFun hBA (succIndex hi)) (succIndex hi)
    rw [Matrix.mul_apply, Matrix.one_apply_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (succIndex hi))] at e
    rw [← e, add_sub_cancel_left]
    refine uniformizer_dvd_sum _ _ fun r hr => ?_
    have hr' := Finset.ne_of_mem_erase hr
    rcases lt_or_gt_of_ne hr' with h | h
    · exact uniformizer_dvd_mul_right (mem_int ha _ _) (mem_low' ha _ _ h)
    · exact uniformizer_dvd_mul_left (mem_int' ha _ _) (mem_low ha _ _ h)
  have e : A (iF hi) (succIndex hi) - rOf (L := L) x * A (succIndex hi) (succIndex hi) =
      A (iF hi) (succIndex hi) * (1 - B (succIndex hi) (succIndex hi) * A (succIndex hi) (succIndex hi)) + (x - rOf (L := L) x) * A (succIndex hi) (succIndex hi) := by ring
  rw [e]
  exact uniformizer_dvd_add (uniformizer_dvd_mul_left (mem_int ha _ _) h1) (uniformizer_dvd_mul_right (mem_int ha _ _) (rOf_mem x hx).2)

end SimpleReflectionDoubleCoset
end EichlerShimuraIwahori

namespace EichlerShimuraIwahori
namespace SimpleReflectionDoubleCoset
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori
variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m)

include hi in
theorem rsS : IsDoubleCosetRepresentatives₂ (iwahoriSubgroup L m) (simpleReflectionGL m i) (rS (L := L) (m := m) (i := i)) where
  mem c := ⟨simpleRootUnipotent i (c : K), simpleRootUnipotent_mem i (L.rep_sub _ c.2), 1, (iwahoriSubgroup L m).one_mem, by rw [mul_one]; rfl⟩
  inj c c' h := by
    have e : (rS (L := L) (m := m) (i := i) c)⁻¹ * rS (L := L) (m := m) (i := i) c' = simpleReflectionGL m i * simpleRootUnipotent i (-(c : K) + c') * simpleReflectionGL m i := by
      unfold rS; rw [mul_inv_rev, s_inv hi, simpleRootUnipotent_inv, mul_assoc, ← mul_assoc (simpleRootUnipotent i _), simpleRootUnipotent_mul, ← mul_assoc]
    rw [e] at h
    have hl := mem_low h (succIndex hi) (iF hi) (by rw [Fin.lt_def]; simp [iF, succIndex])
    rw [Units.val_mul, Units.val_mul, simpleReflectionGL_conj_apply hi] at hl
    have e2 : sig hi (succIndex hi) = iF hi := Equiv.swap_apply_right _ _
    have e3 : sig hi (iF hi) = succIndex hi := Equiv.swap_apply_left _ _
    rw [e2, e3] at hl
    unfold simpleRootUnipotent at hl
    rw [blockUnipotent_val, Matrix.add_apply, Matrix.one_apply_ne (by simp [iF, succIndex, Fin.ext_iff]), zero_add, upperRightBlock_simpleRoot_apply,
      if_pos (by simp [iF, succIndex])] at hl
    have := rep_eq (L := L) c'.2 c.2 (by unfold PiD; rw [sub_eq_neg_add]; exact hl)
    exact Subtype.ext this.symm
  cov a ha := by
    set A := (a : Matrix (Fin m) (Fin m) K)
    set x := A (iF hi) (succIndex hi) * ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) (succIndex hi) (succIndex hi)
    have hx : x ∈ L.O := Subring.mul_mem _ (mem_int ha _ _) (mem_int' ha _ _)
    have hc := rOf_mem (L := L) x hx
    refine ⟨⟨rOf (L := L) x, hc.1⟩, ?_⟩
    set c := rOf (L := L) x
    have hcO : c ∈ L.O := L.rep_sub _ hc.1
    have e : (rS (L := L) (m := m) (i := i) ⟨c, hc.1⟩)⁻¹ * (a * simpleReflectionGL m i) = simpleReflectionGL m i * (simpleRootUnipotent i (-c) * a) * simpleReflectionGL m i := by
      unfold rS; rw [mul_inv_rev, s_inv hi, simpleRootUnipotent_inv]; group
    rw [e]
    have hs := s_int (L := L) hi
    have hu := simpleRootUnipotent_mem (L := L) (m := m) i (Subring.neg_mem _ hcO)
    have hu' := simpleRootUnipotent_mem (L := L) (m := m) i hcO
    refine mem_iwahoriSubgroup_of_inv_integral _ ?_ ?_ ?_
    · simp only [Units.val_mul]
      exact hasIntegralEntries_mul₂ L m (hasIntegralEntries_mul₂ L m hs (hasIntegralEntries_mul₂ L m (mem_int hu) (mem_int ha))) hs
    · rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, s_inv hi, simpleRootUnipotent_inv, neg_neg]
      simp only [Units.val_mul]
      exact hasIntegralEntries_mul₂ L m hs (hasIntegralEntries_mul₂ L m (hasIntegralEntries_mul₂ L m (mem_int' ha) (mem_int hu')) hs)
    · intro p q hpq
      simp only [Units.val_mul]
      rw [simpleReflectionGL_conj_apply hi, simpleRootUnipotent_mul_apply i hi]
      show PiD L _
      by_cases hn : p = succIndex hi ∧ q = iF hi
      · obtain ⟨rfl, rfl⟩ := hn
        rw [show sig hi (succIndex hi) = iF hi from Equiv.swap_apply_right _ _,
          show sig hi (iF hi) = succIndex hi from Equiv.swap_apply_left _ _, if_pos (show ((iF hi : Fin m) : ℕ) = i from rfl)]
        have := piD_key (L := L) hi ha
        have e4 : A (iF hi) (succIndex hi) + -c * A ⟨i + 1, hi⟩ (succIndex hi) = A (iF hi) (succIndex hi) - c * A (succIndex hi) (succIndex hi) := by
          rw [neg_mul, ← sub_eq_add_neg]; rfl
        rw [e4]; exact this
      · have hlt := sig_lt hi hpq hn
        refine uniformizer_dvd_add ?_ ?_
        · exact mem_low ha _ _ hlt
        · split_ifs with h5
          · have hq : (sig hi q : ℕ) < i + 1 := by
              have := Fin.lt_def.mp hlt; rw [h5] at this; omega
            refine uniformizer_dvd_mul_left (Subring.neg_mem _ hcO) (mem_low ha _ _ ?_)
            rw [Fin.lt_def]; exact hq
          · exact uniformizer_dvd_zero

end SimpleReflectionDoubleCoset
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false

noncomputable section
namespace EichlerShimuraIwahori
namespace TwoByTwoBlockEmbedding
open IwahoriHeckeStatements ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset

variable {K : Type} [Field K] {m : ℕ}

def emb (i : ℕ) (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun a b =>
    if (a : ℕ) = i then (if (b : ℕ) = i then M 0 0 else if (b : ℕ) = i + 1 then M 0 1 else 0)
    else if (a : ℕ) = i + 1 then (if (b : ℕ) = i then M 1 0 else if (b : ℕ) = i + 1 then M 1 1 else 0)
    else if a = b then 1 else 0

variable {i : ℕ} (hi : i + 1 < m)

theorem emb_left (M : Matrix (Fin 2) (Fin 2) K) (W : Matrix (Fin m) (Fin m) K) (a b : Fin m) :
    ((emb i M : Matrix (Fin m) (Fin m) K) * W) a b = if (a : ℕ) = i then M 0 0 * W (iF hi) b + M 0 1 * W (succIndex hi) b
      else if (a : ℕ) = i + 1 then M 1 0 * W (iF hi) b + M 1 1 * W (succIndex hi) b else W a b := by
  have hpq : iF hi ≠ succIndex hi := fun e => by have := congrArg Fin.val e; simp [iF, succIndex] at this
  rw [Matrix.mul_apply]
  split_ifs with ha hb
  · rw [Fintype.sum_eq_add (iF hi) (succIndex hi) hpq]
    · simp [emb, iF, succIndex, ha]
    · intro c hc
      have h3 : ¬ (c : ℕ) = i := fun e => hc.1 (Fin.ext (by simp [iF]; omega))
      have h4 : ¬ (c : ℕ) = i + 1 := fun e => hc.2 (Fin.ext (by simp [succIndex]; omega))
      simp [emb, ha, h3, h4]
  · rw [Fintype.sum_eq_add (iF hi) (succIndex hi) hpq]
    · simp [emb, iF, succIndex, hb, ha]
    · intro c hc
      have h3 : ¬ (c : ℕ) = i := fun e => hc.1 (Fin.ext (by simp [iF]; omega))
      have h4 : ¬ (c : ℕ) = i + 1 := fun e => hc.2 (Fin.ext (by simp [succIndex]; omega))
      simp [emb, ha, hb, h3, h4]
  · rw [Fintype.sum_eq_single a]
    · simp [emb, ha, hb]
    · intro c hc
      simp [emb, ha, hb, Ne.symm hc]

theorem emb_right (M : Matrix (Fin 2) (Fin 2) K) (W : Matrix (Fin m) (Fin m) K) (a b : Fin m) :
    (W * (emb i M : Matrix (Fin m) (Fin m) K)) a b = if (b : ℕ) = i then W a (iF hi) * M 0 0 + W a (succIndex hi) * M 1 0
      else if (b : ℕ) = i + 1 then W a (iF hi) * M 0 1 + W a (succIndex hi) * M 1 1 else W a b := by
  have hpq : iF hi ≠ succIndex hi := fun e => by have := congrArg Fin.val e; simp [iF, succIndex] at this
  rw [Matrix.mul_apply]
  split_ifs with ha hb
  · rw [Fintype.sum_eq_add (iF hi) (succIndex hi) hpq]
    · simp [emb, iF, succIndex, ha]
    · intro c hc
      have h3 : ¬ (c : ℕ) = i := fun e => hc.1 (Fin.ext (by simp [iF]; omega))
      have h4 : ¬ (c : ℕ) = i + 1 := fun e => hc.2 (Fin.ext (by simp [succIndex]; omega))
      simp [emb, ha, h3, h4]; intro e; subst e; omega
  · rw [Fintype.sum_eq_add (iF hi) (succIndex hi) hpq]
    · simp [emb, iF, succIndex, hb, ha]
    · intro c hc
      have h3 : ¬ (c : ℕ) = i := fun e => hc.1 (Fin.ext (by simp [iF]; omega))
      have h4 : ¬ (c : ℕ) = i + 1 := fun e => hc.2 (Fin.ext (by simp [succIndex]; omega))
      simp [emb, ha, hb, h3, h4]; intro e; subst e; omega
  · rw [Fintype.sum_eq_single b]
    · simp [emb, ha, hb]
    · intro c hc
      simp [emb, ha, hb, hc]

theorem blockEmbedding_apply_fst_row (M : Matrix (Fin 2) (Fin 2) K) (b : Fin m) :
    emb i M (iF hi) b = if (b : ℕ) = i then M 0 0 else if (b : ℕ) = i + 1 then M 0 1 else 0 := by
  simp only [emb, Matrix.of_apply, iF, if_true]

theorem blockEmbedding_apply_snd_row (M : Matrix (Fin 2) (Fin 2) K) (b : Fin m) :
    emb i M (succIndex hi) b = if (b : ℕ) = i then M 1 0 else if (b : ℕ) = i + 1 then M 1 1 else 0 := by
  have : ¬ ((succIndex hi : Fin m) : ℕ) = i := by simp [succIndex]
  simp only [emb, Matrix.of_apply, if_neg this]; simp [succIndex]

include hi in
theorem emb_mul (M N : Matrix (Fin 2) (Fin 2) K) : emb (m := m) i M * emb i N = emb i (M * N) := by
  refine Matrix.ext fun a b => ?_
  rw [emb_left hi, blockEmbedding_apply_fst_row hi, blockEmbedding_apply_snd_row hi]
  simp only [emb, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two]
  by_cases ha : (a : ℕ) = i
  · simp only [if_pos ha]; split_ifs <;> ring
  · have hb0 : ¬ ((a : ℕ) = i) := ha
    simp only [if_neg hb0]
    by_cases ha' : (a : ℕ) = i + 1
    · simp only [if_pos ha']; split_ifs <;> ring
    · simp only [if_neg ha']

theorem emb_one : emb (m := m) i (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  refine Matrix.ext fun a b => ?_
  simp only [emb, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | simp_all

variable (m) in
def mkB (hi : i + 1 < m) (M M' : Matrix (Fin 2) (Fin 2) K) (h : M * M' = 1) : GL (Fin m) K :=
  ⟨emb i M, emb i M', by rw [emb_mul hi, h, emb_one], by rw [emb_mul hi, mul_eq_one_comm.1 h, emb_one]⟩

theorem blockGL_val₂ (M M' : Matrix (Fin 2) (Fin 2) K) (h : M * M' = 1) :
    ((mkB m hi M M' h : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = emb i M := rfl
theorem blockGL_inv (M M' : Matrix (Fin 2) (Fin 2) K) (h : M * M' = 1) :
    (mkB m hi M M' h)⁻¹ = mkB m hi M' M (mul_eq_one_comm.1 h) := rfl
theorem blockGL_mul₂ (M M' N N' : Matrix (Fin 2) (Fin 2) K) (h : M * M' = 1) (h' : N * N' = 1) :
    mkB m hi M M' h * mkB m hi N N' h' = mkB m hi (M * N) (N' * M')
      (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc N, h', Matrix.one_mul, h]) :=
  Units.ext (emb_mul hi M N)

end TwoByTwoBlockEmbedding
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false

noncomputable section
namespace EichlerShimuraIwahori
namespace BlockEmbeddingIwahoriMembership
open IwahoriHeckeStatements ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset TwoByTwoBlockEmbedding

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m)

theorem simpleRootUnipotent_eq_block (c : K) : simpleRootUnipotent (m := m) i c = mkB m hi !![1, c; 0, 1] !![1, -c; 0, 1] (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [blockGL_val₂]; unfold simpleRootUnipotent; rw [blockUnipotent_val, Matrix.add_apply, upperRightBlock_simpleRoot_apply]
  simp only [emb, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> simp_all <;> omega

theorem s_blk : simpleReflectionGL (K := K) m i = mkB m hi !![0, 1; 1, 0] !![0, 1; 1, 0] (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [blockGL_val₂, simpleReflectionGL_eq hi, ← mul_one ((permutationElementGL m (sig hi) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K), permMatrixGL_mul_apply]
  have e : (sig hi)⁻¹ a = sig hi a := by rw [show (sig hi)⁻¹ = sig hi from Equiv.swap_inv _ _]
  rw [e]
  have hs := sig_val hi a
  simp only [Matrix.one_apply, Fin.ext_iff]
  rw [hs]
  clear hs e
  simp only [emb, Matrix.of_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | simp

theorem emb_int {M : Matrix (Fin 2) (Fin 2) K} (hM : ∀ x y, M x y ∈ L.O) : hasIntegralEntries₂ L m (emb i M) := fun a b => by
  simp only [emb, Matrix.of_apply]
  split_ifs <;> first | exact hM _ _ | exact Subring.zero_mem _ | exact Subring.one_mem _

include hi in
theorem emb_low {M : Matrix (Fin 2) (Fin 2) K} (hM : PiD L (M 1 0)) : hasLowerEntriesInMaximalIdeal L m (emb i M) := fun a b hab => by
  have hab' := Fin.lt_def.mp hab
  show PiD L _
  simp only [emb, Matrix.of_apply]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 <;> first | exact hM | exact uniformizer_dvd_zero | omega | (exfalso; exact (ne_of_gt hab) (by assumption))

include hi in
theorem blockGL_mem_iwahoriSubgroup {M M' : Matrix (Fin 2) (Fin 2) K} (h : M * M' = 1) (hM : ∀ x y, M x y ∈ L.O)
    (hM' : ∀ x y, M' x y ∈ L.O) (h1 : PiD L (M 1 0)) (h1' : PiD L (M' 1 0)) : mkB m hi M M' h ∈ iwahoriSubgroup L m :=
  ⟨⟨emb_int hM, emb_int hM'⟩, emb_low hi h1, emb_low hi h1'⟩

theorem inv_mem_integers_of_not_uniformizer_dvd {x : K} (hx : x ∈ L.O) (hn : ¬ PiD L x) : x ≠ 0 ∧ x⁻¹ ∈ L.O := by
  have h0 : x ≠ 0 := fun h => hn (by rw [h]; exact uniformizer_dvd_zero)
  refine ⟨h0, ?_⟩
  obtain ⟨n, u, hu, hu', e⟩ := L.val x h0
  have hϖ : ∀ k : ℕ, ((L.ϖ ^ k : Kˣ) : K) ∈ L.O := fun k => by
    rw [Units.val_pow_eq_pow_val]; exact Subring.pow_mem _ L.ϖ_mem k
  have hp : (L.ϖ : K) ≠ 0 := L.ϖ.ne_zero
  have hu0 : (u : K) ≠ 0 := u.ne_zero
  rw [Units.val_zpow_eq_zpow_val] at e
  rw [Units.val_inv_eq_inv_val] at hu'
  rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
  · exfalso; apply L.ϖ_inv
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    have : ((L.ϖ⁻¹ : Kˣ) : K) = x * (u : K)⁻¹ * ((L.ϖ ^ k : Kˣ) : K) := by
      rw [e, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, zpow_neg, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast]
      field_simp
      ring
    rw [this]; exact Subring.mul_mem _ (Subring.mul_mem _ hx hu') (hϖ k)
  · subst hn0
    rw [e, zpow_zero, one_mul]; exact hu'
  · exfalso; apply hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    show x * _ ∈ L.O
    have : x * ((L.ϖ⁻¹ : Kˣ) : K) = ((L.ϖ ^ k : Kˣ) : K) * u := by
      rw [e, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast]
      field_simp
      ring
    rw [this]; exact Subring.mul_mem _ (hϖ k) hu

end BlockEmbeddingIwahoriMembership
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace EichlerShimuraIwahori
namespace RankTwoBruhatTerms
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset TwoByTwoBlockEmbedding BlockEmbeddingIwahoriMembership

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m)

abbrev bU (c : K) : Matrix (Fin 2) (Fin 2) K := !![1, c; 0, 1]
abbrev bS : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]
theorem bU_mul_bU_neg (c : K) : bU c * bU (-c) = 1 := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
theorem bS_mul_self : bS * bS = (1 : Matrix (Fin 2) (Fin 2) K) := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp

theorem conj_unipotent_mul_conj_unipotent_neg (z : K) : (bS * bU z * bS) * (bS * bU (-z) * bS) = 1 := by
  have : (bS * bU z * bS) * (bS * bU (-z) * bS) = bS * (bU z * (bS * bS) * bU (-z)) * bS := by
    simp only [Matrix.mul_assoc]
  rw [this, bS_mul_self, Matrix.mul_one, bU_mul_bU_neg, Matrix.mul_one, bS_mul_self]

theorem rS_eq_block (c : K) (hc : c ∈ L.rep) : rS (L := L) (m := m) (i := i) ⟨c, hc⟩ =
    mkB m hi (bU c * bS) (bS * bU (-c)) (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc bS, bS_mul_self, Matrix.one_mul, bU_mul_bU_neg]) := by
  unfold rS; rw [simpleRootUnipotent_eq_block hi, s_blk hi, blockGL_mul₂]

def cZ : L.rep := ⟨rOf (L := L) 0, (rOf_mem 0 (Subring.zero_mem _)).1⟩

theorem representative_eq_of_uniformizer_dvd {c : L.rep} (h : PiD L (c : K)) : c = cZ := by
  apply Subtype.ext
  refine rep_eq c.2 (cZ (L := L)).2 ?_
  have := (rOf_mem (L := L) 0 (Subring.zero_mem _)).2
  rw [zero_sub] at this
  have e : (c : K) - rOf (L := L) 0 = c + -rOf (L := L) 0 := sub_eq_add_neg _ _
  unfold cZ; rw [e]; exact uniformizer_dvd_add h this

theorem uniformizer_dvd_zeroRepresentative : PiD L ((cZ (L := L) : L.rep) : K) := by
  have := (rOf_mem (L := L) 0 (Subring.zero_mem _)).2
  rw [zero_sub] at this
  have := uniformizer_dvd_neg this; rwa [neg_neg] at this

variable {A : Type} [AddCommGroup A]

include hi in
theorem term_zero (F : GL (Fin m) K → A) (hF : ∀ g, ∀ k ∈ iwahoriSubgroup L m, F (g * k) = F g) (c : L.rep) :
    F (rS (L := L) (m := m) (i := i) c * rS (L := L) (m := m) (i := i) (cZ (L := L))) = F 1 := by
  have hcO : (c : K) ∈ L.O := L.rep_sub _ c.2
  have hzO : ((cZ (L := L) : L.rep) : K) ∈ L.O := L.rep_sub _ (cZ (L := L)).2
  have e : rS (L := L) (m := m) (i := i) c * rS (L := L) (m := m) (i := i) (cZ (L := L)) =
      1 * (simpleRootUnipotent i (c : K) * mkB m hi (bS * bU ((cZ (L := L) : L.rep) : K) * bS) (bS * bU (-((cZ (L := L) : L.rep) : K)) * bS)
        (conj_unipotent_mul_conj_unipotent_neg _)) := by
    unfold rS; rw [one_mul, s_blk hi, simpleRootUnipotent_eq_block hi (c := ((cZ (L := L) : L.rep) : K)), mul_assoc, ← mul_assoc (mkB m hi bS bS _),
      blockGL_mul₂, blockGL_mul₂]
    congr 1; apply Units.ext; rfl
  rw [e, hF]
  · exact (iwahoriSubgroup L m).mul_mem (simpleRootUnipotent_mem i hcO) (blockGL_mem_iwahoriSubgroup hi _ (fun x y => by
        fin_cases x <;> fin_cases y <;> simp [Matrix.mul_fin_two, hzO, Subring.zero_mem, Subring.one_mem])
      (fun x y => by
        fin_cases x <;> fin_cases y <;> simp [Matrix.mul_fin_two, Subring.neg_mem _ hzO, Subring.zero_mem, Subring.one_mem])
      (by simpa [Matrix.mul_fin_two] using uniformizer_dvd_zeroRepresentative (L := L))
      (by simpa [Matrix.mul_fin_two] using uniformizer_dvd_neg (uniformizer_dvd_zeroRepresentative (L := L))))

end RankTwoBruhatTerms
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace EichlerShimuraIwahori
namespace HeckeQuadraticCount
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset TwoByTwoBlockEmbedding BlockEmbeddingIwahoriMembership RankTwoBruhatTerms

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m)
variable {A : Type} [AddCommGroup A]

def phi (c' : K) (hc' : c'⁻¹ ∈ L.O) (c : L.rep) : L.rep :=
  ⟨rOf (L := L) ((c : K) + c'⁻¹), (rOf_mem _ (Subring.add_mem _ (L.rep_sub _ c.2) hc')).1⟩

theorem phi_inj (c' : K) (hc' : c'⁻¹ ∈ L.O) : Function.Injective (phi (L := L) c' hc') := fun c1 c2 h => by
  have h1 := (rOf_mem (L := L) ((c1 : K) + c'⁻¹) (Subring.add_mem _ (L.rep_sub _ c1.2) hc')).2
  have h2 := (rOf_mem (L := L) ((c2 : K) + c'⁻¹) (Subring.add_mem _ (L.rep_sub _ c2.2) hc')).2
  have e : rOf (L := L) ((c1 : K) + c'⁻¹) = rOf (L := L) ((c2 : K) + c'⁻¹) := congrArg Subtype.val h
  rw [e] at h1
  apply Subtype.ext
  refine rep_eq c1.2 c2.2 ?_
  have := uniformizer_dvd_sub h1 h2
  have e2 : (c1 : K) + c'⁻¹ - rOf (L := L) ((c2 : K) + c'⁻¹) - ((c2 : K) + c'⁻¹ - rOf (L := L) ((c2 : K) + c'⁻¹)) =
    (c1 : K) - c2 := by ring
  rwa [e2] at this

include hi in
theorem term_unit (F : GL (Fin m) K → A) (hF : ∀ g, ∀ k ∈ iwahoriSubgroup L m, F (g * k) = F g) (c c' : L.rep)
    (hc' : ¬ PiD L (c' : K)) :
    F (rS (L := L) (m := m) (i := i) c * rS (L := L) (m := m) (i := i) c') =
      F (rS (L := L) (m := m) (i := i) (phi (c' : K) (inv_mem_integers_of_not_uniformizer_dvd (L.rep_sub _ c'.2) hc').2 c)) := by
  obtain ⟨hne, hinv⟩ := inv_mem_integers_of_not_uniformizer_dvd (L.rep_sub _ c'.2) hc'
  set z : K := (c' : K)
  set x : K := (c : K)
  set p : K := ((phi (L := L) z hinv c : L.rep) : K) with hp
  have hxO : x ∈ L.O := L.rep_sub _ c.2
  have hzO : z ∈ L.O := L.rep_sub _ c'.2
  have hpO : p ∈ L.O := L.rep_sub _ (phi (L := L) z hinv c).2
  set d := x - p
  have hdO : d ∈ L.O := Subring.sub_mem _ hxO hpO
  have hpd : PiD L (d * z + 1) := by
    have h1 := (rOf_mem (L := L) (x + z⁻¹) (Subring.add_mem _ hxO hinv)).2
    have e : d * z + 1 = (x + z⁻¹ - rOf (L := L) (x + z⁻¹)) * z := by
      simp only [d, hp, phi]; field_simp; ring
    rw [e]; exact uniformizer_dvd_mul_right hzO h1
  have hPP : !![z, 1; d * z + 1, d] * !![-d, 1; d * z + 1, -z] = 1 := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]; congr 1 <;> ring
  have e : rS (L := L) (m := m) (i := i) c * rS (L := L) (m := m) (i := i) c' =
      rS (L := L) (m := m) (i := i) (phi z hinv c) * mkB m hi _ _ hPP := by
    rw [show c = ⟨x, c.2⟩ from rfl, show c' = ⟨z, c'.2⟩ from rfl, rS_eq_block hi, rS_eq_block hi,
      show phi (L := L) z hinv c = ⟨p, (phi (L := L) z hinv c).2⟩ from rfl, rS_eq_block hi, blockGL_mul₂, blockGL_mul₂]
    apply Units.ext
    simp only [blockGL_val₂]
    congr 1
    simp only [bU, bS, Matrix.mul_fin_two]
    congr 1 <;> simp only [d] <;> ring
  rw [e, hF]
  refine blockGL_mem_iwahoriSubgroup hi hPP (fun a b => ?_) (fun a b => ?_) (by simpa using hpd) (by simpa using hpd)
  · fin_cases a <;> fin_cases b <;> simp [hzO, hdO, Subring.one_mem, Subring.add_mem, Subring.mul_mem]
  · fin_cases a <;> fin_cases b <;> simp [hzO, hdO, Subring.one_mem, Subring.neg_mem, Subring.add_mem, Subring.mul_mem]

end HeckeQuadraticCount
end EichlerShimuraIwahori

namespace EichlerShimuraIwahori
namespace HeckeQuadraticCount
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset TwoByTwoBlockEmbedding BlockEmbeddingIwahoriMembership RankTwoBruhatTerms
variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m)
variable {A : Type} [AddCommGroup A]

theorem card_rep : Fintype.card L.rep = L.q := by rw [Fintype.card_coe, L.rep_card]

include hi in
theorem quadratic_relation_sum_representatives (F : GL (Fin m) K → A) (hF : ∀ g, ∀ k ∈ iwahoriSubgroup L m, F (g * k) = F g) :
    ∑ c : L.rep, ∑ c' : L.rep, F (rS (L := L) (m := m) (i := i) c * rS (L := L) (m := m) (i := i) c') +
      ∑ c : L.rep, F (rS (L := L) (m := m) (i := i) c) =
    L.q • ∑ c : L.rep, F (rS (L := L) (m := m) (i := i) c) + L.q • F 1 := by
  classical
  set S := ∑ c : L.rep, F (rS (L := L) (m := m) (i := i) c)
  rw [Finset.sum_comm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (cZ (L := L)))]
  have h0 : ∑ c : L.rep, F (rS (L := L) (m := m) (i := i) c * rS (L := L) (m := m) (i := i) (cZ (L := L))) = L.q • F 1 := by
    rw [Finset.sum_congr rfl fun c _ => term_zero hi F hF c, Finset.sum_const, Finset.card_univ, card_rep]
  have h1 : ∀ c' ∈ (Finset.univ : Finset L.rep).erase (cZ (L := L)),
      ∑ c : L.rep, F (rS (L := L) (m := m) (i := i) c * rS (L := L) (m := m) (i := i) c') = S := by
    intro c' hc'
    have hn : ¬ PiD L (c' : K) := fun h => (Finset.ne_of_mem_erase hc') (representative_eq_of_uniformizer_dvd h)
    rw [Finset.sum_congr rfl fun c _ => term_unit hi F hF c c' hn]
    exact Function.Bijective.sum_comp (Finite.injective_iff_bijective.mp (phi_inj _ _)) (fun c => F (rS c))
  rw [h0, Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    card_rep]
  have hq : 1 ≤ L.q := by rw [← card_rep (L := L)]; exact Fintype.card_pos_iff.mpr ⟨cZ⟩
  obtain ⟨k, hk⟩ : ∃ k, L.q = k + 1 := ⟨L.q - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel, succ_nsmul, succ_nsmul]; abel

end HeckeQuadraticCount
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace EichlerShimuraIwahori
namespace HeckeQuadraticRelation
open IwahoriHeckeStatements KernelConvolutionRepresentatives

section abs
variable {G : Type} [Group G] {A : Type} [CommRing A] {H : Subgroup G}

open Classical in
theorem ind_one (y : G) : doubleCosetIndicator₃ (A := A) H 1 y = if y ∈ H then 1 else 0 := by
  unfold doubleCosetIndicator₃
  congr 1
  apply propext
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; rw [mul_one]; exact H.mul_mem ha hb
  · intro h; exact ⟨y, h, 1, H.one_mem, by group⟩

theorem ind_runit {g : G} {ι : Type} [Fintype ι] {r : ι → G} (hR : IsDoubleCosetRepresentatives₂ H g r) (x : G) :
    cosetKernelConvolution₂ H (doubleCosetIndicator₃ (A := A) H g) (doubleCosetIndicator₃ H 1) x = doubleCosetIndicator₃ H g x := by
  classical
  rw [convolution_indK_eq_sum_representatives hR _ (lInv_doubleCoset_kernel 1)]
  simp only [ind_one]
  by_cases hx : ∃ a ∈ H, ∃ b ∈ H, x = a * g * b
  · rw [KernelConvolutionRepresentatives.ind_mem hx]
    obtain ⟨a, ha, b, hb, e⟩ := hx
    obtain ⟨c0, hc0⟩ := hR.cov a ha
    have h0 : (r c0)⁻¹ * x ∈ H := by
      rw [e, show (r c0)⁻¹ * (a * g * b) = ((r c0)⁻¹ * (a * g)) * b by group]; exact H.mul_mem hc0 hb
    rw [Finset.sum_eq_single c0]
    · rw [if_pos h0]
    · intro c _ hc
      rw [if_neg]
      intro h
      apply hc
      apply hR.inj
      have : (r c)⁻¹ * r c0 = ((r c)⁻¹ * x) * ((r c0)⁻¹ * x)⁻¹ := by group
      rw [this]; exact H.mul_mem h (H.inv_mem h0)
    · intro h; exact absurd (Finset.mem_univ _) h
  · have h0 : doubleCosetIndicator₃ (A := A) H g x = 0 := by unfold doubleCosetIndicator₃; rw [if_neg hx]
    rw [h0]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]
    intro h
    apply hx
    obtain ⟨a, ha, b, hb, e⟩ := hR.mem c
    exact ⟨a, ha, b * ((r c)⁻¹ * x), H.mul_mem hb h, by rw [← mul_assoc, ← e]; group⟩

theorem rightInvariant_of_leftInvariant_kernel (ψ : G → A) (hψ : IsLeftInvariantKernel H ψ) (x : G) : ∀ g, ∀ k ∈ H, ψ ((g * k)⁻¹ * x) = ψ (g⁻¹ * x) := by
  intro g k hk
  rw [mul_inv_rev, mul_assoc]; exact hψ _ (H.inv_mem hk) _

end abs

section quad
variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m) {A : Type} [CommRing A]

include hi in
theorem iwahoriHecke_quadratic_relation : cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) (simpleReflectionGL m i)) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (simpleReflectionGL m i)) =
    ((L.q : A) - 1) • doubleCosetIndicator₃ (iwahoriSubgroup L m) (simpleReflectionGL m i) + (L.q : A) • doubleCosetIndicator₃ (iwahoriSubgroup L m) 1 := by
  funext x
  have hR := SimpleReflectionDoubleCoset.rsS (L := L) hi
  rw [convolution_indK_eq_sum_representatives hR _ (lInv_doubleCoset_kernel _)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← ind_runit hR x, convolution_indK_eq_sum_representatives hR _ (lInv_doubleCoset_kernel 1)]
  have e1 : ∀ c, doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) (simpleReflectionGL m i) ((SimpleReflectionDoubleCoset.rS (L := L) (m := m) (i := i) c)⁻¹ * x) =
      ∑ c' : L.rep, doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) 1 ((SimpleReflectionDoubleCoset.rS (L := L) (m := m) (i := i) c * SimpleReflectionDoubleCoset.rS (L := L) (m := m) (i := i) c')⁻¹ * x) := by
    intro c
    rw [← ind_runit hR, convolution_indK_eq_sum_representatives hR _ (lInv_doubleCoset_kernel 1)]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [mul_inv_rev, mul_assoc]
  rw [Finset.sum_congr rfl fun c _ => e1 c]
  have hq := HeckeQuadraticCount.quadratic_relation_sum_representatives (A := A) hi (fun g => doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) 1 (g⁻¹ * x))
    (rightInvariant_of_leftInvariant_kernel _ (lInv_doubleCoset_kernel 1) x)
  simp only [inv_one, one_mul, nsmul_eq_mul] at hq
  linear_combination hq

end quad
end HeckeQuadraticRelation
end EichlerShimuraIwahori

namespace EichlerShimuraIwahori
namespace HeckeQuadraticRelation
open IwahoriHeckeStatements KernelConvolutionRepresentatives
section prod
variable {G : Type} [Group G] {A : Type} [CommRing A] {H : Subgroup G}

theorem prod_ind {g h : G} {ι κ : Type} [Fintype ι] [Fintype κ] {r : ι → G} {r' : κ → G} (hg : IsDoubleCosetRepresentatives₂ H g r) (hh : IsDoubleCosetRepresentatives₂ H h r')
    (hgh : IsDoubleCosetRepresentatives₂ H (g * h) (fun p : ι × κ => r p.1 * r' p.2)) :
    cosetKernelConvolution₂ H (doubleCosetIndicator₃ (A := A) H g) (doubleCosetIndicator₃ H h) = doubleCosetIndicator₃ H (g * h) := by
  funext x
  rw [convolution_indK_eq_sum_representatives hg _ (lInv_doubleCoset_kernel h), ← ind_runit hgh x, convolution_indK_eq_sum_representatives hgh _ (lInv_doubleCoset_kernel 1), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← ind_runit hh, convolution_indK_eq_sum_representatives hh _ (lInv_doubleCoset_kernel 1)]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [mul_inv_rev, mul_assoc]

end prod
end HeckeQuadraticRelation
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace EichlerShimuraIwahori
namespace DominantCosetRepresentatives
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ}

abbrev Cut (m j : ℕ) : Type := {p : Fin m × Fin m // (p.1 : ℕ) < j ∧ j ≤ (p.2 : ℕ)}
def toM {j : ℕ} (X : Cut m j → K) : Fin m → Fin m → K :=
  fun a b => if h : (a : ℕ) < j ∧ j ≤ (b : ℕ) then X ⟨(a, b), h⟩ else 0
def rL (L : DiscretelyValuedFieldData K) (j : ℕ) (X : Cut m j → L.rep) : GL (Fin m) K :=
  upG j (toM fun p => (X p : K)) * uniformizerCocharacter L m j

def dL (L : DiscretelyValuedFieldData K) (j : ℕ) : Fin m → Kˣ := fun a => if (a : ℕ) < j then L.ϖ else 1

theorem lam_eq (j : ℕ) : uniformizerCocharacter L m j = diagonalUnitGL m (dL L j) := rfl

theorem conj_lam (j : ℕ) (g : GL (Fin m) K) (a b : Fin m) :
    (((uniformizerCocharacter L m j)⁻¹ * g * uniformizerCocharacter L m j : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) a b =
      ((dL L j a)⁻¹ : Kˣ) * (g : Matrix (Fin m) (Fin m) K) a b * dL L j b := by
  rw [lam_eq, diagonalUnitGL_inv, Units.val_mul, Units.val_mul, diag_conj_val]

theorem toM_representative_mem_integers {j : ℕ} (X : Cut m j → L.rep) (a b : Fin m) : toM (fun p => (X p : K)) a b ∈ L.O := by
  unfold toM; split_ifs
  · exact L.rep_sub _ (X _).2
  · exact Subring.zero_mem _

theorem rL_mem_iwahori_doubleCoset (j : ℕ) (X : Cut m j → L.rep) : ∃ a ∈ iwahoriSubgroup L m, ∃ b ∈ iwahoriSubgroup L m, rL L j X = a * uniformizerCocharacter L m j * b :=
  ⟨_, blockUnipotent_mem_iwahoriSubgroup j (toM_representative_mem_integers X), 1, (iwahoriSubgroup L m).one_mem, by rw [mul_one]; rfl⟩

theorem eq_of_inv_mul_representative_mem_iwahoriSubgroup (j : ℕ) (X Y : Cut m j → L.rep) (h : (rL L j X)⁻¹ * rL L j Y ∈ iwahoriSubgroup L m) : X = Y := by
  funext p
  obtain ⟨⟨a, b⟩, hab⟩ := p
  have e : (rL L j X)⁻¹ * rL L j Y = (uniformizerCocharacter L m j)⁻¹ * upG j (-(toM fun p => (X p : K)) + toM fun p => (Y p : K)) * uniformizerCocharacter L m j := by
    unfold rL; rw [mul_inv_rev, blockUnipotent_inv, ← blockUnipotent_mul]; group
  rw [e] at h
  have ha : (a : ℕ) < j := hab.1
  have hb : j ≤ (b : ℕ) := hab.2
  have hab' : (a : ℕ) < j ∧ j ≤ (b : ℕ) := ⟨ha, hb⟩
  have hi := mem_int h a b
  rw [conj_lam, blockUnipotent_val, Matrix.add_apply, Matrix.one_apply_ne (by intro h'; rw [h'] at ha; omega), zero_add] at hi
  simp only [upperRightBlock₄, Matrix.of_apply, if_pos hab', Pi.add_apply, Pi.neg_apply, toM, dif_pos hab', dL, if_pos ha,
    if_neg (show ¬ (b : ℕ) < j by omega), Units.val_one, mul_one] at hi
  apply Subtype.ext
  refine (rep_eq (Y ⟨(a, b), hab⟩).2 (X ⟨(a, b), hab⟩).2 ?_).symm
  unfold PiD
  rw [Units.val_inv_eq_inv_val] at hi ⊢
  rw [show ((Y ⟨(a, b), hab⟩ : K) - X ⟨(a, b), hab⟩) * (L.ϖ : K)⁻¹ = (L.ϖ : K)⁻¹ * (-(X ⟨(a, b), hab⟩ : K) + Y ⟨(a, b), hab⟩) by ring]
  exact hi

end DominantCosetRepresentatives
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace EichlerShimuraIwahori
namespace UpperUnipotentMatrices
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori DominantCosetRepresentatives

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ}

def ColumnsFrom (m j : ℕ) : Finset (Fin m) := Finset.univ.filter fun c => j ≤ (c : ℕ)

theorem key0 (j : ℕ) {a : GL (Fin m) K} (ha : a ∈ iwahoriSubgroup L m) (p q : Fin m) (hq : j ≤ (q : ℕ)) :
    PiD L ((a : Matrix (Fin m) (Fin m) K) p q - ∑ c ∈ ColumnsFrom m j, (∑ e ∈ ColumnsFrom m j, (a : Matrix (Fin m) (Fin m) K) p e *
      ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) e c) * (a : Matrix (Fin m) (Fin m) K) c q) := by
  classical
  set A := (a : Matrix (Fin m) (Fin m) K)
  set B := ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
  have hBA : B * A = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have e1 : ∑ c ∈ ColumnsFrom m j, (∑ e ∈ ColumnsFrom m j, A p e * B e c) * A c q = ∑ e ∈ ColumnsFrom m j, A p e * ∑ c ∈ ColumnsFrom m j, B e c * A c q := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
  have e2 : ∀ e, ∑ c ∈ ColumnsFrom m j, B e c * A c q = (if e = q then 1 else 0) - ∑ c ∈ (ColumnsFrom m j)ᶜ, B e c * A c q := by
    intro e
    have := congrFun (congrFun hBA e) q
    rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl (ColumnsFrom m j), Matrix.one_apply] at this
    rw [← this]; ring
  rw [e1, Finset.sum_congr rfl fun e _ => by rw [e2 e]]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (ColumnsFrom m j) q, if_pos (by simp [ColumnsFrom, hq]), sub_sub_cancel]
  refine uniformizer_dvd_sum _ _ fun e he => uniformizer_dvd_mul_left (mem_int ha _ _) (uniformizer_dvd_sum _ _ fun c hc => ?_)
  simp only [ColumnsFrom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at he hc
  exact uniformizer_dvd_mul_right (mem_int ha _ _) (mem_low' ha _ _ (by rw [Fin.lt_def]; omega))

end UpperUnipotentMatrices
end EichlerShimuraIwahori

namespace EichlerShimuraIwahori
namespace UpperUnipotentMatrices
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori DominantCosetRepresentatives
variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ}

theorem blockUnipotent_mul_apply (j : ℕ) (W : Fin m → Fin m → K) (g : Matrix (Fin m) (Fin m) K) (p q : Fin m) :
    (((upG j W : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * g) p q =
      g p q + if (p : ℕ) < j then ∑ c ∈ ColumnsFrom m j, W p c * g c q else 0 := by
  classical
  rw [blockUnipotent_val, add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  split_ifs with hp
  · rw [ColumnsFrom, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [upperRightBlock₄, Matrix.of_apply]
    by_cases hc : j ≤ (c : ℕ)
    · rw [if_pos ⟨hp, hc⟩, if_pos hc]
    · rw [if_neg (fun h => hc h.2), if_neg hc, zero_mul]
  · refine Finset.sum_eq_zero fun c _ => ?_
    simp only [upperRightBlock₄, Matrix.of_apply, if_neg (fun h : (p : ℕ) < j ∧ j ≤ (c : ℕ) => hp h.1), zero_mul]

theorem det_blockUnipotent (j : ℕ) (W : Fin m → Fin m → K) : ((upG j W : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).det = 1 := by
  rw [Matrix.det_of_upperTriangular]
  · refine Finset.prod_eq_one fun p _ => ?_
    rw [blockUnipotent_val, Matrix.add_apply, Matrix.one_apply_eq]
    simp only [upperRightBlock₄, Matrix.of_apply]
    rw [if_neg (fun h => by omega), add_zero]
  · intro p q h
    have h' : q < p := h
    rw [blockUnipotent_val, Matrix.add_apply, cut_low j W p q h', add_zero, Matrix.one_apply_ne (ne_of_gt h')]

end UpperUnipotentMatrices
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace EichlerShimuraIwahori
namespace DominantDoubleCosetCover
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori DominantCosetRepresentatives UpperUnipotentMatrices

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ}

theorem coe_dL_eq_ite (j : ℕ) (p : Fin m) : ((dL L j p : Kˣ) : K) = if (p : ℕ) < j then (L.ϖ : K) else 1 := by
  unfold dL; split_ifs <;> rfl
theorem uniformizerDiagonal_inv (j : ℕ) (p : Fin m) : (((dL L j p)⁻¹ : Kˣ) : K) = if (p : ℕ) < j then (L.ϖ : K)⁻¹ else 1 := by
  rw [Units.val_inv_eq_inv_val, coe_dL_eq_ite]; split_ifs <;> simp

theorem exists_rL_inv_mul_mem_iwahori (j : ℕ) (a : GL (Fin m) K) (ha : a ∈ iwahoriSubgroup L m) :
    ∃ X : Cut m j → L.rep, (rL L j X)⁻¹ * (a * uniformizerCocharacter L m j) ∈ iwahoriSubgroup L m := by
  classical
  set A := (a : Matrix (Fin m) (Fin m) K)
  set B := ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
  set Z : Cut m j → K := fun p => ∑ e ∈ ColumnsFrom m j, A p.1.1 e * B e p.1.2
  have hZ : ∀ p, Z p ∈ L.O := fun p =>
    Subring.sum_mem _ fun e _ => Subring.mul_mem _ (mem_int ha _ _) (mem_int' ha _ _)
  set X : Cut m j → L.rep := fun p => ⟨rOf (L := L) (Z p), (rOf_mem _ (hZ p)).1⟩
  refine ⟨X, ?_⟩
  set T := toM fun p => (X p : K)
  have hT : ∀ p c, T p c ∈ L.O := toM_representative_mem_integers X
  have e : (rL L j X)⁻¹ * (a * uniformizerCocharacter L m j) = (uniformizerCocharacter L m j)⁻¹ * (upG j (-T) * a) * uniformizerCocharacter L m j := by
    unfold rL; rw [mul_inv_rev, blockUnipotent_inv]; simp only [mul_assoc]; rfl
  rw [e]
  set Mx := ((upG j (-T) * a : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
  have hMx : ∀ p q, Mx p q = A p q + if (p : ℕ) < j then ∑ c ∈ ColumnsFrom m j, (-T) p c * A c q else 0 := fun p q => by
    simp only [Mx, Units.val_mul]; rw [blockUnipotent_mul_apply]
  have hMO : ∀ p q, Mx p q ∈ L.O := fun p q => by
    rw [hMx]; refine Subring.add_mem _ (mem_int ha _ _) ?_
    split_ifs
    · exact Subring.sum_mem _ fun c _ => Subring.mul_mem _ (Subring.neg_mem _ (hT _ _)) (mem_int ha _ _)
    · exact Subring.zero_mem _
  have hkey : ∀ p q : Fin m, (p : ℕ) < j → j ≤ (q : ℕ) → PiD L (Mx p q) := fun p q hp hq => by
    rw [hMx, if_pos hp]
    have e2 : A p q + ∑ c ∈ ColumnsFrom m j, (-T) p c * A c q =
        (A p q - ∑ c ∈ ColumnsFrom m j, (∑ e ∈ ColumnsFrom m j, A p e * B e c) * A c q) +
          ∑ c ∈ ColumnsFrom m j, ((∑ e ∈ ColumnsFrom m j, A p e * B e c) - T p c) * A c q := by
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, sub_mul, Finset.sum_sub_distrib]; ring
    rw [e2]
    refine uniformizer_dvd_add (key0 j ha p q hq) (uniformizer_dvd_sum _ _ fun c hc => uniformizer_dvd_mul_right (mem_int ha _ _) ?_)
    have hc' : j ≤ (c : ℕ) := by simpa [ColumnsFrom] using hc
    have := (rOf_mem (L := L) (Z ⟨(p, c), hp, hc'⟩) (hZ _)).2
    simpa [T, toM, dif_pos (show (p : ℕ) < j ∧ j ≤ (c : ℕ) from ⟨hp, hc'⟩), X, Z] using this
  refine IwahoriSubgroupMembership.mem_iwahoriSubgroup_of_det_inv_mem L _ (fun p q => ?_) (fun p q hpq => ?_) ?_
  · rw [conj_lam, uniformizerDiagonal_inv, coe_dL_eq_ite]
    by_cases hp : (p : ℕ) < j <;> by_cases hq : (q : ℕ) < j <;> simp only [hp, hq, if_true, if_false, mul_one, one_mul]
    · rw [mul_comm _ (L.ϖ : K), mul_inv_cancel_left₀ L.ϖ.ne_zero]; exact hMO p q
    · have := hkey p q hp (by omega); unfold PiD at this; rw [Units.val_inv_eq_inv_val, mul_comm] at this; exact this
    · exact Subring.mul_mem _ (hMO p q) L.ϖ_mem
    · exact hMO p q
  · have hpq' := Fin.lt_def.mp hpq
    rw [conj_lam, uniformizerDiagonal_inv, coe_dL_eq_ite]
    show PiD L _
    by_cases hp : (p : ℕ) < j
    · have hq : (q : ℕ) < j := by omega
      simp only [hp, hq, if_true]
      rw [mul_comm _ (L.ϖ : K), mul_inv_cancel_left₀ L.ϖ.ne_zero]
      show PiD L (Mx p q)
      rw [hMx, if_pos hp]
      refine uniformizer_dvd_add (mem_low ha _ _ hpq) (uniformizer_dvd_sum _ _ fun c hc => uniformizer_dvd_mul_left (Subring.neg_mem _ (hT _ _)) (mem_low ha _ _ ?_))
      have hc' : j ≤ (c : ℕ) := by simpa [ColumnsFrom] using hc
      rw [Fin.lt_def]; omega
    · by_cases hq : (q : ℕ) < j
      · simp only [hp, hq, if_true, if_false, one_mul]
        rw [mul_comm]; exact uniformizer_dvd_uniformizer_mul (hMO p q)
      · simp only [hp, hq, if_false, one_mul, mul_one]
        show PiD L (Mx p q)
        rw [hMx, if_neg hp, add_zero]; exact mem_low ha _ _ hpq
  · have hdet : (((uniformizerCocharacter L m j)⁻¹ * (upG j (-T) * a) * uniformizerCocharacter L m j : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).det = A.det := by
      simp only [Units.val_mul, Matrix.det_mul, det_blockUnipotent, one_mul]
      rw [mul_comm, ← mul_assoc, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, one_mul]
    rw [hdet]
    have e3 : A.det * B.det = 1 := by rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [← eq_inv_of_mul_eq_one_right e3]; exact det_mem (mem_int' ha)

theorem rsL (j : ℕ) : IsDoubleCosetRepresentatives₂ (iwahoriSubgroup L m) (uniformizerCocharacter L m j) (rL (m := m) L j) where
  mem X := rL_mem_iwahori_doubleCoset j X
  inj X Y h := eq_of_inv_mul_representative_mem_iwahoriSubgroup j X Y h
  cov a ha := exists_rL_inv_mul_mem_iwahori j a ha

end DominantDoubleCosetCover
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace EichlerShimuraIwahori
namespace DominantHeckeProduct
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori DominantCosetRepresentatives UpperUnipotentMatrices DominantDoubleCosetCover

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ}

theorem conj_lam' (j : ℕ) (g : GL (Fin m) K) (a b : Fin m) :
    ((uniformizerCocharacter L m j * g * (uniformizerCocharacter L m j)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) a b =
      (dL L j a : K) * (g : Matrix (Fin m) (Fin m) K) a b * (((dL L j b)⁻¹ : Kˣ) : K) := by
  rw [lam_eq, diagonalUnitGL_inv, Units.val_mul, Units.val_mul, diagonalUnitGL_val, diagonalUnitGL_val, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

theorem int_conj (k : ℕ) {g : GL (Fin m) K} (hg : g ∈ iwahoriSubgroup L m) :
    hasIntegralEntries₂ L m ((uniformizerCocharacter L m k * g * (uniformizerCocharacter L m k)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := fun a b => by
  rw [conj_lam', coe_dL_eq_ite, uniformizerDiagonal_inv]
  by_cases ha : (a : ℕ) < k <;> by_cases hb : (b : ℕ) < k <;> simp only [ha, hb, if_true, if_false, one_mul, mul_one]
  · rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ L.ϖ.ne_zero, one_mul]; exact mem_int hg a b
  · exact Subring.mul_mem _ L.ϖ_mem (mem_int hg a b)
  · have hlt : b < a := by rw [Fin.lt_def]; omega
    have := mem_low hg a b hlt; rwa [Units.val_inv_eq_inv_val] at this
  · exact mem_int hg a b

theorem uniformizerCocharacter_conj_blockUnipotent_mem (j k : ℕ) {W : Fin m → Fin m → K} (hW : ∀ a b, W a b ∈ L.O) :
    uniformizerCocharacter L m j * upG k W * (uniformizerCocharacter L m j)⁻¹ ∈ iwahoriSubgroup L m := by
  have hW' : ∀ a b, (-W) a b ∈ L.O := fun a b => Subring.neg_mem _ (hW a b)
  have hint : ∀ V : Fin m → Fin m → K, (∀ a b, V a b ∈ L.O) →
      hasIntegralEntries₂ L m ((uniformizerCocharacter L m j * upG k V * (uniformizerCocharacter L m j)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
    intro V hV a b
    rw [conj_lam', coe_dL_eq_ite, uniformizerDiagonal_inv, blockUnipotent_val, Matrix.add_apply]
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.one_apply_eq, upperRightBlock₄, Matrix.of_apply, if_neg (fun h : (a : ℕ) < k ∧ k ≤ (a : ℕ) => by omega),
        add_zero, mul_one]
      split_ifs <;> simp [mul_inv_cancel₀ L.ϖ.ne_zero, Subring.one_mem]
    · rw [Matrix.one_apply_ne hab, zero_add]
      simp only [upperRightBlock₄, Matrix.of_apply]
      by_cases hc : (a : ℕ) < k ∧ k ≤ (b : ℕ)
      · rw [if_pos hc]
        by_cases ha : (a : ℕ) < j <;> by_cases hb : (b : ℕ) < j <;> simp only [ha, hb, if_true, if_false, one_mul, mul_one]
        · rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ L.ϖ.ne_zero, one_mul]; exact hV a b
        · exact Subring.mul_mem _ L.ϖ_mem (hV a b)
        · omega
        · exact hV a b
      · rw [if_neg hc]; simp [Subring.zero_mem]
  have hlow : ∀ V : Fin m → Fin m → K,
      hasLowerEntriesInMaximalIdeal L m ((uniformizerCocharacter L m j * upG k V * (uniformizerCocharacter L m j)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
    intro V a b hab
    rw [conj_lam', blockUnipotent_val, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hab), cut_low k V a b hab]
    simp [Subring.zero_mem]
  refine ⟨⟨hint W hW, ?_⟩, hlow W, ?_⟩
  · have e : (uniformizerCocharacter L m j * upG k W * (uniformizerCocharacter L m j)⁻¹)⁻¹ = uniformizerCocharacter L m j * upG k (-W) * (uniformizerCocharacter L m j)⁻¹ := by
      rw [← blockUnipotent_inv]; group
    rw [e]; exact hint _ hW'
  · have e : (uniformizerCocharacter L m j * upG k W * (uniformizerCocharacter L m j)⁻¹)⁻¹ = uniformizerCocharacter L m j * upG k (-W) * (uniformizerCocharacter L m j)⁻¹ := by
      rw [← blockUnipotent_inv]; group
    rw [e]; exact hlow _

end DominantHeckeProduct
end EichlerShimuraIwahori

namespace EichlerShimuraIwahori
namespace DominantHeckeProduct
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori DominantCosetRepresentatives UpperUnipotentMatrices DominantDoubleCosetCover
variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ}

theorem low_conj (j : ℕ) (W : Fin m → Fin m → K) :
    hasLowerEntriesInMaximalIdeal L m (((uniformizerCocharacter L m j)⁻¹ * upG j W * uniformizerCocharacter L m j : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := fun a b hab => by
  rw [conj_lam, blockUnipotent_val, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hab), cut_low j W a b hab]
  simp [Subring.zero_mem]

theorem dominant_representatives_mul (j k : ℕ) : IsDoubleCosetRepresentatives₂ (iwahoriSubgroup L m) (uniformizerCocharacter L m j * uniformizerCocharacter L m k)
    (fun p : (Cut m j → L.rep) × (Cut m k → L.rep) => rL L j p.1 * rL L k p.2) := by
  refine cosetRepresentatives_mul (rsL j) (rsL k) (fun X Y => ?_) (fun X Y X' Y' h => ?_)
  · refine ⟨upG j (toM fun p => (X p : K)) * (uniformizerCocharacter L m j * upG k (toM fun p => (Y p : K)) * (uniformizerCocharacter L m j)⁻¹),
      (iwahoriSubgroup L m).mul_mem (blockUnipotent_mem_iwahoriSubgroup j (toM_representative_mem_integers X)) (uniformizerCocharacter_conj_blockUnipotent_mem j k (toM_representative_mem_integers Y)), 1, (iwahoriSubgroup L m).one_mem, ?_⟩
    unfold rL; group
  ·
    set E := (rL L j X * rL L k Y)⁻¹ * (rL L j X' * rL L k Y')
    set V := (rL L j X)⁻¹ * rL L j X'
    have hV : V = upG k (toM fun p => (Y p : K)) * (uniformizerCocharacter L m k * E * (uniformizerCocharacter L m k)⁻¹) * (upG k (toM fun p => (Y' p : K)))⁻¹ := by
      simp only [E, V, rL]; group
    have hV' : V⁻¹ = upG k (toM fun p => (Y' p : K)) * (uniformizerCocharacter L m k * E⁻¹ * (uniformizerCocharacter L m k)⁻¹) * (upG k (toM fun p => (Y p : K)))⁻¹ := by
      simp only [E, V, rL]; group
    have hYO : ∀ (Z : Cut m k → L.rep) a b, (-(toM fun p => (Z p : K))) a b ∈ L.O := fun Z a b =>
      Subring.neg_mem _ (toM_representative_mem_integers Z a b)
    have hVI : V ∈ iwahoriSubgroup L m := by
      refine mem_iwahoriSubgroup_of_inv_integral _ ?_ ?_ ?_
      · rw [hV]; simp only [Units.val_mul]
        exact hasIntegralEntries_mul₂ L m (hasIntegralEntries_mul₂ L m (mem_int (blockUnipotent_mem_iwahoriSubgroup k (toM_representative_mem_integers Y))) (by simpa using int_conj k h))
          (mem_int ((iwahoriSubgroup L m).inv_mem (blockUnipotent_mem_iwahoriSubgroup k (toM_representative_mem_integers Y'))))
      · rw [hV']; simp only [Units.val_mul]
        exact hasIntegralEntries_mul₂ L m (hasIntegralEntries_mul₂ L m (mem_int (blockUnipotent_mem_iwahoriSubgroup k (toM_representative_mem_integers Y'))) (by simpa using int_conj k ((iwahoriSubgroup L m).inv_mem h)))
          (mem_int ((iwahoriSubgroup L m).inv_mem (blockUnipotent_mem_iwahoriSubgroup k (toM_representative_mem_integers Y))))
      · have e : V = (uniformizerCocharacter L m j)⁻¹ * upG j (-(toM fun p => (X p : K)) + toM fun p => (X' p : K)) * uniformizerCocharacter L m j := by
          simp only [V, rL]; rw [← blockUnipotent_mul, ← blockUnipotent_inv]; group
        rw [e]; exact low_conj j _
    have hXX := eq_of_inv_mul_representative_mem_iwahoriSubgroup j X X' hVI
    subst hXX
    refine ⟨rfl, eq_of_inv_mul_representative_mem_iwahoriSubgroup k Y Y' ?_⟩
    have e2 : (rL L k Y)⁻¹ * rL L k Y' = E := by simp only [E]; group
    rw [e2]; exact h

theorem heckeU_conv_heckeU {A : Type} [CommRing A] (j k : ℕ) :
    cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) (uniformizerCocharacter L m j)) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (uniformizerCocharacter L m k)) =
      doubleCosetIndicator₃ (iwahoriSubgroup L m) (uniformizerCocharacter L m j * uniformizerCocharacter L m k) :=
  HeckeQuadraticRelation.prod_ind (rsL j) (rsL k) (dominant_representatives_mul j k)

end DominantHeckeProduct
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace EichlerShimuraIwahori
namespace IntegralUnitriangularSubgroup
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori

variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ)

def IsUpperUnitriangular₃ (g : Matrix (Fin m) (Fin m) K) : Prop := (∀ a, g a a = 1) ∧ ∀ a b, b < a → g a b = 0

variable {L m}

theorem uni_mul {g h : Matrix (Fin m) (Fin m) K} (hg : IsUpperUnitriangular₃ m g) (hh : IsUpperUnitriangular₃ m h) : IsUpperUnitriangular₃ m (g * h) := by
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [hg.1, hh.1, one_mul]
    · intro c _ hc
      rcases lt_or_gt_of_ne hc with h1 | h1
      · rw [hg.2 a c h1, zero_mul]
      · rw [hh.2 c a h1, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : c < a
    · rw [hg.2 a c h1, zero_mul]
    · rw [hh.2 c b (lt_of_lt_of_le hab (not_lt.mp h1)), mul_zero]

theorem uni_det {g : Matrix (Fin m) (Fin m) K} (hg : IsUpperUnitriangular₃ m g) : g.det = 1 := by
  rw [Matrix.det_of_upperTriangular (fun a b h => hg.2 a b h)]
  exact Finset.prod_eq_one fun a _ => hg.1 a

theorem uni_inv (g : GL (Fin m) K) (hg : IsUpperUnitriangular₃ m (g : Matrix (Fin m) (Fin m) K)) :
    IsUpperUnitriangular₃ m ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
  classical
  have hgi : ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = (g : Matrix (Fin m) (Fin m) K)⁻¹ :=
    (Matrix.coe_units_inv g)
  let _ : Invertible (g : Matrix (Fin m) (Fin m) K) := Units.invertible g
  have ht : (g : Matrix (Fin m) (Fin m) K).BlockTriangular id := fun a b h => hg.2 a b h
  have ht' := Matrix.blockTriangular_inv_of_blockTriangular ht
  have hlow : ∀ a b, b < a → ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) a b = 0 := by
    intro a b h; rw [hgi]; exact ht' h
  refine ⟨fun a => ?_, hlow⟩
  have e : ((g : Matrix (Fin m) (Fin m) K) * ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) a a = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single a] at e
  · rwa [hg.1, one_mul] at e
  · intro c _ hc
    rcases lt_or_gt_of_ne hc with h1 | h1
    · rw [hg.2 a c h1, zero_mul]
    · rw [hlow c a h1, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem uni_mem (g : GL (Fin m) K) (hg : IsUpperUnitriangular₃ m (g : Matrix (Fin m) (Fin m) K)) (hi : hasIntegralEntries₂ L m (g : Matrix (Fin m) (Fin m) K)) :
    g ∈ iwahoriSubgroup L m := by
  refine IwahoriSubgroupMembership.mem_iwahoriSubgroup_of_det_inv_mem L g hi (fun a b h => ?_) ?_
  · show PiD L _; rw [hg.2 a b h]; exact uniformizer_dvd_zero
  · rw [uni_det hg, inv_one]; exact Subring.one_mem _

variable (L m) in
def IntegralUnitriangular : Subgroup (GL (Fin m) K) where
  carrier := {g | IsUpperUnitriangular₃ m (g : Matrix (Fin m) (Fin m) K) ∧ hasIntegralEntries₂ L m (g : Matrix (Fin m) (Fin m) K)}
  mul_mem' {g h} hg hh := by
    rw [Set.mem_setOf_eq, Units.val_mul]; exact ⟨uni_mul hg.1 hh.1, hasIntegralEntries_mul₂ L m hg.2 hh.2⟩
  one_mem' := ⟨⟨fun a => by simp, fun a b h => by simp [Matrix.one_apply_ne (ne_of_gt h)]⟩, one_int⟩
  inv_mem' {g} hg := ⟨uni_inv g hg.1, mem_int' (uni_mem g hg.1 hg.2)⟩

theorem integralUnitriangular_le_iwahoriSubgroup : IntegralUnitriangular L m ≤ iwahoriSubgroup L m := fun g hg => uni_mem g hg.1 hg.2

end IntegralUnitriangularSubgroup
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace EichlerShimuraIwahori
namespace TransversalSums

variable {G : Type} [Group G]

def Stab (U : Subgroup G) (μ : G) : Prop := ∀ w ∈ U, μ * w * μ⁻¹ ∈ U
def NormalisesSubgroup₂ (U : Subgroup G) (g : G) : Prop := ∀ w, w ∈ U ↔ g * w * g⁻¹ ∈ U
def IsConjugateTransversal (U : Subgroup G) (μ : G) {I : Type} (t : I → G) : Prop :=
  (∀ i, t i ∈ U) ∧ ∀ w ∈ U, ∃! i, μ⁻¹ * ((t i)⁻¹ * w) * μ ∈ U

theorem stab_mul {U : Subgroup G} {μ μ' : G} (h : Stab U μ) (h' : Stab U μ') : Stab U (μ * μ') := by
  intro w hw
  have := h _ (h' w hw)
  simpa [mul_assoc, mul_inv_rev] using this

theorem nz_stab {U : Subgroup G} {g : G} (h : NormalisesSubgroup₂ U g) : Stab U g := fun w hw => (h w).1 hw

theorem nz_inv {U : Subgroup G} {g : G} (h : NormalisesSubgroup₂ U g) : NormalisesSubgroup₂ U g⁻¹ := fun w => by
  rw [h (g⁻¹ * w * g⁻¹⁻¹)]; simp [mul_assoc]

theorem nz_mul {U : Subgroup G} {g g' : G} (h : NormalisesSubgroup₂ U g) (h' : NormalisesSubgroup₂ U g') : NormalisesSubgroup₂ U (g * g') := fun w => by
  rw [h' w, h (g' * w * g'⁻¹)]; simp [mul_assoc, mul_inv_rev]

theorem nz_iff {U : Subgroup G} {g : G} (h : NormalisesSubgroup₂ U g) (w : G) : w ∈ U ↔ g⁻¹ * w * g ∈ U := by
  have := nz_inv h w; rwa [inv_inv] at this

theorem nz_conj {U : Subgroup G} {g : G} (h : NormalisesSubgroup₂ U g) (w : G) (hw : w ∈ U) : g⁻¹ * w * g ∈ U := (nz_iff h w).1 hw

theorem isConjugateTransversal_mul {U : Subgroup G} {μ μ' : G} {I I' : Type} {t : I → G} {t' : I' → G}
    (hs : Stab U μ) (hs' : Stab U μ') (ht : IsConjugateTransversal U μ t) (ht' : IsConjugateTransversal U μ' t') :
    IsConjugateTransversal U (μ * μ') (fun p : I × I' => t p.1 * (μ * t' p.2 * μ⁻¹)) := by
  refine ⟨fun p => U.mul_mem (ht.1 p.1) (hs _ (ht'.1 p.2)), fun w hw => ?_⟩
  obtain ⟨i, hi, hu⟩ := ht.2 w hw
  obtain ⟨i', hi', hu'⟩ := ht'.2 _ hi
  refine ⟨(i, i'), ?_, ?_⟩
  · have e : (μ * μ')⁻¹ * ((t i * (μ * t' i' * μ⁻¹))⁻¹ * w) * (μ * μ') =
        μ'⁻¹ * ((t' i')⁻¹ * (μ⁻¹ * ((t i)⁻¹ * w) * μ)) * μ' := by group
    simpa only [e] using hi'
  · rintro ⟨k, k'⟩ hk
    have e1 : μ⁻¹ * ((t k)⁻¹ * w) * μ = t' k' * (μ' * ((μ * μ')⁻¹ * ((t k * (μ * t' k' * μ⁻¹))⁻¹ * w) *
        (μ * μ')) * μ'⁻¹) := by group
    have hk1 : k = i := hu k (by show μ⁻¹ * ((t k)⁻¹ * w) * μ ∈ U; rw [e1]; exact U.mul_mem (ht'.1 k') (hs' _ hk))
    subst hk1
    have e2 : (μ * μ')⁻¹ * ((t k * (μ * t' k' * μ⁻¹))⁻¹ * w) * (μ * μ') =
        μ'⁻¹ * ((t' k')⁻¹ * (μ⁻¹ * ((t k)⁻¹ * w) * μ)) * μ' := by group
    have hk2 : k' = i' := hu' k' (by show μ'⁻¹ * ((t' k')⁻¹ * (μ⁻¹ * ((t k)⁻¹ * w) * μ)) * μ' ∈ U; rw [← e2]; exact hk)
    rw [hk2]

theorem isConjugateTransversal_mul_right {U : Subgroup G} {μ k : G} {I : Type} {t : I → G} (ht : IsConjugateTransversal U μ t)
    (hk : ∀ w, w ∈ U ↔ k⁻¹ * w * k ∈ U) : IsConjugateTransversal U (μ * k) t := by
  refine ⟨ht.1, fun w hw => ?_⟩
  have e : ∀ a, (μ * k)⁻¹ * ((t a)⁻¹ * w) * (μ * k) = k⁻¹ * (μ⁻¹ * ((t a)⁻¹ * w) * μ) * k := fun a => by group
  obtain ⟨a, ha, hu⟩ := ht.2 w hw
  exact ⟨a, by beta_reduce; rw [e]; exact (hk _).1 ha, fun b hb => hu b (by beta_reduce at hb ⊢; rw [e] at hb; exact (hk _).2 hb)⟩

theorem isConjugateTransversal_mul_left {U : Subgroup G} {μ g : G} {I : Type} {t : I → G} (ht : IsConjugateTransversal U μ t)
    (hg : ∀ w ∈ U, g⁻¹ * w * g ∈ U) (hc : ∀ a, g * t a = t a * g) : IsConjugateTransversal U (g * μ) t := by
  refine ⟨ht.1, fun w hw => ?_⟩
  have e : ∀ a, (g * μ)⁻¹ * ((t a)⁻¹ * w) * (g * μ) = μ⁻¹ * ((t a)⁻¹ * (g⁻¹ * w * g)) * μ := fun a => by
    have h' : g⁻¹ * (t a)⁻¹ = (t a)⁻¹ * g⁻¹ := by rw [← mul_inv_rev, ← mul_inv_rev, hc]
    calc (g * μ)⁻¹ * ((t a)⁻¹ * w) * (g * μ) = μ⁻¹ * ((g⁻¹ * (t a)⁻¹) * w * g) * μ := by group
      _ = _ := by rw [h']; group
  obtain ⟨a, ha, hu⟩ := ht.2 _ (hg w hw)
  exact ⟨a, by beta_reduce; rw [e]; exact ha, fun b hb => hu b (by beta_reduce at hb ⊢; rw [e] at hb; exact hb)⟩

section sums
variable {A : Type} [AddCommGroup A]

theorem sum_eq_of_isConjugateTransversal {H U : Subgroup G} (hU : U ≤ H) {f : G → A} (hf : ∀ g, ∀ k ∈ H, f (g * k) = f g) {ν : G} {I J : Type}
    [Fintype I] [Fintype J] {t : I → G} {s : J → G} (ht : IsConjugateTransversal U ν t) (hs : IsConjugateTransversal U ν s) (x : G) :
    ∑ i, f (x * (t i * ν)) = ∑ j, f (x * (s j * ν)) := by
  classical
  have ex : ∀ i, ∃! j, ν⁻¹ * ((s j)⁻¹ * t i) * ν ∈ U := fun i => hs.2 _ (ht.1 i)
  let φ : I → J := fun i => (ex i).exists.choose
  have hφ : ∀ i, ν⁻¹ * ((s (φ i))⁻¹ * t i) * ν ∈ U := fun i => (ex i).exists.choose_spec
  have hφu : ∀ i j, ν⁻¹ * ((s j)⁻¹ * t i) * ν ∈ U → j = φ i := fun i j h => (ex i).unique h (hφ i)
  refine Fintype.sum_bijective φ ⟨fun i₁ i₂ h => ?_, fun j => ?_⟩ _ _ fun i => ?_
  · have h1 := hφ i₁
    have h2 := hφ i₂
    rw [h] at h1
    have h3 : ν⁻¹ * ((t i₁)⁻¹ * t i₂) * ν ∈ U := by
      have := U.mul_mem (U.inv_mem h1) h2
      have e : (ν⁻¹ * ((s (φ i₂))⁻¹ * t i₁) * ν)⁻¹ * (ν⁻¹ * ((s (φ i₂))⁻¹ * t i₂) * ν) =
        ν⁻¹ * ((t i₁)⁻¹ * t i₂) * ν := by group
      rwa [e] at this
    have h4 : ν⁻¹ * ((t i₂)⁻¹ * t i₂) * ν ∈ U := by simp
    exact ((ht.2 _ (ht.1 i₂)).unique h3 h4)
  · obtain ⟨i, hi, -⟩ := ht.2 _ (hs.1 j)
    refine ⟨i, (hφu i j ?_).symm⟩
    have := U.inv_mem hi
    have e : (ν⁻¹ * ((t i)⁻¹ * s j) * ν)⁻¹ = ν⁻¹ * ((s j)⁻¹ * t i) * ν := by group
    rwa [e] at this
  · have e : x * (t i * ν) = x * (s (φ i) * ν) * (ν⁻¹ * ((s (φ i))⁻¹ * t i) * ν) := by group
    rw [e, hf _ _ (hU (hφ i))]

theorem sum_transversal_eq_of_normalizes {H U : Subgroup G} (hUH : U ≤ H) {f : G → A} (hf : ∀ g, ∀ k ∈ H, f (g * k) = f g) {ν k : G}
    {I J : Type} [Fintype I] [Fintype J] {t : I → G} {t' : J → G} (ht : IsConjugateTransversal U ν t) (ht' : IsConjugateTransversal U (ν * k) t')
    (hkH : k ∈ H) (hk : NormalisesSubgroup₂ U k) (x : G) :
    ∑ a, f (x * (t a * ν)) = ∑ b, f (x * (t' b * (ν * k))) := by
  have hk' : ∀ w, w ∈ U ↔ (k⁻¹)⁻¹ * w * k⁻¹ ∈ U := fun w => by rw [inv_inv]; exact hk w
  have h2 : IsConjugateTransversal U ν t' := by
    have := isConjugateTransversal_mul_right ht' hk'
    rwa [mul_assoc, mul_inv_cancel, mul_one] at this
  rw [sum_eq_of_isConjugateTransversal hUH hf ht h2 x]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show x * (t' b * (ν * k)) = x * (t' b * ν) * k by group, hf _ _ hkH]

theorem sum_comp {f : G → A} {μ μ' : G} {I J : Type} [Fintype I] [Fintype J] (t : I → G) (t' : J → G) (x : G) :
    ∑ a, ∑ b, f (x * (t a * μ) * (t' b * μ')) = ∑ p : I × J, f (x * ((t p.1 * (μ * t' p.2 * μ⁻¹)) * (μ * μ'))) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1; group

end sums
end TransversalSums
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace EichlerShimuraIwahori
namespace UnipotentRadicalStability
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset DominantCosetRepresentatives DominantDoubleCosetCover DominantHeckeProduct IntegralUnitriangularSubgroup TransversalSums

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m)

theorem mid_mul {g h : Matrix (Fin m) (Fin m) K} (hg : IsUpperUnitriangular₃ m g) (hh : IsUpperUnitriangular₃ m h) :
    (g * h) (iF hi) (succIndex hi) = g (iF hi) (succIndex hi) + h (iF hi) (succIndex hi) := by
  have hpq : iF hi ≠ succIndex hi := fun e => by have := congrArg Fin.val e; simp [iF, succIndex] at this
  rw [Matrix.mul_apply, Fintype.sum_eq_add (iF hi) (succIndex hi) hpq]
  · rw [hg.1, hh.1, one_mul, mul_one, add_comm]
  · intro c hc
    by_cases h1 : c < iF hi
    · rw [hg.2 _ _ h1, zero_mul]
    · have h2 : succIndex hi < c := by
        rw [Fin.lt_def]; rw [Fin.lt_def] at h1
        have h3 : (c : ℕ) ≠ i := fun e => hc.1 (Fin.ext e)
        have h4 : (c : ℕ) ≠ i + 1 := fun e => hc.2 (Fin.ext e)
        simp only [iF, succIndex] at h1 ⊢; omega
      rw [hh.2 _ _ h2, mul_zero]

variable (L) in
def UnitriangularRootVanishing : Subgroup (GL (Fin m) K) where
  carrier := {g | g ∈ IntegralUnitriangular L m ∧ (g : Matrix (Fin m) (Fin m) K) (iF hi) (succIndex hi) = 0}
  mul_mem' {g h} hg hh := ⟨(IntegralUnitriangular L m).mul_mem hg.1 hh.1, by rw [Units.val_mul, mid_mul hi hg.1.1 hh.1.1, hg.2, hh.2, add_zero]⟩
  one_mem' := ⟨(IntegralUnitriangular L m).one_mem, by rw [Units.val_one, Matrix.one_apply_ne]; simp [iF, succIndex, Fin.ext_iff]⟩
  inv_mem' {g} hg := by
    refine ⟨(IntegralUnitriangular L m).inv_mem hg.1, ?_⟩
    have h1 := (IntegralUnitriangular L m).inv_mem hg.1
    have e : ((g : Matrix (Fin m) (Fin m) K) * ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) (iF hi) (succIndex hi) = 0 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_ne]; simp [iF, succIndex, Fin.ext_iff]
    rw [mid_mul hi hg.1.1 h1.1, hg.2, zero_add] at e
    exact e

theorem UZ_le_NO : UnitriangularRootVanishing L hi ≤ IntegralUnitriangular L m := fun _ h => h.1
theorem UZ_le_iwahoriSubgroup : UnitriangularRootVanishing L hi ≤ iwahoriSubgroup L m := fun _ h => integralUnitriangular_le_iwahoriSubgroup h.1

theorem stab_integralUnitriangular (j : ℕ) : Stab (IntegralUnitriangular L m) (uniformizerCocharacter L m j) := by
  intro w hw
  refine ⟨⟨fun a => ?_, fun a b h => ?_⟩, fun a b => ?_⟩
  · rw [conj_lam', hw.1.1 a, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  · rw [conj_lam', hw.1.2 a b h, mul_zero, zero_mul]
  · rw [conj_lam', coe_dL_eq_ite, uniformizerDiagonal_inv]
    rcases lt_trichotomy a b with h | h | h
    · by_cases ha : (a : ℕ) < j
      · by_cases hb : (b : ℕ) < j
        · simp only [ha, hb, if_true]; rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ L.ϖ.ne_zero, one_mul]; exact hw.2 a b
        · simp only [ha, hb, if_true, if_false, mul_one]; exact Subring.mul_mem _ L.ϖ_mem (hw.2 a b)
      · have hb : ¬ (b : ℕ) < j := by rw [Fin.lt_def] at h; omega
        simp only [ha, hb, if_false, one_mul, mul_one]; exact hw.2 a b
    · subst h; rw [hw.1.1 a]; split_ifs <;> simp [mul_inv_cancel₀ L.ϖ.ne_zero, Subring.one_mem]
    · rw [hw.1.2 a b h]; simp [Subring.zero_mem]

theorem stab_unitriangularRootVanishing (j : ℕ) : Stab (UnitriangularRootVanishing L hi) (uniformizerCocharacter L m j) := fun w hw =>
  ⟨stab_integralUnitriangular j w hw.1, by rw [conj_lam', hw.2, mul_zero, zero_mul]⟩

end UnipotentRadicalStability
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace EichlerShimuraIwahori
namespace BlockConjugationStability
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset TwoByTwoBlockEmbedding BlockEmbeddingIwahoriMembership IntegralUnitriangularSubgroup TransversalSums UnipotentRadicalStability

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m)

theorem block_conj_apply (M M' : Matrix (Fin 2) (Fin 2) K) (W : Matrix (Fin m) (Fin m) K) (p q : Fin m) :
    ((emb i M : Matrix (Fin m) (Fin m) K) * W * (emb i M' : Matrix (Fin m) (Fin m) K)) p q =
      (if (q : ℕ) = i then
        (if (p : ℕ) = i then M 0 0 * W (iF hi) (iF hi) + M 0 1 * W (succIndex hi) (iF hi)
          else if (p : ℕ) = i + 1 then M 1 0 * W (iF hi) (iF hi) + M 1 1 * W (succIndex hi) (iF hi) else W p (iF hi)) * M' 0 0 +
        (if (p : ℕ) = i then M 0 0 * W (iF hi) (succIndex hi) + M 0 1 * W (succIndex hi) (succIndex hi)
          else if (p : ℕ) = i + 1 then M 1 0 * W (iF hi) (succIndex hi) + M 1 1 * W (succIndex hi) (succIndex hi) else W p (succIndex hi)) * M' 1 0
      else if (q : ℕ) = i + 1 then
        (if (p : ℕ) = i then M 0 0 * W (iF hi) (iF hi) + M 0 1 * W (succIndex hi) (iF hi)
          else if (p : ℕ) = i + 1 then M 1 0 * W (iF hi) (iF hi) + M 1 1 * W (succIndex hi) (iF hi) else W p (iF hi)) * M' 0 1 +
        (if (p : ℕ) = i then M 0 0 * W (iF hi) (succIndex hi) + M 0 1 * W (succIndex hi) (succIndex hi)
          else if (p : ℕ) = i + 1 then M 1 0 * W (iF hi) (succIndex hi) + M 1 1 * W (succIndex hi) (succIndex hi) else W p (succIndex hi)) * M' 1 1
      else
        (if (p : ℕ) = i then M 0 0 * W (iF hi) q + M 0 1 * W (succIndex hi) q
          else if (p : ℕ) = i + 1 then M 1 0 * W (iF hi) q + M 1 1 * W (succIndex hi) q else W p q)) := by
  rw [emb_right hi, emb_left hi, emb_left hi, emb_left hi]

theorem stab_blk {M M' : Matrix (Fin 2) (Fin 2) K} (h : M * M' = 1) (hM : ∀ x y, M x y ∈ L.O)
    (hM' : ∀ x y, M' x y ∈ L.O) : Stab (UnitriangularRootVanishing L hi) (TwoByTwoBlockEmbedding.mkB m hi M M' h) := by
  intro w hw
  have hMM : ∀ x y, M x 0 * M' 0 y + M x 1 * M' 1 y = (1 : Matrix (Fin 2) (Fin 2) K) x y := fun x y => by
    rw [← h, Matrix.mul_apply, Fin.sum_univ_two]
  set W := (w : Matrix (Fin m) (Fin m) K)
  have hu := hw.1.1
  have hii : W (iF hi) (iF hi) = 1 := hu.1 _
  have hjj : W (succIndex hi) (succIndex hi) = 1 := hu.1 _
  have hij : W (iF hi) (succIndex hi) = 0 := hw.2
  have hji : W (succIndex hi) (iF hi) = 0 := hu.2 _ _ (by rw [Fin.lt_def]; simp [iF, succIndex])
  have hint : hasIntegralEntries₂ L m W := hw.1.2
  have hlow : ∀ p q : Fin m, (q : ℕ) < p → W p q = 0 := fun p q h => hu.2 p q (Fin.lt_def.mpr h)
  have hval : ∀ p q, ((TwoByTwoBlockEmbedding.mkB m hi M M' h * w * (TwoByTwoBlockEmbedding.mkB m hi M M' h)⁻¹ : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K) p q = ((emb i M : Matrix (Fin m) (Fin m) K) * W * (emb i M' : Matrix (Fin m) (Fin m) K)) p q := fun p q => by
    rw [TwoByTwoBlockEmbedding.blockGL_inv]; rfl
  have h00 := hMM 0 0; have h01 := hMM 0 1; have h10 := hMM 1 0; have h11 := hMM 1 1
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h00 h01 h10 h11
  refine ⟨⟨⟨fun a => ?_, fun a b hab => ?_⟩, fun a b => ?_⟩, ?_⟩
  · rw [hval, block_conj_apply hi]
    by_cases ha : (a : ℕ) = i
    · simp only [ha, if_true, hii, hjj, hij, hji]; simpa using h00
    · by_cases ha' : (a : ℕ) = i + 1
      · simp only [ha, ha', if_true, if_false, hii, hjj, hij, hji, show ¬ (i + 1 = i) by omega]; simpa using h11
      · simp only [ha, ha', if_false]; exact hu.1 a
  · have hab' := Fin.lt_def.mp hab
    rw [hval, block_conj_apply hi]
    by_cases hb : (b : ℕ) = i
    · by_cases ha : (a : ℕ) = i + 1
      · simp only [hb, ha, if_true, if_false, show ¬ (i + 1 = i) by omega, hii, hjj, hij, hji]; simpa using h10
      · have ha2 : ¬ (a : ℕ) = i := by omega
        simp only [hb, ha, ha2, if_true, if_false]
        rw [hlow a (iF hi) (by simp [iF]; omega), hlow a (succIndex hi) (by simp [succIndex]; omega)]; simp
    · by_cases hb' : (b : ℕ) = i + 1
      · have ha : ¬ (a : ℕ) = i := by omega
        have ha2 : ¬ (a : ℕ) = i + 1 := by omega
        simp only [hb, hb', ha, ha2, if_true, if_false]
        rw [hlow a (iF hi) (by simp [iF]; omega), hlow a (succIndex hi) (by simp [succIndex]; omega)]; simp
      · simp only [hb, hb', if_false]
        by_cases ha : (a : ℕ) = i
        · simp only [ha, if_true]; rw [hlow (iF hi) b (by simp [iF]; omega), hlow (succIndex hi) b (by simp [succIndex]; omega)]; simp
        · by_cases ha' : (a : ℕ) = i + 1
          · simp only [ha, ha', if_true, if_false]
            rw [hlow (iF hi) b (by simp [iF]; omega), hlow (succIndex hi) b (by simp [succIndex]; omega)]; simp
          · simp only [ha, ha', if_false]; exact hlow a b hab'
  · rw [hval, block_conj_apply hi]
    split_ifs <;> first
      | exact Subring.add_mem _ (Subring.mul_mem _ (Subring.add_mem _ (Subring.mul_mem _ (hM _ _) (hint _ _))
          (Subring.mul_mem _ (hM _ _) (hint _ _))) (hM' _ _)) (Subring.mul_mem _ (Subring.add_mem _
          (Subring.mul_mem _ (hM _ _) (hint _ _)) (Subring.mul_mem _ (hM _ _) (hint _ _))) (hM' _ _))
      | exact Subring.add_mem _ (Subring.mul_mem _ (hint _ _) (hM' _ _)) (Subring.mul_mem _ (hint _ _) (hM' _ _))
      | exact Subring.add_mem _ (Subring.mul_mem _ (hM _ _) (hint _ _)) (Subring.mul_mem _ (hM _ _) (hint _ _))
      | exact hint _ _
  · show ((TwoByTwoBlockEmbedding.mkB m hi M M' h * w * (TwoByTwoBlockEmbedding.mkB m hi M M' h)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
      (iF hi) (succIndex hi) = 0
    rw [hval, block_conj_apply hi]
    have e1 : ((iF hi : Fin m) : ℕ) = i := rfl
    have e2 : ((succIndex hi : Fin m) : ℕ) = i + 1 := rfl
    simp only [e1, e2, if_true, show ¬ (i + 1 = i) by omega, if_false]
    rw [hii, hjj, hij, hji]; simpa using h01

theorem nz_blk {M M' : Matrix (Fin 2) (Fin 2) K} (h : M * M' = 1) (hM : ∀ x y, M x y ∈ L.O)
    (hM' : ∀ x y, M' x y ∈ L.O) : NormalisesSubgroup₂ (UnitriangularRootVanishing L hi) (TwoByTwoBlockEmbedding.mkB m hi M M' h) := fun w =>
  ⟨fun hw => stab_blk hi h hM hM' w hw, fun hw => by
    have := stab_blk hi (mul_eq_one_comm.1 h) hM' hM _ hw
    rw [show TwoByTwoBlockEmbedding.mkB m hi M' M (mul_eq_one_comm.1 h) = (TwoByTwoBlockEmbedding.mkB m hi M M' h)⁻¹ from rfl, inv_inv] at this
    simpa [mul_assoc] using this⟩

end BlockConjugationStability
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace EichlerShimuraIwahori
namespace DominantElementTransversal
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset RankTwoBruhatTerms DominantCosetRepresentatives UpperUnipotentMatrices DominantDoubleCosetCover DominantHeckeProduct IntegralUnitriangularSubgroup TransversalSums UnipotentRadicalStability

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m)

theorem conj_mem_rootVanishing_of_mem_iwahoriSubgroup (j : ℕ) {v : GL (Fin m) K} (hv : v ∈ UnitriangularRootVanishing L hi) (h : (uniformizerCocharacter L m j)⁻¹ * v * uniformizerCocharacter L m j ∈ iwahoriSubgroup L m) :
    (uniformizerCocharacter L m j)⁻¹ * v * uniformizerCocharacter L m j ∈ UnitriangularRootVanishing L hi := by
  refine ⟨⟨⟨fun a => ?_, fun a b hab => ?_⟩, mem_int h⟩, ?_⟩
  · rw [conj_lam, hv.1.1.1 a, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  · rw [conj_lam, hv.1.1.2 a b hab, mul_zero, zero_mul]
  · show ((uniformizerCocharacter L m j)⁻¹ * v * uniformizerCocharacter L m j : GL (Fin m) K) (iF hi) (succIndex hi) = 0
    rw [conj_lam]; rw [hv.2]; simp

theorem blockUnipotent_mem_rootVanishing (j : ℕ) (hj : j ≠ i + 1) {X : Fin m → Fin m → K} (hX : ∀ a b, X a b ∈ L.O) : upG j X ∈ UnitriangularRootVanishing L hi := by
  refine ⟨⟨⟨fun a => ?_, fun a b hab => ?_⟩, mem_int (blockUnipotent_mem_iwahoriSubgroup j hX)⟩, ?_⟩
  · rw [blockUnipotent_val, Matrix.add_apply, Matrix.one_apply_eq]; simp only [upperRightBlock₄, Matrix.of_apply]
    rw [if_neg (fun h => by omega), add_zero]
  · rw [blockUnipotent_val, Matrix.add_apply, cut_low j X a b hab, Matrix.one_apply_ne (ne_of_gt hab), add_zero]
  · show ((upG j X : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) (iF hi) (succIndex hi) = 0
    rw [blockUnipotent_val, Matrix.add_apply, Matrix.one_apply_ne (by simp [iF, succIndex, Fin.ext_iff])]
    simp only [upperRightBlock₄, Matrix.of_apply, iF, succIndex]
    rw [if_neg (fun h => hj (by omega)), add_zero]

theorem transversal_dominant_of_ne_succ (j : ℕ) (hj : j ≠ i + 1) :
    IsConjugateTransversal (UnitriangularRootVanishing L hi) (uniformizerCocharacter L m j) (fun X : Cut m j → L.rep => upG j (toM fun p => (X p : K))) := by
  refine ⟨fun X => blockUnipotent_mem_rootVanishing hi j hj (toM_representative_mem_integers X), fun w hw => ?_⟩
  obtain ⟨X, hX⟩ := exists_rL_inv_mul_mem_iwahori j w (UZ_le_iwahoriSubgroup hi hw)
  have e : ∀ Y : Cut m j → L.rep, (rL L j Y)⁻¹ * (w * uniformizerCocharacter L m j) =
      (uniformizerCocharacter L m j)⁻¹ * ((upG j (toM fun p => (Y p : K)))⁻¹ * w) * uniformizerCocharacter L m j := fun Y => by unfold rL; group
  rw [e] at hX
  have hv : ∀ Y : Cut m j → L.rep, (upG j (toM fun p => (Y p : K)))⁻¹ * w ∈ UnitriangularRootVanishing L hi := fun Y =>
    (UnitriangularRootVanishing L hi).mul_mem ((UnitriangularRootVanishing L hi).inv_mem (blockUnipotent_mem_rootVanishing hi j hj (toM_representative_mem_integers Y))) hw
  refine ⟨X, conj_mem_rootVanishing_of_mem_iwahoriSubgroup hi j (hv X) hX, fun Y hY => ?_⟩
  refine eq_of_inv_mul_representative_mem_iwahoriSubgroup j Y X ?_
  have e2 : (rL L j Y)⁻¹ * rL L j X = ((uniformizerCocharacter L m j)⁻¹ * ((upG j (toM fun p => (Y p : K)))⁻¹ * w) * uniformizerCocharacter L m j) *
      ((uniformizerCocharacter L m j)⁻¹ * ((upG j (toM fun p => (X p : K)))⁻¹ * w) * uniformizerCocharacter L m j)⁻¹ := by unfold rL; group
  rw [e2]
  exact (iwahoriSubgroup L m).mul_mem (UZ_le_iwahoriSubgroup hi hY) ((iwahoriSubgroup L m).inv_mem hX)

end DominantElementTransversal
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
namespace EichlerShimuraIwahori
namespace MiddleEntrySplitting
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset BlockEmbeddingIwahoriMembership RankTwoBruhatTerms DominantCosetRepresentatives UpperUnipotentMatrices DominantDoubleCosetCover DominantHeckeProduct IntegralUnitriangularSubgroup TransversalSums
  UnipotentRadicalStability BlockConjugationStability DominantElementTransversal

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m)

def IsMid (p : Cut m (i + 1)) : Prop := (p.1.1 : ℕ) = i ∧ (p.1.2 : ℕ) = i + 1
abbrev CutAwayMiddle (m i : ℕ) : Type := {p : Cut m (i + 1) // ¬ IsMid p}

open Classical in
def matrixOfCutAwayMiddle (N : CutAwayMiddle m i → K) : Fin m → Fin m → K := fun a b =>
  if h : ((a : ℕ) < i + 1 ∧ i + 1 ≤ (b : ℕ)) ∧ ¬ ((a : ℕ) = i ∧ (b : ℕ) = i + 1) then N ⟨⟨(a, b), h.1⟩, h.2⟩ else 0

def unipotentOfCutAwayMiddle (N : CutAwayMiddle m i → L.rep) : GL (Fin m) K := upG (i + 1) (matrixOfCutAwayMiddle fun p => (N p : K))

open Classical in
def spl : (Cut m (i + 1) → L.rep) ≃ L.rep × (CutAwayMiddle m i → L.rep) where
  toFun X := (X ⟨(iF hi, succIndex hi), by simp [iF, succIndex]⟩, fun p => X p.1)
  invFun p := fun x => if h : IsMid x then p.1 else p.2 ⟨x, h⟩
  left_inv X := by
    funext x
    by_cases h : IsMid x
    · simp only [dif_pos h]; congr 1; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
      · exact h.1.symm
      · exact h.2.symm
    · simp only [dif_neg h]
  right_inv p := by
    obtain ⟨c, N⟩ := p
    have hm : IsMid (⟨(iF hi, succIndex hi), by simp [iF, succIndex]⟩ : Cut m (i + 1)) := ⟨rfl, rfl⟩
    simp only [dif_pos hm, Prod.mk.injEq, true_and]
    funext x; simp only [dif_neg x.2]

theorem toM_eq_matrixOfCutAwayMiddle_add (X : Cut m (i + 1) → L.rep) :
    (toM fun p => (X p : K)) = (matrixOfCutAwayMiddle fun p => ((spl hi X).2 p : K)) + eX i ((spl hi X).1 : K) := by
  funext a b
  simp only [toM, matrixOfCutAwayMiddle, eX, Pi.add_apply, spl, Equiv.coe_fn_mk]
  by_cases h1 : (a : ℕ) < i + 1 ∧ i + 1 ≤ (b : ℕ)
  · by_cases h2 : (a : ℕ) = i ∧ (b : ℕ) = i + 1
    · rw [dif_pos h1, dif_neg (fun h => h.2 h2), if_pos h2, zero_add]
      congr 2; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
      · exact h2.1
      · exact h2.2
    · rw [dif_pos h1, dif_pos ⟨h1, h2⟩, if_neg h2, add_zero]
  · rw [dif_neg h1, dif_neg (fun h => h1 h.1), if_neg (fun h => h1 (by omega)), add_zero]

theorem rL_succ_eq_tZ_mul (X : Cut m (i + 1) → L.rep) :
    rL L (i + 1) X = unipotentOfCutAwayMiddle ((spl hi X).2) * (simpleRootUnipotent i ((spl hi X).1 : K) * uniformizerCocharacter L m (i + 1)) := by
  unfold rL unipotentOfCutAwayMiddle simpleRootUnipotent; rw [toM_eq_matrixOfCutAwayMiddle_add hi X, ← blockUnipotent_mul, mul_assoc]

include hi in
theorem sum_spl {A : Type} [AddCommGroup A] (F : GL (Fin m) K → A) :
    ∑ X : Cut m (i + 1) → L.rep, F (rL L (i + 1) X) =
      ∑ c : L.rep, ∑ N : CutAwayMiddle m i → L.rep, F (unipotentOfCutAwayMiddle N * (simpleRootUnipotent i (c : K) * uniformizerCocharacter L m (i + 1))) := by
  rw [← Fintype.sum_prod_type', ← (spl hi).symm.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [rL_succ_eq_tZ_mul hi, Equiv.apply_symm_apply]

theorem tZ_mem_UZ (N : CutAwayMiddle m i → L.rep) : unipotentOfCutAwayMiddle N ∈ UnitriangularRootVanishing L hi := by
  refine ⟨⟨⟨fun a => ?_, fun a b hab => ?_⟩, mem_int (blockUnipotent_mem_iwahoriSubgroup _ fun a b => ?_)⟩, ?_⟩
  · rw [unipotentOfCutAwayMiddle, blockUnipotent_val, Matrix.add_apply, Matrix.one_apply_eq]; simp only [upperRightBlock₄, Matrix.of_apply]
    rw [if_neg (fun h => by omega), add_zero]
  · rw [unipotentOfCutAwayMiddle, blockUnipotent_val, Matrix.add_apply, cut_low _ _ a b hab, Matrix.one_apply_ne (ne_of_gt hab), add_zero]
  · simp only [matrixOfCutAwayMiddle]; split_ifs
    · exact L.rep_sub _ (N _).2
    · exact Subring.zero_mem _
  · show ((unipotentOfCutAwayMiddle N : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) (iF hi) (succIndex hi) = 0
    rw [unipotentOfCutAwayMiddle, blockUnipotent_val, Matrix.add_apply, Matrix.one_apply_ne (by simp [iF, succIndex, Fin.ext_iff])]
    simp only [upperRightBlock₄, Matrix.of_apply, matrixOfCutAwayMiddle, iF, succIndex]
    split_ifs with h1 h2
    · exact absurd ⟨trivial, trivial⟩ h2.2
    · simp
    · simp

end MiddleEntrySplitting
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
namespace EichlerShimuraIwahori
namespace UnipotentTwistedTransversal
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset TwoByTwoBlockEmbedding BlockEmbeddingIwahoriMembership RankTwoBruhatTerms DominantCosetRepresentatives UpperUnipotentMatrices DominantDoubleCosetCover DominantHeckeProduct IntegralUnitriangularSubgroup TransversalSums
  UnipotentRadicalStability BlockConjugationStability DominantElementTransversal MiddleEntrySplitting

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m)

theorem conj_simpleRootUnipotent_mem_iwahoriSubgroup (z : K) (hz : PiD L z) : (uniformizerCocharacter L m (i + 1))⁻¹ * simpleRootUnipotent i z * uniformizerCocharacter L m (i + 1) ∈ iwahoriSubgroup L m := by
  have hzO := mem_integers_of_uniformizer_dvd hz
  have key : ∀ y : K, PiD L y → hasIntegralEntries₂ L m (((uniformizerCocharacter L m (i + 1))⁻¹ * simpleRootUnipotent i y * uniformizerCocharacter L m (i + 1) : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K) := by
    intro y hy a b
    rw [conj_lam, uniformizerDiagonal_inv, coe_dL_eq_ite]; unfold simpleRootUnipotent; rw [blockUnipotent_val, Matrix.add_apply, upperRightBlock_simpleRoot_apply]
    by_cases hab : a = b
    · subst hab
      have hn : ¬ ((a : ℕ) = i ∧ (a : ℕ) = i + 1) := by omega
      rw [Matrix.one_apply_eq, if_neg hn, add_zero]
      split_ifs <;> simp [mul_inv_cancel₀ L.ϖ.ne_zero, Subring.one_mem]
    · rw [Matrix.one_apply_ne hab, zero_add]
      by_cases h : (a : ℕ) = i ∧ (b : ℕ) = i + 1
      · rw [if_pos h, if_pos (by omega), if_neg (by omega), mul_one]
        have := hy; unfold PiD at this; rw [Units.val_inv_eq_inv_val, mul_comm] at this; exact this
      · rw [if_neg h]; simp [Subring.zero_mem]
  refine mem_iwahoriSubgroup_of_inv_integral _ (key z hz) ?_ ?_
  · have e : ((uniformizerCocharacter L m (i + 1))⁻¹ * simpleRootUnipotent i z * uniformizerCocharacter L m (i + 1))⁻¹ = (uniformizerCocharacter L m (i + 1))⁻¹ * simpleRootUnipotent i (-z) * uniformizerCocharacter L m (i + 1) := by
      rw [← simpleRootUnipotent_inv]; group
    rw [e]; exact key _ (uniformizer_dvd_neg hz)
  · intro a b hab
    rw [conj_lam]; unfold simpleRootUnipotent; rw [blockUnipotent_val, Matrix.add_apply, cut_low _ _ a b hab, Matrix.one_apply_ne (ne_of_gt hab)]
    simp [Subring.zero_mem]

theorem mid_zero {w : GL (Fin m) K} (hw : w ∈ UnitriangularRootVanishing L hi) (X : Cut m (i + 1) → L.rep)
    (h : (uniformizerCocharacter L m (i + 1))⁻¹ * ((upG (i + 1) (toM fun p => (X p : K)))⁻¹ * w) * uniformizerCocharacter L m (i + 1) ∈ iwahoriSubgroup L m) :
    (spl hi X).1 = cZ := by
  apply representative_eq_of_uniformizer_dvd
  have h1 := mem_int h (iF hi) (succIndex hi)
  rw [conj_lam, uniformizerDiagonal_inv, coe_dL_eq_ite, blockUnipotent_inv, Units.val_mul, blockUnipotent_mul_apply] at h1
  have e1 : ((iF hi : Fin m) : ℕ) = i := rfl
  have e2 : ((succIndex hi : Fin m) : ℕ) = i + 1 := rfl
  simp only [e1, e2, show i < i + 1 by omega, if_true, show ¬ (i + 1 < i + 1) by omega, if_false, mul_one] at h1
  have hw0 : (w : Matrix (Fin m) (Fin m) K) (iF hi) (succIndex hi) = 0 := hw.2
  have hs : ∑ c ∈ ColumnsFrom m (i + 1), (-(toM fun p => (X p : K))) (iF hi) c * (w : Matrix (Fin m) (Fin m) K) c (succIndex hi) =
      -(X ⟨(iF hi, succIndex hi), by simp [iF, succIndex]⟩ : K) := by
    rw [Finset.sum_eq_single (succIndex hi)]
    · rw [hw.1.1.1 (succIndex hi), mul_one]
      simp only [Pi.neg_apply, toM]
      rw [dif_pos (by simp [iF, succIndex])]
    · intro c hc hne
      have hc' : i + 1 ≤ (c : ℕ) := by simpa [ColumnsFrom] using hc
      have hgt : succIndex hi < c := by
        rw [Fin.lt_def]; have : (c : ℕ) ≠ i + 1 := fun e => hne (Fin.ext e); rw [e2]; omega
      rw [hw.1.1.2 c (succIndex hi) hgt, mul_zero]
    · intro hn; exact absurd (by simp [ColumnsFrom, succIndex]) hn
  rw [hw0, zero_add, hs] at h1
  unfold PiD
  show ((X ⟨(iF hi, succIndex hi), by simp [iF, succIndex]⟩ : L.rep) : K) * _ ∈ L.O
  rw [Units.val_inv_eq_inv_val, mul_comm]
  have := Subring.neg_mem _ h1; rwa [mul_neg, neg_neg] at this

end UnipotentTwistedTransversal
end EichlerShimuraIwahori

namespace EichlerShimuraIwahori
namespace UnipotentTwistedTransversal
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset TwoByTwoBlockEmbedding BlockEmbeddingIwahoriMembership RankTwoBruhatTerms DominantCosetRepresentatives UpperUnipotentMatrices DominantDoubleCosetCover DominantHeckeProduct IntegralUnitriangularSubgroup TransversalSums
  UnipotentRadicalStability BlockConjugationStability DominantElementTransversal MiddleEntrySplitting
variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m)

theorem transversal_dominant_succ : IsConjugateTransversal (UnitriangularRootVanishing L hi) (uniformizerCocharacter L m (i + 1)) (unipotentOfCutAwayMiddle (L := L) (m := m) (i := i)) := by
  refine ⟨fun N => tZ_mem_UZ hi N, fun w hw => ?_⟩
  obtain ⟨X, hX⟩ := exists_rL_inv_mul_mem_iwahori (i + 1) w (UZ_le_iwahoriSubgroup hi hw)
  have e : (rL L (i + 1) X)⁻¹ * (w * uniformizerCocharacter L m (i + 1)) =
      (uniformizerCocharacter L m (i + 1))⁻¹ * ((upG (i + 1) (toM fun p => (X p : K)))⁻¹ * w) * uniformizerCocharacter L m (i + 1) := by unfold rL; group
  rw [e] at hX
  have hz := mid_zero hi hw X hX
  have hcZ : PiD L ((cZ (L := L) : L.rep) : K) := uniformizer_dvd_zeroRepresentative
  have hsp : rL L (i + 1) X = unipotentOfCutAwayMiddle ((spl hi X).2) * (simpleRootUnipotent i ((cZ (L := L) : L.rep) : K) * uniformizerCocharacter L m (i + 1)) := by
    rw [rL_succ_eq_tZ_mul hi, hz]
  have key : ∀ N : CutAwayMiddle m i → L.rep, (uniformizerCocharacter L m (i + 1))⁻¹ * ((unipotentOfCutAwayMiddle N)⁻¹ * w) * uniformizerCocharacter L m (i + 1) =
      ((uniformizerCocharacter L m (i + 1))⁻¹ * simpleRootUnipotent i ((cZ (L := L) : L.rep) : K) * uniformizerCocharacter L m (i + 1)) *
        ((rL L (i + 1) ((spl hi).symm (cZ, N)))⁻¹ * (w * uniformizerCocharacter L m (i + 1))) := by
    intro N
    rw [show rL L (i + 1) ((spl hi).symm (cZ, N)) = unipotentOfCutAwayMiddle N * (simpleRootUnipotent i ((cZ (L := L) : L.rep) : K) * uniformizerCocharacter L m (i + 1)) by
      rw [rL_succ_eq_tZ_mul hi, Equiv.apply_symm_apply]]
    group
  refine ⟨(spl hi X).2, ?_, fun N hN => ?_⟩
  · refine conj_mem_rootVanishing_of_mem_iwahoriSubgroup hi (i + 1) ((UnitriangularRootVanishing L hi).mul_mem ((UnitriangularRootVanishing L hi).inv_mem (tZ_mem_UZ hi _)) hw) ?_
    rw [key]
    refine (iwahoriSubgroup L m).mul_mem (conj_simpleRootUnipotent_mem_iwahoriSubgroup (m := m) (i := i) _ hcZ) ?_
    rw [show (spl hi).symm (cZ, (spl hi X).2) = X by
      rw [← hz, Prod.mk.eta, Equiv.symm_apply_apply], e]
    exact hX
  ·
    have hN' := UZ_le_iwahoriSubgroup hi hN
    rw [key] at hN'
    have h2 : (rL L (i + 1) ((spl hi).symm (cZ, N)))⁻¹ * (w * uniformizerCocharacter L m (i + 1)) ∈ iwahoriSubgroup L m := by
      have := (iwahoriSubgroup L m).mul_mem ((iwahoriSubgroup L m).inv_mem (conj_simpleRootUnipotent_mem_iwahoriSubgroup (m := m) (i := i) _ hcZ)) hN'
      rwa [← mul_assoc, inv_mul_cancel, one_mul] at this
    have h3 : (rL L (i + 1) X)⁻¹ * (w * uniformizerCocharacter L m (i + 1)) ∈ iwahoriSubgroup L m := by rw [e]; exact hX
    have h4 := eq_of_inv_mul_representative_mem_iwahoriSubgroup (i + 1) _ _ (show (rL L (i + 1) ((spl hi).symm (cZ, N)))⁻¹ * rL L (i + 1) X ∈ iwahoriSubgroup L m by
      have := (iwahoriSubgroup L m).mul_mem h2 ((iwahoriSubgroup L m).inv_mem h3)
      rwa [show (rL L (i + 1) ((spl hi).symm (cZ, N)))⁻¹ * (w * uniformizerCocharacter L m (i + 1)) *
        ((rL L (i + 1) X)⁻¹ * (w * uniformizerCocharacter L m (i + 1)))⁻¹ = (rL L (i + 1) ((spl hi).symm (cZ, N)))⁻¹ * rL L (i + 1) X by group]
        at this)
    have := congrArg (fun Y => (spl hi Y).2) h4
    simpa using this

theorem simpleRootUnipotent_normalizes_rootVanishing (c : K) (hc : c ∈ L.O) : NormalisesSubgroup₂ (UnitriangularRootVanishing L hi) (simpleRootUnipotent (m := m) i c) := by
  rw [simpleRootUnipotent_eq_block hi]
  refine nz_blk hi _ (fun x y => ?_) (fun x y => ?_)
  · fin_cases x <;> fin_cases y <;> simp [hc, Subring.one_mem, Subring.zero_mem]
  · fin_cases x <;> fin_cases y <;> simp [Subring.neg_mem _ hc, Subring.one_mem, Subring.zero_mem]

theorem nz_s : NormalisesSubgroup₂ (UnitriangularRootVanishing L hi) (simpleReflectionGL (K := K) m i) := by
  rw [s_blk hi]
  refine nz_blk hi _ (fun x y => ?_) (fun x y => ?_) <;>
    fin_cases x <;> fin_cases y <;> simp [Subring.one_mem, Subring.zero_mem]

theorem transversal_unipotent_mul_dominant (c : K) (hc : c ∈ L.O) :
    IsConjugateTransversal (UnitriangularRootVanishing L hi) (simpleRootUnipotent i c * uniformizerCocharacter L m (i + 1)) (unipotentOfCutAwayMiddle (L := L) (m := m) (i := i)) :=
  isConjugateTransversal_mul_left (transversal_dominant_succ hi) (fun w hw => nz_conj (simpleRootUnipotent_normalizes_rootVanishing hi c hc) w hw) (fun N => by
    unfold unipotentOfCutAwayMiddle simpleRootUnipotent; rw [blockUnipotent_mul, blockUnipotent_mul, add_comm (eX i c)])

end UnipotentTwistedTransversal
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
namespace EichlerShimuraIwahori
namespace ReflectionDominantCommutation
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset TwoByTwoBlockEmbedding BlockEmbeddingIwahoriMembership RankTwoBruhatTerms HeckeQuadraticRelation DominantCosetRepresentatives DominantDoubleCosetCover IntegralUnitriangularSubgroup TransversalSums
  UnipotentRadicalStability BlockConjugationStability DominantElementTransversal MiddleEntrySplitting UnipotentTwistedTransversal

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m)

theorem isConjugateTransversal_conj {G : Type} [Group G] {U : Subgroup G} {μ g : G} {I : Type} {t : I → G} (hg : NormalisesSubgroup₂ U g)
    (ht : IsConjugateTransversal U μ t) : IsConjugateTransversal U (g * μ) (fun X => g * t X * g⁻¹) := by
  refine ⟨fun X => nz_stab hg _ (ht.1 X), fun w hw => ?_⟩
  have e : ∀ X, (g * μ)⁻¹ * ((g * t X * g⁻¹)⁻¹ * w) * (g * μ) = μ⁻¹ * ((t X)⁻¹ * (g⁻¹ * w * g)) * μ := fun X => by group
  obtain ⟨X, hX, hu⟩ := ht.2 _ (nz_conj hg w hw)
  exact ⟨X, by beta_reduce; rw [e]; exact hX, fun Y hY => hu Y (by beta_reduce at hY; rw [e] at hY; exact hY)⟩

theorem lam_comm_blk (j : ℕ) (hj : j ≠ i + 1) (M M' : Matrix (Fin 2) (Fin 2) K) (h : M * M' = 1) :
    uniformizerCocharacter L m j * mkB m hi M M' h = mkB m hi M M' h * uniformizerCocharacter L m j := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [Units.val_mul, Units.val_mul, blockGL_val₂, lam_eq, diagonalUnitGL_val, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hd : ∀ a b : Fin m, ((a : ℕ) = i ∨ (a : ℕ) = i + 1) → ((b : ℕ) = i ∨ (b : ℕ) = i + 1) →
      dL L j a = dL L j b := by
    intro a b ha hb; unfold dL
    have : ((a : ℕ) < j ↔ (b : ℕ) < j) := by omega
    by_cases h1 : (a : ℕ) < j
    · rw [if_pos h1, if_pos (this.1 h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (this.2 h2))]
  by_cases ha : (a : ℕ) = i ∨ (a : ℕ) = i + 1
  · by_cases hb : (b : ℕ) = i ∨ (b : ℕ) = i + 1
    · rw [hd a b ha hb, mul_comm]
    · have hb1 : ¬ (b : ℕ) = i := fun e => hb (Or.inl e)
      have hb2 : ¬ (b : ℕ) = i + 1 := fun e => hb (Or.inr e)
      have : emb i M a b = 0 := by
        rcases ha with ha | ha
        · simp only [emb, Matrix.of_apply, ha, hb1, hb2, if_true, if_false]
        · simp only [emb, Matrix.of_apply, ha, hb1, hb2, show ¬ (i + 1 = i) by omega, if_true, if_false]
      rw [this, mul_zero, zero_mul]
  · have ha1 : ¬ (a : ℕ) = i := fun e => ha (Or.inl e)
    have ha2 : ¬ (a : ℕ) = i + 1 := fun e => ha (Or.inr e)
    simp only [emb, Matrix.of_apply, ha1, ha2, if_false]
    split_ifs with hab
    · subst hab; rw [mul_comm]
    · rw [mul_zero, zero_mul]

include hi in
theorem lam_comm_s (j : ℕ) (hj : j ≠ i + 1) (c : K) :
    uniformizerCocharacter L m j * (simpleRootUnipotent i c * simpleReflectionGL m i) = (simpleRootUnipotent i c * simpleReflectionGL m i) * uniformizerCocharacter L m j := by
  rw [simpleRootUnipotent_eq_block hi, s_blk hi, blockGL_mul₂, lam_comm_blk hi j hj]

include hi in
theorem reflection_conv_heckeU_comm {A : Type} [CommRing A] (j : ℕ) (hj : j ≠ i + 1) :
    cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) (simpleReflectionGL m i)) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (uniformizerCocharacter L m j)) =
      cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (uniformizerCocharacter L m j)) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (simpleReflectionGL m i)) := by
  funext x
  have hS := rsS (L := L) hi
  have hL := rsL (L := L) (m := m) j
  set F : GL (Fin m) K → A := fun g => doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) 1 (g⁻¹ * x)
  have hF : ∀ g, ∀ k ∈ iwahoriSubgroup L m, F (g * k) = F g := rightInvariant_of_leftInvariant_kernel _ (lInv_doubleCoset_kernel 1) x
  rw [convolution_indK_eq_sum_representatives hS _ (lInv_doubleCoset_kernel _), convolution_indK_eq_sum_representatives hL _ (lInv_doubleCoset_kernel _)]
  have e1 : ∀ c, doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) (uniformizerCocharacter L m j) ((rS (L := L) (m := m) (i := i) c)⁻¹ * x) =
      ∑ X, F (rS (L := L) (m := m) (i := i) c * rL L j X) := by
    intro c; rw [← ind_runit hL, convolution_indK_eq_sum_representatives hL _ (lInv_doubleCoset_kernel 1)]
    exact Finset.sum_congr rfl fun X _ => by simp only [F, mul_inv_rev, mul_assoc]
  have e2 : ∀ X, doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) (simpleReflectionGL m i) ((rL L j X)⁻¹ * x) =
      ∑ c, F (rL L j X * rS (L := L) (m := m) (i := i) c) := by
    intro X; rw [← ind_runit hS, convolution_indK_eq_sum_representatives hS _ (lInv_doubleCoset_kernel 1)]
    exact Finset.sum_congr rfl fun c _ => by simp only [F, mul_inv_rev, mul_assoc]
  rw [Finset.sum_congr rfl fun c _ => e1 c, Finset.sum_congr rfl fun X _ => e2 X]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hcO : (c : K) ∈ L.O := L.rep_sub _ c.2
  set R := rS (L := L) (m := m) (i := i) c with hR
  have hnz : NormalisesSubgroup₂ (UnitriangularRootVanishing L hi) R := nz_mul (simpleRootUnipotent_normalizes_rootVanishing hi _ hcO) (nz_s hi)
  have t1 := isConjugateTransversal_conj hnz (transversal_dominant_of_ne_succ hi j hj)
  have hcomm : uniformizerCocharacter L m j * R = R * uniformizerCocharacter L m j := by rw [hR]; unfold rS; exact lam_comm_s hi j hj _
  have t2 : IsConjugateTransversal (UnitriangularRootVanishing L hi) (R * uniformizerCocharacter L m j) (fun X : Cut m j → L.rep => upG j (toM fun p => (X p : K))) := by
    rw [← hcomm]; exact isConjugateTransversal_mul_right (transversal_dominant_of_ne_succ (L := L) hi j hj) (fun w => nz_iff hnz w)
  have e3 : ∀ X, R * rL L j X = (R * upG j (toM fun p => (X p : K)) * R⁻¹) * (R * uniformizerCocharacter L m j) := fun X => by
    unfold rL; simp only [mul_assoc, inv_mul_cancel_left]
  have e4 : ∀ X, rL L j X * R = upG j (toM fun p => (X p : K)) * (R * uniformizerCocharacter L m j) := fun X => by
    unfold rL; rw [mul_assoc, hcomm]
  have := sum_eq_of_isConjugateTransversal (UZ_le_iwahoriSubgroup hi) hF t1 t2 1
  simp only [one_mul] at this
  rw [Finset.sum_congr rfl fun X _ => congrArg F (e3 X), Finset.sum_congr rfl fun X _ => congrArg F (e4 X)]
  exact this

end ReflectionDominantCommutation
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
namespace EichlerShimuraIwahori
namespace BiinvariantKernelConvolution
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset TwoByTwoBlockEmbedding BlockEmbeddingIwahoriMembership RankTwoBruhatTerms HeckeQuadraticRelation DominantCosetRepresentatives DominantDoubleCosetCover IntegralUnitriangularSubgroup TransversalSums
  UnipotentRadicalStability BlockConjugationStability DominantElementTransversal MiddleEntrySplitting UnipotentTwistedTransversal ReflectionDominantCommutation

section abs
variable {G : Type} [Group G] {A : Type} [CommRing A] {H : Subgroup G}

theorem isLeftInvariantKernel_convolution {f ψ : G → A} (hf : ∀ a ∈ H, ∀ b ∈ H, ∀ x, f (a * x * b) = f x) (hψ : IsLeftInvariantKernel H ψ) :
    IsLeftInvariantKernel H (cosetKernelConvolution₂ H f ψ) := by
  intro k hk x
  unfold cosetKernelConvolution₂
  have e : ∀ y : G ⧸ H, f (k • y).out * ψ ((k • y).out⁻¹ * (k * x)) = f y.out * ψ (y.out⁻¹ * x) := by
    intro y
    have h1 : ((k * y.out : G) : G ⧸ H) = k • y := by
      conv_rhs => rw [← QuotientGroup.out_eq' y]
      rfl
    have h2 : (k * y.out)⁻¹ * (k • y).out ∈ H := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq', h1]
    set h := (k * y.out)⁻¹ * (k • y).out
    have e1 : (k • y).out = k * y.out * h := by simp only [h]; group
    rw [e1, hf k hk h h2, show (k * y.out * h)⁻¹ * (k * x) = h⁻¹ * (y.out⁻¹ * x) by group, hψ _ (H.inv_mem h2)]
  rw [← finsum_comp_equiv (MulAction.toPerm k : Equiv.Perm (G ⧸ H))]
  exact finsum_congr fun y => e y

theorem doubleCosetIndicator_biinvariant (g : G) : ∀ a ∈ H, ∀ b ∈ H, ∀ x, doubleCosetIndicator₃ (A := A) H g (a * x * b) = doubleCosetIndicator₃ H g x :=
  (IwahoriKernelFiniteness.goodInd H g).1

end abs

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m)

abbrev bD (L : DiscretelyValuedFieldData K) : Matrix (Fin 2) (Fin 2) K := !![(L.ϖ : K), 0; 0, 1]
abbrev bD' (L : DiscretelyValuedFieldData K) : Matrix (Fin 2) (Fin 2) K := !![(L.ϖ : K)⁻¹, 0; 0, 1]
abbrev bP (L : DiscretelyValuedFieldData K) : Matrix (Fin 2) (Fin 2) K := !![(L.ϖ : K), 0; 0, (L.ϖ : K)]
abbrev bP' (L : DiscretelyValuedFieldData K) : Matrix (Fin 2) (Fin 2) K := !![(L.ϖ : K)⁻¹, 0; 0, (L.ϖ : K)⁻¹]
theorem bD_mul_inv : bD L * bD' L = 1 := by
  rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp [mul_inv_cancel₀ L.ϖ.ne_zero]
theorem bP_mul_inverse_eq_one : bP L * bP' L = 1 := by
  rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp [mul_inv_cancel₀ L.ϖ.ne_zero]

theorem lam_split : uniformizerCocharacter L m (i + 1) = uniformizerCocharacter L m i * mkB m hi (bD L) (bD' L) bD_mul_inv := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [Units.val_mul, blockGL_val₂, lam_eq, lam_eq, diagonalUnitGL_val, diagonalUnitGL_val, Matrix.diagonal_mul]
  simp only [Matrix.diagonal_apply, emb, Matrix.of_apply, dL]
  by_cases hab : a = b
  · subst hab
    by_cases ha : (a : ℕ) = i
    · simp [ha]
    · by_cases ha' : (a : ℕ) = i + 1
      · simp [ha', show ¬ (i + 1 = i) by omega]
      · simp only [ha, ha', if_true, if_false]
        by_cases h3 : (a : ℕ) < i
        · rw [if_pos (by omega), if_pos h3]; simp
        · rw [if_neg (by omega), if_neg h3]; simp
  · rw [if_neg hab, if_neg hab]
    by_cases ha : (a : ℕ) = i
    · have hb : ¬ (b : ℕ) = i := fun e => hab (Fin.ext (by omega))
      simp only [ha, hb, if_true, if_false]; split_ifs <;> first | (exfalso; omega) | simp
    · by_cases ha' : (a : ℕ) = i + 1
      · have hb : ¬ (b : ℕ) = i + 1 := fun e => hab (Fin.ext (by omega))
        simp only [ha, ha', hb, if_true, if_false]; split_ifs <;> first | (exfalso; omega) | simp
      · simp [ha, ha', hab]

end BiinvariantKernelConvolution
end EichlerShimuraIwahori

namespace EichlerShimuraIwahori
namespace BiinvariantKernelConvolution
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset TwoByTwoBlockEmbedding BlockEmbeddingIwahoriMembership RankTwoBruhatTerms HeckeQuadraticRelation DominantCosetRepresentatives DominantDoubleCosetCover IntegralUnitriangularSubgroup TransversalSums
  UnipotentRadicalStability BlockConjugationStability DominantElementTransversal MiddleEntrySplitting UnipotentTwistedTransversal ReflectionDominantCommutation
variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m)

theorem lam_split2 (hi2 : i + 2 ≤ m) : uniformizerCocharacter L m (i + 2) = uniformizerCocharacter L m i * mkB m hi (bP L) (bP' L) bP_mul_inverse_eq_one := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [Units.val_mul, blockGL_val₂, lam_eq, lam_eq, diagonalUnitGL_val, diagonalUnitGL_val, Matrix.diagonal_mul]
  simp only [Matrix.diagonal_apply, emb, Matrix.of_apply, dL]
  by_cases hab : a = b
  · subst hab
    by_cases ha : (a : ℕ) = i
    · simp [ha]
    · by_cases ha' : (a : ℕ) = i + 1
      · simp [ha', show ¬ (i + 1 = i) by omega]
      · simp only [ha, ha', if_true, if_false]
        by_cases h3 : (a : ℕ) < i
        · rw [if_pos (by omega), if_pos h3]; simp
        · rw [if_neg (by omega), if_neg h3]; simp
  · rw [if_neg hab, if_neg hab]
    by_cases ha : (a : ℕ) = i
    · have hb : ¬ (b : ℕ) = i := fun e => hab (Fin.ext (by omega))
      simp only [ha, hb, if_true, if_false]; split_ifs <;> first | (exfalso; omega) | simp
    · by_cases ha' : (a : ℕ) = i + 1
      · have hb : ¬ (b : ℕ) = i + 1 := fun e => hab (Fin.ext (by omega))
        simp only [ha, ha', hb, if_true, if_false]; split_ifs <;> first | (exfalso; omega) | simp
      · simp [ha, ha', hab]

theorem blockGL_congr {M N M' N' : Matrix (Fin 2) (Fin 2) K} (h : M * M' = 1) (h' : N * N' = 1) (e : M = N) :
    mkB m hi M M' h = mkB m hi N N' h' := Units.ext (by rw [blockGL_val₂, blockGL_val₂, e])

theorem uniformizerCocharacter_comm_blockGL (M M' : Matrix (Fin 2) (Fin 2) K) (h : M * M' = 1) :
    uniformizerCocharacter L m i * mkB m hi M M' h = mkB m hi M M' h * uniformizerCocharacter L m i := lam_comm_blk hi i (by omega) M M' h

end BiinvariantKernelConvolution
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
namespace EichlerShimuraIwahori
namespace TripleConvolutionFolding
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset TwoByTwoBlockEmbedding BlockEmbeddingIwahoriMembership RankTwoBruhatTerms HeckeQuadraticCount HeckeQuadraticRelation DominantCosetRepresentatives DominantDoubleCosetCover IntegralUnitriangularSubgroup TransversalSums
  UnipotentRadicalStability BlockConjugationStability DominantElementTransversal MiddleEntrySplitting UnipotentTwistedTransversal ReflectionDominantCommutation BiinvariantKernelConvolution

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m)

theorem blockGL_mul_left_comm (M M' : Matrix (Fin 2) (Fin 2) K) (h : M * M' = 1) (Y : GL (Fin m) K) :
    mkB m hi M M' h * (uniformizerCocharacter L m i * Y) = uniformizerCocharacter L m i * (mkB m hi M M' h * Y) := by
  rw [← mul_assoc, ← uniformizerCocharacter_comm_blockGL hi, mul_assoc]

theorem foldB (M M' N N' : Matrix (Fin 2) (Fin 2) K) (h : M * M' = 1) (h' : N * N' = 1) (Y : GL (Fin m) K) :
    mkB m hi M M' h * (mkB m hi N N' h' * Y) = mkB m hi (M * N) (N' * M')
      (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc N, h', Matrix.one_mul, h]) * Y := by
  rw [← mul_assoc, blockGL_mul₂]

def mU (L : DiscretelyValuedFieldData K) (m i : ℕ) (a : K) : GL (Fin m) K := simpleRootUnipotent i a * uniformizerCocharacter L m (i + 1)
def wS (m i : ℕ) (c : K) : GL (Fin m) K := simpleRootUnipotent i c * simpleReflectionGL m i

theorem mU_blk (a : K) : mU L m i a = uniformizerCocharacter L m i * mkB m hi (bU a * bD L) (bD' L * bU (-a))
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (bD L), bD_mul_inv, Matrix.one_mul, bU_mul_bU_neg]) := by
  unfold mU; rw [simpleRootUnipotent_eq_block hi, lam_split hi, ← mul_assoc, ← uniformizerCocharacter_comm_blockGL hi, mul_assoc, blockGL_mul₂]

theorem wS_eq_mkB (c : K) : wS m i c = mkB (K := K) m hi (bU c * bS) (bS * bU (-c))
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc bS, bS_mul_self, Matrix.one_mul, bU_mul_bU_neg]) := by
  unfold wS; rw [simpleRootUnipotent_eq_block hi, s_blk hi, blockGL_mul₂]

def M3 (L : DiscretelyValuedFieldData K) (a c b : K) : Matrix (Fin 2) (Fin 2) K :=
  !![(L.ϖ : K) * ((L.ϖ : K) * c + a), ((L.ϖ : K) * c + a) * b + L.ϖ; (L.ϖ : K), b]
def M2 (L : DiscretelyValuedFieldData K) (a d : K) : Matrix (Fin 2) (Fin 2) K := !![(L.ϖ : K) ^ 2, (L.ϖ : K) * d + a; 0, 1]
def UniformiserMatrixTwo (L : DiscretelyValuedFieldData K) (a : K) : Matrix (Fin 2) (Fin 2) K := !![(L.ϖ : K) * a, L.ϖ; L.ϖ, 0]

theorem M3_eq (a c b : K) : bU a * bD L * (bU c * bS) * (bU b * bD L) = M3 L a c b := by
  simp only [bU, bD, bS, M3, Matrix.mul_fin_two]; congr 1 <;> ring

theorem M2_eq (a d : K) : bU a * bD L * (bU d * bD L) = M2 L a d := by
  simp only [bU, bD, M2, Matrix.mul_fin_two]; congr 1 <;> ring

theorem bP_mul_bU_mul_bS (a : K) : bP L * (bU a * bS) = UniformiserMatrixTwo L a := by
  simp only [bU, bP, bS, UniformiserMatrixTwo, Matrix.mul_fin_two]; congr 1 <;> ring

def blk (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0) : GL (Fin m) K :=
  mkB m hi M M⁻¹ (Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM))

theorem blk_val (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0) :
    ((blk hi M hM : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = emb i M := rfl

theorem det_M3_ne_zero (a c b : K) : (M3 L a c b).det ≠ 0 := by
  rw [Matrix.det_fin_two]; simp only [M3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
  have : (L.ϖ : K) * ((L.ϖ : K) * c + a) * b - (((L.ϖ : K) * c + a) * b + L.ϖ) * L.ϖ = -((L.ϖ : K) ^ 2) := by ring
  rw [this]; exact neg_ne_zero.mpr (pow_ne_zero _ L.ϖ.ne_zero)

theorem det_M2_ne_zero (a d : K) : (M2 L a d).det ≠ 0 := by
  rw [Matrix.det_fin_two]; simp only [M2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
  rw [mul_one, mul_zero, sub_zero]; exact pow_ne_zero _ L.ϖ.ne_zero

theorem det_uniformiserMatrixTwo_ne_zero (a : K) : (UniformiserMatrixTwo L a).det ≠ 0 := by
  rw [Matrix.det_fin_two]; simp only [UniformiserMatrixTwo, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
  rw [mul_zero, zero_sub]; exact neg_ne_zero.mpr (mul_ne_zero L.ϖ.ne_zero L.ϖ.ne_zero)

theorem w3_blk (a c b : K) : mU L m i a * wS m i c * mU L m i b =
    uniformizerCocharacter L m i * (uniformizerCocharacter L m i * blk hi (M3 L a c b) (det_M3_ne_zero a c b)) := by
  rw [mU_blk hi, wS_eq_mkB hi, mU_blk hi]
  simp only [mul_assoc, blockGL_mul_left_comm hi, foldB hi]
  rw [blockGL_mul₂]
  congr 2
  apply Units.ext; rw [blockGL_val₂, blk_val, ← M3_eq]; simp only [Matrix.mul_assoc]

theorem w2_blk (a d : K) : mU L m i a * mU L m i d = uniformizerCocharacter L m i * (uniformizerCocharacter L m i * blk hi (M2 L a d) (det_M2_ne_zero a d)) := by
  rw [mU_blk hi, mU_blk hi]
  simp only [mul_assoc, blockGL_mul_left_comm hi, foldB hi]
  rw [blockGL_mul₂]
  congr 2
  apply Units.ext; rw [blockGL_val₂, blk_val, ← M2_eq]

theorem uniformizerCocharacter_word_eq_block (a : K) : uniformizerCocharacter L m i * (uniformizerCocharacter L m (i + 2) * wS m i a) =
    uniformizerCocharacter L m i * (uniformizerCocharacter L m i * blk hi (UniformiserMatrixTwo L a) (det_uniformiserMatrixTwo_ne_zero a)) := by
  rw [lam_split2 hi (by omega), wS_eq_mkB hi]
  simp only [mul_assoc, blockGL_mul_left_comm hi, foldB hi]
  rw [blockGL_mul₂]
  congr 2
  apply Units.ext; rw [blockGL_val₂, blk_val, ← bP_mul_bU_mul_bS]

end TripleConvolutionFolding
end EichlerShimuraIwahori

namespace EichlerShimuraIwahori
namespace TripleConvolutionFolding
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset TwoByTwoBlockEmbedding BlockEmbeddingIwahoriMembership RankTwoBruhatTerms HeckeQuadraticCount HeckeQuadraticRelation DominantCosetRepresentatives DominantDoubleCosetCover IntegralUnitriangularSubgroup TransversalSums
  UnipotentRadicalStability BlockConjugationStability DominantElementTransversal MiddleEntrySplitting UnipotentTwistedTransversal ReflectionDominantCommutation BiinvariantKernelConvolution
variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m)

def k0 (L : DiscretelyValuedFieldData K) (c z : K) : Matrix (Fin 2) (Fin 2) K := !![1, z * (L.ϖ : K)⁻¹; (L.ϖ : K) * c, 1 + c * z]
def k0' (L : DiscretelyValuedFieldData K) (c z : K) : Matrix (Fin 2) (Fin 2) K := !![1 + c * z, -(z * (L.ϖ : K)⁻¹); -((L.ϖ : K) * c), 1]
def k1 (L : DiscretelyValuedFieldData K) (c d b : K) : Matrix (Fin 2) (Fin 2) K :=
  !![c - d, ((c - d) * b + 1) * (L.ϖ : K)⁻¹; (L.ϖ : K), b]
def k1' (L : DiscretelyValuedFieldData K) (c d b : K) : Matrix (Fin 2) (Fin 2) K :=
  !![-b, ((c - d) * b + 1) * (L.ϖ : K)⁻¹; (L.ϖ : K), d - c]

theorem k0_inv (c z : K) : k0 L c z * k0' L c z = 1 := by
  have hp := L.ϖ.ne_zero
  rw [Matrix.one_fin_two]; simp only [k0, k0', Matrix.mul_fin_two]; congr 1 <;> field_simp <;> ring

theorem k1_inv (c d b : K) : k1 L c d b * k1' L c d b = 1 := by
  have hp := L.ϖ.ne_zero
  rw [Matrix.one_fin_two]; simp only [k1, k1', Matrix.mul_fin_two]; congr 1 <;> field_simp <;> ring

theorem uniformiserMatrixTwo_mul_eq (a c z : K) : UniformiserMatrixTwo L a * k0 L c z = M3 L a c z := by
  have hp := L.ϖ.ne_zero
  simp only [UniformiserMatrixTwo, k0, M3, Matrix.mul_fin_two]; congr 1 <;> field_simp <;> ring

theorem iwahori_matrix_product_eq (a c d b : K) : M2 L a d * k1 L c d b = M3 L a c b := by
  have hp := L.ϖ.ne_zero
  ext x y; fin_cases x <;> fin_cases y <;> simp [M2, k1, M3, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem w3_R (a c z : K) : mU L m i a * wS m i c * mU L m i z =
    uniformizerCocharacter L m i * (uniformizerCocharacter L m (i + 2) * wS m i a) * mkB m hi (k0 L c z) (k0' L c z) (k0_inv c z) := by
  rw [w3_blk hi, uniformizerCocharacter_word_eq_block hi, mul_assoc, mul_assoc]
  congr 2
  apply Units.ext; rw [Units.val_mul, blk_val, blk_val, blockGL_val₂, emb_mul hi, uniformiserMatrixTwo_mul_eq]

theorem w3_2 (a c d b : K) : mU L m i a * wS m i c * mU L m i b =
    mU L m i a * mU L m i d * mkB m hi (k1 L c d b) (k1' L c d b) (k1_inv c d b) := by
  rw [w3_blk hi, w2_blk hi, mul_assoc, mul_assoc]
  congr 2
  apply Units.ext; rw [Units.val_mul, blk_val, blk_val, blockGL_val₂, emb_mul hi, iwahori_matrix_product_eq]

end TripleConvolutionFolding
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
namespace EichlerShimuraIwahori
namespace ConvolutionExpansion
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset HeckeQuadraticRelation DominantCosetRepresentatives DominantDoubleCosetCover DominantHeckeProduct BiinvariantKernelConvolution

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m) {A : Type} [CommRing A]

def RightInvariantFunctionOfPoint (L : DiscretelyValuedFieldData K) (m : ℕ) (A : Type) [CommRing A] (x : GL (Fin m) K) : GL (Fin m) K → A :=
  fun g => doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) 1 (g⁻¹ * x)

theorem Fx_mul_iwahori (x : GL (Fin m) K) : ∀ g, ∀ k ∈ iwahoriSubgroup L m, RightInvariantFunctionOfPoint L m A x (g * k) = RightInvariantFunctionOfPoint L m A x g :=
  rightInvariant_of_leftInvariant_kernel _ (lInv_doubleCoset_kernel 1) x

theorem ind_sum {g : GL (Fin m) K} {ι : Type} [Fintype ι] {r : ι → GL (Fin m) K} (hR : IsDoubleCosetRepresentatives₂ (iwahoriSubgroup L m) g r) (y : GL (Fin m) K) :
    doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) g y = ∑ c, doubleCosetIndicator₃ (iwahoriSubgroup L m) 1 ((r c)⁻¹ * y) := by
  rw [← ind_runit hR, convolution_indK_eq_sum_representatives hR _ (lInv_doubleCoset_kernel 1)]

include hi in
theorem expand1 (x : GL (Fin m) K) :
    cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) (uniformizerCocharacter L m (i + 1)))
      (cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (simpleReflectionGL m i)) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (uniformizerCocharacter L m (i + 1)))) x =
    ∑ X, ∑ c, ∑ Y, RightInvariantFunctionOfPoint L m A x (rL L (i + 1) X * rS (L := L) (m := m) (i := i) c * rL L (i + 1) Y) := by
  rw [convolution_indK_eq_sum_representatives (rsL (i + 1)) _ (isLeftInvariantKernel_convolution (doubleCosetIndicator_biinvariant _) (lInv_doubleCoset_kernel _))]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [convolution_indK_eq_sum_representatives (rsS hi) _ (lInv_doubleCoset_kernel _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ind_sum (rsL (i + 1))]
  refine Finset.sum_congr rfl fun Y _ => ?_
  simp only [RightInvariantFunctionOfPoint, mul_inv_rev, mul_assoc]

theorem expand2 (x : GL (Fin m) K) :
    cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) (uniformizerCocharacter L m (i + 1))) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (uniformizerCocharacter L m (i + 1))) x =
    ∑ X, ∑ Y, RightInvariantFunctionOfPoint L m A x (rL L (i + 1) X * rL L (i + 1) Y) := by
  rw [convolution_indK_eq_sum_representatives (rsL (i + 1)) _ (lInv_doubleCoset_kernel _)]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [ind_sum (rsL (i + 1))]
  refine Finset.sum_congr rfl fun Y _ => ?_
  simp only [RightInvariantFunctionOfPoint, mul_inv_rev, mul_assoc]

include hi in
theorem expand3 (x : GL (Fin m) K) :
    cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) (uniformizerCocharacter L m i * uniformizerCocharacter L m (i + 2))) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (simpleReflectionGL m i)) x =
    ∑ X1, ∑ X2, ∑ c, RightInvariantFunctionOfPoint L m A x (rL L i X1 * rL L (i + 2) X2 * rS (L := L) (m := m) (i := i) c) := by
  rw [convolution_indK_eq_sum_representatives (dominant_representatives_mul i (i + 2)) _ (lInv_doubleCoset_kernel _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun X1 _ => Finset.sum_congr rfl fun X2 _ => ?_
  rw [ind_sum (rsS hi)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [RightInvariantFunctionOfPoint, mul_inv_rev, mul_assoc]

end ConvolutionExpansion
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
namespace EichlerShimuraIwahori
namespace RankTwoCosetSums
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset TwoByTwoBlockEmbedding BlockEmbeddingIwahoriMembership RankTwoBruhatTerms HeckeQuadraticCount HeckeQuadraticRelation DominantCosetRepresentatives DominantDoubleCosetCover DominantHeckeProduct IntegralUnitriangularSubgroup
  TransversalSums UnipotentRadicalStability BlockConjugationStability DominantElementTransversal MiddleEntrySplitting UnipotentTwistedTransversal ReflectionDominantCommutation BiinvariantKernelConvolution TripleConvolutionFolding

def Q3 {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m i : ℕ) {A : Type} [AddCommGroup A] (F : GL (Fin m) K → A) (a c b : K) : A := ∑ N : CutAwayMiddle m i → L.rep, ∑ N' : CutAwayMiddle m i → L.rep,
  F (unipotentOfCutAwayMiddle N * mU L m i a * wS m i c * (unipotentOfCutAwayMiddle N' * mU L m i b))
def Q2 {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m i : ℕ) {A : Type} [AddCommGroup A] (F : GL (Fin m) K → A) (a d : K) : A := ∑ N : CutAwayMiddle m i → L.rep, ∑ N' : CutAwayMiddle m i → L.rep, F (unipotentOfCutAwayMiddle N * mU L m i a * (unipotentOfCutAwayMiddle N' * mU L m i d))
def RepresentativeDoubleSum {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m i : ℕ) {A : Type} [AddCommGroup A] (F : GL (Fin m) K → A) (a : K) : A := ∑ X1 : Cut m i → L.rep, ∑ X2 : Cut m (i + 2) → L.rep, F (rL L i X1 * rL L (i + 2) X2 * wS m i a)

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m) {A : Type} [AddCommGroup A]
  {F : GL (Fin m) K → A}

theorem nzS (c : K) (hc : c ∈ L.O) : NormalisesSubgroup₂ (UnitriangularRootVanishing L hi) (wS m i c) := nz_mul (simpleRootUnipotent_normalizes_rootVanishing hi c hc) (nz_s hi)
theorem stab_mU (a : K) (ha : a ∈ L.O) : Stab (UnitriangularRootVanishing L hi) (mU L m i a) :=
  stab_mul (nz_stab (simpleRootUnipotent_normalizes_rootVanishing hi a ha)) (stab_unitriangularRootVanishing hi (i + 1))

theorem exists_trv_Q3_eq_sum (a c b : K) (ha : a ∈ L.O) (hc : c ∈ L.O) (hb : b ∈ L.O) :
    ∃ T : (CutAwayMiddle m i → L.rep) × (CutAwayMiddle m i → L.rep) → GL (Fin m) K,
      IsConjugateTransversal (UnitriangularRootVanishing L hi) (mU L m i a * wS m i c * mU L m i b) T ∧
      Q3 L m i F a c b = ∑ p, F (1 * (T p * (mU L m i a * wS m i c * mU L m i b))) := by
  refine ⟨_, isConjugateTransversal_mul (stab_mul (stab_mU hi a ha) (nz_stab (nzS hi c hc))) (stab_mU hi b hb)
    (isConjugateTransversal_mul_right (transversal_unipotent_mul_dominant hi a ha) (fun w => nz_iff (nzS hi c hc) w)) (transversal_unipotent_mul_dominant hi b hb), ?_⟩
  rw [Q3, ← sum_comp]
  refine Finset.sum_congr rfl fun N _ => Finset.sum_congr rfl fun N' _ => ?_
  congr 1; group

theorem exists_trv_Q2_eq_sum (a d : K) (ha : a ∈ L.O) (hd : d ∈ L.O) :
    ∃ T : (CutAwayMiddle m i → L.rep) × (CutAwayMiddle m i → L.rep) → GL (Fin m) K,
      IsConjugateTransversal (UnitriangularRootVanishing L hi) (mU L m i a * mU L m i d) T ∧
      Q2 L m i F a d = ∑ p, F (1 * (T p * (mU L m i a * mU L m i d))) := by
  refine ⟨_, isConjugateTransversal_mul (stab_mU hi a ha) (stab_mU hi d hd) (transversal_unipotent_mul_dominant hi a ha) (transversal_unipotent_mul_dominant hi d hd), ?_⟩
  rw [Q2, ← sum_comp]
  refine Finset.sum_congr rfl fun N _ => Finset.sum_congr rfl fun N' _ => ?_
  congr 1; group

theorem exists_trv_QR_eq_sum (a : K) (ha : a ∈ L.O) :
    ∃ T : (Cut m i → L.rep) × (Cut m (i + 2) → L.rep) → GL (Fin m) K,
      IsConjugateTransversal (UnitriangularRootVanishing L hi) (uniformizerCocharacter L m i * (uniformizerCocharacter L m (i + 2) * wS m i a)) T ∧
      RepresentativeDoubleSum L m i F a = ∑ p, F (1 * (T p * (uniformizerCocharacter L m i * (uniformizerCocharacter L m (i + 2) * wS m i a)))) := by
  refine ⟨_, isConjugateTransversal_mul (stab_unitriangularRootVanishing hi i) (stab_mul (stab_unitriangularRootVanishing hi (i + 2)) (nz_stab (nzS hi a ha)))
    (transversal_dominant_of_ne_succ hi i (by omega)) (isConjugateTransversal_mul_right (transversal_dominant_of_ne_succ hi (i + 2) (by omega)) (fun w => nz_iff (nzS hi a ha) w)), ?_⟩
  rw [RepresentativeDoubleSum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun X1 _ => Finset.sum_congr rfl fun X2 _ => ?_
  congr 1; unfold rL; group

end RankTwoCosetSums
end EichlerShimuraIwahori

namespace EichlerShimuraIwahori
namespace RankTwoCosetSums
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset TwoByTwoBlockEmbedding BlockEmbeddingIwahoriMembership RankTwoBruhatTerms HeckeQuadraticCount HeckeQuadraticRelation DominantCosetRepresentatives DominantDoubleCosetCover DominantHeckeProduct IntegralUnitriangularSubgroup
  TransversalSums UnipotentRadicalStability BlockConjugationStability DominantElementTransversal MiddleEntrySplitting UnipotentTwistedTransversal ReflectionDominantCommutation BiinvariantKernelConvolution TripleConvolutionFolding
variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m) {A : Type} [AddCommGroup A]
  {F : GL (Fin m) K → A}

theorem invϖ (z : K) (hz : PiD L z) : z * (L.ϖ : K)⁻¹ ∈ L.O := by
  have := hz; unfold PiD at this; rwa [Units.val_inv_eq_inv_val] at this

include hi in
theorem eq_representativeDoubleSum_of_uniformizer_dvd (hF : ∀ g, ∀ k ∈ iwahoriSubgroup L m, F (g * k) = F g) (a c z : K) (ha : a ∈ L.O) (hc : c ∈ L.O)
    (hz : PiD L z) : Q3 L m i F a c z = RepresentativeDoubleSum L m i F a := by
  have hzO := mem_integers_of_uniformizer_dvd hz
  obtain ⟨T, hT, e⟩ := exists_trv_Q3_eq_sum (F := F) hi a c z ha hc hzO
  obtain ⟨T', hT', e'⟩ := exists_trv_QR_eq_sum (F := F) hi a ha
  have hk : ∀ x y, k0 L c z x y ∈ L.O := fun x y => by
    fin_cases x <;> fin_cases y <;> simp [k0, Subring.one_mem, invϖ z hz, Subring.mul_mem _ L.ϖ_mem hc,
      Subring.add_mem _ (Subring.one_mem _) (Subring.mul_mem _ hc hzO)]
  have hk' : ∀ x y, k0' L c z x y ∈ L.O := fun x y => by
    fin_cases x <;> fin_cases y <;> simp [k0', Subring.one_mem, Subring.neg_mem _ (invϖ z hz),
      Subring.neg_mem _ (Subring.mul_mem _ L.ϖ_mem hc), Subring.add_mem _ (Subring.one_mem _) (Subring.mul_mem _ hc hzO)]
  have hkI : mkB m hi (k0 L c z) (k0' L c z) (k0_inv c z) ∈ iwahoriSubgroup L m :=
    blockGL_mem_iwahoriSubgroup hi _ hk hk' (by simpa [k0] using uniformizer_dvd_uniformizer_mul hc) (by simpa [k0'] using uniformizer_dvd_neg (uniformizer_dvd_uniformizer_mul hc))
  have hkN := nz_blk hi (k0_inv c z) hk hk'
  rw [w3_R hi] at hT e
  rw [e, e']
  exact (sum_transversal_eq_of_normalizes (UZ_le_iwahoriSubgroup hi) hF hT' hT hkI hkN 1).symm

include hi in
theorem Q3_eq_Q2_of_not_uniformizer_dvd (hF : ∀ g, ∀ k ∈ iwahoriSubgroup L m, F (g * k) = F g) (a c b : K) (ha : a ∈ L.O) (hc : c ∈ L.O)
    (hb : b ∈ L.O) (hbn : ¬ PiD L b) :
    Q3 L m i F a c b = Q2 L m i F a (rOf (L := L) (c + b⁻¹)) := by
  obtain ⟨hb0, hbi⟩ := inv_mem_integers_of_not_uniformizer_dvd hb hbn
  have hx : c + b⁻¹ ∈ L.O := Subring.add_mem _ hc hbi
  set d := rOf (L := L) (c + b⁻¹)
  have hd := rOf_mem (L := L) (c + b⁻¹) hx
  have hdO : d ∈ L.O := L.rep_sub _ hd.1
  have hp : PiD L ((c - d) * b + 1) := by
    have e : (c - d) * b + 1 = (c + b⁻¹ - d) * b := by field_simp; ring
    rw [e]; exact uniformizer_dvd_mul_right hb hd.2
  obtain ⟨T, hT, e⟩ := exists_trv_Q3_eq_sum (F := F) hi a c b ha hc hb
  obtain ⟨T', hT', e'⟩ := exists_trv_Q2_eq_sum (F := F) hi a d ha hdO
  have hcd : c - d ∈ L.O := Subring.sub_mem _ hc hdO
  have hk : ∀ x y, k1 L c d b x y ∈ L.O := fun x y => by
    fin_cases x <;> fin_cases y <;> simp [k1, hcd, invϖ _ hp, L.ϖ_mem, hb]
  have hk' : ∀ x y, k1' L c d b x y ∈ L.O := fun x y => by
    fin_cases x <;> fin_cases y <;> simp [k1', Subring.neg_mem _ hb, invϖ _ hp, L.ϖ_mem, Subring.sub_mem _ hdO hc]
  have hkI : mkB m hi (k1 L c d b) (k1' L c d b) (k1_inv c d b) ∈ iwahoriSubgroup L m :=
    blockGL_mem_iwahoriSubgroup hi _ hk hk' (by simpa [k1] using uniformizer_dvd_self (L := L)) (by simpa [k1'] using uniformizer_dvd_self (L := L))
  have hkN := nz_blk hi (k1_inv c d b) hk hk'
  rw [w3_2 hi a c d b] at hT e
  rw [e, e']
  exact (sum_transversal_eq_of_normalizes (UZ_le_iwahoriSubgroup hi) hF hT' hT hkI hkN 1).symm

end RankTwoCosetSums
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
namespace EichlerShimuraIwahori
namespace IwahoriBernsteinRelation
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset RankTwoBruhatTerms HeckeQuadraticCount HeckeQuadraticRelation DominantCosetRepresentatives DominantDoubleCosetCover DominantHeckeProduct MiddleEntrySplitting UnipotentTwistedTransversal
  BiinvariantKernelConvolution TripleConvolutionFolding ConvolutionExpansion RankTwoCosetSums

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m) {A : Type} [AddCommGroup A]
  {F : GL (Fin m) K → A}

include hi in
theorem inner (hF : ∀ g, ∀ k ∈ iwahoriSubgroup L m, F (g * k) = F g) (a : L.rep) :
    ∑ c : L.rep, ∑ b : L.rep, Q3 L m i F a c b =
      L.q • RepresentativeDoubleSum L m i F a + (L.q - 1) • ∑ d : L.rep, Q2 L m i F a d := by
  have haO : (a : K) ∈ L.O := L.rep_sub _ a.2
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (cZ (L := L)))]
  have h0 : ∑ c : L.rep, Q3 L m i F a c (cZ (L := L)) = L.q • RepresentativeDoubleSum L m i F a := by
    rw [Finset.sum_congr rfl fun (c : L.rep) _ => eq_representativeDoubleSum_of_uniformizer_dvd hi hF (a : K) (c : K) _ haO (L.rep_sub _ c.2) uniformizer_dvd_zeroRepresentative, Finset.sum_const,
      Finset.card_univ, card_rep]
  have h1 : ∀ b ∈ (Finset.univ : Finset L.rep).erase (cZ (L := L)),
      ∑ c : L.rep, Q3 L m i F a c b = ∑ d : L.rep, Q2 L m i F a d := by
    intro b hb
    have hn : ¬ PiD L (b : K) := fun h => (Finset.ne_of_mem_erase hb) (representative_eq_of_uniformizer_dvd h)
    have hbO : (b : K) ∈ L.O := L.rep_sub _ b.2
    rw [Finset.sum_congr rfl fun (c : L.rep) _ => Q3_eq_Q2_of_not_uniformizer_dvd hi hF (a : K) (c : K) (b : K) haO (L.rep_sub _ c.2) hbO hn]
    exact Function.Bijective.sum_comp (Finite.injective_iff_bijective.mp (phi_inj (b : K) (BlockEmbeddingIwahoriMembership.inv_mem_integers_of_not_uniformizer_dvd hbO hn).2))
      (fun d : L.rep => Q2 L m i F a d)
  rw [h0, Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    card_rep]

end IwahoriBernsteinRelation
end EichlerShimuraIwahori

namespace EichlerShimuraIwahori
namespace IwahoriBernsteinRelation
open IwahoriHeckeStatements KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset RankTwoBruhatTerms HeckeQuadraticCount HeckeQuadraticRelation DominantCosetRepresentatives DominantDoubleCosetCover DominantHeckeProduct MiddleEntrySplitting UnipotentTwistedTransversal
  BiinvariantKernelConvolution TripleConvolutionFolding ConvolutionExpansion RankTwoCosetSums
variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {i : ℕ} (hi : i + 1 < m) {A : Type} [CommRing A]

include hi in
theorem relD : cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) (uniformizerCocharacter L m (i + 1)))
      (cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (simpleReflectionGL m i)) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (uniformizerCocharacter L m (i + 1)))) +
    cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (uniformizerCocharacter L m (i + 1))) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (uniformizerCocharacter L m (i + 1))) =
    (L.q : A) • cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (uniformizerCocharacter L m (i + 1))) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (uniformizerCocharacter L m (i + 1))) +
      (L.q : A) • cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (uniformizerCocharacter L m i * uniformizerCocharacter L m (i + 2))) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (simpleReflectionGL m i)) := by
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [expand1 hi, expand2, expand3 hi]
  set F := RightInvariantFunctionOfPoint L m A x
  have hF : ∀ g, ∀ k ∈ iwahoriSubgroup L m, F (g * k) = F g := Fx_mul_iwahori x
  have e1 : ∑ X, ∑ c, ∑ Y, F (rL L (i + 1) X * rS (L := L) (m := m) (i := i) c * rL L (i + 1) Y) =
      ∑ a : L.rep, ∑ c : L.rep, ∑ b : L.rep, Q3 L m i F a c b := by
    rw [Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun c _ =>
      sum_spl hi (fun g => F (rL L (i + 1) X * rS (L := L) (m := m) (i := i) c * g))]
    rw [sum_spl hi (fun g => ∑ c : L.rep, ∑ b : L.rep, ∑ N' : CutAwayMiddle m i → L.rep,
      F (g * rS (L := L) (m := m) (i := i) c * (unipotentOfCutAwayMiddle N' * (simpleRootUnipotent i (b : K) * uniformizerCocharacter L m (i + 1)))))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    rfl
  have e2 : ∑ X, ∑ Y, F (rL L (i + 1) X * rL L (i + 1) Y) = ∑ a : L.rep, ∑ d : L.rep, Q2 L m i F a d := by
    rw [Finset.sum_congr rfl fun X _ => sum_spl hi (fun g => F (rL L (i + 1) X * g))]
    rw [sum_spl hi (fun g => ∑ d : L.rep, ∑ N' : CutAwayMiddle m i → L.rep, F (g * (unipotentOfCutAwayMiddle N' * (simpleRootUnipotent i (d : K) * uniformizerCocharacter L m (i + 1)))))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    rfl
  have e3 : ∑ X1, ∑ X2, ∑ c, F (rL L i X1 * rL L (i + 2) X2 * rS (L := L) (m := m) (i := i) c) =
      ∑ c : L.rep, RepresentativeDoubleSum L m i F c := by
    unfold RepresentativeDoubleSum
    rw [Finset.sum_congr rfl fun (X1 : Cut m i → L.rep) _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    rfl
  rw [e1, e2, e3, Finset.sum_congr rfl fun a _ => inner hi hF a, Finset.sum_add_distrib, ← Finset.smul_sum,
    ← Finset.smul_sum]
  have hq : 1 ≤ L.q := by rw [← card_rep (L := L)]; exact Fintype.card_pos_iff.mpr ⟨cZ⟩
  obtain ⟨k, hk⟩ : ∃ k, L.q = k + 1 := ⟨L.q - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel]
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

end IwahoriBernsteinRelation
end EichlerShimuraIwahori
end
end
section
set_option linter.unusedSimpArgs false

noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriHeckeIntertwiners
open IwahoriHeckeStatements IwahoriKernelFiniteness

section
variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ} {A : Type} [CommRing A] {M : Type} [AddCommGroup M]
  [Module A M] (R : HeckeRingModule (iwahoriSubgroup L m) A M)

theorem natCast_smul_end_eq_nsmul (n : ℕ) (x : Module.End A M) : (n : A) • x = n • x := Nat.cast_smul_eq_nsmul A n x

theorem theta_eq_bernsteinTheta (j : ℕ) : thM L R j = BernsteinThetaCommutation.thR L.q (iwahoriOperatorU₂ L R) j := by
  unfold thM BernsteinThetaCommutation.thR; rw [← Nat.cast_pow, natCast_smul_end_eq_nsmul]

theorem iwahoriHeckeIntertwiner_eq_bernsteinIntertwiner (i : ℕ) : iwahoriHeckeIntertwiner L R i = BernsteinThetaCommutation.bernsteinIntertwiner L.q (iwahoriOperatorU₂ L R) (simpleReflectionHeckeOperator L R) i := by
  unfold iwahoriHeckeIntertwiner BernsteinThetaCommutation.bernsteinIntertwiner; rw [theta_eq_bernsteinTheta, theta_eq_bernsteinTheta, sub_smul, one_smul, natCast_smul_end_eq_nsmul]

end

theorem ringRel (h : IwahoriHeckeKernelRelations) {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ} {A : Type} [CommRing A] {M : Type}
    [AddCommGroup M] [Module A M] (R : HeckeRingModule (iwahoriSubgroup L m) A M) (hq : IsUnit (L.q : A)) :
    (∀ j, IsUnit (iwahoriOperatorU₂ L R j)) ∧ (∀ j k, Commute (iwahoriOperatorU₂ L R j) (iwahoriOperatorU₂ L R k)) ∧ iwahoriOperatorU₂ L R 0 = 1 ∧
    ∀ i, i + 1 < m → simpleReflectionHeckeOperator L R i * simpleReflectionHeckeOperator L R i = L.q • simpleReflectionHeckeOperator L R i - simpleReflectionHeckeOperator L R i + L.q • (1 : Module.End A M) ∧
      (∀ j, j ≠ i + 1 → Commute (simpleReflectionHeckeOperator L R i) (iwahoriOperatorU₂ L R j)) ∧
      simpleReflectionHeckeOperator L R i * thM L R i = thM L R (i + 1) * simpleReflectionHeckeOperator L R i + (L.q • thM L R i - thM L R i) ∧
      iwahoriOperatorU₂ L R (i + 1) * simpleReflectionHeckeOperator L R i * iwahoriOperatorU₂ L R (i + 1) + iwahoriOperatorU₂ L R (i + 1) * iwahoriOperatorU₂ L R (i + 1) =
        L.q • (iwahoriOperatorU₂ L R (i + 1) * iwahoriOperatorU₂ L R (i + 1)) + L.q • (iwahoriOperatorU₂ L R i * iwahoriOperatorU₂ L R (i + 2) * simpleReflectionHeckeOperator L R i) := by
  have h' := h K L m A
  dsimp only at h'
  obtain ⟨hcl, hc, hV, hrel⟩ := h'
  have gI : ∀ g, GoodK (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) g) := fun g => goodInd _ g
  have hqR : IsUnit (L.q • (1 : Module.End A M)) := by
    have : L.q • (1 : Module.End A M) = algebraMap A (Module.End A M) (L.q : A) := by
      rw [Algebra.algebraMap_eq_smul_one, IwahoriHeckeIntertwiners.natCast_smul_end_eq_nsmul]
    rw [this]; exact hq.map _
  have hU0 : iwahoriOperatorU₂ L R 0 = 1 := by unfold iwahoriOperatorU₂; rw [lam_zero]; exact R.one
  have hUc : ∀ j k, iwahoriOperatorU₂ L R j * iwahoriOperatorU₂ L R k = iwahoriOperatorU₂ L R k * iwahoriOperatorU₂ L R j := by
    intro j k; unfold iwahoriOperatorU₂
    rw [← R.mul _ _ (gI _) (gI _), ← R.mul _ _ (gI _) (gI _), hc, hc, lam_comm]
  have hUm : ∀ j, m ≤ j → iwahoriOperatorU₂ L R j = iwahoriOperatorU₂ L R m := by
    intro j hj; unfold iwahoriOperatorU₂; rw [lam_ge L m j hj]
  have hU1 : ∃ V, iwahoriOperatorU₂ L R 1 * V = L.q ^ (m - 1) • (1 : Module.End A M) ∧
      V * iwahoriOperatorU₂ L R 1 = L.q ^ (m - 1) • (1 : Module.End A M) := by
    obtain ⟨V, hVg, h1, h2⟩ := hV
    refine ⟨R.rho V, ?_, ?_⟩
    · unfold iwahoriOperatorU₂; rw [← R.mul _ _ (gI _) hVg, h1, R.smul _ _ (gI _), R.one, ← Nat.cast_pow, natCast_smul_end_eq_nsmul]
    · unfold iwahoriOperatorU₂; rw [← R.mul _ _ hVg (gI _), h2, R.smul _ _ (gI _), R.one, ← Nat.cast_pow, natCast_smul_end_eq_nsmul]
  have hT2 : ∀ i, i + 1 < m → simpleReflectionHeckeOperator L R i * simpleReflectionHeckeOperator L R i = L.q • simpleReflectionHeckeOperator L R i - simpleReflectionHeckeOperator L R i + L.q • (1 : Module.End A M) := by
    intro i hi
    obtain ⟨hq2, -, -⟩ := hrel i hi
    unfold simpleReflectionHeckeOperator
    rw [← R.mul _ _ (gI _) (gI _), hq2, R.add _ _ (goodSmul _ _ (gI _)) (goodSmul _ _ (gI _)), R.smul _ _ (gI _),
      R.smul _ _ (gI _), R.one, sub_smul, one_smul, natCast_smul_end_eq_nsmul, natCast_smul_end_eq_nsmul]
  have hTU : ∀ i, i + 1 < m → ∀ j, j ≠ i + 1 → Commute (simpleReflectionHeckeOperator L R i) (iwahoriOperatorU₂ L R j) := by
    intro i hi j hj
    obtain ⟨-, hcomm, -⟩ := hrel i hi
    show _ = _
    unfold simpleReflectionHeckeOperator iwahoriOperatorU₂
    rw [← R.mul _ _ (gI _) (gI _), ← R.mul _ _ (gI _) (gI _), hcomm j hj]
  have hD : ∀ i, i + 1 < m → iwahoriOperatorU₂ L R (i + 1) * simpleReflectionHeckeOperator L R i * iwahoriOperatorU₂ L R (i + 1) + iwahoriOperatorU₂ L R (i + 1) * iwahoriOperatorU₂ L R (i + 1) =
      L.q • (iwahoriOperatorU₂ L R (i + 1) * iwahoriOperatorU₂ L R (i + 1)) + L.q • (iwahoriOperatorU₂ L R i * iwahoriOperatorU₂ L R (i + 2) * simpleReflectionHeckeOperator L R i) := by
    intro i hi
    obtain ⟨-, -, hd⟩ := hrel i hi
    have := congrArg R.rho hd
    rw [R.add _ _ (hcl _ _ (gI _) (hcl _ _ (gI _) (gI _))) (hcl _ _ (gI _) (gI _)),
      R.add _ _ (goodSmul _ _ (hcl _ _ (gI _) (gI _))) (goodSmul _ _ (hcl _ _ (gI _) (gI _))),
      R.smul _ _ (hcl _ _ (gI _) (gI _)), R.smul _ _ (hcl _ _ (gI _) (gI _)),
      R.mul _ _ (gI _) (hcl _ _ (gI _) (gI _)), R.mul _ _ (gI _) (gI _), R.mul _ _ (gI _) (gI _),
      R.mul _ _ (gI _) (gI _), ← hc, R.mul _ _ (gI _) (gI _), natCast_smul_end_eq_nsmul, natCast_smul_end_eq_nsmul] at this
    unfold iwahoriOperatorU₂ simpleReflectionHeckeOperator
    rw [mul_assoc _ (R.rho _) (R.rho _)]
    exact this
  have hUu := HeckeGeneratorUnits.unitsU L.q m hqR (iwahoriOperatorU₂ L R) (simpleReflectionHeckeOperator L R) hU0 hUm hU1 hT2 hD
  refine ⟨hUu, fun j k => hUc j k, hU0, fun i hi => ⟨hT2 i hi, hTU i hi, ?_, hD i hi⟩⟩
  rw [theta_eq_bernsteinTheta, theta_eq_bernsteinTheta]
  exact BernsteinThetaCommutation.bernstein_relation_mul_theta hUu hUc i (hTU i hi) (hD i hi)

theorem ihTau_of (h : IwahoriHeckeKernelRelations) : IwahoriHeckeIntertwinerRelations := by
  intro K _ L m A _ M _ _ R hq
  obtain ⟨hUu, hUc, -, hrest⟩ := ringRel h L R hq
  have hqR : IsUnit (L.q • (1 : Module.End A M)) := by
    have : L.q • (1 : Module.End A M) = algebraMap A (Module.End A M) (L.q : A) := by
      rw [Algebra.algebraMap_eq_smul_one, IwahoriHeckeIntertwiners.natCast_smul_end_eq_nsmul]
    rw [this]; exact hq.map _
  refine ⟨hUu, fun j k => hUc j k, fun i hi => ⟨?_, fun j _ => ?_, ?_⟩⟩
  · obtain ⟨hT2, -, -, -⟩ := hrest i hi
    rw [hT2, sub_smul, one_smul, natCast_smul_end_eq_nsmul, natCast_smul_end_eq_nsmul]
  · obtain ⟨hT2, hTU, -, hD⟩ := hrest i hi
    rw [iwahoriHeckeIntertwiner_eq_bernsteinIntertwiner, theta_eq_bernsteinTheta, theta_eq_bernsteinTheta]
    exact (BernsteinThetaCommutation.tauRing hqR hUu (fun j k => hUc j k) i hT2 hTU hD).1 j
  · obtain ⟨hT2, hTU, -, hD⟩ := hrest i hi
    rw [iwahoriHeckeIntertwiner_eq_bernsteinIntertwiner, theta_eq_bernsteinTheta, theta_eq_bernsteinTheta, natCast_smul_end_eq_nsmul]
    exact (BernsteinThetaCommutation.tauRing hqR hUu (fun j k => hUc j k) i hT2 hTU hD).2

end IwahoriHeckeIntertwiners
end EichlerShimuraIwahori
end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace IntegralParahoricChain
open IwahoriHeckeStatements ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset

variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ)

def pLow (k : ℕ) (g : Matrix (Fin m) (Fin m) K) : Prop :=
  ∀ a b : Fin m, b < a → k ≤ (a : ℕ) → PiD L (g a b)

def parahoricSet (k : ℕ) : Set (GL (Fin m) K) :=
  {g | g ∈ integralGL₂ L m ∧ pLow L m k ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)}

variable {L m}

theorem pLow_mul {k : ℕ} {g h : Matrix (Fin m) (Fin m) K} (hg : hasIntegralEntries₂ L m g) (hh : hasIntegralEntries₂ L m h)
    (lg : pLow L m k g) (lh : pLow L m k h) : pLow L m k (g * h) := fun a b hab hk => by
  rw [Matrix.mul_apply]
  refine uniformizer_dvd_sum _ _ fun c _ => ?_
  by_cases hc : c < a
  · exact uniformizer_dvd_mul_right (hh c b) (lg a c hc hk)
  · exact uniformizer_dvd_mul_left (hg a c) (lh c b (lt_of_lt_of_le hab (not_lt.mp hc)) (le_trans hk (not_lt.mp hc)))

theorem mul_mem_parahoricSet {k : ℕ} {g h : GL (Fin m) K} (hg : g ∈ parahoricSet L m k) (hh : h ∈ parahoricSet L m k) :
    g * h ∈ parahoricSet L m k := by
  refine ⟨mul_mem hg.1 hh.1, ?_⟩
  rw [mul_inv_rev, Units.val_mul]
  exact pLow_mul hh.1.2 hg.1.2 hh.2 hg.2

theorem iwahoriSubgroup_sub {k : ℕ} {g : GL (Fin m) K} (hg : g ∈ iwahoriSubgroup L m) : g ∈ parahoricSet L m k :=
  ⟨hg.1, fun a b hab _ => hg.2.2 a b hab⟩

theorem mem_parahoricSet_one_iff (g : GL (Fin m) K) : g ∈ parahoricSet L m 1 ↔ g ∈ iwahoriSubgroup L m := by
  refine ⟨fun h => ?_, iwahoriSubgroup_sub⟩
  have h' : g⁻¹ ∈ iwahoriSubgroup L m := by
    refine mem_iwahoriSubgroup_of_inv_integral _ h.1.2 (by rw [inv_inv]; exact h.1.1) fun a b hab => h.2 a b hab ?_
    have : (b : ℕ) < a := hab
    omega
  simpa using inv_mem h'

theorem mem_parahoricSet_top_iff (g : GL (Fin m) K) : g ∈ parahoricSet L m m ↔ g ∈ integralGL₂ L m :=
  ⟨fun h => h.1, fun h => ⟨h, fun a _ _ ha => absurd a.2 (by omega)⟩⟩

theorem pLow_mono {k k' : ℕ} (hk : k ≤ k') {g : Matrix (Fin m) (Fin m) K} (h : pLow L m k g) :
    pLow L m k' g := fun a b hab ha => h a b hab (le_trans hk ha)

theorem parahoricSet_mono {k k' : ℕ} (hk : k ≤ k') {g : GL (Fin m) K} (h : g ∈ parahoricSet L m k) : g ∈ parahoricSet L m k' :=
  ⟨h.1, pLow_mono hk h.2⟩

end IntegralParahoricChain
end EichlerShimuraIwahori

end

noncomputable section
namespace EichlerShimuraIwahori
namespace IntegralParahoricChain
open IwahoriHeckeStatements ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset IntegralParahoricChain

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ}

theorem nondeg {k : ℕ} (hk : k < m) (g : GL (Fin m) K) (hg : g ∈ integralGL₂ L m)
    (hl : pLow L m (k + 1) (g : Matrix (Fin m) (Fin m) K)) :
    ∃ c : Fin m, (c : ℕ) ≤ k ∧ ¬ PiD L ((g : Matrix (Fin m) (Fin m) K) ⟨k, hk⟩ c) := by
  by_contra hcon
  push Not at hcon
  set M := (g : Matrix (Fin m) (Fin m) K) with hM
  have hdet : PiD L M.det := by
    rw [Matrix.det_apply]
    refine uniformizer_dvd_sum _ _ fun σ _ => ?_
    obtain ⟨i, hi, hσ⟩ : ∃ i : Fin m, (i : ℕ) ≤ k ∧ k ≤ (σ i : ℕ) := by
      by_contra h
      push Not at h
      let f : Fin (k + 1) → Fin k := fun i => ⟨σ ⟨i, by have := i.2; omega⟩, h _ (by simp; have := i.2; omega)⟩
      have hf : Function.Injective f := fun a b e => by
        have h1 : σ ⟨a, by have := a.2; omega⟩ = σ ⟨b, by have := b.2; omega⟩ :=
          Fin.ext (by simpa [f] using congrArg Fin.val e)
        have h2 := σ.injective h1
        exact Fin.ext (by simpa using congrArg Fin.val h2)
      have := Fintype.card_le_of_injective f hf
      simp at this
    have hp : PiD L (M (σ i) i) := by
      rcases eq_or_lt_of_le hσ with h | h
      · have : σ i = ⟨k, hk⟩ := Fin.ext h.symm
        rw [this]; exact hcon i hi
      · exact hl (σ i) i (by rw [Fin.lt_def]; omega) (by omega)
    have hprod : PiD L (∏ j, M (σ j) j) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact uniformizer_dvd_mul_right (Subring.prod_mem _ fun j _ => hg.1 _ _) hp
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
    · simpa using hprod
    · simpa using uniformizer_dvd_neg hprod
  have e : M.det * ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).det = 1 := by
    rw [← Matrix.det_mul, hM, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have h1 : PiD L 1 := e ▸ uniformizer_dvd_mul_right (det_mem hg.2) hdet
  apply L.ϖ_inv
  simpa [PiD] using h1

theorem ne_zero_and_inv_mem_of_not_uniformizer_dvd {x : K} (hx : x ∈ L.O) (hn : ¬ PiD L x) : x ≠ 0 ∧ x⁻¹ ∈ L.O := by
  have h0 : x ≠ 0 := fun h => hn (by rw [h]; exact uniformizer_dvd_zero)
  refine ⟨h0, ?_⟩
  obtain ⟨n, u, hu, hu', e⟩ := L.val x h0
  have hϖ : ∀ k : ℕ, ((L.ϖ ^ k : Kˣ) : K) ∈ L.O := fun k => by
    rw [Units.val_pow_eq_pow_val]; exact Subring.pow_mem _ L.ϖ_mem k
  have hp : (L.ϖ : K) ≠ 0 := L.ϖ.ne_zero
  have hu0 : (u : K) ≠ 0 := u.ne_zero
  rw [Units.val_zpow_eq_zpow_val] at e
  rw [Units.val_inv_eq_inv_val] at hu'
  rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
  · exfalso; apply L.ϖ_inv
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    have : ((L.ϖ⁻¹ : Kˣ) : K) = x * (u : K)⁻¹ * ((L.ϖ ^ k : Kˣ) : K) := by
      rw [e, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, zpow_neg,
        show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      field_simp
      ring
    rw [this]; exact Subring.mul_mem _ (Subring.mul_mem _ hx hu') (hϖ k)
  · subst hn0
    rw [e, zpow_zero, one_mul]; exact hu'
  · exfalso; apply hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    show x * _ ∈ L.O
    have : x * ((L.ϖ⁻¹ : Kˣ) : K) = ((L.ϖ ^ k : Kˣ) : K) * u := by
      rw [e, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
        show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      field_simp
      ring
    rw [this]; exact Subring.mul_mem _ (hϖ k) hu

end IntegralParahoricChain
end EichlerShimuraIwahori

end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace ParahoricCosetSets
open IwahoriHeckeStatements ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset IntegralParahoricChain IntegralParahoricChain

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ}

theorem simpleReflectionGL_mem_parahoricSet {j k : ℕ} (hj : j + 1 < m) (hjk : j + 1 < k) : simpleReflectionGL (K := K) m j ∈ parahoricSet L m k := by
  refine ⟨⟨s_int hj, by rw [s_inv hj]; exact s_int hj⟩, ?_⟩
  rw [s_inv hj]
  intro a b hab ha
  have e := permMatrixGL_mul_apply (K := K) (sig hj) 1 a b
  rw [mul_one, ← simpleReflectionGL_eq hj] at e
  rw [e]
  have hne : (sig hj)⁻¹ a = a := by
    unfold sig
    rw [Equiv.swap_inv]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; have := congrArg Fin.val h; simp [iF] at this; omega
    · intro h; have := congrArg Fin.val h; simp [succIndex] at this; omega
  rw [hne, Matrix.one_apply_ne (ne_of_gt hab)]
  exact uniformizer_dvd_zero

theorem rS_mem_parK {j k : ℕ} (hj : j + 1 < m) (hjk : j + 1 < k) (c : L.rep) :
    rS (L := L) (m := m) (i := j) c ∈ parahoricSet L m k :=
  mul_mem_parahoricSet (iwahoriSubgroup_sub (simpleRootUnipotent_mem j (L.rep_sub _ c.2))) (simpleReflectionGL_mem_parahoricSet hj hjk)

theorem representative_inv_mem_parahoricSet {j k : ℕ} (hj : j + 1 < m) (hjk : j + 1 < k) (c : L.rep) :
    (rS (L := L) (m := m) (i := j) c)⁻¹ ∈ parahoricSet L m k := by
  show (simpleRootUnipotent j (c : K) * simpleReflectionGL m j)⁻¹ ∈ parahoricSet L m k
  rw [mul_inv_rev, s_inv hj, simpleRootUnipotent_inv]
  exact mul_mem_parahoricSet (simpleReflectionGL_mem_parahoricSet hj hjk) (iwahoriSubgroup_sub (simpleRootUnipotent_mem j (Subring.neg_mem _ (L.rep_sub _ c.2))))

theorem mul_simpleRootUnipotent_apply (j : ℕ) (hj : j + 1 < m) (c : K) (g : Matrix (Fin m) (Fin m) K) (a b : Fin m) :
    (g * ((simpleRootUnipotent j c : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) a b =
      g a b + if (b : ℕ) = j + 1 then g a ⟨j, by omega⟩ * c else 0 := by
  unfold simpleRootUnipotent
  rw [blockUnipotent_val, mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  simp only [upperRightBlock_simpleRoot_apply]
  split_ifs with hb
  · rw [Finset.sum_eq_single ⟨j, by omega⟩]
    · simp [hb]
    · intro l _ hl
      have : (l : ℕ) ≠ j := fun h => hl (Fin.ext h)
      simp [this]
    · simp
  · exact Finset.sum_eq_zero fun l _ => by simp [hb]

theorem row_inv_mul_reflectionRep {j : ℕ} (hj : j + 1 < m) (x : GL (Fin m) K) (c : L.rep) (r b : Fin m) :
    ((x⁻¹ * rS (L := L) (m := m) (i := j) c : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) r b =
      ((x⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) r (sig hj b) +
        if ((sig hj b : Fin m) : ℕ) = j + 1 then
          ((x⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) r ⟨j, by omega⟩ * (c : K) else 0 := by
  show ((x⁻¹ * (simpleRootUnipotent j (c : K) * simpleReflectionGL m j) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) r b = _
  rw [← mul_assoc, Units.val_mul, simpleReflectionGL_eq hj, mul_permMatrix_apply, Units.val_mul, mul_simpleRootUnipotent_apply j hj]

end ParahoricCosetSets
end EichlerShimuraIwahori

end

noncomputable section
namespace EichlerShimuraIwahori
namespace ParahoricCosetSets
open IwahoriHeckeStatements ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset IntegralParahoricChain IntegralParahoricChain ParahoricCosetSets

variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ}

def fInd (M : Matrix (Fin m) (Fin m) K) (k j : ℕ) : Prop :=
  ∀ r c : Fin m, (r : ℕ) = k → ((c : ℕ) < j → PiD L (M r c)) ∧ ((c : ℕ) = j → ¬ PiD L (M r c))

def xSet (k j : ℕ) : Set (GL (Fin m) K) :=
  {g | g ∈ parahoricSet L m (k + 1) ∧ fInd L ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) k j}

variable {L}

theorem fInd_uniq {M : Matrix (Fin m) (Fin m) K} {k j j' : ℕ} (hk : k < m) (hj : j < m) (hj' : j' < m)
    (h : fInd L M k j) (h' : fInd L M k j') : j = j' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (h ⟨k, hk⟩ ⟨j, hj⟩ rfl).2 rfl ((h' ⟨k, hk⟩ ⟨j, hj⟩ rfl).1 hlt)
  · exact (h' ⟨k, hk⟩ ⟨j', hj'⟩ rfl).2 rfl ((h ⟨k, hk⟩ ⟨j', hj'⟩ rfl).1 hlt)

theorem fInd_exists {k : ℕ} (hk : k < m) (g : GL (Fin m) K) (hg : g ∈ parahoricSet L m (k + 1)) :
    ∃ j, j ≤ k ∧ fInd L ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) k j := by
  classical
  set N := ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
  obtain ⟨c0, hc0, hn0⟩ := nondeg hk g⁻¹ (inv_mem hg.1) hg.2
  have hex : ∃ j, j ≤ k ∧ ∃ c : Fin m, (c : ℕ) = j ∧ ¬ PiD L (N ⟨k, hk⟩ c) := ⟨c0, hc0, c0, rfl, hn0⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, fun r c hr => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · have hr' : r = ⟨k, hk⟩ := Fin.ext hr
    subst hr'
    by_contra hp
    exact Nat.find_min hex hc ⟨by have := (Nat.find_spec hex).1; omega, c, rfl, hp⟩
  · have hr' : r = ⟨k, hk⟩ := Fin.ext hr
    subst hr'
    obtain ⟨-, c1, hc1, hn1⟩ := Nat.find_spec hex
    have : c = c1 := Fin.ext (by omega)
    rw [this]; exact hn1

theorem xSet_top {k : ℕ} (hk : k < m) (g : GL (Fin m) K) : g ∈ xSet L k k ↔ g ∈ parahoricSet L m k := by
  constructor
  · rintro ⟨hp, hf⟩
    refine ⟨hp.1, fun a b hab ha => ?_⟩
    rcases eq_or_lt_of_le ha with h | h
    · exact (hf a b h.symm).1 (by rw [Fin.lt_def] at hab; omega)
    · exact hp.2 a b hab (by omega)
  · intro h
    refine ⟨parahoricSet_mono (by omega) h, fun r c hr => ⟨fun hc => h.2 r c (by rw [Fin.lt_def]; omega) (by omega),
      fun hc => ?_⟩⟩
    obtain ⟨c0, hc0, hn0⟩ := nondeg hk g⁻¹ (inv_mem h.1) (pLow_mono (by omega) h.2)
    rcases eq_or_lt_of_le hc0 with e | e
    · have h1 : r = ⟨k, hk⟩ := Fin.ext hr
      have h2 : c = c0 := Fin.ext (by omega)
      rw [h1, h2]; exact hn0
    · exact absurd (h.2 ⟨k, hk⟩ c0 (by rw [Fin.lt_def]; exact e) le_rfl) hn0

end ParahoricCosetSets
end EichlerShimuraIwahori

end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace ParahoricRowPartition
open IwahoriHeckeStatements ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset IntegralParahoricChain IntegralParahoricChain ParahoricCosetSets ParahoricCosetSets

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ}

theorem row_j {j : ℕ} (hj : j + 1 < m) (x : GL (Fin m) K) (c : L.rep) (r b : Fin m) (hb : (b : ℕ) = j) :
    ((x⁻¹ * rS (L := L) (m := m) (i := j) c : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) r b =
      ((x⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) r ⟨j + 1, hj⟩ +
        ((x⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) r ⟨j, by omega⟩ * (c : K) := by
  have hs : sig hj b = ⟨j + 1, hj⟩ := Fin.ext (by rw [sig_val]; simp [hb])
  rw [row_inv_mul_reflectionRep hj, hs, if_pos rfl]

theorem row_j1 {j : ℕ} (hj : j + 1 < m) (x : GL (Fin m) K) (c : L.rep) (r b : Fin m) (hb : (b : ℕ) = j + 1) :
    ((x⁻¹ * rS (L := L) (m := m) (i := j) c : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) r b =
      ((x⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) r ⟨j, by omega⟩ := by
  have hs : sig hj b = ⟨j, by omega⟩ := Fin.ext (by rw [sig_val]; simp [hb])
  rw [row_inv_mul_reflectionRep hj, hs, if_neg (by simp), add_zero]

theorem row_o {j : ℕ} (hj : j + 1 < m) (x : GL (Fin m) K) (c : L.rep) (r b : Fin m) (hb : (b : ℕ) ≠ j)
    (hb' : (b : ℕ) ≠ j + 1) :
    ((x⁻¹ * rS (L := L) (m := m) (i := j) c : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) r b =
      ((x⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) r b := by
  have hs : sig hj b = b := Fin.ext (by rw [sig_val]; simp [hb, hb'])
  rw [row_inv_mul_reflectionRep hj, hs, if_neg hb', add_zero]

theorem indicator_inv_mul_reflectionRep {j k : ℕ} (hj : j + 1 < m) (x : GL (Fin m) K) (c : L.rep) :
    fInd L ((x⁻¹ * rS (L := L) (m := m) (i := j) c : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) k (j + 1) ↔
      fInd L ((x⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) k j ∧ ∀ r : Fin m, (r : ℕ) = k →
        PiD L (((x⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) r ⟨j + 1, hj⟩ +
          ((x⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) r ⟨j, by omega⟩ * (c : K)) := by
  constructor
  · intro h
    refine ⟨fun r b hr => ⟨fun hb => ?_, fun hb => ?_⟩, fun r hr => ?_⟩
    · have := (h r b hr).1 (by omega)
      rwa [row_o hj x c r b (by omega) (by omega)] at this
    · have := (h r ⟨j + 1, hj⟩ hr).2 rfl
      rw [row_j1 hj x c r _ rfl] at this
      have e : b = ⟨j, by omega⟩ := Fin.ext hb
      rwa [e]
    · have := (h r ⟨j, by omega⟩ hr).1 (by simp)
      rwa [row_j hj x c r _ rfl] at this
  · rintro ⟨h1, h2⟩ r b hr
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hb) with hb | hb
      · rw [row_o hj x c r b (by omega) (by omega)]; exact (h1 r b hr).1 hb
      · rw [row_j hj x c r b hb]; exact h2 r hr
    · rw [row_j1 hj x c r b hb]; exact (h1 r ⟨j, by omega⟩ hr).2 rfl

end ParahoricRowPartition
end EichlerShimuraIwahori

end

noncomputable section
namespace EichlerShimuraIwahori
namespace ParahoricRowPartition
open IwahoriHeckeStatements ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset IntegralParahoricChain IntegralParahoricChain ParahoricCosetSets ParahoricCosetSets ParahoricRowPartition

variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ} (A : Type) [CommRing A]

open Classical in
def parahoricCellIndicator (k j : ℕ) : GL (Fin m) K → A := fun g => if g ∈ xSet L k j then 1 else 0

open Classical in
def indP (k : ℕ) : GL (Fin m) K → A := fun g => if g ∈ parahoricSet L m k then 1 else 0

variable {L A}

open Classical in
theorem card_representatives_eq_one {j k : ℕ} (hj : j + 1 < m) (hk : k < m) (x : GL (Fin m) K) (hx : x ∈ integralGL₂ L m)
    (hf : fInd L ((x⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) k j) :
    (Finset.univ.filter fun c : L.rep => ∀ r : Fin m, (r : ℕ) = k →
      PiD L (((x⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) r ⟨j + 1, hj⟩ +
        ((x⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) r ⟨j, by omega⟩ * (c : K))).card = 1 := by
  classical
  set N := ((x⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
  set u := N ⟨k, hk⟩ ⟨j, by omega⟩ with hud
  set w := N ⟨k, hk⟩ ⟨j + 1, hj⟩ with hwd
  have hu : u ∈ L.O := hx.2 _ _
  have hw : w ∈ L.O := hx.2 _ _
  obtain ⟨hu0, hui⟩ := ne_zero_and_inv_mem_of_not_uniformizer_dvd hu ((hf ⟨k, hk⟩ ⟨j, by omega⟩ rfl).2 rfl)
  set y := -w * u⁻¹ with hyd
  have hy : y ∈ L.O := Subring.mul_mem _ (Subring.neg_mem _ hw) hui
  have key : ∀ c : K, PiD L (w + u * c) ↔ PiD L (y - c) := fun c => by
    have e : w + u * c = -u * (y - c) := by rw [hyd]; field_simp; ring
    rw [e]
    refine ⟨fun h => ?_, fun h => uniformizer_dvd_mul_left (Subring.neg_mem _ hu) h⟩
    have e2 : y - c = -u⁻¹ * (-u * (y - c)) := by field_simp
    rw [e2]; exact uniformizer_dvd_mul_left (Subring.neg_mem _ hui) h
  have hall : ∀ c : L.rep, (∀ r : Fin m, (r : ℕ) = k → PiD L (N r ⟨j + 1, hj⟩ + N r ⟨j, by omega⟩ * (c : K))) ↔
      PiD L (y - c) := fun c => by
    rw [← key]
    refine ⟨fun h => h ⟨k, hk⟩ rfl, fun h r hr => ?_⟩
    have : r = ⟨k, hk⟩ := Fin.ext hr
    rw [this]; exact h
  obtain ⟨r0, ⟨hr0, hP0⟩, huniq⟩ := L.rep_uniq y hy
  rw [Finset.card_eq_one]
  refine ⟨⟨r0, hr0⟩, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hall]
  constructor
  · intro h; exact Subtype.ext (huniq c ⟨c.2, h⟩)
  · rintro rfl; exact hP0

theorem mem_shift {j k : ℕ} (hj : j + 1 < m) (hjk : j < k) (x : GL (Fin m) K) (c : L.rep) :
    (rS (L := L) (m := m) (i := j) c)⁻¹ * x ∈ xSet L k (j + 1) ↔
      x ∈ parahoricSet L m (k + 1) ∧ fInd L ((x⁻¹ * rS (L := L) (m := m) (i := j) c : GL (Fin m) K) :
        Matrix (Fin m) (Fin m) K) k (j + 1) := by
  have e : ((rS (L := L) (m := m) (i := j) c)⁻¹ * x)⁻¹ = x⁻¹ * rS (L := L) (m := m) (i := j) c := by rw [mul_inv_rev, inv_inv]
  unfold xSet
  rw [Set.mem_ofPred_eq, e]
  refine and_congr_left' ⟨fun h => ?_, fun h => mul_mem_parahoricSet (representative_inv_mem_parahoricSet hj (by omega) c) h⟩
  have := mul_mem_parahoricSet (rS_mem_parK hj (show j + 1 < k + 1 by omega) c) h
  rwa [mul_inv_cancel_left] at this

end ParahoricRowPartition
end EichlerShimuraIwahori

end

noncomputable section
namespace EichlerShimuraIwahori
namespace ParahoricRowPartition
open IwahoriHeckeStatements ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset IntegralParahoricChain IntegralParahoricChain ParahoricCosetSets ParahoricCosetSets ParahoricRowPartition ParahoricRowPartition

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {A : Type} [CommRing A]

theorem sum_parahoricCellIndicator {j k : ℕ} (hjk : j < k) (hk : k < m) (x : GL (Fin m) K) :
    ∑ c : L.rep, parahoricCellIndicator L A k (j + 1) ((rS (L := L) (m := m) (i := j) c)⁻¹ * x) = parahoricCellIndicator L A k j x := by
  classical
  have hj : j + 1 < m := by omega
  by_cases hx : x ∈ parahoricSet L m (k + 1)
  · by_cases hf : fInd L ((x⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) k j
    · have e : ∀ c : L.rep, ((rS (L := L) (m := m) (i := j) c)⁻¹ * x ∈ xSet L k (j + 1)) ↔
          (∀ r : Fin m, (r : ℕ) = k → PiD L (((x⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) r ⟨j + 1, hj⟩ +
            ((x⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) r ⟨j, by omega⟩ * (c : K))) := fun c => by
        rw [mem_shift hj hjk, indicator_inv_mul_reflectionRep hj]
        exact ⟨fun h => h.2.2, fun h => ⟨hx, hf, h⟩⟩
      simp only [parahoricCellIndicator, e]
      rw [Finset.sum_boole, card_representatives_eq_one hj hk x hx.1 hf, if_pos ⟨hx, hf⟩, Nat.cast_one]
    · rw [show parahoricCellIndicator L A k j x = 0 from if_neg fun h => hf h.2]
      refine Finset.sum_eq_zero fun c _ => if_neg fun h => hf ?_
      rw [mem_shift hj hjk, indicator_inv_mul_reflectionRep hj] at h
      exact h.2.1
  · rw [show parahoricCellIndicator L A k j x = 0 from if_neg fun h => hx h.1]
    refine Finset.sum_eq_zero fun c _ => if_neg fun h => hx ?_
    rw [mem_shift hj hjk] at h
    exact h.1

theorem parahoricIndicator_succ_eq_sum {k : ℕ} (hk : k < m) (g : GL (Fin m) K) :
    indP L A (k + 1) g = ∑ j ∈ Finset.range (k + 1), parahoricCellIndicator L A k j g := by
  classical
  by_cases hg : g ∈ parahoricSet L m (k + 1)
  · obtain ⟨j0, hj0, hf0⟩ := fInd_exists hk g hg
    have e : (Finset.range (k + 1)).filter (fun j => g ∈ xSet L k j) = {j0} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, h⟩; exact fInd_uniq hk (by omega) (by omega) h.2 hf0
      · rintro rfl; exact ⟨by omega, hg, hf0⟩
    simp only [parahoricCellIndicator, indP]
    rw [Finset.sum_boole, e, if_pos hg, Finset.card_singleton, Nat.cast_one]
  · simp only [parahoricCellIndicator, indP]
    rw [if_neg hg]
    exact (Finset.sum_eq_zero fun j _ => if_neg fun h => hg h.1).symm

end ParahoricRowPartition
end EichlerShimuraIwahori

end
end
section

namespace EichlerShimuraIwahori
namespace NestedThetaCommutatorIdentity

variable {R : Type} [Ring R]

def cosetOperatorSum (T : ℕ → R) : ℕ → R
  | 0 => 1
  | j + 1 => 1 + cosetOperatorSum T j * T j

def psiN (θ : ℕ → R) (k : ℕ) : ℕ → R → R
  | 0, X => X
  | n + 1, X => psiN θ k n (θ n * X - X * θ k)

def qPro (θ : ℕ → R) (k : ℕ) : ℕ → R
  | 0 => 1
  | n + 1 => qPro θ k n * (θ n - θ k)

def pPro (q : ℕ) (θ : ℕ → R) (k : ℕ) : ℕ → R
  | 0 => 1
  | n + 1 => pPro q θ k n * (q • θ n - θ k)

variable {θ T : ℕ → R} {k : ℕ}

theorem psiN_add (n : ℕ) (X Y : R) : psiN θ k n (X + Y) = psiN θ k n X + psiN θ k n Y := by
  induction n generalizing X Y with
  | zero => rfl
  | succ n ih =>
    simp only [psiN]
    rw [← ih]; congr 1; noncomm_ring

theorem psiN_mul_right (n : ℕ) (X Z : R) (hZ : Commute Z (θ k)) : psiN θ k n (X * Z) = psiN θ k n X * Z := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    simp only [psiN]
    rw [← ih]; congr 1
    rw [sub_mul, mul_assoc, mul_assoc, mul_assoc, hZ.eq]

theorem psiN_mul_left (n : ℕ) (X S : R) (hk : Commute S (θ k)) (hj : ∀ j, j < n → Commute S (θ j)) :
    psiN θ k n (S * X) = S * psiN θ k n X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    simp only [psiN]
    rw [← ih _ (fun j hj' => hj j (by omega))]; congr 1
    rw [mul_sub, ← mul_assoc, ← mul_assoc, (hj n (by omega)).eq, mul_assoc, mul_assoc]

theorem qPro_comm (n : ℕ) (x : R) (hx : ∀ j, j < n → Commute x (θ j)) (hk : Commute x (θ k)) :
    Commute x (qPro θ k n) := by
  induction n with
  | zero => exact Commute.one_right x
  | succ n ih => exact (ih fun j hj => hx j (by omega)).mul_right ((hx n (by omega)).sub_right hk)

theorem pPro_comm (q n : ℕ) (x : R) (hx : ∀ j, j < n → Commute x (θ j)) (hk : Commute x (θ k)) :
    Commute x (pPro q θ k n) := by
  induction n with
  | zero => exact Commute.one_right x
  | succ n ih => exact (ih fun j hj => hx j (by omega)).mul_right (((hx n (by omega)).smul_right q).sub_right hk)

theorem psiN_eq_mul_of_commute (hθ : ∀ a b, Commute (θ a) (θ b)) (n : ℕ) (X : R) (hX : Commute X (θ k)) :
    psiN θ k n X = qPro θ k n * X := by
  induction n generalizing X with
  | zero => simp [psiN, qPro]
  | succ n ih =>
    simp only [psiN, qPro]
    have e : θ n * X - X * θ k = (θ n - θ k) * X := by rw [sub_mul, hX.eq]
    rw [e, ih _ (((hθ n k).sub_left (hθ k k)).mul_left hX), mul_assoc]

def GoodT (θ T : ℕ → R) (i : ℕ) : Prop := (∀ j, j ≠ i → j ≠ i + 1 → Commute (T i) (θ j)) ∧
  Commute (T i) (θ i * θ (i + 1)) ∧ Commute (T i) (θ i + θ (i + 1))

theorem commute_cosetOperatorSum (n : ℕ) (x : R) (h : ∀ i, i < n → Commute (T i) x) : Commute (cosetOperatorSum T n) x := by
  induction n with
  | zero => exact Commute.one_left x
  | succ n ih =>
    exact (Commute.one_left x).add_left ((ih fun i hi => h i (by omega)).mul_left (h n (by omega)))

theorem twisted_commutator_twice_expand (a b c W : R) : a * (b * W - W * c) - (b * W - W * c) * c = (a * b) * W - (a + b) * W * c + W * c * c := by
  noncomm_ring

theorem psiN_heckeGenerator_mul (i : ℕ) (hG : GoodT θ T i) (hki : k ≠ i) (hki' : k ≠ i + 1) (n : ℕ) (hn : i + 1 < n) (X : R) :
    psiN θ k n (T i * X) = T i * psiN θ k n X := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨hj, hP, hS⟩ := hG
  induction d generalizing X with
  | zero =>
    rw [show i + 1 + 1 + 0 = i + 1 + 1 from rfl]
    simp only [psiN]
    rw [twisted_commutator_twice_expand, twisted_commutator_twice_expand, ← psiN_mul_left i _ (T i) (hj k hki hki') (fun j hj' => hj j (by omega) (by omega))]
    congr 1
    rw [← mul_assoc (θ i * θ (i + 1)), ← hP.eq, ← mul_assoc (θ i + θ (i + 1)), ← hS.eq]
    noncomm_ring
  | succ d ih =>
    rw [show i + 1 + 1 + (d + 1) = (i + 1 + 1 + d) + 1 from rfl]
    simp only [psiN]
    rw [← ih _ (by omega)]
    congr 1
    rw [← mul_assoc, ← (hj _ (by omega) (by omega)).eq]
    noncomm_ring

theorem psiN_cosetOperatorSum_mul (hG : ∀ i, i + 1 < n → GoodT θ T i) (hk : ∀ i, i + 1 < n → k ≠ i ∧ k ≠ i + 1)
    (j : ℕ) (hj : j < n) (X : R) : psiN θ k n (cosetOperatorSum T j * X) = cosetOperatorSum T j * psiN θ k n X := by
  induction j generalizing X with
  | zero => simp [cosetOperatorSum]
  | succ j ih =>
    have e : cosetOperatorSum T (j + 1) * X = X + cosetOperatorSum T j * (T j * X) := by simp only [cosetOperatorSum]; noncomm_ring
    rw [e, psiN_add, ih (by omega), psiN_heckeGenerator_mul j (hG j (by omega)) (hk j (by omega)).1 (hk j (by omega)).2 n
      (by omega)]
    simp only [cosetOperatorSum]; noncomm_ring

end NestedThetaCommutatorIdentity
end EichlerShimuraIwahori

namespace EichlerShimuraIwahori
namespace NestedThetaCommutatorIdentity
open NestedThetaCommutatorIdentity

variable {R : Type} [Ring R] {θ T : ℕ → R} {k : ℕ} (q : ℕ)

theorem rankOne (j : ℕ) (V : R) (hc1 : Commute (T j) (θ j * θ (j + 1))) (hc2 : Commute (T j) (θ k))
    (hb : θ j * T j = T j * θ (j + 1) + (q • θ j - θ j)) (hv : T j * V = q • V)
    (hjk : Commute (θ k) (θ j)) :
    T j * ((θ j - θ k) * θ (j + 1) * V) = θ j * (q • θ (j + 1) - θ k) * V := by
  have hb' : T j * θ (j + 1) = θ j * T j - (q • θ j - θ j) := by rw [hb]; abel
  calc T j * ((θ j - θ k) * θ (j + 1) * V)
      = T j * (θ j * θ (j + 1)) * V - T j * θ k * θ (j + 1) * V := by noncomm_ring
    _ = θ j * θ (j + 1) * (T j * V) - θ k * (T j * θ (j + 1)) * V := by
        rw [hc1.eq, hc2.eq]; noncomm_ring
    _ = θ j * θ (j + 1) * (q • V) - θ k * θ j * (q • V) + θ k * (q • θ j) * V - θ k * θ j * V := by
        rw [hb', show θ k * (θ j * T j - (q • θ j - θ j)) * V =
          θ k * θ j * (T j * V) - θ k * (q • θ j) * V + θ k * θ j * V by noncomm_ring, hv]; abel
    _ = θ j * θ (j + 1) * (q • V) - θ j * θ k * V := by
        simp only [mul_smul_comm, smul_mul_assoc, hjk.eq]; abel
    _ = θ j * (q • θ (j + 1) - θ k) * V := by
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]

theorem gInd (hθ : ∀ a b, Commute (θ a) (θ b)) (hG : ∀ i, i < k → GoodT θ T i)
    (hB : ∀ i, i < k → θ i * T i = T i * θ (i + 1) + (q • θ i - θ i)) (V : R)
    (hV : ∀ i, i + 1 < k → T i * V = q • V) (j : ℕ) (hj : j + 1 ≤ k) :
    qPro θ k (j + 1) * V + cosetOperatorSum T j * (qPro θ k j * θ j) * (q • V - V) = pPro q θ k (j + 1) * V := by
  induction j with
  | zero =>
    simp only [qPro, pPro, cosetOperatorSum, one_mul]
    simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc]; abel
  | succ j ih =>
    have ih := ih (by omega)
    set V' := q • V - V with hV'd
    have hV' : T j * V' = q • V' := by
      rw [hV'd, mul_sub, mul_smul_comm, hV j (by omega), smul_sub]
    have hTk : Commute (T j) (θ k) := (hG j (by omega)).1 k (by omega) (by omega)
    have hTq : Commute (T j) (qPro θ k j) :=
      qPro_comm j _ (fun i hi => (hG j (by omega)).1 i (by omega) (by omega)) hTk
    have s2 : T j * (qPro θ k (j + 1) * θ (j + 1) * V') = qPro θ k j * (θ j * (q • θ (j + 1) - θ k) * V') := by
      rw [← rankOne q j V' (hG j (by omega)).2.1 hTk (hB j (by omega)) hV' (hθ k j)]
      simp only [qPro]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, hTq.eq]; noncomm_ring
    set c := q • θ (j + 1) - θ k with hc
    have hcF : Commute (cosetOperatorSum T j) c := commute_cosetOperatorSum j c fun i hi =>
      (((hG i (by omega)).1 (j + 1) (by omega) (by omega)).smul_right q).sub_right
        ((hG i (by omega)).1 k (by omega) (by omega))
    have hcθ : ∀ a, Commute c (θ a) := fun a => ((hθ (j + 1) a).smul_left q).sub_left (hθ k a)
    have hcQ : ∀ n, Commute c (qPro θ k n) := fun n => qPro_comm n c (fun i _ => hcθ i) (hcθ k)
    have hcP : ∀ n, Commute c (pPro q θ k n) := fun n => pPro_comm q n c (fun i _ => hcθ i) (hcθ k)
    have s3 : cosetOperatorSum T j * (qPro θ k j * (θ j * c * V')) = c * (cosetOperatorSum T j * (qPro θ k j * θ j) * V') := by
      have hcX : Commute c (cosetOperatorSum T j * (qPro θ k j * θ j)) := hcF.symm.mul_right ((hcQ j).mul_right (hcθ j))
      calc cosetOperatorSum T j * (qPro θ k j * (θ j * c * V')) = (cosetOperatorSum T j * (qPro θ k j * θ j)) * c * V' := by noncomm_ring
        _ = c * (cosetOperatorSum T j * (qPro θ k j * θ j)) * V' := by rw [← hcX.eq]
        _ = c * (cosetOperatorSum T j * (qPro θ k j * θ j) * V') := by noncomm_ring
    have e1 : cosetOperatorSum T (j + 1) * (qPro θ k (j + 1) * θ (j + 1)) * V' =
        qPro θ k (j + 1) * θ (j + 1) * V' + cosetOperatorSum T j * (T j * (qPro θ k (j + 1) * θ (j + 1) * V')) := by
      simp only [cosetOperatorSum]; noncomm_ring
    rw [e1, s2, s3, show cosetOperatorSum T j * (qPro θ k j * θ j) * V' = pPro q θ k (j + 1) * V - qPro θ k (j + 1) * V by
      rw [← ih]; abel]
    rw [show qPro θ k (j + 1 + 1) = qPro θ k (j + 1) * (θ (j + 1) - θ k) from rfl,
      show pPro q θ k (j + 1 + 1) = pPro q θ k (j + 1) * c from rfl, mul_sub c, ← mul_assoc c, ← mul_assoc c,
      (hcP _).eq, (hcQ _).eq, hV'd, hc]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]; abel

theorem keyId (hθ : ∀ a b, Commute (θ a) (θ b)) (hG : ∀ i, i < k → GoodT θ T i)
    (hB : ∀ i, i < k → θ i * T i = T i * θ (i + 1) + (q • θ i - θ i)) (V : R)
    (hV : ∀ i, i + 1 < k → T i * V = q • V) (hk : 0 < k) :
    psiN θ k k (cosetOperatorSum T k) * V = pPro q θ k k * V := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have e1 : cosetOperatorSum T (k' + 1) = 1 + cosetOperatorSum T k' * T k' := rfl
  have e2 : psiN θ (k' + 1) (k' + 1) (T k') = psiN θ (k' + 1) k' (θ k' * T k' - T k' * θ (k' + 1)) := rfl
  rw [e1, psiN_add, psiN_cosetOperatorSum_mul (fun i hi => hG i (by omega)) (fun i hi => ⟨by omega, by omega⟩) k' (by omega),
    e2, hB k' (by omega), show T k' * θ (k' + 1) + (q • θ k' - θ k') - T k' * θ (k' + 1) = q • θ k' - θ k' by abel,
    psiN_eq_mul_of_commute hθ _ _ (Commute.one_left _), psiN_eq_mul_of_commute hθ _ _ (((hθ k' _).smul_left q).sub_left (hθ k' _)),
    ← gInd q hθ hG hB V hV k' (by omega)]
  simp only [mul_one, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]

end NestedThetaCommutatorIdentity
end EichlerShimuraIwahori
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace ParahoricIndicatorRecursion
open IwahoriHeckeStatements IwahoriKernelFiniteness KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset IntegralParahoricChain ParahoricCosetSets ParahoricCosetSets ParahoricRowPartition ParahoricRowPartition NestedThetaCommutatorIdentity

section gen
variable {G : Type} [Group G] {A : Type} [CommRing A] {H : Subgroup G}

theorem goodZero : GoodK H (0 : G → A) := ⟨fun _ _ _ _ _ => rfl, ⟨∅, fun x hx => absurd rfl hx⟩⟩

theorem goodSum {ι : Type} (s : Finset ι) (f : ι → G → A) (h : ∀ i ∈ s, GoodK H (f i)) :
    GoodK H (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (GoodK H) (fun _ _ ha hb => goodAdd _ ha hb) goodZero h

variable {M : Type} [AddCommGroup M] [Module A M] (R : HeckeRingModule H A M)

theorem rhoZero : R.rho (0 : G → A) = 0 := by
  have := R.smul 0 (doubleCosetIndicator₃ H 1) (goodInd H 1)
  rwa [zero_smul, zero_smul] at this

theorem rhoSum {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → G → A) (h : ∀ i ∈ s, GoodK H (f i)) :
    R.rho (∑ i ∈ s, f i) = ∑ i ∈ s, R.rho (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [rhoZero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, R.add _ _ (h a (Finset.mem_insert_self a s))
      (goodSum s f fun i hi => h i (Finset.mem_insert_of_mem hi)), ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem leftInvariant_of_good_kernel {ψ : G → A} (hψ : GoodK H ψ) : IsLeftInvariantKernel H ψ := fun k hk x => by
  have := hψ.1 k hk 1 H.one_mem x
  rwa [mul_one] at this

end gen

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {A : Type} [CommRing A]

theorem parahoricIndicator_one : indP L A 1 = doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) 1 := by
  funext g
  unfold indP doubleCosetIndicator₃
  have e : g ∈ parahoricSet L m 1 ↔ ∃ a ∈ iwahoriSubgroup L m, ∃ b ∈ iwahoriSubgroup L m, g = a * 1 * b := by
    rw [mem_parahoricSet_one_iff]
    refine ⟨fun h => ⟨g, h, 1, one_mem _, by simp⟩, ?_⟩
    rintro ⟨a, ha, b, hb, rfl⟩
    rw [mul_one]; exact mul_mem ha hb
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd (e.1 h1) h2 | exact absurd (e.2 h2) h1

theorem parahoricCellIndicator_top {k : ℕ} (hk : k < m) : parahoricCellIndicator (m := m) L A k k = indP (m := m) L A k := by
  funext g
  unfold parahoricCellIndicator indP
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd ((xSet_top hk g).1 h1) h2 | exact absurd ((xSet_top hk g).2 h2) h1

theorem parahoricIndicator_top : indP L A m = fun g => open Classical in if g ∈ integralGL₂ L m then (1 : A) else 0 := by
  funext g
  unfold indP
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd ((mem_parahoricSet_top_iff g).1 h1) h2 | exact absurd ((mem_parahoricSet_top_iff g).2 h2) h1

end ParahoricIndicatorRecursion
end EichlerShimuraIwahori

end

noncomputable section
namespace EichlerShimuraIwahori
namespace ParahoricIndicatorRecursion
open IwahoriHeckeStatements IwahoriKernelFiniteness KernelConvolutionRepresentatives ResidueClassRepresentatives DiagonalConjugationEntries ElementaryUnipotentIwahori SimpleReflectionDoubleCoset IntegralParahoricChain ParahoricCosetSets ParahoricCosetSets ParahoricRowPartition ParahoricRowPartition NestedThetaCommutatorIdentity
  ParahoricIndicatorRecursion

theorem cosetOperatorSum_mul_eq_sum {R' : Type} [Ring R'] (T B : ℕ → R') (k : ℕ) (h : ∀ j, j < k → B j = T j * B (j + 1)) :
    cosetOperatorSum T k * B k = ∑ j ∈ Finset.range (k + 1), B j := by
  suffices hs : ∀ n, n ≤ k → cosetOperatorSum T n * B n = ∑ j ∈ Finset.range (n + 1), B j from hs k le_rfl
  intro n hn
  induction n with
  | zero => simp [cosetOperatorSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    simp only [cosetOperatorSum]
    rw [h n (by omega)]
    noncomm_ring

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {A : Type} [CommRing A]

theorem reflection_conv_indicator_succ {j k : ℕ} (hjk : j < k) (hk : k < m) (hg : GoodK (iwahoriSubgroup L m) (parahoricCellIndicator L A k (j + 1))) :
    cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (simpleReflectionGL m j)) (parahoricCellIndicator L A k (j + 1)) = parahoricCellIndicator L A k j := by
  funext x
  rw [convolution_indK_eq_sum_representatives (rsS (by omega : j + 1 < m)) _ (leftInvariant_of_good_kernel hg) x]
  exact sum_parahoricCellIndicator hjk hk x

variable (hcl : ∀ f g : GL (Fin m) K → A, GoodK (iwahoriSubgroup L m) f → GoodK (iwahoriSubgroup L m) g →
  GoodK (iwahoriSubgroup L m) (cosetKernelConvolution₂ (iwahoriSubgroup L m) f g))

include hcl in
theorem goodK_parahoricCellIndicator {k : ℕ} (hk : k < m) (hP : GoodK (iwahoriSubgroup L m) (indP L A k)) (d : ℕ) (hd : d ≤ k) :
    GoodK (iwahoriSubgroup L m) (parahoricCellIndicator L A k (k - d)) := by
  induction d with
  | zero => rw [Nat.sub_zero, parahoricCellIndicator_top hk]; exact hP
  | succ d ih =>
    have e : k - d = (k - (d + 1)) + 1 := by omega
    have ih' := ih (by omega)
    rw [e] at ih'
    rw [← reflection_conv_indicator_succ (by omega) hk ih']
    exact hcl _ _ (goodInd _ _) ih'

include hcl in
theorem goodK_parahoricIndicator (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) : GoodK (iwahoriSubgroup L m) (indP L A k) := by
  induction k, hk using Nat.le_induction with
  | base => rw [parahoricIndicator_one]; exact goodInd _ _
  | succ k hk ih =>
    have e : indP L A (k + 1) = ∑ j ∈ Finset.range (k + 1), parahoricCellIndicator L A k j :=
      funext fun g => by rw [parahoricIndicator_succ_eq_sum (m := m) (L := L) (A := A) (k := k) (by omega) g, Finset.sum_apply]
    rw [e]
    refine goodSum _ _ fun j hj => ?_
    have := goodK_parahoricCellIndicator hcl (k := k) (by omega) (ih (by omega)) (k - j) (by omega)
    rwa [show k - (k - j) = j by have := Finset.mem_range.mp hj; omega] at this

variable {M : Type} [AddCommGroup M] [Module A M] (R : HeckeRingModule (iwahoriSubgroup L m) A M)

def parahoricIndicatorOperator₂ (k : ℕ) : Module.End A M := R.rho (indP L A k)

theorem eOne : parahoricIndicatorOperator₂ R 1 = 1 := by unfold parahoricIndicatorOperator₂; rw [parahoricIndicator_one]; exact R.one

include hcl in
theorem eInv (k i : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hik : i + 1 < k) :
    simpleReflectionHeckeOperator L R i * parahoricIndicatorOperator₂ R k = L.q • parahoricIndicatorOperator₂ R k := by
  have hP := goodK_parahoricIndicator hcl k hk1 hkm
  have hc : cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (simpleReflectionGL m i)) (indP L A k) = (L.q : A) • indP L A k := by
    funext x
    rw [convolution_indK_eq_sum_representatives (rsS (by omega : i + 1 < m)) _ (leftInvariant_of_good_kernel hP) x]
    have h1 : ∀ c : L.rep, indP L A k ((rS (L := L) (m := m) (i := i) c)⁻¹ * x) = indP L A k x := fun c => by
      have e : (rS (L := L) (m := m) (i := i) c)⁻¹ * x ∈ parahoricSet L m k ↔ x ∈ parahoricSet L m k :=
        ⟨fun h => by simpa using mul_mem_parahoricSet (rS_mem_parK (by omega) hik c) h,
          fun h => mul_mem_parahoricSet (representative_inv_mem_parahoricSet (by omega) hik c) h⟩
      unfold indP
      split_ifs with h2 h3 h3 <;> first | rfl | exact absurd (e.1 h2) h3 | exact absurd (e.2 h3) h2
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, L.rep_card, Pi.smul_apply, nsmul_eq_mul,
      smul_eq_mul]
  unfold simpleReflectionHeckeOperator parahoricIndicatorOperator₂
  rw [← R.mul _ _ (goodInd _ _) hP, hc, R.smul _ _ hP, Nat.cast_smul_eq_nsmul]

include hcl in
theorem eRec (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) : parahoricIndicatorOperator₂ R (k + 1) = cosetOperatorSum (simpleReflectionHeckeOperator L R) k * parahoricIndicatorOperator₂ R k := by
  classical
  have hP := goodK_parahoricIndicator hcl k hk1 (by omega)
  have hX : ∀ j, j ≤ k → GoodK (iwahoriSubgroup L m) (parahoricCellIndicator L A k j) := fun j hj => by
    have := goodK_parahoricCellIndicator hcl hkm hP (k - j) (by omega)
    rwa [show k - (k - j) = j by omega] at this
  have e : indP L A (k + 1) = ∑ j ∈ Finset.range (k + 1), parahoricCellIndicator L A k j :=
    funext fun g => by rw [parahoricIndicator_succ_eq_sum hkm g, Finset.sum_apply]
  unfold parahoricIndicatorOperator₂
  rw [e, rhoSum R _ _ fun j hj => hX j (by have := Finset.mem_range.mp hj; omega), ← parahoricCellIndicator_top hkm]
  refine (cosetOperatorSum_mul_eq_sum _ (fun j => R.rho (parahoricCellIndicator L A k j)) k fun j hj => ?_).symm
  unfold simpleReflectionHeckeOperator
  rw [← R.mul _ _ (goodInd _ _) (hX (j + 1) hj), reflection_conv_indicator_succ hj hkm (hX (j + 1) hj)]

end ParahoricIndicatorRecursion
end EichlerShimuraIwahori

end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace SphericalSpanStability
open IwahoriHeckeStatements NestedThetaCommutatorIdentity

variable (h : IwahoriHeckeKernelRelations) {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {A : Type} [CommRing A] {M : Type}
  [AddCommGroup M] [Module A M] (R : HeckeRingModule (iwahoriSubgroup L m) A M) (hq : IsUnit (L.q : A))

include hq in
theorem qUnit : IsUnit (L.q • (1 : Module.End A M)) := by
  have : L.q • (1 : Module.End A M) = algebraMap A (Module.End A M) (L.q : A) := by
    rw [Algebra.algebraMap_eq_smul_one, IwahoriHeckeIntertwiners.natCast_smul_end_eq_nsmul]
  rw [this]; exact hq.map _

include h hq in
theorem thComm (a b : ℕ) : Commute (thM L R a) (thM L R b) := by
  obtain ⟨hU, hUc, -, -⟩ := IwahoriHeckeIntertwiners.ringRel h L R hq
  rw [IwahoriHeckeIntertwiners.theta_eq_bernsteinTheta, IwahoriHeckeIntertwiners.theta_eq_bernsteinTheta]
  exact BernsteinThetaCommutation.commute_bernsteinTheta hU (fun j k => (hUc j k).eq) a b

include h hq in
theorem thUnit (a : ℕ) : IsUnit (thM L R a) := by
  obtain ⟨hU, -, -, -⟩ := IwahoriHeckeIntertwiners.ringRel h L R hq
  rw [IwahoriHeckeIntertwiners.theta_eq_bernsteinTheta]
  exact BernsteinThetaCommutation.unitTh (qUnit (M := M) hq) hU a

include h hq in
theorem tPair (i : ℕ) (hi : i + 1 < m) : Commute (simpleReflectionHeckeOperator L R i) (thM L R i * thM L R (i + 1)) := by
  obtain ⟨hU, hUc, -, hr⟩ := IwahoriHeckeIntertwiners.ringRel h L R hq
  rw [IwahoriHeckeIntertwiners.theta_eq_bernsteinTheta, IwahoriHeckeIntertwiners.theta_eq_bernsteinTheta]
  exact BernsteinThetaCommutation.reflection_commute_bernsteinTheta_mul_succ (T := simpleReflectionHeckeOperator L R) hU (fun j k => (hUc j k).eq) i (hr i hi).2.1

include h hq in
theorem bernstein_relation_theta_mul (i : ℕ) (hi : i + 1 < m) :
    thM L R i * simpleReflectionHeckeOperator L R i = simpleReflectionHeckeOperator L R i * thM L R (i + 1) + (L.q • thM L R i - thM L R i) := by
  have B2 := ((IwahoriHeckeIntertwiners.ringRel h L R hq).2.2.2 i hi).2.2.1
  have hc : Commute (L.q • thM L R i - thM L R i) (thM L R (i + 1)) :=
    ((thComm h R hq i (i + 1)).smul_left _).sub_left (thComm h R hq i (i + 1))
  have h1 : thM L R (i + 1) * (thM L R i * simpleReflectionHeckeOperator L R i) =
      thM L R (i + 1) * (simpleReflectionHeckeOperator L R i * thM L R (i + 1) + (L.q • thM L R i - thM L R i)) := by
    calc thM L R (i + 1) * (thM L R i * simpleReflectionHeckeOperator L R i)
        = (thM L R i * thM L R (i + 1)) * simpleReflectionHeckeOperator L R i := by rw [← mul_assoc, (thComm h R hq (i + 1) i).eq]
      _ = simpleReflectionHeckeOperator L R i * (thM L R i * thM L R (i + 1)) := (tPair h R hq i hi).eq.symm
      _ = (simpleReflectionHeckeOperator L R i * thM L R i) * thM L R (i + 1) := by rw [mul_assoc]
      _ = (thM L R (i + 1) * simpleReflectionHeckeOperator L R i + (L.q • thM L R i - thM L R i)) * thM L R (i + 1) := by rw [B2]
      _ = thM L R (i + 1) * (simpleReflectionHeckeOperator L R i * thM L R (i + 1) + (L.q • thM L R i - thM L R i)) := by
        rw [add_mul, mul_add, mul_assoc, hc.eq]
  exact (thUnit h R hq (i + 1)).mul_left_cancel h1

include h hq in
theorem goodT_theta_heckeOperator (i : ℕ) (hi : i + 1 < m) : GoodT (thM L R) (simpleReflectionHeckeOperator L R) i := by
  obtain ⟨hU, -, -, hr⟩ := IwahoriHeckeIntertwiners.ringRel h L R hq
  refine ⟨fun j hj hj' => ?_, tPair h R hq i hi, ?_⟩
  · rw [IwahoriHeckeIntertwiners.theta_eq_bernsteinTheta]
    exact BernsteinThetaCommutation.commute_bernsteinTheta_of_commute hU j ((hr i hi).2.1 j hj') ((hr i hi).2.1 (j + 1) (by omega))
  · have B2 := (hr i hi).2.2.1
    have B1 := bernstein_relation_theta_mul h R hq i hi
    show simpleReflectionHeckeOperator L R i * (thM L R i + thM L R (i + 1)) = (thM L R i + thM L R (i + 1)) * simpleReflectionHeckeOperator L R i
    rw [mul_add, add_mul, B2, B1]
    abel

end SphericalSpanStability
end EichlerShimuraIwahori

end

noncomputable section
namespace EichlerShimuraIwahori
namespace SphericalSpanStability
open IwahoriHeckeStatements IwahoriKernelFiniteness

variable (h : IwahoriHeckeKernelRelations) {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {A : Type} [CommRing A] {M : Type}
  [AddCommGroup M] [Module A M] (R : HeckeRingModule (iwahoriSubgroup L m) A M) (hq : IsUnit (L.q : A))

def sphericalGeneratedSubmodule : Submodule A M := Submodule.span A {y | ∃ (f : GL (Fin m) K → A) (x' : M), GoodK (iwahoriSubgroup L m) f ∧
  y = R.rho f (R.rho (fun g => open Classical in if g ∈ integralGL₂ L m then 1 else 0) x')}

include h in
theorem stabRho (g : GL (Fin m) K → A) (hg : GoodK (iwahoriSubgroup L m) g) (y : M) (hy : y ∈ sphericalGeneratedSubmodule R) :
    R.rho g y ∈ sphericalGeneratedSubmodule R := by
  have hcl := (h K L m A).1
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f, x', hf, rfl⟩ := hz
    refine Submodule.subset_span ⟨cosetKernelConvolution₂ (iwahoriSubgroup L m) g f, x', hcl g f hg hf, ?_⟩
    rw [R.mul g f hg hf]; rfl
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

theorem one_mem' (x' : M) :
    R.rho (fun g => open Classical in if g ∈ integralGL₂ L m then 1 else 0) x' ∈ sphericalGeneratedSubmodule R := by
  refine Submodule.subset_span ⟨doubleCosetIndicator₃ (iwahoriSubgroup L m) 1, x', goodInd _ _, ?_⟩
  rw [R.one]; rfl

include h hq in
theorem stabTh (j : ℕ) (y : M) (hy : y ∈ sphericalGeneratedSubmodule R) : thM L R j y ∈ sphericalGeneratedSubmodule R := by
  obtain ⟨hU, -, hU0, hr⟩ := IwahoriHeckeIntertwiners.ringRel h L R hq
  induction j generalizing y with
  | zero =>
    have e : thM L R 0 = iwahoriOperatorU₂ L R 1 := by
      unfold thM; rw [hU0, Ring.inverse_one, mul_one, pow_zero, one_smul]
    rw [e]; exact stabRho h R _ (goodInd _ _) y hy
  | succ j ih =>
    by_cases hj : j + 1 < m
    · obtain ⟨T2, -, -, -⟩ := hr j hj
      have B1 := SphericalSpanStability.bernstein_relation_theta_mul h R hq j hj
      set T := simpleReflectionHeckeOperator L R j
      set D := T - (L.q • (1 : Module.End A M) - 1) with hD
      have hDT : D * T = L.q • (1 : Module.End A M) := by
        rw [hD, sub_mul, T2, sub_mul, smul_mul_assoc, one_mul]; abel
      have hTθ : T * thM L R (j + 1) = thM L R j * D := by
        rw [hD]; simp only [mul_sub, mul_smul_comm, mul_one]; rw [B1]; abel
      have e : L.q • thM L R (j + 1) = D * thM L R j * D := by
        rw [← one_mul (thM L R (j + 1)), ← smul_mul_assoc, ← hDT, mul_assoc, hTθ, ← mul_assoc]
      have hDs : ∀ z ∈ sphericalGeneratedSubmodule R, D z ∈ sphericalGeneratedSubmodule R := fun z hz => by
        have hz' : D z = T z - (L.q • z - z) := by simp [hD]
        rw [hz']
        exact sub_mem (stabRho h R _ (goodInd _ _) z hz) (sub_mem (Submodule.smul_of_tower_mem _ _ hz) hz)
      have h1 : (L.q : A) • thM L R (j + 1) y ∈ sphericalGeneratedSubmodule R := by
        rw [← LinearMap.smul_apply, IwahoriHeckeIntertwiners.natCast_smul_end_eq_nsmul, e]
        exact hDs _ (ih _ (hDs y hy))
      have h2 := Submodule.smul_mem _ ((hq.unit⁻¹ : Aˣ) : A) h1
      rwa [smul_smul, hq.val_inv_mul, one_smul] at h2
    · have e1 : iwahoriOperatorU₂ L R (j + 1 + 1) = iwahoriOperatorU₂ L R (j + 1) := by
        unfold iwahoriOperatorU₂; rw [IwahoriKernelFiniteness.lam_ge L m (j + 1 + 1) (by omega), IwahoriKernelFiniteness.lam_ge L m (j + 1) (by omega)]
      have e : thM L R (j + 1) = ((L.q : A) ^ (j + 1)) • 1 := by
        unfold thM; rw [e1, Ring.mul_inverse_cancel _ (hU _)]
      rw [e]
      exact Submodule.smul_mem _ _ hy

include h hq in
theorem sphericalGenerated_stable_closure_theta (c : Module.End A M) (hc : c ∈ Submonoid.closure (Set.range (thM L R))) (y : M)
    (hy : y ∈ sphericalGeneratedSubmodule R) : c y ∈ sphericalGeneratedSubmodule R := by
  induction hc using Submonoid.closure_induction generalizing y with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact stabTh h R hq j y hy
  | one => exact hy
  | mul a b _ _ ha hb => exact ha _ (hb y hy)

end SphericalSpanStability
end EichlerShimuraIwahori

end
end
section

namespace EichlerShimuraIwahori
namespace ThetaDiscriminantDivisibility
open NestedThetaCommutatorIdentity NestedThetaCommutatorIdentity

variable {R : Type} [Ring R] {θ T E : ℕ → R} (q : ℕ)

def pNeg (θ : ℕ → R) (k : ℕ) : ℕ → R
  | 0 => 1
  | n + 1 => pNeg θ k n * (θ k - q • θ n)

def yPro (θ : ℕ → R) : ℕ → R
  | 0 => 1
  | k + 1 => yPro θ k * pNeg q θ k k

def jSet (θ E : ℕ → R) (k : ℕ) : AddSubgroup R :=
  AddSubgroup.closure {z | ∃ c ∈ Submonoid.closure (Set.range θ), ∃ b, z = c * E k * b}

variable {k : ℕ}

theorem gen_mem {c : R} (hc : c ∈ Submonoid.closure (Set.range θ)) (b : R) : c * E k * b ∈ jSet θ E k :=
  AddSubgroup.subset_closure ⟨c, hc, b, rfl⟩

theorem jSet_mulR {z : R} (hz : z ∈ jSet θ E k) (b : R) : z * b ∈ jSet θ E k := by
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨c, hc, b', rfl⟩ := hx
    rw [mul_assoc]; exact gen_mem hc _
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | neg x _ hx => rw [neg_mul]; exact neg_mem hx

theorem jSet_mulL {c z : R} (hc : c ∈ Submonoid.closure (Set.range θ)) (hz : z ∈ jSet θ E k) : c * z ∈ jSet θ E k := by
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨c', hc', b', rfl⟩ := hx
    rw [← mul_assoc, ← mul_assoc]; exact gen_mem (mul_mem hc hc') _
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | neg x _ hx => rw [mul_neg]; exact neg_mem hx

theorem commute_of_mem_closure_range (hθ : ∀ a b, Commute (θ a) (θ b)) {c : R} (hc : c ∈ Submonoid.closure (Set.range θ)) (j : ℕ) :
    Commute c (θ j) := by
  induction hc using Submonoid.closure_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hθ a j
  | one => exact Commute.one_left _
  | mul x y _ _ hx hy => exact hx.mul_left hy

theorem pNeg_comm (n : ℕ) (x : R) (hx : ∀ j, Commute x (θ j)) : Commute x (pNeg q θ k n) := by
  induction n with
  | zero => exact Commute.one_right x
  | succ n ih => exact ih.mul_right ((hx k).sub_right ((hx n).smul_right q))

theorem yPro_comm (hθ : ∀ a b, Commute (θ a) (θ b)) (n : ℕ) (j : ℕ) : Commute (yPro q θ n) (θ j) := by
  induction n with
  | zero => exact Commute.one_left _
  | succ n ih => exact ih.mul_left (pNeg_comm q n (θ j) fun i => hθ j i).symm

theorem pNeg_eq (n : ℕ) : pNeg q θ k n = (-1) ^ n * pPro q θ k n := by
  induction n with
  | zero => simp [pNeg, pPro]
  | succ n ih =>
    simp only [pNeg, pPro, ih, pow_succ]
    rw [show θ k - q • θ n = -1 * (q • θ n - θ k) by rw [neg_one_mul, neg_sub]]
    rw [mul_assoc, mul_assoc, ← mul_assoc (pPro q θ k n), ((Commute.neg_one_left _).eq.symm), mul_assoc]

theorem negPow_mem {S : AddSubgroup R} (n : ℕ) {w : R} (hw : w ∈ S) : (-1 : R) ^ n * w ∈ S := by
  rcases neg_one_pow_eq_or R n with h | h <;> rw [h]
  · rw [one_mul]; exact hw
  · rw [neg_one_mul]; exact neg_mem hw

variable {m : ℕ}

theorem E_comm (hG : ∀ i, i + 1 < m → GoodT θ T i) (hE1 : E 1 = 1)
    (hErec : ∀ k, 1 ≤ k → k < m → E (k + 1) = cosetOperatorSum T k * E k) (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (j : ℕ) (hj : k ≤ j) : Commute (E k) (θ j) := by
  induction k, hk using Nat.le_induction generalizing j with
  | base => rw [hE1]; exact Commute.one_left _
  | succ k hk ih =>
    rw [hErec k hk (by omega)]
    exact (commute_cosetOperatorSum k (θ j) fun i hi => (hG i (by omega)).1 j (by omega) (by omega)).mul_left
      (ih (by omega) j (by omega))

theorem psiN_mul_mem_jSet (hEk : Commute (E k) (θ k)) (n : ℕ) (X : R) (hX : X * E k ∈ jSet θ E (k + 1)) :
    psiN θ k n X * E k ∈ jSet θ E (k + 1) := by
  induction n generalizing X with
  | zero => exact hX
  | succ n ih =>
    apply ih
    rw [sub_mul, mul_assoc (θ n), mul_assoc X, ← hEk.eq, ← mul_assoc X]
    exact sub_mem (jSet_mulL (Submonoid.subset_closure ⟨n, rfl⟩) hX) (jSet_mulR hX _)

theorem chain (hθ : ∀ a b, Commute (θ a) (θ b)) (hG : ∀ i, i + 1 < m → GoodT θ T i)
    (hB : ∀ i, i + 1 < m → θ i * T i = T i * θ (i + 1) + (q • θ i - θ i)) (hE1 : E 1 = 1)
    (hErec : ∀ k, 1 ≤ k → k < m → E (k + 1) = cosetOperatorSum T k * E k)
    (hEinv : ∀ k i, k ≤ m → i + 1 < k → T i * E k = q • E k) (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    yPro q θ k ∈ jSet θ E k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show yPro q θ 1 = 1 * E 1 * 1 by simp [yPro, pNeg, hE1]]
    exact gen_mem (one_mem _) _
  | succ k hk ih =>
    have ih := ih (by omega)
    have hc : Commute (yPro q θ k) (pNeg q θ k k) := pNeg_comm q k _ (yPro_comm q hθ k)
    rw [show yPro q θ (k + 1) = pNeg q θ k k * yPro q θ k from hc.eq]
    have key : pNeg q θ k k * E k ∈ jSet θ E (k + 1) := by
      rw [pNeg_eq, mul_assoc, ← keyId q hθ (fun i hi => hG i (by omega)) (fun i hi => hB i (by omega)) (E k)
        (fun i hi => hEinv k i (by omega) hi) (by omega)]
      refine negPow_mem k (psiN_mul_mem_jSet (E_comm hG hE1 hErec k hk (by omega) k le_rfl) k _ ?_)
      rw [← hErec k hk (by omega), show E (k + 1) = 1 * E (k + 1) * 1 by simp]
      exact gen_mem (one_mem _) _
    suffices h : ∀ z ∈ jSet θ E k, pNeg q θ k k * z ∈ jSet θ E (k + 1) from h _ ih
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨c, hcm, b, rfl⟩ := hx
      rw [← mul_assoc, ← mul_assoc, ← (pNeg_comm q k c (commute_of_mem_closure_range hθ hcm)).eq, mul_assoc c]
      exact jSet_mulR (jSet_mulL hcm key) b
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | neg x _ hx => rw [mul_neg]; exact neg_mem hx

end ThetaDiscriminantDivisibility
end EichlerShimuraIwahori

namespace EichlerShimuraIwahori
namespace ThetaDiscriminantDivisibility
open ThetaDiscriminantDivisibility

variable {R : Type} [Ring R] (θ : ℕ → R) (q : ℕ)

theorem dvdDelta (hθ : ∀ a b, Commute (θ a) (θ b)) (m : ℕ) :
    ∃ w : R, (((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2).toList.map
      fun p => θ p.1 - q • θ p.2).prod = yPro q θ m * w := by
  classical
  set C := Subring.closure (Set.range θ) with hC
  let _ : CommRing C := Subring.closureCommRingOfComm (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact hθ a b)
  let θC : ℕ → C := fun j => ⟨θ j, Subring.subset_closure ⟨j, rfl⟩⟩
  let fC : ℕ × ℕ → C := fun p => θC p.1 - q • θC p.2
  have hsub : ∀ p, C.subtype (fC p) = θ p.1 - q • θ p.2 := fun p => by
    simp only [fC, map_sub, map_nsmul]; rfl
  have hpN : ∀ k n, pNeg q θC k n = ∏ i ∈ Finset.range n, fC (k, i) := by
    intro k n
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.prod_range_succ, ← ih]; rfl
  have hyP : ∀ n, yPro q θC n = ∏ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.2 < p.1), fC p := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p : ℕ × ℕ => p.2 < p.1) =
          (Finset.range n ×ˢ Finset.range n).filter (fun p : ℕ × ℕ => p.2 < p.1) ∪
            (Finset.range n).image (fun i => (n, i)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, hb⟩, hab⟩
          by_cases han : a = n
          · exact Or.inr ⟨b, by omega, han.symm, rfl⟩
          · exact Or.inl ⟨⟨by omega, by omega⟩, hab⟩
        · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨i, hi, rfl, rfl⟩)
          · exact ⟨⟨by omega, by omega⟩, hab⟩
          · exact ⟨⟨by omega, by omega⟩, hi⟩
      have hd : Disjoint ((Finset.range n ×ˢ Finset.range n).filter (fun p : ℕ × ℕ => p.2 < p.1))
          ((Finset.range n).image (fun i => (n, i))) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1
        simp only [Finset.mem_image, Prod.mk.injEq] at h2
        obtain ⟨i, -, rfl, -⟩ := h2
        omega
      rw [e, Finset.prod_union hd, Finset.prod_image (fun i _ j _ h => (Prod.mk.inj h).2), ← ih, ← hpN]
      rfl
  have hcN : ∀ k n, C.subtype (pNeg q θC k n) = pNeg q θ k n := by
    intro k n
    induction n with
    | zero => exact map_one _
    | succ n ih => rw [pNeg, pNeg, map_mul, ih, map_sub, map_nsmul]; rfl
  have hcy : ∀ n, C.subtype (yPro q θC n) = yPro q θ n := by
    intro n
    induction n with
    | zero => exact map_one _
    | succ n ih => rw [yPro, yPro, map_mul, ih, hcN]
  let e : Fin m × Fin m ↪ ℕ × ℕ := ⟨fun p => ((p.1 : ℕ), (p.2 : ℕ)), fun p p' h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)⟩
  have hss : (Finset.range m ×ˢ Finset.range m).filter (fun p : ℕ × ℕ => p.2 < p.1) ⊆
      ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2).map e := by
    rintro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    rw [Finset.mem_map]
    refine ⟨(⟨a, h.1.1⟩, ⟨b, h.1.2⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    intro hab
    have := congrArg Fin.val hab
    simp at this <;> omega
  obtain ⟨w, hw⟩ := Finset.prod_dvd_prod_of_subset _ _ fC hss
  refine ⟨C.subtype w, ?_⟩
  have hL : (((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2).toList.map
      fun p => θ p.1 - q • θ p.2) = (((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2).toList.map
      fun p => fC (e p)).map C.subtype := by
    rw [List.map_map]
    congr 1
  rw [hL, ← map_list_prod, Finset.prod_map_toList, ← Finset.prod_map _ e fC, hw, map_mul, ← hyP, hcy]

end ThetaDiscriminantDivisibility
end EichlerShimuraIwahori
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriSphericalGeneration
open IwahoriHeckeStatements

theorem sphTh (h : IwahoriHeckeKernelRelations) (K : Type) [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) (A : Type) [CommRing A] (M : Type)
    [AddCommGroup M] [Module A M] (R : HeckeRingModule (iwahoriSubgroup L m) A M) (hq : IsUnit (L.q : A)) (x : M) :
    ((((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2).toList.map fun p =>
      thM L R p.1 - (L.q : A) • thM L R p.2).prod) x ∈
    Submodule.span A {y | ∃ c ∈ Submonoid.closure (Set.range (thM L R)), ∃ x',
      y = c (R.rho (fun g => open Classical in if g ∈ integralGL₂ L m then 1 else 0) x')} := by
  have hcl := (h K L m A).1
  have hΔ : ((((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2).toList.map fun p =>
      thM L R p.1 - (L.q : A) • thM L R p.2)) =
      ((((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2).toList.map fun p =>
      thM L R p.1 - L.q • thM L R p.2)) := by
    congr 1; funext p; rw [IwahoriHeckeIntertwiners.natCast_smul_end_eq_nsmul]
  rw [hΔ]
  obtain ⟨w, hw⟩ := ThetaDiscriminantDivisibility.dvdDelta (thM L R) L.q (SphericalSpanStability.thComm h R hq) m
  rw [hw]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have h1K : R.rho (fun g : GL (Fin 0) K => open Classical in if g ∈ integralGL₂ L 0 then (1 : A) else 0) = 1 := by
      have e : (fun g : GL (Fin 0) K => open Classical in if g ∈ integralGL₂ L 0 then (1 : A) else 0) =
          doubleCosetIndicator₃ (iwahoriSubgroup L 0) 1 := by
        funext g
        have hg : g = 1 := Units.ext (Subsingleton.elim _ _)
        subst hg
        rw [if_pos (one_mem _), KernelConvolutionRepresentatives.ind_mem ⟨1, one_mem _, 1, one_mem _, by simp⟩]
      rw [e, R.one]
    refine Submodule.subset_span ⟨1, one_mem _, (ThetaDiscriminantDivisibility.yPro L.q (thM L R) 0 * w) x, ?_⟩
    rw [h1K]; rfl
  · have mem := ThetaDiscriminantDivisibility.chain L.q (SphericalSpanStability.thComm h R hq) (fun i hi => SphericalSpanStability.goodT_theta_heckeOperator h R hq i hi)
      (fun i hi => SphericalSpanStability.bernstein_relation_theta_mul h R hq i hi) (ParahoricIndicatorRecursion.eOne R) (fun k hk hkm => ParahoricIndicatorRecursion.eRec hcl R k hk hkm)
      (fun k i hkm hik => ParahoricIndicatorRecursion.eInv hcl R k i (by omega) hkm hik) m hm le_rfl
    have mem2 := ThetaDiscriminantDivisibility.jSet_mulR mem w
    suffices hs : ∀ z ∈ ThetaDiscriminantDivisibility.jSet (thM L R) (ParahoricIndicatorRecursion.parahoricIndicatorOperator₂ R) m, z x ∈ Submodule.span A {y | ∃ c ∈
        Submonoid.closure (Set.range (thM L R)), ∃ x',
        y = c (R.rho (fun g => open Classical in if g ∈ integralGL₂ L m then 1 else 0) x')} from hs _ mem2
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨c, hc, b, rfl⟩ := hz
      refine Submodule.subset_span ⟨c, hc, b x, ?_⟩
      simp only [ParahoricIndicatorRecursion.parahoricIndicatorOperator₂, ParahoricIndicatorRecursion.parahoricIndicator_top]
      rfl
    | zero => exact zero_mem _
    | add a b _ _ ha hb => rw [LinearMap.add_apply]; exact add_mem ha hb
    | neg a _ ha => rw [LinearMap.neg_apply]; exact neg_mem ha

end IwahoriSphericalGeneration

theorem ihSph_of (h : IwahoriHeckeStatements.IwahoriHeckeKernelRelations) : IwahoriHeckeStatements.IwahoriHeckeSphericalGeneration := by
  intro K _ L m A _ M _ _ R hq _
  refine ⟨1, fun x => ?_⟩
  rw [pow_one]
  have hs := IwahoriSphericalGeneration.sphTh h K L m A M R hq x
  refine Submodule.span_le.mpr ?_ hs
  rintro y ⟨c, hc, x', rfl⟩
  exact SphericalSpanStability.sphericalGenerated_stable_closure_theta h R hq c hc _ (SphericalSpanStability.one_mem' R x')

end EichlerShimuraIwahori

end

end
