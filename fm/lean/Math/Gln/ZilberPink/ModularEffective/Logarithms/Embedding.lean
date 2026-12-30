import Mathlib
import Gln.ZilberPink.ModularEffective.Defs
import Gln.ZilberPink.ModularEffective.Logarithms.RamanujanSystem

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective.B

open Filter Topology MvPolynomial
open ZilberPinkModular.Z (AnalyticOnUnitIntervalAlgebra OpenUnitInterval)

noncomputable section

abbrev EmbeddingIndex₂ (n : ℕ) : Type := (Fin n × Fin 4) ⊕ ((Fin n × Fin 4) ⊕ Unit)

def RamanujanArcVector {n : ℕ} (z : Fin n → AnalyticOnUnitIntervalAlgebra) (him : ∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im) (i : Fin n) : Fin 4 → AnalyticOnUnitIntervalAlgebra :=
  ![tAn (z i) (him i), ramanujanPArc (z i) (him i), ramanujanQArc (z i) (him i), rAn (z i) (him i)]

def fractionRingCoordinates [IsDomain AnalyticOnUnitIntervalAlgebra] {n : ℕ} (z : Fin n → AnalyticOnUnitIntervalAlgebra) (him : ∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im)
    (gv : Fin n → Fin 4 → ℂ) : EmbeddingIndex₂ n → FractionRing AnalyticOnUnitIntervalAlgebra :=
  Sum.elim (fun p => algebraMap AnalyticOnUnitIntervalAlgebra _ (RamanujanArcVector z him p.1 p.2))
    (Sum.elim (fun p => algebraMap ℂ _ (gv p.1 p.2)) fun _ => algebraMap AnalyticOnUnitIntervalAlgebra _ parameterArc)

def wI {n : ℕ} (q : Option (Fin n)) : EmbeddingIndex₂ n := q.elim (.inr (.inr ())) fun b => .inl (b, 0)

def ArcCoordinate {n : ℕ} (z : Fin n → AnalyticOnUnitIntervalAlgebra) (him : ∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im) (q : Option (Fin n)) : AnalyticOnUnitIntervalAlgebra :=
  q.elim parameterArc fun b => tAn (z b) (him b)

theorem yF_wI_eq_arcCoordinate [IsDomain AnalyticOnUnitIntervalAlgebra] {n : ℕ} (z : Fin n → AnalyticOnUnitIntervalAlgebra) (him : ∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im)
    (gv : Fin n → Fin 4 → ℂ) (q : Option (Fin n)) :
    fractionRingCoordinates z him gv (wI q) = algebraMap AnalyticOnUnitIntervalAlgebra _ (ArcCoordinate z him q) := by cases q <;> rfl

theorem evC_arcCoordinate {n : ℕ} (z : Fin n → AnalyticOnUnitIntervalAlgebra) (him : ∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im) (s : OpenUnitInterval)
    (q : Option (Fin n)) : evC s (ArcCoordinate z him q) = MoebiusArgument z q s := by cases q <;> rfl

theorem evC_algebraMap (s : OpenUnitInterval) (c : ℂ) : evC s (algebraMap ℂ AnalyticOnUnitIntervalAlgebra c) = c := rfl

theorem key_ne [IsDomain AnalyticOnUnitIntervalAlgebra] {k : IntermediateField ℚ ℂ} {E : IntermediateField k (FractionRing AnalyticOnUnitIntervalAlgebra)}
    (φ : E →ₐ[k] ℂ) {u : E} (h : (u : FractionRing AnalyticOnUnitIntervalAlgebra) ≠ 0) : φ u ≠ 0 := fun h' =>
  h (by simp [(map_eq_zero φ).1 h'])

variable [IsDomain AnalyticOnUnitIntervalAlgebra] {n : ℕ} {k : IntermediateField ℚ ℂ}

set_option maxHeartbeats 800000 in
theorem tr_ram (z : Fin n → AnalyticOnUnitIntervalAlgebra) (him : ∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im) (gv : Fin n → Fin 4 → ℂ)
    (D0 : Derivation ℂ (FractionRing AnalyticOnUnitIntervalAlgebra) (FractionRing AnalyticOnUnitIntervalAlgebra))
    (hD0 : ∀ f : AnalyticOnUnitIntervalAlgebra, ∃ g : AnalyticOnUnitIntervalAlgebra, (g : OpenUnitInterval → ℂ) = ZilberPinkModular.Z.dt f ∧
      D0 (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) f) = algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) g)
    {E : IntermediateField k (FractionRing AnalyticOnUnitIntervalAlgebra)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : EmbeddingIndex₂ n → E)
    (hy1 : ∀ j, (y' j : FractionRing AnalyticOnUnitIntervalAlgebra) = fractionRingCoordinates z him gv j)
    (hl1 : ∀ j, (l' j : FractionRing AnalyticOnUnitIntervalAlgebra) = D0 (fractionRingCoordinates z him gv j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (s0 : OpenUnitInterval) (i : Fin n) :
    Ram D (φ (y' (.inl (i, 0)))) (φ (y' (.inl (i, 1)))) (φ (y' (.inl (i, 2)))) (φ (y' (.inl (i, 3)))) := by
  show _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Ne, ← sub_eq_zero, ← map_pow, ← map_pow, ← map_sub]
    refine key_ne φ ?_
    push_cast [hy1]
    exact qrF (z i) (him i) s0
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 1)) : FractionRing AnalyticOnUnitIntervalAlgebra) =
      ((l' (.inl (i, 0)) * (y' (.inl (i, 1)) ^ 2 - y' (.inl (i, 2))) : E) : FractionRing AnalyticOnUnitIntervalAlgebra) by
        push_cast [hl1, hy1]; exact (ramanujan_system_fractionRing D0 hD0 (z i) (him i)).1))
    simpa only [map_mul, map_sub, map_pow] using this
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 2)) : FractionRing AnalyticOnUnitIntervalAlgebra) =
      ((l' (.inl (i, 0)) * (4 * (y' (.inl (i, 1)) * y' (.inl (i, 2)) - y' (.inl (i, 3)))) : E) :
        FractionRing AnalyticOnUnitIntervalAlgebra) by
        push_cast [hl1, hy1]; exact (ramanujan_system_fractionRing D0 hD0 (z i) (him i)).2.1))
    simpa only [map_mul, map_sub, map_ofNat] using this
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 3)) : FractionRing AnalyticOnUnitIntervalAlgebra) =
      ((l' (.inl (i, 0)) * (6 * (y' (.inl (i, 1)) * y' (.inl (i, 3)) - y' (.inl (i, 2)) ^ 2)) : E) :
        FractionRing AnalyticOnUnitIntervalAlgebra) by
        push_cast [hl1, hy1]; exact (ramanujan_system_fractionRing D0 hD0 (z i) (him i)).2.2))
    simpa only [map_mul, map_sub, map_ofNat, map_pow] using this

set_option synthInstance.maxHeartbeats 200000 in
theorem derivation_eq_zero_iff_arc_const (z : Fin n → AnalyticOnUnitIntervalAlgebra) (him : ∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im) (gv : Fin n → Fin 4 → ℂ)
    (D0 : Derivation ℂ (FractionRing AnalyticOnUnitIntervalAlgebra) (FractionRing AnalyticOnUnitIntervalAlgebra))
    (hker : ∀ u : FractionRing AnalyticOnUnitIntervalAlgebra, D0 u = 0 → ∃ c : ℂ, algebraMap ℂ (FractionRing AnalyticOnUnitIntervalAlgebra) c = u)
    {E : IntermediateField k (FractionRing AnalyticOnUnitIntervalAlgebra)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : EmbeddingIndex₂ n → E)
    (hl1 : ∀ j, (l' j : FractionRing AnalyticOnUnitIntervalAlgebra) = D0 (fractionRingCoordinates z him gv j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (i : Fin n) : D (φ (y' (.inl (i, 0)))) = 0 ↔ ∃ c, ∀ s, (z i : OpenUnitInterval → ℂ) s = c := by
  rw [hD, map_eq_zero, ← ZeroMemClass.coe_eq_zero, hl1]
  show D0 (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (tAn (z i) (him i))) = 0 ↔ _
  have hκ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · intro h
    obtain ⟨d, hd⟩ := hker _ h
    rw [IsScalarTower.algebraMap_apply ℂ AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra)] at hd
    have h2 := IsFractionRing.injective AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) hd
    refine ⟨12 * d / (2 * Real.pi * Complex.I), fun s => ?_⟩
    have h3 := congrArg (evC s) h2
    rw [evC_algebraMap, evC_tAn] at h3
    rw [eq_div_iff hκ, h3]
    simp only [tA]
    ring
  · rintro ⟨c, hc⟩
    have e : tAn (z i) (him i) = algebraMap ℂ AnalyticOnUnitIntervalAlgebra (2 * Real.pi * Complex.I * c / 12) := ext_ev fun s => by
      rw [evC_algebraMap, evC_tAn]
      simp only [tA, hc s]
    rw [e, ← IsScalarTower.algebraMap_apply, D0.map_algebraMap]

theorem tr_const (z : Fin n → AnalyticOnUnitIntervalAlgebra) (him : ∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im) (gv : Fin n → Fin 4 → ℂ)
    (D0 : Derivation ℂ (FractionRing AnalyticOnUnitIntervalAlgebra) (FractionRing AnalyticOnUnitIntervalAlgebra))
    {E : IntermediateField k (FractionRing AnalyticOnUnitIntervalAlgebra)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : EmbeddingIndex₂ n → E)
    (hl1 : ∀ j, (l' j : FractionRing AnalyticOnUnitIntervalAlgebra) = D0 (fractionRingCoordinates z him gv j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (i : Fin n) (e : Fin 4) : D (φ (y' (.inr (.inl (i, e))))) = 0 := by
  rw [hD]
  have : l' (.inr (.inl (i, e))) = 0 := Subtype.ext (by
    rw [hl1, ZeroMemClass.coe_zero]
    exact D0.map_algebraMap _)
  rw [this, map_zero]

theorem map_moebius_relation (z : Fin n → AnalyticOnUnitIntervalAlgebra) (him : ∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im) (gv : Fin n → Fin 4 → ℂ)
    {E : IntermediateField k (FractionRing AnalyticOnUnitIntervalAlgebra)} (φ : E →ₐ[k] ℂ) (y' : EmbeddingIndex₂ n → E)
    (hy1 : ∀ j, (y' j : FractionRing AnalyticOnUnitIntervalAlgebra) = fractionRingCoordinates z him gv j) (s0 : OpenUnitInterval) (i : Fin n) (o : Option (Fin n))
    (hmo : ∀ s, gv i 2 * MoebiusArgument z o s + gv i 3 ≠ 0 ∧
      tA (z i) s * (gv i 2 * MoebiusArgument z o s + gv i 3) = gv i 0 * MoebiusArgument z o s + gv i 1) :
    φ (y' (.inr (.inl (i, 2)))) * φ (y' (wI o)) + φ (y' (.inr (.inl (i, 3)))) ≠ 0 ∧
      φ (y' (.inl (i, 0))) * (φ (y' (.inr (.inl (i, 2)))) * φ (y' (wI o)) + φ (y' (.inr (.inl (i, 3))))) =
        φ (y' (.inr (.inl (i, 0)))) * φ (y' (wI o)) + φ (y' (.inr (.inl (i, 1)))) := by
  have hAn : tAn (z i) (him i) * (algebraMap ℂ AnalyticOnUnitIntervalAlgebra (gv i 2) * ArcCoordinate z him o + algebraMap ℂ AnalyticOnUnitIntervalAlgebra (gv i 3)) =
      algebraMap ℂ AnalyticOnUnitIntervalAlgebra (gv i 0) * ArcCoordinate z him o + algebraMap ℂ AnalyticOnUnitIntervalAlgebra (gv i 1) := ext_ev fun s => by
    simp only [map_mul, map_add, evC_algebraMap, evC_arcCoordinate, evC_tAn]
    exact (hmo s).2
  refine ⟨?_, ?_⟩
  · rw [← map_mul, ← map_add]
    refine key_ne φ ?_
    push_cast [hy1]
    rw [yF_wI_eq_arcCoordinate]
    show algebraMap ℂ (FractionRing AnalyticOnUnitIntervalAlgebra) (gv i 2) * _ + algebraMap ℂ (FractionRing AnalyticOnUnitIntervalAlgebra) (gv i 3) ≠ 0
    rw [IsScalarTower.algebraMap_apply ℂ AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (gv i 2),
      IsScalarTower.algebraMap_apply ℂ AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (gv i 3), ← map_mul, ← map_add]
    refine ne_of s0 ?_
    simp only [map_mul, map_add, evC_algebraMap, evC_arcCoordinate]
    exact (hmo s0).1
  · have := congrArg φ (Subtype.ext (show
      ((y' (.inl (i, 0)) * (y' (.inr (.inl (i, 2))) * y' (wI o) + y' (.inr (.inl (i, 3)))) : E) : FractionRing AnalyticOnUnitIntervalAlgebra) =
      ((y' (.inr (.inl (i, 0))) * y' (wI o) + y' (.inr (.inl (i, 1))) : E) : FractionRing AnalyticOnUnitIntervalAlgebra) by
        push_cast [hy1]
        rw [yF_wI_eq_arcCoordinate]
        have h := congrArg (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra)) hAn
        simp only [map_mul, map_add, ← IsScalarTower.algebraMap_apply ℂ AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra)] at h
        exact h))
    simpa only [map_mul, map_add] using this

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem tr_rel (z : Fin n → AnalyticOnUnitIntervalAlgebra) (him : ∀ i s, 0 < ((z i : OpenUnitInterval → ℂ) s).im) (gv : Fin n → Fin 4 → ℂ)
    (hj : ∀ i, (fun s => ZilberPinkModular.modularJComplex ((z i : OpenUnitInterval → ℂ) s)) ∈ AnalyticOnUnitIntervalAlgebra)
    {E : IntermediateField k (FractionRing AnalyticOnUnitIntervalAlgebra)} (φ : E →ₐ[k] ℂ) (y' : EmbeddingIndex₂ n → E)
    (hy1 : ∀ j, (y' j : FractionRing AnalyticOnUnitIntervalAlgebra) = fractionRingCoordinates z him gv j) (s0 : OpenUnitInterval) (G : MvPolynomial (Fin n) k) :
    aeval (ZilberPinkModular.jInvariantOfEisenstein (fun i => φ (y' (.inl (i, 2)))) (fun i => φ (y' (.inl (i, 3))))) G = 0 ↔
      ∀ s, aeval (fun i => ZilberPinkModular.modularJComplex ((z i : OpenUnitInterval → ℂ) s)) G = 0 := by
  let jY : Fin n → AnalyticOnUnitIntervalAlgebra := fun i => ⟨_, hj i⟩
  let xE : Fin n → E := fun i => 1728 * y' (.inl (i, 2)) ^ 3 / (y' (.inl (i, 2)) ^ 3 - y' (.inl (i, 3)) ^ 2)
  have e1 : ZilberPinkModular.jInvariantOfEisenstein (fun i => φ (y' (.inl (i, 2)))) (fun i => φ (y' (.inl (i, 3)))) = fun i => φ (xE i) := by
    funext i; simp only [ZilberPinkModular.jInvariantOfEisenstein, xE, map_div₀, map_mul, map_pow, map_sub, map_ofNat]
  have e2 : (fun i => E.val (xE i)) = fun i => IsScalarTower.toAlgHom k AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (jY i) := by
    funext i
    show ((xE i : E) : FractionRing AnalyticOnUnitIntervalAlgebra) = algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (jY i)
    simp only [xE]
    push_cast [hy1]
    exact xF (z i) (him i) s0 (jY i) fun s => rfl
  rw [e1, ← comp_aeval_apply, map_eq_zero, ← map_eq_zero E.val, comp_aeval_apply, e2, ← comp_aeval_apply,
    map_eq_zero_iff _ (by exact IsFractionRing.injective AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra))]
  exact ⟨fun h s => by
      have := congrArg ((evC s).restrictScalars k) h
      rwa [map_zero, comp_aeval_apply] at this,
    fun h => ext_ev fun s => by
      have := comp_aeval_apply jY ((evC s).restrictScalars k) G
      rw [AlgHom.restrictScalars_apply] at this
      rw [this, map_zero]
      exact h s⟩

end

end ModularEffective.B
