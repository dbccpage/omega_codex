import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.PeriodFrame
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.FrobeniusInertiaGeneration
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Conjugacy
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.IdempotentGluing
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.WeilGroupDegree
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.MonodromyScaling

open Filter Matrix IsDedekindDomain
open NumberField hiding Place

namespace ReciprocityAllWeights.LocalGlobalCompatibility

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {m : ℤ}
  {R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {v : HeightOneSpectrum (𝓞 F)}
  {V V' : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

set_option maxHeartbeats 400000

open PeriodRingTheory (GalK)
open Topology

variable (R V e) in
structure HasMatrices (c : PadicAlgCl ℓ) (Z : Matrix (Fin r) (Fin r) (PeriodRing ℓ)) : Prop where
  smooth : ∀ᶠ g in 𝓝 1, Fixes (fun g => matrixOf R (Periods.restrict e g)) g Z
  der_eq : c • Z.map (der ℓ) = Z * up V.N
  weil_eq : ∀ (φ : (WeilDeligneTheory.ptV F v).W) (g : GalK ℚ_[ℓ]) (j : ℕ), Periods.restrict e g = φ → IsFrobeniusPow (WeilDeligneTheory.ptV F v).P ℓ j φ.val →
    up (matrixOf R (Periods.restrict e g)) * Z.map (weil j g) = Z * up (V.ρ φ)

variable {c : PadicAlgCl ℓ} {Y Z : Matrix (Fin r) (Fin r) (PeriodRing ℓ)}

theorem HasMatrices.add (h : HasMatrices R V e c Y) (k : HasMatrices R V e c Z) : HasMatrices R V e c (Y + Z) :=
  ⟨(h.1.and k.1).mono fun g m => by rw [Fixes, Matrix.map_add _ (map_add _), Matrix.mul_add, m.1, m.2],
    by rw [Matrix.map_add _ (map_add _), smul_add, h.2, k.2, Matrix.add_mul],
    fun φ g j a b => by rw [Matrix.map_add _ (map_add _), Matrix.mul_add, h.3 φ g j a b, k.3 φ g j a b, Matrix.add_mul]⟩

theorem HasMatrices.smul (mem_iff : ∀ z : CharactersWithLocalConditions.Zb, z ∈ (WeilDeligneTheory.ptV F v).P ↔ ‖e z‖ < 1) {η : PeriodRing ℓ} (mem : η ∈ constants ℓ)
    (h : HasMatrices R V e c Z) : HasMatrices R V e c (η • Z) := by
  obtain ⟨lift, lifts, isWeil⟩ := exists_lift mem_iff
  refine ⟨((mem_constants.1 mem).and h.1).mono fun g m => by rw [Fixes, map_smul_alg, m.1, Matrix.mul_smul, m.2], ?_, fun φ g j a b => ?_⟩
  · have : (η • Z).map (der ℓ) = η • Z.map (der ℓ) := Matrix.ext fun a b => (der_mul ..).trans (by rw [der_constant mem, zero_mul, zero_add]; rfl)
    rw [this, smul_comm, h.2, Matrix.smul_mul]
  · have w : IsWeil j g := restrict_injective e ((lifts φ).trans a.symm) ▸ isWeil b
    rw [map_smul_alg, w.constant mem, Matrix.mul_smul, h.3 φ g j a b, Matrix.smul_mul]

theorem map_weil_weil {n : Type} (Z : Matrix n n (PeriodRing ℓ)) (i j g h) : (Z.map (weil j h)).map (weil i g) = Z.map (weil (i + j) (g * h)) := by
  rw [weil_mul]; rfl

theorem map_comm {n : Type} (Z : Matrix n n (PeriodRing ℓ)) (a j g) : (Z.map (weil a 1)).map (weil j g) = (Z.map (weil j g)).map (weil a 1) := by
  rw [map_weil_weil, map_weil_weil, add_comm, mul_one, one_mul]

theorem weil_one (a : ℕ) : weil (ℓ := ℓ) a 1 = frob ℓ ^ a := by rw [weil, FontaineMazurTheory.Local.Parameters.AtEll.act_one, one_mul]

theorem HasMatrices.frob (h : HasMatrices R V e 1 Z) (a : ℕ) {X : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)}
    (scale : X * V.N = (c * ℓ ^ a) • (V.N * X)) (comm : ∀ w, X * V.ρ w = V.ρ w * X) : HasMatrices R V e c (Z.map (weil a 1) * up X) := by
  have move {j g} {A B : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} (k : up A * Z.map (weil j g) = Z * up B) :
      up A * (Z.map (weil a 1) * up X).map (weil j g) = Z.map (weil a 1) * up (B * X) := by
    have := congrArg (·.map (weil a 1)) k
    simp only [map_mul_alg, map_up] at this
    rw [map_mul_alg, map_up, map_comm, ← Matrix.mul_assoc, this, up_mul, Matrix.mul_assoc]
  refine ⟨h.1.mono fun g m => ?_, ?_, fun φ g j p q => ?_⟩
  · rw [Fixes, ← weil_zero, move (B := 1) (by rw [weil_zero, up_one, Matrix.mul_one]; exact m), Matrix.one_mul]
  · have one : Z.map (der ℓ) = Z * up V.N := (one_smul ..).symm.trans h.2
    have : (Z.map (weil a 1)).map (der ℓ) = (ℓ : PadicAlgCl ℓ) ^ a • (Z.map (der ℓ)).map (weil a 1) := Matrix.ext fun _ _ => der_weil ..
    rw [map_mul_up, this, one, map_mul_alg, map_up, Matrix.mul_assoc _ (up X), ← up_mul, scale, map_smul, up_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, Matrix.mul_assoc]
  · rw [move (h.3 φ g j p q), ← comm, up_mul, Matrix.mul_assoc]

theorem exists_hasMatrices (cont : Continuous R) (dR : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ R) (hV : IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R) V)
    (ne : c ≠ 0) : ∃ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, (∀ z : CharactersWithLocalConditions.Zb, z ∈ (WeilDeligneTheory.ptV F v).P ↔ ‖e z‖ < 1) ∧ ∃ Z Z', HasMatrices R V e c Z ∧ Z * Z' = 1 := by
  have := (WeilDeligneTheory.ptV F v).max
  obtain ⟨e, A, periods⟩ := Above.exists_isPeriodsOf hV
  obtain ⟨I, f, Φ, G⟩ := exists_generates_top this periods.mem_iff
  obtain ⟨frame⟩ := nonempty_frame cont dR e
  have hA : HasMatrices R V e 1 A := ⟨periods.smooth.mono fun _ h => h.2, (one_smul ..).trans periods.der_eq, periods.weil_eq⟩
  obtain ⟨ε, mem, val, B, inv⟩ := Descent.exists_right_inverse frame hA.1 periods.free
  obtain ⟨η, mem', val', scalar⟩ := exists_idempotent (ℓ := ℓ) (s := {g | act g ε = ε}) mem
  have const := fixed_le (s := {g | act g ε = ε}) mem mem'
  refine ⟨e, periods.mem_iff, exists_glue (constants ℓ) (fun _ _ => HasMatrices.add) (fun _ m _ => HasMatrices.smul periods.mem_iff m)
    (η := fun a => weil a 1 η) (fun a => (mem_constants.1 const).mono fun g k => ?_) (fun a => ?_)
    (fun J h => Descent.eq_top G const val' fun a => weil_one (ℓ := ℓ) a ▸ h a) fun a => ?_⟩
  · rw [act_weil, inv_one, one_mul, mul_one, k]
  · rw [← map_mul, scalar η mem', val', one_smul]
  obtain ⟨X, scale, comm⟩ := exists_scale V (mul_ne_zero ne (pow_ne_zero a (NeZero.ne (ℓ : PadicAlgCl ℓ))))
  refine ⟨_, up X⁻¹.val * (η • B).map (weil a 1), hA.frob a scale comm, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (up X.val), ← up_mul, Units.mul_inv, up_one, Matrix.one_mul, ← map_mul_alg, Matrix.mul_smul, inv, smul_smul,
    mul_comm, scalar ε fun _ => id, val, one_smul, map_smul_alg, Matrix.map_one _ (map_zero _) (map_one _)]

theorem HasMatrices.deg (mem_iff : ∀ z : CharactersWithLocalConditions.Zb, z ∈ (WeilDeligneTheory.ptV F v).P ↔ ‖e z‖ < 1) (h : HasMatrices R V e c Z) {g}
    (mem : Periods.restrict e g ∈ CharactersWithLocalConditions.Gal F) {a b} (deg : PadicHodge.Deg g a b) : (up (matrixOf R (Periods.restrict e g)) * Z.map (act g)).map ⇑(Parameters.AtEll.frob ℓ ^ b) =
      Z.map ⇑(Parameters.AtEll.frob ℓ ^ a) * up (WeilDeligneTheory.subgroupExtendByZero₃ (fun w => V.ρ w) (Periods.restrict e g)) := by
  rw [← weil_one, ← weil_one, ← weil_zero]
  rcases le_total a b with le | le <;> obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  · have pow := isFrobeniusPow_of_deg mem_iff deg
    have w := mem_weil mem_iff mem pow
    have := congrArg (·.map (weil a 1)) (h.3 ⟨_, w⟩ g j rfl pow)
    simp only [map_mul_alg, map_up, map_weil_weil] at this
    rw [map_mul_alg, map_up, map_weil_weil, add_zero, this, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos w]
  · have pow := isFrobeniusPow_inv_of_deg mem_iff deg
    have mem' : Periods.restrict e g⁻¹ ∈ CharactersWithLocalConditions.Gal F := map_inv (Periods.restrict e) g ▸ inv_mem mem
    have w' := mem_weil mem_iff mem' pow
    have w : Periods.restrict e g ∈ (WeilDeligneTheory.ptV F v).W := inv_mem_iff.1 (map_inv (Periods.restrict e) g ▸ w')
    have M := isExtended_matrixOf R
    have one : matrixOf R (Periods.restrict e g) * matrixOf R (Periods.restrict e g⁻¹) = 1 := by
      rw [← M.mul _ mem _ mem', ← map_mul, mul_inv_cancel, map_one, M.one]
    have one' : V.ρ ⟨_, w'⟩ * V.ρ ⟨_, w⟩ = 1 := by
      rw [← map_mul, ← map_one V.ρ]
      exact congrArg _ (Subtype.ext (show Periods.restrict e g⁻¹ * Periods.restrict e g = 1 by rw [← map_mul, inv_mul_cancel, map_one]))
    have := congrArg (fun T => up (matrixOf R (Periods.restrict e g)) * T.map (weil b g) * up (V.ρ ⟨_, w⟩)) (h.3 ⟨_, w'⟩ g⁻¹ j rfl pow)
    simp only [map_mul_alg, map_up, map_weil_weil] at this
    rw [← Matrix.mul_assoc, ← up_mul, one, up_one, Matrix.one_mul, mul_inv_cancel, Matrix.mul_assoc, Matrix.mul_assoc, ← up_mul, one', up_one,
      Matrix.mul_one] at this
    rw [map_mul_alg, map_up, map_weil_weil, add_zero, one_mul, ← this, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos w]

theorem exists_fullBasis (cont : Continuous R) (dR : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ R) (hV : IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R) V)
    (ne : c ≠ 0) : ∃ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, (∀ z : CharactersWithLocalConditions.Zb, z ∈ (WeilDeligneTheory.ptV F v).P ↔ ‖e z‖ < 1) ∧ ∃ Ω : GL (Fin r) (PeriodRing ℓ),
      (∀ᶠ g in 𝓝 1, Fixes (fun g => matrixOf R (Periods.restrict e g)) g Ω.val) ∧ c • Ω.val.map (der ℓ) = Ω.val * up V.N ∧
      ∀ g, Periods.restrict e g ∈ CharactersWithLocalConditions.Gal F → ∀ a b, PadicHodge.Deg g a b → (up (matrixOf R (Periods.restrict e g)) * Ω.val.map (act g)).map ⇑(Parameters.AtEll.frob ℓ ^ b) =
        Ω.val.map ⇑(Parameters.AtEll.frob ℓ ^ a) * up (WeilDeligneTheory.subgroupExtendByZero₃ (fun w => V.ρ w) (Periods.restrict e g)) :=
  let ⟨e, along, Z, Z', h, inv⟩ := exists_hasMatrices cont dR hV ne
  ⟨e, along, ⟨Z, Z', inv, mul_eq_one_comm.1 inv⟩, h.1, h.2, fun _ mem _ _ => h.deg along mem⟩

end ReciprocityAllWeights.LocalGlobalCompatibility
