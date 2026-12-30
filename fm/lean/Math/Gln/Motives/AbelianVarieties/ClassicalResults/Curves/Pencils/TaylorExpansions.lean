import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.MvPowerSeries.Inverse

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open MvPolynomial Pre
open scoped TensorProduct

theorem unramified_rigid {P A T k : Type} [CommRing P] [CommRing A] [CommRing T] [CommRing k] [Algebra P A] [Algebra P T]
    [Algebra.FormallyUnramified P A] [Algebra.EssFiniteType P A] (ρ : T →+* k) [IsLocalHom ρ] (α β : A →ₐ[P] T)
    (h : ∀ a, ρ (α a) = ρ (β a)) : α = β := by
  have h1 (x : A ⊗[P] A) : ρ (Algebra.TensorProduct.productMap α β x) = ρ (α (Algebra.TensorProduct.lmul' P x)) := by
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [h b]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h2 : IsUnit (Algebra.TensorProduct.productMap α β (Algebra.FormallyUnramified.elem P A)) := by
    refine ‹IsLocalHom ρ›.map_nonunit _ ?_
    rw [h1, Algebra.FormallyUnramified.lmul_elem, map_one, map_one]
    exact isUnit_one
  ext a
  have h3 := congrArg (Algebra.TensorProduct.productMap α β) (Algebra.FormallyUnramified.one_tmul_mul_elem (R := P) a)
  rw [map_mul, map_mul, h2.mul_left_inj] at h3
  simpa using h3.symm

variable {S A κ : Type} [CommRing S] [CommRing A] [Algebra S A] {t : κ → A} {h : A}

theorem map_eq_one_of_sub_one_mem {T : Type} [CommRing T] (hh : h - 1 ∈ Ideal.span (Set.range t)) (χ : A →+* T)
    (h0 : ∀ k, χ (t k) = 0) : χ h = 1 := by
  have : Ideal.span (Set.range t) ≤ RingHom.ker χ := Ideal.span_le.2 (by rintro _ ⟨k, rfl⟩; exact h0 k)
  have := this hh
  rwa [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this

theorem etale_rigid (hh : h - 1 ∈ Ideal.span (Set.range t))
    (he : (aeval (R := S) fun k => algebraMap A (Localization.Away h) (t k)).toRingHom.Etale) {T k : Type} [CommRing T] [CommRing k]
    (ρ : T →+* k) [IsLocalHom ρ] (α β : A →+* T) (h1 : α.comp (algebraMap S A) = β.comp (algebraMap S A))
    (h2 : ∀ i, α (t i) = β (t i)) (h3 : ∀ i, ρ (α (t i)) = 0) (h4 : ρ.comp α = ρ.comp β) : α = β := by
  have u1 : (ρ.comp α) h = 1 := map_eq_one_of_sub_one_mem hh _ h3
  have uα : IsUnit (α h) := IsLocalHom.map_nonunit (f := ρ) _ (by rw [← RingHom.comp_apply, u1]; exact isUnit_one)
  have uβ : IsUnit (β h) := IsLocalHom.map_nonunit (f := ρ) _ (by rw [← RingHom.comp_apply, ← h4, u1]; exact isUnit_one)
  let f := (aeval (R := S) fun k => algebraMap A (Localization.Away h) (t k)).toRingHom
  let α' : Localization.Away h →+* T := IsLocalization.Away.lift h uα
  let β' : Localization.Away h →+* T := IsLocalization.Away.lift h uβ
  have eα : α'.comp (algebraMap A _) = α := IsLocalization.Away.lift_comp h uα
  have eβ : β'.comp (algebraMap A _) = β := IsLocalization.Away.lift_comp h uβ
  have e : β'.comp f = α'.comp f := by
    refine ringHom_ext (fun c => ?_) (fun i => ?_)
    · have := RingHom.congr_fun h1 c
      rw [← eα, ← eβ] at this
      simpa [f, IsScalarTower.algebraMap_apply S A (Localization.Away h)] using this.symm
    · have := h2 i
      rw [← eα, ← eβ] at this
      simpa [f] using this.symm
  let := f.toAlgebra
  let := (α'.comp f).toAlgebra
  have : Algebra.Etale (MvPolynomial κ S) (Localization.Away h) := he
  have e' : ρ.comp α' = ρ.comp β' := IsLocalization.ringHom_ext (Submonoid.powers h) (by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, eα, eβ, h4])
  have := unramified_rigid (P := MvPolynomial κ S) ρ ⟨α', fun _ => rfl⟩ ⟨β', fun x => RingHom.congr_fun e x⟩
    (fun a => RingHom.congr_fun e' a)
  have : α' = β' := congrArg AlgHom.toRingHom this
  rw [← eα, ← eβ, this]

theorem etale_expand [Finite κ] (hh : h - 1 ∈ Ideal.span (Set.range t))
    (he : (aeval (R := S) fun k => algebraMap A (Localization.Away h) (t k)).toRingHom.Etale) {T : Type} [CommRing T]
    (χ : A →+* T) (h0 : ∀ k, χ (t k) = 0) : ∃ b : A →+* MvPowerSeries κ T,
      MvPowerSeries.constantCoeff.comp b = χ ∧ (∀ k, b (t k) = .X k) ∧ ∀ c, b (algebraMap S _ c) = .C (χ (algebraMap S _ c)) := by
  have u : IsUnit (χ h) := by rw [map_eq_one_of_sub_one_mem hh _ h0]; exact isUnit_one
  let f := (aeval (R := S) fun k => algebraMap A (Localization.Away h) (t k)).toRingHom
  let χ' : Localization.Away h →+* T := IsLocalization.Away.lift h u
  have eχ (a) : χ' (algebraMap A _ a) = χ a := IsLocalization.Away.lift_eq h u a
  let j : MvPolynomial κ S →+* MvPowerSeries κ T :=
    eval₂Hom ((MvPowerSeries.C.comp χ).comp (algebraMap S A)) MvPowerSeries.X
  let I : Ideal (MvPowerSeries κ T) := Ideal.span (Set.range MvPowerSeries.X)
  let c : Localization.Away h →+* MvPowerSeries κ T ⧸ I := (Ideal.Quotient.mk I).comp (MvPowerSeries.C.comp χ')
  have e : c.comp f = (Ideal.Quotient.mk I).comp j := by
    refine ringHom_ext (fun s => ?_) (fun i => ?_)
    · simp [c, f, j, IsScalarTower.algebraMap_apply S A (Localization.Away h), eχ]
    · have : Ideal.Quotient.mk I (MvPowerSeries.X i) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
      simp [c, f, j, eχ, h0, this]
  obtain ⟨b, hb1, hb2⟩ : ∃ b : Localization.Away h →+* MvPowerSeries κ T, b.comp f = j ∧ (Ideal.Quotient.mk I).comp b = c := by
    let := f.toAlgebra
    let := j.toAlgebra
    have : Algebra.Etale (MvPolynomial κ S) (Localization.Away h) := he
    obtain ⟨b, hb⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := MvPolynomial κ S) (I := I)
      ⟨c, fun x => RingHom.congr_fun e x⟩
    exact ⟨b.toRingHom, RingHom.ext b.commutes, congrArg AlgHom.toRingHom hb⟩
  refine ⟨b.comp (algebraMap A _), RingHom.ext fun a => ?_, fun k => ?_, fun s => ?_⟩
  · have h1 : b (algebraMap A _ a) - MvPowerSeries.C (χ' (algebraMap A _ a)) ∈ I :=
      Ideal.Quotient.eq.1 (RingHom.congr_fun hb2 (algebraMap A _ a))
    have h2 : I ≤ RingHom.ker MvPowerSeries.constantCoeff := Ideal.span_le.2 (by rintro _ ⟨k, rfl⟩; simp)
    have h3 := h2 h1
    rw [RingHom.mem_ker, map_sub, sub_eq_zero, MvPowerSeries.constantCoeff_C, eχ] at h3
    exact h3
  · simpa [f, j] using RingHom.congr_fun hb1 (X k)
  · simpa [f, j, IsScalarTower.algebraMap_apply S A (Localization.Away h)] using RingHom.congr_fun hb1 (C s)

theorem pencilExpand_of {R : Type} [CommRing R] {n g : ℕ} {M : Pre R n} (hE : PencilEtale M g) : PencilExpand M g := by
  intro σ τ υ hP S _ φ N hN T _
  obtain ⟨hA, hB⟩ := hE σ τ υ hP S φ N hN
  refine ⟨fun A χ h0 => ?_, fun B => ?_⟩
  · obtain ⟨h, hh, he⟩ := hA A
    exact etale_expand hh he χ h0
  obtain ⟨-, h, hh, he⟩ := hB B
  refine ⟨fun χ h0 => ?_, fun k _ ρ _ α β h1 h2 h3 h4 =>
    etale_rigid hh he ρ α β h1 (fun _ => h2.trans h3.symm) (fun _ => by rw [h2, map_zero]) h4⟩
  obtain ⟨b, hb1, hb2, hb3⟩ := etale_expand hh he χ fun _ => h0
  refine existsUnique_of_exists_of_unique ⟨b, hb1, hb2 (), hb3⟩ ?_
  rintro b b' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
  have : IsLocalHom (PowerSeries.constantCoeff (R := T)) := ⟨fun _ h => MvPowerSeries.isUnit_iff_constantCoeff.2 h⟩
  exact etale_rigid hh he PowerSeries.constantCoeff b b' (RingHom.ext fun c => (h3 c).trans (h3' c).symm)
    (fun _ => h2.trans h2'.symm) (fun _ => by rw [h2, PowerSeries.constantCoeff_X]) (h1.trans h1'.symm)

end AbelianMotives.ClassicalResults₂.Cv
