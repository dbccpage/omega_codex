import Gln.GaussianModel.MaassForms.TwoLegs.Covers.Defs
import Gln.GaussianModel.Foundations.Hecke.LaplaceTransforms
import Gln.GaussianModel.Foundations.Hecke.CompactDual
import Gln.GaussianModel.Foundations.Hecke.LFunctions.FunctionalEquation
import Gln.GaussianModel.Foundations.Ideles.Main
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.Haar

noncomputable section
namespace Maass.Legs.Frobenius
open GaussianFoundations NumberField Filter GaussianFoundations.HeckeCharacters₂ GaussianFoundations.Statement
open GaussianFoundations.Ideles (Place pnorm primeClass Idele U pos)
open scoped Pointwise

variable {F : Type} [Field F] [NumberField F] {p q : ℕ}

variable (F) in
def units (p : ℕ) : Subgroup (Cl F) := .map (QuotientGroup.mk' _)
  { carrier := {x : Idele F | x ∈ Ideles.level F 1 ∧ ∀ v : Place F, (p : 𝓞 F) ∉ v.asIdeal → Ideles.fin v x = 1}
    one_mem' := ⟨one_mem _, by simp⟩
    mul_mem' := fun a b => ⟨mul_mem a.1 b.1, fun v m => by simp [a.2 v m, b.2 v m]⟩
    inv_mem' := fun a => ⟨inv_mem a.1, fun v m => by simp [a.2 v m]⟩ }

theorem mem_units {c : Cl F} : c ∈ units F p ↔ c ∈ unitsAt F p := .rfl

theorem units_le : units F p ≤ U F 1 := Subgroup.map_mono fun _ h => h.1

theorem isCompact_units : IsCompact (units F p : Set (Cl F)) := by
  refine (Ideles.isCompact_level.inter_right (t := {x | ∀ v : Place F, (p : 𝓞 F) ∉ v.asIdeal → Ideles.fin v x = 1}) ?_).image QuotientGroup.continuous_mk
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (Ideles.continuous_fin v) continuous_const

theorem exists_separating {a : Cl F} (z : pos a = 0) (n : a ∉ units F p ⊔ units F q) :
    ∃ χ : Cl F →ₜ* Circle, (∀ u ∈ units F p ⊔ units F q, χ u = 1) ∧ χ a ≠ 1 := by
  have closed : IsClosed ((units F p ⊔ units F q : Subgroup (Cl F)) : Set (Cl F)) := by
    rw [Subgroup.mul_normal]; exact (isCompact_units.mul isCompact_units).isClosed
  have zero c (m : c ∈ units F p ⊔ units F q) : pos c = 0 := Ideles.pos_of_U (sup_le units_le units_le m)
  let f := Ideles.toQuotient _ closed zero
  let _ : CommGroup (Ideles.quotient _ closed zero).ker := { mul_comm := fun _ _ => Subtype.ext (mul_comm' _ _) }
  let g := ContinuousMonoidHom.comp ⟨Zeros.toKer _, Zeros.continuous_toKer _⟩ f.map
  have ker {c} (z : pos c = 0) : g c = 1 ↔ c ∈ units F p ⊔ units F q := by
    rw [← Ideles.toQuotient_eq_one (closed := closed) (zero := zero), Subtype.ext_iff]
    change Flow.phase _ (f.map c) = 1 ↔ f.map c = 1
    conv_rhs => rw [← Flow.real_mul_phase _ (f.map c), f.pos_map, z, Flow.real_zero, one_mul]
  obtain ⟨χ, h⟩ := exists_char (mt (ker z).1 n)
  exact ⟨χ.comp g, fun u m => (congrArg χ ((ker (zero u m)).2 m)).trans (map_one χ), h⟩

theorem exists_xi (χ : Cl F →ₜ* Circle) (h : ∀ τ : ℝ, (∀ c, χ c = normChar F τ c) → τ = 0) : ∃ (ψ : Hecke F) (m : ℕ) (Λ : ℂ → ℂ), ψ.IsXi m 0 Λ ∧
    (∀ᶠ v : Place F in cofinite, ψ.χ v.asIdeal = χ (primeClass v)) ∧
      ∀ p : ℕ, (∀ u ∈ units F p, χ u = 1) → ∀ v : Place F, (p : 𝓞 F) ∈ v.asIdeal → ψ.χ v.asIdeal = χ (primeClass v) := by
  obtain ⟨φ, (same : Matches χ φ), unram⟩ := exists_hecke (pull χ) (pull_diag χ)
  obtain ⟨ψ, prim, le, -, -, eq⟩ := φ.exists_primitive
  obtain ⟨m, τ, Λ, xi⟩ := ψ.exists_xi prim
  have val {v : Place F} (c : IsCoprime v.asIdeal φ.𝔪) := (eq _ c).trans (same.prime c).symm
  refine ⟨ψ, m, Λ, ?_, (Ideal.finite_factors φ.ne_bot).eventually_cofinite_notMem.mono fun v n => val (coprime_iff.2 n),
    fun p triv v mem => val ((unram v).1 fun u e => triv _ ⟨Ideles.atFin v u, ⟨⟨by simp, fun w => ?_⟩,
      fun w n => Ideles.fin_ne (fun e : w = v => n (e ▸ mem)) _⟩, rfl⟩)⟩
  · obtain rfl | n := eq_or_ne m 0
    · refine ⟨by simp, by simp, xi.entire, fun b => ?_, xi.symm, fun l => by simpa using xi.eq l⟩
      obtain ⟨C, le⟩ := xi.growth b
      refine ⟨|C| * (1 + |τ|) ^ 2, fun s l => (le s l).trans ?_⟩
      rw [mul_assoc, ← mul_pow]
      have : ‖s - τ * Complex.I‖ ≤ ‖s‖ + |τ| := (norm_sub_le ..).trans (by simp)
      gcongr
      · exact le_abs_self C
      · simp only [Complex.ofReal_zero, zero_mul, sub_zero]; nlinarith [abs_nonneg τ, norm_nonneg s]
    · have := same.isPower_iff.1 fun 𝔞 nz c => (eq 𝔞 c).symm.trans ((xi.power n).1 𝔞 nz (Hecke.coprime_mono c le))
      rwa [h τ fun c => Circle.ext ((this c).trans (normChar_apply ..).symm)] at xi
  have one : ‖(Ideles.fin w (Ideles.atFin v u)).1‖ = 1 := by
    obtain rfl | n := eq_or_ne w v
    · rw [← map_one (Valued.v (R := w.adicCompletion F))] at e
      simpa using le_antisymm (Valued.toNormedField.norm_le_iff.2 e.le) (Valued.toNormedField.norm_le_iff.2 e.ge)
    · simp [Ideles.fin_ne n]
  exact ⟨one, by simpa [one, sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max (Ideles.fin w (Ideles.atFin v u)).1 (-1)⟩

end Maass.Legs.Frobenius
