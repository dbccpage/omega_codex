import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.InertialBlockPurity
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

noncomputable section
namespace DeRhamReciprocity.F.LocalFrobeniusWeights
namespace NormalClosureIsNormal

theorem nrm_closure (K0 : Fld) : IsGaloisOverRat (IntermediateField.normalClosure ℚ K0 Qb) := by
  have hN : Normal ℚ (IntermediateField.normalClosure ℚ K0 Qb) := normalClosure.normal ℚ K0 Qb
  have hle := (IntermediateField.normal_iff_forall_map_le).1 hN
  intro g h hh
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  have hx' : (g⁻¹ : G) • x ∈ IntermediateField.normalClosure ℚ K0 Qb :=
    hle ((g⁻¹ : G) : Qb →ₐ[ℚ] Qb) ⟨x, hx, rfl⟩
  have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ hx'
  change g (h (g⁻¹ x)) = x
  change h (g⁻¹ x) = g⁻¹ x at this
  rw [this]
  exact g.apply_symm_apply x

end NormalClosureIsNormal

theorem exists_frobenius_inertia_field : ExistsFrobeniusInertiaGenerator := by
  intro p _ K0 P hK0 hPm hpP
  have : P.IsMaximal := hPm
  let K : Fld := IntermediateField.normalClosure ℚ K0 Qb
  have hKf : FiniteDimensional ℚ K := normalClosure.is_finiteDimensional ℚ K0 Qb
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
  obtain ⟨τ, hτ⟩ := TameTaylorWilesSystems.TameRingComponents.exists_inertia_generator (l := p) (k := K) (P := P) ⟨hKf, hPm, hpP⟩
  refine ⟨K, IntermediateField.le_normalClosure K0, hKf, NormalClosureIsNormal.nrm_closure K0, WeilDeligneTheory.one_lt_residueCard₁₃ K P,
    φ, hφ, (WeilDeligneTheory.frob_loc hφ).1, LocalLiftingRing.B.eps_frob hPm hpP hφ, τ, hτ,
    (Ine_le_Dec P) hτ.1.1, LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hPm hpP hτ.1.1⟩

end DeRhamReciprocity.F.LocalFrobeniusWeights
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

noncomputable section
namespace DeRhamReciprocity.F.LocalFrobeniusWeights
namespace FrobeniusSplitting

theorem c1_mul' {A : Type} [CommRing A] {θ : G → Aˣ} {H : Subgroup G} (h : IsHom H (PolarisedDeformation.c1 θ)) :
    ∀ a ∈ H, ∀ b ∈ H, θ (a * b) = θ a * θ b := fun a ha b hb => by
  have h1 := congrArg (fun m : GL (Fin 1) A => m.val 0 0) (h a ha b hb)
  apply Units.ext
  have h2 : ∀ g, (PolarisedDeformation.c1 θ g).val 0 0 = (θ g : A) := fun g => by simp [PolarisedDeformation.c1, TensorProductLifting.dg]
  have h3 : (PolarisedDeformation.c1 θ a * PolarisedDeformation.c1 θ b).val 0 0 = (θ a : A) * (θ b : A) := by
    show ((PolarisedDeformation.c1 θ a).val * (PolarisedDeformation.c1 θ b).val) 0 0 = _
    rw [Matrix.mul_apply]
    simp [h2]
  simp only [h2, h3] at h1
  simpa using h1

theorem c1_one' {A : Type} [CommRing A] {θ : G → Aˣ} {g : G} (h : PolarisedDeformation.c1 θ g = 1) : θ g = 1 := by
  have := congrArg (fun X : GL (Fin 1) A => X.val 0 0) h
  apply Units.ext
  simpa [PolarisedDeformation.c1, TensorProductLifting.dg] using this

theorem hom_pow {A : Type} [Group A] {θ : G → A} {H : Subgroup G} (h : IsHom H θ) {a : G} (ha : a ∈ H) :
    ∀ n : ℕ, θ (a ^ n) = θ a ^ n
  | 0 => by
    have h1 := h 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at h1
    rw [pow_zero, pow_zero]
    exact mul_eq_left.1 h1.symm
  | n + 1 => by rw [pow_succ, h _ (pow_mem ha n) _ ha, hom_pow h ha n, pow_succ]

theorem frob_split {N K : Fld} [FiniteDimensional ℚ N] [FiniteDimensional ℚ K] {Q : Ideal Zb} [Q.IsMaximal]
    (hNK : N ≤ K) {φ : G} (hφ : IsFrob K Q φ) : ∃ (f : ℕ) (ψ i : G), 0 < f ∧ GaloisComparison.qq K Q = GaloisComparison.qq N Q ^ f ∧
      IsFrob N Q ψ ∧ i ∈ Ine Q ⊓ Gal N ∧ φ = ψ ^ f * i := by
  obtain ⟨f, hf0, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ hNK Q
  obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob N Q
  have hi := (WeilDeligneTheory.isDeg_iff hψ).1 (WeilDeligneTheory.isDeg_sub hNK hf (WeilDeligneTheory.frob_iff.1 hφ))
  refine ⟨f, ψ, _, hf0, hf, hψ, hi, ?_⟩
  rw [mul_one, zpow_natCast, mul_inv_cancel_left]

theorem rpow_sq (q : ℕ) (f : ℕ) (w : ℤ) :
    (((q : ℝ) ^ (-(w : ℝ) / 2)) ^ f) ^ 2 = ((q ^ f : ℕ) : ℝ) ^ (-(w : ℝ)) := by
  have h0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rw [← Real.rpow_mul_natCast h0, ← Real.rpow_mul_natCast h0, Nat.cast_pow, ← Real.rpow_natCast_mul h0]
  congr 1
  push_cast
  ring

end FrobeniusSplitting

open FrobeniusSplitting in
theorem characterUnramifiedPure_holds : CharacterUnramifiedPure := by
  intro p _ ι M Q θ wθ hQm hpQ hθr hW
  obtain ⟨N, hMN, hNf, hun, hfr⟩ := hW
  refine ⟨N, hMN, hNf, fun K hNK hKf => ⟨fun g hg => c1_one' (hun g ⟨hg.1, galMono hNK hg.2⟩), fun φ hφ => ?_⟩⟩
  have : Q.IsMaximal := hQm
  obtain ⟨f, ψ, i, -, hf, hψ, hi, rfl⟩ := frob_split hNK hφ
  have hM : IsHom (Gal M) θ := c1_mul' hθr.1
  have hψM : ψ ∈ Gal M := galMono hMN hψ.1
  have hiM : i ∈ Gal M := galMono hMN hi.2
  have e1 : θ (ψ ^ f * i) = θ ψ ^ f := by
    rw [hM _ (pow_mem hψM f) _ hiM, hom_pow hM hψM f, c1_one' (hun i hi), mul_one]
  rw [e1, hf, ← rpow_sq, ← hfr ψ hψ]
  simp [norm_pow]
end DeRhamReciprocity.F.LocalFrobeniusWeights
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

noncomputable section
namespace DeRhamReciprocity.F.LocalFrobeniusWeights
namespace CharpolyRootPowers
variable {p m : ℕ} [Fact p.Prime]

theorem gen_hom {H : Subgroup G} {A : Rep m (Ol p)} (h : IsHom H A) : IsHom H (gen A) := fun a ha b hb => by
  simp only [gen, h a ha b hb, map_mul]

theorem gen_one {A : Rep m (Ol p)} {g : G} (h : A g = 1) : (gen A g).val = 1 := by
  simp [gen, h]

theorem root_pow (X : Matrix (Fin m) (Fin m) (Ql p)) {f : ℕ} (hf : 0 < f) {α : Ql p}
    (hα : (X ^ f).charpoly.IsRoot α) : ∃ β, X.charpoly.IsRoot β ∧ α = β ^ f := by
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.map_pow_of_pos X hf] at hα
  obtain ⟨β, hβ, rfl⟩ := hα
  exact ⟨β, Matrix.mem_spectrum_iff_isRoot_charpoly.1 hβ, rfl⟩

theorem root_ne_zero (X : GL (Fin m) (Ql p)) {β : Ql p} (hβ : X.val.charpoly.IsRoot β) : β ≠ 0 := by
  rintro rfl
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.zero_mem_iff] at hβ
  exact hβ X.isUnit

end CharpolyRootPowers

open FrobeniusSplitting CharpolyRootPowers in
theorem upA_holds : UpA := by
  intro p m _ ι L' P A hPm hpP hAr hU
  obtain ⟨N, hLN, hNf, hun, hpure⟩ := hU
  refine ⟨N, hLN, hNf, fun K hNK hKf => ⟨fun g hg => gen_one (hun g ⟨hg.1, galMono hNK hg.2⟩), fun φ hφ => ?_⟩⟩
  have : P.IsMaximal := hPm
  obtain ⟨f, ψ, i, hf0, hf, hψ, hi, rfl⟩ := frob_split hNK hφ
  have hM : IsHom (Gal L') (gen A) := gen_hom hAr.1
  have hψM : ψ ∈ Gal L' := galMono hLN hψ.1
  have hiM : i ∈ Gal L' := galMono hLN hi.2
  have e1 : (gen A (ψ ^ f * i)).val = (gen A ψ).val ^ f := by
    rw [hM _ (pow_mem hψM f) _ hiM, hom_pow hM hψM f, Units.val_mul, gen_one (hun i hi), mul_one,
      Units.val_pow_eq_pow_val]
  rw [e1]
  by_cases h0 : ∃ β, (gen A ψ).val.charpoly.IsRoot β
  · obtain ⟨β0, hβ0⟩ := h0
    have hq : 1 < (GaloisComparison.qq K P : ℝ) := by exact_mod_cast WeilDeligneTheory.one_lt_residueCard₁₃ K P
    refine ⟨Real.logb (GaloisComparison.qq K P) ((‖ι β0‖ ^ f) ^ 2), fun α hα => ?_⟩
    obtain ⟨β, hβ, rfl⟩ := root_pow _ hf0 hα
    have hpos : 0 < (‖ι β0‖ ^ f) ^ 2 := by
      have : ι β0 ≠ 0 := (map_ne_zero ι).2 (root_ne_zero _ hβ0)
      positivity
    rw [Real.rpow_logb (by linarith) hq.ne' hpos, map_pow, norm_pow, hpure ψ hψ β β0 hβ hβ0]
  · exact ⟨0, fun α hα => absurd ⟨_, (root_pow _ hf0 hα).choose_spec.1⟩ h0⟩

end DeRhamReciprocity.F.LocalFrobeniusWeights
end
end
section

namespace DeRhamReciprocity.F.LocalFrobeniusWeights
namespace FrobeniusInertiaField

theorem all_three : ExistsFrobeniusInertiaGenerator ∧ CharacterUnramifiedPure ∧ UpA := ⟨exists_frobenius_inertia_field, characterUnramifiedPure_holds, upA_holds⟩

end FrobeniusInertiaField
end DeRhamReciprocity.F.LocalFrobeniusWeights

end
