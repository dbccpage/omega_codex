import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ParabolicSubgroups
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.CommonEigenfunctional
section
open SymplecticTransfer.LB (cv fx action_sub_mem_coinvariantsKer action_mem_coinvariantsKer_of_conj)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace JacquetLemmaCore
variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ G V}

theorem pow_conj (U₀ : Subgroup G) (δ : G) (hδ : ∀ n ∈ U₀, δ * n * δ⁻¹ ∈ U₀) (k : ℕ) :
    ∀ n ∈ U₀, δ ^ k * n * (δ ^ k)⁻¹ ∈ U₀ := by
  induction k with
  | zero => intro n hn; simpa using hn
  | succ k ih =>
    intro n hn
    have := hδ _ (ih n hn)
    rw [pow_succ', mul_inv_rev]
    convert this using 1
    group

theorem pow_mono (U₀ : Subgroup G) (δ : G) (hδ : ∀ n ∈ U₀, δ * n * δ⁻¹ ∈ U₀) (n : G) (k : ℕ)
    (hk : δ ^ k * n * (δ ^ k)⁻¹ ∈ U₀) : ∀ l ≥ k, δ ^ l * n * (δ ^ l)⁻¹ ∈ U₀ := by
  intro l hl
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  have := pow_conj U₀ δ hδ d _ hk
  rw [pow_add, mul_inv_rev]
  convert this using 1
  group

theorem fin_pow (U U₀ : Subgroup G) (δ : G) (hδ : ∀ n ∈ U₀, δ * n * δ⁻¹ ∈ U₀)
    (hex : ∀ n ∈ U, ∃ k : ℕ, δ ^ k * n * (δ ^ k)⁻¹ ∈ U₀) (S : Finset G) (hS : (S : Set G) ⊆ U) :
    ∃ k : ℕ, ∀ n ∈ S, δ ^ k * n * (δ ^ k)⁻¹ ∈ U₀ := by
  have : ∀ n : G, ∃ k : ℕ, n ∈ U → δ ^ k * n * (δ ^ k)⁻¹ ∈ U₀ := fun n => by
    by_cases h : n ∈ U
    · obtain ⟨k, hk⟩ := hex n h; exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun e => (h e).elim⟩
  choose k0 hk0 using this
  exact ⟨S.sup k0, fun n hn => pow_mono U₀ δ hδ n _ (hk0 n (hS hn)) _ (Finset.le_sup hn)⟩

theorem core (hs : SymplecticTransfer.Smooth π) (U U₀ : Subgroup G) (hc : IsCompact (U₀ : Set G)) (δ : G)
    (hδ : ∀ n ∈ U₀, δ * n * δ⁻¹ ∈ U₀) (hex : ∀ n ∈ U, ∃ k : ℕ, δ ^ k * n * (δ ^ k)⁻¹ ∈ U₀)
    {y : V} (hy : y ∈ fx π U₀) (y0 : y ≠ 0) {ι : Type} (I : Finset ι) (f : ι → G) (hf : ∀ i ∈ I, f i ∈ U₀)
    {c : ℂ} (c0 : c ≠ 0) (hT : ∑ i ∈ I, π (f i * δ) y = c • y) : y ∉ cv π U := by
  set e := LocalHarmonicAnalysis.Jac.ej hs hc with he
  have ey : e y = y := LocalHarmonicAnalysis.Jac.ej_eq_self_of_mem_fx hs hc hy
  have h1 : ∀ v, e (π δ (e v)) = e (π δ v) := fun v => by
    have : π δ (e v - v) ∈ cv π U₀ := action_mem_coinvariantsKer_of_conj (fun a ha => hδ a ha) (LocalHarmonicAnalysis.Jac.ej_sub_mem_cv hs hc v)
    have := LocalHarmonicAnalysis.Jac.ej_eq_zero_of_mem_cv hs hc this
    rwa [map_sub, map_sub, sub_eq_zero] at this
  have h2 : (I.card : ℂ) • e (π δ y) = c • y := by
    have := congrArg e hT
    rw [map_sum, map_smul, ey] at this
    rw [← this]
    have : ∀ i ∈ I, e (π (f i * δ) y) = e (π δ y) := fun i hi => by
      rw [map_mul, Module.End.mul_apply]; exact LocalHarmonicAnalysis.Jac.ej_apply_translate hs hc (hf i hi) _
    rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have hcard : (I.card : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_smul] at h2
    exact y0 ((smul_eq_zero.1 h2.symm).resolve_left c0)
  set a := c / (I.card : ℂ) with ha
  have a0 : a ≠ 0 := div_ne_zero c0 hcard
  have h3 : e (π δ y) = a • y := by
    rw [ha, div_eq_inv_mul, mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  have h4 : ∀ k : ℕ, e (π (δ ^ k) y) = a ^ k • y := fun k => by
    induction k with
    | zero => simpa using ey
    | succ k ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ← h1, ih, map_smul, map_smul, h3, smul_smul, pow_succ]
  intro hcv
  obtain ⟨S, hS, hS2⟩ := TameTaylorWilesSystems.ParahoricBlocks.exists_finset_mem_coinvariantKernel hcv
  obtain ⟨k, hk⟩ := fin_pow U U₀ δ hδ hex S hS
  let J : Subgroup G := U₀.map (MulAut.conj (δ ^ k)⁻¹).toMonoidHom
  have hJ : (S : Set G) ⊆ J := fun n hn => ⟨_, hk n hn, by
    show (δ ^ k)⁻¹ * (δ ^ k * n * (δ ^ k)⁻¹) * ((δ ^ k)⁻¹)⁻¹ = n; group⟩
  have yJ := hS2 J hJ
  have hJc : ∀ b ∈ J, δ ^ k * b * (δ ^ k)⁻¹ ∈ U₀ := by
    rintro b ⟨b', hb', rfl⟩
    have e1 : δ ^ k * ((δ ^ k)⁻¹ * b' * ((δ ^ k)⁻¹)⁻¹) * (δ ^ k)⁻¹ = b' := by group
    exact (congrArg (· ∈ U₀) e1).mpr hb'
  have hz : π (δ ^ k) y ∈ cv π U₀ := action_mem_coinvariantsKer_of_conj hJc yJ
  have := LocalHarmonicAnalysis.Jac.ej_eq_zero_of_mem_cv hs hc hz
  rw [h4 k] at this
  exact y0 ((smul_eq_zero.1 this).resolve_left (pow_ne_zero k a0))

end JacquetLemmaCore
end WeightedShifting
end
end
section
open scoped Classical NumberField
open IsDedekindDomain
noncomputable section
namespace WeightedShifting
namespace StableEigenspaceSup
open TameTaylorWilesSystems TameTaylorWilesSystems.ParahoricBlocks IwahoriCharacters IntegralUnitriangular₂ DoubleCosetRepresentatives₅
open SymplecticTransfer.LB (cv fx action_sub_mem_coinvariantsKer action_mem_coinvariantsKer_of_conj coinvariantsKer_le₂)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (Gv v a) V}

theorem sup_stab (S : Submodule ℂ V) (hS : ∀ d, ∀ z ∈ S, ρ (dgU d) z ∈ S ⊔ cv ρ (UpperUnipotentGroup₃ v a)) (d) :
    ∀ z ∈ S ⊔ cv ρ (UpperUnipotentGroup₃ v a), ρ (dgU d) z ∈ S ⊔ cv ρ (UpperUnipotentGroup₃ v a) := fun z hz => by
  obtain ⟨s, hs0, c, hc0, rfl⟩ := Submodule.mem_sup.1 hz
  rw [map_add]; exact add_mem (hS d s hs0) (Submodule.mem_sup_right (localDiagonal_apply_mem_coinvariantKernel d hc0))

theorem sup_eig (S : Submodule ℂ V) (l₀ : V →ₗ[ℂ] ℂ) (lam : (Fin a → (Fv v)ˣ) → ℂ)
    (hc : ∀ z ∈ cv ρ (UpperUnipotentGroup₃ v a), l₀ z = 0) (he : ∀ d, ∀ z ∈ S, l₀ (ρ (dgU d) z) = lam d * l₀ z) (d) :
    ∀ z ∈ S ⊔ cv ρ (UpperUnipotentGroup₃ v a), l₀ (ρ (dgU d) z) = lam d * l₀ z := fun z hz => by
  obtain ⟨s, hs0, c, hc0, rfl⟩ := Submodule.mem_sup.1 hz
  rw [map_add, map_add, map_add, he d s hs0, hc _ (localDiagonal_apply_mem_coinvariantKernel d hc0), hc c hc0]; ring

theorem main_aux (hs : SymplecticTransfer.Smooth ρ) (hi : SymplecticTransfer.Irred ρ) (S : Submodule ℂ V) (l₀ : V →ₗ[ℂ] ℂ)
    (lam : (Fin a → (Fv v)ˣ) → ℂ) (hS : ∀ d, ∀ z ∈ S, ρ (dgU d) z ∈ S ⊔ cv ρ (UpperUnipotentGroup₃ v a))
    (hne : ∃ z ∈ S, l₀ z ≠ 0) (hc : ∀ z ∈ cv ρ (UpperUnipotentGroup₃ v a), l₀ z = 0)
    (he : ∀ d, ∀ z ∈ S, l₀ (ρ (dgU d) z) = lam d * l₀ z)
    (h1 : ∀ d : Fin a → (Fv v)ˣ, (∀ i, Valued.v ((d i : Fv v) - 1) < 1) → lam d = 1) :
    ∃ l : V →ₗ[ℂ] ℂ, l ≠ 0 ∧ (∀ u ∈ UpperUnipotentGroup₃ v a, ∀ z, l (ρ u z) = l z) ∧ ∀ d z, l (ρ (dgU d) z) = lam d * l z := by
  let D := LocalHarmonicAnalysis.Jac.glD v (Fin a)
  have hμ : ns a ∈ D.Λ := trivial
  have eU : D.U (ns a) = UpperUnipotentGroup₃ v a := Subgroup.comap_id _
  have ha := D.jac_adm (D.irr_adm hs hi) hμ
  choose dd hdd using fun l : D.L (ns a) => exists_localDiagonal_of_mem_levi (v := v) (a := a) l.2
  have hcomm : ∀ p q : D.L (ns a), p * q = q * p := fun p q => Subtype.ext (by
    show p.1 * q.1 = q.1 * p.1
    rw [hdd p, hdd q, ← localDiagonal_mul, ← localDiagonal_mul, mul_comm])
  let J := (D.levi (ns a) hμ).J 1
  have hJo : IsOpen (J : Set (D.L (ns a))) := (D.levi (ns a) hμ).J_open 1
  have hJc : IsCompact (J : Set (D.L (ns a))) := (D.levi (ns a) hμ).J_cpt 1
  have lamJ : ∀ l ∈ J, lam (dd l) = 1 := fun l hl => by
    have hl' : l.1 ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin a) 1 := hl
    refine h1 _ fun i => ?_
    have := hl'.1 i i
    rw [hdd l, localDiagonal_val, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, pow_one] at this
    exact (nlt _).1 (this.trans_lt (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ v)))
  have φmk : ∀ z, (cv ρ (D.U (ns a))).liftQ l₀ (fun z hz => LinearMap.mem_ker.2 (hc z (eU ▸ hz)))
      (Submodule.Quotient.mk z) = l₀ z := fun z => rfl
  let φ : (V ⧸ cv ρ (D.U (ns a))) →ₗ[ℂ] ℂ :=
    (cv ρ (D.U (ns a))).liftQ l₀ (fun z hz => LinearMap.mem_ker.2 (hc z (eU ▸ hz)))
  let E0 : Submodule ℂ (V ⧸ cv ρ (D.U (ns a))) := (S ⊔ cv ρ (UpperUnipotentGroup₃ v a)).map (cv ρ (D.U (ns a))).mkQ
  have stE : LocalHarmonicAnalysis.Jac.Inv (D.jac ρ (ns a)) E0 := by
    rintro l _ ⟨z, hz, rfl⟩
    refine ⟨ρ (dgU (dd l)) z, sup_stab S hS _ z hz, ?_⟩
    show Submodule.Quotient.mk _ = D.jac ρ (ns a) l (Submodule.Quotient.mk z)
    rw [LocalHarmonicAnalysis.Jac.JD.jac_mk, hdd l]
  have evE : ∀ l, ∀ q ∈ E0, φ (D.jac ρ (ns a) l q) = lam (dd l) * φ q := by
    rintro l _ ⟨z, hz, rfl⟩
    show φ (D.jac ρ (ns a) l (Submodule.Quotient.mk z)) = lam (dd l) * φ (Submodule.Quotient.mk z)
    rw [LocalHarmonicAnalysis.Jac.JD.jac_mk, φmk, φmk, hdd l]; exact sup_eig S l₀ lam hc he _ z hz
  have hsτ := LocalHarmonicAnalysis.Jac.smooth_sub ha.1 stE
  obtain ⟨z0, hz0, hz0'⟩ := hne
  let q0 : E0 := ⟨Submodule.Quotient.mk z0, z0, Submodule.mem_sup_left hz0, rfl⟩
  set e := LocalHarmonicAnalysis.Jac.ej hsτ hJc q0 with he_def
  have efx : ∀ j ∈ J, D.jac ρ (ns a) j e.1 = e.1 := fun j hj => congrArg Subtype.val (LocalHarmonicAnalysis.Jac.ej_mem_fx hsτ hJc q0 j hj)
  have eφ : φ e.1 = l₀ z0 := by
    have h := LocalHarmonicAnalysis.Jac.ej_sub_mem_cv hsτ hJc q0
    have : cv (LocalHarmonicAnalysis.Jac.sub (D.jac ρ (ns a)) E0 stE) J ≤ LinearMap.ker (φ ∘ₗ E0.subtype) := coinvariantsKer_le₂ fun j hj ξ => by
      rw [LinearMap.mem_ker, map_sub, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
        LocalHarmonicAnalysis.Jac.sub_val, evE j _ ξ.2, lamJ j hj, one_mul]; exact sub_self _
    have h2 := LinearMap.mem_ker.1 (this h)
    rw [map_sub, sub_eq_zero] at h2
    exact h2
  have := SymplecticTransfer.LB.fd_adm ha hJo
  let P : Submodule ℂ (V ⧸ cv ρ (D.U (ns a))) := E0 ⊓ fx (D.jac ρ (ns a)) J
  have : FiniteDimensional ℂ P := Submodule.finiteDimensional_of_le inf_le_right
  have stP : ∀ l, ∀ x ∈ P, D.jac ρ (ns a) l x ∈ P := fun l x hx => ⟨stE l x hx.1, fun j hj => by
    rw [← Module.End.mul_apply, ← map_mul, hcomm, map_mul, Module.End.mul_apply, hx.2 j hj]⟩
  obtain ⟨g, g0, hg⟩ := eig_vec (fun l => lam (dd l)) _ P (fun l => (D.jac ρ (ns a) l).restrict (stP l))
    (φ ∘ₗ P.subtype) le_rfl
    (fun p q => LinearMap.ext fun x => Subtype.ext (by
      simp only [Module.End.mul_apply, LinearMap.coe_restrict_apply]
      rw [← Module.End.mul_apply, ← map_mul, hcomm, map_mul, Module.End.mul_apply]))
    (fun e0 => hz0' (by
      have := LinearMap.congr_fun e0 ⟨e.1, e.2, efx⟩
      rw [← eφ]; simpa using this))
    (fun l x => evE l x.1 x.2.1)
  obtain ⟨f, f0, hf⟩ := eig_fun (D.jac ρ (ns a)) ha hcomm hJo hJc (w := g.1) (fun e => g0 (Subtype.ext e)) g.2.2
    (fun l => lam (dd l)) (fun l => by simpa using congrArg Subtype.val (hg l))
  refine ⟨f ∘ₗ (cv ρ (D.U (ns a))).mkQ, fun e => f0 (LinearMap.ext fun z => ?_), fun u hu z => ?_, fun d z => ?_⟩
  · obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
    exact LinearMap.congr_fun e z
  · simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
    congr 1
    rw [Submodule.Quotient.eq]
    exact action_sub_mem_coinvariantsKer (eU ▸ hu) z
  · have hl : dgU d ∈ D.L (ns a) := LocalHarmonicAnalysis.Jac.mem_weightLeviGL.2 fun i k c => by
      show (dgU d).val i k = 0
      rw [localDiagonal_val, Matrix.diagonal_apply_ne _ (fun e => c (congrArg _ e))]
    have e : dd ⟨_, hl⟩ = d := localDiagonal_inj (hdd ⟨_, hl⟩).symm
    have := hf ⟨_, hl⟩ (Submodule.Quotient.mk z)
    rw [LocalHarmonicAnalysis.Jac.JD.jac_mk, e] at this
    exact this
end StableEigenspaceSup
end WeightedShifting
end
end
