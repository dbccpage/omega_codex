import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.Statements
import Gln.Reciprocity.RegularWeight.PadicGroups.ProPIwahori.Invariants
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.SemilinearIntertwiners
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.SymmetricPairingHomomorphism
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
section

open NumberField Matrix IsDedekindDomain
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.IwahoriFixedFiniteDimensional

theorem finiteDimensional_iso_parahoric_of_bor {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ} {ρ : Rp (GLv (Fin n) v)}
    (irr : SymplecticTransfer.Irred ρ.π) {w : Fin n → ℂ} (hB : AutomorphicRepresentationsGL.Lc.HasBorelExponent ρ w) :
    FiniteDimensional ℂ (TameTaylorWilesSystems.Iso ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v (AutomorphicTensorProduct.ParahoricSubgroups.m0 n)) 1) := by
  obtain ⟨q, q0, hq⟩ := hB
  exact Module.Finite.of_injective _ (FramedDeformation.PermutationEvaluationInjective.evPerm_inj irr q0 hq)

theorem finiteDimensional_iwahoriFixed {K : CharactersWithLocalConditions.Fld} [NumberField K] {w : TameTaylorWilesSystems.Pl K} {m : ℕ} {ρ : Rp (GLv (Fin m) w)} (g : ρ.Good) :
    FiniteDimensional ℂ (TameTaylorWilesSystems.Iso ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1) := by
  rw [FramedDeformation.IwahoriBorelFunctional.iwahori_eq_parahoric_m0]
  by_cases f : AutomorphicRepresentationsGL.Fixes ρ (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ w (AutomorphicTensorProduct.ParahoricSubgroups.m0 m))
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact finiteDimensional_iso_parahoric_of_bor g.2 (FramedDeformation.BorelFunctionalRankZero.borel_functional_rank_zero g)
    · obtain ⟨z, hB⟩ := FramedDeformation.IwahoriBorelFunctional.exists_borel_functional_of_iwahori_fixed (x := WeilDeligneTheory.ptV K w) hm g f
      exact finiteDimensional_iso_parahoric_of_bor g.2 hB
  · have e : TameTaylorWilesSystems.Iso ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ w (AutomorphicTensorProduct.ParahoricSubgroups.m0 m)) 1 = ⊥ :=
      eq_bot_iff.2 fun y hy => by_contra fun y0 => f ⟨y, y0, FramedDeformation.PermutationEvaluationInjective.mem_iso.1 hy⟩
    exact Submodule.finiteDimensional_of_le e.le

section hk
variable {K : Type} [Field K] [NumberField K] {w : HeightOneSpectrum (𝓞 K)} {m : ℕ}

theorem map_iwahoriHecke_of_intertwining {A B X Z : Type} [Field A] [Field B] {τ : A →+* B} [AddCommGroup X] [Module A X]
    [AddCommGroup Z] [Module B Z] (ρ : Representation A (TameTaylorWilesSystems.Gv w m) X) (σ : Representation B (TameTaylorWilesSystems.Gv w m) Z)
    (ψ : X →ₛₗ[τ] Z) (hψ : ∀ h y, ψ (ρ h y) = σ h (ψ y)) (g : TameTaylorWilesSystems.Gv w m) (z : X) :
    ψ (TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 g z) = TameTaylorWilesSystems.hkR σ (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 g (ψ z) := by
  haveI : Finite (TameTaylorWilesSystems.IwahoriSubgroup₃ w m ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) g) :=
    (TameTaylorWilesSystems.finIdx K w m (fun i => i.val) (fun i => i.val) g).1
  haveI := Fintype.ofFinite (TameTaylorWilesSystems.IwahoriSubgroup₃ w m ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) g)
  simp only [TameTaylorWilesSystems.hkR, finsum_eq_sum_of_fintype, Pi.one_apply, one_smul]
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  simp only [hψ]

theorem anti_first (j : ℕ) : Antitone fun i : Fin m => if i ∈ TameTaylorWilesSystems.firstS m j then (1 : ℤ) else 0 := by
  intro a b hab
  have := Fin.le_iff_val_le_val.1 hab
  simp only [TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> omega

theorem u_comm {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A (TameTaylorWilesSystems.Gv w m) M)
    {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) (i j : ℕ) (y : M) (hy : y ∈ TameTaylorWilesSystems.Iso ρ (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1) :
    TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j)) y ∈ TameTaylorWilesSystems.Iso ρ (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 ∧
    TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m i))
      (TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j)) y) =
    TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j))
      (TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m i)) y) := by
  have hc : TameTaylorWilesSystems.chB w (fun i : Fin m => i.val) (fun (_ : Fin m) (_ : TameTaylorWilesSystems.Fv w) => (1 : A)) = 1 :=
    funext fun g => by simp [TameTaylorWilesSystems.chB]
  have ht : ∀ _ : Fin m, TameTaylorWilesSystems.IsTameChar w (fun _ : TameTaylorWilesSystems.Fv w => (1 : A)) := fun _ => ⟨rfl, by simp, by simp⟩
  have h1 := TameTaylorWilesSystems.uComm TameTaylorWilesSystems.finIdx K w m A M ρ _ ϖ _ _ ht hϖ (anti_first i) (anti_first j) y (by rw [hc]; exact hy)
  have h2 := TameTaylorWilesSystems.uComm TameTaylorWilesSystems.finIdx K w m A M ρ _ ϖ _ _ ht hϖ (anti_first j) (anti_first i) y (by rw [hc]; exact hy)
  rw [hc] at h1 h2
  refine ⟨h1.1, ?_⟩
  change TameTaylorWilesSystems.hkR ρ _ _ 1 (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ _) (TameTaylorWilesSystems.hkR ρ _ _ 1 (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ _) y) =
    TameTaylorWilesSystems.hkR ρ _ _ 1 (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ _) (TameTaylorWilesSystems.hkR ρ _ _ 1 (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ _) y)
  rw [h1.2, h2.2, add_comm]

end hk
end FramedDeformation.IwahoriFixedFiniteDimensional
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation.StabiliserAveraging

def vectorStabilizer₅ {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V) (ξ : V) : Subgroup H where
  carrier := {h | ρ h ξ = ξ}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, Module.End.mul_apply, hb, ha]
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem mem_iInf_ker_iff_fixed {A H M : Type} [CommRing A] [Group H] [AddCommGroup M] [Module A M] {ρ : Representation A H M}
    {J : Subgroup H} {y : M} : y ∈ (⨅ u ∈ J, LinearMap.ker (ρ u - (1 : H → A) u • 1) : Submodule A M) ↔
    ∀ j ∈ J, ρ j y = y := by
  simp [Submodule.mem_iInf, sub_eq_zero]

theorem avg_of {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {m : ℕ} {w : TameTaylorWilesSystems.Pl K} {ι : Ql l ≃+* ℂ}
    {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w)} {M : Type} [AddCommGroup M] [Module (Ql l) M]
    {σ : Representation (Ql l) (TameTaylorWilesSystems.Gv w m) M} (hs : SymplecticTransfer.Smooth ρ.π) {k : ℕ}
    (ψ : Fin k → (ρ.Y →ₛₗ[ι.symm.toRingHom] M)) (hψ : ∀ i h y, ψ i (ρ.π h y) = σ h (ψ i y))
    (y : Fin k → ρ.Y) {f : M} (hf : f ∈ TameTaylorWilesSystems.Iso σ (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1) (e : ∑ i, ψ i (y i) = f) :
    ∃ y' : Fin k → ρ.Y, (∀ i, y' i ∈ TameTaylorWilesSystems.Iso ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1) ∧ ∑ i, ψ i (y' i) = f := by
  have hc : IsCompact ((TameTaylorWilesSystems.IwahoriSubgroup₃ w m : Subgroup (TameTaylorWilesSystems.Gv w m)) : Set (TameTaylorWilesSystems.Gv w m)) := by
    rw [FramedDeformation.IwahoriBorelFunctional.iwahori_eq_parahoric_m0]; exact AutomorphicTensorProduct.ParahoricSubgroups.isCompact_parahoric₂
  have : CompactSpace (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) := isCompact_iff_compactSpace.1 hc
  let J : Subgroup (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) := (⨅ i, vectorStabilizer₅ ρ.π (y i)).subgroupOf (TameTaylorWilesSystems.IwahoriSubgroup₃ w m)
  have hJo : IsOpen ((⨅ i, vectorStabilizer₅ ρ.π (y i) : Subgroup (TameTaylorWilesSystems.Gv w m)) : Set (TameTaylorWilesSystems.Gv w m)) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => hs (y i)
  have : Finite (TameTaylorWilesSystems.IwahoriSubgroup₃ w m ⧸ J) := Subgroup.quotient_finite_of_isOpen J (hJo.preimage continuous_subtype_val)
  have := Fintype.ofFinite (TameTaylorWilesSystems.IwahoriSubgroup₃ w m ⧸ J)
  have hfI : ∀ h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m, σ h f = f := fun h hh => mem_iInf_ker_iff_fixed.1 hf h hh
  have ex : ∀ i, ∀ x : TameTaylorWilesSystems.IwahoriSubgroup₃ w m, ρ.π ((QuotientGroup.mk x : TameTaylorWilesSystems.IwahoriSubgroup₃ w m ⧸ J).out : TameTaylorWilesSystems.Gv w m) (y i) =
      ρ.π (x : TameTaylorWilesSystems.Gv w m) (y i) := fun i x => by
    obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul J x
    have hj2 : ρ.π (j : TameTaylorWilesSystems.Gv w m) (y i) = y i := (Subgroup.mem_iInf.1 j.2 i : _)
    rw [hj, Subgroup.coe_mul, map_mul, Module.End.mul_apply, hj2]
  refine ⟨fun i => (Fintype.card (TameTaylorWilesSystems.IwahoriSubgroup₃ w m ⧸ J) : ℂ)⁻¹ • ∑ c : TameTaylorWilesSystems.IwahoriSubgroup₃ w m ⧸ J, ρ.π (c.out : TameTaylorWilesSystems.Gv w m) (y i),
    fun i => mem_iInf_ker_iff_fixed.2 fun h hh => ?_, ?_⟩
  · rw [map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (MulAction.toPerm (⟨h, hh⟩ : TameTaylorWilesSystems.IwahoriSubgroup₃ w m)) _ _ fun c => ?_
    rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, ex, ← Module.End.mul_apply, ← map_mul]
    rfl
  · simp only [LinearMap.map_smulₛₗ, map_sum, hψ]
    rw [← Finset.smul_sum, Finset.sum_comm, ← Finset.sum_congr rfl fun c _ => map_sum (σ (c.out : TameTaylorWilesSystems.Gv w m)) _ _, e,
      Finset.sum_congr rfl fun c _ => hfI _ c.out.2, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (Ql l),
      smul_smul]
    simp

end FramedDeformation.StabiliserAveraging
end
end
section

set_option linter.unusedSectionVars false
noncomputable section

theorem FramedDeformation.IwahoriOrbitPullback.pull_holds : FramedDeformation.IwahoriOrbitPullback.T.Pull := by
  intro l _ K _ m w ι ρ M _ _ σ ϖ f lam hg hϖ hspan hf f0 heig
  obtain ⟨k, c, g, hcg⟩ := Submodule.mem_span_set'.1 hspan
  choose ψ hψ y hy using fun i => (g i).2
  have e : ∑ i, ψ i (ι (c i) • y i) = f := by
    rw [← hcg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy i, LinearMap.map_smulₛₗ]
    simp
  obtain ⟨y', hy', e'⟩ := FramedDeformation.StabiliserAveraging.avg_of hg.1 ψ hψ _ hf e
  have := FramedDeformation.IwahoriFixedFiniteDimensional.finiteDimensional_iwahoriFixed hg
  let T : ℕ → Module.End ℂ (TameTaylorWilesSystems.Iso ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1) := fun j =>
    (TameTaylorWilesSystems.hkR ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j))).restrict
      (fun y hy => (FramedDeformation.IwahoriFixedFiniteDimensional.u_comm ρ.π hϖ j j y hy).1)
  have hc : ∀ i j, Commute (T i) (T j) := fun i j => LinearMap.ext fun y => Subtype.ext
    (FramedDeformation.IwahoriFixedFiniteDimensional.u_comm ρ.π hϖ i j y y.2).2
  obtain ⟨z, z0, hz⟩ := FramedDeformation.SemilinearIntertwinerPolynomial.pull_alg ι.symm.toRingHom (Finset.range (m + 1)) T
    (fun j => TameTaylorWilesSystems.hkR σ (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j))) hc
    (fun i => (ψ i).comp (TameTaylorWilesSystems.Iso ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) 1).subtype)
    (fun i j _ x => FramedDeformation.IwahoriFixedFiniteDimensional.map_iwahoriHecke_of_intertwining ρ.π σ (ψ i) (hψ i) _ x) (fun i => ⟨y' i, hy' i⟩) f0 e'
    (fun j => ι (lam j)) (fun j hj => by rw [heig j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]; simp)
  exact ⟨z.1, z.2, fun h => z0 (Subtype.ext h),
    fun j hj => congrArg Subtype.val (hz j (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))⟩

end
end
section

open scoped Classical NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

noncomputable section
namespace FramedDeformation.PlaceLevelConjugation
open FramedDeformation.AtBLoc FramedDeformation.AtBLc

variable {K : Fld} [NumberField K] {a : ℕ}

theorem same_refl (F : Fld) (P : Ideal Zb) : Same F P P := ⟨1, one_mem _, by rw [one_smul]⟩

theorem conj_mem (hc : PolarisedDeformation.CM (PolarisedDeformation.kp K) K) {g x : G} (hg : g ∈ Gal (PolarisedDeformation.kp K)) (hx : x ∈ Gal K) :
    g * x * g⁻¹ ∈ Gal K := by
  by_cases h : g ∈ Gal K
  · exact mul_mem (mul_mem h hx) (inv_mem h)
  · have h1 : g * x ∉ Gal K := fun h' => h (by simpa using mul_mem h' (inv_mem hx))
    have h2 : g⁻¹ ∉ Gal K := fun h' => h (by simpa using inv_mem h')
    exact hc.two _ (mul_mem hg (CharactersWithLocalConditions.Gal_anti hc.le hx)) _ (inv_mem hg) h1 h2

theorem loc_conj (hc : PolarisedDeformation.CM (PolarisedDeformation.kp K) K) {P : Ideal Zb} (h : AutomorphyLiftingStatement.loc (PolarisedDeformation.kp K) P ≤ Gal K) {g : G}
    (hg : g ∈ Gal (PolarisedDeformation.kp K)) : AutomorphyLiftingStatement.loc (PolarisedDeformation.kp K) (g • P) ≤ Gal K := by
  intro x hx
  have hx1 : x • g • P = g • P := CharactersWithLocalConditions.mem_Dec.1 (Subgroup.mem_inf.1 hx).1
  have h1 : g⁻¹ * x * g ∈ AutomorphyLiftingStatement.loc (PolarisedDeformation.kp K) P := by
    refine Subgroup.mem_inf.2 ⟨CharactersWithLocalConditions.mem_Dec.2 ?_, mul_mem (mul_mem (inv_mem hg) (Subgroup.mem_inf.1 hx).2) hg⟩
    rw [mul_smul, mul_smul, hx1, inv_smul_smul]
  have e : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
  rw [e]; exact conj_mem hc hg (h h1)

theorem loc_same (hc : PolarisedDeformation.CM (PolarisedDeformation.kp K) K) {P P' : Ideal Zb} (h : AutomorphyLiftingStatement.loc (PolarisedDeformation.kp K) P ≤ Gal K)
    (hs : Same (PolarisedDeformation.kp K) P P') : AutomorphyLiftingStatement.loc (PolarisedDeformation.kp K) P' ≤ Gal K := by
  obtain ⟨g, hg, rfl⟩ := hs
  exact loc_conj hc h hg

theorem iso_deep' (π : Cusp K (Fin a)) (v : TameTaylorWilesSystems.Pl K) (m : ℕ) (ψ : TameTaylorWilesSystems.Gv v a → ℂ) (hψ : ∀ g, ψ g = 1) :
    TameTaylorWilesSystems.Iso (π.loc v).π (SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin a) (max (mm π v) m)) ψ ≠ ⊥ :=
  (TameTaylorWilesSystems.UnitaryFormTowers.iso_deep (good π v)).choose_spec _ ((le_max_right 1 _).trans (le_max_left _ _)) ψ hψ

def lvU (l : ℕ) (π : Cusp K (Fin a)) (w : TameTaylorWilesSystems.Pl K) (m₁ : TameTaylorWilesSystems.Pl K → ℕ) (v : TameTaylorWilesSystems.Pl K) : Subgroup (TameTaylorWilesSystems.Gv v a) :=
  if v = w then TameTaylorWilesSystems.IwahoriSubgroup₃ v a else if (l : 𝓞 K) ∈ v.asIdeal then TameTaylorWilesSystems.Kx v a
    else SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin a) (max (mm π v) (m₁ v))

variable {l : ℕ} {π : Cusp K (Fin a)} {w : TameTaylorWilesSystems.Pl K} {m₁ : TameTaylorWilesSystems.Pl K → ℕ}

theorem localLevel_self_eq_iwahori : lvU l π w m₁ w = TameTaylorWilesSystems.IwahoriSubgroup₃ w a := if_pos rfl

theorem localLevel_eq_hyperspecial {v : TameTaylorWilesSystems.Pl K} (hv : v ≠ w) (h : (l : 𝓞 K) ∈ v.asIdeal) : lvU l π w m₁ v = TameTaylorWilesSystems.Kx v a := by
  rw [lvU, if_neg hv, if_pos h]

theorem localLevel_eq_principalCongruence {v : TameTaylorWilesSystems.Pl K} (hv : v ≠ w) (h : (l : 𝓞 K) ∉ v.asIdeal) :
    lvU l π w m₁ v = SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin a) (max (mm π v) (m₁ v)) := by
  rw [lvU, if_neg hv, if_neg h]

theorem localLevel_le_hyperspecial (v : TameTaylorWilesSystems.Pl K) : lvU l π w m₁ v ≤ TameTaylorWilesSystems.Kx v a := by
  unfold lvU
  split_ifs
  · exact TameTaylorWilesSystems.UnitaryFormTowers.parahoric_le_integral _
  · exact le_rfl
  · exact TameTaylorWilesSystems.UnitaryFormTowers.principalCongruenceSubgroupGL_le_Kx _

theorem exists_congruence_le_localLevel (v : TameTaylorWilesSystems.Pl K) : ∃ m, TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ v a m ≤ lvU l π w m₁ v := by
  unfold lvU
  split_ifs
  · exact ⟨1, TameTaylorWilesSystems.UnitaryFormTowers.principalCongruence_le_parahoric le_rfl _⟩
  · exact ⟨1, TameTaylorWilesSystems.UnitaryFormTowers.principalCongruence_le_parahoric le_rfl _⟩
  · exact ⟨_, TameTaylorWilesSystems.UnitaryFormTowers.principalCongruence_le_principalCongruenceGL _⟩

theorem isOpen_localLevel₂ (v : TameTaylorWilesSystems.Pl K) : IsOpen (lvU l π w m₁ v : Set (TameTaylorWilesSystems.Gv v a)) := by
  unfold lvU
  split_ifs
  · exact isOpen_iwahori₆ v a
  · exact isOpen_maximalCompact₂ v a
  · exact SymplecticTransfer.principalCongruenceSubgroupGL_open _

def plU (T : Finset (Ideal Zb)) (hT : ∀ P ∈ T, P.IsMaximal) (w : TameTaylorWilesSystems.Pl K) : Finset (TameTaylorWilesSystems.Pl K) :=
  insert w ((plQ (K := K) T hT).filter fun v => TameTaylorWilesSystems.Apart (PolarisedDeformation.kp K) w v)

theorem mem_placesInsert_iff {T : Finset (Ideal Zb)} (hT : ∀ P ∈ T, P.IsMaximal) (w v : TameTaylorWilesSystems.Pl K) :
    v ∈ plU T hT w ↔ v = w ∨ (v ∈ plQ (K := K) T hT ∧ TameTaylorWilesSystems.Apart (PolarisedDeformation.kp K) w v) := by
  rw [plU, Finset.mem_insert, Finset.mem_filter]

end FramedDeformation.PlaceLevelConjugation
end
end
section

open scoped Classical NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

noncomputable section
open FramedDeformation.AtBLoc FramedDeformation.AtBLc

theorem FramedDeformation.IwahoriPlaceInputs.localChoiceIwahoriPlace_holds : FramedDeformation.IwahoriPlaceInputs.T.LocalChoiceIwahoriPlace := by
  intro l a _ K _ T π w P₀ m₁ _ hc hR hloc _ hlvl hsph hdeep hovw _ hnout hl₀ hisow
  have hT : ∀ P ∈ T, P.IsMaximal := hR.1
  set F := PolarisedDeformation.kp K
  obtain ⟨P₁, hP₁, hs₁⟩ : ∃ P₁ ∈ T, Same F P₁ P₀ := by
    by_contra h; exact hnout fun P hP hs => h ⟨P, hP, hs⟩
  have hlw : (l : 𝓞 K) ∉ w.asIdeal := fun h => hl₀ ((TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver hovw l).2 h)
  have cls : ∀ {P}, TameTaylorWilesSystems.Ov w P → Same F P₁ P := fun h =>
    TameTaylorWilesSystems.UnitaryFormTowers.same_trans hs₁ (TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver hovw h))
  set Q := FramedDeformation.PlaceLevelConjugation.plU (K := K) T hT w
  have memQ : ∀ v, v ∈ Q ↔ v = w ∨ (v ∈ plQ (K := K) T hT ∧ TameTaylorWilesSystems.Apart F w v) := FramedDeformation.PlaceLevelConjugation.mem_placesInsert_iff hT w
  have hwQ : w ∈ Q := (memQ w).2 (Or.inl rfl)
  have sameQ : ∀ v ∈ Q, ∀ {P'}, TameTaylorWilesSystems.Ov v P' → ∃ P ∈ T, Same F P P' := by
    intro v hv P' h
    rcases (memQ v).1 hv with e | ⟨hv, -⟩
    · rw [e] at h; exact ⟨P₁, hP₁, cls h⟩
    · obtain ⟨P, hP, hs⟩ := same_of_plQ hT hv h
      exact ⟨P, hP, TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) hs⟩
  have gd : ∀ v ∈ Q, TameTaylorWilesSystems.Gd F ∅ v := by
    intro v hv P' h
    obtain ⟨P, hP, hs⟩ := sameQ v hv h
    exact ⟨fun _ h' => absurd h' (Finset.notMem_empty _), FramedDeformation.PlaceLevelConjugation.loc_same hc (hloc P hP) hs⟩
  have apsymm : ∀ {v v' : TameTaylorWilesSystems.Pl K}, TameTaylorWilesSystems.Apart F v v' → TameTaylorWilesSystems.Apart F v' v :=
    fun h P P' hv hv' hs => h P' P hv' hv (TameTaylorWilesSystems.UnitaryFormTowers.same_symm hs)
  have ap : ∀ v ∈ Q, ∀ v' ∈ Q, v ≠ v' → TameTaylorWilesSystems.Apart F v v' := by
    intro v hv v' hv' hne
    rcases (memQ v).1 hv with e | ⟨hv1, ha⟩ <;> rcases (memQ v').1 hv' with e' | ⟨hv1', ha'⟩
    · exact absurd (e.trans e'.symm) hne
    · rw [e]; exact ha'
    · rw [e']; exact apsymm ha
    · intro P P' h h' hs
      obtain ⟨P0, hP0, h0⟩ := (mem_plQ hT v).1 hv1
      obtain ⟨P1, hP1, h1⟩ := (mem_plQ hT v').1 hv1'
      have s0 : Same F P0 P := TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver h0 h)
      have s1 : Same F P' P1 := TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver h' h1)
      have e : P0 = P1 := hR.2 P0 hP0 P1 hP1 (TameTaylorWilesSystems.UnitaryFormTowers.same_trans (TameTaylorWilesSystems.UnitaryFormTowers.same_trans s0 hs) s1)
      subst e
      exact hne (((TameTaylorWilesSystems.UnitaryFormTowers.liesOver_iff_place_eq v (hT P0 hP0)).1 h0).symm.trans ((TameTaylorWilesSystems.UnitaryFormTowers.liesOver_iff_place_eq v' (hT P0 hP0)).1 h1))
  have cover : ∀ P (hP : P ∈ T), (PolarisedDeformation.pt K P (hT P hP)).v ∈ Q ∨ Same F P₀ P := by
    intro P hP
    by_cases ha : TameTaylorWilesSystems.Apart F w (PolarisedDeformation.pt K P (hT P hP)).v
    · exact Or.inl ((memQ _).2 (Or.inr ⟨(mem_plQ hT _).2 ⟨P, hP, TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ _⟩, ha⟩))
    · right
      simp only [TameTaylorWilesSystems.Apart, not_forall, not_not] at ha
      obtain ⟨X, Y, hX, hY, hs⟩ := ha
      exact TameTaylorWilesSystems.UnitaryFormTowers.same_trans (TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver hovw hX))
        (TameTaylorWilesSystems.UnitaryFormTowers.same_trans hs (TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver hY (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ _))))
  obtain ⟨Pd, _, hPdout, hlPd, hPdorb⟩ := hdeep
  obtain ⟨P₂, hP₂, hs₂⟩ : ∃ P₂ ∈ T, Same F P₂ Pd := by
    by_contra h; exact hPdout fun P hP hs => h ⟨P, hP, hs⟩
  set w₀ : TameTaylorWilesSystems.Pl K := (PolarisedDeformation.pt K P₂ (hT P₂ hP₂)).v
  have hov0 : TameTaylorWilesSystems.Ov w₀ P₂ := TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ _
  have hl0 : (l : 𝓞 K) ∉ w₀.asIdeal := fun h =>
    hlPd ((TameTaylorWilesSystems.UnitaryFormTowers.same_nat hs₂ l).1 ((TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver hov0 l).2 h))
  have ha0 : TameTaylorWilesSystems.Apart F w w₀ := by
    intro X Y hX hY hs
    obtain ⟨g, hg, e⟩ := TameTaylorWilesSystems.UnitaryFormTowers.same_trans (TameTaylorWilesSystems.UnitaryFormTowers.same_trans (TameTaylorWilesSystems.UnitaryFormTowers.same_trans
      (TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver hovw hX)) hs)
      (TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver hY hov0))) hs₂
    exact hPdorb g hg e.symm
  have hw0 : w₀ ∈ Q := (memQ _).2 (Or.inr ⟨(mem_plQ hT _).2 ⟨P₂, hP₂, hov0⟩, ha0⟩)
  have hne0 : w₀ ≠ w := fun e => ha0 P₀ P₀ hovw (by rw [e]; exact hovw) (FramedDeformation.PlaceLevelConjugation.same_refl F P₀)
  refine ⟨Q, FramedDeformation.PlaceLevelConjugation.lvU l π w m₁, ?_, ⟨fun v hv => ⟨gd v hv, FramedDeformation.PlaceLevelConjugation.localLevel_le_hyperspecial v, rfl, fun _ _ _ _ => by simp, ?_⟩, ap⟩,
    fun v _ => FramedDeformation.PlaceLevelConjugation.isOpen_localLevel₂ v, ⟨w₀, hw0, hl0, max (mm π w₀) (m₁ w₀), ?_, ?_, ?_⟩, ?_, ?_, ?_, hwQ,
    FramedDeformation.PlaceLevelConjugation.localLevel_self_eq_iwahori⟩
  · intro P _ hout v hv hov
    obtain ⟨P0, hP0, hs⟩ := sameQ v hv hov
    exact hout P0 hP0 hs
  · obtain ⟨m, hm⟩ := FramedDeformation.PlaceLevelConjugation.exists_congruence_le_localLevel (l := l) (π := π) (w := w) (m₁ := m₁) v
    exact ⟨m, hm, fun _ _ => rfl⟩
  · exact (one_le_local_invariant π w₀).trans (le_max_left _ _)
  · rw [FramedDeformation.PlaceLevelConjugation.localLevel_eq_principalCongruence hne0 hl0]
  · rw [FramedDeformation.PlaceLevelConjugation.localLevel_eq_principalCongruence hne0 hl0]; exact SymplecticTransfer.principalCongruenceSubgroupGL_anti (le_max_right _ _)
  · intro v _ hl
    exact FramedDeformation.PlaceLevelConjugation.localLevel_eq_hyperspecial (fun e => hlw (by rw [e] at hl; exact hl)) hl
  · intro ι v hv
    have hψ : ∀ g : TameTaylorWilesSystems.Gv v a, (fun _ => ι 1) g = 1 := fun _ => map_one ι
    by_cases hvw : v = w
    · subst hvw
      rw [FramedDeformation.PlaceLevelConjugation.localLevel_self_eq_iwahori]
      have e1 : (fun _ => ι 1 : TameTaylorWilesSystems.Gv v a → ℂ) = 1 := funext fun _ => map_one ι
      rw [e1]; exact hisow
    · by_cases hl : (l : 𝓞 K) ∈ v.asIdeal
      · obtain ⟨P, hP, hov⟩ := (mem_plQ hT v).1 (((memQ v).1 hv).resolve_left hvw).1
        have hlP : (l : Zb) ∈ P := (TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver hov l).2 hl
        have hL := hlvl P (hT P hP) hlP
        rw [FramedDeformation.PlaceLevelConjugation.localLevel_eq_hyperspecial hvw hl]
        unfold FramedDeformation.Lvl at hL
        rw [if_neg not_false] at hL
        obtain ⟨hP', y, hy, hfix⟩ := hL
        have hkx : ∀ k, k ∈ TameTaylorWilesSystems.Kx v a → k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin a) := fun k hk => by rwa [TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃] at hk
        have e : (PolarisedDeformation.pt K P hP').v = v := (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_iff_place_eq v hP').1 hov
        subst e
        exact TameTaylorWilesSystems.UnitaryFormTowers.iso_ne_bot hy (fun k hk => hfix k (hkx k hk)) _ hψ
      · rw [FramedDeformation.PlaceLevelConjugation.localLevel_eq_principalCongruence hvw hl]
        exact FramedDeformation.PlaceLevelConjugation.iso_deep' π v (m₁ v) _ hψ
  · intro v _ hapart
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over K v
    have hov : TameTaylorWilesSystems.Ov v P := ⟨hP, e⟩
    have hout : PolarisedDeformation.GreenbergWilesCohomology.Out F T P := by
      intro P' hP' hs
      rcases cover P' hP' with hq | hs0
      · exact hapart _ hq P P' hov (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ (hT P' hP')) (TameTaylorWilesSystems.UnitaryFormTowers.same_symm hs)
      · exact hapart w hwQ P P₀ hov hovw (TameTaylorWilesSystems.UnitaryFormTowers.same_symm (TameTaylorWilesSystems.UnitaryFormTowers.same_trans hs0 hs))
    obtain ⟨hP', hs⟩ := hsph P hP hout
    have e' : (PolarisedDeformation.pt K P hP').v = v := (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_iff_place_eq v hP').1 hov
    rw [← e']; exact hs

end
end
section

open scoped Classical NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

noncomputable section
namespace FramedDeformation.IwahoriLevelSubgroup₂
open FramedDeformation.AtBLoc FramedDeformation.AtBLc

variable {K : Fld} [NumberField K] {a : ℕ}

def iwahoriHyperspecialCongruenceLevel (l : ℕ) (π : Cusp K (Fin a)) (w : TameTaylorWilesSystems.Pl K) (U₀ : Set (Ideal Zb)) (m₁ : TameTaylorWilesSystems.Pl K → ℕ) (v : TameTaylorWilesSystems.Pl K) :
    Subgroup (TameTaylorWilesSystems.Gv v a) :=
  if v = w ∨ ∃ P ∈ U₀, TameTaylorWilesSystems.Ov v P then TameTaylorWilesSystems.IwahoriSubgroup₃ v a else if (l : 𝓞 K) ∈ v.asIdeal then TameTaylorWilesSystems.Kx v a
    else SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin a) (max (FramedDeformation.AtBLc.mm π v) (m₁ v))

variable {l : ℕ} {π : Cusp K (Fin a)} {w : TameTaylorWilesSystems.Pl K} {U₀ : Set (Ideal Zb)} {m₁ : TameTaylorWilesSystems.Pl K → ℕ}

theorem iwahoriHyperspecialCongruenceLevel_eq_iwahori {v : TameTaylorWilesSystems.Pl K} (h : v = w ∨ ∃ P ∈ U₀, TameTaylorWilesSystems.Ov v P) : iwahoriHyperspecialCongruenceLevel l π w U₀ m₁ v = TameTaylorWilesSystems.IwahoriSubgroup₃ v a := if_pos h

theorem iwahoriHyperspecialCongruenceLevel_eq_hyperspecial {v : TameTaylorWilesSystems.Pl K} (hv : ¬ (v = w ∨ ∃ P ∈ U₀, TameTaylorWilesSystems.Ov v P)) (h : (l : 𝓞 K) ∈ v.asIdeal) :
    iwahoriHyperspecialCongruenceLevel l π w U₀ m₁ v = TameTaylorWilesSystems.Kx v a := by
  rw [iwahoriHyperspecialCongruenceLevel, if_neg hv, if_pos h]

theorem iwahoriHyperspecialCongruenceLevel_eq_principal {v : TameTaylorWilesSystems.Pl K} (hv : ¬ (v = w ∨ ∃ P ∈ U₀, TameTaylorWilesSystems.Ov v P)) (h : (l : 𝓞 K) ∉ v.asIdeal) :
    iwahoriHyperspecialCongruenceLevel l π w U₀ m₁ v = SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin a) (max (FramedDeformation.AtBLc.mm π v) (m₁ v)) := by
  rw [iwahoriHyperspecialCongruenceLevel, if_neg hv, if_neg h]

theorem iwahoriHyperspecialCongruenceLevel_le (v : TameTaylorWilesSystems.Pl K) : iwahoriHyperspecialCongruenceLevel l π w U₀ m₁ v ≤ TameTaylorWilesSystems.Kx v a := by
  unfold iwahoriHyperspecialCongruenceLevel
  split_ifs
  · exact TameTaylorWilesSystems.UnitaryFormTowers.parahoric_le_integral _
  · exact le_rfl
  · exact TameTaylorWilesSystems.UnitaryFormTowers.principalCongruenceSubgroupGL_le_Kx _

theorem exists_le_iwahoriHyperspecialCongruenceLevel (v : TameTaylorWilesSystems.Pl K) : ∃ m, TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ v a m ≤ iwahoriHyperspecialCongruenceLevel l π w U₀ m₁ v := by
  unfold iwahoriHyperspecialCongruenceLevel
  split_ifs
  · exact ⟨1, TameTaylorWilesSystems.UnitaryFormTowers.principalCongruence_le_parahoric le_rfl _⟩
  · exact ⟨1, TameTaylorWilesSystems.UnitaryFormTowers.principalCongruence_le_parahoric le_rfl _⟩
  · exact ⟨_, TameTaylorWilesSystems.UnitaryFormTowers.principalCongruence_le_principalCongruenceGL _⟩

theorem isOpen_iwahoriHyperspecialCongruenceLevel (v : TameTaylorWilesSystems.Pl K) : IsOpen (iwahoriHyperspecialCongruenceLevel l π w U₀ m₁ v : Set (TameTaylorWilesSystems.Gv v a)) := by
  unfold iwahoriHyperspecialCongruenceLevel
  split_ifs
  · exact isOpen_iwahori₆ v a
  · exact isOpen_maximalCompact₂ v a
  · exact SymplecticTransfer.principalCongruenceSubgroupGL_open _

theorem iwahori_isotypic_ne_bot {v : TameTaylorWilesSystems.Pl K} {P : Ideal Zb} (hov : TameTaylorWilesSystems.Ov v P) (h : PolarisedDeformation.HasIwahoriFixedVector π P) (ψ : TameTaylorWilesSystems.Gv v a → ℂ)
    (hψ : ∀ g, ψ g = 1) : TameTaylorWilesSystems.Iso (π.loc v).π (TameTaylorWilesSystems.IwahoriSubgroup₃ v a) ψ ≠ ⊥ := by
  obtain ⟨hP, y, hy, hfix⟩ := h
  have e : (PolarisedDeformation.pt K P hP).v = v := (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_iff_place_eq v hP).1 hov
  subst e
  exact TameTaylorWilesSystems.UnitaryFormTowers.iso_ne_bot hy (fun k hk => hfix k (TameTaylorWilesSystems.A2.iwahoriSubgroup_le_iwahoriSubgroup hk)) ψ hψ

end FramedDeformation.IwahoriLevelSubgroup₂
end
end
section

open scoped Classical NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

noncomputable section
open FramedDeformation.AtBLoc FramedDeformation.AtBLc

theorem FramedDeformation.IwahoriLocalChoice.localChoiceIwahoriPlaces_holds : FramedDeformation.IwahoriLocalChoice.T.LocalChoiceIwahoriPlaces := by
  intro l a _ K _ T π w P₀ U₀ m₁ _ hc hR hloc _ hlvl hsph hU hstab hdeep hovw hP₀U
  have hT : ∀ P ∈ T, P.IsMaximal := hR.1
  set F := PolarisedDeformation.kp K
  obtain ⟨_, hnout, hl₀, _⟩ := hU P₀ hP₀U
  obtain ⟨P₁, hP₁, hs₁⟩ : ∃ P₁ ∈ T, Same F P₁ P₀ := by
    by_contra h; exact hnout fun P hP hs => h ⟨P, hP, hs⟩
  have hlw : (l : 𝓞 K) ∉ w.asIdeal := fun h => hl₀ ((TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver hovw l).2 h)
  have cls : ∀ {P}, TameTaylorWilesSystems.Ov w P → Same F P₁ P := fun h =>
    TameTaylorWilesSystems.UnitaryFormTowers.same_trans hs₁ (TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver hovw h))
  have stabS : ∀ {P P'}, P ∈ U₀ → Same F P P' → P' ∈ U₀ := by
    intro P P' hP hs
    obtain ⟨g, hg, rfl⟩ := hs
    exact hstab P hP g hg
  set Q := FramedDeformation.PlaceLevelConjugation.plU (K := K) T hT w
  have memQ : ∀ v, v ∈ Q ↔ v = w ∨ (v ∈ plQ (K := K) T hT ∧ TameTaylorWilesSystems.Apart F w v) := FramedDeformation.PlaceLevelConjugation.mem_placesInsert_iff hT w
  have hwQ : w ∈ Q := (memQ w).2 (Or.inl rfl)
  have sameQ : ∀ v ∈ Q, ∀ {P'}, TameTaylorWilesSystems.Ov v P' → ∃ P ∈ T, Same F P P' := by
    intro v hv P' h
    rcases (memQ v).1 hv with e | ⟨hv, -⟩
    · rw [e] at h; exact ⟨P₁, hP₁, cls h⟩
    · obtain ⟨P, hP, hs⟩ := same_of_plQ hT hv h
      exact ⟨P, hP, TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) hs⟩
  have gd : ∀ v ∈ Q, TameTaylorWilesSystems.Gd F ∅ v := by
    intro v hv P' h
    obtain ⟨P, hP, hs⟩ := sameQ v hv h
    exact ⟨fun _ h' => absurd h' (Finset.notMem_empty _), FramedDeformation.PlaceLevelConjugation.loc_same hc (hloc P hP) hs⟩
  have apsymm : ∀ {v v' : TameTaylorWilesSystems.Pl K}, TameTaylorWilesSystems.Apart F v v' → TameTaylorWilesSystems.Apart F v' v :=
    fun h P P' hv hv' hs => h P' P hv' hv (TameTaylorWilesSystems.UnitaryFormTowers.same_symm hs)
  have ap : ∀ v ∈ Q, ∀ v' ∈ Q, v ≠ v' → TameTaylorWilesSystems.Apart F v v' := by
    intro v hv v' hv' hne
    rcases (memQ v).1 hv with e | ⟨hv1, ha⟩ <;> rcases (memQ v').1 hv' with e' | ⟨hv1', ha'⟩
    · exact absurd (e.trans e'.symm) hne
    · rw [e]; exact ha'
    · rw [e']; exact apsymm ha
    · intro P P' h h' hs
      obtain ⟨P0, hP0, h0⟩ := (mem_plQ hT v).1 hv1
      obtain ⟨P1, hP1, h1⟩ := (mem_plQ hT v').1 hv1'
      have s0 : Same F P0 P := TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver h0 h)
      have s1 : Same F P' P1 := TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver h' h1)
      have e : P0 = P1 := hR.2 P0 hP0 P1 hP1 (TameTaylorWilesSystems.UnitaryFormTowers.same_trans (TameTaylorWilesSystems.UnitaryFormTowers.same_trans s0 hs) s1)
      subst e
      exact hne (((TameTaylorWilesSystems.UnitaryFormTowers.liesOver_iff_place_eq v (hT P0 hP0)).1 h0).symm.trans ((TameTaylorWilesSystems.UnitaryFormTowers.liesOver_iff_place_eq v' (hT P0 hP0)).1 h1))
  have cover : ∀ P (hP : P ∈ T), (PolarisedDeformation.pt K P (hT P hP)).v ∈ Q ∨ Same F P₀ P := by
    intro P hP
    by_cases ha : TameTaylorWilesSystems.Apart F w (PolarisedDeformation.pt K P (hT P hP)).v
    · exact Or.inl ((memQ _).2 (Or.inr ⟨(mem_plQ hT _).2 ⟨P, hP, TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ _⟩, ha⟩))
    · right
      simp only [TameTaylorWilesSystems.Apart, not_forall, not_not] at ha
      obtain ⟨X, Y, hX, hY, hs⟩ := ha
      exact TameTaylorWilesSystems.UnitaryFormTowers.same_trans (TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver hovw hX))
        (TameTaylorWilesSystems.UnitaryFormTowers.same_trans hs (TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver hY (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ _))))
  obtain ⟨Pd, _, hPdout, hlPd, hPdU⟩ := hdeep
  obtain ⟨P₂, hP₂, hs₂⟩ : ∃ P₂ ∈ T, Same F P₂ Pd := by
    by_contra h; exact hPdout fun P hP hs => h ⟨P, hP, hs⟩
  set w₀ : TameTaylorWilesSystems.Pl K := (PolarisedDeformation.pt K P₂ (hT P₂ hP₂)).v
  have hov0 : TameTaylorWilesSystems.Ov w₀ P₂ := TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ _
  have hl0 : (l : 𝓞 K) ∉ w₀.asIdeal := fun h =>
    hlPd ((TameTaylorWilesSystems.UnitaryFormTowers.same_nat hs₂ l).1 ((TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver hov0 l).2 h))
  have offU : ∀ {P}, TameTaylorWilesSystems.Ov w₀ P → P ∉ U₀ := fun h hP =>
    hPdU (stabS hP (TameTaylorWilesSystems.UnitaryFormTowers.same_trans (TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver h hov0)) hs₂))
  have notU0 : ¬ (w₀ = w ∨ ∃ P ∈ U₀, TameTaylorWilesSystems.Ov w₀ P) := by
    rintro (e | ⟨P, hP, h⟩)
    · exact offU (by rw [e]; exact hovw) hP₀U
    · exact offU h hP
  have ha0 : TameTaylorWilesSystems.Apart F w w₀ := by
    intro X Y hX hY hs
    exact offU hov0 (stabS hP₀U (TameTaylorWilesSystems.UnitaryFormTowers.same_trans (TameTaylorWilesSystems.UnitaryFormTowers.same_trans
      (TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver hovw hX)) hs)
      (TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver hY hov0))))
  have hw0 : w₀ ∈ Q := (memQ _).2 (Or.inr ⟨(mem_plQ hT _).2 ⟨P₂, hP₂, hov0⟩, ha0⟩)
  refine ⟨Q, FramedDeformation.IwahoriLevelSubgroup₂.iwahoriHyperspecialCongruenceLevel l π w U₀ m₁, ?_, ⟨fun v hv => ⟨gd v hv, FramedDeformation.IwahoriLevelSubgroup₂.iwahoriHyperspecialCongruenceLevel_le v, rfl, fun _ _ _ _ => by simp, ?_⟩, ap⟩,
    fun v _ => FramedDeformation.IwahoriLevelSubgroup₂.isOpen_iwahoriHyperspecialCongruenceLevel v, ⟨w₀, hw0, hl0, max (mm π w₀) (m₁ w₀), ?_, ?_, ?_⟩, ?_, ?_, ?_, hwQ,
    FramedDeformation.IwahoriLevelSubgroup₂.iwahoriHyperspecialCongruenceLevel_eq_iwahori (Or.inl rfl), fun v _ P hP h => FramedDeformation.IwahoriLevelSubgroup₂.iwahoriHyperspecialCongruenceLevel_eq_iwahori (Or.inr ⟨P, hP, h⟩), ?_⟩
  · intro P _ hout v hv hov
    obtain ⟨P0, hP0, hs⟩ := sameQ v hv hov
    exact hout P0 hP0 hs
  · obtain ⟨m, hm⟩ := FramedDeformation.IwahoriLevelSubgroup₂.exists_le_iwahoriHyperspecialCongruenceLevel (l := l) (π := π) (w := w) (U₀ := U₀) (m₁ := m₁) v
    exact ⟨m, hm, fun _ _ => rfl⟩
  · exact (one_le_local_invariant π w₀).trans (le_max_left _ _)
  · rw [FramedDeformation.IwahoriLevelSubgroup₂.iwahoriHyperspecialCongruenceLevel_eq_principal notU0 hl0]
  · rw [FramedDeformation.IwahoriLevelSubgroup₂.iwahoriHyperspecialCongruenceLevel_eq_principal notU0 hl0]; exact SymplecticTransfer.principalCongruenceSubgroupGL_anti (le_max_right _ _)
  · intro v _ hl
    have hvU : ¬ (v = w ∨ ∃ P ∈ U₀, TameTaylorWilesSystems.Ov v P) := by
      rintro (e | ⟨P, hP, h⟩)
      · exact hlw (by rw [← e]; exact hl)
      · exact (hU P hP).2.2.1 ((TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver h l).2 hl)
    exact FramedDeformation.IwahoriLevelSubgroup₂.iwahoriHyperspecialCongruenceLevel_eq_hyperspecial hvU hl
  · intro ι v hv
    have hψ : ∀ g : TameTaylorWilesSystems.Gv v a, (fun _ => ι 1) g = 1 := fun _ => map_one ι
    by_cases hvU : v = w ∨ ∃ P ∈ U₀, TameTaylorWilesSystems.Ov v P
    · rw [FramedDeformation.IwahoriLevelSubgroup₂.iwahoriHyperspecialCongruenceLevel_eq_iwahori hvU]
      obtain ⟨P, hP, hov⟩ : ∃ P ∈ U₀, TameTaylorWilesSystems.Ov v P :=
        hvU.elim (fun e => ⟨P₀, hP₀U, by rw [e]; exact hovw⟩) id
      exact FramedDeformation.IwahoriLevelSubgroup₂.iwahori_isotypic_ne_bot hov (hU P hP).2.2.2 _ hψ
    · have hvw : v ≠ w := fun e => hvU (Or.inl e)
      by_cases hl : (l : 𝓞 K) ∈ v.asIdeal
      · obtain ⟨P, hP, hov⟩ := (mem_plQ hT v).1 (((memQ v).1 hv).resolve_left hvw).1
        have hlP : (l : Zb) ∈ P := (TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver hov l).2 hl
        have hL := hlvl P (hT P hP) hlP
        rw [FramedDeformation.IwahoriLevelSubgroup₂.iwahoriHyperspecialCongruenceLevel_eq_hyperspecial hvU hl]
        unfold FramedDeformation.Lvl at hL
        rw [if_neg not_false] at hL
        obtain ⟨hP', y, hy, hfix⟩ := hL
        have hkx : ∀ k, k ∈ TameTaylorWilesSystems.Kx v a → k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin a) := fun k hk => by rwa [TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃] at hk
        have e : (PolarisedDeformation.pt K P hP').v = v := (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_iff_place_eq v hP').1 hov
        subst e
        exact TameTaylorWilesSystems.UnitaryFormTowers.iso_ne_bot hy (fun k hk => hfix k (hkx k hk)) _ hψ
      · rw [FramedDeformation.IwahoriLevelSubgroup₂.iwahoriHyperspecialCongruenceLevel_eq_principal hvU hl]
        exact FramedDeformation.PlaceLevelConjugation.iso_deep' π v (m₁ v) _ hψ
  · intro v _ hapart
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over K v
    have hov : TameTaylorWilesSystems.Ov v P := ⟨hP, e⟩
    have hout : PolarisedDeformation.GreenbergWilesCohomology.Out F T P := by
      intro P' hP' hs
      rcases cover P' hP' with hq | hs0
      · exact hapart _ hq P P' hov (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ (hT P' hP')) (TameTaylorWilesSystems.UnitaryFormTowers.same_symm hs)
      · exact hapart w hwQ P P₀ hov hovw (TameTaylorWilesSystems.UnitaryFormTowers.same_symm (TameTaylorWilesSystems.UnitaryFormTowers.same_trans hs0 hs))
    obtain ⟨hP', hs⟩ := hsph P hP hout
    have e' : (PolarisedDeformation.pt K P hP').v = v := (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_iff_place_eq v hP').1 hov
    rw [← e']; exact hs
  · intro P hP
    obtain ⟨_, hPn, _, _⟩ := hU P hP
    obtain ⟨P₃, hP₃, hs₃⟩ : ∃ P₃ ∈ T, Same F P₃ P := by
      by_contra h; exact hPn fun P' hP' hs => h ⟨P', hP', hs⟩
    rcases cover P₃ hP₃ with hq | hs0
    · obtain ⟨g, hg, e⟩ := hs₃
      exact ⟨_, hq, P₃, stabS hP (TameTaylorWilesSystems.UnitaryFormTowers.same_symm ⟨g, hg, e⟩), TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ _, g, hg, e.symm⟩
    · obtain ⟨g, hg, e⟩ := TameTaylorWilesSystems.UnitaryFormTowers.same_trans hs0 hs₃
      exact ⟨w, hwQ, P₀, hP₀U, hovw, g, hg, e.symm⟩

end
end
section

open scoped Classical NumberField

noncomputable section
namespace FramedDeformation.LocalFactorisationAtPlace

theorem iwahoriPlaceFactor : FramedDeformation.IwahoriPlaceInputs.T.IwahoriPlaceFactor₂ := by
  intro l a _ K _ 𝒢 Q J w hA hw hJ
  have hG : ∀ w' ∈ Q, TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w' := fun w' h => (hA.1 w' h).1
  have hGw := hG w hw
  refine ⟨𝒢.D.pi w hGw, 𝒢.D.cm w hGw, ?_, ?_, ?_⟩
  · intro g hg
    rw [TameTaylorWilesSystems.Fac.levelAtPlaces, Subgroup.mem_inf] at hg
    rw [← hJ]
    exact Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hg.2 w) hw)
  · intro h hh
    rw [TameTaylorWilesSystems.Fac.levelAtPlaces, Subgroup.mem_inf]
    refine ⟨𝒢.D.iU w hGw h ?_, ?_⟩
    · rw [← hJ] at hh; exact (hA.1 w hw).2.1 hh
    · rw [Subgroup.mem_iInf]; intro w'; rw [Subgroup.mem_iInf]; intro hw'
      rw [Subgroup.mem_comap]
      by_cases e : w' = w
      · rw [e, 𝒢.D.pi _ hGw, hJ]; exact hh
      · rw [𝒢.D.po w w' hGw (hG w' hw') (hA.2 w hw w' hw' (Ne.symm e)) h]; exact one_mem _
  · intro w' hw' hap
    exact ⟨fun h => 𝒢.D.po w w' hGw hw' (TameTaylorWilesSystems.UnitaryFormTowers.apart_symm hap) h, fun h => 𝒢.D.po w' w hw' hGw hap h⟩

end FramedDeformation.LocalFactorisationAtPlace
end
end
