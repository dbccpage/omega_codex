import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.Intertwiner
import Gln.Reciprocity.RegularWeight.Families.Patching.AnnihilatorPullback
import Gln.Reciprocity.RegularWeight.Families.Patching.KonigLemma
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.FrobeniusTraces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.AbelianDescent
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.DegreeShifting
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatum
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace T

def DominantDoubleCosetMul : Prop := ∀ (K : Type) [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) (A : Type) [CommRing A] (e e' : Fin m → ℕ),
  Antitone e → Antitone e' →
  cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) (diagonalUnitGL m fun k => L.ϖ ^ e k))
      (doubleCosetIndicator₃ (iwahoriSubgroup L m) (diagonalUnitGL m fun k => L.ϖ ^ e' k)) =
    doubleCosetIndicator₃ (iwahoriSubgroup L m) (diagonalUnitGL m fun k => L.ϖ ^ (e k + e' k))

def IwahoriHeckeRepresentation : Prop := ∀ (A Δ Tp : Type) [CommRing A] [Monoid Δ] [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  (p m : ℕ) [Fact p.Prime] (expT : (Fin m → ℕ) → Tp) (V : ProfiniteCoefficientModule A Δ)
  (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X) (nv : Tp → A)
  (K Gp' : Type) [Field K] [Group Gp'] (L : DiscretelyValuedFieldData K) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')) (j : ℕ),
  𝔇.IwG.map ι.toMonoidHom = (iwahoriSubgroup L m).prod IwG' → (∃ f, 0 < f ∧ L.q = p ^ f) →
  (∀ e, Antitone e → ∀ g : 𝔇.Gp, (∃ δ', 𝔇.cls δ' = expT e ∧ 𝔇.emb δ' = g) ↔
    ∃ a ∈ iwahoriSubgroup L m, ∃ b ∈ iwahoriSubgroup L m, (ι g).1 = a * diagonalUnitGL m (fun k => L.ϖ ^ e k) * b ∧ (ι g).2 ∈ IwG') →
  (∀ g : 𝔇.Gp, hasIntegralEntries₂ L m ((ι g).1 : Matrix (Fin m) (Fin m) K) → (ι g).2 ∈ IwG' → g ∈ Mo) →
  (∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') → nv 1 = 1 →
  (∀ t, ∃ N : ℕ, nv t ∣ (p : A) ^ N) →
  (∃ (c : A) (N : ℕ), c ∣ (p : A) ^ N ∧ ∀ g : Mo, ι g = (diagonalUnitGL m (fun _ => L.ϖ), 1) → ∀ v, ρ g v = c • v) →
  (∀ (g : Mo) k, ∀ v ∈ V.F k, ρ g v ∈ V.F k) →
  Function.Injective 𝔇.emb → (∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ') →
  (∀ t, {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ', 𝔇.cls δ' = t ∧ ((𝔇.emb δ' : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite) →
  IwahoriHeckeAction.IwahoriDoubleCosetFinite →
  letI : AddCommGroup (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) := IwahoriHeckeAction.moduleAddCommGroup p 𝔇 V j
  (∀ x : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j, 𝔇.utT p 1 • x = x) →
  letI : Module (IwahoriHeckeAction.Ap A p) (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇))
  ∃ R : HeckeRingModule (iwahoriSubgroup L m) (IwahoriHeckeAction.Ap A p) (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j),
    (∀ e, Antitone e → ∀ x, R.rho (doubleCosetIndicator₃ (iwahoriSubgroup L m) (diagonalUnitGL m fun k => L.ϖ ^ e k)) x =
      (𝔇.alg p (nv (expT e)) * 𝔇.utT p (expT e)) • x) ∧
    (∀ f, GoodK (iwahoriSubgroup L m) f → ∀ h ∈ PrimeToPHeckeImage 𝔇 p, ∀ x, R.rho f (h • x) = h • R.rho f x) ∧
    (∀ t', (∀ δ', 𝔇.cls δ' = t' → (ι (𝔇.emb δ')).1 ∈ iwahoriSubgroup L m) →
      ∀ f, GoodK (iwahoriSubgroup L m) f → ∀ x, R.rho f (𝔇.utT p t' • x) = 𝔇.utT p t' • R.rho f x)


def UNz : Prop := ∀ (A Δ Tp : Type) [CommRing A] [Monoid Δ] [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  (p m : ℕ) [Fact p.Prime] (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (expT : (Fin m → ℕ) → Tp) (V : ProfiniteCoefficientModule A Δ)
  (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X) (nv : Tp → A)
  (K Gp' : Type) [Field K] [Group Gp'] (L : EichlerShimuraIwahori.IwahoriHeckeStatements.DiscretelyValuedFieldData K) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')),
  𝔇.IwG.map ι.toMonoidHom = (EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup L m).prod IwG' → (∃ f, 0 < f ∧ L.q = p ^ f) →
  (∀ e, Antitone e → ∀ g : 𝔇.Gp, (∃ δ', 𝔇.cls δ' = expT e ∧ 𝔇.emb δ' = g) ↔
    ∃ a ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup L m, ∃ b ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup L m,
      (ι g).1 = a * EichlerShimuraIwahori.IwahoriHeckeStatements.diagonalUnitGL m (fun j => L.ϖ ^ e j) * b ∧ (ι g).2 ∈ IwG') →
  (∀ g : 𝔇.Gp, EichlerShimuraIwahori.IwahoriHeckeStatements.hasIntegralEntries₂ L m ((ι g).1 : Matrix (Fin m) (Fin m) K) → (ι g).2 ∈ IwG' → g ∈ Mo) →
  (∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') → nv 1 = 1 →
  (∀ t, ∃ N : ℕ, nv t ∣ (p : A) ^ N) →
  (∃ (c : A) (N : ℕ), c ∣ (p : A) ^ N ∧ ∀ g : Mo, ι g = (EichlerShimuraIwahori.IwahoriHeckeStatements.diagonalUnitGL m (fun _ => L.ϖ), 1) → ∀ v, ρ g v = c • v) →
  (∀ (g : Mo) k, ∀ v ∈ V.F k, ρ g v ∈ V.F k) →
  Function.Injective 𝔇.emb → (∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ') →
  (∀ t, {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ', 𝔇.cls δ' = t ∧ ((𝔇.emb δ' : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite) →
  (∀ f : 𝔇.Tr p, ∃ g ∈ Subring.closure (PrimeToPHeckeImage 𝔇 p ∪ Set.range (𝔇.utT p)), ∃ N : ℕ,
    ∀ j (v : 𝒦.K j V), (((p : ℕ) : 𝔇.Tr p) ^ N * f) • v = g • v) →
  (∀ j (v : 𝒦.K j V), 𝔇.utT p 1 • v = v) →
  (∀ j, IsFiniteAfterInvertingP (𝔇.alg p) p (𝒦.K j V)) →
  (∀ t, ∃ e, Antitone e ∧ ∃ t', (∀ j (v : 𝒦.K j V), (𝔇.utT p t - 𝔇.utT p (expT e) * 𝔇.utT p t') • v = 0) ∧
    ∀ δ', 𝔇.cls δ' = t' → (ι (𝔇.emb δ')).1 ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup L m) →
  (∀ (M : ProfiniteCoefficientModule A Δ) j, Nonempty (𝒦.K j M ≃ₗ[𝔇.Tr p]
      LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 M j))) →
  ∀ e, Antitone e → ∃ y : 𝔇.Tr p, ∀ j (v : 𝒦.K j V), (𝔇.utT p (expT e) * y) • v = v

end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IndicatorCocharacter
set_option linter.unusedSectionVars false
open EichlerShimuraIwahori.BernsteinThetaCommutation EichlerShimuraIwahori.IwahoriHeckeStatements

theorem lamD_eq_diagonal_uniformizer_pow {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m k : ℕ) :
    uniformizerCocharacter L m k = diagonalUnitGL m (fun a => L.ϖ ^ T.initialIndicator m k a) := by
  unfold uniformizerCocharacter T.initialIndicator
  congr 1
  funext a
  split_ifs <;> simp

theorem qUnit {A : Type} [CommRing A] {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (p : ℕ) (hq : ∃ f, 0 < f ∧ L.q = p ^ f) :
    IsUnit ((L.q : IwahoriHeckeAction.Ap A p)) := by
  obtain ⟨f, -, hf⟩ := hq
  have := IsLocalization.Away.algebraMap_isUnit (S := IwahoriHeckeAction.Ap A p) ((p : ℕ) : A)
  rw [map_natCast] at this
  rw [hf, Nat.cast_pow]; exact this.pow f

section
variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ} {T Ap : Type} [CommRing T] [CommRing Ap]
  {M N : Type} [AddCommGroup M] [Module T M] [Module Ap M] [AddCommGroup N] [Module T N]

theorem mulAct (R : HeckeRingModule (iwahoriSubgroup L m) Ap M) (e : N ≃ₗ[T] M) (f g : GL (Fin m) K → Ap) (hf : GoodK (iwahoriSubgroup L m) f)
    (hg : GoodK (iwahoriSubgroup L m) g) (a b c : T) (ha : ∀ x, R.rho f x = a • x) (hb : ∀ x, R.rho g x = b • x)
    (hc : ∀ x, R.rho (cosetKernelConvolution₂ (iwahoriSubgroup L m) f g) x = c • x) : ∀ v : N, c • v = a • b • v := by
  intro v
  apply e.injective
  rw [map_smul, map_smul, map_smul, ← hc, R.mul _ _ hf hg, Module.End.mul_apply, hb, ha]

theorem oneAct (R : HeckeRingModule (iwahoriSubgroup L m) Ap M) (e : N ≃ₗ[T] M) (a : T) (ha : ∀ x, R.rho (doubleCosetIndicator₃ (iwahoriSubgroup L m) 1) x = a • x) :
    ∀ v : N, a • v = v := by
  intro v
  apply e.injective
  rw [map_smul, ← ha, R.one, Module.End.one_apply]
end

theorem perJ (hD : T.DominantDoubleCosetMul) (h2 : IwahoriHeckeIntertwinerRelations) {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ}
    (𝔇 : PatchedFunctor A Δ Tp U) (p m : ℕ) (expT : (Fin m → ℕ) → Tp) (V : ProfiniteCoefficientModule A Δ) (nv : Tp → A)
    {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (i : Fin m) (hi : (i : ℕ) + 1 < m) (j : ℕ)
    (Gp' : Type) [Group Gp'] (IwG' : Subgroup Gp') (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp'))
    {N : Type} [AddCommGroup N] [Module (𝔇.Tr p) N] (hq : ∃ f, 0 < f ∧ L.q = p ^ f)
    (e : N ≃ₗ[𝔇.Tr p] LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 V j))
    (hut1 : ∀ v : N, 𝔇.utT p 1 • v = v)
    (hR : letI : AddCommGroup (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) := IwahoriHeckeAction.moduleAddCommGroup p 𝔇 V j
      (∀ x : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j, 𝔇.utT p 1 • x = x) →
      letI : Module (IwahoriHeckeAction.Ap A p) (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇))
      ∃ R : HeckeRingModule (iwahoriSubgroup L m) (IwahoriHeckeAction.Ap A p) (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j),
        (∀ e, Antitone e → ∀ x, R.rho (doubleCosetIndicator₃ (iwahoriSubgroup L m) (diagonalUnitGL m fun k => L.ϖ ^ e k)) x =
          (𝔇.alg p (nv (expT e)) * 𝔇.utT p (expT e)) • x) ∧
        (∀ f, GoodK (iwahoriSubgroup L m) f → ∀ h ∈ T.PrimeToPHeckeImage 𝔇 p, ∀ x, R.rho f (h • x) = h • R.rho f x) ∧
        (∀ t', (∀ δ', 𝔇.cls δ' = t' → (ι (𝔇.emb δ')).1 ∈ iwahoriSubgroup L m) →
          ∀ f, GoodK (iwahoriSubgroup L m) f → ∀ x, R.rho f (𝔇.utT p t' • x) = 𝔇.utT p t' • R.rho f x)) :
    ∃ τ : N →+ N,
      (∀ k ≤ m, k ≠ (i : ℕ) + 1 → ∀ v, τ (T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m k) • v) =
        T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m k) • τ v) ∧
      (∀ v, T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m ((i : ℕ) + 1)) • τ (T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m ((i : ℕ) + 1)) • v) =
        ((L.q : 𝔇.Tr p) * T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m i) * T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m ((i : ℕ) + 2))) • τ v) ∧
      (∀ v, ((L.q : 𝔇.Tr p) * T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m i) * T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m ((i : ℕ) + 2)) *
          T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m ((i : ℕ) + 1)) ^ 2) • τ (τ v) =
        (((L.q : 𝔇.Tr p) * ((L.q : 𝔇.Tr p) * T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m i) *
            T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m ((i : ℕ) + 2))) - T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m ((i : ℕ) + 1)) ^ 2) *
          ((L.q : 𝔇.Tr p) * T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m ((i : ℕ) + 1)) ^ 2 -
            (L.q : 𝔇.Tr p) * T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m i) * T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m ((i : ℕ) + 2)))) • v) ∧
      (∀ h ∈ T.PrimeToPHeckeImage 𝔇 p, ∀ v, τ (h • v) = h • τ v) ∧
      (∀ t', (∀ δ', 𝔇.cls δ' = t' → (ι (𝔇.emb δ')).1 ∈ iwahoriSubgroup L m) →
        ∀ v, τ (𝔇.utT p t' • v) = 𝔇.utT p t' • τ v) ∧
      (∀ k ≤ m, ∀ w : N, ∃ v, T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m k) • v = w) ∧
      (∀ e e', Antitone e → Antitone e' → ∀ v : N,
        T.unnormalizedHeckeOp 𝔇 p nv expT (e + e') • v = T.unnormalizedHeckeOp 𝔇 p nv expT e • T.unnormalizedHeckeOp 𝔇 p nv expT e' • v) ∧
      (∀ v : N, T.unnormalizedHeckeOp 𝔇 p nv expT 0 • v = v) := by
  letI : AddCommGroup (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) := IwahoriHeckeAction.moduleAddCommGroup p 𝔇 V j
  letI : Module (IwahoriHeckeAction.Ap A p) (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇))
  have hut : ∀ x : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j, 𝔇.utT p 1 • x = x := fun x => by
    have := hut1 (e.symm x)
    rw [← map_smul] at this
    exact e.symm.injective this
  obtain ⟨R, hR1, hR2, hR3⟩ := hR hut
  set u : ℕ → 𝔇.Tr p := fun k => T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m k) with hud
  have hu : ∀ k ≤ m, ∀ x, iwahoriOperatorU₂ L R k x = u k • x := by
    intro k _ x
    unfold iwahoriOperatorU₂
    rw [lamD_eq_diagonal_uniformizer_pow]
    exact hR1 _ (initialIndicator_anti m k) x
  obtain ⟨τ, t1, t2, t3, t4, t5⟩ := transfer L (IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇)) (fun a x => rfl) h2 R
    (qUnit L p hq) e i hi u hu
  refine ⟨τ, t1, t2, t3, fun h hh v => t4 h (fun f hf x => hR2 f hf h hh x) v,
    fun t ht v => t4 _ (fun f hf x => hR3 t ht f hf x) v, t5, ?_, ?_⟩
  · intro e₁ e₂ h₁ h₂ v
    refine mulAct L R e _ _ (EichlerShimuraIwahori.IwahoriKernelFiniteness.goodInd _ _) (EichlerShimuraIwahori.IwahoriKernelFiniteness.goodInd _ _) _ _ _ (hR1 _ h₁) (hR1 _ h₂) ?_ v
    intro x
    rw [hD K L m _ e₁ e₂ h₁ h₂]
    exact hR1 _ (h₁.add h₂) x
  · intro v
    refine oneAct L R e _ ?_ v
    intro x
    have hd : (1 : GL (Fin m) K) = diagonalUnitGL m (fun k : Fin m => L.ϖ ^ (0 : Fin m → ℕ) k) := by
      rw [← EichlerShimuraIwahori.IwahoriKernelFiniteness.diagonalUnitGL_one]; congr 1; funext a; simp
    rw [hd]
    exact hR1 0 (fun _ _ _ => le_rfl) x
end IndicatorCocharacter
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IndicatorCocharacter
set_option linter.unusedSectionVars false
open EichlerShimuraIwahori.BernsteinThetaCommutation EichlerShimuraIwahori.IwahoriHeckeStatements

theorem finOfFinA {A T : Type} [CommRing A] [CommRing T] (α : A →+* T) (p : ℕ) (hp : IsUnit ((p : T)))
    {K : Type} [AddCommGroup K] [Module T K] (h : IsFiniteAfterInvertingP α p K) : Module.Finite T K := by
  obtain ⟨s, hs⟩ := h
  refine ⟨⟨s, ?_⟩⟩
  rw [eq_top_iff]
  intro v _
  obtain ⟨N, c, hc⟩ := hs v
  obtain ⟨u, hu⟩ := hp.pow N
  have : v = ((u⁻¹ : Tˣ) : T) • (((p : T) ^ N) • v) := by rw [← hu, smul_smul, Units.inv_mul, one_smul]
  rw [this, hc]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span hy))

theorem pUnit {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) :
    IsUnit ((p : 𝔇.Tr p)) := by
  have := IwahoriHeckeAction.alg_p_unit p 𝔇
  rwa [map_natCast] at this

theorem raPkgOf (hD : T.DominantDoubleCosetMul) (hH : T.IwahoriHeckeRepresentation) (hF : IwahoriHeckeAction.IwahoriDoubleCosetFinite) (h2 : IwahoriHeckeIntertwinerRelations) : T.IntertwinerRelations := by
  intro A Δ Tp _ _ _ U 𝔇 p m _ 𝒦 expT V Mo ρ nv i hi K Gp' _ _ L IwG' ι hIw hq hanch hMo hρ hnv1 hnvp hc hF'
    hinj hcls hfin hGen hut1 hFinA hrel hK
  choose τ t1 t2 t3 t4 t5 t6 t7 t8 using fun j => perJ hD h2 𝔇 p m expT V nv L i hi j Gp' IwG' ι hq
    (Classical.choice (hK V j)) (hut1 j)
    (hH A Δ Tp U 𝔇 p m expT V Mo ρ nv K Gp' L IwG' ι j hIw hq hanch hMo hρ hnv1 hnvp hc hF' hinj hcls hfin hF)
  set x := T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m ((i : ℕ) + 1)) with hx
  set πe := (L.q : 𝔇.Tr p) * T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m i) * T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m ((i : ℕ) + 2))
    with hπ
  have hfinM : ∀ j, Module.Finite (𝔇.Tr p) (𝒦.K j V) := fun j => finOfFinA _ p (pUnit 𝔇 p) (hFinA j)
  have htop : ∀ j, 𝒦.D < j → Subsingleton (𝒦.K j V) := fun j h => 𝒦.top j V h
  obtain ⟨y, hy⟩ := exists_inverse_action_of_surjective_nakayama (M := fun j => 𝒦.K j V) 𝒦.D htop hfinM x (fun j w => t6 j _ (by omega) w)
  have hqT : IsUnit ((L.q : 𝔇.Tr p)) := by
    obtain ⟨f, -, hf⟩ := hq; rw [hf, Nat.cast_pow]; exact (pUnit 𝔇 p).pow f
  obtain ⟨qu, hqu⟩ := hqT
  have hπs : ∀ j (w : 𝒦.K j V), ∃ v, πe • v = w := by
    intro j w
    obtain ⟨v1, hv1⟩ := t6 j i (by omega) w
    obtain ⟨v2, hv2⟩ := t6 j ((i : ℕ) + 2) (by omega) v1
    refine ⟨((qu⁻¹ : (𝔇.Tr p)ˣ) : 𝔇.Tr p) • v2, ?_⟩
    calc πe • (((qu⁻¹ : (𝔇.Tr p)ˣ) : 𝔇.Tr p) • v2)
        = ((qu : 𝔇.Tr p) * ((qu⁻¹ : (𝔇.Tr p)ˣ) : 𝔇.Tr p)) • (T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m i) •
            T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m ((i : ℕ) + 2)) • v2) := by
          rw [hπ, ← hqu, smul_smul, smul_smul, smul_smul]; congr 1; ring
      _ = w := by rw [Units.mul_inv, one_smul, hv2, hv1]
  obtain ⟨z, hz⟩ := exists_inverse_action_of_surjective_nakayama (M := fun j => 𝒦.K j V) 𝒦.D htop hfinM πe hπs
  set S : Subring (𝔇.Tr p) := commutingSubring (T := 𝔇.Tr p) (M := fun j => 𝒦.K j V) τ with hS
  have uS : ∀ k ≤ m, k ≠ (i : ℕ) + 1 → T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m k) ∈ S :=
    fun k hk hk1 j v => t1 j k hk hk1 v
  have πS : πe ∈ S := S.mul_mem (S.mul_mem (natCast_mem S _) (uS i (by omega) (by omega))) (uS _ (by omega) (by omega))
  obtain ⟨pu, hpu⟩ := pUnit 𝔇 p
  have pinvS : ((pu⁻¹ : (𝔇.Tr p)ˣ) : 𝔇.Tr p) ∈ S := mem_comS_of_mul_eq_one (natCast_mem S p) (by rw [← hpu, Units.mul_inv])
  have hdom := dom_split (N := fun j => 𝒦.K j V) i hi (T.unnormalizedHeckeOp 𝔇 p nv expT) S (fun j v => t8 j v)
    (fun e e' he he' j v => t7 j e e' he he' v) (fun k _ hkm hki => uS k hkm hki)
  have polOf : ∀ f f', f' ∈ polynomialActingSubring (M := fun j => 𝒦.K j V) S x → (∀ j (v : 𝒦.K j V), f • v = f' • v) →
      f ∈ polynomialActingSubring (M := fun j => 𝒦.K j V) S x := by
    rintro f f' ⟨g, hg⟩ hff; exact ⟨g, fun j v => by rw [hff, hg]⟩
  have hUe : ∀ e, Antitone e → T.unnormalizedHeckeOp 𝔇 p nv expT e ∈ polynomialActingSubring (M := fun j => 𝒦.K j V) S x := by
    intro e he
    obtain ⟨s, hs, hact⟩ := hdom e he
    exact polOf _ _ (Subring.mul_mem _ (le_polynomialActingSubring S x hs) (Subring.pow_mem _ (self_mem_polynomialActingSubring S x) _)) hact
  have KummerReductionSourceData : ∀ h ∈ T.PrimeToPHeckeImage 𝔇 p, h ∈ S := fun h hh j v => t4 j h hh v
  have hutE : ∀ e, Antitone e → 𝔇.utT p (expT e) ∈ polynomialActingSubring (M := fun j => 𝒦.K j V) S x := by
    intro e he
    obtain ⟨N0, b, hb⟩ := hnvp (expT e)
    have eq : 𝔇.utT p (expT e) = ((pu⁻¹ : (𝔇.Tr p)ˣ) : 𝔇.Tr p) ^ N0 * (𝔇.alg p b * T.unnormalizedHeckeOp 𝔇 p nv expT e) := by
      unfold T.unnormalizedHeckeOp
      have h1 : 𝔇.alg p b * 𝔇.alg p (nv (expT e)) = (p : 𝔇.Tr p) ^ N0 := by
        rw [← map_mul, mul_comm, ← hb, map_pow, map_natCast]
      rw [← mul_assoc, ← mul_assoc, mul_assoc _ (𝔇.alg p b), h1, ← mul_pow, ← hpu, Units.inv_mul, one_pow, one_mul]
    rw [eq]
    refine Subring.mul_mem _ (Subring.pow_mem _ (le_polynomialActingSubring S x pinvS) _)
      (Subring.mul_mem _ (le_polynomialActingSubring S x (KummerReductionSourceData _ ⟨fun n => 𝔇.s n b, fun n => 𝔇.s0 n b, rfl⟩)) (hUe e he))
  have hutS : ∀ t', (∀ δ', 𝔇.cls δ' = t' → (ι (𝔇.emb δ')).1 ∈ iwahoriSubgroup L m) → 𝔇.utT p t' ∈ S :=
    fun t' ht' j v => t5 j t' ht' v
  have hutP : ∀ t, 𝔇.utT p t ∈ polynomialActingSubring (M := fun j => 𝒦.K j V) S x := by
    intro t
    obtain ⟨e, he, t', h1, h2'⟩ := hrel t
    refine polOf _ _ (Subring.mul_mem _ (hutE e he) (le_polynomialActingSubring S x (hutS t' h2'))) (fun j v => ?_)
    have := h1 j v
    rwa [sub_smul, sub_eq_zero] at this
  have hall : ∀ f : 𝔇.Tr p, f ∈ polynomialActingSubring (M := fun j => 𝒦.K j V) S x := by
    intro f
    obtain ⟨g, hg, N, hN⟩ := hGen f
    have hgP : g ∈ polynomialActingSubring (M := fun j => 𝒦.K j V) S x := by
      refine (Subring.closure_le.mpr ?_) hg
      rintro w (hw | ⟨t, rfl⟩)
      · exact le_polynomialActingSubring S x (KummerReductionSourceData w hw)
      · exact hutP t
    have h1 : ((p : ℕ) : 𝔇.Tr p) ^ N * f ∈ polynomialActingSubring (M := fun j => 𝒦.K j V) S x := polOf _ _ hgP hN
    have h2e : f = ((pu⁻¹ : (𝔇.Tr p)ˣ) : 𝔇.Tr p) ^ N * (((p : ℕ) : 𝔇.Tr p) ^ N * f) := by
      rw [← mul_assoc, ← mul_pow, ← hpu, Units.inv_mul, one_pow, one_mul]
    rw [h2e]; exact Subring.mul_mem _ (Subring.pow_mem _ (le_polynomialActingSubring S x pinvS) _) h1
  have hyx : ∀ j (v : 𝒦.K j V), y • x • v = v := fun j v => by rw [smul_smul, mul_comm]; exact hy j v
  have hτx : ∀ j (v : 𝒦.K j V), τ j (x • v) = (πe * y) • τ j v := by
    intro j v
    have h1 := t2 j v
    have e1 : τ j (x • v) = y • x • τ j (x • v) := (hyx j _).symm
    rw [e1, h1, smul_smul, mul_comm]
  have hτy : ∀ j (v : 𝒦.K j V), τ j (y • v) = (z * x) • τ j v := by
    intro j v
    have h1 := t2 j (y • v)
    rw [smul_smul x y, hy j v] at h1
    have e1 : τ j (y • v) = z • πe • τ j (y • v) := by rw [smul_smul, mul_comm z]; exact (hz j _).symm
    rw [e1, ← h1, smul_smul]
  have σS : x + πe * y ∈ S := by
    intro j v
    calc τ j ((x + πe * y) • v) = τ j (x • v) + τ j (πe • y • v) := by rw [add_smul, map_add, mul_smul]
      _ = (πe * y) • τ j v + πe • τ j (y • v) := by rw [hτx, πS j]
      _ = (πe * y) • τ j v + x • τ j v := by rw [hτy, smul_smul πe, ← mul_assoc, mul_smul (πe * z) x, hz j]
      _ = (x + πe * y) • τ j v := by rw [add_smul, add_comm]
  have hq0 : ∀ j (v : 𝒦.K j V), (x * x - ((⟨x + πe * y, σS⟩ : S) : 𝔇.Tr p) * x + ((⟨πe, πS⟩ : S) : 𝔇.Tr p)) • v = 0 := by
    intro j v
    have : x * x - ((⟨x + πe * y, σS⟩ : S) : 𝔇.Tr p) * x + ((⟨πe, πS⟩ : S) : 𝔇.Tr p) = πe - πe * (x * y) := by
      simp only; ring
    rw [this, sub_smul, mul_smul πe, hy j v, sub_self]
  refine ⟨S, τ, KummerReductionSourceData, hutS, πS, fun s hs j v => hs j v, hall, fun e he => hdom e he, t2, t3, ⟨y, hy⟩, ⟨z, hz⟩, ?_⟩
  intro f
  exact integ S x ⟨x + πe * y, σS⟩ ⟨πe, πS⟩ hq0 f (hall f)
end IndicatorCocharacter
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IndicatorCocharacter
set_option linter.unusedSectionVars false
open EichlerShimuraIwahori.BernsteinThetaCommutation EichlerShimuraIwahori.IwahoriHeckeStatements

section
variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ} {T Ap : Type} [CommRing T] [CommRing Ap]
  {M N : Type} [AddCommGroup M] [Module T M] [Module Ap M] [AddCommGroup N] [Module T N]

theorem unitsT (h2 : IwahoriHeckeIntertwinerRelations) (R : HeckeRingModule (iwahoriSubgroup L m) Ap M) (hq : IsUnit ((L.q : Ap))) (e : N ≃ₗ[T] M) (u : ℕ → T)
    (hu : ∀ k ≤ m, ∀ x, iwahoriOperatorU₂ L R k x = u k • x) : ∀ k ≤ m, ∀ w : N, ∃ v, u k • v = w := by
  obtain ⟨hUu, -, -⟩ := h2 K L m Ap M R hq
  intro k hk w
  obtain ⟨w0, hw0⟩ := hUu k
  refine ⟨e.symm (((w0⁻¹ : (Module.End Ap M)ˣ) : Module.End Ap M) (e w)), ?_⟩
  rw [← map_smul, ← hu k hk, ← hw0, ← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply,
    LinearEquiv.symm_apply_apply]
end

section
variable {Rg : Type} [CommRing Rg] {N : ℕ → Type} [∀ j, AddCommGroup (N j)] [∀ j, Module Rg (N j)]

theorem dom_unit {m : ℕ} (w : (Fin m → ℕ) → Rg)
    (hw0 : ∀ j (v : N j), w 0 • v = v)
    (hmul : ∀ e e', Antitone e → Antitone e' → ∀ j (v : N j), w (e + e') • v = w e • w e' • v)
    (hu : ∀ k, 1 ≤ k → k ≤ m → ∃ y : Rg, ∀ j (v : N j), (w (T.initialIndicator m k) * y) • v = v) :
    ∀ e, Antitone e → ∃ y : Rg, ∀ j (v : N j), (w e * y) • v = v := by
  intro e
  induction' hs : ∑ a, e a using Nat.strong_induction_on with n ih generalizing e
  intro he
  by_cases h0 : e = 0
  · subst h0
    exact ⟨1, fun j v => by rw [mul_one, hw0]⟩
  set k := positiveEntryCount e with hk
  have hpos := pos_iff he
  have hk1 : 1 ≤ k := by
    by_contra hc
    apply h0; funext a
    have := (hpos a).not.mpr (by omega)
    simp only [Pi.zero_apply]; omega
  have hkm : k ≤ m := positiveEntryCount_le e
  set e' : Fin m → ℕ := fun a => e a - T.initialIndicator m k a with he'd
  have hee : e = e' + T.initialIndicator m k := by
    funext a
    simp only [Pi.add_apply, he'd, T.initialIndicator]
    have := hpos a
    split_ifs with h <;> omega
  have he' : Antitone e' := by
    intro a b hab
    have h1 := he hab
    have ha := hpos a
    have hb := hpos b
    have : (a : ℕ) ≤ b := hab
    simp only [he'd, T.initialIndicator]
    split_ifs <;> omega
  have hlt : ∑ a, e' a < n := by
    rw [← hs]
    have hm0 : 0 < m := by omega
    refine Finset.sum_lt_sum (fun a _ => by simp only [he'd]; omega) ⟨⟨0, hm0⟩, Finset.mem_univ _, ?_⟩
    have : 0 < e ⟨0, hm0⟩ := (hpos _).mpr (by simp; omega)
    simp only [he'd, T.initialIndicator]
    split_ifs <;> omega
  obtain ⟨y', hy'⟩ := ih _ hlt e' rfl he'
  obtain ⟨yk, hyk⟩ := hu k hk1 hkm
  refine ⟨y' * yk, fun j v => ?_⟩
  have e1 : (w e * (y' * yk)) • v = w e • (y' * yk) • v := mul_smul _ _ _
  conv_lhs => rw [e1, hee]
  rw [hmul e' _ he' (initialIndicator_anti m k), smul_smul (w (T.initialIndicator m k)), smul_smul (w e')]
  have e2 : w e' * (w (T.initialIndicator m k) * (y' * yk)) = (w e' * y') * (w (T.initialIndicator m k) * yk) := by ring
  rw [e2, mul_smul, hyk, hy']
end

theorem perJ0 (hD : T.DominantDoubleCosetMul) (h2 : IwahoriHeckeIntertwinerRelations) {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ}
    (𝔇 : PatchedFunctor A Δ Tp U) (p m : ℕ) (expT : (Fin m → ℕ) → Tp) (V : ProfiniteCoefficientModule A Δ) (nv : Tp → A)
    {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (j : ℕ)
    (Gp' : Type) [Group Gp'] (IwG' : Subgroup Gp') (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp'))
    {N : Type} [AddCommGroup N] [Module (𝔇.Tr p) N] (hq : ∃ f, 0 < f ∧ L.q = p ^ f)
    (e : N ≃ₗ[𝔇.Tr p] LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 V j))
    (hut1 : ∀ v : N, 𝔇.utT p 1 • v = v)
    (hR : letI : AddCommGroup (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) := IwahoriHeckeAction.moduleAddCommGroup p 𝔇 V j
      (∀ x : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j, 𝔇.utT p 1 • x = x) →
      letI : Module (IwahoriHeckeAction.Ap A p) (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇))
      ∃ R : HeckeRingModule (iwahoriSubgroup L m) (IwahoriHeckeAction.Ap A p) (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j),
        (∀ e, Antitone e → ∀ x, R.rho (doubleCosetIndicator₃ (iwahoriSubgroup L m) (diagonalUnitGL m fun k => L.ϖ ^ e k)) x =
          (𝔇.alg p (nv (expT e)) * 𝔇.utT p (expT e)) • x) ∧
        (∀ f, GoodK (iwahoriSubgroup L m) f → ∀ h ∈ T.PrimeToPHeckeImage 𝔇 p, ∀ x, R.rho f (h • x) = h • R.rho f x) ∧
        (∀ t', (∀ δ', 𝔇.cls δ' = t' → (ι (𝔇.emb δ')).1 ∈ iwahoriSubgroup L m) →
          ∀ f, GoodK (iwahoriSubgroup L m) f → ∀ x, R.rho f (𝔇.utT p t' • x) = 𝔇.utT p t' • R.rho f x)) :
    (∀ k ≤ m, ∀ w : N, ∃ v, T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m k) • v = w) ∧
      (∀ e e', Antitone e → Antitone e' → ∀ v : N,
        T.unnormalizedHeckeOp 𝔇 p nv expT (e + e') • v = T.unnormalizedHeckeOp 𝔇 p nv expT e • T.unnormalizedHeckeOp 𝔇 p nv expT e' • v) ∧
      (∀ v : N, T.unnormalizedHeckeOp 𝔇 p nv expT 0 • v = v) := by
  letI : AddCommGroup (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) := IwahoriHeckeAction.moduleAddCommGroup p 𝔇 V j
  letI : Module (IwahoriHeckeAction.Ap A p) (IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (IwahoriHeckeAction.apM p (𝔇.alg p) (IwahoriHeckeAction.alg_p_unit p 𝔇))
  have hut : ∀ x : IwahoriHeckeAction.LocalizedLimitCohomology p 𝔇 V j, 𝔇.utT p 1 • x = x := fun x => by
    have := hut1 (e.symm x)
    rw [← map_smul] at this
    exact e.symm.injective this
  obtain ⟨R, hR1, hR2, hR3⟩ := hR hut
  set u : ℕ → 𝔇.Tr p := fun k => T.unnormalizedHeckeOp 𝔇 p nv expT (T.initialIndicator m k) with hud
  have hu : ∀ k ≤ m, ∀ x, iwahoriOperatorU₂ L R k x = u k • x := by
    intro k _ x
    unfold iwahoriOperatorU₂
    rw [lamD_eq_diagonal_uniformizer_pow]
    exact hR1 _ (initialIndicator_anti m k) x
  refine ⟨unitsT L h2 R (qUnit L p hq) e u hu, ?_, ?_⟩
  · intro e₁ e₂ h₁ h₂ v
    refine mulAct L R e _ _ (EichlerShimuraIwahori.IwahoriKernelFiniteness.goodInd _ _) (EichlerShimuraIwahori.IwahoriKernelFiniteness.goodInd _ _) _ _ _ (hR1 _ h₁) (hR1 _ h₂) ?_ v
    intro x
    rw [hD K L m _ e₁ e₂ h₁ h₂]
    exact hR1 _ (h₁.add h₂) x
  · intro v
    refine oneAct L R e _ ?_ v
    intro x
    have hd : (1 : GL (Fin m) K) = diagonalUnitGL m (fun k : Fin m => L.ϖ ^ (0 : Fin m → ℕ) k) := by
      rw [← EichlerShimuraIwahori.IwahoriKernelFiniteness.diagonalUnitGL_one]; congr 1; funext a; simp
    rw [hd]
    exact hR1 0 (fun _ _ _ => le_rfl) x

theorem uNzOf (hD : T.DominantDoubleCosetMul) (hH : T.IwahoriHeckeRepresentation) (hF : IwahoriHeckeAction.IwahoriDoubleCosetFinite) (h2 : IwahoriHeckeIntertwinerRelations) : T.UNz := by
  intro A Δ Tp _ _ _ U 𝔇 p m _ 𝒦 expT V Mo ρ nv K Gp' _ _ L IwG' ι hIw hq hanch hMo hρ hnv1 hnvp hc hF'
    hinj hcls hfin hGen hut1 hFinA hrel hK
  choose t6 t7 t8 using fun j => perJ0 hD h2 𝔇 p m expT V nv L j Gp' IwG' ι hq
    (Classical.choice (hK V j)) (hut1 j)
    (hH A Δ Tp U 𝔇 p m expT V Mo ρ nv K Gp' L IwG' ι j hIw hq hanch hMo hρ hnv1 hnvp hc hF' hinj hcls hfin hF)
  have hfinM : ∀ j, Module.Finite (𝔇.Tr p) (𝒦.K j V) := fun j => finOfFinA _ p (pUnit 𝔇 p) (hFinA j)
  have htop : ∀ j, 𝒦.D < j → Subsingleton (𝒦.K j V) := fun j h => 𝒦.top j V h
  have hdu := dom_unit (N := fun j => 𝒦.K j V) (T.unnormalizedHeckeOp 𝔇 p nv expT) (fun j v => t8 j v)
    (fun e e' he he' j v => t7 j e e' he he' v)
    (fun k _ hkm => exists_inverse_action_of_surjective_nakayama (M := fun j => 𝒦.K j V) 𝒦.D htop hfinM _ (fun j w => t6 j k hkm w))
  intro e he
  obtain ⟨y, hy⟩ := hdu e he
  refine ⟨𝔇.alg p (nv (expT e)) * y, fun j v => ?_⟩
  have := hy j v
  unfold T.unnormalizedHeckeOp at this
  rw [← this]
  congr 1; ring
end IndicatorCocharacter
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace ChangeOfWeight.NonPolarizedBaseChange
open DeRhamReciprocity.F.AutomorphyTransferEquivalence

theorem fwdY (hL : RegularReciprocity.W0.Laws) (hG : DeRhamReciprocity.F.BrG) (hA : DeRhamReciprocity.F.AutomorphicNotionsComparison) {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld)
    [NumberField K] (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (π : Cusp K (Fin n)) (hn : 0 < n) (hK : PolarisedDeformation.Fd K)
    (h : DeRhamReciprocity.IsAttachedToUnitaryCuspForm False K ι e μ r π) : IsRep (Gal K) r ∧ AutomorphyLifting.UnrAe K r ∧
      RegularReciprocity.World.FrobeniusSatakeMatch (W := RegularReciprocity.W0) ι {RegularReciprocity.ofUnitaryCuspForm π hn h.uni} e (gen r) ∧
      RegularReciprocity.World.WtI (W := RegularReciprocity.W0) ι {RegularReciprocity.ofUnitaryCuspForm π hn h.uni} e μ ∧
      ∀ P, PolarisedDeformation.Sph π P → RegularReciprocity.World.isobaricSpherical (W := RegularReciprocity.W0) {RegularReciprocity.ofUnitaryCuspForm π hn h.uni} P := by
  have hb := (hA hL p n ι K (nice_of hG p K hK)).2 π hn h.uni
  obtain ⟨h1, h2, h3⟩ := (hb.2.2.2.2 e r).1 h.att
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro j
    rw [infinityType_singleton, ← hb.2.2.1]
    exact h.inf j
  · intro P hP s hs
    rw [Multiset.mem_singleton] at hs
    subst hs
    exact (hb.2.1 P).1 hP

theorem backY (hW : DeRhamReciprocity.F.AutomorphicTransferInputs₂) (hG : DeRhamReciprocity.F.BrG) (hA : DeRhamReciprocity.F.AutomorphicNotionsComparison) (gal : RegularReciprocity.W0.GaloisRepOfForms False) {p n : ℕ} [Fact p.Prime]
    (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (A : RegularReciprocity.W0.I K) (hn : 0 < n)
    (hK : PolarisedDeformation.Fd K) (hwt : RegularReciprocity.World.WtI ι A e μ) (hreg : DworkFamily.IsRegularHodgeTate n μ) (hrep : IsRep (Gal K) r)
    (hun : AutomorphyLifting.UnrAe K r) (hirr : Irr (Gal K) (gen r)) (hmt : RegularReciprocity.World.FrobeniusSatakeMatch ι A e (gen r)) :
    ∃ π : Cusp K (Fin n), DeRhamReciprocity.IsAttachedToUnitaryCuspForm False K ι e μ r π ∧ (∀ P, RegularReciprocity.World.isobaricSpherical A P → PolarisedDeformation.Sph π P) ∧
      ∃ u : π.Unitary, A = {RegularReciprocity.ofUnitaryCuspForm π hn u} := by
  have hN := nice_of hG p K hK
  have hg := (hG p n K inferInstance).1 r
  have hrep' := hg.1.1 hrep
  have hun' := hg.2.1.1 hun
  have hirr' := hg.2.2.1.1 hirr
  have halg := alg_of_wt hwt
  have hrg := reg_of_wt hwt fun j => (hreg j).1
  have hm := (hW.calc'.m K hN p ι n A e (gen r) hrep' hun').2 hmt
  obtain ⟨s, rfl⟩ := (hW.cusp p ι False gal K A e hN halg hrg (fun h => h.elim)).2 n (gen r) hn
    hrep' hun' hirr' hmt
  have hrk : RegularReciprocity.W0.rk s = n := by rw [← rank_single]; exact hm.1
  obtain ⟨π, hn', u, rfl⟩ := (hA hW.laws p n ι K hN).1 s hrk
  have hb := (hA hW.laws p n ι K hN).2 π hn' u
  refine ⟨π, ⟨u, fun h => h.elim, (hb.2.2.2.2 e r).2 ⟨hrep, hun, hmt⟩, hreg, ?_⟩, ?_, u, rfl⟩
  · intro j
    rw [hb.2.2.1, ← infinityType_singleton]
    exact hwt j
  · intro P hP
    exact (hb.2.1 P).2 (hP _ (Multiset.mem_singleton_self _))

end ChangeOfWeight.NonPolarizedBaseChange
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace ChangeOfWeight.NonPolarizedBaseChange
open DeRhamReciprocity.F.AutomorphyTransferEquivalence

theorem bcY_of (hW : DeRhamReciprocity.F.AutomorphicTransferInputs₂) (hG : DeRhamReciprocity.F.BrG) (hA : DeRhamReciprocity.F.AutomorphicNotionsComparison) (gal : RegularReciprocity.W0.GaloisRepOfForms False) : ChangeOfWeight.T.BcY := by
  intro p n _ ι K L _ _ e μ r π hn hK hL hKL h hirr
  obtain ⟨hrep, hun, hmt, hwt, hsph⟩ := fwdY hW.laws hG hA ι K e μ r π hn hK h
  have hNK := nice_of hG p K hK
  have hNL := nice_of hG p L hL
  obtain ⟨A', hbc⟩ := hW.laws.bc K L hNK hNL hKL {RegularReciprocity.ofUnitaryCuspForm π hn h.uni}
  have hgK := (hG p n K inferInstance).1 r
  have hgL := (hG p n L inferInstance).1 r
  have hrepK' := hgK.1.1 hrep
  have hunK' := hgK.2.1.1 hun
  have hm := (hW.calc'.m K hNK p ι n _ e (gen r) hrepK' hunK').2 hmt
  have hmt' := (hm.2.2.2.1 L A' hNL hKL).1 hbc
  have hres := (hW.basic.ops p n K (gen r) inferInstance hrepK').2.2.2.2.2 L inferInstance hKL
  have hrepL := hgL.1.2 hres.1
  have hunL := hgL.2.1.2 (hres.2.2.2.1 hunK')
  have hwt' : RegularReciprocity.World.WtI ι A' e μ := fun j =>
    (hW.laws.baseChangeInput K L hNK hNL hKL _ A' hbc _).trans (hwt j)
  obtain ⟨π', h', hs, u', hA'⟩ := backY hW hG hA gal ι L e μ r A' hn hL hwt' h.reg hrepL hunL hirr hmt'
  refine ⟨π', h', fun P hP hsp => hs P (hW.laws.bcx K L hNK hNL hKL _ A' hbc P hP (hsph P hsp)).1, ?_⟩
  intro _ P hP hsp hF
  have hx := (hW.laws.bcx K L hNK hNL hKL _ A' hbc P hP (hsph P hsp)).2
  rw [hA', DeRhamReciprocity.F.FormConversionSatake.sat_ofUnitaryCuspForm π' hn u' P hP, DeRhamReciprocity.F.FormConversionSatake.sat_ofUnitaryCuspForm π hn h.uni P hP] at hx
  have hq : GaloisComparison.qq L P = GaloisComparison.qq K P ^ _ :=
    RegularReciprocity.AlmostEverywherePowerSumMatching.q_rel hW.basic (inferInstance : FiniteDimensional ℚ K) (inferInstance : FiniteDimensional ℚ L) hKL hP
  rw [hp_pol] at hF ⊢
  rw [hx]
  exact frob_up hKL h.att.1 hP hq _ e hF

end ChangeOfWeight.NonPolarizedBaseChange
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NormFunctor Filter MvPolynomial
set_option linter.unusedVariables false

noncomputable section
namespace ChangeOfWeight
namespace CharpolyCoefficientIndex
variable {l : ℕ} [Fact l.Prime]

theorem coeff_prod_X_sub_C_eq_esymm {K : Type} [CommRing K] {m : ℕ} (α : Fin m → K) (k : Fin m) :
    (∏ s, (Polynomial.X - Polynomial.C (α s))).coeff (m - (k.val + 1)) = (-1) ^ (k.val + 1) * elementarySymmetricValue α (k.val + 1) := by
  have hc : Multiset.card (Finset.univ.val.map α) = m := by simp
  have h := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map α) (k := m - (k.val + 1)) (by rw [hc]; omega)
  have hk := k.2
  rw [hc, show m - (m - (k.val + 1)) = k.val + 1 by omega, Finset.esymm_map_val, Multiset.map_map] at h
  exact h

theorem map_gam {R S σ : Type} [CommRing R] [CommRing S] [Algebra ℤ R] [Algebra ℤ S] (f : R →+* S) (v : σ → R) (Γ : MvPolynomial σ ℤ) :
    f (aeval v Γ) = aeval (fun s => f (v s)) Γ := by
  induction Γ using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, eq_intCast, eq_intCast, map_intCast]
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp => simp [hp]

theorem map_aeval_ne_zero_of_generic {R : Type} [CommRing R] [Algebra ℤ R] {m d : ℕ} {cc : Fin d → Fin d} {𝓔 : Finset ℤ}
    {Γ : MvPolynomial (Option (Fin d × Fin m)) ℤ} (hΓ : NonvanishingAtGenericRoots l cc 𝓔 Γ) (z : R →+* Ql l) (lv : R) (T : Fin d × Fin m → R)
    (th : Fin d → ℕ → R) (hth : ∀ c (k : Fin m), th c (m - (k.val + 1)) = (-1) ^ (k.val + 1) * lv ^ ((k.val + 1) * k.val / 2) * T (c, k))
    (q : Ql l) (hq : z lv = q) (α : Fin d → Fin m → Ql l)
    (hα : ∀ c (e : ℕ), e ≤ m → z (th c e) = (∏ s, (Polynomial.X - Polynomial.C (α c s))).coeff e)
    (h1 : q ≠ 0) (h2 : ∀ e, 1 ≤ e → e ≤ 2 * m → q ^ e ≠ 1) (h3 : ∀ c s, α c s ≠ 0) (h4 : ∀ c s s', α c s ≠ q * α c s')
    (h5 : ∀ c s s', ∀ e ∈ 𝓔, α c s * α (cc c) s' ≠ q ^ e) :
    z (aeval (fun o : Option (Fin d × Fin m) => o.elim lv T) Γ) ≠ 0 := by
  rw [map_gam]
  have h := hΓ q α (fun s => z (T s)) h1 h2 h3 (fun c k => ?_) h4 h5
  · have e : (fun s : Option (Fin d × Fin m) => z (s.elim lv T)) = fun o => o.elim q fun s => z (T s) := by
      funext o
      cases o with
      | none => exact hq
      | some s => rfl
    rwa [e]
  · have h := hα c _ (Nat.sub_le m (k.val + 1))
    rw [hth, coeff_prod_X_sub_C_eq_esymm, map_mul, map_mul, map_pow, map_pow, map_neg, map_one, hq, mul_assoc] at h
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h

theorem ball_abs {F : Filter ℕ} (A ν c₀ t : Ql l) (θ N c : ℕ → Ql l) (p k : ℕ) (r : ℝ) (hr : 0 < r) (hν : ‖ν‖ = 1)
    (hN : Tendsto N F (nhds ν)) (hc : Tendsto c F (nhds c₀)) (he : ∀ᶠ n in F, N n ^ p * θ n = (-1) ^ k * c n)
    (ht : t = (-1) ^ k * ν ^ p * A) (hb : ‖t - c₀‖ ≤ r) : ∀ᶠ n in F, ‖A - θ n‖ ≤ r := by
  have h0 : ν ≠ 0 := fun h => by simp [h] at hν
  have hp : ν ^ p ≠ 0 := pow_ne_zero _ h0
  have h1 : Tendsto θ F (nhds ((-1) ^ k * c₀ / ν ^ p)) := by
    refine ((hc.const_mul ((-1) ^ k)).div (hN.pow p) hp).congr' ?_
    filter_upwards [he, hN.eventually_ne h0] with n h h'
    simp only [Pi.div_apply]
    rw [← h, mul_div_cancel_left₀ _ (pow_ne_zero _ h')]
  have h2 : ‖A - (-1) ^ k * c₀ / ν ^ p‖ ≤ r := by
    have hs : ((-1 : Ql l) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    have : A - (-1) ^ k * c₀ / ν ^ p = (-1) ^ k * (t - c₀) / ν ^ p := by
      rw [ht]; field_simp; linear_combination (-(A * ν ^ p)) * hs
    rw [this, norm_div, norm_mul, norm_pow, norm_pow, hν]; simpa using hb
  filter_upwards [(Metric.tendsto_nhds.1 h1) r hr] with n h
  rw [← dist_eq_norm] at h2 ⊢
  exact (IsUltrametricDist.dist_triangle_max A _ (θ n)).trans (max_le h2 (by rw [dist_comm]; exact h.le))

theorem rel_all {R S : Type} [CommRing R] [CommRing S] (Rel : Subring (R × S)) {m : ℕ} (x : ℕ → R) (y : ℕ → S)
    (h : ∀ k : Fin m, (x (m - (k.val + 1)), y (m - (k.val + 1))) ∈ Rel) (hx : x m = 1 ∧ ∀ e > m, x e = 0)
    (hy : y m = 1 ∧ ∀ e > m, y e = 0) (e : ℕ) : (x e, y e) ∈ Rel := by
  rcases lt_trichotomy e m with he | rfl | he
  · have := h ⟨m - (e + 1), by omega⟩
    rwa [show m - (m - (e + 1) + 1) = e by omega] at this
  · rw [hx.1, hy.1]; exact Rel.one_mem
  · rw [hx.2 e he, hy.2 e he]; exact Rel.zero_mem

theorem rel_gam {R S σ : Type} [CommRing R] [CommRing S] [Algebra ℤ R] [Algebra ℤ S] (Rel : Subring (R × S)) (v : σ → R) (v' : σ → S)
    (h : ∀ s, (v s, v' s) ∈ Rel) (Γ : MvPolynomial σ ℤ) : (aeval v Γ, aeval v' Γ) ∈ Rel := by
  induction Γ using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, eq_intCast, eq_intCast]; exact intCast_mem Rel a
  | add p q hp hq => simpa using Rel.add_mem hp hq
  | mul_X p s hp => simpa using Rel.mul_mem hp (h s)

theorem galPtY_mono {E : Cf l} {m : ℕ} {D : FramedDeformation.GlobalLiftingData l E m} {U : Ultrafilter ℕ} {q k : ℕ} {ex : Fin k → ℕ} {Q : ℕ → FramedDeformation.TaylorWilesPrimes q}
    {Dn : ℕ → Set G} {ε ε' : ℝ} (h : ε ≤ ε') {η η' : Fin q → Fin k → Ql l} {x x' : (ℕ → G) → Ql l}
    {th th' : (ℕ → G) → ℕ → Ql l} {y : PolarisedDeformation.Pt D.R₀} (hη : η = η') (hx : ∀ γ, (∀ n, γ n ∈ Dn n) → x γ = x' γ ∧ th γ = th' γ)
    (H : GalPtY D U ex Q Dn ε η x th y) : GalPtY D U ex Q Dn ε' η' x' th' y := by
  subst hη
  obtain ⟨E', hE, fd, hy, H⟩ := H
  refine ⟨E', hE, fd, hy, fun K => ?_⟩
  obtain ⟨r, e, h1, h2, h3⟩ := H K
  refine ⟨r, e, h1, h2.mono fun n ⟨a, b, c, d, f, g⟩ => ⟨a, b, c, d, fun g hg i j => ?_, g⟩, fun γ hγ => ?_⟩
  · obtain ⟨o, ho, ho'⟩ := f g hg i j
    exact ⟨o, ho, ho'.trans h⟩
  · rw [← (hx γ hγ).1, ← (hx γ hγ).2]; exact h3 γ hγ

theorem norm_nat_le (N : ℕ) : ‖(N : Ql l)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ N
theorem norm_l_lt : ‖(l : Ql l)‖ < 1 := by
  have : ((l : ℚ_[l]) : Ql l) = (l : Ql l) := map_natCast (algebraMap ℚ_[l] (Ql l)) l
  rw [← this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one
theorem norm_cop {N : ℕ} (h : N.Coprime l) : ‖(N : Ql l)‖ = 1 := by
  have : ((N : ℚ_[l]) : Ql l) = (N : Ql l) := map_natCast (algebraMap ℚ_[l] (Ql l)) N
  rw [← this, PadicAlgCl.norm_extends]; exact Padic.norm_natCast_eq_one_iff.2 h.symm
theorem tend_one {F : Filter ℕ} (hF : F ≤ atTop) (N : ℕ → ℕ) (h0 : ∀ n, N n ≠ 0) (h : ∀ n, l ^ n ∣ N n - 1) :
    Tendsto (fun n => (N n : Ql l)) F (nhds 1) := by
  refine Tendsto.mono_left ?_ hF
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (l : Ql l)) norm_l_lt)
  obtain ⟨c, hc⟩ := h n
  have : (N n : Ql l) - 1 = (l : Ql l) ^ n * c := by
    rw [← Nat.cast_one, ← Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (h0 n)), hc]; push_cast; rfl
  rw [this, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (norm_nat_le c)
end CharpolyCoefficientIndex
end ChangeOfWeight
end
end
