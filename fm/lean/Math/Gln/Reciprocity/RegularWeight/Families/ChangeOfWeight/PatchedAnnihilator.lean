import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.WeightCorrespondence
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.BlockWeights
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.DecompositionRestriction
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.StandardReduction
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.BaseAndSteps
section

open Classicality Filter

noncomputable section
namespace ChangeOfWeight
namespace PatchedAnnihilatorMembership
section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ}

theorem mem_patched_annihilator_of_eventually (𝔇 : PatchedFunctor A Δ Tp U) (M : ProfiniteCoefficientModule A Δ) (c : ∀ n, 𝔇.H n)
    (h : ∀ᶠ n in (U : Filter ℕ), ∀ (a : FiniteCoefficientModule A Δ) j (v : (𝔇.D n a).X j), c n • v = 0) : c ∈ 𝔇.PatchedCohomologyAnnihilator₂ M := by
  unfold PatchedFunctor.PatchedCohomologyAnnihilator₂
  refine Submodule.mem_iInf _ |>.2 fun j => ?_
  refine Submodule.mem_annihilator.2 fun x _ => ?_
  funext k
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x k)
  rw [Pi.smul_apply, ← hy, ← Submodule.Quotient.mk_smul]
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  show ∀ᶠ n in (U : Filter ℕ), (c • y) n = 0
  filter_upwards [h] with n hn
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (y n)
  show c n • y n = 0
  rw [← hw, ← Submodule.Quotient.mk_smul]
  have : c n • w = 0 := Subtype.ext (hn _ _ w.1)
  rw [this, Submodule.Quotient.mk_zero]
end
end PatchedAnnihilatorMembership
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace ChangeOfWeight
namespace AntitoneWeightUniqueness

theorem rev_map (N : ℕ) (w : Fin N → ℤ) :
    ((Finset.univ.val.map fun l : Fin N => w l.rev + ((l.val : ℕ) : ℤ)).map
      fun a : ℤ => ((AutomorphyLifting.E.hf N : ℤ) : ℂ) / 2 - (a : ℂ)) =
    Finset.univ.val.map fun i : Fin N => -((w i : ℂ) + AutomorphicRepresentationsGL.rhoB N i) := by
  have hu : (Finset.univ : Finset (Fin N)).val = (Finset.univ : Finset (Fin N)).val.map Fin.rev := by
    conv_lhs => rw [← Finset.map_univ_equiv (Fin.revPerm (n := N))]
    rfl
  rw [Multiset.map_map]
  conv_lhs => rw [hu, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  have hi := i.isLt
  simp only [Function.comp_apply, Fin.rev_rev, AutomorphyLifting.E.hf, AutomorphicRepresentationsGL.rhoB, Fin.val_rev]
  push_cast [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : i.val + 1 ≤ N)]
  ring

theorem anti_uniq (N : ℕ) (w u : Fin N → ℤ) (hw : Antitone w) (hu : Antitone u)
    (h : (Finset.univ.val.map fun i : Fin N => -((w i : ℂ) + AutomorphicRepresentationsGL.rhoB N i)) =
      Finset.univ.val.map fun i : Fin N => -((u i : ℂ) + AutomorphicRepresentationsGL.rhoB N i)) : w = u := by
  let F : Fin N → ℤ := fun i => ((i.val : ℕ) : ℤ) - w i
  let G : Fin N → ℤ := fun i => ((i.val : ℕ) : ℤ) - u i
  have key : ∀ i k, -((w i : ℂ) + AutomorphicRepresentationsGL.rhoB N i) = -((u k : ℂ) + AutomorphicRepresentationsGL.rhoB N k) → F i = G k := by
    intro i k hik
    simp only [AutomorphicRepresentationsGL.rhoB] at hik
    have : ((F i : ℤ) : ℂ) = ((G k : ℤ) : ℂ) := by
      simp only [F, G]
      push_cast
      linear_combination hik
    exact_mod_cast this
  have sF : StrictMono F := by
    intro i k hik
    have h1 := hw hik.le
    have h2 : (i.val : ℕ) < k.val := hik
    simp only [F]
    omega
  have sG : StrictMono G := by
    intro i k hik
    have h1 := hu hik.le
    have h2 : (i.val : ℕ) < k.val := hik
    simp only [G]
    omega
  have hr : Set.range F = Set.range G := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      have hm : -((w i : ℂ) + AutomorphicRepresentationsGL.rhoB N i) ∈ Finset.univ.val.map fun i : Fin N => -((w i : ℂ) + AutomorphicRepresentationsGL.rhoB N i) :=
        Multiset.mem_map.2 ⟨i, Finset.mem_univ_val _, rfl⟩
      rw [h] at hm
      obtain ⟨k, _, hk⟩ := Multiset.mem_map.1 hm
      exact ⟨k, (key i k hk.symm).symm⟩
    · rintro ⟨k, rfl⟩
      have hm : -((u k : ℂ) + AutomorphicRepresentationsGL.rhoB N k) ∈ Finset.univ.val.map fun i : Fin N => -((u i : ℂ) + AutomorphicRepresentationsGL.rhoB N i) :=
        Multiset.mem_map.2 ⟨k, Finset.mem_univ_val _, rfl⟩
      rw [← h] at hm
      obtain ⟨i, _, hi⟩ := Multiset.mem_map.1 hm
      exact ⟨i, key i k hi⟩
  have hFG : F = G := (StrictMono.range_inj sF sG).1 hr
  funext i
  have := congr_fun hFG i
  simp only [F, G] at this
  omega

end AntitoneWeightUniqueness
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.WeightDictionary

noncomputable section
namespace ChangeOfWeight
namespace AntitoneWeightUniqueness

theorem gal_of {l : ℕ} [Fact l.Prime] (L : Fld) (j j₀ : Qb →+* Ql l) (h : ∀ x : L, j (x : Qb) = j₀ (x : Qb)) :
    ∃ g ∈ Gal L, j = j₀.comp (g : Qb →+* Qb) := by
  obtain ⟨g, hg⟩ := DeRhamReciprocity.F.ConjugateEmbedding.emb_conj j j₀
  refine ⟨g, ?_, hg⟩
  rw [CharactersWithLocalConditions.Gal, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  apply j₀.injective
  have h1 := h ⟨x, hx⟩
  rw [hg] at h1
  exact h1

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp)

theorem emb_of {ϖ : OE E} (hP : b.PatchedComplexLaws ϖ) (e : b.LM.Emb) :
    ∃ v δ, b.Pd.em v δ = e ∧ ∀ x : L, b.eb e x = δ (b.Gl.jj v (x : Qb)) := by
  let v := b.Cp.pv.symm (b.W.LA.pl (b.W.D.em e))
  have he : e ∈ {e' | b.W.LA.pl (b.W.D.em e') = b.Cp.pv v} := by
    simp only [Set.mem_ofPred_eq, v, Equiv.apply_symm_apply]
  obtain ⟨δ, _, hem⟩ := (b.Cp.em v).surjOn he
  clear_value v
  refine ⟨v, δ, hem, fun x => ?_⟩
  subst hem
  rw [hP.eb]
  exact b.Gl.val v δ x

theorem nu_of {ϖ : OE E} (hP : b.PatchedComplexLaws ϖ) (lam : Dom b) (ν : HodgeTateWeightFamily l) (hI : HodgeTateGaloisInvariant L ν) (hH : HasHodgeTateWeightsAt b lam ν)
    (j : Qb →+* Ql l) :
    ν j = Finset.univ.val.map fun i : Fin Rank.r =>
      lam.1 (b.eb.symm (j.comp (algebraMap L Qb))) i.rev + ((i.val : ℕ) : ℤ) := by
  generalize hE : b.eb.symm (j.comp (algebraMap L Qb)) = e
  have h1 : b.eb e = j.comp (algebraMap L Qb) := by rw [← hE, Equiv.apply_symm_apply]
  obtain ⟨v, δ, hem, hx⟩ := emb_of b hP e
  obtain ⟨g, hg, hj⟩ := gal_of L j ((δ : Ql l →+* Ql l).comp (b.Gl.jj v)) fun x => by
    show j x = δ (b.Gl.jj v x)
    rw [← hx x, h1]
    rfl
  have h2 : ν j = ν ((δ : Ql l →+* Ql l).comp (b.Gl.jj v)) := by
    conv_lhs => rw [hj]
    exact hI _ g hg
  rw [h2, ← hH v δ]
  refine Multiset.map_congr rfl fun i _ => ?_
  show lam.1 (b.Pd.em v δ) i.rev + _ = _
  rw [hem]

end
end AntitoneWeightUniqueness
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField
open IwahoriModel (Rank)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.WeightDictionary

noncomputable section
namespace ChangeOfWeight

theorem wtLinkHolds : ChangeOfWeight.T.WtLink := by
  unfold T.WtLink T.WeightMatchesHodgeTate
  intro _ l _ E L _ _ q D Q J S r Λp b ι ϖ lam ν wt hP hI hH hW π hπ j
  rw [AntitoneWeightUniqueness.nu_of b hP lam ν hI hH j, AntitoneWeightUniqueness.rev_map]
  have hτ : rsC L (ι.toRingHom.comp j) =
      (ι : Ql l →+* ℂ).comp (b.eb (b.eb.symm (j.comp (algebraMap L Qb)))) := by
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hτ, (hπ _).2]
  refine Multiset.map_congr rfl fun i _ => ?_
  rw [hW _ i]

theorem wtSeedHolds : ChangeOfWeight.T.WtSeed := by
  unfold T.WtSeed WeightDictionary.WtIs
  intro _ l _ E L _ _ q D Q J S r Λp b ι ϖ lam ν wt' π hP hH hπ hW e i
  obtain ⟨v, δ, hem, hx⟩ := AntitoneWeightUniqueness.emb_of b hP e
  have h1 : ((δ : Ql l →+* Ql l).comp (b.Gl.jj v)).comp (algebraMap L Qb) = b.eb e :=
    RingHom.ext fun x => (hx x).symm
  have hτ : rsC L (ι.toRingHom.comp ((δ : Ql l →+* Ql l).comp (b.Gl.jj v))) = (ι : Ql l →+* ℂ).comp (b.eb e) := by
    rw [← h1]
    rfl
  have key := hW π hπ ((δ : Ql l →+* Ql l).comp (b.Gl.jj v))
  rw [hτ, (hπ _).2, ← hH v δ] at key
  have h3 : Finset.univ.val.map (b.Pd.hw lam.1 v δ) =
      Finset.univ.val.map fun i : Fin Rank.r => lam.1 e i.rev + ((i.val : ℕ) : ℤ) :=
    Multiset.map_congr rfl fun i _ => by
      show lam.1 (b.Pd.em v δ) i.rev + _ = _
      rw [hem]
  rw [h3, AntitoneWeightUniqueness.rev_map] at key
  exact congr_fun (AntitoneWeightUniqueness.anti_uniq _ _ _ (hπ _).1 (lam.2 e) key) i

end ChangeOfWeight

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality IsLocalRing Filter
open ChangeOfWeight.PatchingLocalRings

noncomputable section
namespace ChangeOfWeight
namespace T
def FibreAtEtaZero : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} (q r : ℕ) [IsLocalRing (PS E (q + r + 1))]
  (sc : OE E) (a : Fin r → ℕ) {Δ : Type} [Monoid Δ] {d : ℕ} (V₂ : ProfiniteCoefficientModule (PS E (q + r + 1)) Δ)
  (eV : V₂.X ≃ₗ[PS E (q + r + 1)] (Fin d → PS E (q + r + 1) ⧸ patchingVariableIdeal q r sc a true)),
  FiniteDimensional ℚ_[l] E → ‖(sc : Ql l)‖ < 1 → (∀ i, V₂.F i = maximalIdeal (PS E (q + r + 1)) ^ i • ⊤) →
  ∃ (f : PS E (q + r + 1) →ₐ[OE E] OE E) (V₀ : ProfiniteCoefficientModule (PS E (q + r + 1)) Δ) (e₀ : V₀.X ≃+ (Fin d → OE E)),
    (∀ i, f (MvPowerSeries.X (iη q r i)) = 0) ∧ (∀ i, f (MvPowerSeries.X (iσ q r i)) = sc * (a i : OE E)) ∧
    f (MvPowerSeries.X (iy q r)) = 0 ∧ (∀ x v, e₀ (x • v) = f x • e₀ v) ∧
    (∀ i, V₀.F i = maximalIdeal (PS E (q + r + 1)) ^ i • ⊤) ∧
    Finite (PS E (q + r + 1) ⧸ maximalIdeal (PS E (q + r + 1))) ∧ Module.Finite (PS E (q + r + 1)) V₂.X ∧
    RingTheory.Sequence.IsWeaklyRegular V₂.X
      (List.ofFn fun i : Fin q => (MvPowerSeries.X (iη q r i) : PS E (q + r + 1))) ∧
    RedBy (Ideal.span (Set.range fun i : Fin q => (MvPowerSeries.X (iη q r i) : PS E (q + r + 1)))) V₂ V₀ ∧
    ∀ (δ : Δ) (M : Matrix (Fin d) (Fin d) (OE E)),
      (∀ x, eV (V₂.act δ x) = (M.map ((algebraMap (PS E (q + r + 1)) (PS E (q + r + 1) ⧸ patchingVariableIdeal q r sc a true)).comp
        (algebraMap (OE E) (PS E (q + r + 1))))).mulVec (eV x)) →
      ∀ y, e₀ (V₀.act δ y) = M.mulVec (e₀ y)
def OneHeckeClassKills : Prop := ∀ {A Γ 𝒢 Δ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [MulAction Γ Y]
  {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Unit) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
  (e : P.Δ ≃* Δ) (𝔇 : PatchedFunctor A Δ Unit U) (φ : ∀ n, MvPolynomial Unit (R n) ≃+* 𝔇.H n)
  (ε : ∀ n (a : FiniteCoefficientModule A Δ) j, (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j ≃+ (𝔇.D n a).X j)
  (M : ProfiniteCoefficientModule A Δ), IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε →
  (fun n => 𝔇.ut n () - 1) ∈ 𝔇.PatchedCohomologyAnnihilator₂ M ∧
    ∀ f : ∀ n, 𝔇.H n, (∀ᶠ n in (U : Filter ℕ), f n = 0) → f ∈ 𝔇.PatchedCohomologyAnnihilator₂ M
end T
end ChangeOfWeight
end
end
section

open Classicality Filter

noncomputable section
namespace ChangeOfWeight
namespace PatchedAnnihilatorMembership
section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : CategoryTheory.Functor (ModuleCat.{0} A) (Rep.{0} R Γ)) (M : FiniteCoefficientModule A P.Δ)

theorem rep_mem_K (a : σ) (ht : (P.t a : 𝒢) ∈ P.K) : ∀ x ∈ P.rep a, (x : 𝒢) ∈ P.K := fun x hx => by
  obtain ⟨k, hk, k', hk', e⟩ := P.dc a x hx
  rw [e]; exact mul_mem (mul_mem hk ht) hk'

theorem indU_eq_self_of_mem (a : σ) (ht : (P.t a : 𝒢) ∈ P.K) (f : IndS P F M) : indU P F M a f = f := by
  obtain ⟨x₀, ⟨hx₀, -⟩, hu⟩ := P.uniq a 1 (one_mem _)
  have hs : P.rep a = {x₀} := by
    ext x; constructor
    · intro hx
      refine Finset.mem_singleton.2 (hu x ⟨hx, ?_⟩)
      rw [one_mul]; exact mul_mem (inv_mem (rep_mem_K P a ht x hx)) ht
    · intro hx; rw [Finset.mem_singleton.1 hx]; exact hx₀
  have hk := rep_mem_K P a ht x₀ hx₀
  refine Subtype.ext (funext fun g => ?_)
  show ∑ x ∈ P.rep a, fm F (M.act x) (f.1 (g * x)) = f.1 g
  rw [hs, Finset.sum_singleton]
  exact f.2 _ hk g
end

section
variable {A Γ 𝒢 Δ Tp Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y]
  {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] {𝒳 : PrimeToPFunctor A Γ U R} {P : HeckeMonoidDatum Γ 𝒢 Tp} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y}
  {e : P.Δ ≃* Δ} {𝔇 : PatchedFunctor A Δ Tp U} {φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n}
  {ε : ∀ n (a : FiniteCoefficientModule A Δ) j, (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j ≃+ (𝔇.D n a).X j}

theorem ut_smul_eq_self_of_mem_K (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (t : Tp) (ht : (P.t t : 𝒢) ∈ P.K) (n : ℕ) (a : FiniteCoefficientModule A Δ)
    (j : ℕ) (v : (𝔇.D n a).X j) : 𝔇.ut n t • v = v := by
  obtain ⟨w, rfl⟩ := (ε n a j).surjective v
  rw [hP.ut, ← hP.lin]
  congr 1
  refine Subtype.ext (funext fun y => ?_)
  show (MvPolynomial.X t : MvPolynomial Tp (R n)) • (w.1 y) = w.1 y
  show indA P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a) (MvPolynomial.X t) (w.1 y) = w.1 y
  rw [indA_X]
  exact indU_eq_self_of_mem P _ _ t ht _

end

section
variable {A Γ 𝒢 Δ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [MulAction Γ Y]
  {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] {𝒳 : PrimeToPFunctor A Γ U R} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y}

theorem t_mem_of_unit {P : HeckeMonoidDatum Γ 𝒢 Unit} {e : P.Δ ≃* Δ} {𝔇 : PatchedFunctor A Δ Unit U} {φ : ∀ n, MvPolynomial Unit (R n) ≃+* 𝔇.H n}
    {ε : ∀ n (a : FiniteCoefficientModule A Δ) j, (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j ≃+ (𝔇.D n a).X j}
    (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) : (P.t () : 𝒢) ∈ P.K := by
  obtain ⟨k, hk, k', hk', h⟩ := (hP.cls 1 ()).1 (Subsingleton.elim _ _)
  have h1 : (P.t () : 𝒢) = k⁻¹ * (k * (P.t () : 𝒢) * k') * k'⁻¹ := by group
  rw [← h, OneMemClass.coe_one, mul_one] at h1
  rw [h1]; exact mul_mem (inv_mem hk) (inv_mem hk')
end
end PatchedAnnihilatorMembership

theorem oneHeckeClassKills_holds : T.OneHeckeClassKills := by
  intro A Γ 𝒢 Δ Y _ _ _ _ _ U R _ 𝒳 P 𝒜 ℬ e 𝔇 φ ε M hP
  have ht := PatchedAnnihilatorMembership.t_mem_of_unit hP
  refine ⟨PatchedAnnihilatorMembership.mem_patched_annihilator_of_eventually 𝔇 M _ (Filter.Eventually.of_forall fun n a j v => ?_),
    fun f hf => PatchedAnnihilatorMembership.mem_patched_annihilator_of_eventually 𝔇 M f ?_⟩
  · show (𝔇.ut n () - 1) • v = 0
    rw [sub_smul, one_smul, PatchedAnnihilatorMembership.ut_smul_eq_self_of_mem_K hP () ht n a j v, sub_self]
  · filter_upwards [hf] with n hn a j v
    rw [hn, zero_smul]
end ChangeOfWeight

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries ChangeOfWeight.PatchingLocalRings

noncomputable section
namespace ChangeOfWeight

theorem fibreAtEtaZero_holds : ChangeOfWeight.T.FibreAtEtaZero := by
  intro l _ E q r _ sc a Δ _ d V₂ eV fd hsc hF
  obtain ⟨f, g, hη, hσ, hy, hkf, hgs, hkg, hgX⟩ := BallPointValues.evals q r sc a fd hsc
  obtain ⟨e₀, hsm, hact⟩ := BallPointValues.e0_ex (patchingVariableIdeal q r sc a true) (BallPointValues.jEta E q r) (maximalIdeal _) f.toRingHom
    (algebraMap (OE E) (PS E (q + r + 1))) (fun o => f.commutes o) hkf V₂ hF eV
  refine ⟨f, BallPointValues.idealQuotientPMod V₂ (BallPointValues.jEta E q r) (maximalIdeal _) hF, e₀, hη, hσ, hy, hsm, fun i => rfl, ?_, ?_, ?_,
    BallPointValues.redBy_idealQuotientPMod _ _ _ _, ?_⟩
  · have h := PolarisedDeformation.ca2.fin_pow fd (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin (q + r + 1))) 1
    rw [pow_one] at h
    exact h
  · exact Module.Finite.equiv eV.symm
  · exact (eV.isWeaklyRegular_congr _).2 (BallPointValues.isWeaklyRegular_pi_quotient_X q r _ g hgs hkg hgX d)
  · intro δ M hM y
    refine hact δ M (fun x => ?_) y
    rw [hM x]
    rfl

end ChangeOfWeight

end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

noncomputable section
namespace ChangeOfWeight

set_option maxHeartbeats 1600000 in
theorem endOfB_of2 (h : ChangeOfWeight.T.EndAtB) : ChangeOfWeight.T.EndOfB := by
  intro L _ _ n₀ mC l _ ι E I Y s hY hS
  letI := I.rk
  have hb : I.PatchingBaseLaws Y.b := hY.std.ok
  have h1 := h I Y.b hb ((s (Fin.last _)).R.lam 1) ((s (Fin.last _)).R.av 1) (hS.rings.w₁)
  obtain ⟨ge, hge, hE⟩ := h1
  refine ⟨ge, ?_, hE⟩
  intro z hz hu
  have hg := ((hS.rings.ok (Fin.last _)).gen 1)
  have hf : (fun t => z (Y.b.𝒜.𝔇.utT l t)) = (s (Fin.last _)).R.uE 1 := funext hu
  exact hge z hz (hf ▸ hg)

end ChangeOfWeight
end
end
