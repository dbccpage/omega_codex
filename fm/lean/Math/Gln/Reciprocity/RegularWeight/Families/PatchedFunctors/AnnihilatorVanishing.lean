import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AbstractStep
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.Families.Patching.AnnihilatorPullback
section

noncomputable section
namespace EichlerShimuraIwahori
namespace PatchedUnitActsTrivially
open ChangeOfWeight Classicality

section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [One σ] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : CategoryTheory.Functor (ModuleCat.{0} A) (Rep.{0} R Γ)) (M : FiniteCoefficientModule A P.Δ)

theorem rep_one_mem (h1 : (P.t 1 : 𝒢) = 1) : ∀ x ∈ P.rep 1, (x : 𝒢) ∈ P.K := fun x hx => by
  obtain ⟨k, hk, k', hk', e⟩ := P.dc 1 x hx
  rw [e, h1, mul_one]; exact mul_mem hk hk'

theorem indU_one (h1 : (P.t 1 : 𝒢) = 1) (f : IndS P F M) : indU P F M 1 f = f := by
  obtain ⟨x₀, ⟨hx₀, -⟩, hu⟩ := P.uniq 1 1 (one_mem _)
  have hs : P.rep 1 = {x₀} := by
    ext x; constructor
    · intro hx
      refine Finset.mem_singleton.2 (hu x ⟨hx, ?_⟩)
      rw [one_mul, h1, mul_one]; exact inv_mem (rep_one_mem P h1 x hx)
    · intro hx; rw [Finset.mem_singleton.1 hx]; exact hx₀
  have hk := rep_one_mem P h1 x₀ hx₀
  refine Subtype.ext (funext fun g => ?_)
  show ∑ x ∈ P.rep 1, fm F (M.act x) (f.1 (g * x)) = f.1 g
  rw [hs, Finset.sum_singleton]
  exact f.2 _ hk g
end

section
variable {A Γ 𝒢 Δ Tp Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y]
  {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] {𝒳 : PrimeToPFunctor A Γ U R} {P : HeckeMonoidDatum Γ 𝒢 Tp} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y}
  {e : P.Δ ≃* Δ} {𝔇 : PatchedFunctor A Δ Tp U} {φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n}
  {ε : ∀ n (a : FiniteCoefficientModule A Δ) j, (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j ≃+ (𝔇.D n a).X j}

theorem heckeOperator_one_smul (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (h1 : (P.t 1 : 𝒢) = 1) (n : ℕ) (a : FiniteCoefficientModule A Δ) (j : ℕ)
    (v : (𝔇.D n a).X j) : 𝔇.ut n 1 • v = v := by
  obtain ⟨w, rfl⟩ := (ε n a j).surjective v
  rw [hP.ut, ← hP.lin]
  congr 1
  refine Subtype.ext (funext fun y => ?_)
  show (MvPolynomial.X 1 : MvPolynomial Tp (R n)) • (w.1 y) = w.1 y
  show indA P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a) (MvPolynomial.X 1) (w.1 y) = w.1 y
  rw [indA_X]
  exact indU_one P _ _ h1 _
end

section
variable {T : Type} [CommRing T] {Ob : Type 1}

theorem lgP_eq_zero_of_smul_eq_zero₂ (ξ : Ideal T) [ξ.IsPrime] (M : Type) [AddCommGroup M] [Module T M] (f : T) (hf : f ∉ ξ)
    (hk : ∀ v : M, f • v = 0) : lgP ξ M = 0 := by
  unfold lgP
  have : Subsingleton (LocalizedModule ξ.primeCompl M) := by
    refine ⟨fun x y => ?_⟩
    induction x using LocalizedModule.induction_on with
    | h m s =>
      induction y using LocalizedModule.induction_on with
      | h m' s' =>
        rw [LocalizedModule.mk_eq]
        refine ⟨⟨f, hf⟩, ?_⟩
        simp only [Submonoid.smul_def]
        rw [smul_comm f (s' : T) m, hk, smul_comm f (s : T) m', hk, smul_zero, smul_zero]
  exact Module.length_eq_zero

theorem mem_of_good (𝒦 : DeltaFunctor T Ob) (V : Ob) (I : Ideal T) (δ : ℕ) (hG : Good 𝒦 V I δ) (f : T)
    (hf : ∀ j (v : 𝒦.K j V), f • v = 0) : f ∈ I := by
  obtain ⟨ξ, hξ, hle, -, -, hchi⟩ := hG
  refine hle (by_contra fun hn => hchi ?_)
  unfold DeltaFunctor.chi alternatingLength
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [lgP_eq_zero_of_smul_eq_zero₂ ξ _ f hn (hf k)]; simp
end

end PatchedUnitActsTrivially
end EichlerShimuraIwahori
end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace ValuesFromLevels
open ChangeOfWeight

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U) (l : ℕ) [Fact l.Prime] (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule A Δ)) (V : ProfiniteCoefficientModule A Δ) {S : Type} [CommRing S]
  (z : 𝔇.Tr l →+* S) (δ : ℕ)

theorem val_of_levels (hAK : ChangeOfWeight.T.AnchoredAnnihilation) (hK : IsAnchoredToPlainComplexes 𝔇 l 𝒦) (hG : Good 𝒦 V (RingHom.ker z) δ)
    (f : ∀ n, 𝔇.H n) (hf : ∀ n (a : FiniteCoefficientModule A Δ) j (v : (𝔇.D n a).X j), f n • v = 0) :
    z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) f) = 0 := by
  have h := (hAK A Δ Tp U 𝔇 l (Fact.out) 1 0 𝒦 (Or.inr hK)).1 V f fun W => Filter.Eventually.of_forall
    fun n j v => hf n _ j v
  exact PatchedUnitActsTrivially.mem_of_good 𝒦 V _ δ hG _ h

theorem val_mul (hAK : ChangeOfWeight.T.AnchoredAnnihilation) (hK : IsAnchoredToPlainComplexes 𝔇 l 𝒦) (hG : Good 𝒦 V (RingHom.ker z) δ) (t t' t'' : Tp)
    (h : ∀ n (a : FiniteCoefficientModule A Δ) j (v : (𝔇.D n a).X j), 𝔇.ut n t'' • v = (𝔇.ut n t * 𝔇.ut n t') • v) :
    z (𝔇.utT l t'') = z (𝔇.utT l t) * z (𝔇.utT l t') := by
  have := val_of_levels 𝔇 l 𝒦 V z δ hAK hK hG (fun n => 𝔇.ut n t'' - 𝔇.ut n t * 𝔇.ut n t')
    fun n a j v => by rw [sub_smul, h, sub_self]
  rw [← sub_eq_zero, ← map_mul, ← map_sub]
  convert this using 2
  simp only [PatchedFunctor.utT, ← map_mul, ← map_sub]; rfl

theorem val_one (hAK : ChangeOfWeight.T.AnchoredAnnihilation) (hK : IsAnchoredToPlainComplexes 𝔇 l 𝒦) (hG : Good 𝒦 V (RingHom.ker z) δ)
    (h : ∀ n (a : FiniteCoefficientModule A Δ) j (v : (𝔇.D n a).X j), 𝔇.ut n 1 • v = v) : z (𝔇.utT l 1) = 1 := by
  have := val_of_levels 𝔇 l 𝒦 V z δ hAK hK hG (fun n => 𝔇.ut n 1 - 1)
    fun n a j v => by rw [sub_smul, h, one_smul, sub_self]
  rw [← sub_eq_zero, ← map_one z, ← map_sub]
  convert this using 2
  simp only [PatchedFunctor.utT, ← map_one (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l)), ← map_sub]; rfl
theorem utT_one_smul (hAK : ChangeOfWeight.T.AnchoredAnnihilation) (hK : IsAnchoredToPlainComplexes 𝔇 l 𝒦) (M : ProfiniteCoefficientModule A Δ)
    (h : ∀ n (a : FiniteCoefficientModule A Δ) j (v : (𝔇.D n a).X j), 𝔇.ut n 1 • v = v) (j : ℕ) (v : 𝒦.K j M) :
    𝔇.utT l 1 • v = v := by
  have := (hAK A Δ Tp U 𝔇 l (Fact.out) 1 0 𝒦 (Or.inr hK)).1 M (fun n => 𝔇.ut n 1 - 1)
    (fun W => Filter.Eventually.of_forall fun n j v => by rw [sub_smul, h, one_smul, sub_self]) j v
  have e : (fun n => 𝔇.ut n 1 - 1 : ∀ n, 𝔇.H n) = (fun n => 𝔇.ut n 1) - 1 := rfl
  rw [e, map_sub, map_one, sub_smul, one_smul, sub_eq_zero] at this
  exact this
end

end ValuesFromLevels
end EichlerShimuraIwahori
end
end
section

noncomputable section
namespace EichlerShimuraIwahori
namespace NonvanishingValueProduct
open ChangeOfWeight

section
variable {T : Type} [CommRing T] {Ob : Type 1}

theorem mem_of_sup (𝒦 : DeltaFunctor T Ob) (V : Ob) (P : Ideal T) [P.IsPrime] (hS : 𝒦.Sup P V) (f : T)
    (hf : ∀ j (v : 𝒦.K j V), f • v = 0) : f ∈ P := by
  by_contra hn
  obtain ⟨j, hj⟩ := hS
  exact hj (PatchedUnitActsTrivially.lgP_eq_zero_of_smul_eq_zero₂ P _ f hn (hf j))

theorem val_ne_zero (𝒦 : DeltaFunctor T Ob) (V : Ob) {S : Type} [CommRing S] [Nontrivial S] (z : T →+* S)
    [(RingHom.ker z).IsPrime] (hS : 𝒦.Sup (RingHom.ker z) V) (u y : T)
    (hy : ∀ j (v : 𝒦.K j V), (u * y) • v = v) : z u ≠ 0 := by
  have h := mem_of_sup 𝒦 V _ hS (u * y - 1) fun j v => by rw [sub_smul, hy, one_smul, sub_self]
  rw [RingHom.mem_ker, map_sub, map_one, map_mul, sub_eq_zero] at h
  intro h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h
end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U) (l : ℕ) [Fact l.Prime] (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule A Δ)) (V : ProfiniteCoefficientModule A Δ) {S : Type} [CommRing S]
  (z : 𝔇.Tr l →+* S) [(RingHom.ker z).IsPrime]

theorem val_of_levels (hAK : ChangeOfWeight.T.AnchoredAnnihilation) (hK : IsAnchoredToPlainComplexes 𝔇 l 𝒦) (hS : 𝒦.Sup (RingHom.ker z) V)
    (f : ∀ n, 𝔇.H n) (hf : ∀ n (a : FiniteCoefficientModule A Δ) j (v : (𝔇.D n a).X j), f n • v = 0) :
    z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) f) = 0 := by
  have h := (hAK A Δ Tp U 𝔇 l (Fact.out) 1 0 𝒦 (Or.inr hK)).1 V f fun W => Filter.Eventually.of_forall
    fun n j v => hf n _ j v
  exact mem_of_sup 𝒦 V _ hS _ h

theorem val_eq_one (hAK : ChangeOfWeight.T.AnchoredAnnihilation) (hK : IsAnchoredToPlainComplexes 𝔇 l 𝒦) (hS : 𝒦.Sup (RingHom.ker z) V) (t : Tp)
    (h : ∀ n (a : FiniteCoefficientModule A Δ) j (v : (𝔇.D n a).X j), 𝔇.ut n t • v = v) : z (𝔇.utT l t) = 1 := by
  have := val_of_levels 𝔇 l 𝒦 V z hAK hK hS (fun n => 𝔇.ut n t - 1)
    fun n a j v => by rw [sub_smul, h, one_smul, sub_self]
  rw [← sub_eq_zero, ← map_one z, ← map_sub]
  convert this using 2
  simp only [PatchedFunctor.utT, ← map_one (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l)), ← map_sub]; rfl

theorem smul_of_levels (hAK : ChangeOfWeight.T.AnchoredAnnihilation) (hK : IsAnchoredToPlainComplexes 𝔇 l 𝒦) (M : ProfiniteCoefficientModule A Δ) (t t' t'' : Tp)
    (h : ∀ n (a : FiniteCoefficientModule A Δ) j (v : (𝔇.D n a).X j), 𝔇.ut n t • v = (𝔇.ut n t' * 𝔇.ut n t'') • v) (j : ℕ)
    (v : 𝒦.K j M) : (𝔇.utT l t - 𝔇.utT l t' * 𝔇.utT l t'') • v = 0 := by
  have := (hAK A Δ Tp U 𝔇 l (Fact.out) 1 0 𝒦 (Or.inr hK)).1 M (fun n => 𝔇.ut n t - 𝔇.ut n t' * 𝔇.ut n t'')
    (fun W => Filter.Eventually.of_forall fun n j v => by rw [sub_smul, h, sub_self]) j v
  convert this using 2
  simp only [PatchedFunctor.utT, ← map_mul, ← map_sub]; rfl

theorem val_prod (hAK : ChangeOfWeight.T.AnchoredAnnihilation) (hK : IsAnchoredToPlainComplexes 𝔇 l 𝒦) (hS : 𝒦.Sup (RingHom.ker z) V) {ι κ : Type}
    [Fintype ι] [Fintype κ] (t : Tp) (u : ι → κ → Tp) (ex : ι → κ → ℕ)
    (h : ∀ n (a : FiniteCoefficientModule A Δ) j (v : (𝔇.D n a).X j), 𝔇.ut n t • v = (∏ i, ∏ k, 𝔇.ut n (u i k) ^ ex i k) • v) :
    z (𝔇.utT l t) = ∏ i, ∏ k, z (𝔇.utT l (u i k)) ^ ex i k := by
  have := val_of_levels 𝔇 l 𝒦 V z hAK hK hS (fun n => 𝔇.ut n t - ∏ i, ∏ k, 𝔇.ut n (u i k) ^ ex i k)
    fun n a j v => by rw [sub_smul, h, sub_self]
  have e2 : (fun n => 𝔇.ut n t - ∏ i, ∏ k, 𝔇.ut n (u i k) ^ ex i k) =
      (fun n => 𝔇.ut n t) - ∏ i, ∏ k, (fun n => 𝔇.ut n (u i k)) ^ ex i k := by
    funext n
    simp only [Pi.sub_apply, Finset.prod_apply, Pi.pow_apply]
  rw [e2, map_sub, map_sub, sub_eq_zero] at this
  simp only [map_prod, map_pow] at this
  exact this

theorem dec_lift (hAK : ChangeOfWeight.T.AnchoredAnnihilation) (hK : IsAnchoredToPlainComplexes 𝔇 l 𝒦) (M : ProfiniteCoefficientModule A Δ) {m : ℕ} (expT : (Fin m → ℕ) → Tp)
    (Q : Tp → Prop) (hdec : ∀ t, ∃ e, Antitone e ∧ ∃ t', (∀ n (a : FiniteCoefficientModule A Δ) j (x : (𝔇.D n a).X j),
      𝔇.ut n t • x = (𝔇.ut n (expT e) * 𝔇.ut n t') • x) ∧ Q t') :
    ∀ t, ∃ e, Antitone e ∧ ∃ t', (∀ j (x : 𝒦.K j M), (𝔇.utT l t - 𝔇.utT l (expT e) * 𝔇.utT l t') • x = 0) ∧
      Q t' := by
  intro t
  obtain ⟨e, ha, t', hlev, hQ⟩ := hdec t
  exact ⟨e, ha, t', smul_of_levels 𝔇 l 𝒦 hAK hK M t (expT e) t' hlev, hQ⟩
end

end NonvanishingValueProduct
end EichlerShimuraIwahori
end
end
section

open Classicality ChangeOfWeight ChangeOfWeight.PatchedChainMapClasses Filter

noncomputable section
namespace ReciprocityAssembly
namespace AnnihilatorPullback

section
variable {A : Type} [CommRing A] {Δ Δ' : Type} [Monoid Δ] [Monoid Δ'] {Tp Tp' : Type} [One Tp] [One Tp']
  {U : Ultrafilter ℕ}

theorem mem_annP_of_retraction (𝔇 : PatchedFunctor A Δ Tp U) (𝔇' : PatchedFunctor A Δ' Tp' U) (M : ProfiniteCoefficientModule A Δ) (M' : ProfiniteCoefficientModule A Δ')
    (F : ∀ n k, TowerKillingTransfer.AdditiveChainMap (𝔇.D n (M.q k)) (𝔇'.D n (M'.q k)))
    (G : ∀ n k, TowerKillingTransfer.AdditiveChainMap (𝔇'.D n (M'.q k)) (𝔇.D n (M.q k))) (b : ∀ n, 𝔇.H n) (b' : ∀ n, 𝔇'.H n)
    (hnat : ∀ n k j v,
      (F n k).f j ((𝔇.map n (M.tr k)).f j v) = (𝔇'.map n (M'.tr k)).f j ((F n (k + 1)).f j v))
    (hGF : ∀ n k j v, (G n k).f j ((F n k).f j v) = v)
    (hG : ∀ n k j v, (G n k).f j (b' n • v) = b n • (G n k).f j v)
    (hb : b' ∈ 𝔇'.PatchedCohomologyAnnihilator₂ M') : b ∈ 𝔇.PatchedCohomologyAnnihilator₂ M := by
  unfold PatchedFunctor.PatchedCohomologyAnnihilator₂ at hb ⊢
  rw [Submodule.mem_iInf] at hb ⊢
  intro j
  have hb' := hb j
  rw [Submodule.mem_annihilator] at hb' ⊢
  intro x hx
  choose z hz hxz using fun k => ultraproduct_exists_cocycle_rep 𝔇 M j k (x k)
  let y : ∀ k, UPr U 𝔇'.H fun n => (𝔇'.D n (M'.q k)).H j := fun k =>
    Submodule.Quotient.mk (fun n => hcl _ j ((F n k).f j (z k n)) (additiveChainMap_mem_ker _ j _ (hz k n)))
  have hy : y ∈ 𝔇'.PatchedCohomologyLimit M' j := by
    intro k
    have h1 : _ = _ := hx k
    rw [hxz, hxz, upMap_mk, ultraproduct_mk_eq_iff] at h1
    show upMap _ _ (Submodule.Quotient.mk _) = Submodule.Quotient.mk _
    rw [upMap_mk, ultraproduct_mk_eq_iff]
    filter_upwards [h1] with n hn
    rw [homologyMap_class₂, cohomologyClass_sub, cohomologyClass_eq_zero_iff] at hn ⊢
    rw [← hnat, ← map_sub]
    exact addChainMap_mem_boundaries _ j _ hn
  have hby := hb' y hy
  funext k
  have h2 := congrFun hby k
  rw [Pi.smul_apply, ← Submodule.Quotient.mk_smul, Pi.zero_apply, ultraproduct_mk_eq_zero_iff] at h2
  rw [Pi.smul_apply, hxz, ← Submodule.Quotient.mk_smul, Pi.zero_apply, ultraproduct_mk_eq_zero_iff]
  filter_upwards [h2] with n hn
  rw [Pi.smul_apply', smul_cohomologyClass, cohomologyClass_eq_zero_iff] at hn ⊢
  have := addChainMap_mem_boundaries (G n k) j _ hn
  rwa [hG, hGF] at this

def filtrationOpenSubmodule₂ (M : ProfiniteCoefficientModule A Δ) (i : ℕ) : Pk.OpenStableSubmodule M := ⟨M.F i, ⟨i, le_rfl⟩, fun δ v hv => M.stab i δ v hv⟩

theorem smul_eq_zero_of_mem_annP (𝔇 : PatchedFunctor A Δ Tp U) (M : ProfiniteCoefficientModule A Δ) (b : ∀ n, 𝔇.H n) (hb : b ∈ 𝔇.PatchedCohomologyAnnihilator₂ M) (j : ℕ)
    (x : Pk.PlainCohomologyLimit 𝔇 M j) : b • x = 0 := by
  have hx : (fun k => x.1 (filtrationOpenSubmodule₂ M k) : ∀ k, UPr U 𝔇.H fun n => (𝔇.D n (M.q k)).H j) ∈ 𝔇.PatchedCohomologyLimit M j :=
    fun k => x.2 (filtrationOpenSubmodule₂ M (k + 1)) (filtrationOpenSubmodule₂ M k) (M.anti (Nat.le_succ k))
  have h0 := Submodule.mem_annihilator.1 ((Submodule.mem_iInf _).1 hb j) _ hx
  refine Subtype.ext (funext fun W => ?_)
  obtain ⟨i, hi⟩ := W.2.1
  show b • x.1 W = 0
  rw [← x.2 (filtrationOpenSubmodule₂ M i) W hi, ← map_smul]
  have : b • x.1 (filtrationOpenSubmodule₂ M i) = 0 := congrFun h0 i
  rw [this, map_zero]
end

end AnnihilatorPullback
end ReciprocityAssembly
end
end
section

open ChangeOfWeight Classicality CategoryTheory MvPolynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace ReciprocityAssembly
namespace InducedTwistFunctor

section
variable {A R Γ 𝒢 σ σ' : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢]
  (P : HeckeMonoidDatum Γ 𝒢 σ) (P' : HeckeMonoidDatum Γ 𝒢 σ') (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ)
  (hK : ∀ k, k ∈ P'.K → k ∈ P.K) (M : FiniteCoefficientModule A P.Δ) (M' : FiniteCoefficientModule A P'.Δ) (θ : M.X →ₗ[A] M'.X)
  (hθ : ∀ k (hk : k ∈ P'.K), θ ∘ₗ M.act ⟨k, P.le k (hK k hk)⟩ = M'.act ⟨k, P'.le k hk⟩ ∘ₗ θ)

theorem fm_linearMap_id_apply {X : Type} [AddCommGroup X] [Module A X] (v) : fm F (LinearMap.id : X →ₗ[A] X) v = v := by
  unfold fm; rw [ModuleCat.ofHom_id, CategoryTheory.Functor.map_id]; rfl

def inducedPointwiseMap₂ : IndS P F M →+ IndS P' F M' where
  toFun f := ⟨fun g => fm F θ (f.1 g), fun k hk g => by
    beta_reduce
    rw [functorMap_comp₂, ← hθ k hk, ← functorMap_comp₂, f.2 k (hK k hk) g]⟩
  map_zero' := Subtype.ext (funext fun g => map_zero (fm F θ))
  map_add' f f' := Subtype.ext (funext fun g => map_add (fm F θ) _ _)

theorem inducedPointwiseMap_apply (f : IndS P F M) (g : 𝒢) : (inducedPointwiseMap₂ P P' F hK M M' θ hθ f).1 g = fm F θ (f.1 g) := rfl

theorem inducedPointwiseMap_indG₂ (hι : P.ι = P'.ι) (γ : Γ) (f : IndS P F M) :
    inducedPointwiseMap₂ P P' F hK M M' θ hθ (inducedLeftTranslation P F M γ f) = inducedLeftTranslation P' F M' γ (inducedPointwiseMap₂ P P' F hK M M' θ hθ f) :=
  Subtype.ext (funext fun g => by
    show fm F θ ((F.obj (ModuleCat.of A M.X)).ρ γ (f.1 (P.ι γ⁻¹ * g))) =
      (F.obj (ModuleCat.of A M'.X)).ρ γ (fm F θ (f.1 (P'.ι γ⁻¹ * g)))
    rw [functorMap_rho, hι])

theorem inducedPointwiseMap_indA_C (r : R) (f : IndS P F M) :
    inducedPointwiseMap₂ P P' F hK M M' θ hθ (indA P F M (C r) f) = indA P' F M' (C r) (inducedPointwiseMap₂ P P' F hK M M' θ hθ f) := by
  rw [← algebraMap_eq, ← algebraMap_eq, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
    Module.algebraMap_end_apply]
  exact Subtype.ext (funext fun g => (fm F θ).map_smul r (f.1 g))
end

end InducedTwistFunctor
end ReciprocityAssembly
end
end
section

open ChangeOfWeight Classicality CategoryTheory MvPolynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace ReciprocityAssembly
namespace CycleIntertwiner
open InducedTwistFunctor

section
variable {A Γ 𝒢 Δ Δ' Tp Tp' Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [Monoid Δ'] [One Tp] [One Tp']
  [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (P' : HeckeMonoidDatum Γ 𝒢 Tp') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ) (e' : P'.Δ ≃* Δ')
  (hι : P.ι = P'.ι) (hK : ∀ k, k ∈ P'.K → k ∈ P.K)

abbrev IntertwinesLevelActions (a : FiniteCoefficientModule A Δ) (a' : FiniteCoefficientModule A Δ') (θ : a.X →ₗ[A] a'.X) : Prop :=
  ∀ k (hk : k ∈ P'.K), θ ∘ₗ a.act (e ⟨k, P.le k (hK k hk)⟩) = a'.act (e' ⟨k, P'.le k hk⟩) ∘ₗ θ

def cyI (n : ℕ) (a : FiniteCoefficientModule A Δ) (a' : FiniteCoefficientModule A Δ') (θ : a.X →ₗ[A] a'.X) (hθ : IntertwinesLevelActions P P' e e' hK a a' θ) (j : ℕ) :
    (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j →+
      (cyC 𝒜 ℬ (indRep P' (𝒳.F n) (restrictFiniteModule₂ e'.toMonoidHom a'))).X j :=
  InducedCochainScalarMaps.cochP 𝒜.fr ℬ.fr (inducedPointwiseMap₂ P P' (𝒳.F n) hK (restrictFiniteModule₂ e.toMonoidHom a) (restrictFiniteModule₂ e'.toMonoidHom a') θ hθ)
    (fun γ v => inducedPointwiseMap_indG₂ P P' (𝒳.F n) hK (restrictFiniteModule₂ e.toMonoidHom a) (restrictFiniteModule₂ e'.toMonoidHom a') θ hθ hι γ v) j

theorem cyI_comm_d (n : ℕ) (a : FiniteCoefficientModule A Δ) (a' : FiniteCoefficientModule A Δ') (θ : a.X →ₗ[A] a'.X) (hθ : IntertwinesLevelActions P P' e e' hK a a' θ) (j : ℕ) v :
    cyI 𝒳 P P' 𝒜 ℬ e e' hι hK n a a' θ hθ (j + 1) ((cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).d j v) =
      (cyC 𝒜 ℬ (indRep P' (𝒳.F n) (restrictFiniteModule₂ e'.toMonoidHom a'))).d j (cyI 𝒳 P P' 𝒜 ℬ e e' hι hK n a a' θ hθ j v) :=
  InducedCochainScalarMaps.cochainPostcomp_comm_d _ _ _ _ j v

theorem cyI_C_smul (n : ℕ) (a : FiniteCoefficientModule A Δ) (a' : FiniteCoefficientModule A Δ') (θ : a.X →ₗ[A] a'.X) (hθ : IntertwinesLevelActions P P' e e' hK a a' θ) (j : ℕ)
    (r : R n) v :
    cyI 𝒳 P P' 𝒜 ℬ e e' hι hK n a a' θ hθ j ((C r : MvPolynomial Tp (R n)) • v) =
      (C r : MvPolynomial Tp' (R n)) • cyI 𝒳 P P' 𝒜 ℬ e e' hι hK n a a' θ hθ j v :=
  InducedCochainScalarMaps.cochainPostcomp_smul _ _ _ _ j _ _ (fun w => inducedPointwiseMap_indA_C P P' (𝒳.F n) hK (restrictFiniteModule₂ e.toMonoidHom a) (restrictFiniteModule₂ e'.toMonoidHom a') θ hθ r w) v

theorem cyI_naturality (n : ℕ) {a b : FiniteCoefficientModule A Δ} {a' b' : FiniteCoefficientModule A Δ'} (θa : a.X →ₗ[A] a'.X) (hθa : IntertwinesLevelActions P P' e e' hK a a' θa)
    (θb : b.X →ₗ[A] b'.X) (hθb : IntertwinesLevelActions P P' e e' hK b b' θb) (f : FiniteCoefficientModule.Hom a b) (f' : FiniteCoefficientModule.Hom a' b')
    (hsq : θb ∘ₗ f.1 = f'.1 ∘ₗ θa) (j : ℕ) v :
    cyI 𝒳 P P' 𝒜 ℬ e e' hι hK n b b' θb hθb j ((coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) (M := restrictFiniteModule₂ e.toMonoidHom a)
      (M' := restrictFiniteModule₂ e.toMonoidHom b) ⟨f.1, fun δ w => f.2 _ w⟩)).f j v) =
    (coefficientChangeMap 𝒜 ℬ (indMap P' (𝒳.F n) (M := restrictFiniteModule₂ e'.toMonoidHom a')
      (M' := restrictFiniteModule₂ e'.toMonoidHom b') ⟨f'.1, fun δ w => f'.2 _ w⟩)).f j
        (cyI 𝒳 P P' 𝒜 ℬ e e' hι hK n a a' θa hθa j v) := by
  refine Subtype.ext (funext fun y => ?_)
  simp only [cyI, coefficientChangeMap, cyM]
  erw [InducedCochainScalarMaps.cochainPostcomp_apply, IntegralDuality.Mor.pull_val, IntegralDuality.Mor.pull_val, InducedCochainScalarMaps.cochainPostcomp_apply]
  split_ifs
  · refine Subtype.ext (funext fun g => ?_)
    show fm (𝒳.F n) θb (fm (𝒳.F n) f.1 _) = fm (𝒳.F n) f'.1 (fm (𝒳.F n) θa _)
    refine (functorMap_comp₂ (𝒳.F n) (f.1 : a.X →ₗ[A] b.X) θb _).trans ?_
    rw [hsq]
    exact (functorMap_comp₂ (𝒳.F n) θa (f'.1 : a'.X →ₗ[A] b'.X) _).symm
  · exact map_zero _

theorem cyI_left_inverse (n : ℕ) (a : FiniteCoefficientModule A Δ) (a' : FiniteCoefficientModule A Δ') (θ : a.X →ₗ[A] a'.X) (hθ : IntertwinesLevelActions P P' e e' hK a a' θ)
    (hK' : ∀ k, k ∈ P.K → k ∈ P'.K) (θ' : a'.X →ₗ[A] a.X) (hθ' : IntertwinesLevelActions P' P e' e hK' a' a θ')
    (hinv : θ' ∘ₗ θ = LinearMap.id) (hι' : P'.ι = P.ι) (j : ℕ) v :
    cyI 𝒳 P' P 𝒜 ℬ e' e hι' hK' n a' a θ' hθ' j (cyI 𝒳 P P' 𝒜 ℬ e e' hι hK n a a' θ hθ j v) = v :=
  Subtype.ext (funext fun y => Subtype.ext (funext fun g => by
    show fm (𝒳.F n) θ' (fm (𝒳.F n) θ _) = _
    refine (functorMap_comp₂ (𝒳.F n) θ θ' _).trans ?_
    rw [hinv]
    exact fm_linearMap_id_apply (𝒳.F n) _))
end

end CycleIntertwiner
end ReciprocityAssembly
end
end
section

open ChangeOfWeight Classicality CategoryTheory MvPolynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace ReciprocityAssembly
namespace ChainIntertwiner
open InducedTwistFunctor CycleIntertwiner

section
variable {A Γ 𝒢 Δ Δ' Tp Tp' Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [Monoid Δ'] [One Tp] [One Tp']
  [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (P' : HeckeMonoidDatum Γ 𝒢 Tp') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ) (e' : P'.Δ ≃* Δ')
  (hι : P.ι = P'.ι) (hK : ∀ k, k ∈ P'.K → k ∈ P.K)
  (𝔇 : PatchedFunctor A Δ Tp U) (𝔇' : PatchedFunctor A Δ' Tp' U)
  (ε : ∀ n (a : FiniteCoefficientModule A Δ) j, (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j ≃+ (𝔇.D n a).X j)
  (ε' : ∀ n (a : FiniteCoefficientModule A Δ') j, (cyC 𝒜 ℬ (indRep P' (𝒳.F n) (restrictFiniteModule₂ e'.toMonoidHom a))).X j ≃+ (𝔇'.D n a).X j)
  (hd : ∀ n a j v, ε n a (j + 1) ((cyC 𝒜 ℬ _).d j v) = (𝔇.D n a).d j (ε n a j v))
  (hd' : ∀ n a j v, ε' n a (j + 1) ((cyC 𝒜 ℬ _).d j v) = (𝔇'.D n a).d j (ε' n a j v))

def chI (n : ℕ) (a : FiniteCoefficientModule A Δ) (a' : FiniteCoefficientModule A Δ') (θ : a.X →ₗ[A] a'.X) (hθ : IntertwinesLevelActions P P' e e' hK a a' θ) :
    TowerKillingTransfer.AdditiveChainMap (𝔇.D n a) (𝔇'.D n a') where
  f j := ((ε' n a' j).toAddMonoidHom.comp (cyI 𝒳 P P' 𝒜 ℬ e e' hι hK n a a' θ hθ j)).comp
    (ε n a j).symm.toAddMonoidHom
  comm j v := by
    obtain ⟨w, rfl⟩ := (ε n a j).surjective v
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    rw [← hd, AddEquiv.symm_apply_apply, cyI_comm_d, hd']

theorem chI_f_apply (n : ℕ) (a : FiniteCoefficientModule A Δ) (a' : FiniteCoefficientModule A Δ') (θ : a.X →ₗ[A] a'.X) (hθ : IntertwinesLevelActions P P' e e' hK a a' θ) (j : ℕ) v :
    (chI 𝒳 P P' 𝒜 ℬ e e' hι hK 𝔇 𝔇' ε ε' hd hd' n a a' θ hθ).f j v =
      ε' n a' j (cyI 𝒳 P P' 𝒜 ℬ e e' hι hK n a a' θ hθ j ((ε n a j).symm v)) := rfl
end

end ChainIntertwiner
end ReciprocityAssembly
end
end
section

open ChangeOfWeight Classicality CategoryTheory MvPolynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace ReciprocityAssembly
namespace IwahoriAnnihilator
open InducedTwistFunctor CycleIntertwiner ChainIntertwiner

section
variable {A Γ 𝒢 Δ Δ' Tp Tp' Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [Monoid Δ'] [One Tp] [One Tp']
  [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]

theorem mem_annP_iwahori_of_mem_annP (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (P' : HeckeMonoidDatum Γ 𝒢 Tp') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ)
    (e' : P'.Δ ≃* Δ') (hι : P.ι = P'.ι) (hK : ∀ k, k ∈ P'.K → k ∈ P.K) (hK' : ∀ k, k ∈ P.K → k ∈ P'.K)
    (𝔇 : PatchedFunctor A Δ Tp U) (𝔇' : PatchedFunctor A Δ' Tp' U) (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n)
    (φ' : ∀ n, MvPolynomial Tp' (R n) ≃+* 𝔇'.H n)
    (ε : ∀ n (a : FiniteCoefficientModule A Δ) j, (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j ≃+ (𝔇.D n a).X j)
    (ε' : ∀ n (a : FiniteCoefficientModule A Δ') j, (cyC 𝒜 ℬ (indRep P' (𝒳.F n) (restrictFiniteModule₂ e'.toMonoidHom a))).X j ≃+ (𝔇'.D n a).X j)
    (h : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (h' : IsPatchedFunctor 𝒳 P' 𝒜 ℬ e' 𝔇' φ' ε')
    (M : ProfiniteCoefficientModule A Δ) (M' : ProfiniteCoefficientModule A Δ') (θ : M.X ≃ₗ[A] M'.X) (hF : ∀ i x, θ x ∈ M'.F i ↔ x ∈ M.F i)
    (hact : ∀ k (hk : k ∈ P'.K) x, θ (M.act (e ⟨k, P.le k (hK k hk)⟩) x) = M'.act (e' ⟨k, P'.le k hk⟩) (θ x))
    (r : ∀ n, R n) (hr : (fun n => φ' n (C (r n))) ∈ 𝔇'.PatchedCohomologyAnnihilator₂ M') : (fun n => φ n (C (r n))) ∈ 𝔇.PatchedCohomologyAnnihilator₂ M := by
  let θq : ∀ k, (M.q k).X →ₗ[A] (M'.q k).X := fun k =>
    Submodule.mapQ (M.F k) (M'.F k) θ.toLinearMap fun x hx => (hF k x).2 hx
  let θq' : ∀ k, (M'.q k).X →ₗ[A] (M.q k).X := fun k =>
    Submodule.mapQ (M'.F k) (M.F k) θ.symm.toLinearMap fun x hx => (hF k (θ.symm x)).1 (by rwa [θ.apply_symm_apply])
  have hq : ∀ k, IntertwinesLevelActions P P' e e' hK (M.q k) (M'.q k) (θq k) := fun k k₀ hk => by
    refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | H x => exact congrArg Submodule.Quotient.mk (hact k₀ hk x)
  have hq' : ∀ k, IntertwinesLevelActions P' P e' e hK' (M'.q k) (M.q k) (θq' k) := fun k k₀ hk => by
    refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      refine congrArg Submodule.Quotient.mk ?_
      show θ.symm (M'.act (e' ⟨k₀, P'.le k₀ (hK' k₀ hk)⟩) x) = M.act (e ⟨k₀, P.le k₀ hk⟩) (θ.symm x)
      have := hact k₀ (hK' k₀ hk) (θ.symm x)
      rw [θ.apply_symm_apply] at this
      rw [← this, θ.symm_apply_apply]
  have hsq : ∀ k, θq k ∘ₗ (M.tr k).1 = (M'.tr k).1 ∘ₗ θq (k + 1) := fun k => by
    refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | H x => rfl
  have hinv : ∀ k, θq' k ∘ₗ θq k = LinearMap.id := fun k => by
    refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | H x => exact congrArg Submodule.Quotient.mk (θ.symm_apply_apply x)
  refine ReciprocityAssembly.AnnihilatorPullback.mem_annP_of_retraction 𝔇 𝔇' M M'
    (fun n k => chI 𝒳 P P' 𝒜 ℬ e e' hι hK 𝔇 𝔇' ε ε' h.dif h'.dif n (M.q k) (M'.q k) (θq k) (hq k))
    (fun n k => chI 𝒳 P' P 𝒜 ℬ e' e hι.symm hK' 𝔇' 𝔇 ε' ε h'.dif h.dif n (M'.q k) (M.q k) (θq' k) (hq' k))
    _ _ (fun n k j v => ?_) (fun n k j v => ?_) (fun n k j v => ?_) hr
  · obtain ⟨w, rfl⟩ := (ε n (M.q (k + 1)) j).surjective v
    rw [chI_f_apply, chI_f_apply, ← h.nat, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
      cyI_naturality 𝒳 P P' 𝒜 ℬ e e' hι hK n (θq (k + 1)) (hq (k + 1)) (θq k) (hq k) (M.tr k) (M'.tr k) (hsq k), h'.nat]
  · rw [chI_f_apply, chI_f_apply, AddEquiv.symm_apply_apply,
      cyI_left_inverse 𝒳 P P' 𝒜 ℬ e e' hι hK n _ _ (θq k) (hq k) hK' (θq' k) (hq' k) (hinv k) hι.symm, AddEquiv.apply_symm_apply]
  · rw [chI_f_apply, chI_f_apply, PatchedChainMapClasses.symm_smul 𝒳 P' 𝒜 ℬ e' 𝔇' φ' ε' h', cyI_C_smul, h.lin]
end

end IwahoriAnnihilator
end ReciprocityAssembly
end
end
