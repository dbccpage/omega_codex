import Gln.Reciprocity.RegularWeight.Families.DistributionModules.KernelDefs
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.TriangularModMaximalIdeal
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.DoubleCosetContraction
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.KernelModuleQuotients
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.Filtration
import Gln.Reciprocity.RegularWeight.Families.Distributions.WeightedDivisibility
import Gln.Reciprocity.RegularWeight.Families.Distributions.TorsionCokernel
import Gln.Reciprocity.RegularWeight.Families.Classicality.ShortExactSequences
section

noncomputable section
namespace PhiModuleTheory.O.ArtinReesStrictness
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
  [Algebra A B] {J J' : Type} {deg : J → ℕ} {deg' : J' → ℕ} {K : Δ → J → J → B}
  {K' : Δ → J' → J' → B} {M M' : ProfiniteCoefficientModule A Δ} {ε : M.X ≃ₗ[A] (J → B)} {ε' : M'.X ≃ₗ[A] (J' → B)}
  {T : J' → J → B}

theorem fil_low_mem (hK : Ker A Δ ϖ 𝔪 B J' deg' K') (hM : IsDistributionModule ϖ 𝔪 deg' K' M' ε') {k i : ℕ}
    {w : M'.X} (hw : w ∈ M'.F k) {j' : J'} (hj : deg' j' ≤ i) :
    ε' w j' ∈ (𝔪.map (algebraMap A B)) ^ (k - i) := by
  have h := (hM.fil k w).1 hw j'
  have h1 : Ideal.span {algebraMap A B ϖ ^ (k - deg' j')} ≤ (𝔪.map (algebraMap A B)) ^ (k - i) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.pow_le_pow_right (by omega)
      (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ hK.mem) _)
  have h2 : (𝔪 ^ k).map (algebraMap A B) ≤ (𝔪.map (algebraMap A B)) ^ (k - i) := by
    rw [Ideal.map_pow]
    exact Ideal.pow_le_pow_right (by omega)
  exact sup_le h1 h2 h

theorem pair_low (hK : Ker A Δ ϖ 𝔪 B J deg K) (hT : ∀ j' j, deg' j' ≠ deg j → T j' j = 0)
    (i : ℕ) (u : J → B) {j' : J'} (hj : deg' j' ≤ i) :
    pair ϖ (T j') u = ∑ j : (hK.lev i).toFinset, T j' j.1 * u j.1 := by
  have := hK.cpl
  have hS : ∀ j ∉ (hK.lev i).toFinset, T j' j * u j = 0 := by
    intro j hj'
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hj'
    rw [hT j' j (by omega), zero_mul]
  unfold pair
  rw [nsum_eq_sum_of_support_subset _ hS]
  exact (Finset.sum_coe_sort _ _).symm

theorem strict_low (hK : Ker A Δ ϖ 𝔪 B J deg K) (hK' : Ker A Δ ϖ 𝔪 B J' deg' K')
    (hM : IsDistributionModule ϖ 𝔪 deg K M ε) (hM' : IsDistributionModule ϖ 𝔪 deg' K' M' ε') [IsNoetherianRing B]
    (hT : ∀ j' j, deg' j' ≠ deg j → T j' j = 0) (g : M.X →ₗ[A] M'.X)
    (hg : ∀ x j', ε' (g x) j' = pair ϖ (T j') (ε x)) (i : ℕ) :
    ∃ k, ∀ x, g x ∈ M'.F k → ∃ v ∈ M.F i, g v = g x := by
  classical
  have hsm : ∀ j, j ∈ (hK.lev i).toFinset ↔ deg j ≤ i := fun j => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hsm' : ∀ j', j' ∈ (hK'.lev i).toFinset ↔ deg' j' ≤ i := fun j' => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  obtain ⟨c, hc⟩ := artin_rees_coord (𝔪.map (algebraMap A B))
    (Matrix.mulVecLin fun (j' : (hK'.lev i).toFinset) (j : (hK.lev i).toFinset) => T j'.1 j.1)
  refine ⟨2 * i + c, fun x hx => ?_⟩
  have hL : ∀ (v : (hK.lev i).toFinset → B) (j' : (hK'.lev i).toFinset),
      (Matrix.mulVecLin fun (j' : (hK'.lev i).toFinset) (j : (hK.lev i).toFinset) => T j'.1 j.1) v j'
        = ∑ j : (hK.lev i).toFinset, T j'.1 j.1 * v j := fun v j' => rfl
  obtain ⟨v', hv'I, hv'L⟩ := hc i (fun j => ε x j.1) fun j' => by
    rw [hL, ← pair_low hK hT i (ε x) ((hsm' j'.1).1 j'.2), ← hg]
    have := fil_low_mem hK' hM' hx ((hsm' j'.1).1 j'.2)
    rwa [show 2 * i + c - i = i + c by omega] at this
  let u : J → B := fun j => if h : j ∈ (hK.lev i).toFinset then v' ⟨j, h⟩ else ε x j
  have hu : ∀ j : (hK.lev i).toFinset, u j.1 = v' j := fun j => by simp only [u, dif_pos j.2]
  refine ⟨ε.symm u, ?_, ?_⟩
  · rw [hM.fil]
    intro j
    rw [LinearEquiv.apply_symm_apply]
    by_cases h : j ∈ (hK.lev i).toFinset
    · rw [hu ⟨j, h⟩, Ideal.map_pow]
      exact Ideal.mem_sup_right (hv'I _)
    · simp only [u, dif_neg h]
      rw [show i - deg j = 0 by rw [hsm] at h; omega, pow_zero, Ideal.span_singleton_one]
      exact Ideal.mem_sup_left Submodule.mem_top
  · apply ε'.injective
    funext j'
    rw [hg, hg, LinearEquiv.apply_symm_apply]
    by_cases hj' : deg' j' ≤ i
    · rw [pair_low hK hT i u hj', pair_low hK hT i (ε x) hj']
      have h1 := congrFun hv'L ⟨j', (hsm' j').2 hj'⟩
      rw [hL, hL] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => by rw [hu j]
    · unfold pair
      congr 1
      funext j
      by_cases h : j ∈ (hK.lev i).toFinset
      · rw [hT j' j (by rw [hsm] at h; omega), zero_mul, zero_mul]
      · simp only [u, dif_neg h]

end PhiModuleTheory.O.ArtinReesStrictness
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

theorem degreePreservingMapStrict₂ : DegreePreservingMapStrict := by
  intro A _ Δ _ ϖ 𝔪 B _ _ J J' deg deg' K K' M M' ε ε' T g hK hK' hM hM' _ hT hg hk hr
  refine ⟨⟨(LinearMap.ker g.1).subtype, fun δ v => rfl, fun i => ⟨i, fun v hv => hv⟩⟩,
    ⟨g.1.rangeRestrict, fun δ v => Subtype.ext (g.2.1 δ v), fun i => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, hk'⟩ := g.2.2 i
    exact ⟨k, fun v hv => hk' v hv⟩
  · exact Subtype.val_injective
  · exact LinearMap.surjective_rangeRestrict g.1
  · show LinearMap.range (LinearMap.ker g.1).subtype = LinearMap.ker g.1.rangeRestrict
    rw [Submodule.range_subtype, LinearMap.ker_rangeRestrict]
  · exact fun i => ⟨i, fun v hv => hv⟩
  · intro i
    obtain ⟨k, hk'⟩ := ArtinReesStrictness.strict_low hK hK' hM hM' hT g.1 hg i
    refine ⟨k, fun w hw => ?_⟩
    obtain ⟨x, hx⟩ := w.2
    have hw' : g.1 x ∈ M'.F k := by rw [hx]; exact hw
    obtain ⟨v, hv, hgv⟩ := hk' x hw'
    exact ⟨v, hv, Subtype.ext (by rw [← hx, ← hgv]; rfl)⟩

end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.D.QuotientDoubleCosetOperator
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.AdicSumDivision PhiModuleTheory.D.DoubleCosetContraction

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {M : ProfiniteCoefficientModule A Δ}

def subtypeToQuotient (N S : Submodule A M.X) : S →ₗ[A] M.X ⧸ N := N.mkQ ∘ₗ S.subtype

def imageInQuotient₂ (N S : Submodule A M.X) : Submodule A (M.X ⧸ N) := LinearMap.range (subtypeToQuotient N S)

theorem imgS_stable_in_quotient (N S : Submodule A M.X) (hN : IsStableSubmodule₅ M N) (hS : IsStableSubmodule₅ M S) : IsStableSubmodule₅ (stableQuotientFiltered M N hN) (imageInQuotient₂ N S) := by
  rintro δ _ ⟨x, rfl⟩
  exact ⟨⟨M.act δ x, hS δ x x.2⟩, rfl⟩

theorem sat_pow {N : Submodule A M.X} {ϖ : A} (hsat : ∀ x, ϖ • x ∈ N → x ∈ N) (n : ℕ) (y : M.X)
    (h : ϖ ^ n • y ∈ N) : y ∈ N := by
  induction n generalizing y with
  | zero => rwa [pow_zero, one_smul] at h
  | succ n ih =>
    rw [pow_succ, mul_smul] at h
    exact hsat y (ih _ h)

end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U) {B : Type} [CommRing B] [Algebra A B] {J : Type} {M : ProfiniteCoefficientModule A Δ}
  {t : Tp} {S : Submodule A M.X} {ε : M.X ≃ₗ[A] (J → B)} {ϖ : A} {a : ℕ}
  {hB : ∀ b : B, algebraMap A B ϖ * b = 0 → b = 0}
  {hdiv : ∀ δ, 𝔇.cls δ = t → ∀ (x : S) j, ε (M.act δ x) j ∈ Ideal.span {algebraMap A B ϖ ^ a}}

theorem ker_le (hinj : Function.Injective 𝔇.emb) (N : Submodule A M.X) (hN : IsStableSubmodule₅ M N)
    (hsat : ∀ x, ϖ • x ∈ N → x ∈ N) (g : 𝔇.Gp) :
    LinearMap.ker (subtypeToQuotient N S) ≤ LinearMap.ker (N.mkQ ∘ₗ psi 𝔇 t S ε ϖ a hB hdiv g) := by
  intro x hx
  have hx' : (x : M.X) ∈ N := (Submodule.Quotient.mk_eq_zero N).1 hx
  show Submodule.Quotient.mk (psi 𝔇 t S ε ϖ a hB hdiv g x) = (0 : M.X ⧸ N)
  rw [Submodule.Quotient.mk_eq_zero]
  by_cases hg : ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = g
  · obtain ⟨δ, hδ, rfl⟩ := hg
    refine sat_pow hsat a _ ?_
    rw [psi_spec 𝔇 hinj δ hδ x]
    exact hN δ _ hx'
  · rw [psi_zero 𝔇 g fun δ hδ he => hg ⟨δ, hδ, he⟩]
    exact N.zero_mem

def psiOnQuotientImage (hinj : Function.Injective 𝔇.emb) (N : Submodule A M.X) (hN : IsStableSubmodule₅ M N)
    (hsat : ∀ x, ϖ • x ∈ N → x ∈ N) (g : 𝔇.Gp) : imageInQuotient₂ N S →ₗ[A] M.X ⧸ N :=
  (LinearMap.ker (subtypeToQuotient N S)).liftQ (N.mkQ ∘ₗ psi 𝔇 t S ε ϖ a hB hdiv g) (ker_le 𝔇 hinj N hN hsat g) ∘ₗ
    (subtypeToQuotient N S).quotKerEquivRange.symm.toLinearMap

theorem psiOnQuotientImage_mk (hinj : Function.Injective 𝔇.emb) (N : Submodule A M.X) (hN : IsStableSubmodule₅ M N)
    (hsat : ∀ x, ϖ • x ∈ N → x ∈ N) (g : 𝔇.Gp) (x : S) :
    psiOnQuotientImage (hB := hB) (hdiv := hdiv) 𝔇 hinj N hN hsat g ⟨subtypeToQuotient N S x, ⟨x, rfl⟩⟩ =
      Submodule.Quotient.mk (psi 𝔇 t S ε ϖ a hB hdiv g x) := by
  have h := LinearMap.quotKerEquivRange_symm_apply_image (subtypeToQuotient N S) x ⟨x, rfl⟩
  change ((LinearMap.ker (subtypeToQuotient N S)).liftQ (N.mkQ ∘ₗ psi 𝔇 t S ε ϖ a hB hdiv g) (ker_le 𝔇 hinj N hN hsat g))
    ((subtypeToQuotient N S).quotKerEquivRange.symm ⟨subtypeToQuotient N S x, ⟨x, rfl⟩⟩) = _
  rw [h]
  rfl

theorem psiOnQuotientImage_eq_zero (hinj : Function.Injective 𝔇.emb) (N : Submodule A M.X) (hN : IsStableSubmodule₅ M N)
    (hsat : ∀ x, ϖ • x ∈ N → x ∈ N) (g : 𝔇.Gp) (h : psi 𝔇 t S ε ϖ a hB hdiv g = 0) :
    psiOnQuotientImage (hB := hB) (hdiv := hdiv) 𝔇 hinj N hN hsat g = 0 := by
  ext ⟨_, x, rfl⟩
  rw [psiOnQuotientImage_mk, h, LinearMap.zero_apply, Submodule.Quotient.mk_zero, LinearMap.zero_apply]

end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U) {B : Type} [CommRing B] [Algebra A B] {J : Type} {M : ProfiniteCoefficientModule A Δ}
  {t : Tp} {S : Submodule A M.X} {ε : M.X ≃ₗ[A] (J → B)} {ϖ : A} {a : ℕ}
  {hB : ∀ b : B, algebraMap A B ϖ * b = 0 → b = 0}
  {hdiv : ∀ δ, 𝔇.cls δ = t → ∀ (x : S) j, ε (M.act δ x) j ∈ Ideal.span {algebraMap A B ϖ ^ a}}

theorem psiOnQuotientImage_biInvariant {t₀ : Δ} (hD : DcH 𝔇 t t₀) (hS : IsStableSubmodule₅ M S) (N : Submodule A M.X) (hN : IsStableSubmodule₅ M N)
    (hsat : ∀ x, ϖ • x ∈ N → x ∈ N) (k k' : Δ) (g : 𝔇.Gp) (hk : 𝔇.cls k = 1) (hk' : 𝔇.cls k' = 1) :
    psiOnQuotientImage (hB := hB) (hdiv := hdiv) 𝔇 hD.1 N hN hsat (𝔇.emb k * g * 𝔇.emb k') =
      ((stableQuotientFiltered M N hN).act k).comp ((psiOnQuotientImage (hB := hB) (hdiv := hdiv) 𝔇 hD.1 N hN hsat g).comp
        ((stableSubmoduleFiltered (stableQuotientFiltered M N hN) (imageInQuotient₂ N S) (imgS_stable_in_quotient N S hN hS)).act k')) := by
  ext ⟨_, x, rfl⟩
  have e : (stableSubmoduleFiltered (stableQuotientFiltered M N hN) (imageInQuotient₂ N S) (imgS_stable_in_quotient N S hN hS)).act k' ⟨subtypeToQuotient N S x, ⟨x, rfl⟩⟩ =
      ⟨subtypeToQuotient N S ((stableSubmoduleFiltered M S hS).act k' x), ⟨_, rfl⟩⟩ := rfl
  rw [psiOnQuotientImage_mk, psi_bi 𝔇 hD hS k k' g hk hk']
  change Submodule.Quotient.mk (M.act k (psi 𝔇 t S ε ϖ a hB hdiv g ((stableSubmoduleFiltered M S hS).act k' x))) =
    (stableQuotientFiltered M N hN).act k (psiOnQuotientImage (hB := hB) (hdiv := hdiv) 𝔇 hD.1 N hN hsat g
      ((stableSubmoduleFiltered (stableQuotientFiltered M N hN) (imageInQuotient₂ N S) (imgS_stable_in_quotient N S hN hS)).act k' ⟨subtypeToQuotient N S x, ⟨x, rfl⟩⟩))
  rw [e]
  erw [psiOnQuotientImage_mk]
  rfl

theorem act_comp_subtype_eq_smul_psiOnQuotientImage (hinj : Function.Injective 𝔇.emb) (N : Submodule A M.X) (hN : IsStableSubmodule₅ M N)
    (hsat : ∀ x, ϖ • x ∈ N → x ∈ N) (δ : Δ) (hδ : 𝔇.cls δ = t) :
    ((stableQuotientFiltered M N hN).act δ).comp (imageInQuotient₂ N S).subtype =
      ϖ ^ a • psiOnQuotientImage (hB := hB) (hdiv := hdiv) 𝔇 hinj N hN hsat (𝔇.emb δ) := by
  ext ⟨_, x, rfl⟩
  change Submodule.Quotient.mk (M.act δ (x : M.X)) =
    ϖ ^ a • psiOnQuotientImage (hB := hB) (hdiv := hdiv) 𝔇 hinj N hN hsat (𝔇.emb δ) ⟨subtypeToQuotient N S x, ⟨x, rfl⟩⟩
  rw [psiOnQuotientImage_mk, ← Submodule.Quotient.mk_smul, psi_spec 𝔇 hinj δ hδ x]

end

end PhiModuleTheory.D.QuotientDoubleCosetOperator
end
end
section

noncomputable section
namespace PhiModuleTheory.D.QuotientFiniteData
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries

theorem finDatQ : FinitenessPassesToQuotient := by
  intro A _ Δ _ Tp _ U 𝔇 t u p h e ϖ 𝔪 B _ _ J deg K M ε N hN hK hD hA hBf hB hu he hp t₀ hDc ht hsat
  have hS : IsStableSubmodule₅ M (ArtinReesFiniteQuotient.fil ε ϖ deg (h + 1)) := FilteredModuleShortExact.isStableSubmodule_filtration hK hD (h + 1)
  have hcos : ∀ δ, 𝔇.cls δ = t → ∀ j l, K δ j l ∈ Ideal.span {algebraMap A B ϖ ^ deg l} := by
    intro δ hδ j l
    obtain ⟨k, k', -, -, rfl⟩ := (hDc.2.1 δ).1 hδ
    exact cosK A Δ ϖ 𝔪 B J deg K t₀ k k' hK ht j l
  have hdiv : ∀ δ, 𝔇.cls δ = t → ∀ (x : ArtinReesFiniteQuotient.fil ε ϖ deg (h + 1)) j,
      ε (M.act δ x) j ∈ Ideal.span {algebraMap A B ϖ ^ (h + 1)} :=
    fun δ hδ x j => FilteredModuleShortExact.dvd_act hD δ (hcos δ hδ) (h + 1) x x.2 j
  obtain ⟨c, hc⟩ := ArtinReesFiniteQuotient.ar (B := B) ϖ 𝔪 (h + 1) hB
  have hSq := QuotientDoubleCosetOperator.imgS_stable_in_quotient N (ArtinReesFiniteQuotient.fil ε ϖ deg (h + 1)) hN hS
  refine ⟨stableSubmoduleFiltered (stableQuotientFiltered M N hN) _ hSq, stableQuotientFiltered (stableQuotientFiltered M N hN) _ hSq, FilteredModuleShortExact.inc _ _ hSq, FilteredModuleShortExact.prj _ _ hSq,
    ϖ, h + 1, h, e, QuotientDoubleCosetOperator.psiOnQuotientImage (hB := hB) (hdiv := hdiv) 𝔇 hDc.1 N hN hsat, FilteredModuleShortExact.shortExact_inc_prj_of_stable _ _ hSq, ?_,
    by omega, he, hu, ?_, hp, fun k k' g hk hk' => QuotientDoubleCosetOperator.psiOnQuotientImage_biInvariant 𝔇 hDc hS N hN hsat k k' g hk hk', ?_,
    fun g hg => QuotientDoubleCosetOperator.psiOnQuotientImage_eq_zero 𝔇 hDc.1 N hN hsat g (DoubleCosetContraction.psi_zero 𝔇 g hg),
    fun δ hδ => QuotientDoubleCosetOperator.act_comp_subtype_eq_smul_psiOnQuotientImage 𝔇 hDc.1 N hN hsat δ hδ, ?_⟩
  · have := ArtinReesFiniteQuotient.finite_quo ε ϖ deg (h + 1) (hK.lev (h + 1))
    let Sq := QuotientDoubleCosetOperator.imageInQuotient₂ N (ArtinReesFiniteQuotient.fil ε ϖ deg (h + 1))
    have hle : ArtinReesFiniteQuotient.fil ε ϖ deg (h + 1) ≤ LinearMap.ker (Sq.mkQ ∘ₗ N.mkQ) := fun x hx =>
      (Submodule.Quotient.mk_eq_zero _).2 ⟨⟨x, hx⟩, rfl⟩
    show Module.Finite A ((M.X ⧸ N) ⧸ Sq)
    refine Module.Finite.of_surjective ((ArtinReesFiniteQuotient.fil ε ϖ deg (h + 1)).liftQ _ hle) fun z => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨Submodule.Quotient.mk z, rfl⟩
  · intro x hx
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective N x
    change ϖ • (Submodule.Quotient.mk v : M.X ⧸ N) = 0 at hx
    change (Submodule.Quotient.mk v : M.X ⧸ N) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
    exact (Submodule.Quotient.mk_eq_zero N).2 (hsat v hx)
  · refine (DoubleCosetContraction.psi_fin (S := ArtinReesFiniteQuotient.fil ε ϖ deg (h + 1)) (ε := ε) (a := h + 1) (hB := hB)
      (hdiv := hdiv) 𝔇 hDc).subset fun x hx h0 => hx ?_
    exact QuotientDoubleCosetOperator.psiOnQuotientImage_eq_zero 𝔇 hDc.1 N hN hsat _ h0
  · intro i
    obtain ⟨k, hk⟩ := ArtinReesFiltrationLift.lift hK hD N (h + 1) (i + c)
    refine ⟨k, fun g y hy => ?_⟩
    obtain ⟨_, x, rfl⟩ := y
    have hmem : (x : M.X) ∈ N ⊔ M.F k := (QuotientFiltrationHom.mk_mem_quotient_filtration_iff M N hN k x).1 hy
    obtain ⟨x', hx'S, hx'F, hdiff⟩ := hk x x.2 hmem
    let xs : ArtinReesFiniteQuotient.fil ε ϖ deg (h + 1) := ⟨x', hx'S⟩
    have hyeq : (⟨QuotientDoubleCosetOperator.subtypeToQuotient N _ x, ⟨x, rfl⟩⟩ : QuotientDoubleCosetOperator.imageInQuotient₂ N (ArtinReesFiniteQuotient.fil ε ϖ deg (h + 1))) =
        ⟨QuotientDoubleCosetOperator.subtypeToQuotient N _ xs, ⟨xs, rfl⟩⟩ := Subtype.ext ((Submodule.Quotient.eq N).2 hdiff)
    have e2 : QuotientDoubleCosetOperator.psiOnQuotientImage (hB := hB) (hdiv := hdiv) 𝔇 hDc.1 N hN hsat g ⟨QuotientDoubleCosetOperator.subtypeToQuotient N _ x, ⟨x, rfl⟩⟩ =
        Submodule.Quotient.mk (DoubleCosetContraction.psi 𝔇 t _ ε ϖ (h + 1) hB hdiv g xs) := by
      rw [hyeq, QuotientDoubleCosetOperator.psiOnQuotientImage_mk]
    erw [e2]
    refine ⟨_, ?_, rfl⟩
    by_cases hg : ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = g
    · obtain ⟨δ, hδ, rfl⟩ := hg
      refine (hD.fil i _).2 fun j => Submodule.mem_sup_right (hc i _ ?_)
      have h1 := FilteredModuleShortExact.act_mem hK.mem hD δ (hcos δ hδ) (i + c) (xs : M.X) ((hD.fil (i + c) _).1 hx'F) j
      have h2 : ϖ ^ (h + 1) • DoubleCosetContraction.psi 𝔇 t _ ε ϖ (h + 1) hB hdiv (𝔇.emb δ) xs = M.act δ xs :=
        DoubleCosetContraction.psi_spec 𝔇 hDc.1 δ hδ xs
      rw [← h2, AdicSumDivision.e_smul, map_pow] at h1
      exact h1
    · rw [DoubleCosetContraction.psi_zero 𝔇 g fun δ hδ he => hg ⟨δ, hδ, he⟩]
      exact (M.F i).zero_mem

end PhiModuleTheory.D.QuotientFiniteData
end
end
section

namespace PhiModuleTheory.D

theorem finitenessPassesToQuotient_holds : FinitenessPassesToQuotient := QuotientFiniteData.finDatQ

theorem quotientFiber_holds : QuotientFiber := by
  intro A _ Δ _ ϖ 𝔪 B B' _ _ _ _ φ x J deg K M M' ε ε' N N' hN hN' hK hNo hs hx hreg hc hM hM' h1 h2 h3 h4
  exact QuotientMultiplicationSequence.shortExact_mul_quotient φ x N N' hN hN' hK hs hx hc hM hM' h1 h2 h3 h4

end PhiModuleTheory.D
end
section

namespace PhiModuleTheory.O

theorem resolution_splicing_holds : ResolutionSplicing := poRes genIso genChain PhiModuleTheory.D.subQ

theorem clAsmP : ClAsm := clAsm genIso PhiModuleTheory.D.subQ

theorem classicality_ingredients_hold : GenIso ∧ GenChain ∧ ResolutionSplicing ∧ DegreePreservingMapStrict ∧ TriangularKernels ∧ ClAsm :=
  ⟨genIso, genChain, resolution_splicing_holds, degreePreservingMapStrict₂, triK, clAsmP⟩

end PhiModuleTheory.O
end
