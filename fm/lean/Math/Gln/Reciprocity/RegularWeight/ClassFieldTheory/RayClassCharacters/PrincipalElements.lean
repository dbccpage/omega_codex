import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.KonigLemma
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.TorsionAndRegularity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.ResiduesSeparateBlocks
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.KillingCohomology
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl

noncomputable section
namespace Classicality
namespace PrincipalElementExistence

theorem part1 (L E₀ : Fld) [NumberField L] [IsCMField L] (hB : UnitarySimilitudeShimura.Base L E₀) (Z : Finset (Pl L)) (g : G)
    (hg : g ∈ Gal L) (M : Fld) (hM : FiniteDimensional ℚ M) :
    ∃ (w : Pl L) (φ : G), w ∉ Z ∧ cP w ∉ Z ∧ cP w ≠ w ∧ UnitarySimilitudeShimura.SplitE E₀ w ∧ FrAt w φ ∧ g⁻¹ * φ ∈ Gal M := by
  classical
  have hR : ((Z : Set (Pl L)) ∪ cP '' (Z : Set (Pl L))).Finite := Z.finite_toSet.union (Z.finite_toSet.image _)
  have h1 := UnitaryTraceFormula.HeckePolynomialLimits.dens hB hR (inv_mem hg)
  have hO : IsOpen {x : G | g⁻¹ * x⁻¹ ∈ Gal M} :=
    (CharactersWithLocalConditions.isOpen_Gal M).preimage (continuous_const.mul continuous_inv)
  obtain ⟨x, hx, w, v, φ, ⟨hw, hs⟩, hφ, rfl⟩ := mem_closure_iff.1 h1 _ hO (by simp)
  refine ⟨w, φ, fun h => hw (Or.inl (Finset.mem_coe.2 h)), fun h => hw (Or.inr ⟨cP w, Finset.mem_coe.2 h, UnitaryLift.conjPlace_conjPlace₆ w⟩),
    ?_, hs, ⟨v.P, ⟨v.max, v.ov.symm⟩, hφ⟩, by simpa using hx⟩
  intro h
  obtain ⟨y, hy, -, hy'⟩ := hs
  exact hy' (by rw [show conjPlace (↥L) w = w from h]; exact hy)

theorem prinEx : Classicality.T.PrincipalSplitPrimeExists := by
  classical
  intro hR L E₀ _ _ hB
  refine ⟨fun Z g hg M hM => part1 L E₀ hB Z g hg M hM, ?_⟩
  intro T Z e x
  obtain ⟨N, hN1, -, -, -, hN⟩ := hR L T e
  obtain ⟨g, hg, -, hg'⟩ := hN x
  obtain ⟨w, φ, hwZ, hcZ, hne, hs, hfr, hgφ⟩ := part1 L E₀ hB (Z ∪ T) g hg N hN1
  obtain ⟨γ, hγ⟩ := hg' 1 (fun _ => w) (fun _ => φ) (fun _ => 1)
    (fun _ => ⟨fun h => hwZ (Finset.mem_union_right _ h), hfr⟩) (by simpa using hgφ)
  refine ⟨w, γ, fun h => hwZ (Finset.mem_union_right _ h), fun h => hwZ (Finset.mem_union_left _ h),
    fun h => hcZ (Finset.mem_union_left _ h), hne, hs, ?_⟩
  simpa using hγ

end PrincipalElementExistence
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InteriorTowerCommutingSquares

theorem finU_of_pow_smul_mem_range {T A : Type} [CommRing T] [CommRing A] (α : A →+* T) (p : ℕ) {M N : Type} [AddCommGroup M] [Module T M]
    [AddCommGroup N] [Module T N] (φ : M →ₗ[T] N) (e : ℕ) (he : ∀ x : N, (p : T) ^ e • x ∈ LinearMap.range φ)
    (hM : IsFiniteUpToPower α p M) : IsFiniteUpToPower α p N := by
  obtain ⟨c, r, y, hy⟩ := hM
  refine ⟨c + e, r, fun k => φ (y k), fun x => ?_⟩
  obtain ⟨m, hm⟩ := he x
  obtain ⟨a, ha⟩ := hy m
  refine ⟨a, ?_⟩
  rw [pow_add, mul_smul, ← hm, ← map_smul, ha, map_sum]
  simp only [map_smul]

theorem wang_kill {T : Type} [CommRing T] {N N' : ℕ → Type} [∀ q, AddCommGroup (N q)] [∀ q, Module T (N q)]
    [∀ q, AddCommGroup (N' q)] [∀ q, Module T (N' q)] (θ b : T) (hW : Wang N N' θ) (hb : ∀ q (v : N q), b • v = 0) :
    ∀ q (v : N' q), (b * b) • v = 0 := by
  obtain ⟨a, d, hinj, hq⟩ := hW.ex
  intro q v
  cases q with
  | zero =>
    have : b • v = 0 := hinj (by rw [map_smul, hb, map_zero])
    rw [mul_smul, this, smul_zero]
  | succ q =>
    have h1 : b • v ∈ LinearMap.ker (a (q + 1)) := by
      rw [LinearMap.mem_ker, map_smul]; exact hb _ _
    rw [← (hq q).2.2] at h1
    obtain ⟨w, hw⟩ := h1
    rw [mul_smul, ← hw, ← map_smul, hb, map_zero]

theorem kill_range {T : Type} [CommRing T] {L M N : Type} [AddCommGroup L] [Module T L] [AddCommGroup M] [Module T M]
    [AddCommGroup N] [Module T N] (f : L →ₗ[T] M) (δ : M →ₗ[T] N) (h : LinearMap.range f = LinearMap.ker δ) (b : T)
    (hb : ∀ v : N, b • v = 0) (x : M) : b • x ∈ LinearMap.range f := by
  rw [h, LinearMap.mem_ker, map_smul]; exact hb _

section
variable {A Γ 𝒢 σ Y₀ : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y₀] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)]

theorem base_sq (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y₀) {M N : ProfiniteCoefficientModule A P.Δ} (f : M.X →ₗ[A] N.X)
    (hf : ∀ δ v, f (M.act δ v) = N.act δ (f v)) (τ : ℕ → ℕ) (hτ : Monotone τ) (hh : ∀ i, M.F (τ i) ≤ (N.F i).comap f)
    (n i j : ℕ) (c : ((𝒳.cy P IntegralDuality.InvariantDownwardFamily.all 𝒮 M).X n (τ i)).X j) :
    ((𝒳.hom P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp f hf τ hτ hh).f n i).f j
      ((((𝒳.tw P M).rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp)
        (fun _ x => x) fun _ _ x => False.elim x).f n (τ i)).f j c) =
    ((((𝒳.tw P N).rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp)
        (fun _ x => x) fun _ _ x => False.elim x).f n i).f j
      (((𝒳.hom P IntegralDuality.InvariantDownwardFamily.all 𝒮 f hf τ hτ hh).f n i).f j c)) := by
  refine Subtype.ext (funext fun y => ?_)
  by_cases hy : (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily Γ Y₀).fr.mem (Set.range y)
  · refine (if_pos hy).trans (Eq.trans ?_ (if_pos hy).symm)
    refine (congrArg _ (if_pos hy)).trans (Eq.trans ?_ (congrArg _ (if_pos hy)).symm)
    rfl
  · exact (if_neg hy).trans (if_neg hy).symm

theorem square (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y₀) {M N : ProfiniteCoefficientModule A P.Δ} (f : M.X →ₗ[A] N.X)
    (hf : ∀ δ v, f (M.act δ v) = N.act δ (f v)) (τ : ℕ → ℕ) (hτ : Monotone τ) (hh : ∀ i, M.F (τ i) ≤ (N.F i).comap f)
    (θ : ∀ n, MvPolynomial σ (R n)) (j : ℕ) (u : ((𝒳.cy P IntegralDuality.InvariantDownwardFamily.all 𝒮 M).cone θ).L U j) :
    ((𝒳.hom P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp f hf τ hτ hh).cone θ).lm U j (((𝒳.int P 𝒮 M).cone θ).lm U j u) =
    ((𝒳.int P 𝒮 N).cone θ).lm U j (((𝒳.hom P IntegralDuality.InvariantDownwardFamily.all 𝒮 f hf τ hτ hh).cone θ).lm U j u) := by
  refine LimitMapSquares.lm_square _ _ _ _ (fun i => ⟨τ i, le_refl _, le_refl _, fun n j' w => ?_⟩) j u
  erw [ComplexTower₂.tr_id]
  obtain ⟨a, b⟩ := w
  refine Prod.ext (base_sq 𝒳 P 𝒮 f hf τ hτ hh n i j' a) ?_
  cases j' with
  | zero => rfl
  | succ k => exact base_sq 𝒳 P 𝒮 f hf τ hτ hh n i k b
end
end InteriorTowerCommutingSquares
end Classicality
end
end
section

open ChangeOfWeight Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ConeKillingNaturality
section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)]

theorem hom_congr (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (Q : ProfiniteCoefficientModule A P.Δ) (g g' : Q.X →ₗ[A] Q.X) (e : g = g')
    hg hg' h h' (j : ℕ) (x : (𝒳.cy P 𝒜 ℬ Q).L U j) :
    (𝒳.hom P 𝒜 ℬ (M := Q) (N := Q) g hg id monotone_id h).lm U j x = (𝒳.hom P 𝒜 ℬ (M := Q) (N := Q) g' hg' id monotone_id h').lm U j x := by
  subst e; rfl

theorem smul_limit_eq_zero_of_smul_eq_zero (hLaw : T.TwLaw) (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (Q : ProfiniteCoefficientModule A P.Δ) (c : A)
    (hc : ∀ x : Q.X, c • x = 0) (j : ℕ) (x : (𝒳.cy P 𝒜 ℬ Q).L U j) : 𝒳.al σ c • x = 0 := by
  have e : LinearMap.lsmul A Q.X c = LinearMap.lsmul A Q.X 0 := by
    ext v; simp [hc]
  have hf : ∀ (c' : A) δ v, LinearMap.lsmul A Q.X c' (Q.act δ v) = Q.act δ (LinearMap.lsmul A Q.X c' v) := fun c' δ v => by simp
  have hh : ∀ (c' : A) i, Q.F (id i) ≤ (Q.F i).comap (LinearMap.lsmul A Q.X c') := fun c' i v hv => (Q.F i).smul_mem c' hv
  rw [← ScalarTowerMapTorsion.homScal hLaw A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ Q c (hf c) (hh c) j x, hom_congr 𝒳 P 𝒜 ℬ Q _ _ e (hf c) (hf 0) (hh c) (hh 0),
    ScalarTowerMapTorsion.homScal hLaw A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ Q 0 (hf 0) (hh 0) j x, map_zero, zero_smul]

theorem killCone (hLaw : T.TwLaw) (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (Q : ProfiniteCoefficientModule A P.Δ) (c : A)
    (hc : ∀ x : Q.X, c • x = 0) (hB : (𝒳.cy P 𝒜 ℬ Q).Bdd U) (θ : ∀ n, MvPolynomial σ (R n)) (j : ℕ)
    (x : ((𝒳.cy P 𝒜 ℬ Q).cone θ).L U j) : (𝒳.al σ c * 𝒳.al σ c) • x = 0 :=
  InteriorTowerCommutingSquares.wang_kill θ _ (((hLaw (fun n => MvPolynomial σ (R n)) U).2.2.2.2.1 _ θ).2.2.2.2.2.2.2 hB)
    (fun q v => smul_limit_eq_zero_of_smul_eq_zero hLaw 𝒳 P 𝒜 ℬ Q c hc q v) j x

theorem natP (𝒳 : PrimeToPFunctor A Γ U R) (p : ℕ) : (p : ∀ n, MvPolynomial σ (R n)) = 𝒳.al σ (p : A) := (map_natCast _ p).symm
end
end ConeKillingNaturality
end Classicality
end
end
section

open ChangeOfWeight Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InteriorClassKilling
open KernelQuotientExactness

theorem intCl : T.IntCl := by
  intro hLes hLaw hOf hCoef A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒮 D k h c p M V a ϖ v f hf y j hBe hBS hhk hNM hNV hPM h1 h2 hc
    hSm hy hpy hϖy hpe
  set K := LinearMap.ker f with hKdef
  have hK : ∀ δ, ∀ x ∈ K, M.act δ x ∈ K := fun δ x hx => by
    rw [LinearMap.mem_ker] at hx ⊢; rw [hf, hx, map_zero]
  have hR : ∀ δ, ∀ x ∈ LinearMap.range f, V.act δ x ∈ LinearMap.range f := by
    rintro δ _ ⟨w, rfl⟩; exact ⟨M.act δ w, hf δ w⟩
  choose c1 hc1 using h1
  set θ := 𝒳.th a (ϖ ^ h * v) with hθ
  have hLw := hLaw (fun n => MvPolynomial σ (R n)) U
  have hO := hOf A Γ 𝒢 σ Y U R 𝒳 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D hBe
  set ι := 𝒳.hom (Y := Y) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (M := filteredSubmodule₂ M K hK) (N := M) K.subtype (fun _ _ => rfl) id monotone_id
    (fun i => le_rfl) with hι
  set π := 𝒳.hom (Y := Y) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (M := M) (N := filteredQuotient₂ M K hK) K.mkQ (fun _ _ => rfl) id monotone_id
    (fun i => Submodule.le_comap_map _ _) with hπ
  set g := 𝒳.hom (Y := Y) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (M := filteredQuotient₂ M K hK) (N := V) (kerQuotientMap M V f) (fbar_act_comm M V f hf hK) (tau c1)
    (tau_mono c1) (quoP_filtration_le_comap_fbar M V f hK c1 hc1) with hg
  set q := 𝒳.hom (Y := Y) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (M := V) (N := filteredQuotient₂ V (LinearMap.range f) hR) (LinearMap.range f).mkQ
    (fun _ _ => rfl) id monotone_id (fun i => Submodule.le_comap_map _ _) with hq
  have hNK := nilSub 𝒳.I M K hK hNM
  have hNQ := nilpotent_quotient 𝒳.I M K hK hNM
  have hNVQ := nilpotent_quotient 𝒳.I V _ hR hNV
  have s1 := hO.2.1 (filteredSubmodule₂ M K hK) M (filteredQuotient₂ M K hK) K.subtype (fun _ _ => rfl) id monotone_id (fun i => le_rfl) K.mkQ
    (fun _ _ => rfl) id monotone_id (fun i => Submodule.le_comap_map _ _) hNK hNM tendsto_id tendsto_id
    (Submodule.mkQ_surjective _) (sub_exact M K) (fun i => ⟨i, le_rfl⟩) (fun i => ⟨i, le_rfl⟩)
  have s2 := hO.2.1 (filteredQuotient₂ M K hK) V (filteredQuotient₂ V (LinearMap.range f) hR) (kerQuotientMap M V f) (fbar_act_comm M V f hf hK) (tau c1)
    (tau_mono c1) (quoP_filtration_le_comap_fbar M V f hK c1 hc1) (LinearMap.range f).mkQ (fun _ _ => rfl) id monotone_id
    (fun i => Submodule.le_comap_map _ _) hNQ hNV (tau_tendsto c1) tendsto_id
    (Submodule.mkQ_surjective _) (exact_fbar_mkQ_range M V f hR) (exists_comap_fbar_le_filtration M V f hK h2) (fun i => ⟨i, le_rfl⟩)
  obtain ⟨bdK, -, onK, -⟩ := hO.1 _ hNK
  obtain ⟨bdM, -, onM, -⟩ := hO.1 _ hNM
  obtain ⟨bdQ, -, onQ, -⟩ := hO.1 _ hNQ
  obtain ⟨bdV, -, onV, -⟩ := hO.1 _ hNV
  obtain ⟨bdW, -, onW, -⟩ := hO.1 _ hNVQ
  have cB := fun T (hT : ComplexTower₂.Bdd U T) => (hLw.2.2.2.2.1 T θ).1 hT
  have cO := fun T (hT : ComplexTower₂.Onto U T) => (hLw.2.2.2.2.1 T θ).2.1 hT
  obtain ⟨δ1, inj1, ex1⟩ := hLes (fun n => MvPolynomial σ (R n)) U _ _ _ (ι.cone θ) (π.cone θ)
    (hLw.2.2.2.2.2.1 _ _ _ ι π θ s1) (cB _ bdK) (cB _ bdM) (cB _ bdQ) (cO _ onK) (cO _ onM) (cO _ onQ)
  obtain ⟨δ2, inj2, ex2⟩ := hLes (fun n => MvPolynomial σ (R n)) U _ _ _ (g.cone θ) (q.cone θ)
    (hLw.2.2.2.2.2.1 _ _ _ g q θ s2) (cB _ bdQ) (cB _ bdV) (cB _ bdW) (cO _ onQ) (cO _ onV) (cO _ onW)
  have hkK : ∀ j' (x : ((𝒳.cy (Y := Y) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (filteredSubmodule₂ M K hK)).cone θ).L U j'),
      (𝒳.al σ ϖ ^ (2 * h)) • x = 0 := fun j' x =>
    hLw.2.2.2.1 _ j' _ ((hCoef A Γ 𝒢 σ Y U R 𝒳 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).2.2.1 (filteredSubmodule₂ M K hK) a ϖ v k h hhk hSm
      (topNilpotent_submodule ϖ M K hK hPM) j') x
  have hcQ : ∀ x : (filteredQuotient₂ V (LinearMap.range f) hR).X, ((p : A) ^ c) • x = 0 := by
    have : ∀ x : V.X ⧸ LinearMap.range f, ((p : A) ^ c) • x = 0 := by
      intro x
      induction x using Submodule.Quotient.induction_on with
      | H w => rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hc w
    exact this
  have hkQ := fun j' x => ConeKillingNaturality.killCone hLaw 𝒳 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (filteredQuotient₂ V (LinearMap.range f) hR) ((p : A) ^ c)
    hcQ bdW θ j' x
  refine ⟨fun hF => ?_, fun hZ => ?_⟩
  · obtain ⟨e0, x0, he0⟩ := hpe
    have st1 := InteriorTowerCommutingSquares.finU_of_pow_smul_mem_range (𝒳.al σ) p ((π.cone θ).lm U j) (e0 * (2 * h)) (fun x => by
      have hx := InteriorTowerCommutingSquares.kill_range _ _ (ex1 j).2.1 _ (hkK (j + 1)) x
      rw [ConeKillingNaturality.natP 𝒳 p, ← map_pow, pow_mul, he0, mul_pow, map_mul, mul_comm, mul_smul, map_pow (𝒳.al σ) ϖ]
      exact Submodule.smul_mem _ _ hx) hF
    exact InteriorTowerCommutingSquares.finU_of_pow_smul_mem_range (𝒳.al σ) p ((g.cone θ).lm U j) (c + c) (fun x => by
      have hx := InteriorTowerCommutingSquares.kill_range _ _ (ex2 j).1 _ (hkQ j) x
      rw [ConeKillingNaturality.natP 𝒳 p, pow_add, ← map_pow]
      exact hx) st1
  · have kerg : ∀ j' (z : ((𝒳.cy (Y := Y) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (filteredQuotient₂ M K hK)).cone θ).L U j'),
        (g.cone θ).lm U j' z = 0 → (𝒳.al σ ((p : A) ^ c) * 𝒳.al σ ((p : A) ^ c)) • z = 0 := by
      intro j' z hz
      cases j' with
      | zero => rw [inj2 (hz.trans (map_zero _).symm), smul_zero]
      | succ j'' =>
        have hm : z ∈ LinearMap.ker ((g.cone θ).lm U (j'' + 1)) := hz
        rw [← (ex2 j'').2.2] at hm
        obtain ⟨w', rfl⟩ := hm
        rw [← map_smul, hkQ j'' w', map_zero]
    have kerπ : ∀ j' (z : ((𝒳.cy (Y := Y) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone θ).L U j'),
        (π.cone θ).lm U j' z = 0 → (𝒳.al σ ϖ ^ (2 * h)) • z = 0 := by
      intro j' z hz
      have hm : z ∈ LinearMap.ker ((π.cone θ).lm U j') := hz
      rw [← (ex1 j').1] at hm
      obtain ⟨w', rfl⟩ := hm
      rw [← map_smul, hkK j' w', map_zero]
    intro hV
    apply hZ
    rintro ⟨_, w, rfl⟩
    have sqπ := InteriorTowerCommutingSquares.square (M := M) (N := filteredQuotient₂ M K hK) 𝒳 P 𝒮 K.mkQ (fun _ _ => rfl) id monotone_id (fun i => Submodule.le_comap_map _ _) θ j w
    have sqg := InteriorTowerCommutingSquares.square (M := filteredQuotient₂ M K hK) (N := V) 𝒳 P 𝒮 (kerQuotientMap M V f) (fbar_act_comm M V f hf hK) (tau c1) (tau_mono c1) (quoP_filtration_le_comap_fbar M V f hK c1 hc1) θ j
      (((𝒳.hom (Y := Y) P IntegralDuality.InvariantDownwardFamily.all 𝒮 (M := M) (N := filteredQuotient₂ M K hK) K.mkQ (fun _ _ => rfl) id monotone_id
        (fun i => Submodule.le_comap_map _ _)).cone θ).lm U j w)
    rw [← hπ] at sqπ
    rw [← hg] at sqg
    obtain ⟨b, hb, hbw⟩ := hV ⟨_, _, rfl⟩
    have hb' := congrArg Subtype.val hbw
    set u := ((𝒳.int P 𝒮 M).cone θ).lm U j w with hu
    have e0 : (g.cone θ).lm U j ((π.cone θ).lm U j u) = _ := (congrArg ((g.cone θ).lm U j) sqπ).trans sqg
    have e1 : (g.cone θ).lm U j ((π.cone θ).lm U j (b • u)) = 0 := by
      rw [map_smul, map_smul, e0]; exact hb'
    have e2 := kerg j _ e1
    rw [← map_smul] at e2
    have e3 := kerπ j _ e2
    have n1 : 𝒳.al σ ϖ ^ (2 * h) ∉ y := fun hm => hϖy (hy.mem_of_pow_mem _ hm)
    have n2 : 𝒳.al σ ((p : A) ^ c) ∉ y := fun hm => hpy (hy.mem_of_pow_mem c (by rwa [map_pow, ← ConeKillingNaturality.natP] at hm))
    refine ⟨𝒳.al σ ϖ ^ (2 * h) * (𝒳.al σ ((p : A) ^ c) * 𝒳.al σ ((p : A) ^ c)) * b, ?_, ?_⟩
    · intro hm
      rcases hy.mem_or_mem hm with hm | hm
      · rcases hy.mem_or_mem hm with hm | hm
        · exact n1 hm
        · rcases hy.mem_or_mem hm with hm | hm <;> exact n2 hm
      · exact hb hm
    · refine Subtype.ext ?_
      show _ • u = 0
      rw [mul_smul, mul_smul]
      exact e3

end InteriorClassKilling
end Classicality
end
end
section

noncomputable section
namespace Classicality

theorem intCl_holds : T.IntCl := InteriorClassKilling.intCl

theorem coneInt_holds : T.ConeInt := by
  intro R _ T' T f θ j i n g b hg hb x
  exact ConeClassKilling.cone_kill (f.f n i)
    (fun j v => by show (f.f n i).f j (θ n • v) = θ n • (f.f n i).f j v; exact map_smul _ _ _) j g b hg hb x

end Classicality

end
end
section

open NumberField Filter Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace GaloisRepresentationStatements
def ChebotarevSplitPlaces₂ : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (Z : Finset (Pl L)), ∀ g ∈ Gal L, ∀ M : Fld, FiniteDimensional ℚ M →
  ∃ w φ, w ∉ Z ∧ cP w ≠ w ∧ FrAt w φ ∧ g⁻¹ * φ ∈ Gal M
def Dense : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (p : ℕ) [Fact p.Prime] (N : ℕ) (J : Type) [Fintype J]
  (σ : J → Rep N (Ol p)), (∀ i, IsRep (Gal L) (σ i)) → ∀ (Z : Finset (Pl L)) (D : ℕ), ∀ g ∈ Gal L, ∃ w φ, w ∉ Z ∧ cP w ≠ w ∧
    FrAt w φ ∧ ∀ i, ‖(gen (σ i) φ⁻¹).val.trace - (gen (σ i) g).val.trace‖ ≤ ‖(p : Ql p)‖ ^ D
def LagrangeApproximation : Prop := ∀ (p : ℕ) [Fact p.Prime] (V J : Type) [Fintype J] (e : J → V → Ql p) (X : V → Ql p) (ε : ℝ), ε ≤ 1 →
  (∀ j v, ‖e j v‖ ≤ 1) → (∀ Q : MvPolynomial V (Ol p), (∀ j, MvPolynomial.aeval (e j) Q = 0) → ‖MvPolynomial.aeval X Q‖ ≤ ε) →
  ∃ C : ℝ, ∀ (Q : MvPolynomial V (Ol p)) (δ : ℝ), (∀ j, ‖MvPolynomial.aeval (e j) Q‖ ≤ δ) →
    ‖MvPolynomial.aeval X Q‖ ≤ max ε (C * δ)
def TrFr : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (N : ℕ) (w : Pl L)
  (P : Ideal Zb) (r : Rep N (Ol p)) (s : Multiset ℂ) (φ : G), 0 < N → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P r (UnitaryTraceFormula.NormalizedHeckePolynomial N w s) → IsFrob L P φ →
    (gen r φ⁻¹).val.trace = ι.symm (UnitaryTraceFormula.ev w N 1 s)
def Asm : Prop := Dense → LagrangeApproximation → TrFr → T.LimitCuspFormGaloisRep
theorem galU_of_chebotarev_of_approximation (h1 : ChebotarevSplitPlaces₂ → Dense) (h2 : LagrangeApproximation) (h3 : TrFr) (h4 : Asm) (hC : ChebotarevSplitPlaces₂) : T.LimitCuspFormGaloisRep := h4 (h1 hC) h2 h3
end GaloisRepresentationStatements
end Classicality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical

noncomputable section
namespace Classicality
namespace LagrangeInterpolation
variable {p : ℕ} [Fact p.Prime]

def cl (z : Ql p) : Ol p := if h : ‖z‖ ≤ 1 then ⟨z, mem_padicClosureIntegers_iff_norm_le_one₂.mpr h⟩ else 0

theorem cl_eq {z : Ql p} (h : ‖z‖ ≤ 1) : ((cl z : Ol p) : Ql p) = z := by
  simp [cl, h]

theorem norm_cl_le (z : Ql p) : ‖((cl z : Ol p) : Ql p)‖ ≤ 1 := mem_padicClosureIntegers_iff_norm_le_one₂.mp (cl z).2

theorem aeval_le_one {V : Type} (X : V → Ql p) (hX : ∀ v, ‖X v‖ ≤ 1) (Q : MvPolynomial V (Ol p)) :
    ‖MvPolynomial.aeval X Q‖ ≤ 1 := by
  have hX' : X = (algebraMap (Ol p) (Ql p)) ∘ fun v => cl (X v) := by
    funext v; simp [cl_eq (hX v)]
  rw [hX', MvPolynomial.aeval_algebraMap_apply]
  exact mem_padicClosureIntegers_iff_norm_le_one₂.mp (MvPolynomial.aeval (fun v => cl (X v)) Q).2

theorem bdd_of_rel {V J : Type} [Fintype J] [Nonempty J] (e : J → V → Ql p) (X : V → Ql p) (ε : ℝ) (hε : ε ≤ 1)
    (he : ∀ j v, ‖e j v‖ ≤ 1)
    (hQ : ∀ Q : MvPolynomial V (Ol p), (∀ j, MvPolynomial.aeval (e j) Q = 0) → ‖MvPolynomial.aeval X Q‖ ≤ ε) (v : V) :
    ‖X v‖ ≤ 1 := by
  by_contra hlt0
  have hlt := not_le.mp hlt0
  have h0 := hQ (∏ j, (MvPolynomial.X v - MvPolynomial.C (cl (e j v)))) (fun j => by
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [cl_eq (he j v)]))
  rw [map_prod, norm_prod] at h0
  have hf : ∀ j ∈ (Finset.univ : Finset J), ‖X v‖ ≤ ‖MvPolynomial.aeval X (MvPolynomial.X v - MvPolynomial.C (cl (e j v)))‖ := by
    intro j _
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    have h1 := IsUltrametricDist.norm_add_le_max (X v - algebraMap (Ol p) (Ql p) (cl (e j v))) (algebraMap (Ol p) (Ql p) (cl (e j v)))
    rw [sub_add_cancel] at h1
    have h2 : ‖algebraMap (Ol p) (Ql p) (cl (e j v))‖ ≤ 1 := norm_cl_le _
    rcases le_max_iff.mp h1 with h | h
    · exact h
    · linarith
  have h3 := Finset.prod_le_prod₀ (fun j _ => norm_nonneg (X v)) hf
  rw [Finset.prod_const] at h3
  have h4 : 1 < ‖X v‖ ^ (Finset.univ : Finset J).card := one_lt_pow₀ hlt (Finset.card_ne_zero.mpr Finset.univ_nonempty)
  linarith

theorem alg_cl {z : Ql p} (h : ‖z‖ ≤ 1) : algebraMap (Ol p) (Ql p) (cl z) = z := cl_eq h

def sep {V : Type} {f f' : V → Ql p} (h : f ≠ f') : V := Classical.choose (Function.ne_iff.mp h)

theorem sep_spec {V : Type} {f f' : V → Ql p} (h : f ≠ f') : f (sep h) ≠ f' (sep h) :=
  Classical.choose_spec (Function.ne_iff.mp h)

def lagrangeNumerator {V : Type} (F : Finset (V → Ql p)) (f : V → Ql p) : MvPolynomial V (Ol p) :=
  ∏ f' ∈ (F.erase f).attach, (MvPolynomial.X (sep (Finset.ne_of_mem_erase f'.2).symm) -
    MvPolynomial.C (cl (f'.1 (sep (Finset.ne_of_mem_erase f'.2).symm))))

theorem lagrangeNumerator_self {V : Type} (F : Finset (V → Ql p)) (hF : ∀ f ∈ F, ∀ v, ‖f v‖ ≤ 1) (f : V → Ql p) :
    MvPolynomial.aeval f (lagrangeNumerator F f) ≠ 0 := by
  rw [lagrangeNumerator, map_prod, Finset.prod_ne_zero_iff]
  intro f' _
  have hb := hF f'.1 (Finset.mem_of_mem_erase f'.2)
  simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, alg_cl (hb _)]
  exact sub_ne_zero.mpr (sep_spec _)

theorem lagrangeNumerator_other {V : Type} (F : Finset (V → Ql p)) (hF : ∀ f ∈ F, ∀ v, ‖f v‖ ≤ 1) (f f'' : V → Ql p)
    (h'' : f'' ∈ F) (hne : f'' ≠ f) : MvPolynomial.aeval f'' (lagrangeNumerator F f) = 0 := by
  rw [lagrangeNumerator, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_attach _ ⟨f'', Finset.mem_erase.mpr ⟨hne, h''⟩⟩) ?_
  simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, alg_cl (hF f'' h'' _), sub_self]

theorem lagrangeApproximation_holds : GaloisRepresentationStatements.LagrangeApproximation := by
  intro p _ V J _ e X ε hε he hQ
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact ⟨0, fun Q δ _ => le_max_of_le_left (hQ Q (fun j => (IsEmpty.false j).elim))⟩
  have hX := bdd_of_rel e X ε hε he hQ
  have hF : ∀ f ∈ Finset.univ.image e, ∀ v, ‖f v‖ ≤ 1 := by
    intro f hf v
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hf
    exact he j v
  refine ⟨∑ f ∈ Finset.univ.image e, ‖MvPolynomial.aeval f (lagrangeNumerator (Finset.univ.image e) f)‖⁻¹, fun Q δ hδ => ?_⟩
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) (hδ (Classical.arbitrary J))
  have hC : ∀ f ∈ Finset.univ.image e, ‖MvPolynomial.aeval f (lagrangeNumerator (Finset.univ.image e) f)‖⁻¹ ≤
      ∑ f ∈ Finset.univ.image e, ‖MvPolynomial.aeval f (lagrangeNumerator (Finset.univ.image e) f)‖⁻¹ :=
    fun f hf => Finset.single_le_sum (f := fun f => ‖MvPolynomial.aeval f (lagrangeNumerator (Finset.univ.image e) f)‖⁻¹)
      (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) hf
  have hC0 : 0 ≤ ∑ f ∈ Finset.univ.image e, ‖MvPolynomial.aeval f (lagrangeNumerator (Finset.univ.image e) f)‖⁻¹ :=
    Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
  generalize ∑ f ∈ Finset.univ.image e, ‖MvPolynomial.aeval f (lagrangeNumerator (Finset.univ.image e) f)‖⁻¹ = C at hC hC0 ⊢
  rcases le_or_gt 1 (C * δ) with h1 | h1
  · exact le_max_of_le_right (le_trans (aeval_le_one X hX Q) h1)
  have hc : ∀ f ∈ Finset.univ.image e,
      ‖MvPolynomial.aeval f Q / MvPolynomial.aeval f (lagrangeNumerator (Finset.univ.image e) f)‖ ≤ C * δ := by
    intro f hf
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hf
    rw [norm_div, div_eq_mul_inv, mul_comm]
    exact mul_le_mul (hC _ hf) (hδ j) (norm_nonneg _) hC0
  have hR := hQ (Q - ∑ f ∈ Finset.univ.image e, MvPolynomial.C (cl (MvPolynomial.aeval f Q /
      MvPolynomial.aeval f (lagrangeNumerator (Finset.univ.image e) f))) * lagrangeNumerator (Finset.univ.image e) f) (fun j => by
    have hj : e j ∈ Finset.univ.image e := Finset.mem_image_of_mem e (Finset.mem_univ j)
    rw [map_sub, map_sum, Finset.sum_eq_single (e j)]
    · rw [map_mul, MvPolynomial.aeval_C, alg_cl (le_trans (hc _ hj) h1.le),
        div_mul_cancel₀ _ (lagrangeNumerator_self _ hF _), sub_self]
    · intro f hf hne
      rw [map_mul, lagrangeNumerator_other _ hF f (e j) hj (Ne.symm hne), mul_zero]
    · intro h
      exact absurd hj h)
  have hD : ‖MvPolynomial.aeval X (∑ f ∈ Finset.univ.image e, MvPolynomial.C (cl (MvPolynomial.aeval f Q /
      MvPolynomial.aeval f (lagrangeNumerator (Finset.univ.image e) f))) * lagrangeNumerator (Finset.univ.image e) f)‖ ≤ C * δ := by
    rw [map_sum]
    refine TameTaylorWilesSystems.TaylorWilesLevels.TriangularEigenvalueNorm.norm_sum_le_of_forall_le_padic _ _ (mul_nonneg hC0 hδ0) fun f hf => ?_
    rw [map_mul, MvPolynomial.aeval_C, alg_cl (le_trans (hc _ hf) h1.le), norm_mul]
    exact le_trans (mul_le_mul_of_nonneg_left (aeval_le_one X hX _) (norm_nonneg _)) (by rw [mul_one]; exact hc f hf)
  have hA := IsUltrametricDist.norm_add_le_max (MvPolynomial.aeval X (Q - ∑ f ∈ Finset.univ.image e, MvPolynomial.C
    (cl (MvPolynomial.aeval f Q / MvPolynomial.aeval f (lagrangeNumerator (Finset.univ.image e) f))) * lagrangeNumerator (Finset.univ.image e) f))
    (MvPolynomial.aeval X (∑ f ∈ Finset.univ.image e, MvPolynomial.C (cl (MvPolynomial.aeval f Q /
      MvPolynomial.aeval f (lagrangeNumerator (Finset.univ.image e) f))) * lagrangeNumerator (Finset.univ.image e) f))
  rw [← map_add, sub_add_cancel] at hA
  exact le_trans hA (max_le_max hR hD)
end LagrangeInterpolation
end Classicality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory Filter Topology
open UnitaryLift (cP)

noncomputable section
namespace Classicality
namespace FrobeniusTraceDensity
variable {p : ℕ} [Fact p.Prime]

theorem gen_mul {N : ℕ} {H : Subgroup G} {σ : Rep N (Ol p)} (h : IsHom H σ) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    gen σ (a * b) = gen σ a * gen σ b := by
  simp only [gen, h a ha b hb, map_mul]

theorem gen_one {N : ℕ} {H : Subgroup G} {σ : Rep N (Ol p)} (h : IsHom H σ) : gen σ 1 = 1 := by
  have h1 := gen_mul h H.one_mem H.one_mem
  rw [one_mul] at h1
  exact mul_left_cancel (a := gen σ 1) (by rw [mul_one]; exact h1.symm)

theorem gen_le {N : ℕ} (σ : Rep N (Ol p)) (g : G) (a b : Fin N) : ‖(gen σ g).val a b‖ ≤ 1 := by
  show ‖algebraMap (Ol p) (Ql p) ((σ g).val a b)‖ ≤ 1
  exact mem_padicClosureIntegers_iff_norm_le_one₂.mp ((σ g).val a b).2

theorem tr_bound {N : ℕ} (A B : Matrix (Fin N) (Fin N) (Ql p)) (ε : ℝ) (hε : 0 ≤ ε)
    (hA : ∀ a b, ‖(A - 1) a b‖ ≤ ε) (hB : ∀ a b, ‖B a b‖ ≤ 1) : ‖(A * B).trace - B.trace‖ ≤ ε := by
  have h1 : (A * B).trace - B.trace = ((A - 1) * B).trace := by rw [sub_mul, one_mul, Matrix.trace_sub]
  rw [h1, Matrix.trace]
  refine TameTaylorWilesSystems.TaylorWilesLevels.TriangularEigenvalueNorm.norm_sum_le_of_forall_le_padic _ _ hε fun i _ => ?_
  rw [Matrix.diag, Matrix.mul_apply]
  refine TameTaylorWilesSystems.TaylorWilesLevels.TriangularEigenvalueNorm.norm_sum_le_of_forall_le_padic _ _ hε fun j _ => ?_
  rw [norm_mul]
  calc ‖(A - 1) i j‖ * ‖B j i‖ ≤ ε * 1 := mul_le_mul (hA i j) (hB j i) (norm_nonneg _) hε
    _ = ε := mul_one ε

theorem cont_small (L : Fld) {N : ℕ} {J : Type} [Fintype J] (σ : J → Rep N (Ol p)) (hσ : ∀ i, IsRep (Gal L) (σ i))
    (D : ℕ) : ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ h ∈ Gal L ⊓ Gal M, ∀ i a b,
      ‖((gen (σ i) h).val - 1) a b‖ ≤ ‖(p : Ql p)‖ ^ D := by
  have hε : (0 : ℝ) < ‖(p : Ql p)‖ ^ D := pow_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) D
  have hev : ∀ᶠ h in 𝓝[(Gal L : Set G)] 1, ∀ i a b, ‖((gen (σ i) h).val - 1) a b‖ ≤ ‖(p : Ql p)‖ ^ D := by
    simp only [Filter.eventually_all]
    intro i a b
    have hc : ContinuousWithinAt (fun g => (gen (σ i) g).val a b) (Gal L : Set G) 1 :=
      (show Continuous fun m : Matrix (Fin N) (Fin N) (Ql p) => m a b from
        (continuous_apply b).comp (continuous_apply a)).continuousAt.comp_continuousWithinAt ((hσ i).2 1 (Gal L).one_mem)
    have h1 : (gen (σ i) 1).val = 1 := by rw [gen_one (hσ i).1]; rfl
    filter_upwards [hc.tendsto (Metric.closedBall_mem_nhds _ hε)] with g hg
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, h1] at hg
    simpa [Matrix.sub_apply] using hg
  obtain ⟨U, hUo, hU1, hUs⟩ := mem_nhdsWithin.mp hev
  obtain ⟨E, hEf, hEU⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb U).mp (hUo.mem_nhds hU1)
  exact ⟨E, hEf, fun h hh => hUs ⟨hEU (Subgroup.mem_inf.mp hh).2, (Subgroup.mem_inf.mp hh).1⟩⟩

theorem dense (hC : GaloisRepresentationStatements.ChebotarevSplitPlaces₂) : GaloisRepresentationStatements.Dense := by
  intro L _ _ p _ N J _ σ hσ Z D g hg
  obtain ⟨M, hMf, hM⟩ := cont_small L σ hσ D
  obtain ⟨w, φ, hwZ, hsp, hfr, hgφ⟩ := hC L Z g⁻¹ (inv_mem hg) M hMf
  have hφL : φ ∈ Gal L := by
    obtain ⟨P, -, hP⟩ := hfr
    exact hP.1
  have hh : φ⁻¹ * g⁻¹ ∈ Gal L ⊓ Gal M := by
    refine Subgroup.mem_inf.mpr ⟨mul_mem (inv_mem hφL) (inv_mem hg), ?_⟩
    rw [inv_inv] at hgφ
    have h2 := inv_mem hgφ
    rwa [mul_inv_rev] at h2
  have he : φ⁻¹ = (φ⁻¹ * g⁻¹) * g := by rw [inv_mul_cancel_right]
  refine ⟨w, φ, hwZ, hsp, hfr, fun i => ?_⟩
  rw [he, gen_mul (hσ i).1 (Subgroup.mem_inf.mp hh).1 hg, Units.val_mul]
  exact tr_bound _ _ _ (pow_nonneg (norm_nonneg _) D) (hM _ hh i) (gen_le (σ i) g)
end FrobeniusTraceDensity
end Classicality
end
end
