import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormal
import Mathlib.RingTheory.Etale.QuasiFinite
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Etale.HenselianSectionLifting
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
universe u
namespace IwahoriModel
namespace RankOneFiniteExtension
open TensorProduct CategoryTheory AlgebraicGeometry

theorem bij_of_away {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (s : A) (hs : s ≠ 0) (hn : IsIntegrallyClosedIn A (Localization.Away s))
    (ht : IsSMulRegular B (algebraMap A B s))
    (h : Function.Bijective (Localization.awayMap (algebraMap A B) s)) : Function.Bijective (algebraMap A B) := by
  have hinj : Function.Injective (algebraMap A (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  have hc : ∀ a : A, Localization.awayMap (algebraMap A B) s (algebraMap A _ a) =
      algebraMap B (Localization.Away (algebraMap A B s)) (algebraMap A B a) := fun a =>
    IsLocalization.map_eq _ _
  have hfi : Function.Injective (algebraMap A B) := fun a b hab => hinj (h.1 (by rw [hc, hc, hab]))
  refine ⟨hfi, fun b => ?_⟩
  obtain ⟨x, hx⟩ := h.2 (algebraMap B _ b)
  obtain ⟨⟨a, _, ⟨n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) x
  rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk', IsLocalization.mk'_eq_iff_eq_mul,
    ← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers (algebraMap A B s))] at hx
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := hx
  have he : algebraMap A B a = algebraMap A B (s ^ n) * b := by
    have := (ht.pow m).eq_iff.mp (by simpa [smul_eq_mul] using hm)
    simpa [mul_comm] using this
  obtain ⟨p, hp, hpb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
  have h1 : Polynomial.aeval (algebraMap A B a) (Polynomial.scaleRoots p (s ^ n)) = 0 := by
    rw [he]; exact Polynomial.scaleRoots_aeval_eq_zero (by rwa [Polynomial.aeval_def])
  have h2 : Polynomial.aeval a (Polynomial.scaleRoots p (s ^ n)) = 0 := by
    apply hfi; rw [← Polynomial.aeval_algebraMap_apply, h1, map_zero]
  let L := Localization.Away s
  have : Nontrivial L := hinj.nontrivial
  let c : L := IsLocalization.mk' L a (⟨s ^ n, n, rfl⟩ : Submonoid.powers s)
  have hcs : algebraMap A L (s ^ n) * c = algebraMap A L a := by
    rw [mul_comm]; exact IsLocalization.mk'_spec L a (⟨s ^ n, n, rfl⟩ : Submonoid.powers s)
  have hs' : IsUnit (algebraMap A L (s ^ n)) :=
    IsLocalization.map_units L (⟨s ^ n, n, rfl⟩ : Submonoid.powers s)
  have h3 : Polynomial.eval₂ (algebraMap A L) c p = 0 := by
    have := Polynomial.scaleRoots_eval₂_mul (p := p) (algebraMap A L) c (s ^ n)
    rw [hcs, ← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply, h2, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (hs'.pow _).ne_zero
  obtain ⟨y, hy⟩ := (IsIntegrallyClosedIn.isIntegral_iff (R := A) (A := L)).mp ⟨p, hp, h3⟩
  have hay : a = s ^ n * y := by
    apply hinj
    rw [map_mul, hy, hcs]
  refine ⟨y, (ht.pow n).eq_iff.mp ?_⟩
  simp only [smul_eq_mul, ← map_pow, ← map_mul, ← hay, he]

theorem algebraMap_bijective_of_unique_point {R S Ω : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] [Module.Finite R S]
    [Algebra.Etale R S] [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] (h1 : Nonempty (S →ₐ[R] Ω))
    (h2 : Subsingleton (S →ₐ[R] Ω)) : Function.Bijective (algebraMap R S) := by
  have hn : ∃ n, Nonempty ((Ω ⊗[R] S) ≃ₐ[Ω] (Fin n → Ω)) :=
    Algebra.IsFiniteSplit.nonempty_algEquiv_fun Ω (Ω ⊗[R] S)
  obtain ⟨n, ⟨e⟩⟩ := hn
  have hsub : Subsingleton ((Ω ⊗[R] S) →ₐ[Ω] Ω) := ⟨fun f g => Algebra.TensorProduct.ext
    (Subsingleton.elim _ _) (h2.elim _ _)⟩
  have hne : Nonempty ((Ω ⊗[R] S) →ₐ[Ω] Ω) :=
    ⟨Algebra.TensorProduct.lift (Algebra.ofId Ω Ω) (Classical.choice h1) fun _ _ => Commute.all _ _⟩
  have hn1 : n = 1 := by
    rcases Nat.lt_trichotomy n 1 with h | h | h
    · obtain rfl : n = 0 := by omega
      obtain ⟨f⟩ := hne
      have := congrArg (fun v => f (e.symm v)) (Subsingleton.elim (1 : Fin 0 → Ω) 0)
      simp only [map_one, map_zero] at this
      exact (one_ne_zero this).elim
    · exact h
    · have := hsub.elim ((Pi.evalAlgHom Ω (fun _ : Fin n => Ω) ⟨0, by omega⟩).comp e.toAlgHom)
        ((Pi.evalAlgHom Ω (fun _ : Fin n => Ω) ⟨1, h⟩).comp e.toAlgHom)
      have h3 := congrArg (fun f => f (e.symm (Pi.single ⟨0, by omega⟩ 1))) this
      simp at h3
  have : Module.FinitePresentation R S := .of_finite_of_finitePresentation R S
  apply Module.algebraMap_bijective_of_rankAtStalk
  funext p
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum Ω) := inferInstance
  have hc : Module.rankAtStalk (R := R) S p = Module.rankAtStalk (R := R) S (x.comap (algebraMap R Ω)) :=
    (Module.isLocallyConstant_rankAtStalk (R := R) (M := S)).apply_eq_of_preconnectedSpace _ _
  rw [Pi.one_apply, hc, ← Module.rankAtStalk_baseChange, Module.rankAtStalk_eq_finrank_of_free,
    e.toLinearEquiv.finrank_eq, Module.finrank_fin_fun, hn1]
  rfl

theorem bij_core {A B Ω : Type u} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Field Ω] [IsAlgClosed Ω] [Algebra A Ω] (O : Subalgebra A Ω)
    (hO : ∀ x : Ω, IsIntegral A x → x ∈ O) (s : A) (hs : s ≠ 0)
    (hn : IsIntegrallyClosedIn A (Localization.Away s)) (hsΩ : algebraMap A Ω s ≠ 0)
    (ht : IsSMulRegular B (algebraMap A B s)) (he : (Localization.awayMap (algebraMap A B) s).Etale)
    (h1 : Nonempty (B →ₐ[A] O)) (h2 : Subsingleton (B →ₐ[A] O)) : Function.Bijective (algebraMap A B) := by
  apply bij_of_away s hs hn ht
  let A' := Localization.Away s
  let B' := Localization.Away (algebraMap A B s)
  let φ : A' →+* B' := Localization.awayMap (algebraMap A B) s
  have : IsDomain A' := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  let _ : Algebra A' B' := φ.toAlgebra
  have : Algebra.Etale A' B' := he
  have : Module.Finite A' B' := RingHom.localization_away_map_finite A B A' B' (algebraMap A B) s
    (RingHom.finite_algebraMap.mpr inferInstance)
  have hu : IsUnit (algebraMap A Ω s) := hsΩ.isUnit
  let lamA : A' →+* Ω := IsLocalization.Away.lift s hu
  let _ : Algebra A' Ω := lamA.toAlgebra
  have hφ : ∀ a : A, φ (algebraMap A A' a) = algebraMap B B' (algebraMap A B a) := fun a =>
    IsLocalization.map_eq _ _
  let res : (B' →ₐ[A'] Ω) → (B →ₐ[A] Ω) := fun h =>
    { toRingHom := h.toRingHom.comp (algebraMap B B')
      commutes' := fun a => by
        change h (algebraMap B B' (algebraMap A B a)) = _
        rw [← hφ]
        exact (h.commutes (algebraMap A A' a)).trans (IsLocalization.Away.lift_eq s hu a) }
  have hint : ∀ (k : B →ₐ[A] Ω) (b : B), k b ∈ O := fun k b =>
    hO _ ((Algebra.IsIntegral.isIntegral (R := A) b).map k)
  have hres : Function.Injective res := by
    intro h h' hh
    have : h.toRingHom = h'.toRingHom :=
      IsLocalization.ringHom_ext (Submonoid.powers (algebraMap A B s))
        (congrArg (fun k : B →ₐ[A] Ω => k.toRingHom) hh)
    exact AlgHom.ext fun x => congrArg (fun k : B' →+* Ω => k x) this
  apply algebraMap_bijective_of_unique_point (Ω := Ω)
  · obtain ⟨g⟩ := h1
    let k : B →ₐ[A] Ω := O.val.comp g
    have hk : IsUnit (k (algebraMap A B s)) := by rw [k.commutes]; exact hu
    refine ⟨{ toRingHom := IsLocalization.Away.lift (algebraMap A B s) hk, commutes' := fun r => ?_ }⟩
    have : (IsLocalization.Away.lift (algebraMap A B s) hk).comp φ = lamA :=
      IsLocalization.ringHom_ext (Submonoid.powers s) (RingHom.ext fun a => by
        simp only [RingHom.comp_apply, hφ, IsLocalization.Away.lift_eq, lamA]
        exact k.commutes a)
    exact congrArg (fun m : A' →+* Ω => m r) this
  · refine ⟨fun h h' => hres ?_⟩
    have := h2.elim ((res h).codRestrict O (hint _)) ((res h').codRestrict O (hint _))
    exact AlgHom.ext fun b => congrArg (fun m : B →ₐ[A] O => (m b : Ω)) this

theorem bij_loc {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R) [p.IsPrime] (P : Ideal S)
    [P.IsPrime] (hP : p = P.comap (algebraMap R S))
    (h : Function.Bijective (algebraMap (Localization.AtPrime p)
      (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)))) :
    Function.Bijective (Localization.localRingHom p P (algebraMap R S) hP) := by
  let M := Algebra.algebraMapSubmonoid S p.primeCompl
  let T := Localization M
  let e : Localization.AtPrime p ≃+* T := RingEquiv.ofBijective _ h
  have hMP : M ≤ P.primeCompl := by
    rintro _ ⟨r, hr, rfl⟩ hm
    exact hr (by rw [hP]; exact hm)
  have : IsLocalRing T := e.isLocalRing
  have hunit : ∀ t : P.primeCompl, IsUnit (algebraMap S T t) := by
    intro ⟨t, ht⟩
    by_contra hu
    let ψ := algebraMap (Localization.AtPrime p) T
    have hsur : Function.Surjective ψ := h.2
    have hdisj : Disjoint (M : Set S) (P : Set S) :=
      Set.disjoint_left.mpr fun x hx hxP => hMP hx hxP
    let P' := P.map (algebraMap S T)
    have hP' : P'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M T P ‹_› hdisj
    have hcP' : P'.comap (algebraMap S T) = P := IsLocalization.under_map_of_isPrime_disjoint M T ‹_› hdisj
    have h0 : P'.comap ψ = IsLocalRing.maximalIdeal _ := by
      have hc : (P'.comap ψ).comap (algebraMap R (Localization.AtPrime p)) = p := by
        rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq R S T,
          ← Ideal.comap_comap, hcP', hP]
      rw [← IsLocalization.map_under p.primeCompl (Localization.AtPrime p) (P'.comap ψ)]
      change Ideal.map _ (Ideal.comap _ _) = _
      rw [hc, Localization.AtPrime.map_eq_maximalIdeal]
    have h1 : (IsLocalRing.maximalIdeal T).comap ψ = IsLocalRing.maximalIdeal _ :=
      IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective ψ hsur)
    have hPm : P' = IsLocalRing.maximalIdeal T := by
      rw [← Ideal.map_comap_of_surjective ψ hsur P', h0, ← h1, Ideal.map_comap_of_surjective ψ hsur]
    have : algebraMap S T t ∈ P' := hPm ▸ (IsLocalRing.mem_maximalIdeal _).mpr hu
    exact ht (hcP' ▸ this)
  have : IsLocalization P.primeCompl T :=
    { map_units := hunit
      surj := fun z => by
        obtain ⟨⟨x, m⟩, hx⟩ := IsLocalization.surj M z
        exact ⟨⟨x, ⟨m, hMP m.2⟩⟩, hx⟩
      exists_of_eq := fun {x y} hxy => by
        obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M T).mp hxy
        exact ⟨⟨c, hMP c.2⟩, hc⟩ }
  let φ : T ≃+* Localization.AtPrime P :=
    (IsLocalization.algEquiv P.primeCompl T (Localization.AtPrime P)).toRingEquiv
  have hcomp : Localization.localRingHom p P (algebraMap R S) hP = (φ.toRingHom.comp e.toRingHom) := by
    apply IsLocalization.ringHom_ext p.primeCompl
    ext r
    rw [RingHom.comp_apply, Localization.localRingHom_to_map, RingHom.comp_apply, RingHom.comp_apply]
    change _ = φ (algebraMap (Localization.AtPrime p) T (algebraMap R _ r))
    rw [← IsScalarTower.algebraMap_apply R (Localization.AtPrime p) T, IsScalarTower.algebraMap_apply R S T]
    exact ((IsLocalization.algEquiv P.primeCompl T (Localization.AtPrime P)).commutes _).symm
  rw [hcomp]
  exact (e.trans φ).bijective

theorem iso_stalk_of_bij {X Y : Scheme.{u}} (f : X ⟶ Y) {x : X} (U : Y.Opens) (hU : IsAffineOpen U) (V : X.Opens)
    (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V)
    (h : Function.Bijective (Localization.localRingHom _ _ (f.appLE U V hVU).hom
      congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hx).1).symm)) : IsIso (f.stalkMap x) := by
  have e := IsAffineOpen.arrowStalkMapIso f U hU V hV hVU hx
  have : IsIso (CommRingCat.ofHom (Localization.localRingHom _ _ (f.appLE U V hVU).hom
      congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hx).1).symm)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr h
  exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff e).mpr this

end RankOneFiniteExtension
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
universe u
namespace IwahoriModel
namespace RankOneFiniteExtension

def locStalkEquiv {U : Scheme.{u}} (W : U.Opens) (hW : IsAffineOpen W) (x : U) (hx : x ∈ W) :
    Localization.AtPrime (hW.primeIdealOf ⟨x, hx⟩).asIdeal ≃+* U.presheaf.stalk x := by
  letI := TopCat.Presheaf.algebra_section_stalk U.presheaf (⟨x, hx⟩ : W)
  have := hW.isLocalization_stalk ⟨x, hx⟩
  exact (IsLocalization.algEquiv (hW.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl _
    (U.presheaf.stalk (⟨x, hx⟩ : W))).toRingEquiv

theorem norm_loc {U : Scheme.{u}} {R0 : Type u} [CommRing R0] [IsDomain R0] [IsIntegrallyClosed R0]
    (h : U ⟶ Spec (CommRingCat.of R0)) [Smooth h] (W : U.Opens) (hW : IsAffineOpen W) (x : U) (hx : x ∈ W) :
    IsDomain (Localization.AtPrime (hW.primeIdealOf ⟨x, hx⟩).asIdeal) ∧
      IsIntegrallyClosed (Localization.AtPrime (hW.primeIdealOf ⟨x, hx⟩).asIdeal) := by
  let e := (Scheme.ΓSpecIso (.of R0)).commRingCatIsoToRingEquiv
  have : IsDomain Γ(Spec (CommRingCat.of R0), ⊤) := e.toMulEquiv.isDomain
  have : IsIntegrallyClosed Γ(Spec (CommRingCat.of R0), ⊤) := IsIntegrallyClosed.of_equiv e.symm
  obtain ⟨h1, h2⟩ := Smooth.isDomain_and_isIntegrallyClosed_stalk h x
  let e' := locStalkEquiv W hW x hx
  exact ⟨e'.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv e'.symm⟩

theorem fin_loc {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S] (p : Ideal R) [p.IsPrime] :
    Module.Finite (Localization.AtPrime p) (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)) := by
  infer_instance

theorem isDiscreteValuationRing_ow {k : CharactersWithLocalConditions.Fld} [NumberField k] (w : AutomorphyLiftingStatement.Pl k) : IsDiscreteValuationRing (UnitarySimilitudeShimura.LocalizedIntegers w) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 k) w.ne_bot _

theorem isIntegrallyClosedIn_away {A : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] (s : A) (hs : s ≠ 0) :
    IsIntegrallyClosedIn A (Localization.Away s) := by
  have hM : Submonoid.powers s ≤ nonZeroDivisors A := powers_le_nonZeroDivisors_of_noZeroDivisors hs
  let K := FractionRing A
  have hu : IsUnit (algebraMap A K s) :=
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hM (Submonoid.mem_powers s))).isUnit
  let φ : Localization.Away s →ₐ[A] K :=
    { toRingHom := IsLocalization.Away.lift s hu
      commutes' := fun a => IsLocalization.Away.lift_eq s hu a }
  rw [isIntegrallyClosedIn_iff]
  refine ⟨IsLocalization.injective _ hM, fun {x} hx => ?_⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.map φ)
  obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) x
  have h1 : φ (IsLocalization.mk' _ a t) * algebraMap A K t = algebraMap A K a := by
    rw [← φ.commutes, ← φ.commutes, ← map_mul, IsLocalization.mk'_spec]
  have h2 : y * t = a := by
    apply IsFractionRing.injective A K
    rw [map_mul, hy]
    exact h1
  refine ⟨y, ?_⟩
  rw [← h2]
  exact (IsLocalization.mk'_mul_cancel_right y t).symm

theorem reg_flat {O B : Type u} [CommRing O] [IsDomain O] [CommRing B] [Algebra O B] [Module.Flat O B] {π : O}
    (hπ : π ≠ 0) : IsSMulRegular B (algebraMap O B π) := by
  have := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) (mem_nonZeroDivisors_of_ne_zero hπ)
  intro x y h
  apply this
  simpa [Algebra.smul_def] using h

theorem pts_ring {R S T Ω : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing T] [Field Ω]
    (p : Ideal R) [p.IsPrime] (lam : R →+* T) (hl : ∀ r : R, r ∉ p → IsUnit (lam r)) (ι : T →+* Ω)
    (hι : Function.Injective ι) (hic : ∀ x : Ω, (letI := ι.toAlgebra; IsIntegral T x) → x ∈ ι.range) (r0 : R)
    (hr0 : ι (lam r0) ≠ 0) (h1 : letI := lam.toAlgebra; Nonempty (S →ₐ[R] T))
    (h2 : letI := lam.toAlgebra; Subsingleton (S →ₐ[R] T)) :
    ∃ (_ : Algebra (Localization.AtPrime p) Ω) (O : Subalgebra (Localization.AtPrime p) Ω),
      (∀ x : Ω, IsIntegral (Localization.AtPrime p) x → x ∈ O) ∧
      algebraMap (Localization.AtPrime p) Ω (algebraMap R (Localization.AtPrime p) r0) ≠ 0 ∧
      Nonempty (Localization (Algebra.algebraMapSubmonoid S p.primeCompl) →ₐ[Localization.AtPrime p] O) ∧
      Subsingleton (Localization (Algebra.algebraMapSubmonoid S p.primeCompl) →ₐ[Localization.AtPrime p] O) := by
  let Ap := Localization.AtPrime p
  let Bp := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  have hl' : ∀ y : p.primeCompl, IsUnit (lam y) := fun y => hl y y.2
  let lA : Ap →+* T := IsLocalization.lift hl'
  have hlA : ∀ r, lA (algebraMap R Ap r) = lam r := IsLocalization.lift_eq hl'
  letI : Algebra Ap T := lA.toAlgebra
  letI : Algebra T Ω := ι.toAlgebra
  letI : Algebra Ap Ω := (ι.comp lA).toAlgebra
  letI : Algebra R T := lam.toAlgebra
  have : IsScalarTower Ap T Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ιA : T →ₐ[Ap] Ω := IsScalarTower.toAlgHom Ap T Ω
  refine ⟨inferInstance, ιA.range, fun x hx => ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := hic x (hx.tower_top)
    exact ⟨t, rfl⟩
  · show ι (lA (algebraMap R Ap r0)) ≠ 0
    rw [hlA]; exact hr0
  · obtain ⟨φ⟩ := h1
    have hu : ∀ y : Algebra.algebraMapSubmonoid S p.primeCompl, IsUnit (φ y) := by
      rintro ⟨_, r, hr, rfl⟩
      rw [φ.commutes]
      exact hl r hr
    let φB : Bp →+* T := IsLocalization.lift hu
    have hφB : ∀ x : Ap, φB (algebraMap Ap Bp x) = algebraMap Ap T x := by
      intro x
      have : φB.comp (algebraMap Ap Bp) = lA := by
        apply IsLocalization.ringHom_ext p.primeCompl
        ext r
        simp only [RingHom.comp_apply]
        rw [← IsScalarTower.algebraMap_apply R Ap Bp, IsScalarTower.algebraMap_apply R S Bp,
          IsLocalization.lift_eq]
        exact (φ.commutes r).trans (hlA r).symm
      exact RingHom.congr_fun this x
    let φA : Bp →ₐ[Ap] T := { toRingHom := φB, commutes' := hφB }
    exact ⟨(ιA.comp φA).codRestrict ιA.range fun b => ⟨φA b, rfl⟩⟩
  · refine ⟨fun h h' => ?_⟩
    let e := AlgEquiv.ofInjective ιA hι
    have hR : ∀ r : R, algebraMap S Bp (algebraMap R S r) = algebraMap Ap Bp (algebraMap R Ap r) := fun r => by
      rw [← IsScalarTower.algebraMap_apply R S Bp, ← IsScalarTower.algebraMap_apply R Ap Bp]
    let res : (Bp →ₐ[Ap] ιA.range) → (S →ₐ[R] T) := fun k =>
      { toRingHom := (e.symm.toAlgHom.comp k).toRingHom.comp (algebraMap S Bp)
        commutes' := fun r => by
          show e.symm (k (algebraMap S Bp (algebraMap R S r))) = lam r
          rw [hR, k.commutes, e.symm.commutes]
          exact hlA r }
    have h3 := h2.elim (res h) (res h')
    have hk : (e.symm.toAlgHom.comp h).toRingHom = (e.symm.toAlgHom.comp h').toRingHom :=
      IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid S p.primeCompl)
        (congrArg (fun m : S →ₐ[R] T => m.toRingHom) h3)
    ext b
    have h4 := RingHom.congr_fun hk b
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply] at h4
    exact congrArg Subtype.val (e.symm.injective h4)

end RankOneFiniteExtension
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain UnitarySimilitudeShimura
noncomputable section
universe u
namespace IwahoriModel
namespace RankOneFiniteExtension

theorem etale_baseChange_over_open {Z X U Y Y' : Scheme.{0}} (f : X ⟶ Y) (j : Y' ⟶ Y) [IsOpenImmersion j] (q : Z ⟶ X) (g : U ⟶ X)
    (h : Etale (pullback.map (q ≫ f) j f j q (𝟙 _) (𝟙 _) (by simp) (by simp))) :
    Etale (((pullback.snd q g) ⁻¹ᵁ ((g ≫ f) ⁻¹ᵁ j.opensRange)).ι ≫ pullback.snd q g) := by
  set Uπ := (g ≫ f) ⁻¹ᵁ j.opensRange with hUπ
  have e1 : Etale (pullback.snd q (pullback.fst f j)) := by
    have : pullback.snd q (pullback.fst f j) = (pullbackRightPullbackFstIso f j q).hom ≫
        pullback.map (q ≫ f) j f j q (𝟙 _) (𝟙 _) (by simp) (by simp) := by
      apply pullback.hom_ext
      all_goals simp only [pullback.map]
      · rw [Category.assoc, pullback.lift_fst, pullbackRightPullbackFstIso_hom_fst_assoc]
        exact pullback.condition.symm
      · rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullbackRightPullbackFstIso_hom_snd]
    rw [this]; infer_instance
  have hr : Set.range (Uπ.ι ≫ g ≫ f) ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    exact x.2
  let ℓ0 : Uπ.toScheme ⟶ Y' := IsOpenImmersion.lift j (Uπ.ι ≫ g ≫ f) hr
  let ℓ : Uπ.toScheme ⟶ pullback f j := pullback.lift (Uπ.ι ≫ g) ℓ0 (by simp [ℓ0, IsOpenImmersion.lift_fac])
  have e2 : Etale (pullback.snd q (Uπ.ι ≫ g)) := by
    have : Uπ.ι ≫ g = ℓ ≫ pullback.fst f j := (pullback.lift_fst _ _ _).symm
    rw [this, ← pullbackLeftPullbackSndIso_inv_snd_snd q (pullback.fst f j) ℓ]
    infer_instance
  have e3 : Etale (pullback.snd q g ∣_ Uπ) := by
    have : pullback.snd q g ∣_ Uπ = (pullbackRestrictIsoRestrict (pullback.snd q g) Uπ).inv ≫
        (pullbackLeftPullbackSndIso q g Uπ.ι).hom ≫ pullback.snd q (Uπ.ι ≫ g) := by
      rw [pullbackLeftPullbackSndIso_hom_snd, Iso.eq_inv_comp, pullbackRestrictIsoRestrict_hom_morphismRestrict]
    rw [this]; infer_instance
  rw [← morphismRestrict_ι]
  infer_instance

section
variable {k : Fld} [NumberField k] (w : HeightOneSpectrum (𝓞 k))
def localRingAlgebraField : Algebra (LocalizedIntegers w) k := (LocalizedIntegers.toK w).toAlgebra

theorem toK_algebraMap₂ (a : 𝓞 k) : LocalizedIntegers.toK w (algebraMap _ _ a) = algebraMap (𝓞 k) k a := IsLocalization.lift_eq _ _

theorem isLocalization_away_of_irreducible₂ (ϖ : LocalizedIntegers w) (hϖ : Irreducible ϖ) : @IsLocalization.Away (LocalizedIntegers w) _ ϖ k _ (localRingAlgebraField w) := by
  have := isDiscreteValuationRing_ow w
  letI := localRingAlgebraField w
  haveI : IsScalarTower (𝓞 k) (LocalizedIntegers w) k := IsScalarTower.of_algebraMap_eq fun a => (toK_algebraMap₂ w a).symm
  haveI : IsFractionRing (LocalizedIntegers w) k :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization w.asIdeal.primeCompl (LocalizedIntegers w) k
  have inj : Function.Injective (algebraMap (LocalizedIntegers w) k) := IsFractionRing.injective (LocalizedIntegers w) k
  refine ⟨fun ⟨_, n, rfl⟩ => ?_, fun z => ?_, fun {x y} h => ⟨1, by rw [inj h]⟩⟩
  · refine IsUnit.mk0 _ fun h => ?_
    exact pow_ne_zero n hϖ.ne_zero (inj (h.trans (map_zero _).symm))
  · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := LocalizedIntegers w) z
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hb) hϖ
    refine ⟨⟨a * ↑u⁻¹, ⟨ϖ ^ n, n, rfl⟩⟩, ?_⟩
    have hu : algebraMap (LocalizedIntegers w) k u ≠ 0 := fun h => u.ne_zero (inj (h.trans (map_zero _).symm))
    have hn : algebraMap (LocalizedIntegers w) k (ϖ ^ n) ≠ 0 := fun h =>
      pow_ne_zero n hϖ.ne_zero (inj (h.trans (map_zero _).symm))
    have hu' : algebraMap (LocalizedIntegers w) k u * algebraMap (LocalizedIntegers w) k ↑u⁻¹ = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    simp only [map_mul]
    rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hu hn)]
    linear_combination (-(algebraMap (LocalizedIntegers w) k a) * algebraMap (LocalizedIntegers w) k (ϖ ^ n)) * hu'

theorem isOpenImmersion_toK (ϖ : LocalizedIntegers w) (hϖ : Irreducible ϖ) : IsOpenImmersion (spectrumMap₂ (LocalizedIntegers.toK w)) := by
  letI := localRingAlgebraField w
  haveI := isLocalization_away_of_irreducible₂ w ϖ hϖ
  exact IsOpenImmersion.of_isLocalization (S := k) ϖ

set_option backward.isDefEq.respectTransparency.types false in
theorem range_toK (ϖ : LocalizedIntegers w) (hϖ : Irreducible ϖ) :
    haveI := isOpenImmersion_toK w ϖ hϖ
    (spectrumMap₂ (LocalizedIntegers.toK w)).opensRange = PrimeSpectrum.basicOpen ϖ := by
  letI := localRingAlgebraField w
  haveI := isLocalization_away_of_irreducible₂ w ϖ hϖ
  rw [SetLike.ext'_iff]
  exact PrimeSpectrum.localization_away_comap_range k ϖ

end

theorem geo_uniq {X Y : Scheme.{u}} (f : X ⟶ Y) (K : Type u) [Field K] (vb : Spec (.of K) ⟶ X)
    (hpt : ∀ x : X, f x = f (vb (IsLocalRing.closedPoint K)) → x = vb (IsLocalRing.closedPoint K))
    (hpi : (f.residueFieldMap (vb (IsLocalRing.closedPoint K))).hom.IsPurelyInseparable) :
    ∀ b : Spec (.of K) ⟶ X, b ≫ f = vb ≫ f → b = vb := by
  intro b hg
  symm
  obtain ⟨e, h⟩ := Scheme.SpecToEquivOfField_eq_iff.mp congr((Y.SpecToEquivOfField K) $(hg.symm))
  apply (X.SpecToEquivOfField K).injective
  simp only [Scheme.SpecToEquivOfField_apply_fst, Scheme.SpecToEquivOfField_apply_snd] at e h
  have e' : f (vb (IsLocalRing.closedPoint K)) = f (b (IsLocalRing.closedPoint K)) := e
  have h' : f.residueFieldMap (vb (IsLocalRing.closedPoint K)) ≫
      Scheme.descResidueField (Scheme.stalkClosedPointTo vb) =
      (Y.residueFieldCongr e').hom ≫ f.residueFieldMap (b (IsLocalRing.closedPoint K)) ≫
      Scheme.descResidueField (Scheme.stalkClosedPointTo b) := by
    rw [← Scheme.descResidueField_stalkClosedPointTo_comp, ← Scheme.descResidueField_stalkClosedPointTo_comp]
    exact h
  clear h
  have hx : vb (IsLocalRing.closedPoint K) = b (IsLocalRing.closedPoint K) :=
    (hpt _ e'.symm).symm
  rw [← f.residueFieldMap_congr'_assoc hx, CommRingCat.hom_ext_iff] at h'
  rw [Scheme.SpecToEquivOfField_eq_iff]
  let x := vb (IsLocalRing.closedPoint K)
  have hfx := hpi
  algebraize [(f.residueFieldMap (vb (IsLocalRing.closedPoint K))).hom]
  refine ⟨hx, CommRingCat.hom_ext ?_⟩
  exact IsPurelyInseparable.injective_comp_algebraMap
    (Y.residueField (f x)) (X.residueField x) _ h'

end RankOneFiniteExtension
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open IwahoriModel (Rank)
variable [Rank]
open TensorProduct
noncomputable section
namespace IwahoriModel
namespace RankOneFiniteExtension

theorem tens_ext {R A B K : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [CommRing K] (f g : A ⊗[R] B →+* K) (h1 : ∀ a, f (a ⊗ₜ 1) = g (a ⊗ₜ 1))
    (h2 : ∀ b, f (1 ⊗ₜ b) = g (1 ⊗ₜ b)) : f = g := by
  refine RingHom.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have : a ⊗ₜ[R] b = (a ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [this, map_mul, map_mul, h1, h2]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

def residueFieldLift {R K : Type} [CommRing R] [Field K] (I : Ideal R) [I.IsPrime] (φ : R →+* K)
    (h : RingHom.ker φ = I) : I.ResidueField →+* K :=
  Ideal.ResidueField.lift I φ (h ▸ le_rfl) (fun x hx => by
    simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
    refine isUnit_iff_ne_zero.mpr fun h0 => hx ?_
    rw [← h]; exact RingHom.mem_ker.mpr h0)

theorem residueFieldLift_algebraMap {R K : Type} [CommRing R] [Field K] (I : Ideal R) [I.IsPrime] (φ : R →+* K)
    (h : RingHom.ker φ = I) (r : R) : residueFieldLift I φ h (algebraMap R _ r) = φ r :=
  Ideal.ResidueField.lift_algebraMap _ _ _ _ _

theorem etStageTwo {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S] {K : Type} [Field K]
    (χ : S →+* K)
    (hpi : ∀ χ' : S →+* K, χ'.comp (algebraMap R S) = χ.comp (algebraMap R S) →
      RingHom.ker χ' = RingHom.ker χ → χ' = χ) :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (e : R' ⊗[R] S)
      (_ : IsIdempotentElem e) (_ : Module.Finite R' (Localization.Away e)) (χ2 : R' ⊗[R] S →+* K),
      χ2.comp Algebra.TensorProduct.includeRight.toRingHom = χ ∧ χ2 e ≠ 0 ∧
      ∀ χ' : R' ⊗[R] S →+* K, χ'.comp Algebra.TensorProduct.includeLeftRingHom =
        χ2.comp Algebra.TensorProduct.includeLeftRingHom → χ' e ≠ 0 → χ' = χ2 := by
  set φ0 := χ.comp (algebraMap R S) with hφ0
  set q := RingHom.ker χ
  set p := RingHom.ker φ0
  haveI : p.IsPrime := RingHom.ker_isPrime φ0
  haveI : q.IsPrime := RingHom.ker_isPrime χ
  haveI : q.LiesOver p := ⟨(RingHom.comap_ker χ (algebraMap R S)).symm⟩
  obtain ⟨R', _, _, _, P, _, _, e, he, P', _, _, hP'q, heP', hbij, hfin, huniq⟩ :=
    Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq p q
  let eP := RingEquiv.ofBijective _ hbij
  let ρ := residueFieldLift p φ0 rfl
  let ψ : R' →+* K := (ρ.comp eP.symm.toRingHom).comp (algebraMap R' P.ResidueField)
  have hψ : ∀ r, ψ (algebraMap R R' r) = φ0 r := by
    intro r
    have : algebraMap R' P.ResidueField (algebraMap R R' r) = eP (algebraMap R p.ResidueField r) := by
      simp [eP]
      exact (IsScalarTower.algebraMap_apply R R' P.ResidueField r).symm
    simp only [ψ, RingHom.comp_apply, this, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply, ρ, residueFieldLift_algebraMap]
  have kψ : RingHom.ker ψ = P := by
    rw [RingHom.ker_comp_of_injective _ (ρ.comp eP.symm.toRingHom).injective,
      Ideal.ker_algebraMap_residueField]
  letI : Algebra R K := φ0.toAlgebra
  let ψA : R' →ₐ[R] K := { ψ with commutes' := hψ }
  let χA : S →ₐ[R] K := { χ with commutes' := fun r => rfl }
  let χ2 : R' ⊗[R] S →+* K :=
    (Algebra.TensorProduct.lift ψA χA (fun _ _ => Commute.all _ _)).toRingHom
  have h2L : χ2.comp Algebra.TensorProduct.includeLeftRingHom = ψ := by
    ext x; simp [χ2, ψA]
  have h2R : χ2.comp Algebra.TensorProduct.includeRight.toRingHom = χ := by
    ext x; simp [χ2, χA]
  have key : ∀ χ' : R' ⊗[R] S →+* K, χ'.comp Algebra.TensorProduct.includeLeftRingHom = ψ →
      (RingHom.ker χ').LiesOver P := by
    intro χ' h
    refine ⟨?_⟩
    rw [← kψ, ← h, ← RingHom.comap_ker]; rfl
  have k2 : RingHom.ker χ2 = P' := by
    haveI := key χ2 h2L
    haveI := RingHom.ker_isPrime χ2
    apply Ideal.eq_of_comap_eq_comap_of_bijective_residueFieldMap hbij
    rw [hP'q, RingHom.comap_ker]
    exact congrArg RingHom.ker h2R
  refine ⟨R', inferInstance, inferInstance, inferInstance, e, he, hfin, χ2, h2R, ?_, ?_⟩
  · intro h0; exact heP' (k2 ▸ RingHom.mem_ker.mpr h0)
  · intro χ' hL he'
    rw [h2L] at hL
    haveI := key χ' hL
    haveI := RingHom.ker_isPrime χ'
    have k' : RingHom.ker χ' = P' := huniq _ inferInstance inferInstance fun hm => he' (RingHom.mem_ker.mp hm)
    have hR : χ'.comp Algebra.TensorProduct.includeRight.toRingHom = χ := by
      apply hpi
      · ext r
        have h3 : ((1 : R') ⊗ₜ[R] algebraMap R S r) = Algebra.TensorProduct.includeLeftRingHom
            (algebraMap R R' r) := by
          show _ = algebraMap R R' r ⊗ₜ[R] (1 : S)
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
        show χ' ((1 : R') ⊗ₜ[R] algebraMap R S r) = φ0 r
        rw [h3, ← RingHom.comp_apply χ', hL, hψ]
      · rw [← RingHom.comap_ker, k', ← hP'q]
    apply tens_ext
    · intro a
      exact (RingHom.congr_fun hL a).trans (RingHom.congr_fun h2L a).symm
    · intro b
      exact (RingHom.congr_fun hR b).trans (RingHom.congr_fun h2R b).symm

theorem etStageOne {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B] {K : Type} [Field K]
    [IsAlgClosed K] (β : B →+* K) :
    ∃ (R1 : Type) (_ : CommRing R1) (_ : Algebra A R1) (_ : Algebra.Etale A R1) (χ1 : R1 ⊗[A] B →+* K),
      χ1.comp Algebra.TensorProduct.includeRight.toRingHom = β ∧
      ∀ χ' : R1 ⊗[A] B →+* K, χ'.comp (algebraMap R1 (R1 ⊗[A] B)) = χ1.comp (algebraMap R1 (R1 ⊗[A] B)) →
        RingHom.ker χ' = RingHom.ker χ1 → χ' = χ1 := by
  classical
  set φ := β.comp (algebraMap A B) with hφ
  set z := RingHom.ker β
  set p := RingHom.ker φ
  haveI : z.IsPrime := RingHom.ker_isPrime β
  haveI : p.IsPrime := RingHom.ker_isPrime φ
  haveI : z.LiesOver p := ⟨(RingHom.comap_ker β (algebraMap A B)).symm⟩
  letI := Localization.AtPrime.algebraOfLiesOver p z
  have hcomp : (algebraMap p.ResidueField z.ResidueField).comp (algebraMap A p.ResidueField) =
      (algebraMap B z.ResidueField).comp (algebraMap A B) := by
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply,
      IsScalarTower.algebraMap_apply A (Localization.AtPrime p) p.ResidueField,
      IsScalarTower.algebraMap_apply B (Localization.AtPrime z) z.ResidueField,
      ← IsScalarTower.algebraMap_apply A B (Localization.AtPrime z),
      IsScalarTower.algebraMap_apply A (Localization.AtPrime p) (Localization.AtPrime z)]
    exact IsLocalRing.ResidueField.algebraMap_residue _
  haveI : Module.Finite p.ResidueField z.ResidueField := inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element p.ResidueField
    (separableClosure p.ResidueField z.ResidueField)
  set a : z.ResidueField := α.1
  have hsep : IsSeparable p.ResidueField a := mem_separableClosure_iff.mp α.2
  have hLadj : separableClosure p.ResidueField z.ResidueField = IntermediateField.adjoin p.ResidueField {a} := by
    refine (IntermediateField.lift_top (K := separableClosure p.ResidueField z.ResidueField)).symm.trans ?_
    rw [← hα, IntermediateField.lift_adjoin_simple]
  set μ := minpoly p.ResidueField a
  obtain ⟨⟨b, hb⟩, hbint⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (A ⧸ p))
    (Finset.image μ.coeff (Finset.range (μ.natDegree + 1)))
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hd : algebraMap A p.ResidueField d ≠ 0 := by
    rw [Ne, Ideal.algebraMap_residueField_eq_zero, ← Ideal.Quotient.eq_zero_iff_mem]
    exact nonZeroDivisors.ne_zero hb
  let Ad := Localization.Away d
  let lam : Ad →+* p.ResidueField := IsLocalization.Away.lift d (isUnit_iff_ne_zero.mpr hd)
  have hlam : ∀ x, lam (algebraMap A Ad x) = algebraMap A p.ResidueField x := fun x =>
    IsLocalization.lift_eq _ _
  have hlifts : μ ∈ Polynomial.lifts lam := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n ≤ μ.natDegree
    · obtain ⟨y, hy⟩ := hbint (μ.coeff n) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
      obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨algebraMap A Ad a' * IsLocalization.Away.invSelf d, ?_⟩
      have h1 : lam (algebraMap A Ad d) * lam (IsLocalization.Away.invSelf d) = 1 := by
        rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
      rw [hlam] at h1
      rw [map_mul, hlam, eq_comm, ← mul_right_inj' hd]
      have hy' : algebraMap A p.ResidueField a' = algebraMap A p.ResidueField d * μ.coeff n := by
        rw [IsScalarTower.algebraMap_apply A (A ⧸ p) p.ResidueField, Ideal.Quotient.algebraMap_eq, hy,
          Algebra.smul_def, IsScalarTower.algebraMap_apply A (A ⧸ p) p.ResidueField d,
          Ideal.Quotient.algebraMap_eq]
      rw [← hy', mul_comm, mul_assoc, mul_comm _ (algebraMap A p.ResidueField d), h1, mul_one]
    · exact ⟨0, by rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]⟩
  obtain ⟨f, hfmap, -, hfmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlifts
    (minpoly.monic hsep.isIntegral)
  let P : StandardEtalePair Ad := ⟨f, hfmon, Polynomial.derivative f, ⟨1, 0, 1, by simp⟩⟩
  letI : Algebra Ad z.ResidueField := ((algebraMap p.ResidueField z.ResidueField).comp lam).toAlgebra
  have hev : ∀ g : Polynomial Ad, Polynomial.aeval a g = Polynomial.aeval a (g.map lam) := fun g => by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
  have hmap : P.HasMap a := by
    refine ⟨?_, ?_⟩
    · show Polynomial.aeval a f = 0
      rw [hev, hfmap]; exact minpoly.aeval _ _
    · show IsUnit (Polynomial.aeval a (Polynomial.derivative f))
      rw [hev, ← Polynomial.derivative_map, hfmap]
      exact isUnit_iff_ne_zero.mpr (hsep.aeval_derivative_ne_zero (minpoly.aeval _ _))
  letI : Algebra A P.Ring := ((algebraMap Ad P.Ring).comp (algebraMap A Ad)).toAlgebra
  haveI : IsScalarTower A Ad P.Ring := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.Etale A P.Ring := Algebra.Etale.comp A Ad P.Ring
  let ψ0 : P.Ring →ₐ[Ad] z.ResidueField := P.lift a hmap
  let ιz : z.ResidueField →+* K := residueFieldLift z β rfl
  have hιz : ∀ x, ιz (algebraMap B z.ResidueField x) = β x := residueFieldLift_algebraMap z β rfl
  let ψ1 : P.Ring →+* K := ιz.comp ψ0.toRingHom
  have hψ1 : ∀ x, ψ1 (algebraMap A P.Ring x) = φ x := by
    intro x
    have : ψ0 (algebraMap A P.Ring x) = algebraMap Ad z.ResidueField (algebraMap A Ad x) := by
      rw [IsScalarTower.algebraMap_apply A Ad P.Ring]; exact ψ0.commutes _
    simp only [ψ1, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, this]
    show ιz (algebraMap p.ResidueField z.ResidueField (lam (algebraMap A Ad x))) = _
    rw [hlam, ← RingHom.comp_apply (algebraMap p.ResidueField z.ResidueField), hcomp, RingHom.comp_apply, hιz]
    rfl
  letI : Algebra A K := φ.toAlgebra
  let ψA : P.Ring →ₐ[A] K := { ψ1 with commutes' := hψ1 }
  let βA : B →ₐ[A] K := { β with commutes' := fun r => rfl }
  let χ1 : P.Ring ⊗[A] B →+* K := (Algebra.TensorProduct.lift ψA βA (fun _ _ => Commute.all _ _)).toRingHom
  have h1R : χ1.comp Algebra.TensorProduct.includeRight.toRingHom = β := by ext x; simp [χ1, βA]
  have h1L : ∀ r, χ1 (r ⊗ₜ 1) = ψ1 r := fun r => by simp [χ1, ψA]
  refine ⟨P.Ring, inferInstance, inferInstance, inferInstance, χ1, h1R, ?_⟩
  intro χ' hL hker
  have hL' : ∀ r, χ' (r ⊗ₜ 1) = ψ1 r := fun r => (RingHom.congr_fun hL r).trans (h1L r)
  set β' := χ'.comp Algebra.TensorProduct.includeRight.toRingHom
  have hk : RingHom.ker β' = z := by
    rw [← RingHom.comap_ker, hker, RingHom.comap_ker, h1R]
  let ιz' : z.ResidueField →+* K := residueFieldLift z β' hk
  have hιz' : ∀ x, ιz' (algebraMap B z.ResidueField x) = β' x := residueFieldLift_algebraMap z β' hk
  have hA : ∀ x, β' (algebraMap A B x) = φ x := by
    intro x
    have : (1 : P.Ring) ⊗ₜ[A] algebraMap A B x = algebraMap A P.Ring x ⊗ₜ[A] (1 : B) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    show χ' (1 ⊗ₜ algebraMap A B x) = _
    rw [this, hL', hψ1]
  have hp : ιz'.comp (algebraMap p.ResidueField z.ResidueField) =
      ιz.comp (algebraMap p.ResidueField z.ResidueField) := by
    apply Ideal.ResidueField.ringHom_ext
    rw [RingHom.comp_assoc, RingHom.comp_assoc, hcomp]
    ext x
    simp only [RingHom.comp_apply, hιz, hιz', hA]
    rfl
  have hBq : ∀ x, algebraMap B z.ResidueField x = algebraMap (B ⧸ z) z.ResidueField (Ideal.Quotient.mk z x) := fun x => by
    rw [IsScalarTower.algebraMap_apply B (B ⧸ z) z.ResidueField, Ideal.Quotient.algebraMap_eq]
  have ha : ιz' a = ιz a := by
    obtain ⟨u, v, hv, huv⟩ := IsFractionRing.div_surjective (A := B ⧸ z) a
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    have hvz : algebraMap B z.ResidueField v ≠ 0 := by
      rw [hBq]
      exact (map_ne_zero_iff _ (IsFractionRing.injective (B ⧸ z) z.ResidueField)).mpr (nonZeroDivisors.ne_zero hv)
    have hua : a * algebraMap B z.ResidueField v = algebraMap B z.ResidueField u := by
      rw [hBq, hBq, ← huv, div_mul_cancel₀]
      rw [← hBq]; exact hvz
    have hX : ψ1 P.X = ιz a := by simp [ψ1, ψ0]
    have hsplit : ∀ c : P.Ring ⊗[A] B →+* K, c (P.X ⊗ₜ v - 1 ⊗ₜ u) =
        c (P.X ⊗ₜ 1) * c (1 ⊗ₜ v) - c (1 ⊗ₜ u) := fun c => by
      rw [map_sub, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have ht : P.X ⊗ₜ[A] v - (1 : P.Ring) ⊗ₜ[A] u ∈ RingHom.ker χ1 := by
      rw [RingHom.mem_ker, hsplit, h1L, hX]
      have e1 : χ1 (1 ⊗ₜ v) = β v := RingHom.congr_fun h1R v
      have e2 : χ1 (1 ⊗ₜ u) = β u := RingHom.congr_fun h1R u
      rw [e1, e2, ← hιz, ← hιz, ← map_mul, hua, sub_self]
    rw [← hker, RingHom.mem_ker, hsplit, hL', hX] at ht
    have e1 : χ' (1 ⊗ₜ v) = ιz' (algebraMap B z.ResidueField v) := (hιz' v).symm
    have e2 : χ' (1 ⊗ₜ u) = ιz' (algebraMap B z.ResidueField u) := (hιz' u).symm
    rw [e1, e2, ← hua, map_mul, sub_eq_zero] at ht
    exact (mul_right_cancel₀ ((map_ne_zero_iff _ ιz'.injective).mpr hvz) ht).symm
  haveI : Algebra.IsAlgebraic p.ResidueField z.ResidueField := inferInstance
  have hLeq : ιz'.comp (algebraMap (separableClosure p.ResidueField z.ResidueField) z.ResidueField) =
      ιz.comp (algebraMap (separableClosure p.ResidueField z.ResidueField) z.ResidueField) := by
    letI : Algebra p.ResidueField K := (ιz.comp (algebraMap p.ResidueField z.ResidueField)).toAlgebra
    let f1 : separableClosure p.ResidueField z.ResidueField →ₐ[p.ResidueField] K :=
      { ιz.comp (algebraMap (separableClosure p.ResidueField z.ResidueField) z.ResidueField) with
        commutes' := fun c => rfl }
    let f2 : separableClosure p.ResidueField z.ResidueField →ₐ[p.ResidueField] K :=
      { ιz'.comp (algebraMap (separableClosure p.ResidueField z.ResidueField) z.ResidueField) with
        commutes' := fun c => RingHom.congr_fun hp c }
    have : f2 = f1 := IntermediateField.algHom_ext_of_eq_adjoin p.ResidueField hLadj (by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ha)
    exact congrArg AlgHom.toRingHom this
  have hιeq : ιz' = ιz := IsPurelyInseparable.injective_comp_algebraMap
    (separableClosure p.ResidueField z.ResidueField) z.ResidueField K hLeq
  have hβ' : ∀ x, β' x = β x := fun x => by rw [← hιz', hιeq, hιz]
  apply tens_ext
  · intro r; rw [hL', h1L]
  · intro x; exact (hβ' x).trans (RingHom.congr_fun h1R x).symm


theorem ringCore {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B] {K : Type} [Field K]
    [IsAlgClosed K] (β : B →+* K) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra A R) (_ : Algebra.Etale A R) (e : R ⊗[A] B)
      (T : Type) (_ : CommRing T) (_ : Algebra (R ⊗[A] B) T) (_ : IsLocalization.Away e T)
      (χ : R ⊗[A] B →+* K),
      ((algebraMap (R ⊗[A] B) T).comp Algebra.TensorProduct.includeLeftRingHom).Finite ∧
      χ.comp Algebra.TensorProduct.includeRight.toRingHom = β ∧ χ e ≠ 0 ∧
      ∀ χ' : R ⊗[A] B →+* K, χ'.comp Algebra.TensorProduct.includeLeftRingHom =
        χ.comp Algebra.TensorProduct.includeLeftRingHom → χ' e ≠ 0 → χ' = χ := by
  obtain ⟨R1, _, _, _, χ1, h1R, h1pi⟩ := etStageOne (A := A) β
  obtain ⟨R', _, _, _, e, -, hfin, χ2, h2R, h2e, h2u⟩ := etStageTwo (R := R1) (S := R1 ⊗[A] B) χ1 h1pi
  letI : Algebra A R' := ((algebraMap R1 R').comp (algebraMap A R1)).toAlgebra
  haveI : IsScalarTower A R1 R' := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.Etale A R' := Algebra.Etale.comp A R1 R'
  let σ := Algebra.TensorProduct.cancelBaseChange A R1 R' R' B
  letI : Algebra (R' ⊗[A] B) (Localization.Away e) :=
    ((algebraMap _ (Localization.Away e)).comp σ.symm.toRingEquiv.toRingHom).toAlgebra
  haveI : IsLocalization.Away (σ e) (Localization.Away e) := by
    have := IsLocalization.isLocalization_of_base_ringEquiv (Submonoid.powers e) (Localization.Away e)
      σ.toRingEquiv
    rwa [Submonoid.map_powers] at this
  have hσL : ∀ r : R', σ.symm (r ⊗ₜ 1) = r ⊗ₜ 1 := fun r => by
    rw [Algebra.TensorProduct.cancelBaseChange_symm_tmul]; rfl
  refine ⟨R', inferInstance, inferInstance, inferInstance, σ e, Localization.Away e, inferInstance, inferInstance,
    inferInstance, χ2.comp σ.symm.toRingEquiv.toRingHom, ?_, ?_, ?_, ?_⟩
  · have : (algebraMap (R' ⊗[A] B) (Localization.Away e)).comp Algebra.TensorProduct.includeLeftRingHom =
        algebraMap R' (Localization.Away e) := by
      refine RingHom.ext fun r => ?_
      show algebraMap _ (Localization.Away e) (σ.symm (r ⊗ₜ 1)) = _
      rw [hσL, IsScalarTower.algebraMap_apply R' (R' ⊗[R1] (R1 ⊗[A] B)) (Localization.Away e)]
      rfl
    rw [this]
    exact RingHom.finite_algebraMap.mpr hfin
  · refine RingHom.ext fun b => ?_
    show χ2 (σ.symm (1 ⊗ₜ b)) = β b
    rw [Algebra.TensorProduct.cancelBaseChange_symm_tmul]
    exact (RingHom.congr_fun h2R _).trans (RingHom.congr_fun h1R b)
  · show χ2 (σ.symm (σ e)) ≠ 0
    rwa [AlgEquiv.symm_apply_apply]
  · intro χ' hL he'
    have : χ'.comp σ.toRingEquiv.toRingHom = χ2 := by
      apply h2u
      · refine RingHom.ext fun r => ?_
        have h := RingHom.congr_fun hL r
        have h' : σ (r ⊗ₜ 1) = r ⊗ₜ 1 := by rw [← hσL r, AlgEquiv.apply_symm_apply]
        have h'' : χ2 (σ.symm (r ⊗ₜ[A] 1)) = χ2 (r ⊗ₜ[R1] 1) := by rw [hσL]
        show χ' (σ (r ⊗ₜ 1)) = χ2 (r ⊗ₜ 1)
        rw [h']; exact h.trans h''
      · exact he'
    rw [← this]
    refine RingHom.ext fun x => ?_
    simp

end RankOneFiniteExtension
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct UnitarySimilitudeShimura
noncomputable section
namespace IwahoriModel
namespace RankOneFiniteExtension

theorem ptFld {K : Type} [Field K] (p p' : PrimeSpectrum K) : p = p' := by
  have := p.isPrime
  have := p'.isPrime
  ext1
  rw [Ideal.eq_bot_of_prime p.asIdeal, Ideal.eq_bot_of_prime p'.asIdeal]

set_option backward.isDefEq.respectTransparency false in
theorem etNbhdG {Z X : SmallScheme₃} (q : Z ⟶ X) [IsFinite q] (K : Type) [Field K] [IsAlgClosed K] (zb : Sp K ⟶ Z) :
    ∃ (U : SmallScheme₃) (g : U ⟶ X) (_ : Etale g) (V : (pullback q g).Opens) (vb : Sp K ⟶ V.toScheme),
      IsFinite (V.ι ≫ pullback.snd q g) ∧ vb ≫ V.ι ≫ pullback.fst q g = zb ∧
      ∀ b : Sp K ⟶ V.toScheme, b ≫ V.ι ≫ pullback.snd q g = vb ≫ V.ι ≫ pullback.snd q g → b = vb := by
  obtain ⟨_, ⟨U0, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (q (zb (IsLocalRing.closedPoint K)))) isOpen_univ
  have hW : IsAffineOpen (q ⁻¹ᵁ U0) := hU.preimage q
  have hfin : (q.appLE U0 (q ⁻¹ᵁ U0) le_rfl).hom.Finite := by
    rw [← Scheme.Hom.app_eq_appLE]; exact q.finite_app U0 hU
  algebraize [(q.appLE U0 (q ⁻¹ᵁ U0) le_rfl).hom]
  have hr : Set.range zb ⊆ ((q ⁻¹ᵁ U0 : Z.Opens) : Set Z) := by
    rintro _ ⟨y, rfl⟩
    rw [ptFld y (IsLocalRing.closedPoint K)]
    exact hxU
  let z0 : Sp K ⟶ Spec Γ(Z, q ⁻¹ᵁ U0) := IsOpenImmersion.lift (q ⁻¹ᵁ U0).ι zb (by simpa using hr) ≫ hW.isoSpec.hom
  have hz0 : z0 ≫ hW.fromSpec = zb := by
    rw [Category.assoc, ← hW.isoSpec_inv_ι, Iso.hom_inv_id_assoc, IsOpenImmersion.lift_fac]
  let β : Γ(Z, q ⁻¹ᵁ U0) →+* K := (Spec.preimage z0).hom
  have hβ : Spec.map (CommRingCat.ofHom β) = z0 := by simp [β]
  obtain ⟨R, _, _, _, e, T, _, _, _, χ, hTfin, hχR, hχe, hχu⟩ :=
    ringCore (A := Γ(X, U0)) (B := Γ(Z, q ⁻¹ᵁ U0)) β
  let φ : Γ(X, U0) ⟶ CommRingCat.of R := CommRingCat.ofHom (algebraMap _ R)
  have : Etale (Spec.map φ) := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr ‹_›)
  let e₁ : Spec (.of (R ⊗[Γ(X, U0)] Γ(Z, q ⁻¹ᵁ U0))) ≅
      pullback (Spec.map (q.appLE U0 (q ⁻¹ᵁ U0) le_rfl)) (Spec.map φ) :=
    (pullbackSpecIso _ _ _).symm ≪≫ pullbackSymmetry _ _
  have he₁ : e₁.hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) := by
    dsimp [e₁, RingHom.algebraMap_toAlgebra]
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact pullbackSpecIso_inv_snd ..
  have he₂ : e₁.hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by
    dsimp [e₁, RingHom.algebraMap_toAlgebra]
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
    exact pullbackSpecIso_inv_fst ..
  let j : Spec (.of (R ⊗[Γ(X, U0)] Γ(Z, q ⁻¹ᵁ U0))) ⟶ pullback q (Spec.map φ ≫ hU.fromSpec) :=
    e₁.hom ≫ pullback.map _ _ _ _ hW.fromSpec (𝟙 _) hU.fromSpec
      (IsAffineOpen.SpecMap_appLE_fromSpec ..) (by simp)
  have hjf : j ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) ≫ hW.fromSpec := by
    simp [j, reassoc_of% he₁]
  have hjs : j ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by
    dsimp only [j]
    rw [Category.assoc, pullback.lift_snd, Category.comp_id]
    exact he₂
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (R ⊗[Γ(X, U0)] Γ(Z, q ⁻¹ᵁ U0)) T))) :=
    IsOpenImmersion.of_isLocalization e
  let ι := Spec.map (CommRingCat.ofHom (algebraMap (R ⊗[Γ(X, U0)] Γ(Z, q ⁻¹ᵁ U0)) T)) ≫ j
  have hιs : ι ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom
      ((algebraMap (R ⊗[Γ(X, U0)] Γ(Z, q ⁻¹ᵁ U0)) T).comp Algebra.TensorProduct.includeLeftRingHom)) := by
    simp only [ι, Category.assoc, hjs, ← Spec.map_comp, CommRingCat.ofHom_comp]
  have hιf : ι ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom
      ((algebraMap (R ⊗[Γ(X, U0)] Γ(Z, q ⁻¹ᵁ U0)) T).comp Algebra.TensorProduct.includeRight.toRingHom)) ≫
        hW.fromSpec := by
    simp only [ι, Category.assoc, hjf, ← Spec.map_comp_assoc, CommRingCat.ofHom_comp]
  have hu : IsUnit (χ e) := isUnit_iff_ne_zero.mpr hχe
  let χT : T →+* K := IsLocalization.Away.lift e hu
  have hχT : χT.comp (algebraMap _ T) = χ := IsLocalization.lift_comp _
  refine ⟨Spec (.of R), Spec.map φ ≫ hU.fromSpec, inferInstance, ι.opensRange,
    Spec.map (CommRingCat.ofHom χT) ≫ ι.isoOpensRange.hom, ?_, ?_, ?_⟩
  · rw [← MorphismProperty.cancel_left_of_respectsIso @IsFinite ι.isoOpensRange.hom,
      Scheme.Hom.isoOpensRange_hom_ι_assoc, hιs, IsFinite.SpecMap_iff]
    exact hTfin
  · rw [Category.assoc, Scheme.Hom.isoOpensRange_hom_ι_assoc, hιf, ← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp, ← RingHom.comp_assoc, hχT, hχR, hβ, hz0]
  · intro b hb
    set χT' : T →+* K := (Spec.preimage (b ≫ ι.isoOpensRange.inv)).hom
    have hb' : b = Spec.map (CommRingCat.ofHom χT') ≫ ι.isoOpensRange.hom := by simp [χT']
    rw [hb'] at hb ⊢
    simp only [Category.assoc, Scheme.Hom.isoOpensRange_hom_ι_assoc, hιs, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp] at hb
    have hb2 := congrArg CommRingCat.Hom.hom (Spec.map_injective hb)
    simp only [CommRingCat.hom_ofHom] at hb2
    have h1 : χT'.comp (algebraMap _ T) = χ := by
      apply hχu
      · refine RingHom.ext fun x => ?_
        have := RingHom.congr_fun hb2 x
        simp only [RingHom.comp_apply] at this ⊢
        rw [this, ← RingHom.comp_apply χT, hχT]
      · exact (((IsLocalization.Away.algebraMap_isUnit (S := T) e).map χT').ne_zero)
    have h2 : χT' = χT := IsLocalization.ringHom_ext (Submonoid.powers e) (h1.trans hχT.symm)
    rw [h2]

end RankOneFiniteExtension
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace IwahoriModel
namespace RankOneFiniteExtension
open UnitarySimilitudeShimura

def sLoc {k : Fld} (w : Pl k) {U : SmallScheme₃} (h : U ⟶ Sp (LocalizedIntegers w)) (W : U.Opens) (π : LocalizedIntegers w) : Γ(U, W) :=
  (h.appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv.hom π)

theorem etRegLoc (k : Fld) [NumberField k] (w : Pl k) (v : Over k w) (Z X U : SmallScheme₃) (f : X ⟶ Sp (LocalizedIntegers w))
    (q : Z ⟶ X) (g : U ⟶ X) (V : (pullback q g).Opens) (u : Sp (ClosureValuationRing v.P) ⟶ U) (a : Sp (ClosureValuationRing v.P) ⟶ V.toScheme)
    (W : U.Opens) (hW : IsAffineOpen W) (hW' : IsAffineOpen ((V.ι ≫ pullback.snd q g) ⁻¹ᵁ W))
    (hx : (V.ι ≫ pullback.snd q g) (a (IsLocalRing.closedPoint (ClosureValuationRing v.P))) ∈ W) (π : LocalizedIntegers w) (hπ : Irreducible π) :
    Smooth f → IsFinite q → Flat (q ≫ f) → IsFiniteEtale (bcMap (f := q ≫ f) (f' := f) (LocalizedIntegers.toK w) q rfl) → Etale g →
    IsFinite (V.ι ≫ pullback.snd q g) → u ≫ g ≫ f = spectrumMap₂ v.toO → a ≫ V.ι ≫ pullback.snd q g = u →
    (∀ a' : Sp (ClosureValuationRing v.P) ⟶ V.toScheme, a' ≫ V.ι ≫ pullback.snd q g = u → a' = a) →
    letI := ((V.ι ≫ pullback.snd q g).appLE W _ le_rfl).hom.toAlgebra
    IsSMulRegular (Localization (Algebra.algebraMapSubmonoid Γ(V.toScheme, (V.ι ≫ pullback.snd q g) ⁻¹ᵁ W)
        (hW.primeIdealOf ⟨_, hx⟩).asIdeal.primeCompl)) (algebraMap (Localization.AtPrime (hW.primeIdealOf ⟨_, hx⟩).asIdeal) (Localization (Algebra.algebraMapSubmonoid Γ(V.toScheme, (V.ι ≫ pullback.snd q g) ⁻¹ᵁ W)
        (hW.primeIdealOf ⟨_, hx⟩).asIdeal.primeCompl)) (algebraMap Γ(U, W) (Localization.AtPrime (hW.primeIdealOf ⟨_, hx⟩).asIdeal) (sLoc w (g ≫ f) W π))) := by
  intro hsm hfin hfl hfe hg hVf hu ha hun
  set ψ := V.ι ≫ pullback.snd q g with hψ
  let _ := (ψ.appLE W _ le_rfl).hom.toAlgebra
  have := isDiscreteValuationRing_ow w
  have : Flat (ψ ≫ g ≫ f) := by
    rw [hψ, Category.assoc, ← Category.assoc (pullback.snd q g), ← pullback.condition]
    simp only [Category.assoc]
    infer_instance
  have hSf := HasRingHomProperty.appLE (P := @Flat) (ψ ≫ g ≫ f) this
    ⟨⊤, isAffineOpen_top (Sp (LocalizedIntegers w))⟩ ⟨_, hW'⟩ le_top
  have hc : ((g ≫ f).appLE ⊤ W le_top ≫ ψ.appLE W _ le_rfl) = (ψ ≫ g ≫ f).appLE ⊤ _ le_top :=
    Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  let S := Γ(V.toScheme, ψ ⁻¹ᵁ W)
  let P := (hW.primeIdealOf ⟨_, hx⟩).asIdeal
  let Bq := Localization (Algebra.algebraMapSubmonoid S P.primeCompl)
  let φ : LocalizedIntegers w →+* Bq := (algebraMap S Bq).comp
    (((ψ ≫ g ≫ f).appLE ⊤ _ le_top).hom.comp (Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv.hom)
  have hφ : φ.Flat := by
    refine RingHom.Flat.comp (RingHom.Flat.comp ?_ hSf) ?_
    · exact RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv)
    · rw [RingHom.flat_algebraMap_iff]
      exact IsLocalization.flat _ (Algebra.algebraMapSubmonoid S P.primeCompl)
  let _ := φ.toAlgebra
  have : Module.Flat (LocalizedIntegers w) Bq := hφ
  have hreg := reg_flat (B := Bq) hπ.ne_zero
  convert hreg using 2
  show _ = algebraMap S Bq (((ψ ≫ g ≫ f).appLE ⊤ _ le_top).hom ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv.hom π))
  rw [← hc, ← IsScalarTower.algebraMap_apply Γ(U, W) _ Bq, IsScalarTower.algebraMap_apply Γ(U, W) S Bq]
  rfl

theorem gen_loc {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R) [p.IsPrime] (r : R)
    (h : (Localization.awayMap (algebraMap R S) r).Etale) :
    (Localization.awayMap (algebraMap (Localization.AtPrime p) (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)))
      (algebraMap R (Localization.AtPrime p) r)).Etale := by
  let Rp := Localization.AtPrime p
  let Sp := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  let A := Localization.Away r
  let B := Localization.Away (algebraMap R S r)
  let A' := Localization.Away (algebraMap R Rp r)
  let B' := Localization.Away (algebraMap Rp Sp (algebraMap R Rp r))
  have hRS : ∀ x : R, algebraMap Rp Sp (algebraMap R Rp x) = algebraMap S Sp (algebraMap R S x) := fun x =>
    IsLocalization.map_eq _ _
  letI : Algebra A B := (Localization.awayMap (algebraMap R S) r).toAlgebra
  letI : Algebra A A' := (Localization.awayMap (algebraMap R Rp) r).toAlgebra
  letI : Algebra A' B' := (Localization.awayMap (algebraMap Rp Sp) (algebraMap R Rp r)).toAlgebra
  letI : Algebra A B' := ((algebraMap A' B').comp (algebraMap A A')).toAlgebra
  haveI : IsScalarTower A A' B' := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsLocalization.Away (algebraMap S Sp (algebraMap R S r)) B' := by
    rw [← hRS]; infer_instance
  letI : Algebra B B' := (IsLocalization.Away.map B B' (algebraMap S Sp) (algebraMap R S r)).toAlgebra
  haveI : IsScalarTower A B B' := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    refine IsLocalization.ringHom_ext (Submonoid.powers r) ?_
    ext x
    simp [RingHom.algebraMap_toAlgebra, A, B, A', B', IsLocalization.Away.map, IsLocalization.map_eq]
    rfl
  have hB : IsScalarTower S B B' := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    ext x
    simp [RingHom.algebraMap_toAlgebra, B, B', IsLocalization.Away.map, IsLocalization.map_eq]
    rfl
  have hA : IsScalarTower R A A' := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    ext x
    simp [RingHom.algebraMap_toAlgebra, A, A', IsLocalization.Away.map, IsLocalization.map_eq]
    rfl
  have h1 : IsLocalization (Algebra.algebraMapSubmonoid Rp (Submonoid.powers r)) A' := by
    have e : Algebra.algebraMapSubmonoid Rp (Submonoid.powers r) = Submonoid.powers (algebraMap R Rp r) :=
      Submonoid.map_powers _ _
    rw [e]; infer_instance
  have h2 : IsLocalization (Algebra.algebraMapSubmonoid A p.primeCompl) A' :=
    IsLocalization.commutes A Rp A' (Submonoid.powers r) p.primeCompl
  have h3 : IsLocalization (Algebra.algebraMapSubmonoid Sp (Submonoid.powers (algebraMap R S r))) B' := by
    have e : Algebra.algebraMapSubmonoid Sp (Submonoid.powers (algebraMap R S r)) =
        Submonoid.powers (algebraMap S Sp (algebraMap R S r)) := Submonoid.map_powers _ _
    rw [e]; infer_instance
  have h4 : IsLocalization (Algebra.algebraMapSubmonoid B (Algebra.algebraMapSubmonoid S p.primeCompl)) B' :=
    IsLocalization.commutes B Sp B' (Submonoid.powers (algebraMap R S r)) (Algebra.algebraMapSubmonoid S p.primeCompl)
  have heq : Algebra.algebraMapSubmonoid B (Algebra.algebraMapSubmonoid A p.primeCompl) =
      Algebra.algebraMapSubmonoid B (Algebra.algebraMapSubmonoid S p.primeCompl) := by
    show Submonoid.map _ (Submonoid.map _ _) = Submonoid.map _ (Submonoid.map _ _)
    have hx : ∀ x : R, algebraMap A B (algebraMap R A x) = algebraMap S B (algebraMap R S x) := fun x => by
      simp [RingHom.algebraMap_toAlgebra, A, B, IsLocalization.Away.map, IsLocalization.map_eq]
    ext y
    simp only [Submonoid.mem_map, exists_exists_and_eq_and, hx]
  have h5 : IsLocalization (Algebra.algebraMapSubmonoid B (Algebra.algebraMapSubmonoid A p.primeCompl)) B' := by
    rw [heq]; exact h4
  exact RingHom.Etale.isStableUnderBaseChange.of_isLocalization (Algebra.algebraMapSubmonoid A p.primeCompl) h

theorem etGenAff (k : Fld) [NumberField k] (w : Pl k) (v : Over k w) (Z X U : SmallScheme₃) (f : X ⟶ Sp (LocalizedIntegers w))
    (q : Z ⟶ X) (g : U ⟶ X) (V : (pullback q g).Opens) (u : Sp (ClosureValuationRing v.P) ⟶ U) (a : Sp (ClosureValuationRing v.P) ⟶ V.toScheme)
    (W : U.Opens) (hW : IsAffineOpen W) (hW' : IsAffineOpen ((V.ι ≫ pullback.snd q g) ⁻¹ᵁ W))
    (hx : (V.ι ≫ pullback.snd q g) (a (IsLocalRing.closedPoint (ClosureValuationRing v.P))) ∈ W) (π : LocalizedIntegers w) (hπ : Irreducible π) :
    Smooth f → IsFinite q → Flat (q ≫ f) → IsFiniteEtale (bcMap (f := q ≫ f) (f' := f) (LocalizedIntegers.toK w) q rfl) → Etale g →
    IsFinite (V.ι ≫ pullback.snd q g) → u ≫ g ≫ f = spectrumMap₂ v.toO → a ≫ V.ι ≫ pullback.snd q g = u →
    (∀ a' : Sp (ClosureValuationRing v.P) ⟶ V.toScheme, a' ≫ V.ι ≫ pullback.snd q g = u → a' = a) →
    letI := ((V.ι ≫ pullback.snd q g).appLE W _ le_rfl).hom.toAlgebra
    (Localization.awayMap (algebraMap Γ(U, W) Γ(V.toScheme, (V.ι ≫ pullback.snd q g) ⁻¹ᵁ W))
      (sLoc w (g ≫ f) W π)).Etale := by
  intro hsm hfin hfl hfe hg hVf hu ha hun
  set ψ := V.ι ≫ pullback.snd q g with hψ
  let _ := (ψ.appLE W _ le_rfl).hom.toAlgebra
  have := isDiscreteValuationRing_ow w
  haveI hj := isOpenImmersion_toK w π hπ
  have hE := etale_baseChange_over_open f (spectrumMap₂ (LocalizedIntegers.toK w)) q g hfe.2
  set s := sLoc w (g ≫ f) W π with hs
  set N := (pullback.snd q g) ⁻¹ᵁ ((g ≫ f) ⁻¹ᵁ (spectrumMap₂ (LocalizedIntegers.toK w)).opensRange) with hN
  have hWπ : U.basicOpen s ≤ (g ≫ f) ⁻¹ᵁ (spectrumMap₂ (LocalizedIntegers.toK w)).opensRange := by
    rw [range_toK w π hπ]
    have : U.basicOpen s = W ⊓ (g ≫ f) ⁻¹ᵁ ((Sp (LocalizedIntegers w)).basicOpen ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv.hom π)) :=
      Scheme.basicOpen_appLE _ _ _ _ _
    rw [this]
    refine inf_le_right.trans (le_of_eq ?_)
    congr 1
    exact basicOpen_eq_of_affine (R := .of (LocalizedIntegers w)) π
  have hA := IsAffineOpen.appLE_eq_away_map ψ hW hW' le_rfl s
  set Vπ := V.toScheme.basicOpen (ψ.appLE W (ψ ⁻¹ᵁ W) le_rfl s) with hVπ
  have e : Vπ ≤ ψ ⁻¹ᵁ U.basicOpen s := by
    rw [hVπ, Scheme.basicOpen_appLE]; exact inf_le_right
  have hres : Etale (ψ.resLE (U.basicOpen s) Vπ e) := by
    have hr : Set.range (Vπ.ι ≫ V.ι) ⊆ Set.range N.ι := by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hWπ (e y.2)
    let m := IsOpenImmersion.lift N.ι (Vπ.ι ≫ V.ι) hr
    have hm : m ≫ N.ι = Vπ.ι ≫ V.ι := IsOpenImmersion.lift_fac _ _ _
    have : Etale (ψ.resLE (U.basicOpen s) Vπ e ≫ (U.basicOpen s).ι) := by
      rw [Scheme.Hom.resLE_comp_ι, hψ, ← Category.assoc, ← hm, Category.assoc]
      infer_instance
    exact Etale.of_comp _ (U.basicOpen s).ι
  haveI : IsAffine (U.basicOpen s) := hW.basicOpen s
  haveI : IsAffine Vπ := hW'.basicOpen _
  have hR := (RingHom.Etale.propertyIsLocal.respectsIso.arrow_mk_iso_iff
      (arrowResLEAppIso ψ (U.basicOpen s) Vπ e)).mp
      ((HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp hres)
  rw [hA] at hR
  letI := hW.isLocalization_basicOpen s
  letI := hW'.isLocalization_basicOpen (ψ.appLE W _ le_rfl s)
  exact (RingHom.Etale.propertyIsLocal.respectsIso.isLocalization_away_iff _ _ _ s).mpr hR

theorem etGenLoc (k : Fld) [NumberField k] (w : Pl k) (v : Over k w) (Z X U : SmallScheme₃) (f : X ⟶ Sp (LocalizedIntegers w))
    (q : Z ⟶ X) (g : U ⟶ X) (V : (pullback q g).Opens) (u : Sp (ClosureValuationRing v.P) ⟶ U) (a : Sp (ClosureValuationRing v.P) ⟶ V.toScheme)
    (W : U.Opens) (hW : IsAffineOpen W) (hW' : IsAffineOpen ((V.ι ≫ pullback.snd q g) ⁻¹ᵁ W))
    (hx : (V.ι ≫ pullback.snd q g) (a (IsLocalRing.closedPoint (ClosureValuationRing v.P))) ∈ W) (π : LocalizedIntegers w) (hπ : Irreducible π) :
    Smooth f → IsFinite q → Flat (q ≫ f) → IsFiniteEtale (bcMap (f := q ≫ f) (f' := f) (LocalizedIntegers.toK w) q rfl) → Etale g →
    IsFinite (V.ι ≫ pullback.snd q g) → u ≫ g ≫ f = spectrumMap₂ v.toO → a ≫ V.ι ≫ pullback.snd q g = u →
    (∀ a' : Sp (ClosureValuationRing v.P) ⟶ V.toScheme, a' ≫ V.ι ≫ pullback.snd q g = u → a' = a) →
    letI := ((V.ι ≫ pullback.snd q g).appLE W _ le_rfl).hom.toAlgebra
    (Localization.awayMap (algebraMap (Localization.AtPrime (hW.primeIdealOf ⟨_, hx⟩).asIdeal) (Localization (Algebra.algebraMapSubmonoid Γ(V.toScheme, (V.ι ≫ pullback.snd q g) ⁻¹ᵁ W)
        (hW.primeIdealOf ⟨_, hx⟩).asIdeal.primeCompl))) (algebraMap Γ(U, W) (Localization.AtPrime (hW.primeIdealOf ⟨_, hx⟩).asIdeal) (sLoc w (g ≫ f) W π))).Etale := by
  intro hsm hfin hfl hfe hg hVf hu ha hun
  let _ := ((V.ι ≫ pullback.snd q g).appLE W _ le_rfl).hom.toAlgebra
  exact gen_loc _ _ (etGenAff k w v Z X U f q g V u a W hW hW' hx π hπ hsm hfin hfl hfe hg hVf hu ha hun)

def lamOf {T : Type} [CommRing T] {U : SmallScheme₃} (u : Sp T ⟶ U) (W : U.Opens) (hle : ⊤ ≤ u ⁻¹ᵁ W) : Γ(U, W) →+* T :=
  (Scheme.ΓSpecIso (.of T)).hom.hom.comp (u.appLE W ⊤ hle).hom

theorem top_le_loc {T : Type} [CommRing T] [IsLocalRing T] {U : SmallScheme₃} (u : Sp T ⟶ U) (W : U.Opens)
    (h : u (IsLocalRing.closedPoint T) ∈ W) : ⊤ ≤ u ⁻¹ᵁ W := fun s _ =>
  ((IsLocalRing.specializes_closedPoint s).map u.continuous).mem_open W.isOpen h

theorem lam_unit {T : Type} [CommRing T] [IsLocalRing T] {U : SmallScheme₃} (u : Sp T ⟶ U) (W : U.Opens)
    (hW : IsAffineOpen W) (y : U) (hy : y ∈ W) (hyu : u (IsLocalRing.closedPoint T) = y) (r : Γ(U, W))
    (hr : r ∉ (hW.primeIdealOf ⟨y, hy⟩).asIdeal) :
    IsUnit (lamOf u W (top_le_loc u W (hyu ▸ hy)) r) := by
  have h1 : y ∈ U.basicOpen r := by
    have h0 : hW.primeIdealOf ⟨y, hy⟩ ∈ hW.fromSpec ⁻¹ᵁ U.basicOpen r := by
      rw [hW.fromSpec_preimage_basicOpen]
      exact hr
    have h := (show hW.fromSpec (hW.primeIdealOf ⟨y, hy⟩) ∈ U.basicOpen r from h0)
    rwa [hW.fromSpec_primeIdealOf] at h
  set hle := top_le_loc u W (hyu ▸ hy)
  have h2 : IsLocalRing.closedPoint T ∈ (Sp T).basicOpen (u.appLE W ⊤ hle r) := by
    rw [Scheme.basicOpen_appLE]
    exact ⟨trivial, show u _ ∈ _ from hyu ▸ h1⟩
  have h3 : u.appLE W ⊤ hle r = (Scheme.ΓSpecIso (.of T)).inv (lamOf u W hle r) := by
    simp only [lamOf, RingHom.comp_apply]
    exact (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of T)) _).symm
  rw [h3, basicOpen_eq_of_affine] at h2
  exact IsLocalRing.notMem_maximalIdeal.mp h2

theorem lam_spec {T : Type} [CommRing T] {U : SmallScheme₃} (m : Sp T ⟶ U) (W : U.Opens) (hW : IsAffineOpen W)
    (hle : ⊤ ≤ m ⁻¹ᵁ W) : Spec.map (CommRingCat.ofHom (lamOf m W hle)) ≫ hW.fromSpec = m := by
  have e : CommRingCat.ofHom (lamOf m W hle) = m.appLE W ⊤ hle ≫ (Scheme.ΓSpecIso (.of T)).hom := rfl
  rw [e, Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec m hW (isAffineOpen_top _) hle,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

theorem algHom_points_of_preimage {T : Type} [CommRing T] {Y U : SmallScheme₃} (ψ : Y ⟶ U) (u : Sp T ⟶ U) (a : Sp T ⟶ Y) (W : U.Opens)
    (hW : IsAffineOpen W) (hW' : IsAffineOpen (ψ ⁻¹ᵁ W)) (hle : ⊤ ≤ u ⁻¹ᵁ W) (ha : a ≫ ψ = u)
    (hun : ∀ a' : Sp T ⟶ Y, a' ≫ ψ = u → a' = a) :
    letI := (ψ.appLE W _ le_rfl).hom.toAlgebra
    letI := (lamOf u W hle).toAlgebra
    Nonempty (Γ(Y, ψ ⁻¹ᵁ W) →ₐ[Γ(U, W)] T) ∧ Subsingleton (Γ(Y, ψ ⁻¹ᵁ W) →ₐ[Γ(U, W)] T) := by
  let _ := (ψ.appLE W _ le_rfl).hom.toAlgebra
  let _ := (lamOf u W hle).toAlgebra
  have hle' : ⊤ ≤ a ⁻¹ᵁ (ψ ⁻¹ᵁ W) := fun s hs => by
    have := hle hs
    rw [← ha] at this
    exact this
  have e2 : ψ.appLE W _ le_rfl ≫ a.appLE (ψ ⁻¹ᵁ W) ⊤ hle' = (a ≫ ψ).appLE W ⊤ (hle'.trans le_rfl) :=
    Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  have e3 : ∀ (m : Sp T ⟶ U) (_ : m = u) e, m.appLE W ⊤ e = u.appLE W ⊤ hle := by
    rintro _ rfl _; rfl
  refine ⟨⟨{ toRingHom := lamOf a (ψ ⁻¹ᵁ W) hle', commutes' := fun r => ?_ }⟩, ⟨fun φ1 φ2 => ?_⟩⟩
  · show (Scheme.ΓSpecIso (.of T)).hom (a.appLE _ ⊤ hle' (ψ.appLE W _ le_rfl r)) =
      (Scheme.ΓSpecIso (.of T)).hom (u.appLE W ⊤ hle r)
    rw [← e3 _ ha (hle'.trans le_rfl), ← e2]
    rfl
  · have hb : ∀ φ : Γ(Y, ψ ⁻¹ᵁ W) →ₐ[Γ(U, W)] T,
        (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hW'.fromSpec) ≫ ψ = u := by
      intro φ
      rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec ψ hW hW' le_rfl, ← Category.assoc,
        ← Spec.map_comp]
      have : ψ.appLE W _ le_rfl ≫ CommRingCat.ofHom φ.toRingHom = CommRingCat.ofHom (lamOf u W hle) := by
        ext r
        exact φ.commutes r
      rw [this, lam_spec]
    have h12 := (hun _ (hb φ1)).trans (hun _ (hb φ2)).symm
    have h3 := Spec.map_injective ((cancel_mono hW'.fromSpec).1 h12)
    ext s
    exact congrArg (fun m => m.hom s) h3

theorem localRing_integrallyClosed_algClosure {k : Fld} [NumberField k] {w : Pl k} (v : Over k w) (x : Qb)
    (hx : letI := (ClosureValuationRing.toQ v.P).toAlgebra; IsIntegral (ClosureValuationRing v.P) x) : x ∈ (ClosureValuationRing.toQ v.P).range := by
  let _ := (ClosureValuationRing.toQ v.P).toAlgebra
  have : IsScalarTower Zb (ClosureValuationRing v.P) Qb :=
    IsScalarTower.of_algebraMap_eq fun z => (IsLocalization.lift_eq _ z).symm
  obtain ⟨⟨t, ht⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization v.P.primeCompl x hx
  have hz : IsIntegral ℤ ((⟨t, ht⟩ : v.P.primeCompl) • x) := isIntegral_trans (A := Zb) _ hm
  obtain ⟨z, hz'⟩ : ∃ z : Zb, algebraMap Zb Qb z = (⟨t, ht⟩ : v.P.primeCompl) • x := ⟨⟨_, hz⟩, rfl⟩
  refine ⟨IsLocalization.mk' (ClosureValuationRing v.P) z ⟨t, ht⟩, ?_⟩
  unfold ClosureValuationRing.toQ
  rw [IsLocalization.lift_mk'_spec, hz', Submonoid.smul_def, Algebra.smul_def]

theorem op_inj {k : Fld} [NumberField k] {w : Pl k} (v : Over k w) : Function.Injective (ClosureValuationRing.toQ v.P) := by
  have h1 : Function.Injective (algebraMap Zb (ClosureValuationRing v.P)) :=
    IsLocalization.injective (ClosureValuationRing v.P) v.P.primeCompl_le_nonZeroDivisors
  have h2 : Function.Injective (algebraMap Zb Qb) := RingOfIntegers.coe_injective
  unfold ClosureValuationRing.toQ
  rw [IsLocalization.lift_injective_iff]
  intro x y
  exact ⟨fun h => congrArg _ (h1 h), fun h => congrArg _ (h2 h)⟩

theorem toO_injective₂ {k : Fld} [NumberField k] {w : Pl k} (v : Over k w) : Function.Injective v.toO := by
  have hf : Function.Injective (algebraMap (𝓞 k) Zb) := FaithfulSMul.algebraMap_injective (𝓞 k) Zb
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective w.asIdeal.primeCompl x
  show IsLocalization.mk' (LocalizedIntegers w) a s = 0
  change v.toO (IsLocalization.mk' (LocalizedIntegers w) a s) = 0 at hx
  rw [Over.toO, Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hx
  obtain ⟨⟨m, hm⟩, hm0⟩ := hx
  have hm' : m ≠ 0 := fun h => hm (h ▸ v.P.zero_mem)
  have ha : algebraMap (𝓞 k) Zb a = 0 := (mul_eq_zero.mp hm0).resolve_left hm'
  rw [show a = 0 from hf (ha.trans (map_zero _).symm), IsLocalization.mk'_zero]

theorem etPtsLoc (k : Fld) [NumberField k] (w : Pl k) (v : Over k w) (Z X U : SmallScheme₃) (f : X ⟶ Sp (LocalizedIntegers w))
    (q : Z ⟶ X) (g : U ⟶ X) (V : (pullback q g).Opens) (u : Sp (ClosureValuationRing v.P) ⟶ U) (a : Sp (ClosureValuationRing v.P) ⟶ V.toScheme)
    (W : U.Opens) (hW : IsAffineOpen W) (hW' : IsAffineOpen ((V.ι ≫ pullback.snd q g) ⁻¹ᵁ W))
    (hx : (V.ι ≫ pullback.snd q g) (a (IsLocalRing.closedPoint (ClosureValuationRing v.P))) ∈ W) (π : LocalizedIntegers w) (hπ : Irreducible π) :
    Smooth f → IsFinite q → Flat (q ≫ f) → IsFiniteEtale (bcMap (f := q ≫ f) (f' := f) (LocalizedIntegers.toK w) q rfl) → Etale g →
    IsFinite (V.ι ≫ pullback.snd q g) → u ≫ g ≫ f = spectrumMap₂ v.toO → a ≫ V.ι ≫ pullback.snd q g = u →
    (∀ a' : Sp (ClosureValuationRing v.P) ⟶ V.toScheme, a' ≫ V.ι ≫ pullback.snd q g = u → a' = a) →
    letI := ((V.ι ≫ pullback.snd q g).appLE W _ le_rfl).hom.toAlgebra
    ∃ (_ : Algebra (Localization.AtPrime (hW.primeIdealOf ⟨_, hx⟩).asIdeal) Qb) (O : Subalgebra (Localization.AtPrime (hW.primeIdealOf ⟨_, hx⟩).asIdeal) Qb), (∀ x : Qb, IsIntegral (Localization.AtPrime (hW.primeIdealOf ⟨_, hx⟩).asIdeal) x → x ∈ O) ∧
      algebraMap (Localization.AtPrime (hW.primeIdealOf ⟨_, hx⟩).asIdeal) Qb (algebraMap Γ(U, W) (Localization.AtPrime (hW.primeIdealOf ⟨_, hx⟩).asIdeal) (sLoc w (g ≫ f) W π)) ≠ 0 ∧ Nonempty ((Localization (Algebra.algebraMapSubmonoid Γ(V.toScheme, (V.ι ≫ pullback.snd q g) ⁻¹ᵁ W)
        (hW.primeIdealOf ⟨_, hx⟩).asIdeal.primeCompl)) →ₐ[(Localization.AtPrime (hW.primeIdealOf ⟨_, hx⟩).asIdeal)] O) ∧ Subsingleton ((Localization (Algebra.algebraMapSubmonoid Γ(V.toScheme, (V.ι ≫ pullback.snd q g) ⁻¹ᵁ W)
        (hW.primeIdealOf ⟨_, hx⟩).asIdeal.primeCompl)) →ₐ[(Localization.AtPrime (hW.primeIdealOf ⟨_, hx⟩).asIdeal)] O) := by
  intro hsm hfin hfl hfe hg hVf hu ha hun
  set ψ := V.ι ≫ pullback.snd q g with hψ
  let _ := (ψ.appLE W _ le_rfl).hom.toAlgebra
  have hyu : u (IsLocalRing.closedPoint (ClosureValuationRing v.P)) = ψ (a (IsLocalRing.closedPoint (ClosureValuationRing v.P))) := by
    rw [← ha]; rfl
  have hle := top_le_loc u W (hyu ▸ hx)
  obtain ⟨h1, h2⟩ := algHom_points_of_preimage ψ u a W hW hW' hle ha hun
  refine pts_ring _ (lamOf u W hle) (lam_unit u W hW _ hx hyu) (ClosureValuationRing.toQ v.P) (op_inj v) (localRing_integrallyClosed_algClosure v) _ ?_ h1 h2
  have key : (Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv ≫ (g ≫ f).appLE ⊤ W le_top ≫ u.appLE W ⊤ hle ≫
      (Scheme.ΓSpecIso (.of (ClosureValuationRing v.P))).hom = CommRingCat.ofHom v.toO := by
    have e2 : (g ≫ f).appLE ⊤ W le_top ≫ u.appLE W ⊤ hle = (u ≫ g ≫ f).appLE ⊤ ⊤ le_top :=
      Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
    erw [reassoc_of% e2]
    have : ∀ (m : Sp (ClosureValuationRing v.P) ⟶ Sp (LocalizedIntegers w)) (hm : m = spectrumMap₂ v.toO) e,
        (Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv ≫ m.appLE ⊤ ⊤ e ≫ (Scheme.ΓSpecIso (.of (ClosureValuationRing v.P))).hom =
          CommRingCat.ofHom v.toO := by
      rintro _ rfl e
      have : (spectrumMap₂ v.toO).appLE ⊤ ⊤ e = (spectrumMap₂ v.toO).appTop := (Scheme.Hom.app_eq_appLE _).symm
      rw [this, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    exact this _ hu _
  have hk := congrArg (fun m => m.hom π) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hk
  show ClosureValuationRing.toQ v.P (lamOf u W hle (sLoc w (g ≫ f) W π)) ≠ 0
  simp only [lamOf, sLoc, RingHom.comp_apply]
  rw [hk]
  exact fun h0 => hπ.ne_zero (toO_injective₂ v ((op_inj v) (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm))

end RankOneFiniteExtension
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
noncomputable section
universe u
namespace IwahoriModel
namespace RankOneFiniteExtension
open UnitarySimilitudeShimura TensorProduct

theorem flat_src {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
    [Algebra R T] [IsScalarTower R S T] [Module.FaithfullyFlat S T] [Module.Flat R T] :
    Module.Flat R S := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N P _ _ _ _ f hf
  show Function.Injective (LinearMap.baseChange S f)
  rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective S T]
  set eN := AlgebraTensorModule.cancelBaseChange R S T T N
  set eP := AlgebraTensorModule.cancelBaseChange R S T T P
  have key : ∀ x, eP (LinearMap.lTensor T (LinearMap.baseChange S f) x) = LinearMap.baseChange T f (eN x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul t y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul s n => simp [eN, eP, Algebra.smul_def]
  intro x y hxy
  apply eN.injective
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := T) f hf
  have := congrArg eP hxy
  rw [key, key] at this
  exact this


theorem unr_src {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
    [Algebra R T] [IsScalarTower R S T] [Module.FaithfullyFlat S T] [Algebra.FormallyEtale S T]
    [Algebra.FormallyUnramified R T] : Algebra.FormallyUnramified R S := by
  constructor
  have : Subsingleton (T ⊗[S] Ω[S⁄R]) :=
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).subsingleton_congr.mpr inferInstance
  exact (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right S T).mp this

theorem flat_src_hom {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T)
    (hg : g.FaithfullyFlat) (h : (g.comp f).Flat) : f.Flat := by
  algebraize [f, g, g.comp f]
  exact flat_src (T := T)

theorem unr_src_hom {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T)
    (hg : g.FaithfullyFlat) (hs : g.FormallySmooth) (hu : g.FormallyUnramified)
    (h : (g.comp f).FormallyUnramified) : f.FormallyUnramified := by
  algebraize [f, g, g.comp f]
  have : Algebra.FormallyEtale S T := Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mpr ⟨hu, hs⟩
  exact unr_src (T := T)

theorem stalkMap_faithfullyFlat_of_etale {N V : Scheme.{u}} (ψ : N ⟶ V) [Etale ψ] (n : N) : (ψ.stalkMap n).hom.FaithfullyFlat := by
  have hf : (ψ.stalkMap n).hom.Flat := Flat.stalkMap ψ n
  algebraize [(ψ.stalkMap n).hom]
  have : IsLocalHom (algebraMap (V.presheaf.stalk (ψ n)) (N.presheaf.stalk n)) :=
    inferInstanceAs (IsLocalHom (ψ.stalkMap n).hom)
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

theorem etale_src {N V X : Scheme.{u}} (ψ : N ⟶ V) (h : V ⟶ X) [Etale ψ] [Surjective ψ] [Etale (ψ ≫ h)]
    [LocallyOfFinitePresentation h] : Etale h := by
  have hfl : Flat h := Flat.of_stalkMap h fun v => by
    obtain ⟨n, rfl⟩ := ψ.surjective v
    have := Flat.stalkMap (ψ ≫ h) n
    rw [Scheme.Hom.stalkMap_comp] at this
    exact flat_src_hom _ _ (stalkMap_faithfullyFlat_of_etale ψ n) this
  have hun : FormallyUnramified h :=
    HasRingHomProperty.of_stalkMap RingHom.FormallyUnramified.ofLocalizationPrime fun v => by
      obtain ⟨n, rfl⟩ := ψ.surjective v
      have := FormallyUnramified.stalkMap (ψ ≫ h) n
      rw [Scheme.Hom.stalkMap_comp] at this
      have hs : (ψ.stalkMap n).hom.FormallySmooth := by
        have := ψ.smoothLocus_eq_top
        exact Scheme.Hom.mem_smoothLocus.mp (this ▸ trivial)
      exact unr_src_hom _ _ (stalkMap_faithfullyFlat_of_etale ψ n) hs (FormallyUnramified.stalkMap ψ n) this
  exact Etale.of_formallyUnramified_of_flat h



set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem et_appLE_of_iso {V W : Scheme.{u}} (f : V ⟶ W) [LocallyOfFinitePresentation f] (x : V)
    (H : IsIso (f.stalkMap x)) :
    ∃ (U : W.Opens) (_ : IsAffineOpen U) (A : V.Opens) (_ : IsAffineOpen A) (hAU : A ≤ f ⁻¹ᵁ U),
      x ∈ A ∧ (f.appLE U A hAU).hom.Etale := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨A, hA, rfl⟩, hxA, hAU⟩ :=
    V.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.2.preimage f.continuous)
  have := f.finitePresentation_appLE hU hA hAU
  algebraize [(f.appLE U A hAU).hom]
  let p := (hU.primeIdealOf ⟨f x, hAU hxA⟩).asIdeal
  let q := (hA.primeIdealOf ⟨x, hxA⟩).asIdeal
  have : q.LiesOver p :=
    ⟨congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU A hA hAU hxA).1).symm⟩
  let := Localization.AtPrime.algebraOfLiesOver p q
  have hI := (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms CommRingCat)
    (IsAffineOpen.arrowStalkMapIso f U hU A hA hAU hxA)).mp H
  have hb : Function.Bijective (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) := by
    have : IsIso (CommRingCat.ofHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q))) := hI
    exact ConcreteCategory.bijective_of_isIso
      (CommRingCat.ofHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)))
  have : Algebra.FormallyEtale (Localization.AtPrime p) (Localization.AtPrime q) :=
    Algebra.FormallyEtale.of_equiv (AlgEquiv.ofBijective (Algebra.ofId _ _) hb)
  have : Algebra.FormallyEtale Γ(W, U) (Localization.AtPrime p) := .of_isLocalization p.primeCompl
  have : Algebra.FormallyEtale Γ(W, U) (Localization.AtPrime q) :=
    Algebra.FormallyEtale.comp Γ(W, U) (Localization.AtPrime p) (Localization.AtPrime q)
  obtain ⟨r, hrx, hr⟩ := Algebra.exists_etale_of_isEtaleAt (R := Γ(W, U)) q
  refine ⟨_, hU, _, hA.basicOpen r, (V.basicOpen_le r).trans hAU, ?_, ?_⟩
  · rwa [← PrimeSpectrum.mem_basicOpen, IsAffineOpen.primeIdealOf,
      ← hA.fromSpec_preimage_basicOpen, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply,
      IsAffineOpen.isoSpec_hom, IsAffineOpen.toSpecΓ_fromSpec] at hrx
  · have := hA.isLocalization_basicOpen r
    rw [← RingHom.etale_algebraMap] at hr
    convert!
      RingHom.Etale.propertyIsLocal.respectsIso.1 _
        (IsLocalization.algEquiv (.powers r) _ Γ(V, V.basicOpen r)).toRingEquiv hr
    ext
    dsimp
    simp only [IsScalarTower.algebraMap_apply Γ(W, U) Γ(V, A) (Localization _),
      IsLocalization.map_eq]
    simp only [RingHom.algebraMap_toAlgebra, RingHomCompTriple.comp_apply, ← ConcreteCategory.comp_apply,
      Scheme.Hom.appLE_map]

theorem et_of_iso {V W : Scheme.{u}} (f : V ⟶ W) [LocallyOfFinitePresentation f] (x : V)
    (H : IsIso (f.stalkMap x)) : ∃ N : V.Opens, x ∈ N ∧ Etale (N.ι ≫ f) := by
  obtain ⟨U, hU, A, hA, hAU, hx, he⟩ := et_appLE_of_iso f x H
  have : IsAffine U := hU
  have : IsAffine A := hA
  have : Etale (f.resLE U A hAU) := by
    rw [HasRingHomProperty.iff_of_isAffine (P := @Etale)]
    exact (RingHom.Etale.propertyIsLocal.respectsIso.arrow_mk_iso_iff
      (arrowResLEAppIso f U A hAU)).mpr he
  refine ⟨A, hx, ?_⟩
  rw [← Scheme.Hom.resLE_comp_ι f hAU]
  infer_instance

theorem etDesc {Z X U : SmallScheme₃} (q : Z ⟶ X) (g : U ⟶ X) [IsFinite q] [IsLocallyNoetherian X] [Etale g]
    (N : (pullback q g).Opens) (hN : Etale (N.ι ≫ pullback.snd q g)) (t : ↥(pullback q g)) (ht : t ∈ N) :
    ∃ V : Z.Opens, pullback.fst q g t ∈ V ∧ Etale (V.ι ≫ q) := by
  let V : Z.Opens := ⟨Set.range (N.ι ≫ pullback.fst q g), (N.ι ≫ pullback.fst q g).isOpenMap.isOpen_range⟩
  have hr : Set.range (N.ι ≫ pullback.fst q g) ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]; exact subset_rfl
  let ψ : N.toScheme ⟶ V.toScheme := IsOpenImmersion.lift V.ι (N.ι ≫ pullback.fst q g) hr
  have hψ : ψ ≫ V.ι = N.ι ≫ pullback.fst q g := IsOpenImmersion.lift_fac _ _ _
  have : Etale ψ := by
    have : Etale (ψ ≫ V.ι) := by rw [hψ]; infer_instance
    exact Etale.of_comp ψ V.ι
  have : Surjective ψ := ⟨fun v => by
    obtain ⟨n, hn⟩ := v.2
    refine ⟨n, V.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hψ, hn]; rfl⟩
  have : Etale (ψ ≫ V.ι ≫ q) := by
    rw [← Category.assoc, hψ, Category.assoc, pullback.condition, ← Category.assoc]; infer_instance
  have : LocallyOfFinitePresentation (V.ι ≫ q) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨n, hn⟩ : t ∈ Set.range N.ι := by rw [Scheme.Opens.range_ι]; exact ht
  exact ⟨V, ⟨n, by rw [Scheme.Hom.comp_apply, hn]⟩, etale_src ψ (V.ι ≫ q)⟩

theorem etNbhd {Z X : SmallScheme₃} (q : Z ⟶ X) [IsFinite q] [IsLocallyNoetherian X] (K : Type) [Field K] [IsAlgClosed K]
    (zb : Sp K ⟶ Z) :
    ∃ (U : SmallScheme₃) (g : U ⟶ X) (_ : Etale g) (V : (pullback q g).Opens) (vb : Sp K ⟶ V.toScheme),
      IsFinite (V.ι ≫ pullback.snd q g) ∧ vb ≫ V.ι ≫ pullback.fst q g = zb ∧
      ∀ b : Sp K ⟶ V.toScheme, b ≫ V.ι ≫ pullback.snd q g = vb ≫ V.ι ≫ pullback.snd q g → b = vb := by
  exact etNbhdG q K zb

theorem pt_eq_fld {K : Type} [Field K] (p p' : PrimeSpectrum K) : p = p' := by
  have := p.isPrime
  have := p'.isPrime
  ext1
  rw [Ideal.eq_bot_of_prime p.asIdeal, Ideal.eq_bot_of_prime p'.asIdeal]

theorem res_pt (R : Type) [CommRing R] [IsLocalRing R] (p : Sp (IsLocalRing.ResidueField R)) :
    spectrumMap₂ (IsLocalRing.residue R) p = IsLocalRing.closedPoint R := by
  rw [Spec.map_apply, pt_eq_fld p (IsLocalRing.closedPoint _), CommRingCat.hom_ofHom]
  exact IsLocalRing.comap_closedPoint _

theorem etLoc (k : Fld) [NumberField k] (w : Pl k) (v : Over k w) (Z X U : SmallScheme₃) (f : X ⟶ Sp (LocalizedIntegers w))
    (q : Z ⟶ X) (g : U ⟶ X) (V : (pullback q g).Opens) (u : Sp (ClosureValuationRing v.P) ⟶ U) (a : Sp (ClosureValuationRing v.P) ⟶ V.toScheme)
    (W : U.Opens) (hW : IsAffineOpen W) (hW' : IsAffineOpen ((V.ι ≫ pullback.snd q g) ⁻¹ᵁ W))
    (hx : (V.ι ≫ pullback.snd q g) (a (IsLocalRing.closedPoint (ClosureValuationRing v.P))) ∈ W) :
    Smooth f → IsFinite q → Flat (q ≫ f) → IsFiniteEtale (bcMap (f := q ≫ f) (f' := f) (LocalizedIntegers.toK w) q rfl) → Etale g →
    IsFinite (V.ι ≫ pullback.snd q g) → u ≫ g ≫ f = spectrumMap₂ v.toO → a ≫ V.ι ≫ pullback.snd q g = u →
    (∀ a' : Sp (ClosureValuationRing v.P) ⟶ V.toScheme, a' ≫ V.ι ≫ pullback.snd q g = u → a' = a) →
    letI := ((V.ι ≫ pullback.snd q g).appLE W _ le_rfl).hom.toAlgebra
    Function.Bijective (algebraMap (Localization.AtPrime (hW.primeIdealOf ⟨_, hx⟩).asIdeal)
      (Localization (Algebra.algebraMapSubmonoid Γ(V.toScheme, (V.ι ≫ pullback.snd q g) ⁻¹ᵁ W)
        (hW.primeIdealOf ⟨_, hx⟩).asIdeal.primeCompl))) := by
  intro hsm hfin hfl hfe hg hVf hu ha hun
  have hR := etRegLoc k w v Z X U f q g V u a W hW hW' hx
  have hG := etGenLoc k w v Z X U f q g V u a W hW hW' hx
  have hP := etPtsLoc k w v Z X U f q g V u a W hW hW' hx
  let _ := ((V.ι ≫ pullback.snd q g).appLE W _ le_rfl).hom.toAlgebra
  have := isDiscreteValuationRing_ow w
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (LocalizedIntegers w)
  have : Smooth (g ≫ f) := inferInstance
  obtain ⟨hd, hic⟩ := norm_loc (g ≫ f) W hW _ hx
  have : Module.Finite Γ(U, W) Γ(V.toScheme, (V.ι ≫ pullback.snd q g) ⁻¹ᵁ W) := by
    have h := IsFinite.finite_app (V.ι ≫ pullback.snd q g) W hW
    rw [Scheme.Hom.app_eq_appLE] at h
    exact RingHom.finite_algebraMap.mp h
  obtain ⟨_, O, hO, hsΩ, h1, h2⟩ := hP π hπ hsm hfin hfl hfe hg hVf hu ha hun
  have hs : algebraMap Γ(U, W) (Localization.AtPrime (hW.primeIdealOf ⟨_, hx⟩).asIdeal)
      (sLoc w (g ≫ f) W π) ≠ 0 := fun h0 => hsΩ (by rw [h0, map_zero])
  exact bij_core O hO _ hs (isIntegrallyClosedIn_away _ hs) hsΩ (hR π hπ hsm hfin hfl hfe hg hVf hu ha hun)
    (hG π hπ hsm hfin hfl hfe hg hVf hu ha hun) h1 h2

theorem etStalk (k : Fld) [NumberField k] (w : Pl k) (v : Over k w) (Z X U : SmallScheme₃) (f : X ⟶ Sp (LocalizedIntegers w))
    (q : Z ⟶ X) (g : U ⟶ X) (V : (pullback q g).Opens) (u : Sp (ClosureValuationRing v.P) ⟶ U) (a : Sp (ClosureValuationRing v.P) ⟶ V.toScheme) :
    Smooth f → IsFinite q → Flat (q ≫ f) → IsFiniteEtale (bcMap (f := q ≫ f) (f' := f) (LocalizedIntegers.toK w) q rfl) → Etale g →
    IsFinite (V.ι ≫ pullback.snd q g) → u ≫ g ≫ f = spectrumMap₂ v.toO → a ≫ V.ι ≫ pullback.snd q g = u →
    (∀ a' : Sp (ClosureValuationRing v.P) ⟶ V.toScheme, a' ≫ V.ι ≫ pullback.snd q g = u → a' = a) →
    IsIso ((V.ι ≫ pullback.snd q g).stalkMap (a (IsLocalRing.closedPoint (ClosureValuationRing v.P)))) := by
  intro hsm hfin hfl hfe hg hVf hu ha hun
  set ψ := V.ι ≫ pullback.snd q g with hψ
  set c := IsLocalRing.closedPoint (ClosureValuationRing v.P)
  have hac : ψ (a c) = u c := by rw [← ha]; rfl
  obtain ⟨W, hW, hxW, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp U.isBasis_affineOpens
    (TopologicalSpace.Opens.mem_top (u c))
  have hW' : IsAffineOpen (ψ ⁻¹ᵁ W) := hW.preimage ψ
  have hx : u c ∈ (W : U.Opens) := hxW
  have hax : a c ∈ ψ ⁻¹ᵁ W := by show ψ (a c) ∈ W; rw [hac]; exact hx
  have hB := etLoc k w v Z X U f q g V u a W hW hW' hax hsm hfin hfl hfe hg hVf hu ha hun
  let _ := (ψ.appLE W _ le_rfl).hom.toAlgebra
  apply iso_stalk_of_bij ψ W hW _ hW' le_rfl hax
  exact bij_loc _ _ _ hB


theorem etCount (k : Fld) [NumberField k] (w : Pl k) (v : Over k w) (Z X U : SmallScheme₃) (f : X ⟶ Sp (LocalizedIntegers w))
    (q : Z ⟶ X) (g : U ⟶ X) (V : (pullback q g).Opens) (u : Sp (ClosureValuationRing v.P) ⟶ U) (a : Sp (ClosureValuationRing v.P) ⟶ V.toScheme) :
    Smooth f → IsFinite q → Flat (q ≫ f) → IsFiniteEtale (bcMap (f := q ≫ f) (f' := f) (LocalizedIntegers.toK w) q rfl) → Etale g →
    IsFinite (V.ι ≫ pullback.snd q g) → u ≫ g ≫ f = spectrumMap₂ v.toO → a ≫ V.ι ≫ pullback.snd q g = u →
    (∀ a' : Sp (ClosureValuationRing v.P) ⟶ V.toScheme, a' ≫ V.ι ≫ pullback.snd q g = u → a' = a) →
    ∃ N : (pullback q g).Opens, ⊤ ≤ (spectrumMap₂ (IsLocalRing.residue (ClosureValuationRing v.P)) ≫ a ≫ V.ι) ⁻¹ᵁ N ∧
      Etale (N.ι ≫ pullback.snd q g) := by
  intro hsm hfin hfl hfe hg hVf hu ha hun
  have hI := etStalk k w v Z X U f q g V u a hsm hfin hfl hfe hg hVf hu ha hun
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (g ≫ f)
  have : LocallyOfFinitePresentation (V.ι ≫ pullback.snd q g) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨N', hxN', hN'⟩ := et_of_iso _ _ hI
  refine ⟨V.ι ''ᵁ N', fun p _ => ?_, ?_⟩
  · have hp := res_pt (ClosureValuationRing v.P) p
    show (spectrumMap₂ (IsLocalRing.residue (ClosureValuationRing v.P)) ≫ a ≫ V.ι) p ∈ V.ι ''ᵁ N'
    rw [Scheme.Hom.comp_apply, hp]
    exact ⟨_, hxN', rfl⟩
  · rw [← V.ι.isoImage_inv_ι N', Category.assoc, Category.assoc]
    infer_instance

end RankOneFiniteExtension
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
noncomputable section
namespace IwahoriModel
namespace RankOneFiniteExtension
open UnitarySimilitudeShimura

theorem range_sub_loc {R : Type} [CommRing R] [IsLocalRing R] {Y : SmallScheme₃} (a : Sp R ⟶ Y) (W : Y.Opens)
    (h : a (IsLocalRing.closedPoint R) ∈ W) : Set.range a ⊆ W := by
  rintro _ ⟨s, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint s).map a.continuous).mem_open W.isOpen h

end RankOneFiniteExtension
open UnitarySimilitudeShimura

open RankOneFiniteExtension in
theorem IwahoriLevelModel₂.etOne : IwahoriLevelModel₂.EtOne := by
  intro k _ w v Z X f q z y hsm hfin hfl hfe hzy huniq
  have := hsm
  have := hfin
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsAlgClosed (primeResidueField v.P) := (EtaleCohomologyTheory.Van.trait_OP' v.P).cl'
  have : HenselianLocalRing (ClosureValuationRing v.P) := (EtaleCohomologyTheory.Van.trait_OP' v.P).toHenselianLocalRing
  obtain ⟨U, g, hg, V, vb, hVf, hvz, hvu⟩ := etNbhd q (primeResidueField v.P) z.1
  set ρ := spectrumMap₂ (IsLocalRing.residue (ClosureValuationRing v.P)) with hρ
  set ub := vb ≫ V.ι ≫ pullback.snd q g with hub
  have hw : ρ ≫ y.1 ≫ q = ub ≫ g := by
    rw [← Category.assoc, hzy, ← hvz, hub]
    simp only [Category.assoc, pullback.condition]
  let e := pullback.lift ρ ub hw
  obtain ⟨s, hs1, hs2⟩ := exists_section_comp_eq_of_etale_of_henselianLocalRing
    (pullback.fst (y.1 ≫ q) g) e (pullback.lift_fst _ _ _)
  set uo := s ≫ pullback.snd (y.1 ≫ q) g with huo
  have huog : uo ≫ g = y.1 ≫ q := by
    rw [huo, Category.assoc, ← pullback.condition, ← Category.assoc, hs1, Category.id_comp]
  have huor : ρ ≫ uo = ub := by
    rw [huo, ← Category.assoc, hs2, pullback.lift_snd]
  let a0 := pullback.lift y.1 uo huog.symm
  have ha0 : ρ ≫ a0 = vb ≫ V.ι := by
    apply pullback.hom_ext
    · simp only [Category.assoc, a0, pullback.lift_fst]
      rw [hzy, hvz]
    · simp only [Category.assoc, a0, pullback.lift_snd]
      rw [huor, hub]
  let p0 : Sp (primeResidueField v.P) := IsLocalRing.closedPoint (primeResidueField v.P)
  have hr : Set.range a0 ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    apply range_sub_loc
    rw [← res_pt (ClosureValuationRing v.P) p0, ← Scheme.Hom.comp_apply, ← hρ, ha0, Scheme.Hom.comp_apply]
    exact (vb p0).2
  let a := IsOpenImmersion.lift V.ι a0 hr
  have haι : a ≫ V.ι = a0 := IsOpenImmersion.lift_fac _ _ _
  have hu : uo ≫ g ≫ f = spectrumMap₂ v.toO := by
    rw [← Category.assoc, huog, Category.assoc, y.2]
  have ha : a ≫ V.ι ≫ pullback.snd q g = uo := by
    rw [← Category.assoc, haι, pullback.lift_snd]
  have hun : ∀ a' : Sp (ClosureValuationRing v.P) ⟶ V.toScheme, a' ≫ V.ι ≫ pullback.snd q g = uo → a' = a := by
    intro a' ha'
    have hres : ρ ≫ a' = vb := hvu _ (by rw [Category.assoc, ha', huor])
    have hq : (a' ≫ V.ι ≫ pullback.fst q g) ≫ q = uo ≫ g := by
      simp only [Category.assoc, pullback.condition]
      rw [← ha']
      simp only [Category.assoc]
    let y' : Pts (q ≫ f) v.toO := ⟨a' ≫ V.ι ≫ pullback.fst q g, by
      rw [← Category.assoc, hq, Category.assoc, hu]⟩
    have hyy := huniq y' (by show (a' ≫ V.ι ≫ pullback.fst q g) ≫ q = y.1 ≫ q; rw [hq, huog])
      (by show ρ ≫ a' ≫ V.ι ≫ pullback.fst q g = z.1; rw [← Category.assoc, hres, hvz])
    have h1 : a' ≫ V.ι ≫ pullback.fst q g = y.1 := congrArg Subtype.val hyy
    have h2 : a' ≫ V.ι = a0 := by
      apply pullback.hom_ext
      · simp only [Category.assoc, a0, pullback.lift_fst]; exact h1
      · simp only [Category.assoc, a0, pullback.lift_snd]; exact ha'
    exact (cancel_mono V.ι).1 (h2.trans haι.symm)
  obtain ⟨N, hN1, hN2⟩ := etCount k w v Z X U f q g V uo a hsm hfin hfl hfe hg hVf hu ha hun
  have ht : (ρ ≫ a ≫ V.ι) p0 ∈ N := hN1 (show p0 ∈ (⊤ : (Sp (primeResidueField v.P)).Opens) from trivial)
  obtain ⟨V', hV', hV'e⟩ := etDesc q g N hN2 _ ht
  have hfz : (ρ ≫ a ≫ V.ι) ≫ pullback.fst q g = z.1 := by
    simp only [Category.assoc]
    rw [reassoc_of% haι, pullback.lift_fst, hzy]
  refine ⟨V', fun p _ => ?_, hV'e⟩
  have hp : p = p0 := pt_eq_fld _ _
  show z.1 p ∈ V'
  rw [hp, ← hfz, Scheme.Hom.comp_apply]
  exact hV'

end IwahoriModel
end
end
