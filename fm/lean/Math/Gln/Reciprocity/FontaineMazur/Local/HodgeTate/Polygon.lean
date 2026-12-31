import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.Weights
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.FontaineExteriorWeights
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.ExteriorPowerTraces
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.FrobeniusDivisibility
import Gln.Reciprocity.FontaineMazur.Local.Periods.HodgeTateRange.Main
import Gln.Reciprocity.FontaineMazur.DeRham.Main

noncomputable section

namespace FontaineMazurTheory.Local.Hodge

open Character Matrix NumberField Science.ChevalleyTensorSemisimple
open DeRham.Kummer (action positive decomposition CoefficientsIn)
open Traces.Galois (normCharacter inclusion)

namespace Polygon

open PeriodRingTheory

variable {ℓ r w : ℕ} [Fact ℓ.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] (e : Ω →+* PadicAlgCl ℓ)

local notation "𝒪" => DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ
local notation "𝐂" => CompletedAlgebraicClosure (PadicInt ℓ) (Padic ℓ)
local notation "𝕜" => PadicAlgCl ℓ

def localNorm : GalK ℚ_[ℓ] →* ℚ_[ℓ] := PadicInt.Coe.ringHom.toMonoidHom.comp ((normCharacter Ω ℓ).comp (decomposition e))

theorem eq_decomposition {g : GalK ℚ_[ℓ]} {σ : Gal(Ω/ℚ)} (h : ∀ x, e (σ x) = g (e x)) : σ = decomposition e g :=
  AlgEquiv.ext fun x => e.injective ((h x).trans (DeRham.Kummer.decomposition_apply ..).symm)

theorem invariants_eq (ρ : Gal(Ω/ℚ) →* GL (Fin r) 𝕜) :
    invariants ρ e = fixedPeriods (action ℓ) fun g => (ρ (decomposition e g)).val := by
  refine Set.ext fun d => ⟨fun h g => h g _ _ (DeRham.Kummer.decomposition_apply e g) (DeRham.Kummer.isLift_action g), fun h g σ φ comm lift => ?_⟩
  obtain rfl := eq_decomposition e comm
  obtain rfl : φ = (action ℓ g).toAlgHom := AlgHom.ext (RingHom.congr_fun ((isLift_iff 𝐂 g _).1 lift))
  exact h g

theorem exists_of_fixed (c : 𝐂) (h : ∀ g : GalK ℚ_[ℓ], g • c = c) : ∃ a, qC ℓ 𝒪 𝐂 a = c := by
  obtain ⟨y, rfl⟩ := exists_eq_of_fixed (p := ℓ) (c := c) ⊤ isOpen_univ fun g _ => h g
  obtain ⟨a, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[ℓ]) y).2 fun g =>
    (toC ℤ_[ℓ] ℚ_[ℓ]).injective (by simpa only [smul_toCompletion] using h g)
  have e : qC ℓ 𝒪 𝐂 = (toC ℤ_[ℓ] ℚ_[ℓ]).comp (algebraMap ℚ_[ℓ] _) :=
    IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[ℓ]) (RingHom.ext DeRham.Kummer.padicToCompletion_coe)
  exact ⟨a, RingHom.congr_fun e a⟩

theorem separated {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {t : A} (irr : Irreducible t) (x : A)
    (h : ∀ n, t ^ n ∣ x) : x = 0 :=
  by_contra fun ne => (FiniteMultiplicity.of_not_isUnit irr.not_isUnit ne).elim fun _ k => k (h _)

theorem pow_fixed {k A B G : Type} [Field k] [CommRing A] [Field B] [Algebra k B] [Group G] {α : G →* B ≃ₐ[k] B} {ι : A →+* B}
    {t : A} {g : G} {c : k} (period : α g⁻¹ (ι t) = algebraMap k B c * ι t) {n : ℕ} (one : c ^ n = 1) : α g (ι (t ^ n)) = ι (t ^ n) := by
  have : α g⁻¹ (ι (t ^ n)) = ι (t ^ n) := by rw [map_pow, map_pow, period, mul_pow, ← map_pow, one, map_one, one_mul]
  rw [map_inv] at this
  exact ((α g).symm_apply_eq.1 this).symm

variable [IsAlgClosed Ω]

theorem exists_isFontaine : ∃ t, (∀ i, fil ℓ 𝒪 i = .span {t ^ i}) ∧
    IsFontaine (action ℓ) (localNorm e) (toB ℓ 𝒪) (thetaP ℓ 𝒪 𝐂) (fun g => (deRhamPlusAction ℓ 𝒪 g).toRingHom) t (qp ℓ 𝒪) := by
  obtain ⟨t, hfil, ne, period⟩ := DeRham.Kummer.exists_normPeriod e
  have irr := irreducible_of_fil hfil
  have inj : Function.Injective (toB ℓ 𝒪) := IsFractionRing.injective _ _
  have ker x : thetaP ℓ 𝒪 𝐂 x = 0 ↔ t ∣ x := by rw [← mem_fil_one, hfil, Ideal.mem_span_singleton]
  refine ⟨t, fun i => by rw [fil_eq_pow 𝐂, hfil, Ideal.span_singleton_pow], inj, fun _ => rfl, DeRham.Kummer.action_toB, theta_deRhamPlusAction, ne, period, ker,
    separated irr, fun b => (DeRham.Kummer.eventually_pow_mul_mem irr b).exists, fun c n nz eq => ?_, exists_of_fixed⟩
  have cont : Continuous (localNorm e) :=
    continuous_subtype_val.comp ((Traces.Galois.continuous_normCharacter Ω ℓ).comp (DeRham.Kummer.continuous_decomposition e))
  replace cont : Continuous (localNorm e).toHomUnits := Units.continuous_iff.2 ⟨cont, cont.comp continuous_inv⟩
  obtain ⟨U, hU, one⟩ := sen_one (O := ℤ_[ℓ]) ⊤ isOpen_univ ((localNorm e).toHomUnits ^ n) (cont.zpow n) nz fun g _ => by
    rw [MonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val]; exact eq g
  by_contra ne
  exact pow_ne_zero _ irr.ne_zero <| eq_zero_of_fixed_fil U hU ((ker _).2 (dvd_pow_self t (Int.natAbs_ne_zero.2 ne))) fun g m =>
    inj <| (DeRham.Kummer.action_toB g _).symm.trans <| pow_fixed (period g) <|
      congrArg Units.val ((pow_natAbs_eq_one (a := (localNorm e).toHomUnits g)).2 (one g m.1 m.2))

variable {e} {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)}

theorem continuous_units (cont : Continuous R) : Continuous R.toHomUnits := Units.continuous_iff.2 ⟨cont, cont.comp continuous_inv⟩

theorem coefficientsIn {S} (h : IsAdmissible (action ℓ) (fun g => R (decomposition e g)) S) : CoefficientsIn S R.toHomUnits := by
  intro e' φ v
  obtain ⟨b, rfl⟩ := DeRham.Kummer.exists_eq_comp e e'
  obtain ⟨ψ, eq⟩ : ∃ ψ : Matrix (Fin r) (Fin r) 𝕜 →ₗ[ℚ_[ℓ]] ℚ_[ℓ], ∀ X, ψ X = φ ((R b⁻¹ * X * R b) *ᵥ v) :=
    ⟨φ ∘ₗ (mulVecBilin ℚ_[ℓ] ℚ_[ℓ]).flip v ∘ₗ .mulLeftRight ℚ_[ℓ] (R b⁻¹, R b), fun _ => rfl⟩
  refine ⟨_, h ψ, fun g σ comm => congrArg _ ?_⟩
  rw [eq, eq_decomposition _ comm, DeRham.Kummer.decomposition_comp, MonoidHom.coe_toHomUnits, R.map_mul, R.map_mul]

theorem isEffective [Inputs.EllipticCurves] (cont : Continuous R) (ss : (ofMatrix R).IsSemisimpleRepresentation)
    (ar : Arith ⊤ w fun g => (R g).trace) (h : IsAdmissible (action ℓ) (fun g => R (decomposition e g)) ⊤) :
    IsEffective (action ℓ) (toB ℓ 𝒪) fun g => R (decomposition e g) := fun d m => by
  obtain ⟨bad, ar⟩ := ar
  rw [← (inclusion Ω ℚ).range_eq_top.2 fun g => ⟨g, rfl⟩] at ar
  refine Periods.Range.exists_eq_sum_toB e (continuous_units cont) (coefficientsIn h) ss ⟨bad, _, ar, fun _ => rfl⟩ fun g σ eq => ?_
  obtain rfl : σ = decomposition e g := eq
  exact m g

theorem isTrace (R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) 𝕜) : IsTrace ⊤ fun g => (R g).trace :=
  ⟨by simp, r, R.comp (Subgroup.subtype _), fun _ => rfl⟩

theorem divides_zero {bad} (cont : Continuous R) (unramified : ∀ g ∈ inertiaOutside Ω bad, R g = 1)
    (h : IsAdmissible (action ℓ) (fun g => R (decomposition e g)) (positive ℓ)) : Divides 0 ⊤ fun g => (R g).trace := by
  obtain ⟨n, M, cM, uM, periods, coeff⟩ := (coefficientsIn h).exists_lattice le_rfl (continuous_units cont) <| by
    refine ((bad.erase 0).finite_toSet.biUnion fun p m =>
      Ring.HasFiniteQuotients.finite_setOf_mem (p : 𝓞 ℚ) (Nat.cast_ne_zero.2 (Finset.ne_of_mem_erase m))).subset ?_
    rintro 𝔭 ⟨𝔓, max, _, σ, m, ne⟩
    obtain ⟨p, hp, mem⟩ : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 Ω) ∈ 𝔓 :=
      have : NeZero 𝔓 := ⟨Ideal.IsMaximal.ne_bot_of_isIntegral_int 𝔓⟩
      ⟨_, Nat.absNorm_under_prime 𝔓, Int.absNorm_under_mem 𝔓⟩
    exact Set.mem_biUnion (Finset.mem_erase.2 ⟨hp.ne_zero, by_contra fun good =>
      ne (Units.ext (unramified _ (inertia_le_inertiaOutside good hp max mem m)))⟩) ((Ideal.mem_of_liesOver 𝔓 𝔭 _).2 (by rwa [map_natCast]))
  obtain ⟨c, eq⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 coeff
  have coeff : DeRham.Purity.IsCoefficientOn ⊤ (fun g => (R g).trace) (DeRham.Purity.overClosure M) :=
    ⟨∑ a, c a • entryLinearMap _ _ a.1 a.2, fun g _ => (congrFun eq g).symm.trans <| by
      rw [Finset.sum_apply, LinearMap.sum_apply]; rfl⟩
  obtain ⟨_, χ, each, sum⟩ := (isTrace R).exists_eq_sum
  rw [sum]
  refine (Finset.sum_induction _ (fun τ => IsTrace ⊤ τ ∧ Divides 0 ⊤ τ) (fun _ _ a b => ⟨a.1.add b.1, a.2.add a.1 b.1 b.2⟩)
    ⟨isTrace_zero, .zero⟩ fun i _ => ⟨(each i).2.left, ?_⟩).2
  obtain ⟨_, _, _, ar, summand⟩ := (DeRham.latticesAreIntegral.hasIntegralTraces cM uM periods).exists_isSummand uPlus
    (H := ⊤) isOpen_univ (each i).1 (coeff.of_isSummand (each i).2)
  exact Arith.divides_zero ⟨_, ar.of_isSummand summand⟩

section

variable {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {χ : Gal(Ω/ℚ) →* PadicAlgCl ℓ} (hχ : IsTate χ)
include hχ

theorem divides_of_twist (t : IsTrace ⊤ τ) (m : ℕ) (d : Divides 0 ⊤ (τ * (⇑χ)⁻¹ ^ m)) : Divides m ⊤ τ := by
  induction m generalizing τ with
  | zero => simpa using d
  | succ m ih => exact (divides_twist hχ t).1 (ih ((isCharacterOn_hom χ).inv.isTrace t) (by rwa [mul_assoc, ← pow_succ']))

theorem exists_arith (ar : Arith ⊤ w τ) (m : ℕ) (d : Divides m ⊤ τ) : ∃ w, Arith ⊤ w (τ * (⇑χ)⁻¹ ^ m) := by
  induction m generalizing τ w with
  | zero => exact ⟨w, by simpa⟩
  | succ m ih =>
    obtain ⟨r, rank, zero, -⟩ := ar.isTrace.exists_rank
    by_cases e : r = 0
    · exact ⟨w, by simpa [zero e] using ar⟩
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' (ar.two_le d.one (by simpa [rank]))
    rw [pow_succ', ← mul_assoc]
    exact ih (ar.twist d.one hχ) ((divides_twist hχ ar.isTrace).2 d)

end

theorem exists_twist {G L : Type} [Group G] [Field L] [CharZero L] [IsAlgClosed L] {R : G →* Matrix (Fin r) (Fin r) L}
    (ss : (ofMatrix R).IsSemisimpleRepresentation) (χ : G →* L) (k m : ℕ) : ∃ R' : G →* Matrix (Fin (r.choose k)) (Fin (r.choose k)) L,
      (∀ g, R' g = (χ g ^ m)⁻¹ • Wedge.wedge k (R g)) ∧ (ofMatrix R').IsSemisimpleRepresentation := by
  obtain ⟨R', eq⟩ : ∃ R' : G →* Matrix _ _ L, ∀ g, R' g = (χ g ^ m)⁻¹ • Wedge.wedge k (R g) :=
    ⟨⟨⟨fun g => (χ g ^ m)⁻¹ • Wedge.wedge k (R g), by simp⟩, by simp [smul_smul, mul_pow]⟩, fun _ => rfl⟩
  have := semisimple_of_hasCoeffsIn ss <| hasCoeffsIn_ofMatrix (σ := (Wedge.wedge k).comp R) fun s t => by
    convert Subalgebra.sum_mem (t := .univ) _ fun (π : Equiv.Perm (Fin k)) _ => Subalgebra.zsmul_mem _
      (Subalgebra.prod_mem (t := .univ) _ fun i _ => entry_mem R (Wedge.pick s (π i)) (Wedge.pick t i)) (Equiv.Perm.sign π) using 2
    simp [Wedge.wedge_apply, det_apply']
  have iff (W : Submodule L _) g v : ofMatrix R' g v ∈ W ↔ ofMatrix ((Wedge.wedge k).comp R) g v ∈ W := by
    change R' g *ᵥ v ∈ W ↔ Wedge.wedge k (R g) *ᵥ v ∈ W
    rw [eq, smul_mulVec, W.smul_mem_iff (inv_ne_zero (pow_ne_zero _ (IsFontaine.character_ne_zero χ g)))]
  exact ⟨R', eq, by simpa only [semisimple_iff, iff] using this⟩

variable (e R) in
def Decides (h : Multiset ℕ) : Prop :=
  ∀ (k m : ℕ) (R' : GalK ℚ_[ℓ] → Matrix _ _ 𝕜), (∀ g, R' g = (localNorm e g ^ m)⁻¹ • Wedge.wedge k (R (decomposition e g))) →
    IsAdmissible (action ℓ) R' ⊤ ∧ (IsEffective (action ℓ) (toB ℓ 𝒪) R' → ∀ s ∈ h.powersetCard k, m ≤ s.sum) ∧
      ((∀ s ∈ h.powersetCard k, m ≤ s.sum) → IsAdmissible (action ℓ) R' (positive ℓ))

theorem Decides.divides_iff [Inputs.EllipticCurves] {h bad} (powers : Decides e R h) (cont : Continuous R)
    (ss : (ofMatrix R).IsSemisimpleRepresentation) (ar : IsArithmetic bad ⊤ w fun g => (R g).trace)
    (unramified : ∀ g ∈ inertiaOutside Ω bad, R g = 1) (k m : ℕ) :
    Divides m ⊤ (exterior k fun g => (R g).trace) ↔ ∀ s ∈ h.powersetCard k, m ≤ s.sum := by
  obtain ⟨χ, hχ, value⟩ : ∃ χ : Gal(Ω/ℚ) →* 𝕜, IsTate χ ∧ ∀ g, χ (decomposition e g) = algebraMap ℚ_[ℓ] 𝕜 (localNorm e g) :=
    ⟨_, isTate_inverseCyclotomic Ω ℓ, fun _ => IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] 𝕜 _⟩
  obtain ⟨R', eq, ss'⟩ := exists_twist ss χ k m
  obtain ⟨admissible, le, ge⟩ := powers k m (fun g => R' (decomposition e g)) fun g => by
    rw [eq, value, ← RingHom.map_pow, ← map_inv₀ (algebraMap ℚ_[ℓ] 𝕜), algebraMap_smul]
  have cont' : Continuous R' := by
    have a : Continuous fun g => (χ g ^ m)⁻¹ :=
      (hχ.isArithmetic.continuous.pow m).inv₀ fun g => pow_ne_zero _ (IsFontaine.character_ne_zero χ g)
    rw [funext eq]
    exact a.smul ((Wedge.continuous_wedge (k := k)).comp cont)
  have trace : exterior k (fun g => (R g).trace) * (⇑χ)⁻¹ ^ m = fun g => (R' g).trace := funext fun g => by
    simp [eq, exterior_eq_trace R fun _ => rfl, mul_comm]
  refine ⟨fun d => ?_, fun sums => divides_of_twist hχ (isTrace_exterior ar.isTrace k) m ?_⟩
  · obtain ⟨_, ar'⟩ := exists_arith hχ ⟨_, isArithmetic_exterior ar k⟩ m d
    rw [trace] at ar'
    exact le (isEffective cont' ss' ar' admissible)
  rw [trace]
  refine divides_zero (bad := bad) cont' (fun g mem => ?_) (ge sums)
  have one := (hχ.isArithmetic.mono (Finset.singleton_subset_iff.2 ar.ell_mem)).unramified g mem 1
  rw [one_mul] at one
  simp [eq, unramified g mem, one]

theorem rank_hodgeStep (ρ : Gal(Ω/ℚ) →* GL (Fin r) 𝕜) {i D I} (a : invariants ρ e = D) (b : fil ℓ 𝒪 i = I) :
    Module.rank 𝕜 (hodgeStep ρ e i) = Module.rank 𝕜 (periodStep (k := ℚ_[ℓ]) (toB ℓ 𝒪) D I) := by
  subst a b; rfl

theorem exists_decides {ρ : Gal(Ω/ℚ) →* GL (Fin r) 𝕜} (eq : invariants ρ e = fixedPeriods (action ℓ) fun g => R (decomposition e g))
    (eff : IsAdmissible (action ℓ) (fun g => R (decomposition e g)) ⊤ → IsEffective (action ℓ) (toB ℓ 𝒪) fun g => R (decomposition e g))
    (deRham : Submodule.span (DeRhamPeriods ℓ) (invariants ρ e) = ⊤) : ∃ h, HasHodgeTateWeights ρ e h ∧ Decides e R h := by
  rw [eq] at deRham
  obtain ⟨t, fil, F⟩ := exists_isFontaine e
  obtain ⟨h, card, rank, powers⟩ := F.exists_weights (S := positive ℓ) (fun a => ⟨a, rfl⟩) (eff (isAdmissible_of_span deRham)) deRham
  exact ⟨h, ⟨card, fun i => (rank_hodgeStep ρ eq (fil i)).trans (rank i)⟩, powers⟩

end Polygon

open Polygon in
theorem exists_isPolygon [Inputs.EllipticCurves] {ℓ r w : ℕ} [Fact ℓ.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
    [IsAlgClosed Ω] {bad : Finset ℕ} {ρ : Gal(Ω/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)} {e : Ω →+* PadicAlgCl ℓ} (cont : Continuous ρ)
    (irr : ∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ g, ∀ v ∈ W, (ρ g).val.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (ar : IsArithmetic bad ⊤ w fun g => (ρ g).val.trace) (deRham : Submodule.span (DeRhamPeriods ℓ) (invariants ρ e) = ⊤) :
    ∃ h, IsPolygon (fun g => (ρ g).val.trace) h ∧ HasHodgeTateWeights ρ e h := by
  let R := (Units.coeHom _).comp ρ
  replace cont : Continuous R := Units.continuous_val.comp cont
  have ss : (ofMatrix R).IsSemisimpleRepresentation := semisimple_iff.2 fun W stable => by
    rcases irr W stable with rfl | rfl
    exacts [⟨⊤, by simp, isCompl_bot_top⟩, ⟨⊥, by simp, isCompl_top_bot⟩]
  obtain ⟨h, weights, decides⟩ := exists_decides (R := R) (invariants_eq e ρ) (isEffective cont ss ⟨bad, ar⟩) deRham
  exact ⟨h, ⟨by simp [weights.card], decides.divides_iff cont ss ar fun g mem =>
    congrArg Units.val (DeRham.Purity.NoStableSubspace.eq_one (ρ := ρ) irr (ar.unramified g mem))⟩, weights⟩

end FontaineMazurTheory.Local.Hodge
