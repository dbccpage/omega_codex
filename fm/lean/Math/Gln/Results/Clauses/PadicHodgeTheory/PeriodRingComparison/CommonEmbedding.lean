import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.DeRhamUniqueness
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.SemistableInMaximal

set_option autoImplicit false

noncomputable section

open WittVector PeriodRingTheory Filter Topology FontaineMazurTheory.Local.Periods ReciprocityAllWeights.LocalGlobalCompatibility.Ring
open scoped Nat

namespace MainClauses.ArithmeticGeometry.Ring

variable {ℓ : ℕ} [Fact ℓ.Prime]

local notation "𝒪" => FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ
local notation "𝐂" => PadicComplexCompletion ℓ
local notation "𝐁" => Bmax ℓ
local notation "ι" => ιb ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "㏒" => lg ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "𝐃" => PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ)
local notation "𝐅" => PeriodRingTheory.fil ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ)

open GaussRingLogarithms DeRhamPlusComparison SemistableInsideMax RingImages Polynomial FontaineMazurTheory.Local.Parameters in
theorem exists_isPeriodRingIdentification (b : Base ℓ) (t : St_transcendental ℓ) : ∃ v f j α β, IsPeriodRingIdentification (ℓ := ℓ) v f j ∧ Images f ∧ IsSandwich j α β ∧
    (∀ g y, α (AtEll.actSt ℓ g y) = PadicHodge.σS g (α y)) ∧ ∀ g x, β (PadicHodge.σS g x) = AtEll.actSt ℓ g (β x) := by
  obtain ⟨_, dense, comm⟩ := FontaineMazurTheory.Automorphy.CMFields.Comparison.exists_isDense ℓ
  obtain ⟨v, tilt⟩ := exists_isTilt dense comm
  obtain ⟨F, h⟩ := exists_isPlus tilt
  obtain ⟨f, hf, moves⟩ := exists_field h b
  obtain ⟨e, he, eq⟩ := h.exists_ratio (sharp_pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ])
  obtain ⟨G, inj, const, var, frob, der⟩ := exists_toMax h b he
  obtain ⟨j, hj⟩ : ∃ j : AtEll.Bst ℓ →+* PadicHodge.BdR ℓ, ∀ y, maxToDeRham ℓ (G y) = j y := ⟨(maxToDeRham ℓ).comp G, fun _ => rfl⟩
  replace inj : Function.Injective j := fun x y e => inj (maxToDeRham_injective t (by rw [hj, hj, e]))
  simp only [hj] at const
  replace var : j (AtEll.incl ℓ X) = semistableRingToDeRhamRing ℓ (X - C (algebraMap _ _ (PadicHodge.logT e))) := by rw [← hj, var, semistableToDeRham_eq_maxToDeRham]
  have act := act_comm h b he const var eq
  obtain ⟨α, hα⟩ := PadicHodge.W.lift_inj (semistableRingToDeRhamRing ℓ).toRingHom b.inj (j.comp (AtEll.frobSt ℓ).toRingHom) fun y => (maxPhi_mem b (G y)).imp fun x hx =>
    (semistableToDeRham_eq_maxToDeRham x).trans ((congrArg _ (hx.trans (frob y).symm)).trans (hj _))
  replace hα : ∀ y, semistableRingToDeRhamRing ℓ (α y) = j (AtEll.frobSt ℓ y) := hα
  obtain ⟨β, hβ⟩ := PadicHodge.W.lift_inj j inj ((semistableRingToDeRhamRing ℓ).comp PadicHodge.φS).toRingHom (phi_mem h b he const var)
  replace hβ : ∀ x, j (β x) = semistableRingToDeRhamRing ℓ (PadicHodge.φS x) := hβ
  refine ⟨.ofBijective v tilt.bij, f, j, α, β, ⟨tilt.ker, tilt.act, fun a => (hf _).trans (congrArg _ (h.value a)), filtration h hf, fun g _ => ?_,
    fun y => by rw [const, hf, F.apply_symm_apply], _, ?_, h.isLog_div he eq⟩, images h b hf,
    ⟨inj, act, rat h const, hα, hβ, fun x y e => ?_⟩, fun g y => b.inj ?_, fun g x => inj ?_⟩
  · rw [PeriodRingTheory.isLift_iff 𝐂, RingHom.ext_iff, f.surjective.forall]
    exact forall_congr' fun x => Eq.congr_right (moves g x).symm
  · rw [← AtEll.incl_X, var, ← hf, map_sub, map_sub (algebraMap _ (PadicHodge.BdR ℓ)), ← b.laws.toDeRham_cris.1]
    exact congrArg f (congrArg₂ _ (eval₂_X _ _) (eval₂_C _ _))
  · have e : stToMax ℓ x = G y := maxToDeRham_injective t (by rw [← semistableToDeRham_eq_maxToDeRham, hj, e])
    rw [semistableToDeRham_eq_maxToDeRham, semistableToDeRham_eq_maxToDeRham, stToMax_phi, e, ← hj, ← hj, frob, der, ← e, ← map_neg]
    exact ⟨rfl, congrArg _ ((map_neg _ _).trans (congrArg _ (derivative_map _ _).symm))⟩
  · rw [b.laws.toDeRham_act, hα, hα, ← act]
    refine congrArg j (AtEll.eq_of_incl y ((AtEll.frobSt ℓ).comp (AtEll.actSt ℓ g)) ((AtEll.actSt ℓ g).comp (AtEll.frobSt ℓ)) fun P => ?_)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AtEll.actSt_incl, AtEll.frobSt_incl, AtEll.frobSt_incl, AtEll.actSt_incl, polynomialGaloisAction_polynomialFrobenius]
  · rw [act, hβ, hβ, ← b.laws.toDeRham_act, b.laws.act_phi]

end MainClauses.ArithmeticGeometry.Ring
