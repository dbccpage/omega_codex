import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.Statement
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Steps
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Operators

set_option autoImplicit false

noncomputable section

open TensorProduct Matrix FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters

namespace MainClauses.ArithmeticGeometry.Ring

variable {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ}

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => AtEll.PeriodRing ℓ

namespace Same

section

variable {T T' : Type} [AddCommGroup T] [Module (PadicAlgCl ℓ) T] [AddCommGroup T'] [Module (PadicAlgCl ℓ) T']

def Fixed (M : Matrix (Fin n) (Fin n) 𝕜) (s : T → T) (d : Fin n → T) : Prop := ∀ a, ∑ b, M a b • s (d b) = d a

variable {M : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)} {s : T → T} {s' : T' → T'} {d : Fin n → T} (f : T →ₗ[PadicAlgCl ℓ] T')
  (comm : ∀ x, f (s x) = s' (f x))
include comm

theorem Fixed.map (h : Fixed M s d) : Fixed M s' fun a => f (d a) := fun a =>
  Eq.trans (by simp only [map_sum, map_smul, comm]) (congrArg f (h a))

theorem Fixed.of_map (inj : Function.Injective f) (h : Fixed M s' fun a => f (d a)) : Fixed M s d := fun a =>
  inj (Eq.trans (by simp only [map_sum, map_smul, comm]) (h a))

end

section

variable {B B' : Type} [CommRing B] [Algebra ℤ_[ℓ] B] [CommRing B'] [Algebra ℤ_[ℓ] B']

theorem baseChangeMap_tmul_eq (f : B →ₐ[ℤ_[ℓ]] B') (a : 𝕜) (x : B) : PadicHodge.coeffTensorMap 𝕜 f (a ⊗ₜ x) = a ⊗ₜ f x := rfl

theorem baseChange_eq (f : B →ₐ[ℤ_[ℓ]] B') (x) : f.toLinearMap.baseChange 𝕜 x = PadicHodge.coeffTensorMap 𝕜 f x := by
  induction x with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => rfl

theorem onPeriods_apply (f : B →ₐ[ℤ_[ℓ]] B') (d : Fin n → 𝕜 ⊗[ℤ_[ℓ]] B) : onPeriods 𝕜 n f.toLinearMap d = fun a => PadicHodge.coeffTensorMap 𝕜 f (d a) :=
  funext fun a => baseChange_eq f (d a)

theorem baseChangeMap_comm₂ {a : B →ₐ[ℤ_[ℓ]] B} {a' : B' →ₐ[ℤ_[ℓ]] B'} {f : B →ₐ[ℤ_[ℓ]] B'} (h : ∀ x, f (a x) = a' (f x)) (x) :
    PadicHodge.coeffTensorMap 𝕜 f (PadicHodge.coeffTensorMap 𝕜 a x) = PadicHodge.coeffTensorMap 𝕜 a' (PadicHodge.coeffTensorMap 𝕜 f x) := by
  induction x with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp only [baseChangeMap_tmul_eq, h]

theorem mem_D {σ : PadicHodge.Γ ℓ → B →ₐ[ℤ_[ℓ]] B} {K : PadicHodge.PadicCoeffField ℓ} {ρ : PadicHodge.Γ ℓ → GL (Fin n) 𝕜} {d} :
    d ∈ D σ K ρ ↔ ∀ g ∈ K.fixingSubgroup, Fixed (ρ g).val (PadicHodge.coeffTensorMap 𝕜 (σ g)) d := by
  simp only [D, Submodule.mem_iInf, LinearMap.mem_eqLocus]
  refine forall₂_congr fun g _ => funext_iff.trans (forall_congr' fun a => Eq.congr_left ?_)
  rw [diagonalAction, LinearMap.comp_apply, onPeriods_apply]
  simp only [LinearMap.restrictScalars_apply, mulVecLin_apply, mulVec, dotProduct, Matrix.map_apply, Algebra.smul_def]

theorem linear_q (q : PadicHodge.Z.PadicAlgebraStructure ℓ B) (f : B →ₗ[ℤ_[ℓ]] B) (c : ℚ_[ℓ]) (x : B) : f (q.q c * x) = q.q c * f x := by
  obtain ⟨a, s, mem, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[ℓ]) c
  have ne : (s : ℚ_[ℓ]) ≠ 0 := PadicInt.coe_ne_zero.2 (nonZeroDivisors.ne_zero mem)
  have key (y : B) : s • (q.q (algebraMap _ _ a / algebraMap _ _ s) * y) = a • y := by
    rw [Algebra.smul_def, Algebra.smul_def, ← q.h, ← q.h, ← mul_assoc, ← map_mul]
    exact congrArg (fun c => q.q c * y) (mul_div_cancel₀ _ ne)
  refine (ne.isUnit.map q.q).mul_left_cancel ?_
  rw [q.h, ← Algebra.smul_def, ← Algebra.smul_def, ← map_smul, key, key, map_smul]

theorem co_baseChange (q : PadicHodge.Z.PadicAlgebraStructure ℓ B) (f : B →ₗ[ℤ_[ℓ]] B) (l x) : PadicHodge.Z.co q l (f.baseChange 𝕜 x) = f (PadicHodge.Z.co q l x) := by
  induction x with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => rw [LinearMap.baseChange_tmul, PadicHodge.Z.co_tmul, PadicHodge.Z.co_tmul, linear_q]

theorem exists_lift {S : Type} [CommRing S] [Algebra ℚ_[ℓ] S] (q : PadicHodge.Z.PadicAlgebraStructure ℓ B) (j : S →+* B) (h : ∀ c, j (algebraMap _ _ c) = q.q c) :
    ∃ J : 𝕜 ⊗[ℚ_[ℓ]] S →ₐ[𝕜] 𝕜 ⊗[ℤ_[ℓ]] B, ∀ a y, J (a ⊗ₜ y) = a ⊗ₜ j y := by
  let g : S →ₐ[ℚ_[ℓ]] 𝕜 ⊗[ℤ_[ℓ]] B := ⟨(Algebra.TensorProduct.includeRight (R := ℤ_[ℓ]) (A := 𝕜)).toRingHom.comp j, fun c => by
    change (1 : 𝕜) ⊗ₜ[ℤ_[ℓ]] j (algebraMap _ _ c) = algebraMap ℚ_[ℓ] 𝕜 c ⊗ₜ 1
    rw [h, Algebra.algebraMap_eq_smul_one, PadicHodge.Z.q_tmul q, mul_one]⟩
  refine ⟨Algebra.TensorProduct.lift (Algebra.ofId 𝕜 _) g fun _ _ => Commute.all _ _, fun a y => ?_⟩
  change (a ⊗ₜ[ℤ_[ℓ]] (1 : B)) * ((1 : 𝕜) ⊗ₜ[ℤ_[ℓ]] j y) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end

theorem weilAction_iff {M : PadicHodge.Γ ℓ → Matrix (Fin n) (Fin n) 𝕜} {g : PadicHodge.Γ ℓ} {d : Fin n → 𝔹} :
    AtEll.weilAction M 0 g d = d ↔ Fixed (M g) (AtEll.act g) d :=
  funext_iff.trans (forall_congr' fun a => Eq.congr_left (by simp [AtEll.weilAction]))

theorem mem_DGauss {K : PadicHodge.PadicCoeffField ℓ} {ρ : PadicHodge.Γ ℓ → GL (Fin n) 𝕜} {d} :
    d ∈ GaussRingInvariants K ρ ↔ ∀ g ∈ K.fixingSubgroup, Fixed (ρ g).val (AtEll.act g) d := by
  simp only [GaussRingInvariants, Submodule.mem_iInf, LinearMap.mem_eqLocus]
  exact forall₂_congr fun g _ => weilAction_iff

theorem frobSt_injective : Function.Injective (AtEll.frobSt ℓ) := (injective_iff_map_eq_zero _).2 fun y zero => by
  obtain ⟨m, p, e⟩ := AtEll.exists_denominator y
  have h := congrArg (AtEll.frobSt ℓ) e
  rw [map_mul, zero, mul_zero, AtEll.frobSt_incl, eq_comm, map_eq_zero_iff (AtEll.incl ℓ) AtEll.incl_injective, Periods.polynomialFrobenius_eq_comp] at h
  have unit : IsUnit (ℓ : Periods.Bmax ℓ) := by
    simpa using (NeZero.ne (ℓ : ℚ_[ℓ])).isUnit.map (algebraMap ℚ_[ℓ] (Periods.Bmax ℓ))
  have : p = 0 := Polynomial.ext fun i => by
    have := congrArg (·.coeff i) h
    simp only [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map, Polynomial.coeff_zero, pow_one] at this
    exact (map_eq_zero_iff _ PeriodRingTheory.fr_injective).1 ((unit.pow i).mul_left_eq_zero.1 this)
  rw [this, map_zero] at e
  exact (AtEll.isUnit_incl_pow m).mul_right_eq_zero.1 e

theorem frob_injective : Function.Injective (AtEll.frob ℓ) := (injective_iff_map_eq_zero _).2 fun x zero =>
  AtEll.eq_zero_of_coord fun l => frobSt_injective (by rw [← AtEll.coord_frob, zero, map_zero, map_zero])

theorem frob_act (g : PadicHodge.Γ ℓ) (x : 𝔹) : AtEll.frob ℓ (AtEll.act g x) = AtEll.act g (AtEll.frob ℓ x) :=
  (AlgHom.congr_fun (AtEll.commute_frob g).eq x).symm

theorem exists_frob_eq {K : PadicHodge.PadicCoeffField ℓ} {ρ : PadicHodge.Γ ℓ → GL (Fin n) 𝕜} [FiniteDimensional 𝕜 (GaussRingInvariants K ρ)] {d} (mem : d ∈ GaussRingInvariants K ρ) :
    ∃ d' ∈ GaussRingInvariants K ρ, ∀ a, AtEll.frob ℓ (d' a) = d a := by
  have keeps : ∀ x ∈ GaussRingInvariants K ρ, (AtEll.frob ℓ).toLinearMap.compLeft (Fin n) x ∈ GaussRingInvariants K ρ := fun x h =>
    mem_DGauss.2 fun g m => (mem_DGauss.1 h g m).map (AtEll.frob ℓ).toLinearMap (frob_act g)
  obtain ⟨d', e⟩ := LinearMap.surjective_of_injective (f := LinearMap.restrict _ keeps)
    (fun x y e => Subtype.ext (funext fun a => frob_injective (congrFun (congrArg Subtype.val e) a))) ⟨d, mem⟩
  exact ⟨d', d'.2, congrFun (congrArg Subtype.val e)⟩

end Same

open Same in
theorem sameInvariants (b : Base ℓ) (d : DeRhamAdmissibility ℓ)
    (A : ∀ (n : ℕ) (K : PadicHodge.PadicCoeffField ℓ) (ρ : PadicHodge.Γ ℓ → GL (Fin n) 𝕜), IsRep K ρ → Admissibility K ρ)
    {j : AtEll.Bst ℓ →+* PadicHodge.BdR ℓ} {α : AtEll.Bst ℓ →+* PadicHodge.Bst ℓ} {β : PadicHodge.Bst ℓ →+* AtEll.Bst ℓ} (h : IsSandwich j α β) : PeriodRingInvariantsAgree j := by
  have int (a : ℤ_[ℓ]) : j (algebraMap ℚ_[ℓ] _ a) = algebraMap _ _ a := (h.rat a).trans ((PadicHodge.W.fZ ℓ).commutes a)
  let q : PadicHodge.Z.PadicAlgebraStructure ℓ (PadicHodge.BdR ℓ) := ⟨j.comp (algebraMap ℚ_[ℓ] _), int⟩
  let q' : PadicHodge.Z.PadicAlgebraStructure ℓ (PadicHodge.Bst ℓ) := ⟨α.comp (algebraMap ℚ_[ℓ] _), fun a => b.inj <| by
    rw [RingHom.comp_apply, h.alpha, AlgHom.commutes, AlgHom.commutes, int]⟩
  obtain ⟨J, hJ⟩ : ∃ J : 𝔹 →ₐ[𝕜] 𝕜 ⊗[ℤ_[ℓ]] PadicHodge.BdR ℓ, ∀ a y, J (a ⊗ₜ[ℚ_[ℓ]] y) = a ⊗ₜ j y := exists_lift q j fun _ => rfl
  have pure (a : 𝕜) (y) : J (a • AtEll.ofSt y) = a ⊗ₜ j y := (congrArg J (AtEll.smul_ofSt a y)).trans (hJ a y)
  have co (l y) : PadicHodge.Z.co q l (J y) = j (AtEll.coord l y) := by
    induction y using AtEll.induction with
    | pure a y => rw [pure, PadicHodge.Z.co_tmul, AtEll.coord_pure, Algebra.smul_def, map_mul]; rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have inj : Function.Injective J := (injective_iff_map_eq_zero _).2 fun y zero =>
    AtEll.eq_zero_of_coord fun l => h.injective (by rw [← co, zero, map_zero, map_zero])
  have act (g : PadicHodge.Γ ℓ) (y) : J (AtEll.act g y) = PadicHodge.coeffTensorMap 𝕜 (PadicHodge.σD g) (J y) :=
    PadicHodge.Z.co_ext q fun l => by rw [co, PadicHodge.Z.co_cmap_eq_map_co q q, co, AtEll.coord_act, h.act]
  have act' (g : PadicHodge.Γ ℓ) := baseChangeMap_comm₂ (b.laws.toDeRham_act g)
  have alpha (y) : ∃ x, PadicHodge.coeffTensorMap 𝕜 (semistableRingToDeRhamRing ℓ) x = J (AtEll.frob ℓ y) := by
    induction y using AtEll.induction with
    | pure a y => exact ⟨a ⊗ₜ α y, by rw [map_smul, AtEll.frob_ofSt, pure, baseChangeMap_tmul_eq, h.alpha]⟩
    | add x y hx hy => exact hx.elim fun u hu => hy.elim fun v hv => ⟨u + v, by simp only [map_add, hu, hv]⟩
  have beta (x) : ∃ y, J y = PadicHodge.coeffTensorMap 𝕜 (semistableRingToDeRhamRing ℓ) (PadicHodge.coeffTensorMap 𝕜 PadicHodge.φS x) := by
    induction x with
    | zero => exact ⟨0, by simp only [map_zero]⟩
    | tmul a x => exact ⟨a • AtEll.ofSt (β x), by rw [pure, baseChangeMap_tmul_eq, baseChangeMap_tmul_eq, h.beta]⟩
    | add x y hx hy => exact hx.elim fun u hu => hy.elim fun v hv => ⟨u + v, by simp only [map_add, hu, hv]⟩
  refine ⟨J, hJ, inj, fun x y e => ?_, act, fun n K ρ rep => ?_⟩
  · have each (l) := h.meet (PadicHodge.Z.co q' l x) (AtEll.coord l y) (by rw [← co, ← e, PadicHodge.Z.co_cmap_eq_map_co q' q])
    exact ⟨PadicHodge.Z.co_ext q fun l => by rw [PadicHodge.Z.co_cmap_eq_map_co q' q, PadicHodge.Z.co_cmap_eq_map_co q' q', co, AtEll.coord_frob, (each l).1],
      PadicHodge.Z.co_ext q fun l => by rw [PadicHodge.Z.co_cmap_eq_map_co q' q, co_baseChange, map_neg, co, AtEll.coord_der, (each l).2]⟩
  choose a ha using alpha
  choose c hc using beta
  have into : ∀ x ∈ GaussRingInvariants K ρ, J.toLinearMap.compLeft (Fin n) x ∈ FontaineDdR K ρ := fun x m =>
    mem_D.2 fun g k => (mem_DGauss.1 m g k).map J.toLinearMap (act g)
  have := (d n K ρ rep).1
  have : FiniteDimensional 𝕜 (GaussRingInvariants K ρ) := FiniteDimensional.of_injective (LinearMap.restrict _ into)
    fun x y e => Subtype.ext (funext fun a => inj (congrFun (congrArg Subtype.val e) a))
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, mem, rfl⟩
    obtain ⟨y', -, e⟩ := exists_frob_eq mem
    have eq : (fun i => PadicHodge.coeffTensorMap 𝕜 (semistableRingToDeRhamRing ℓ) (a (y' i))) = J.toLinearMap.compLeft (Fin n) y := funext fun i => by rw [ha, e]; rfl
    refine ⟨fun i => a (y' i), mem_D.2 fun g k => .of_map (PadicHodge.coeffTensorMap 𝕜 (semistableRingToDeRhamRing ℓ)).toLinearMap (act' g) (PadicHodge.W.coeffTensorMap_injective b.inj) ?_,
      (onPeriods_apply _ _).trans eq⟩
    exact eq ▸ mem_D.1 (into y mem) g k
  · rintro _ ⟨x, mem, rfl⟩
    obtain ⟨x', -, e⟩ := (A n K ρ rep).isocrystal.2.1.ge mem
    have eq : (fun i => J (c (x' i))) = fun i => PadicHodge.coeffTensorMap 𝕜 (semistableRingToDeRhamRing ℓ) (x i) := funext fun i => by
      rw [hc, ← e, semistableFrobenius, onPeriods_apply]
    refine ⟨fun i => c (x' i), mem_DGauss.2 fun g k => .of_map J.toLinearMap (act g) inj ?_, eq.trans (onPeriods_apply _ _).symm⟩
    exact eq ▸ (mem_D.1 mem g k).map (PadicHodge.coeffTensorMap 𝕜 (semistableRingToDeRhamRing ℓ)).toLinearMap (act' g)

end MainClauses.ArithmeticGeometry.Ring
