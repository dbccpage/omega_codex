import Gln.Reciprocity.FontaineMazur.Local.Periods.Finite
import Gln.Reciprocity.FontaineMazur.Local.Periods.HodgeTateRange.Action

noncomputable section

open PeriodRingTheory Filter Topology Polynomial

namespace FontaineMazurTheory.Local.Periods

open Range (chi polynomialGaloisAction cocycle polynomialGaloisAction_C polynomialGaloisAction_X polynomialGaloisAction_eq_comp derivative_polynomialGaloisAction₂ chi_ne_zero)

variable {ℓ : ℕ} [Fact ℓ.Prime] (g : GalK ℚ_[ℓ]) (x : Bmax ℓ) (p : (Bmax ℓ)[X]) (m : ℕ)

local notation "val" => ev ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)

instance charZero_bmax : CharZero (Bmax ℓ) := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] (Bmax ℓ)).injective

theorem fr_iterate_smul : fr^[m] (g • x) = g • fr^[m] x :=
  Function.Commute.iterate_left (g := fun x : Bmax ℓ => g • x) (fr_smul g) m x

theorem ev_smul : val m (g • x) = g • val m x := by rw [ev_apply, ev_apply, fr_iterate_smul, toDeRham_smul₂, theta_deRhamPlusAction]

theorem smul_twoPiI_pow : g • twoPiI ℓ ^ m = chi g ^ m • twoPiI ℓ ^ m := by
  rw [smul_pow', ← _root_.smul_pow, smul_twoPiI]; rfl

theorem polynomialGaloisAction_twoPiI_pow_mul : polynomialGaloisAction g (C (twoPiI ℓ ^ m) * p) = chi g ^ m • (C (twoPiI ℓ ^ m) * polynomialGaloisAction g p) := by
  rw [map_mul, polynomialGaloisAction_C, smul_twoPiI_pow, ← smul_C, smul_mul_assoc]

variable (ℓ) in
def frX : (Bmax ℓ)[X] →ₐ[ℚ_[ℓ]] (Bmax ℓ)[X] where
  toRingHom := eval₂RingHom (C.comp (fr ^ m)) (C ((ℓ : Bmax ℓ) ^ m) * X)
  commutes' c := (eval₂_C _ _).trans (congrArg C (Function.iterate_fixed (fr_algebraMap c) m))

@[simp] theorem polynomialFrobenius_C₂ : frX ℓ m (C x) = C (fr^[m] x) := eval₂_C ..

@[simp] theorem polynomialFrobenius_X₂ : frX ℓ m (X : (Bmax ℓ)[X]) = C ((ℓ : Bmax ℓ) ^ m) * X := eval₂_X ..

theorem polynomialFrobenius_eq_comp : frX ℓ m p = (p.map (fr ^ m)).comp (C ((ℓ : Bmax ℓ) ^ m) * X) := (eval₂_map ..).symm

theorem derivative_polynomialFrobenius : derivative (frX ℓ m p) = (ℓ : ℚ_[ℓ]) ^ m • frX ℓ m (derivative p) := by
  rw [polynomialFrobenius_eq_comp, polynomialFrobenius_eq_comp, derivative_comp, derivative_C_mul_X, derivative_map, Algebra.smul_def]
  simp only [map_pow, map_natCast]

theorem polynomialFrobenius_twoPiI_pow (M : ℕ) : frX ℓ m (C (twoPiI ℓ ^ M)) = ((ℓ : ℚ_[ℓ]) ^ m) ^ M • C (twoPiI ℓ ^ M) := by
  rw [polynomialFrobenius_C₂, iterate_map_pow, fr_iterate_twoPiI, mul_pow, Algebra.smul_def]
  simp only [map_pow, map_natCast, map_mul]

theorem polynomialGaloisAction_polynomialFrobenius : polynomialGaloisAction g (frX ℓ m p) = frX ℓ m (polynomialGaloisAction g p) := by
  have one : fr (cocycle g) = ℓ * cocycle g := (plus ℓ ℤ_[ℓ] ℚ_[ℓ]).φ_τ g
  have all : fr^[m] (cocycle g) = ℓ ^ m * cocycle g := by
    induction m with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_mul, map_pow, map_natCast, one]; ring
  refine RingHom.congr_fun (f := (polynomialGaloisAction g).toRingHom.comp (frX ℓ m).toRingHom) (g := (frX ℓ m).toRingHom.comp (polynomialGaloisAction g).toRingHom)
    (ringHom_ext (fun a => ?_) ?_) p <;> simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  · simp only [polynomialFrobenius_C₂, polynomialGaloisAction_C, fr_iterate_smul]
  · simp only [polynomialFrobenius_X₂, polynomialGaloisAction_X, map_add, polynomialFrobenius_C₂, all, map_mul, map_pow, map_natCast, mul_add]

variable {H : Subgroup (GalK ℚ_[ℓ])} (hH : IsOpen (H : Set (GalK ℚ_[ℓ]))) {p m}

include hH in
theorem eq_zero_of_smul_eq {c : PadicComplexCompletion ℓ} (h : ∀ g ∈ H, g • c = qC ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) (chi g ^ (m + 1)) * c) : c = 0 := by
  by_contra ne
  let χ : GalK ℚ_[ℓ] →* ℚ_[ℓ]ˣ := unitsQ.comp (cyclo ℓ)
  have cont : Continuous χ := continuous_unitsQ.comp (cyclotomicCharacter.continuous ℓ ℚ_[ℓ] (PadicAlgCl ℓ))
  have e (g) : ((χ ^ (m + 1))⁻¹ g).val = (chi g ^ (m + 1))⁻¹ := Units.val_inv_eq_inv_val _
  obtain ⟨U, hU, one⟩ := sen_one (p := ℓ) H hH (χ ^ (m + 1))⁻¹ (cont.pow _).inv ne fun g hg => by
    rw [h g hg.1, ← mul_assoc, ← map_mul, e, inv_mul_cancel₀ (pow_ne_zero _ (chi_ne_zero g)), map_one, one_mul]
  refine pow_ne_zero (m + 1) (twoPiI_ne_zero (ℓ := ℓ)) <| (map_eq_zero_iff (jB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)) toDeRham_injective₂).1 <|
    eq_zero_of_fixed_fil U hU ?_ fun g hg => ?_
  · exact (ev_apply 0 _).symm.trans (by rw [map_pow, ev_twoPiI, zero_pow m.succ_ne_zero])
  · rw [← toDeRham_smul₂, smul_twoPiI_pow, inv_eq_one.1 ((e g).symm.trans (congrArg Units.val (one g hg.1 hg.2))), one_smul]

theorem ev_cocycle : val m (cocycle g) = 0 := eq_zero_of_smul_eq (ℓ := ℓ) (H := ⊤) (m := 0) isOpen_univ fun k _ => by
  have : k • cocycle g = algebraMap _ _ (chi k) * cocycle g := smul_teichmullerLog_eq_cyclotomic_smul k (sharp_kummerCocycle_pflat g)
  rw [← ev_smul, this, map_mul, ev_algebraMap, pow_one]

include hH in
theorem derivative_eq_zero (h : ∀ g ∈ H, polynomialGaloisAction g p = p) : derivative p = 0 := by
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with | _ d ih
  rcases eq_or_ne p.natDegree 0 with zero | pos
  · exact derivative_of_natDegree_zero zero
  have h' (g) (hg : g ∈ H) : polynomialGaloisAction g (derivative p) = derivative p := by rw [← derivative_polynomialGaloisAction₂, h g hg]
  obtain ⟨c, hc⟩ : ∃ c, derivative p = C c := ⟨_, eq_C_of_derivative_eq_zero (ih _ (hd ▸ natDegree_derivative_lt pos) h' rfl)⟩
  obtain ⟨y, hy⟩ : ∃ y, p - C c * X = C y := ⟨_, eq_C_of_derivative_eq_zero (by rw [map_sub, hc, derivative_C_mul_X, sub_self])⟩
  have : jB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) (fr (-c)) = 0 := (plus ℓ ℤ_[ℓ] ℚ_[ℓ]).not_split hH (y := y) (α := -c) fun g hg => by
    change g • y - y = -c * cocycle g
    have e := congrArg (polynomialGaloisAction g) hy
    rw [map_sub, map_mul, h g hg.1, ← hc, h' g hg.1, hc, polynomialGaloisAction_X, polynomialGaloisAction_C] at e
    apply C_injective
    rw [map_sub, map_mul, map_neg]
    linear_combination hy - e
  rw [map_eq_zero_iff _ toDeRham_injective₂, map_eq_zero_iff _ fr_injective, neg_eq_zero] at this
  rw [hc, this, map_zero]

include hH in
theorem exists_eq_C (h : ∀ g ∈ H, polynomialGaloisAction g p = chi g ^ m • p) : ∃ c, (∀ g ∈ H, g • c = c) ∧ p = C (twoPiI ℓ ^ m * c) := by
  induction m generalizing p with
  | zero =>
    simp only [pow_zero, one_smul, one_mul] at h ⊢
    have e := eq_C_of_derivative_eq_zero (derivative_eq_zero hH h)
    exact ⟨_, fun g hg => C_injective (by rw [← polynomialGaloisAction_C, ← e, h g hg]), e⟩
  | succ m ih =>
    obtain ⟨p, rfl⟩ : C (twoPiI ℓ) ∣ p := (C_dvd_iff_dvd_coeff ..).2 fun a => twoPiI_dvd (ℓ := ℓ) fun i =>
      eq_zero_of_smul_eq hH (m := m) fun g hg => by
        have := congrArg (fun p : (Bmax ℓ)[X] => (p.map (val i)).coeff a) (h g hg)
        simp only [polynomialGaloisAction_eq_comp, map_comp, Polynomial.map_add, map_X, map_C, ev_cocycle, C_0, add_zero, comp_X] at this
        simpa only [coeff_map, coeff_smul, MulSemiringAction.toRingHom_apply, ev_smul, Algebra.smul_def (R := ℚ_[ℓ]) (A := Bmax ℓ),
          map_mul, ev_algebraMap] using this
    obtain ⟨c, hc, rfl⟩ := ih (p := p) fun g hg => by
      have e := polynomialGaloisAction_twoPiI_pow_mul g p 1
      rw [pow_one, pow_one, h g hg, pow_succ', mul_smul, ← mul_smul_comm] at e
      exact (mul_left_cancel₀ (C_ne_zero.2 (twoPiI_ne_zero (ℓ := ℓ))) (smul_right_injective _ (chi_ne_zero g) e)).symm
    exact ⟨c, hc, by rw [← C_mul, pow_succ', mul_assoc]⟩

variable (ℓ) in
structure Constants where
  K : Type
  [field : Field K]
  [algebra : Algebra ℚ_[ℓ] K]
  [finite : FiniteDimensional ℚ_[ℓ] K]
  j : K →ₐ[ℚ_[ℓ]] Bmax ℓ
  degree : ℕ
  pos : 0 < degree
  fr_eq : ∀ x, fr^[degree] (j x) = j x
  fixed : ∀ᶠ g : GalK ℚ_[ℓ] in 𝓝 1, ∀ x, g • j x = j x

attribute [instance] Constants.field Constants.algebra Constants.finite

theorem exists_field {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A] (S : Subalgebra k A) [FiniteDimensional k S]
    (φ : A →ₐ[k] A) (stable : ∀ x ∈ S, φ x ∈ S) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : FiniteDimensional k K)
      (j : K →ₐ[k] A), j.range = S ∧ ∃ f > 0, ∀ x, φ^[f] (j x) = j x := by
  let _ : Field S := fieldOfFiniteDimensional k S
  let ψ : S →ₐ[k] S := (φ.comp S.val).codRestrict S fun x => stable _ x.2
  obtain ⟨f, pos, h⟩ := (isOfFinOrder_of_finite (AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ))).exists_pow_eq_one
  refine ⟨S, inferInstance, inferInstance, inferInstance, S.val, S.range_val, f, pos, fun x => ?_⟩
  have := AlgEquiv.congr_fun h x
  rw [AlgEquiv.coe_pow] at this
  exact (Function.Semiconj.iterate_right (f := S.val) (ga := ψ) (fun _ => rfl) f x).symm.trans (congrArg _ this)

theorem finiteDimensional_fixed (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] E] :
    FiniteDimensional ℚ_[ℓ] (FixedPoints.subalgebra ℚ_[ℓ] (Bmax ℓ) E.fixingSubgroup) := by
  let a : Bmax ℓ →ₐ[ℚ_[ℓ]] DeRhamPeriods ℓ := ⟨toDeRham ℓ, fun c => congrArg (toB ℓ (PadicAlgClosureIntegers₄ ℓ)) (jB_algebraMap_eq_qp c)⟩
  let b : PadicAlgCl ℓ →ₐ[ℚ_[ℓ]] DeRhamPeriods ℓ :=
    ⟨(toB ℓ (PadicAlgClosureIntegers₄ ℓ)).comp (emb ℓ ℤ_[ℓ] ℚ_[ℓ]), fun c => congrArg (toB ℓ (PadicAlgClosureIntegers₄ ℓ)) (emb_algebraMap c)⟩
  refine .of_injective ((a.comp (Subalgebra.val _)).toLinearMap.codRestrict (b.comp E.val).toLinearMap.range fun x => ?_)
    fun x y h => Subtype.ext (toDeRham_injective (ℓ := ℓ) (congrArg Subtype.val h))
  have fixed (g) (hg : g ∈ E.fixingSubgroup) : act ℓ (PadicAlgClosureIntegers₄ ℓ) g (toDeRham ℓ x) = toDeRham ℓ x := by
    rw [← toDeRham_smul]; exact congrArg _ (x.2 ⟨g, hg⟩)
  obtain ⟨y, hy⟩ := fixed_BdR E.fixingSubgroup E.fixingSubgroup_isOpen fixed
  simp only [hy, act_toB, deRhamPlusAction_embedding] at fixed
  exact ⟨⟨y, (InfiniteGalois.fixedField_fixingSubgroup E).le fun g => b.injective (fixed g.1 g.2)⟩, hy.symm⟩

theorem exists_constants {s : Set (GalK ℚ_[ℓ])} (hs : s ∈ 𝓝 1) :
    ∃ k : Constants ℓ, ∀ {m p}, (∀ g ∈ s, polynomialGaloisAction g p = chi g ^ m • p) → ∃ c, p = C (twoPiI ℓ ^ m * k.j c) := by
  obtain ⟨E, _, sub⟩ := (krullTopology_mem_nhds_one_iff ..).1 hs
  have := finiteDimensional_fixed E
  obtain ⟨K, _, _, _, j, range, f, pos, eq⟩ := exists_field (FixedPoints.subalgebra ℚ_[ℓ] (Bmax ℓ) E.fixingSubgroup) (frobAlg ℓ)
    fun x h g => (fr_smul g.1 x).symm.trans (congrArg fr (h g))
  refine ⟨⟨K, j, f, pos, eq, mem_of_superset (E.fixingSubgroup_isOpen.mem_nhds (one_mem _)) fun g hg x =>
    range.le ⟨x, rfl⟩ ⟨g, hg⟩⟩, fun h => ?_⟩
  obtain ⟨c, fixed, e⟩ := exists_eq_C E.fixingSubgroup_isOpen fun g hg => h g (sub hg)
  obtain ⟨c, rfl⟩ : c ∈ j.range := range.ge fun g => fixed g.1 g.2
  exact ⟨c, e⟩

end FontaineMazurTheory.Local.Periods
