import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Defs

noncomputable section

open NumberField

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace Semisimple

open Polynomial Matrix

variable {K n : Type} [Field K] [CharZero K] [Fintype n] [DecidableEq n]

theorem isNilpotent_of_trace {y : Matrix n n K} (h : ∀ P : K[X], (aeval y P * y).trace = 0) : IsNilpotent y := by
  obtain ⟨m, q, ndvd, e⟩ := WfDvdMonoid.max_power_factor y.charpoly_monic.ne_zero irreducible_X
  obtain ⟨s, t, cop⟩ := (irreducible_X.coprime_iff_not_dvd.2 ndvd).pow_left (m := m + 1)
  have idem : IsIdempotentElem (aeval y (s * X ^ (m + 1))) := by
    have : s * X ^ (m + 1) * (s * X ^ (m + 1)) = s * X ^ (m + 1) - s * t * X * y.charpoly := by
      rw [e]; linear_combination (s * X ^ (m + 1)) * cop
    rw [IsIdempotentElem, ← _root_.map_mul, this, _root_.map_sub, _root_.map_mul _ _ y.charpoly, aeval_self_charpoly, mul_zero, sub_zero]
  have tr : (aeval y (s * X ^ (m + 1))).trace = 0 := by
    rw [pow_succ, ← mul_assoc, _root_.map_mul, aeval_X]; exact h _
  have zero : aeval y (s * X ^ (m + 1)) = 0 := by
    refine (_root_.map_eq_zero_iff _ (Matrix.toLinAlgEquiv' (R := K) (n := n)).injective).1 ?_
    refine (LinearMap.IsIdempotentElem.trace_eq_zero_iff (idem.map _)).1 ?_
    exact (Matrix.trace_toLin'_eq _).trans tr
  refine ⟨m, ?_⟩
  have : (X : K[X]) ^ m = X ^ m * (s * X ^ (m + 1)) + t * y.charpoly := by
    rw [e]; linear_combination (-X ^ m) * cop
  rw [← aeval_X_pow (R := K), this, _root_.map_add, _root_.map_mul, _root_.map_mul _ t, zero, aeval_self_charpoly, mul_zero, mul_zero, add_zero]

theorem eq_zero_of_trace {A : Subalgebra K (Matrix n n K)} {x : Matrix n n K} (mem : x ∈ A) (tr : ∀ a ∈ A, (a * x).trace = 0)
    (ss : ∀ W : Submodule K (n → K), (∀ a ∈ A, ∀ v ∈ W, a *ᵥ v ∈ W) →
      ∃ W' : Submodule K (n → K), (∀ a ∈ A, ∀ v ∈ W', a *ᵥ v ∈ W') ∧ IsCompl W W') : x = 0 := by
  have key (U : Submodule K (n → K)) : (∀ a ∈ A, ∀ v ∈ U, a *ᵥ v ∈ U) → ∀ u ∈ U, x *ᵥ u = 0 := by
    induction U using WellFoundedLT.induction with
    | ind U ih =>
    intro st u hu
    by_contra ne
    let W : Submodule K (n → K) :=
      { carrier := {w | ∃ a ∈ A, a *ᵥ (x *ᵥ u) = w}
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, A.add_mem ha hb, add_mulVec _ _ _⟩
        zero_mem' := ⟨0, A.zero_mem, zero_mulVec _⟩
        smul_mem' := by
          rintro c _ ⟨a, ha, rfl⟩
          exact ⟨c • a, A.smul_mem ha c, smul_mulVec _ _ _⟩ }
    have stW : ∀ a ∈ A, ∀ v ∈ W, a *ᵥ v ∈ W := by
      rintro a ha _ ⟨b, hb, rfl⟩
      exact ⟨a * b, A.mul_mem ha hb, (mulVec_mulVec _ _ _).symm⟩
    have le : W ≤ U := by
      rintro _ ⟨b, hb, rfl⟩
      exact st b hb _ (st x mem u hu)
    have xu : x *ᵥ u ∈ W := ⟨1, A.one_mem, one_mulVec _⟩
    have out : u ∉ W := by
      rintro ⟨a, ha, fix⟩
      rw [mulVec_mulVec] at fix
      obtain ⟨m, hm⟩ : IsNilpotent (a * x) := isNilpotent_of_trace fun P => by
        rw [← mul_assoc]
        refine tr _ (A.mul_mem ?_ ha)
        rw [aeval_eq_sum_range]
        exact A.sum_mem fun i _ => A.smul_mem (A.pow_mem (A.mul_mem ha mem) i) _
      have pow (j : ℕ) : (a * x) ^ j *ᵥ u = u := by
        induction j with
        | zero => rw [pow_zero, one_mulVec]
        | succ j hj => rw [pow_succ, ← mulVec_mulVec, fix, hj]
      have := pow m
      rw [hm, zero_mulVec] at this
      exact ne (by rw [← this, mulVec_zero])
    obtain ⟨W', st', compl⟩ := ss W stW
    have one := ih W (lt_of_le_of_ne le fun e => out (e ▸ hu)) stW
    have two := ih (W' ⊓ U) (lt_of_le_of_ne inf_le_right fun e => ne
      (Submodule.disjoint_def.1 compl.disjoint _ xu (Submodule.mem_inf.1 (e.ge (le xu))).1))
      fun a ha v hv => ⟨st' a ha v hv.1, st a ha v hv.2⟩
    obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.1 (compl.sup_eq_top.ge (Submodule.mem_top (x := u)))
    exact ne (by rw [mulVec_add, one w hw, two w' ⟨hw', (U.add_mem_iff_right (le hw)).1 hu⟩, add_zero])
  exact Matrix.ext_iff_mulVec.2 fun v => by rw [zero_mulVec]; exact key ⊤ (fun _ _ _ _ => trivial) v trivial

theorem adjoin_induction {Γ : Type} [Monoid Γ] (f : Γ →* Matrix n n K) {P : Matrix n n K → Prop} (gen : ∀ g, P (f g)) (zero : P 0)
    (add : ∀ a b, P a → P b → P (a + b)) (smul : ∀ (c : K) a, P a → P (c • a)) {a : Matrix n n K}
    (mem : a ∈ Algebra.adjoin K (Set.range f)) : P a := by
  have : a ∈ Submodule.span K (Set.range f) := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq] at mem
    exact mem
  induction this using Submodule.span_induction with
  | mem _ h => obtain ⟨g, rfl⟩ := h; exact gen g
  | zero => exact zero
  | add a b ha hb iha ihb =>
    exact add a b (iha (Algebra.span_le_adjoin K _ ha)) (ihb (Algebra.span_le_adjoin K _ hb))
  | smul c a ha iha => exact smul c a (iha (Algebra.span_le_adjoin K _ ha))

end Semisimple

variable {ℓ r w : ℕ} [Fact ℓ.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] {ρ ρ' : Γ →* GL (Fin r) (PadicAlgCl ℓ)}

theorem IsSemisimplification.eq_one (h : IsSemisimplification ρ ρ') {g : Γ} (one : ρ g = 1) : ρ' g = 1 := by
  obtain ⟨-, char, ss⟩ := h
  let f : Γ →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ) := (Units.coeHom _).comp ρ'
  have gen (a : Γ) : (ρ' a).val ∈ Algebra.adjoin (PadicAlgCl ℓ) (Set.range f) := Algebra.subset_adjoin ⟨a, rfl⟩
  refine Units.ext (sub_eq_zero.1 (Semisimple.eq_zero_of_trace (Subalgebra.sub_mem _ (gen g) (Subalgebra.one_mem _)) (fun a ha => ?_) fun W hW => ?_))
  · refine Semisimple.adjoin_induction f (P := fun a => (a * ((ρ' g).val - 1)).trace = 0) (fun a => ?_) (by simp) (fun a b ha hb => ?_)
      (fun c a ha => ?_) ha
    · show ((ρ' a).val * ((ρ' g).val - 1)).trace = 0
      rw [mul_sub, mul_one, Matrix.trace_sub, ← Units.val_mul, ← map_mul, Matrix.trace_eq_neg_charpoly_nextCoeff,
        Matrix.trace_eq_neg_charpoly_nextCoeff, char, char, map_mul, one, mul_one, sub_self]
    · rw [add_mul, Matrix.trace_add, ha, hb, add_zero]
    · rw [smul_mul_assoc, Matrix.trace_smul, ha, smul_zero]
  · obtain ⟨W', st, compl⟩ := ss W fun a => hW _ (gen a)
    refine ⟨W', fun a ha v hv => ?_, compl⟩
    refine Semisimple.adjoin_induction f (P := fun a => a.mulVec v ∈ W') (fun a => st a v hv) (by simp) (fun a b ha hb => ?_)
      (fun c a ha => ?_) ha
    · rw [Matrix.add_mulVec]; exact W'.add_mem ha hb
    · rw [Matrix.smul_mulVec]; exact W'.smul_mem c ha

variable {k Ω Ω' : Type} [Field k] [NumberField k] [Field Ω] [Algebra k Ω] [Field Ω'] [Algebra k Ω']

theorem HasWeight.of_isSemisimplification {ρ ρ' : Gal(Ω/k) →* GL (Fin r) (PadicAlgCl ℓ)} (h : HasWeight ρ w)
    (ss : IsSemisimplification ρ ρ') : HasWeight ρ' w := by
  refine Filter.Eventually.mono h fun 𝔭 ⟨P, roots, hP⟩ => ⟨P, roots, fun 𝔓 max lies => ?_⟩
  obtain ⟨unr, frob⟩ := hP 𝔓 max lies
  exact ⟨fun σ hσ => ss.eq_one (unr σ hσ), fun σ hσ => (ss.2.1 _).trans (frob σ hσ)⟩

theorem HasWeight.autCongr {ρ : Gal(Ω/k) →* GL (Fin r) (PadicAlgCl ℓ)} (h : HasWeight ρ w) (i : Ω ≃ₐ[k] Ω') :
    HasWeight (ρ.comp i.autCongr.symm.toMonoidHom) w := by
  refine Filter.Eventually.mono h fun 𝔭 ⟨P, roots, hP⟩ => ⟨P, roots, fun 𝔓 max lies => ?_⟩
  let f : 𝓞 Ω ≃ₐ[𝓞 k] 𝓞 Ω' := RingOfIntegers.mapAlgEquiv i
  have smul (g : Gal(Ω'/k)) (x : 𝓞 Ω) : f (i.autCongr.symm g • x) = g • f x := RingOfIntegers.ext (i.apply_symm_apply (g (i x)))
  obtain ⟨unr, frob⟩ := hP (𝔓.comap f) inferInstance inferInstance
  refine ⟨fun σ hσ => unr (i.autCongr.symm σ) fun x => Ideal.mem_comap.2 ?_, fun σ hσ => ?_⟩
  · rw [map_sub, smul]
    exact hσ (f x)
  · have := frob (i.autCongr.symm σ) fun x => Ideal.mem_comap.2 (by rw [map_sub, map_pow, smul]; exact hσ (f x))
    rw [← map_inv] at this
    exact this

theorem continuous_autCongr_symm (i : Ω ≃ₐ[k] Ω') : Continuous i.autCongr.symm := by
  refine continuous_of_continuousAt_one i.autCongr.symm fun s hs => ?_
  rw [map_one] at hs
  obtain ⟨E, fin, sub⟩ := (krullTopology_mem_nhds_one_iff k Ω s).1 hs
  refine Filter.mem_map.2 ((krullTopology_mem_nhds_one_iff k Ω' _).2 ⟨E.map i.toAlgHom, ?_, fun g hg => sub ?_⟩)
  · exact (E.equivMap i.toAlgHom).toLinearEquiv.finiteDimensional
  · refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg (i x) ⟨x, hx, rfl⟩
    show i.symm (g (i x)) = x
    rw [this, i.symm_apply_apply]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
