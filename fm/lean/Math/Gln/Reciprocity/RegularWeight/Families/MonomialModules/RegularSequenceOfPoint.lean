import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.VariableIdeals
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.SemilinearMaps

open IsLocalRing RingTheory.Sequence MvPowerSeries

noncomputable section
namespace Classicality
namespace PowerSeriesRegularSequence
section
variable {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]

theorem splitReg (ϖ : B) (L : List B) (hϖ : ϖ ∈ maximalIdeal B) (hL : ∀ x ∈ L, x ∈ maximalIdeal B)
    (hr : IsWeaklyRegular B ([ϖ] ++ L)) (hf : ∀ r : ℕ, Finite (B ⧸ (Ideal.ofList L ⊔ Ideal.span {ϖ ^ r})))
    (l₁ l₂ : List B) (hs : L = l₁ ++ l₂) :
    IsWeaklyRegular B (l₁ ++ [ϖ]) ∧ T.RegularModuloPowers ϖ l₁ l₂ ∧ ∀ x l₃, l₂ = x :: l₃ → IsWeaklyRegular B (l₁ ++ [x]) := by
  have h1 : IsWeaklyRegular B (L ++ [ϖ]) :=
    IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal hr List.perm_append_comm (by
      intro r hr
      rcases List.mem_append.1 hr with h | h
      · rw [List.mem_singleton.1 h]; exact hϖ
      · exact hL r h)
  have h2 := (isWeaklyRegular_append_iff B L [ϖ]).1 h1
  have h3 : ∀ r : ℕ, IsWeaklyRegular B (L ++ [ϖ ^ r]) := fun r =>
    (isWeaklyRegular_append_iff B L [ϖ ^ r]).2 ⟨h2.1, (isWeaklyRegular_singleton_iff _ _).2
      (((isWeaklyRegular_singleton_iff _ _).1 h2.2).pow r)⟩
  have h4 : ∀ r : ℕ, r ≠ 0 → IsWeaklyRegular B ((l₁ ++ [ϖ ^ r]) ++ l₂) := fun r h0 =>
    IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal (h3 r) (by
      rw [hs, List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm) (by
      intro y hy
      rcases List.mem_append.1 hy with h | h
      · exact hL y h
      · rw [List.mem_singleton.1 h]; exact Ideal.pow_mem_of_mem _ hϖ _ (Nat.pos_of_ne_zero h0))
  refine ⟨?_, fun r => ⟨?_, ?_⟩, fun x l₃ hx => ?_⟩
  · have := ((isWeaklyRegular_append_iff B _ _).1 (h4 1 one_ne_zero)).1
    rwa [pow_one] at this
  · by_cases h0 : r = 0
    · subst h0
      have : Subsingleton (B ⧸ (Ideal.ofList l₁ ⊔ Ideal.span {ϖ ^ 0})) := by
        rw [Ideal.Quotient.subsingleton_iff, pow_zero, Ideal.span_singleton_one, sup_top_eq]
      refine ⟨fun i hi => fun x y _ => ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [Subsingleton.elim x y]
    · have := ((isWeaklyRegular_append_iff B _ _).1 (h4 r h0)).2
      refine (LinearEquiv.isWeaklyRegular_congr (Submodule.quotEquivOfEq _ _ ?_) l₂).1 this
      rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList_append, Ideal.ofList_singleton]
  · have := hf r
    rwa [hs, Ideal.ofList_append, sup_right_comm] at this
  · have := h2.1
    rw [hs, hx, ← List.singleton_append, ← List.append_assoc] at this
    exact ((isWeaklyRegular_append_iff B _ _).1 this).1
end

section
variable {O : Type} [CommRing O] [IsLocalRing O] {h : ℕ}

def variableSubPointList (a : Fin h → O) : List (MvPowerSeries (Fin h) O) := (List.finRange h).map fun i => X i - C (a i)

theorem isWeaklyRegular_variableSubPointList [IsLocalRing (MvPowerSeries (Fin h) O)] [IsNoetherianRing (MvPowerSeries (Fin h) O)] {ϖ : O}
    (hz : ∀ c : O, ϖ * c = 0 → c = 0) (hϖ : (C ϖ : MvPowerSeries (Fin h) O) ∈ maximalIdeal _)
    (hX : ∀ i, (X i : MvPowerSeries (Fin h) O) ∈ maximalIdeal _) (a : Fin h → O) (ha : ∀ i, ϖ ∣ a i) :
    IsWeaklyRegular (MvPowerSeries (Fin h) O) ([C ϖ] ++ variableSubPointList a) := by
  have h0 := VariablesWeaklyRegular.isWeaklyRegular_map_X_append_C (O := O) (List.finRange h) (fun i hi hm => by
    have hn := List.nodup_finRange h
    obtain ⟨j, hj, e⟩ := List.mem_take_iff_getElem.1 hm
    have := (List.Nodup.getElem_inj_iff hn).1 e
    omega) hz
  have h1 := IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal h0 List.perm_append_comm (by
    intro r hr
    rcases List.mem_append.1 hr with h | h
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
      exact hX i
    · rw [List.mem_singleton.1 h]; exact hϖ)
  have h2 := (isWeaklyRegular_append_iff _ _ _).1 h1
  refine (isWeaklyRegular_append_iff _ _ _).2 ⟨h2.1, ?_⟩
  refine ((AddEquiv.isWeaklyRegular_congr (e := AddEquiv.refl _) ?_).1 h2.2)
  rw [variableSubPointList, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro i _ x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨c, hc⟩ := ha i
  simp only [AddEquiv.refl_apply, ← Submodule.Quotient.mk_smul]
  rw [Submodule.Quotient.eq, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList_singleton, hc, map_mul]
  exact Ideal.mem_span_singleton.2 ⟨C c * x, by simp only [smul_eq_mul]; ring⟩

theorem ker_eq_ofList_variableSubPointList [IsLocalRing (MvPowerSeries (Fin h) O)] [IsNoetherianRing (MvPowerSeries (Fin h) O)] {ϖ : O}
    (hϖ : (C ϖ : MvPowerSeries (Fin h) O) ∈ maximalIdeal _) (g : MvPowerSeries (Fin h) O →+* O) (hg : ∀ o, g (C o) = o)
    (ha : ∀ i, ϖ ∣ g (X i)) : RingHom.ker g = Ideal.ofList (variableSubPointList fun i => g (X i)) := by
  have hle : Ideal.ofList (variableSubPointList fun i => g (X i)) ≤ RingHom.ker g := Ideal.span_le.2 fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    simp [RingHom.mem_ker, hg]
  refine le_antisymm ?_ hle
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := Ideal.span {C ϖ}) (IsNoetherian.noetherian _) ?_ ?_
  · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact (Ideal.span_singleton_le_iff_mem _).2 hϖ
  · intro y hy
    have h1 : y - C (constantCoeff y) ∈ Ideal.ofList ((List.finRange h).map (X (R := O))) := by
      rw [VariablesWeaklyRegular.memI0, VariableIdealRegularity.mem_pIdeal]
      intro m hm
      obtain rfl : m = 0 := Finsupp.ext fun j => hm j (List.mem_finRange j)
      simp
    have h2 : Ideal.ofList ((List.finRange h).map (X (R := O))) ≤
        Ideal.ofList (variableSubPointList fun i => g (X i)) ⊔ Ideal.span {C ϖ} := Ideal.span_le.2 fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      rw [← sub_add_cancel (X i) (C (g (X i)))]
      exact Submodule.add_mem_sup (Ideal.subset_span (List.mem_map.2 ⟨i, hi, rfl⟩))
        (Ideal.mem_span_singleton.2 (map_dvd C (ha i)))
    obtain ⟨p, hp, z, hz, e⟩ := Submodule.mem_sup.1 (h2 h1)
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.1 hz
    have e1 := congrArg g e
    rw [map_add, map_sub, map_mul, hg, hg, (RingHom.mem_ker.1 hy), RingHom.mem_ker.1 (hle hp)] at e1
    have e2 : y = p + C ϖ * (w - C (g w)) := by
      have e3 : constantCoeff y = -(ϖ * g w) := by linear_combination e1
      rw [e3, map_neg, map_mul] at e
      linear_combination -e
    rw [e2]
    refine Submodule.add_mem_sup hp (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) ?_)
    simp [RingHom.mem_ker, hg]

theorem finite_quotient_ker_sup_span {B : Type} [CommRing B] (c : O →+* B) (g : B →+* O) (hg : ∀ o, g (c o) = o) (x : O)
    [Finite (O ⧸ Ideal.span {x})] : Finite (B ⧸ (RingHom.ker g ⊔ Ideal.span {c x})) := by
  refine Finite.of_surjective (Ideal.Quotient.lift (Ideal.span {x}) ((Ideal.Quotient.mk _).comp c) fun a ha => ?_) fun y => ?_
  · exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton.2
      (map_dvd c (Ideal.mem_span_singleton.1 ha))))
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ideal.Quotient.mk _ (g y), ?_⟩
    rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, Ideal.Quotient.eq]
    exact Ideal.mem_sup_left (by simp [RingHom.mem_ker, hg])
end
end PowerSeriesRegularSequence
end Classicality
