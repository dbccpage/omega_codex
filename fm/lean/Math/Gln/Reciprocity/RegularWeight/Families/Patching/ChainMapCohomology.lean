import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EulerLengths
section

namespace ChangeOfWeight.CohomologyChainMaps
variable {R : Type} [CommRing R] {C C' C'' : NonnegCochainComplex R}

theorem cohomologyMap_mk₂ (f : NonnegCochainMap C C') (j : ℕ) (z : LinearMap.ker (C.d j)) :
    f.hmap j (Submodule.Quotient.mk z) = Submodule.Quotient.mk (f.cocycleMap₃ j z) := rfl

theorem cohomologyMap_congr₂ (f f' : NonnegCochainMap C C') (j : ℕ) (h : ∀ v, f.f j v = f'.f j v) (x : C.H j) :
    f.hmap j x = f'.hmap j x := by
  induction x using Submodule.Quotient.induction_on with
  | H z => rw [cohomologyMap_mk₂, cohomologyMap_mk₂]; congr 1; exact Subtype.ext (h z.1)

theorem cohomologyMap_comp₃ (f : NonnegCochainMap C C') (g : NonnegCochainMap C' C'') (gf : NonnegCochainMap C C'') (j : ℕ)
    (h : ∀ v, gf.f j v = g.f j (f.f j v)) (x : C.H j) : gf.hmap j x = g.hmap j (f.hmap j x) := by
  induction x using Submodule.Quotient.induction_on with
  | H z => rw [cohomologyMap_mk₂, cohomologyMap_mk₂, cohomologyMap_mk₂]; congr 1; exact Subtype.ext (h z.1)

theorem cohomologyMap_eq_smul (f : NonnegCochainMap C C) (j : ℕ) (c : R) (h : ∀ v, f.f j v = c • v) (x : C.H j) :
    f.hmap j x = c • x := by
  induction x using Submodule.Quotient.induction_on with
  | H z => rw [cohomologyMap_mk₂, ← Submodule.Quotient.mk_smul]; congr 1; exact Subtype.ext (h z.1)

theorem mem_B_of_mk_eq_zero {j : ℕ} (z : LinearMap.ker (C.d j))
    (h : (Submodule.Quotient.mk z : C.H j) = 0) : z.1 ∈ C.B j := by
  rw [Submodule.Quotient.mk_eq_zero] at h
  exact h

theorem mk_eq_of_sub_mem_B {j : ℕ} (z z' : LinearMap.ker (C.d j)) (h : z.1 - z'.1 ∈ C.B j) :
    (Submodule.Quotient.mk z : C.H j) = Submodule.Quotient.mk z' := by
  rw [Submodule.Quotient.eq]
  exact h

theorem B_le_ker (j : ℕ) (u : C.X j) (hu : u ∈ C.B j) : C.d j u = 0 := by
  cases j with
  | zero => simp only [NonnegCochainComplex.B, Submodule.mem_bot] at hu; rw [hu, map_zero]
  | succ k =>
    simp only [NonnegCochainComplex.B, LinearMap.mem_range] at hu
    obtain ⟨w, rfl⟩ := hu
    exact C.dd k w

theorem exists_hmap_eq_of_hmap_eq_zero (f : NonnegCochainMap C C') (g : NonnegCochainMap C' C'') (hinj : ∀ j, Function.Injective (f.f j))
    (hsur : ∀ j, Function.Surjective (g.f j)) (hex : ∀ j, LinearMap.range (f.f j) = LinearMap.ker (g.f j))
    (j : ℕ) (y : C'.H j) (hy : g.hmap j y = 0) : ∃ z, f.hmap j z = y := by
  induction y using Submodule.Quotient.induction_on with
  | H z' =>
    rw [cohomologyMap_mk₂] at hy
    have hB : g.f j z'.1 ∈ C''.B j := mem_B_of_mk_eq_zero _ hy
    obtain ⟨u, hu, hgu⟩ : ∃ u ∈ C'.B j, g.f j u = g.f j z'.1 := by
      cases j with
      | zero =>
        simp only [NonnegCochainComplex.B, Submodule.mem_bot] at hB
        exact ⟨0, by simp [NonnegCochainComplex.B], by rw [hB, map_zero]⟩
      | succ k =>
        simp only [NonnegCochainComplex.B, LinearMap.mem_range] at hB
        obtain ⟨w'', hw''⟩ := hB
        obtain ⟨w', rfl⟩ := hsur k w''
        exact ⟨C'.d k w', ⟨w', rfl⟩, by rw [g.comm]; exact hw''⟩
    have hk : z'.1 - u ∈ LinearMap.range (f.f j) := by
      rw [hex j, LinearMap.mem_ker, map_sub, hgu, sub_self]
    obtain ⟨z, hz⟩ := hk
    have hz' : C'.d j z'.1 = 0 := LinearMap.mem_ker.1 z'.2
    have hzc : C.d j z = 0 := hinj (j + 1) (by
      rw [map_zero, f.comm, hz, map_sub, hz', B_le_ker j u hu, sub_zero])
    refine ⟨Submodule.Quotient.mk ⟨z, hzc⟩, ?_⟩
    rw [cohomologyMap_mk₂]
    apply mk_eq_of_sub_mem_B
    change f.f j z - z'.1 ∈ C'.B j
    rw [hz, sub_sub_cancel_left]
    exact neg_mem hu

theorem cohomologyMap_injective_of_bijective (f : NonnegCochainMap C C') (hinj : ∀ j, Function.Injective (f.f j))
    (hsur : ∀ j, Function.Surjective (f.f j)) (j : ℕ) : Function.Injective (f.hmap j) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    rw [cohomologyMap_mk₂] at hx
    have hB : f.f j z.1 ∈ C'.B j := mem_B_of_mk_eq_zero _ hx
    rw [Submodule.Quotient.mk_eq_zero]
    change z.1 ∈ C.B j
    cases j with
    | zero =>
      simp only [NonnegCochainComplex.B, Submodule.mem_bot] at hB ⊢
      exact hinj 0 (by rw [hB, map_zero])
    | succ k =>
      simp only [NonnegCochainComplex.B, LinearMap.mem_range] at hB ⊢
      obtain ⟨w', hw'⟩ := hB
      obtain ⟨w, rfl⟩ := hsur k w'
      exact ⟨w, hinj (k + 1) (by rw [f.comm]; exact hw')⟩

end ChangeOfWeight.CohomologyChainMaps
end
section

namespace ChangeOfWeight.KilledUltraproductFinite
open CohomologyChainMaps
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U)

def IsKilledByIdealPow (a : FiniteCoefficientModule A Δ) (e : ℕ) : Prop := (𝔇.I ^ e • ⊤ : Submodule A a.X) = ⊥

theorem kil_of_le {a : FiniteCoefficientModule A Δ} {e e' : ℕ} (h : IsKilledByIdealPow 𝔇 a e) (he : e ≤ e') : IsKilledByIdealPow 𝔇 a e' :=
  eq_bot_iff.2 ((Submodule.smul_mono_left (Ideal.pow_le_pow_right he)).trans h.le)

theorem ev (e : ℕ) : ∀ᶠ n in (U : Filter ℕ), e ≤ 𝔇.κ n := 𝔇.lim.eventually_ge_atTop e

theorem ulim {Y : Type} [Finite Y] (φ : ℕ → Y) : ∃ ξ, ∀ᶠ n in (U : Filter ℕ), φ n = ξ := by
  obtain ⟨ξ, hξ⟩ := (Ultrafilter.map φ U).eq_pure_of_finite
  refine ⟨ξ, ?_⟩
  have : ({ξ} : Set Y) ∈ Ultrafilter.map φ U := by rw [hξ]; exact Ultrafilter.mem_pure.2 rfl
  exact Ultrafilter.mem_map.1 this

abbrev CohomologyUltraproduct (a : FiniteCoefficientModule A Δ) (j : ℕ) : Type := UPr U 𝔇.H fun n => (𝔇.D n a).H j

def CohomologyUltraproductMap {a b : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (j : ℕ) : CohomologyUltraproduct 𝔇 a j →ₗ[∀ n, 𝔇.H n] CohomologyUltraproduct 𝔇 b j :=
  upMap U fun n => (𝔇.map n f).hmap j

theorem VM_quotient_mk {a b : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (j : ℕ) (w : ∀ n, (𝔇.D n a).H j) :
    CohomologyUltraproductMap 𝔇 f j (Submodule.Quotient.mk w) = Submodule.Quotient.mk fun n => (𝔇.map n f).hmap j (w n) := rfl

theorem mk_eq_iff {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module (𝔇.H n) (X n)] (w w' : ∀ n, X n) :
    (Submodule.Quotient.mk w : UPr U 𝔇.H X) = Submodule.Quotient.mk w' ↔
      ∀ᶠ n in (U : Filter ℕ), w n = w' n := by
  rw [Submodule.Quotient.eq]
  change (∀ᶠ n in (U : Filter ℕ), (w - w') n = 0) ↔ _
  simp only [Pi.sub_apply, sub_eq_zero]

theorem mk_eq_zero_iff {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module (𝔇.H n) (X n)]
    (w : ∀ n, X n) :
    (Submodule.Quotient.mk w : UPr U 𝔇.H X) = 0 ↔ ∀ᶠ n in (U : Filter ℕ), w n = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]; rfl

theorem VM_comp_apply {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c) (e : ℕ) (ha : IsKilledByIdealPow 𝔇 a e)
    (hb : IsKilledByIdealPow 𝔇 b e) (hc : IsKilledByIdealPow 𝔇 c e) (j : ℕ) (x : CohomologyUltraproduct 𝔇 a j) :
    CohomologyUltraproductMap 𝔇 (g.comp f) j x = CohomologyUltraproductMap 𝔇 g j (CohomologyUltraproductMap 𝔇 f j x) := by
  induction x using Submodule.Quotient.induction_on with
  | H w =>
    rw [VM_quotient_mk, VM_quotient_mk, VM_quotient_mk, mk_eq_iff]
    filter_upwards [ev 𝔇 e] with n hn
    exact cohomologyMap_comp₃ _ _ _ j (fun v => 𝔇.map_comp n f g j v (kil_of_le 𝔇 ha hn) (kil_of_le 𝔇 hb hn)
      (kil_of_le 𝔇 hc hn)) (w n)

theorem VM_smulH_apply (a : FiniteCoefficientModule A Δ) (e : ℕ) (ha : IsKilledByIdealPow 𝔇 a e) (x : A) (j : ℕ) (v : CohomologyUltraproduct 𝔇 a j) :
    CohomologyUltraproductMap 𝔇 (FiniteCoefficientModule.smulHom₂ a x) j v = Pi.ringHom 𝔇.s x • v := by
  induction v using Submodule.Quotient.induction_on with
  | H w =>
    rw [VM_quotient_mk, ← Submodule.Quotient.mk_smul, mk_eq_iff]
    filter_upwards [ev 𝔇 e] with n hn
    rw [cohomologyMap_eq_smul _ j (𝔇.s n x) (fun v => 𝔇.map_smul n a x j v (kil_of_le 𝔇 ha hn))]
    rfl

theorem VV_smul_eq_zero_of_annihilates (a : FiniteCoefficientModule A Δ) (e : ℕ) (ha : IsKilledByIdealPow 𝔇 a e) (x : A) (hx : ∀ v : a.X, x • v = 0) (j : ℕ)
    (v : CohomologyUltraproduct 𝔇 a j) : Pi.ringHom 𝔇.s x • v = 0 := by
  have h1 : FiniteCoefficientModule.smulHom₂ a x = FiniteCoefficientModule.smulHom₂ a 0 :=
    Subtype.ext (LinearMap.ext fun v => by simp [FiniteCoefficientModule.smulHom₂, hx v])
  rw [← VM_smulH_apply 𝔇 a e ha x, h1, VM_smulH_apply 𝔇 a e ha 0, map_zero, zero_smul]

theorem exists_VM_eq_of_VM_eq_zero {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c) (e : ℕ) (ha : IsKilledByIdealPow 𝔇 a e)
    (hb : IsKilledByIdealPow 𝔇 b e) (hc : IsKilledByIdealPow 𝔇 c e) (hs : FiniteCoefficientModule.IsShortExact₂ f g) (j : ℕ) (y : CohomologyUltraproduct 𝔇 b j)
    (hy : CohomologyUltraproductMap 𝔇 g j y = 0) : ∃ z, CohomologyUltraproductMap 𝔇 f j z = y := by
  classical
  induction y using Submodule.Quotient.induction_on with
  | H w =>
    rw [VM_quotient_mk, mk_eq_zero_iff] at hy
    have hP : ∀ᶠ n in (U : Filter ℕ), ∃ z, (𝔇.map n f).hmap j z = w n := by
      filter_upwards [hy, ev 𝔇 e] with n h1 hn
      have hx := 𝔇.exact n f g (kil_of_le 𝔇 ha hn) (kil_of_le 𝔇 hb hn) (kil_of_le 𝔇 hc hn) hs
      exact exists_hmap_eq_of_hmap_eq_zero _ _ (fun j => (hx j).1) (fun j => (hx j).2.1) (fun j => (hx j).2.2) j (w n) h1
    refine ⟨Submodule.Quotient.mk fun n =>
      if h : ∃ z, (𝔇.map n f).hmap j z = w n then h.choose else 0, ?_⟩
    rw [VM_quotient_mk, mk_eq_iff]
    filter_upwards [hP] with n h
    rw [dif_pos h]
    exact h.choose_spec

theorem VM_injective_of_bijective {a b : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (e : ℕ)
    (hbij : ∀ n, e ≤ 𝔇.κ n → ∀ j, Function.Injective ((𝔇.map n f).f j) ∧
      Function.Surjective ((𝔇.map n f).f j)) (j : ℕ) : Function.Injective (CohomologyUltraproductMap 𝔇 f j) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  induction x using Submodule.Quotient.induction_on with
  | H w =>
    rw [VM_quotient_mk, mk_eq_zero_iff] at hx
    rw [mk_eq_zero_iff]
    filter_upwards [hx, ev 𝔇 e] with n h hn
    exact (injective_iff_map_eq_zero _).1 (cohomologyMap_injective_of_bijective _ (fun j => (hbij n hn j).1)
      (fun j => (hbij n hn j).2) j) _ h

theorem finite_ultraproduct_of_card_le {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module (𝔇.H n) (X n)] (c : ℕ)
    (h : ∀ᶠ n in (U : Filter ℕ), Finite (X n) ∧ Nat.card (X n) ≤ c) : Finite (UPr U 𝔇.H X) := by
  classical
  have hE : ∀ n, ∃ E : X n → Fin (c + 1), (Finite (X n) ∧ Nat.card (X n) ≤ c) →
      Function.Injective E := fun n => by
    by_cases hn : Finite (X n) ∧ Nat.card (X n) ≤ c
    · obtain ⟨h1, h2⟩ := hn
      exact ⟨fun x => Fin.castLE (by omega) (Finite.equivFin (X n) x), fun _ a b hab =>
        (Finite.equivFin (X n)).injective (Fin.castLE_injective _ hab)⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' hn⟩
  choose E hE using hE
  choose Ψ hΨ using fun w : ∀ n, X n => ulim (U := U) fun n => E n (w n)
  choose rep hrep using fun x : UPr U 𝔇.H X => Submodule.Quotient.mk_surjective _ x
  refine Finite.of_injective (fun x => Ψ (rep x)) fun x x' hxx => ?_
  rw [← hrep x, ← hrep x', mk_eq_iff]
  filter_upwards [hΨ (rep x), hΨ (rep x'), h] with n h1 h2 h3
  exact hE n h3 (by rw [h1, h2]; exact hxx)

theorem finite_VV (a : FiniteCoefficientModule A Δ) (j : ℕ) : Finite (CohomologyUltraproduct 𝔇 a j) := by
  obtain ⟨c, hc⟩ := 𝔇.bnd a
  exact finite_ultraproduct_of_card_le 𝔇 (c j) (hc.mono fun n h => h j)

end ChangeOfWeight.KilledUltraproductFinite
end
section

noncomputable section
namespace ChangeOfWeight
namespace CohomologyPowerIso

variable {R : Type} [CommRing R] (C C' : NonnegCochainComplex R) (k : ℕ) (E : ∀ j, C.X j ≃+ (Fin k → C'.X j))
  (hE : ∀ j v, E (j + 1) (C.d j v) = fun i => C'.d j (E j v i))

include hE in
theorem cyc_mem (j : ℕ) (v : LinearMap.ker (C.d j)) (i : Fin k) : E j v.1 i ∈ LinearMap.ker (C'.d j) := by
  have h1 := congrFun (hE j v.1) i
  rw [LinearMap.mem_ker.mp v.2, map_zero] at h1
  exact LinearMap.mem_ker.mpr h1.symm

def cocycleFamilyMap (j : ℕ) : LinearMap.ker (C.d j) →+ (Fin k → LinearMap.ker (C'.d j)) where
  toFun v i := ⟨E j v.1 i, cyc_mem C C' k E hE j v i⟩
  map_zero' := funext fun i => Subtype.ext (by simp)
  map_add' v w := funext fun i => Subtype.ext (by simp)

def cohomologyFamilyMap (j : ℕ) : C.H j →+ (Fin k → C'.H j) :=
  QuotientAddGroup.lift ((C.B j).submoduleOf (LinearMap.ker (C.d j))).toAddSubgroup
    ((Pi.addMonoidHom fun i => ((Submodule.mkQ ((C'.B j).submoduleOf (LinearMap.ker (C'.d j)))).toAddMonoidHom.comp
      (Pi.evalAddMonoidHom (fun _ => LinearMap.ker (C'.d j)) i))).comp (cocycleFamilyMap C C' k E hE j)) (by
    intro x hx
    funext i
    show (Submodule.Quotient.mk (cocycleFamilyMap C C' k E hE j x i) : C'.H j) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change x.1 ∈ C.B j at hx
    change E j x.1 i ∈ C'.B j
    cases j with
    | zero =>
      simp only [NonnegCochainComplex.B, Submodule.mem_bot] at hx ⊢
      simp [hx]
    | succ j =>
      obtain ⟨w, hw⟩ := hx
      exact ⟨E j w i, by rw [← hw, hE j w]⟩)

theorem cohomologyFamilyMap_mk (j : ℕ) (v : LinearMap.ker (C.d j)) (i : Fin k) :
    cohomologyFamilyMap C C' k E hE j (Submodule.Quotient.mk v) i = Submodule.Quotient.mk ⟨E j v.1 i, cyc_mem C C' k E hE j v i⟩ :=
  rfl

theorem cohomologyFamilyMap_injective (j : ℕ) : Function.Injective (cohomologyFamilyMap C C' k E hE j) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using Submodule.Quotient.induction_on with
  | H v =>
    have hi : ∀ i, E j v.1 i ∈ C'.B j := fun i => by
      have := congrFun hz i
      rw [cohomologyFamilyMap_mk, Pi.zero_apply, Submodule.Quotient.mk_eq_zero] at this
      exact this
    rw [Submodule.Quotient.mk_eq_zero]
    change v.1 ∈ C.B j
    cases j with
    | zero =>
      simp only [NonnegCochainComplex.B, Submodule.mem_bot] at hi ⊢
      have : E 0 v.1 = 0 := funext hi
      simpa using this
    | succ j =>
      choose w hw using hi
      refine ⟨(E j).symm w, ?_⟩
      apply (E (j + 1)).injective
      rw [hE j]
      funext i
      simp [hw i]

theorem cohomologyFamilyMap_surjective (j : ℕ) : Function.Surjective (cohomologyFamilyMap C C' k E hE j) := by
  intro z
  choose w hw using fun i => Submodule.Quotient.mk_surjective _ (z i)
  have hv : (E j).symm (fun i => (w i).1) ∈ LinearMap.ker (C.d j) := by
    rw [LinearMap.mem_ker]
    apply (E (j + 1)).injective
    rw [hE j, map_zero]
    funext i
    simp only [AddEquiv.apply_symm_apply, Pi.zero_apply]
    exact LinearMap.mem_ker.mp (w i).2
  refine ⟨Submodule.Quotient.mk ⟨_, hv⟩, funext fun i => ?_⟩
  rw [cohomologyFamilyMap_mk, ← hw i]
  congr 1
  exact Subtype.ext (by simp)

def hEqv (j : ℕ) : C.H j ≃+ (Fin k → C'.H j) :=
  AddEquiv.ofBijective (cohomologyFamilyMap C C' k E hE j) ⟨cohomologyFamilyMap_injective C C' k E hE j, cohomologyFamilyMap_surjective C C' k E hE j⟩

theorem hEq_apply (j : ℕ) (z : C.H j) : hEqv C C' k E hE j z = cohomologyFamilyMap C C' k E hE j z := rfl

theorem hEq_smul (j : ℕ) (h : R) (hh : ∀ v, E j (h • v) = fun i => h • E j v i) (z : C.H j) (i : Fin k) :
    hEqv C C' k E hE j (h • z) i = h • hEqv C C' k E hE j z i := by
  induction z using Submodule.Quotient.induction_on with
  | H v =>
    rw [hEq_apply, hEq_apply, ← Submodule.Quotient.mk_smul, cohomologyFamilyMap_mk, cohomologyFamilyMap_mk, ← Submodule.Quotient.mk_smul]
    congr 1
    exact Subtype.ext (by simp [hh])

theorem hEq_shift (j : ℕ) (h : R) (hh : ∀ v i, E j (h • v) i = if hi : (i : ℕ) = 0 then 0 else E j v ⟨i - 1, by omega⟩)
    (z : C.H j) (i : Fin k) :
    hEqv C C' k E hE j (h • z) i = if hi : (i : ℕ) = 0 then 0 else hEqv C C' k E hE j z ⟨i - 1, by omega⟩ := by
  induction z using Submodule.Quotient.induction_on with
  | H v =>
    rw [hEq_apply, ← Submodule.Quotient.mk_smul, cohomologyFamilyMap_mk]
    split_ifs with hi
    · rw [Submodule.Quotient.mk_eq_zero]
      have : E j (h • v).1 i = 0 := by
        change E j (h • v.1) i = 0
        rw [hh]; simp [hi]
      rw [Submodule.submoduleOf, Submodule.mem_comap]
      simp only [Submodule.subtype_apply, this]
      exact zero_mem _
    · rw [hEq_apply, cohomologyFamilyMap_mk]
      congr 1
      exact Subtype.ext (by change E j (h • v.1) i = _; rw [hh]; simp [hi])

end CohomologyPowerIso
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CohomologyPowerIso

open OrderDual

section
variable {R : Type} [CommRing R] (R0 : Set R) (yv : R) (SY S0 : Pk.ModuleInverseSystem R ℕᵒᵈ)
  (C0 : ∀ ℓ : ℕ, SY.X (toDual ℓ) →ₗ[R] S0.X (toDual ℓ)) (cf : ∀ ℓ : ℕ, SY.X (toDual ℓ) →+ (ℕ → S0.X (toDual ℓ)))

def AxSet : Prop :=
  (∀ ℓ L (h : ℓ ≤ L) z, C0 ℓ (SY.m (toDual L) (toDual ℓ) h z) = S0.m (toDual L) (toDual ℓ) h (C0 L z)) ∧
  (∀ ℓ g, g ∈ R0 → ∀ z i, cf ℓ (g • z) i = g • cf ℓ z i) ∧
  (∀ ℓ z i, i ≤ ℓ → cf ℓ (yv • z) i = if i = 0 then 0 else cf ℓ z (i - 1)) ∧
  (∀ ℓ z, cf ℓ z 0 = C0 ℓ z) ∧
  (∀ ℓ z, (∀ i ≤ ℓ, cf ℓ z i = 0) → z = 0) ∧
  (∀ ℓ z i, ℓ < i → cf ℓ z i = 0) ∧
  (∀ ℓ (f : ℕ → S0.X (toDual ℓ)), ∃ z, ∀ i ≤ ℓ, cf ℓ z i = f i) ∧
  (∀ ℓ, ∃ s : S0.X (toDual ℓ) →+ SY.X (toDual ℓ), (∀ g ∈ R0, ∀ x, s (g • x) = g • s x) ∧ ∀ x, C0 ℓ (s x) = x) ∧
  (∀ ℓ, Finite (SY.X (toDual ℓ)))

variable {R0 yv SY S0 C0 cf} (hA : AxSet R0 yv SY S0 C0 cf)
include hA

theorem ax_nat (ℓ L : ℕ) (h : ℓ ≤ L) (z : SY.X (toDual L)) :
    C0 ℓ (SY.m (toDual L) (toDual ℓ) h z) = S0.m (toDual L) (toDual ℓ) h (C0 L z) := hA.1 ℓ L h z
theorem ax_smul (ℓ : ℕ) (g : R) (hg : g ∈ R0) (z : SY.X (toDual ℓ)) (i : ℕ) : cf ℓ (g • z) i = g • cf ℓ z i :=
  hA.2.1 ℓ g hg z i
theorem ax_y (ℓ : ℕ) (z : SY.X (toDual ℓ)) (i : ℕ) (hi : i ≤ ℓ) :
    cf ℓ (yv • z) i = if i = 0 then 0 else cf ℓ z (i - 1) := hA.2.2.1 ℓ z i hi
theorem ax_zero (ℓ : ℕ) (z : SY.X (toDual ℓ)) : cf ℓ z 0 = C0 ℓ z := hA.2.2.2.1 ℓ z
theorem ax_ext (ℓ : ℕ) (z : SY.X (toDual ℓ)) (h : ∀ i ≤ ℓ, cf ℓ z i = 0) : z = 0 := hA.2.2.2.2.1 ℓ z h
theorem ax_top (ℓ : ℕ) (z : SY.X (toDual ℓ)) (i : ℕ) (h : ℓ < i) : cf ℓ z i = 0 := hA.2.2.2.2.2.1 ℓ z i h
theorem ax_surj (ℓ : ℕ) (f : ℕ → S0.X (toDual ℓ)) : ∃ z, ∀ i ≤ ℓ, cf ℓ z i = f i := hA.2.2.2.2.2.2.1 ℓ f
theorem ax_sec (ℓ : ℕ) : ∃ s : S0.X (toDual ℓ) →+ SY.X (toDual ℓ), (∀ g ∈ R0, ∀ x, s (g • x) = g • s x) ∧
    ∀ x, C0 ℓ (s x) = x := hA.2.2.2.2.2.2.2.1 ℓ
theorem ax_fin (ℓ : ℕ) : Finite (SY.X (toDual ℓ)) := hA.2.2.2.2.2.2.2.2 ℓ

theorem ax_pow (ℓ k : ℕ) (z : SY.X (toDual ℓ)) (i : ℕ) (hi : i ≤ ℓ) :
    cf ℓ (yv ^ k • z) i = if k ≤ i then cf ℓ z (i - k) else 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, ax_y hA _ _ _ hi]
    by_cases h0 : i = 0
    · simp [h0]
    · rw [if_neg h0, ih (i - 1) (by omega)]
      by_cases hk : k + 1 ≤ i
      · rw [if_pos (show k ≤ i - 1 by omega), if_pos hk, Nat.sub_sub, Nat.add_comm 1 k]
      · rw [if_neg (show ¬ k ≤ i - 1 by omega), if_neg hk]

theorem ax_kill (ℓ k : ℕ) (hk : ℓ < k) (z : SY.X (toDual ℓ)) : yv ^ k • z = 0 := by
  apply ax_ext hA
  intro i hi
  rw [ax_pow hA _ _ _ _ hi, if_neg (by omega)]

theorem ax_div (ℓ m : ℕ) (w : SY.X (toDual ℓ)) (hw : ∀ i < m, cf ℓ w i = 0) :
    ∃ u, w = yv ^ m • u := by
  obtain ⟨u, hu⟩ := ax_surj hA ℓ fun i => cf ℓ w (i + m)
  refine ⟨u, ?_⟩
  rw [← sub_eq_zero]
  apply ax_ext hA
  intro i hi
  rw [map_sub, Pi.sub_apply, ax_pow hA _ _ _ _ hi, sub_eq_zero]
  split_ifs with h
  · rw [hu (i - m) (by omega), Nat.sub_add_cancel h]
  · exact hw i (by omega)

theorem first_coeff_transition_naturality (ℓ L m : ℕ) (h : ℓ ≤ L) (hm : m ≤ ℓ) (w : SY.X (toDual L)) (hw : ∀ i < m, cf L w i = 0) :
    cf ℓ (SY.m (toDual L) (toDual ℓ) h w) m = S0.m (toDual L) (toDual ℓ) h (cf L w m) := by
  obtain ⟨u, rfl⟩ := ax_div hA L m w hw
  rw [map_smul, ax_pow hA _ _ _ _ hm, ax_pow hA _ _ _ _ (hm.trans h), if_pos le_rfl, if_pos le_rfl, Nat.sub_self, ax_zero hA, ax_zero hA,
    ax_nat hA]
end

end CohomologyPowerIso
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CohomologyPowerIso

open OrderDual

section
variable {R : Type} [CommRing R] {R0 : Set R} {yv : R} {SY S0 : Pk.ModuleInverseSystem R ℕᵒᵈ}
  {C0 : ∀ ℓ : ℕ, SY.X (toDual ℓ) →ₗ[R] S0.X (toDual ℓ)} {cf : ∀ ℓ : ℕ, SY.X (toDual ℓ) →+ (ℕ → S0.X (toDual ℓ))}

omit [CommRing R] in
theorem closed_forall {P : Type} [TopologicalSpace P] {ι : Sort*} (Q : ι → P → Prop)
    (h : ∀ i, IsClosed {f | Q i f}) : IsClosed {f | ∀ i, Q i f} := by
  rw [Set.setOf_forall]; exact isClosed_iInter h

omit [CommRing R] in
theorem closed_and {P : Type} [TopologicalSpace P] (Q Q' : P → Prop) (h : IsClosed {f | Q f})
    (h' : IsClosed {f | Q' f}) : IsClosed {f | Q f ∧ Q' f} := by
  rw [Set.setOf_and]; exact h.inter h'

def Good (R0 : Set R) (SY S0 : Pk.ModuleInverseSystem R ℕᵒᵈ) (C0 : ∀ ℓ : ℕ, SY.X (toDual ℓ) →ₗ[R] S0.X (toDual ℓ)) (ℓ : ℕ)
    (f : S0.lim → SY.X (toDual ℓ)) : Prop :=
  (∀ x x', f (x + x') = f x + f x') ∧ (∀ g ∈ R0, ∀ x, f (g • x) = g • f x) ∧ ∀ x, C0 ℓ (f x) = x.1 (toDual ℓ)

variable (hA : AxSet R0 yv SY S0 C0 cf)
include hA

theorem sec_exists : ∃ σ : ∀ ℓ : ℕ, S0.lim → SY.X (toDual ℓ), (∀ ℓ, Good R0 SY S0 C0 ℓ (σ ℓ)) ∧
    ∀ ℓ L (h : ℓ ≤ L) x, SY.m (toDual L) (toDual ℓ) h (σ L x) = σ ℓ x := by
  classical
  letI limitSeriesSum : ∀ ℓ : ℕ, TopologicalSpace (SY.X (toDual ℓ)) := fun _ => ⊥
  haveI : ∀ ℓ : ℕ, DiscreteTopology (SY.X (toDual ℓ)) := fun _ => ⟨rfl⟩
  haveI : ∀ ℓ : ℕ, Finite (SY.X (toDual ℓ)) := ax_fin hA
  haveI : ∀ ℓ : ℕ, CompactSpace (SY.X (toDual ℓ)) := fun _ => Finite.compactSpace
  have hev : ∀ ℓ x, Continuous fun f : (∀ ℓ : ℕ, S0.lim → SY.X (toDual ℓ)) => f ℓ x :=
    fun ℓ x => (continuous_apply x).comp (continuous_apply ℓ)
  have hgood : ∀ ℓ, IsClosed {f : ∀ ℓ : ℕ, S0.lim → SY.X (toDual ℓ) | Good R0 SY S0 C0 ℓ (f ℓ)} := by
    intro ℓ
    refine closed_and _ _ ?_ (closed_and _ _ ?_ ?_)
    · refine closed_forall _ fun x => closed_forall _ fun x' => ?_
      exact (isClosed_discrete {p : SY.X (toDual ℓ) × SY.X (toDual ℓ) × SY.X (toDual ℓ) | p.1 = p.2.1 + p.2.2}).preimage
        ((hev ℓ (x + x')).prodMk ((hev ℓ x).prodMk (hev ℓ x')))
    · refine closed_forall _ fun g => closed_forall _ fun _ => closed_forall _ fun x => ?_
      exact (isClosed_discrete {p : SY.X (toDual ℓ) × SY.X (toDual ℓ) | p.1 = g • p.2}).preimage
        ((hev ℓ (g • x)).prodMk (hev ℓ x))
    · refine closed_forall _ fun x => ?_
      exact (isClosed_discrete {p : SY.X (toDual ℓ) | C0 ℓ p = x.1 (toDual ℓ)}).preimage (hev ℓ x)
  let C : ℕ → Set (∀ ℓ : ℕ, S0.lim → SY.X (toDual ℓ)) := fun L =>
    {f | (∀ ℓ, ℓ ≤ L → Good R0 SY S0 C0 ℓ (f ℓ)) ∧
      ∀ ℓ (h : ℓ ≤ L), ∀ x, SY.m (toDual L) (toDual ℓ) h (f L x) = f ℓ x}
  have hcl : ∀ L, IsClosed (C L) := by
    intro L
    refine closed_and _ _ (closed_forall _ fun ℓ => closed_forall _ fun _ => hgood ℓ) ?_
    refine closed_forall _ fun ℓ => closed_forall _ fun h => closed_forall _ fun x => ?_
    exact (isClosed_discrete {p : SY.X (toDual L) × SY.X (toDual ℓ) |
      SY.m (toDual L) (toDual ℓ) h p.1 = p.2}).preimage ((hev L x).prodMk (hev ℓ x))
  have hdec : ∀ L, C (L + 1) ⊆ C L := by
    intro L f hf
    refine ⟨fun ℓ hℓ => hf.1 ℓ (by omega), fun ℓ h x => ?_⟩
    rw [← hf.2 L (Nat.le_succ L) x]
    exact (SY.m_comp _ _ _ _ _ _).trans (hf.2 ℓ (by omega) x)
  have hne : ∀ L, (C L).Nonempty := by
    intro L
    obtain ⟨s, hs1, hs2⟩ := ax_sec hA L
    let f : ∀ ℓ : ℕ, S0.lim → SY.X (toDual ℓ) := fun ℓ x =>
      if h : ℓ ≤ L then SY.m (toDual L) (toDual ℓ) h (s (x.1 (toDual L))) else 0
    refine ⟨f, fun ℓ hℓ => ⟨fun x x' => ?_, fun g hg x => ?_, fun x => ?_⟩, fun ℓ h x => ?_⟩
    · simp only [f, dif_pos hℓ, Submodule.coe_add, Pi.add_apply, map_add]
    · simp only [f, dif_pos hℓ, Submodule.coe_smul, Pi.smul_apply, hs1 g hg, map_smul]
    · simp only [f, dif_pos hℓ]
      rw [ax_nat hA, hs2]
      exact x.2 _ _ _
    · simp only [f, dif_pos h, dif_pos (le_refl L), SY.m_id]
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hdec hne
    (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at hσ
  exact ⟨σ, fun ℓ => (hσ ℓ).1 ℓ le_rfl, fun ℓ L h x => (hσ L).2 ℓ h x⟩
end

end CohomologyPowerIso
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CohomologyPowerIso

open OrderDual

section
variable {R : Type} [CommRing R] {R0 : Set R} {yv : R} {SY S0 : Pk.ModuleInverseSystem R ℕᵒᵈ}
  {C0 : ∀ ℓ : ℕ, SY.X (toDual ℓ) →ₗ[R] S0.X (toDual ℓ)} {cf : ∀ ℓ : ℕ, SY.X (toDual ℓ) →+ (ℕ → S0.X (toDual ℓ))}
  (hA : AxSet R0 yv SY S0 C0 cf) (σ : ∀ ℓ : ℕ, S0.lim → SY.X (toDual ℓ))
  (hσg : ∀ ℓ, Good R0 SY S0 C0 ℓ (σ ℓ)) (hσc : ∀ ℓ L (h : ℓ ≤ L) x, SY.m (toDual L) (toDual ℓ) h (σ L x) = σ ℓ x)

theorem good_zero {ℓ : ℕ} {f : S0.lim → SY.X (toDual ℓ)} (hf : Good R0 SY S0 C0 ℓ f) : f 0 = 0 := by
  have := hf.1 0 0
  rw [add_zero] at this
  exact left_eq_add.mp this

def levelwiseSum (yv : R) (σ : ∀ ℓ : ℕ, S0.lim → SY.X (toDual ℓ)) (x : ℕ → S0.lim) (ℓ : ℕ) : SY.X (toDual ℓ) :=
  ∑ m ∈ Finset.range (ℓ + 1), yv ^ m • σ ℓ (x m)

include hA hσc in
theorem transition_levelwiseSum (x : ℕ → S0.lim) (ℓ L : ℕ) (h : ℓ ≤ L) :
    SY.m (toDual L) (toDual ℓ) h (levelwiseSum yv σ x L) = levelwiseSum yv σ x ℓ := by
  unfold levelwiseSum
  rw [map_sum]
  simp_rw [map_smul, hσc]
  refine (Finset.sum_subset (fun m hm => by simp only [Finset.mem_range] at hm ⊢; omega) fun m _ hm => ?_).symm
  rw [Finset.mem_range] at hm
  exact ax_kill hA ℓ m (by omega) _

def limitSeriesSum (x : ℕ → S0.lim) : SY.lim :=
  ⟨fun k => levelwiseSum yv σ x (ofDual k), fun i j h => transition_levelwiseSum hA σ hσc x (ofDual j) (ofDual i) h⟩

theorem limitSeriesSum_apply (x : ℕ → S0.lim) (ℓ : ℕ) : (limitSeriesSum hA σ hσc x).1 (toDual ℓ) = levelwiseSum yv σ x ℓ := rfl

include hσg in
theorem limitSeriesSum_add (x x' : ℕ → S0.lim) : limitSeriesSum hA σ hσc (x + x') = limitSeriesSum hA σ hσc x + limitSeriesSum hA σ hσc x' := by
  refine Subtype.ext (funext fun k => ?_)
  show levelwiseSum yv σ (x + x') (ofDual k) = levelwiseSum yv σ x (ofDual k) + levelwiseSum yv σ x' (ofDual k)
  unfold levelwiseSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Pi.add_apply, (hσg _).1, smul_add]

include hσg in
theorem limitSeriesSum_smul (g : R) (hg : g ∈ R0) (x : ℕ → S0.lim) : limitSeriesSum hA σ hσc (g • x) = g • limitSeriesSum hA σ hσc x := by
  refine Subtype.ext (funext fun k => ?_)
  show levelwiseSum yv σ (g • x) (ofDual k) = g • levelwiseSum yv σ x (ofDual k)
  unfold levelwiseSum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Pi.smul_apply, (hσg _).2.1 g hg, smul_comm]

def shSeq (x : ℕ → S0.lim) : ℕ → S0.lim := fun m => if m = 0 then 0 else x (m - 1)

include hσg in
theorem limitSeriesSum_shift (x : ℕ → S0.lim) : limitSeriesSum hA σ hσc (shSeq x) = yv • limitSeriesSum hA σ hσc x := by
  refine Subtype.ext (funext fun k => ?_)
  show levelwiseSum yv σ (shSeq x) (ofDual k) = yv • levelwiseSum yv σ x (ofDual k)
  unfold levelwiseSum
  rw [Finset.smul_sum, Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [shSeq, if_true, good_zero (hσg _), Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
  rw [smul_zero, add_zero, smul_smul yv (yv ^ ofDual k), ← pow_succ', ax_kill hA _ (ofDual k + 1) (by omega),
    add_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_smul, ← pow_succ']
end

end CohomologyPowerIso
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CohomologyPowerIso

open OrderDual

section
variable {R : Type} [CommRing R] {R0 : Set R} {yv : R} {SY S0 : Pk.ModuleInverseSystem R ℕᵒᵈ}
  {C0 : ∀ ℓ : ℕ, SY.X (toDual ℓ) →ₗ[R] S0.X (toDual ℓ)} {cf : ∀ ℓ : ℕ, SY.X (toDual ℓ) →+ (ℕ → S0.X (toDual ℓ))}
  (hA : AxSet R0 yv SY S0 C0 cf) (σ : ∀ ℓ : ℕ, S0.lim → SY.X (toDual ℓ))
  (hσg : ∀ ℓ, Good R0 SY S0 C0 ℓ (σ ℓ)) (hσc : ∀ ℓ L (h : ℓ ≤ L) x, SY.m (toDual L) (toDual ℓ) h (σ L x) = σ ℓ x)

include hA in
theorem cf_levelwiseSum (x : ℕ → S0.lim) (ℓ i : ℕ) (hi : i ≤ ℓ) :
    cf ℓ (levelwiseSum yv σ x ℓ) i = ∑ m ∈ Finset.range (ℓ + 1), if m ≤ i then cf ℓ (σ ℓ (x m)) (i - m) else 0 := by
  unfold levelwiseSum
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun m _ => ax_pow hA ℓ m _ i hi

def tIhom : (ℕ → S0.lim) →+ SY.lim where
  toFun := limitSeriesSum hA σ hσc
  map_zero' := by
    have := limitSeriesSum_add hA σ hσg hσc 0 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  map_add' := limitSeriesSum_add hA σ hσg hσc

theorem tIh_apply (x : ℕ → S0.lim) : tIhom hA σ hσg hσc x = limitSeriesSum hA σ hσc x := rfl

theorem limitSeriesSumHom_injective : Function.Injective (tIhom hA σ hσg hσc) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h0 : ∀ ℓ, levelwiseSum yv σ x ℓ = 0 := fun ℓ => by
    have := congrArg (fun w : SY.lim => w.1 (toDual ℓ)) hx
    exact this
  funext i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hl : ∀ ℓ, i ≤ ℓ → (x i).1 (toDual ℓ) = 0 := by
      intro ℓ hℓ
      have := congrArg (fun z => cf ℓ z i) (h0 ℓ)
      rw [cf_levelwiseSum hA σ x ℓ i hℓ, map_zero, Pi.zero_apply, Finset.sum_eq_single i] at this
      · rw [if_pos le_rfl, Nat.sub_self, ax_zero hA, (hσg ℓ).2.2] at this
        exact this
      · intro m _ hm
        split_ifs with hmi
        · rw [ih m (by omega), Pi.zero_apply, good_zero (hσg ℓ), map_zero, Pi.zero_apply]
        · rfl
      · intro hn
        exact absurd (Finset.mem_range.mpr (by omega)) hn
    refine Subtype.ext (funext fun k => ?_)
    show (x i).1 k = 0
    by_cases hk : i ≤ ofDual k
    · exact hl (ofDual k) hk
    · have := (x i).2 (toDual i) k (show ofDual k ≤ i by omega)
      rw [← this, hl i le_rfl, map_zero]
end

end CohomologyPowerIso
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CohomologyPowerIso

open OrderDual

section
variable {R : Type} [CommRing R] {R0 : Set R} {yv : R} {SY S0 : Pk.ModuleInverseSystem R ℕᵒᵈ}
  {C0 : ∀ ℓ : ℕ, SY.X (toDual ℓ) →ₗ[R] S0.X (toDual ℓ)} {cf : ∀ ℓ : ℕ, SY.X (toDual ℓ) →+ (ℕ → S0.X (toDual ℓ))}
  (hA : AxSet R0 yv SY S0 C0 cf) (σ : ∀ ℓ : ℕ, S0.lim → SY.X (toDual ℓ))
  (hσg : ∀ ℓ, Good R0 SY S0 C0 ℓ (σ ℓ)) (hσc : ∀ ℓ L (h : ℓ ≤ L) x, SY.m (toDual L) (toDual ℓ) h (σ L x) = σ ℓ x)

def CoeffsBelowVanish (cf : ∀ ℓ : ℕ, SY.X (toDual ℓ) →+ (ℕ → S0.X (toDual ℓ))) (m : ℕ) (w : SY.lim) : Prop :=
  ∀ ℓ i, i < m → i ≤ ℓ → cf ℓ (w.1 (toDual ℓ)) i = 0

def coeffFamily (cf : ∀ ℓ : ℕ, SY.X (toDual ℓ) →+ (ℕ → S0.X (toDual ℓ))) (m : ℕ) (w : SY.lim) : ∀ k : ℕᵒᵈ, S0.X k :=
  fun k => S0.m (toDual (ofDual k + m)) k (show ofDual k ≤ ofDual k + m from Nat.le_add_right _ _)
    (cf (ofDual k + m) (w.1 (toDual (ofDual k + m))) m)

include hA in
theorem coeffFamily_mem_lim (m : ℕ) (w : SY.lim) (hw : CoeffsBelowVanish cf m w) : coeffFamily cf m w ∈ S0.lim := by
  intro i j h
  have hj : ofDual j ≤ ofDual i := h
  refine (S0.m_comp _ _ _ _ _ _).trans ?_
  have hh : ofDual j + m ≤ ofDual i + m := by omega
  have e1 : w.1 (toDual (ofDual j + m)) =
      SY.m (toDual (ofDual i + m)) (toDual (ofDual j + m)) hh (w.1 (toDual (ofDual i + m))) := (w.2 _ _ hh).symm
  show _ = S0.m _ j _ (cf (ofDual j + m) (w.1 (toDual (ofDual j + m))) m)
  rw [e1, first_coeff_transition_naturality hA (ofDual j + m) (ofDual i + m) m hh (by omega) _
    (fun i' hi' => hw _ i' hi' (by omega))]
  exact (S0.m_comp _ _ _ _ _ _).symm

def coef (m : ℕ) (w : SY.lim) (hw : CoeffsBelowVanish cf m w) : S0.lim := ⟨coeffFamily cf m w, coeffFamily_mem_lim hA m w hw⟩

theorem coef_val (m : ℕ) (w : SY.lim) (hw : CoeffsBelowVanish cf m w) (ℓ : ℕ) (hm : m ≤ ℓ) :
    (coef hA m w hw).1 (toDual ℓ) = cf ℓ (w.1 (toDual ℓ)) m := by
  have hh : ℓ ≤ ℓ + m := Nat.le_add_right _ _
  refine (first_coeff_transition_naturality hA ℓ (ℓ + m) m hh hm _ (fun i' hi' => hw _ i' hi' (by omega))).symm.trans ?_
  exact congrArg (fun z => cf ℓ z m) (w.2 _ _ _)

def limitSection (x : S0.lim) : SY.lim := ⟨fun k => σ (ofDual k) x, fun i j h => hσc (ofDual j) (ofDual i) h x⟩

def peelStep (m : ℕ) (w : SY.lim) (hw : CoeffsBelowVanish cf m w) : SY.lim := w - yv ^ m • limitSection σ hσc (coef hA m w hw)

include hσg in
theorem coeffsBelowVanish_peelStep (m : ℕ) (w : SY.lim) (hw : CoeffsBelowVanish cf m w) : CoeffsBelowVanish cf (m + 1) (peelStep hA σ hσc m w hw) := by
  intro ℓ i hi hiℓ
  show cf ℓ (w.1 (toDual ℓ) - yv ^ m • σ ℓ (coef hA m w hw)) i = 0
  rw [map_sub, Pi.sub_apply, ax_pow hA ℓ m _ i hiℓ]
  by_cases him : i < m
  · rw [hw ℓ i him hiℓ, if_neg (by omega), sub_zero]
  · have hi' : i = m := by omega
    subst hi'
    rw [if_pos le_rfl, Nat.sub_self, ax_zero hA, (hσg ℓ).2.2, coef_val hA i w hw ℓ hiℓ, sub_self]

def remSeq (z : SY.lim) : (m : ℕ) → {w : SY.lim // CoeffsBelowVanish cf m w}
  | 0 => ⟨z, fun _ i hi _ => absurd hi (Nat.not_lt_zero i)⟩
  | m + 1 => ⟨peelStep hA σ hσc m (remSeq z m).1 (remSeq z m).2, coeffsBelowVanish_peelStep hA σ hσg hσc m (remSeq z m).1 (remSeq z m).2⟩

def peeledCoeff (z : SY.lim) (m : ℕ) : S0.lim := coef hA m (remSeq hA σ hσg hσc z m).1 (remSeq hA σ hσg hσc z m).2

theorem sub_remSeq_eq_sum_limitSection (z : SY.lim) (K : ℕ) :
    z - (remSeq hA σ hσg hσc z K).1 = ∑ m ∈ Finset.range K, yv ^ m • limitSection σ hσc (peeledCoeff hA σ hσg hσc z m) := by
  induction K with
  | zero => simp [remSeq]
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    show z - (peelStep hA σ hσc K _ _) = _
    unfold peelStep
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
    rfl

theorem limitSeriesSumHom_surjective : Function.Surjective (tIhom hA σ hσg hσc) := by
  intro z
  refine ⟨peeledCoeff hA σ hσg hσc z, Subtype.ext (funext fun k => ?_)⟩
  have h1 := congrArg (fun w : SY.lim => w.1 k) (sub_remSeq_eq_sum_limitSection hA σ hσg hσc z (ofDual k + 1))
  simp only [Submodule.coe_sub, Pi.sub_apply, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
    Pi.smul_apply] at h1
  have h2 : (remSeq hA σ hσg hσc z (ofDual k + 1)).1.1 k = 0 :=
    ax_ext hA (ofDual k) _ fun i hi => (remSeq hA σ hσg hσc z (ofDual k + 1)).2 (ofDual k) i (by omega) hi
  rw [h2, sub_zero] at h1
  rw [tIh_apply]
  show levelwiseSum yv σ _ (ofDual k) = z.1 k
  rw [h1]
  rfl
end

end CohomologyPowerIso
end ChangeOfWeight
end
end
