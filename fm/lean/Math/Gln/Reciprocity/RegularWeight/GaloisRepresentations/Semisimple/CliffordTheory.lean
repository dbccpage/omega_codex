import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.ForMathlib.Compatibility.Statements
section
open scoped Matrix
noncomputable section
namespace RegularReciprocity
namespace AbstractCliffordTheory
open DworkFamily.St Module

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] [TopologicalSpace k] [T2Space k]
  {X : Type*} [AddCommGroup X] [Module k X] [FiniteDimensional k X]

structure Ctx (U H : Subgroup AbsGaloisRat) (R : AbsGaloisRat → X →ₗ[k] X) : Prop where
  hU : H ≤ U
  mul : ∀ a ∈ U, ∀ b ∈ U, R (a * b) = R a ∘ₗ R b
  one : R 1 = LinearMap.id
  nrm : ∀ g ∈ U, ∀ h ∈ H, g * h * g⁻¹ ∈ H
  com : ∀ a ∈ U, ∀ b ∈ U, a * b * a⁻¹ * b⁻¹ ∈ H
  cont : ∀ (l : X →ₗ[k] k) (w : X), ContinuousOn (fun g => l (R g w)) U
  opn : IsOpen (U : Set AbsGaloisRat)

def IsStableUnderSubgroup (S : Subgroup AbsGaloisRat) (R : AbsGaloisRat → X →ₗ[k] X) (Z : Submodule k X) : Prop := ∀ g ∈ S, ∀ z ∈ Z, R g z ∈ Z

def IsMinimalCliffordPair (U H : Subgroup AbsGaloisRat) (R : AbsGaloisRat → X →ₗ[k] X) : Prop :=
  ∀ (U' : Subgroup AbsGaloisRat) (t : ℕ) (y : Fin t → AbsGaloisRat) (Z : Submodule k X), IsOpen (U' : Set AbsGaloisRat) → H ≤ U' → U' ≤ U →
    (∀ j, y j ∈ U) → (∀ g ∈ U, ∃! j, (y j)⁻¹ * g ∈ U') → Z ≠ ⊥ → IsStableUnderSubgroup U' R Z →
    t * finrank k Z ≤ finrank k X → finrank k X ≤ finrank k Z

theorem rep_apply_inv_cancel {U H : Subgroup AbsGaloisRat} {R : AbsGaloisRat → X →ₗ[k] X} (C : Ctx U H R) {g : AbsGaloisRat} (hg : g ∈ U) (x : X) :
    R g (R g⁻¹ x) = x ∧ R g⁻¹ (R g x) = x := by
  have h1 := C.mul g hg g⁻¹ (U.inv_mem hg)
  have h2 := C.mul g⁻¹ (U.inv_mem hg) g hg
  rw [mul_inv_cancel, C.one] at h1
  rw [inv_mul_cancel, C.one] at h2
  exact ⟨(LinearMap.congr_fun h1 x).symm, (LinearMap.congr_fun h2 x).symm⟩

theorem eq_bot_or_top_of_isMinimalCliffordPair {U H : Subgroup AbsGaloisRat} {R : AbsGaloisRat → X →ₗ[k] X} (C : Ctx U H R) (M : IsMinimalCliffordPair U H R) (Z : Submodule k X)
    (hZ : IsStableUnderSubgroup U R Z) : Z = ⊥ ∨ Z = ⊤ := by
  by_cases h : Z = ⊥
  · exact Or.inl h
  refine Or.inr (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le Z) ?_))
  refine M U 1 (fun _ => 1) Z C.opn C.hU le_rfl (fun _ => U.one_mem) ?_ h hZ ?_
  · intro g hg
    exact ⟨0, by simpa using hg, fun j _ => Subsingleton.elim _ _⟩
  · simpa using Submodule.finrank_le Z

theorem ssH {U H : Subgroup AbsGaloisRat} {R : AbsGaloisRat → X →ₗ[k] X} (C : Ctx U H R) (M : IsMinimalCliffordPair U H R) (Z : Submodule k X)
    (hZ : IsStableUnderSubgroup H R Z) : ∃ Z', IsStableUnderSubgroup H R Z' ∧ IsCompl Z Z' := by
  classical
  have sup : ∀ A B : Submodule k X, IsStableUnderSubgroup H R A → IsStableUnderSubgroup H R B → IsStableUnderSubgroup H R (A ⊔ B) := by
    intro A B hA hB h hh z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
    rw [map_add]; exact Submodule.add_mem_sup (hA h hh a ha) (hB h hh b hb)
  by_cases hT : Z = ⊤
  · exact ⟨⊥, fun _ _ z hz => by rw [(Submodule.mem_bot k).1 hz, map_zero]; exact Submodule.zero_mem _,
      hT ▸ isCompl_top_bot⟩
  have hXn : (⊤ : Submodule k X) ≠ ⊥ := fun h => hT (by rw [h]; exact eq_bot_iff.2 (h ▸ le_top))
  have hex : ∃ m, ∃ W0 : Submodule k X, IsStableUnderSubgroup H R W0 ∧ W0 ≠ ⊥ ∧ finrank k W0 = m :=
    ⟨_, ⊤, fun _ _ _ _ => Submodule.mem_top, hXn, rfl⟩
  obtain ⟨W0, hW0s, hW0n, hW0d⟩ := Nat.find_spec hex
  have hfinrankMinimal : ∀ Y, IsStableUnderSubgroup H R Y → Y ≠ ⊥ → finrank k W0 ≤ finrank k Y := fun Y hY hYn => by
    rw [hW0d]; exact Nat.find_min' hex ⟨Y, hY, hYn, rfl⟩
  let Yg : AbsGaloisRat → Submodule k X := fun g => W0.map (R g)
  have hYs : ∀ g ∈ U, IsStableUnderSubgroup H R (Yg g) := by
    rintro g hg h hh _ ⟨w, hw, rfl⟩
    have h' : g⁻¹ * h * g ∈ H := by simpa using C.nrm _ (U.inv_mem hg) h hh
    refine ⟨R (g⁻¹ * h * g) w, hW0s _ h' w hw, ?_⟩
    show R g (R (g⁻¹ * h * g) w) = R h (R g w)
    rw [← LinearMap.comp_apply, ← C.mul _ hg _ (U.mul_mem (U.mul_mem (U.inv_mem hg) (C.hU hh)) hg),
      ← LinearMap.comp_apply, ← C.mul _ (C.hU hh) _ hg]
    congr 2; group
  have hYi : ∀ g ∈ U, ∀ Y ≤ Yg g, IsStableUnderSubgroup H R Y → Y = ⊥ ∨ Y = Yg g := by
    intro g hg Y hle hY
    by_cases hYb : Y = ⊥
    · exact Or.inl hYb
    right
    have hinj : Function.Injective (R g⁻¹) := fun a b e => by
      rw [← (rep_apply_inv_cancel C hg a).1, ← (rep_apply_inv_cancel C hg b).1, e]
    have hY' : IsStableUnderSubgroup H R (Y.map (R g⁻¹)) := by
      rintro h hh _ ⟨y, hy, rfl⟩
      have h' : g * h * g⁻¹ ∈ H := C.nrm _ hg h hh
      refine ⟨R (g * h * g⁻¹) y, hY _ h' y hy, ?_⟩
      show R g⁻¹ (R (g * h * g⁻¹) y) = R h (R g⁻¹ y)
      rw [← LinearMap.comp_apply, ← C.mul _ (U.inv_mem hg) _ (U.mul_mem (U.mul_mem hg (C.hU hh)) (U.inv_mem hg)),
        ← LinearMap.comp_apply, ← C.mul _ (C.hU hh) _ (U.inv_mem hg)]
      congr 2; group
    have hY'n : Y.map (R g⁻¹) ≠ ⊥ := fun e => hYb (by
      refine eq_bot_iff.2 fun y hy => (Submodule.mem_bot k).2 (hinj ?_)
      have := Submodule.mem_map_of_mem (f := R g⁻¹) hy
      rw [e] at this
      rw [(Submodule.mem_bot k).1 this, map_zero])
    have d1 := hfinrankMinimal _ hY' hY'n
    have d2 : finrank k (Y.map (R g⁻¹)) = finrank k Y := (Submodule.equivMapOfInjective _ hinj Y).finrank_eq.symm
    have d3 : finrank k (Yg g) ≤ finrank k W0 := Submodule.finrank_map_le _ _
    exact Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) (by omega))
  have hYn : ∀ g ∈ U, Yg g ≠ ⊥ := fun g hg e => hW0n (by
    refine eq_bot_iff.2 fun w hw => (Submodule.mem_bot k).2 ?_
    have := Submodule.mem_map_of_mem (f := R g) hw
    rw [show Submodule.map (R g) W0 = Yg g from rfl, e] at this
    rw [← (rep_apply_inv_cancel C hg w).2, (Submodule.mem_bot k).1 this, map_zero])
  have hsup : (⨆ g : U, Yg g) = ⊤ := by
    rcases eq_bot_or_top_of_isMinimalCliffordPair C M (⨆ g : U, Yg g) (by
      intro g hg z hz
      refine Submodule.iSup_induction _ (motive := fun z => R g z ∈ ⨆ g : U, Yg g) hz ?_ ?_ ?_
      · rintro ⟨g', hg'⟩ _ ⟨w, hw, rfl⟩
        refine Submodule.mem_iSup_of_mem (⟨g * g', U.mul_mem hg hg'⟩ : U) ⟨w, hw, ?_⟩
        show R (g * g') w = R g (R g' w)
        rw [C.mul _ hg _ hg']; rfl
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro a b ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb) with h | h
    · exact absurd (eq_bot_iff.2 (h ▸ le_iSup (fun g : U => Yg g) ⟨1, U.one_mem⟩)) (hYn 1 U.one_mem)
    · exact h
  have hex2 : ∃ m, ∃ W'' : Submodule k X, IsStableUnderSubgroup H R W'' ∧ Z ⊓ W'' = ⊥ ∧ finrank k W'' + m = finrank k X :=
    ⟨finrank k X, ⊥, fun _ _ z hz => by rw [(Submodule.mem_bot k).1 hz, map_zero]; exact Submodule.zero_mem _,
      inf_bot_eq Z, by simp⟩
  obtain ⟨W'', hWs, hWd, hWr⟩ := Nat.find_spec hex2
  refine ⟨W'', hWs, ⟨disjoint_iff.2 hWd, codisjoint_iff.2 (eq_top_iff.2 (hsup ▸ iSup_le fun g => ?_))⟩⟩
  by_contra hno
  rcases hYi g g.2 (Yg g ⊓ (Z ⊔ W'')) inf_le_left (fun h hh z hz =>
    ⟨hYs g g.2 h hh z hz.1, sup Z W'' hZ hWs h hh z hz.2⟩) with h0 | h0
  · have hs3 : IsStableUnderSubgroup H R (W'' ⊔ Yg g) := sup _ _ hWs (hYs g g.2)
    have hd3 : Z ⊓ (W'' ⊔ Yg g) = ⊥ := by
      refine eq_bot_iff.2 fun v hv => ?_
      obtain ⟨w, hw, y, hy, hwy⟩ := Submodule.mem_sup.1 hv.2
      have hy0 : y ∈ Yg g ⊓ (Z ⊔ W'') := ⟨hy, by
        rw [show y = v - w by rw [← hwy]; abel]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hv.1) (Submodule.mem_sup_right hw)⟩
      rw [h0, Submodule.mem_bot] at hy0
      rw [hy0, add_zero] at hwy
      rw [← hWd]; exact ⟨hv.1, hwy ▸ hw⟩
    have hlt : W'' < W'' ⊔ Yg g := lt_of_le_of_ne le_sup_left fun e => hYn g g.2 (by
      refine eq_bot_iff.2 fun y hy => ?_
      rw [← h0]
      exact ⟨hy, Submodule.mem_sup_right (e ▸ Submodule.mem_sup_right hy)⟩)
    have hf := Submodule.finrank_lt_finrank_of_lt hlt
    have hle3 := Submodule.finrank_le (W'' ⊔ Yg g)
    have hm := Nat.find_min' hex2 ⟨_, hs3, hd3, Nat.add_sub_cancel' (Submodule.finrank_le _)⟩
    omega
  · exact hno (h0 ▸ inf_le_right)

theorem commEig {E : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E] {E0 : Submodule k E} (S : Set (E →ₗ[k] E))
    (hc : ∀ a ∈ S, ∀ b ∈ S, ∀ e ∈ E0, a (b e) = b (a e)) (h0 : E0 ≠ ⊥)
    (hs : ∀ a ∈ S, ∀ e ∈ E0, a e ∈ E0) : ∃ u ∈ E0, u ≠ 0 ∧ ∀ a ∈ S, ∃ c : k, a u = c • u := by
  classical
  suffices H : ∀ N, ∀ E1 : Submodule k E, finrank k E1 = N → E1 ≤ E0 → E1 ≠ ⊥ →
      (∀ a ∈ S, ∀ e ∈ E1, a e ∈ E1) → ∃ u ∈ E1, u ≠ 0 ∧ ∀ a ∈ S, ∃ c : k, a u = c • u from
    H _ E0 rfl le_rfl h0 hs
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro E1 hN hle hne hst
  by_cases hall : ∀ a ∈ S, ∃ c : k, ∀ e ∈ E1, a e = c • e
  · obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨u, hu, hu0, fun a ha => let ⟨c, hc⟩ := hall a ha; ⟨c, hc u hu⟩⟩
  push Not at hall
  obtain ⟨a, ha, hna⟩ := hall
  obtain ⟨w0, hw0, hw0'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  haveI : Nontrivial E1 := ⟨⟨⟨w0, hw0⟩, 0, fun h => hw0' (congrArg Subtype.val h)⟩⟩
  let aR : Module.End k E1 := a.restrict (hst a ha)
  have hc' : ∀ b ∈ S, ∀ e ∈ E0, a (b e) = b (a e) := fun b hb e he => hc a ha b hb e he
  obtain ⟨c, hcE⟩ := Module.End.exists_eigenvalue aR
  obtain ⟨v, hv⟩ := hcE.exists_hasEigenvector
  have mk : ∀ e, e ∈ LinearMap.ker (a - c • LinearMap.id) ↔ a e = c • e := fun e => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  have hv1 : aR v = c • v := Module.End.mem_eigenspace_iff.1 hv.1
  have hv2 : a v = c • (v : E) := congrArg Subtype.val hv1
  let E2 : Submodule k E := E1 ⊓ LinearMap.ker (a - c • LinearMap.id)
  have hvE2 : (v : E) ∈ E2 := ⟨v.2, (mk _).2 hv2⟩
  obtain ⟨e1, he1, he1'⟩ := hna c
  have hlt : E2 < E1 := lt_of_le_of_ne inf_le_left fun h => he1' (by
    have : e1 ∈ E2 := h ▸ he1
    exact (mk _).1 this.2)
  have hlt' : finrank k E2 < N := hN ▸ Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨u, hu, hu0, hue⟩ := ih _ hlt' E2 rfl (inf_le_left.trans hle)
    (fun h => by
      have : (v : E) = 0 := by rw [h] at hvE2; exact hvE2
      exact hv.2 (Subtype.ext this))
    (fun b hb e he => ⟨hst b hb e he.1, by
      have h2 := (mk _).1 he.2
      exact (mk _).2 (by rw [hc' b hb e (hle he.1), h2, map_smul])⟩)
  exact ⟨u, hu.1, hu0, hue⟩

end AbstractCliffordTheory
end RegularReciprocity
end
end
section
noncomputable section
namespace RegularReciprocity
namespace AbstractCliffordTheory
open DworkFamily.St Module

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] [TopologicalSpace k] [T2Space k]
  {X : Type*} [AddCommGroup X] [Module k X] [FiniteDimensional k X]

theorem eigClosed {U H : Subgroup AbsGaloisRat} {R : AbsGaloisRat → X →ₗ[k] X} (C : Ctx U H R) (u : X →ₗ[k] X) (v : X) (c : k) :
    IsClosed {g | g ∈ U ∧ u (R g v) = c • R g v} := by
  have hU : IsClosed (U : Set AbsGaloisRat) := U.isClosed_of_isOpen C.opn
  have e : {g | g ∈ U ∧ u (R g v) = c • R g v} =
      ⋂ l : Module.Dual k X, ((U : Set AbsGaloisRat) ∩ (fun g => (l ∘ₗ (u - c • LinearMap.id)) (R g v)) ⁻¹' {0}) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      SetLike.mem_coe, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    constructor
    · rintro ⟨hg, h⟩ l; exact ⟨hg, by rw [h, sub_self, map_zero]⟩
    · intro h
      obtain ⟨w0, hw0⟩ : ∃ w0 : Module.Dual k X, True := ⟨0, trivial⟩
      refine ⟨(h w0).1, ?_⟩
      have := (Module.forall_dual_apply_eq_zero_iff k (u (R g v) - c • R g v)).1 fun l => (h l).2
      exact sub_eq_zero.1 this
  rw [e]
  exact isClosed_iInter fun l => (C.cont _ v).preimage_isClosed_of_isClosed hU isClosed_singleton

theorem openKer {U H : Subgroup AbsGaloisRat} {R : AbsGaloisRat → X →ₗ[k] X} (C : Ctx U H R) (u : X →ₗ[k] X) (v : X) (μ : k)
    (hv0 : v ≠ 0) (huv : u v = μ • v) (hμ0 : μ ≠ 0) (η : ∀ g, g ∈ U → k)
    (hcomm : ∀ g (hg : g ∈ U) x, R g (u x) = η g hg • u (R g x)) (hη0 : ∀ g (hg : g ∈ U), η g hg ≠ 0) :
    IsOpen {g | ∃ hg : g ∈ U, η g hg = 1} := by
  have key : ∀ g (hg : g ∈ U), u (R g v) = (μ / η g hg) • R g v := by
    intro g hg
    have := hcomm g hg v
    rw [huv, map_smul] at this
    rw [div_eq_inv_mul, mul_smul, this, smul_smul, inv_mul_cancel₀ (hη0 g hg), one_smul]
  have hne : ∀ g (hg : g ∈ U), R g v ≠ 0 := fun g hg h => hv0 (by rw [← (rep_apply_inv_cancel C hg v).2, h, map_zero])
  have hS : {c | Module.End.HasEigenvalue u c ∧ c ≠ μ}.Finite := (Module.End.finite_hasEigenvalue u).subset (fun c hc => hc.1)
  have e : {g | ∃ hg : g ∈ U, η g hg = 1} = (U : Set AbsGaloisRat) ∩
      (⋃ c ∈ {c | Module.End.HasEigenvalue u c ∧ c ≠ μ}, {g | g ∈ U ∧ u (R g v) = c • R g v})ᶜ := by
    ext g
    constructor
    · rintro ⟨hg, h1⟩
      refine ⟨hg, fun hm => ?_⟩
      obtain ⟨c, hc, _, hc'⟩ := Set.mem_iUnion₂.1 hm
      have := key g hg
      rw [h1, div_one, hc'] at this
      exact hc.2 (smul_left_injective k (hne g hg) this)
    · rintro ⟨hg, h⟩
      refine ⟨hg, ?_⟩
      by_contra h1
      apply h
      refine Set.mem_iUnion₂.2 ⟨μ / η g hg, ⟨?_, ?_⟩, hg, key g hg⟩
      · exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (key g hg), hne g hg⟩
      · intro h2
        rw [div_eq_iff (hη0 g hg)] at h2
        exact h1 (mul_left_cancel₀ hμ0 (h2.symm.trans (mul_one μ).symm))
  rw [e]
  exact C.opn.inter (hS.isClosed_biUnion fun c _ => eigClosed C u v c).isOpen_compl

theorem finrankBiSup {ι : Type*} [DecidableEq ι] {p : ι → Submodule k X} (hp : iSupIndep p) (s : Finset ι) :
    finrank k (⨆ i ∈ s, p i : Submodule k X) = ∑ i ∈ s, finrank k (p i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha, ← ih]
    have hd : p a ⊓ (⨆ i ∈ s, p i) = ⊥ := by
      refine disjoint_iff.1 ((hp a).mono_right (iSup₂_le fun i hi => ?_))
      exact le_iSup₂_of_le (f := fun j (_ : j ≠ a) => p j) i (fun h => ha (h ▸ hi)) le_rfl
    have := Submodule.finrank_sup_add_finrank_inf_eq (p a) (⨆ i ∈ s, p i)
    rw [hd, finrank_bot] at this
    omega

theorem genMap {U : Subgroup AbsGaloisRat} {R : AbsGaloisRat → X →ₗ[k] X} (u : X →ₗ[k] X) (μ : k) (η : ∀ g, g ∈ U → k)
    (hcomm : ∀ g (hg : g ∈ U) x, R g (u x) = η g hg • u (R g x)) (hη0 : ∀ g (hg : g ∈ U), η g hg ≠ 0)
    (g : AbsGaloisRat) (hg : g ∈ U) (x : X) (hx : x ∈ Module.End.maxGenEigenspace u μ) :
    R g x ∈ Module.End.maxGenEigenspace u (μ / η g hg) := by
  rw [Module.End.mem_maxGenEigenspace] at hx ⊢
  obtain ⟨N, hN⟩ := hx
  refine ⟨N, ?_⟩
  have hu' : ∀ y, u (R g y) = (η g hg)⁻¹ • R g (u y) := fun y => by
    rw [hcomm g hg y, smul_smul, inv_mul_cancel₀ (hη0 g hg), one_smul]
  have step : ∀ y, (u - (μ / η g hg) • (1 : Module.End k X)) (R g y) =
      (η g hg)⁻¹ • R g ((u - μ • (1 : Module.End k X)) y) := fun y => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul,
      smul_sub, smul_smul, hu']
    rw [div_eq_inv_mul]
  have key : ∀ (N : ℕ) y, ((u - (μ / η g hg) • (1 : Module.End k X)) ^ N) (R g y) =
      ((η g hg)⁻¹) ^ N • R g (((u - μ • (1 : Module.End k X)) ^ N) y) := by
    intro N; induction N with
    | zero => intro y; simp
    | succ N ih =>
      intro y
      simp only [pow_succ', Module.End.mul_apply]
      rw [ih, map_smul, step, smul_smul, mul_comm]
  rw [key, hN, map_zero, smul_zero]

theorem etaCongr {U : Subgroup AbsGaloisRat} (η : ∀ g, g ∈ U → k) {a b : AbsGaloisRat} (h : a = b) (ha : a ∈ U) (hb : b ∈ U) :
    η a ha = η b hb := by subst h; rfl

theorem repCount {U H : Subgroup AbsGaloisRat} {R : AbsGaloisRat → X →ₗ[k] X} (C : Ctx U H R) (u : X →ₗ[k] X) (v : X) (μ : k)
    (hv0 : v ≠ 0) (huv : u v = μ • v) (hμ0 : μ ≠ 0) (η : ∀ g, g ∈ U → k)
    (hcomm : ∀ g (hg : g ∈ U) x, R g (u x) = η g hg • u (R g x)) (hη0 : ∀ g (hg : g ∈ U), η g hg ≠ 0)
    (hηm : ∀ a (ha : a ∈ U) b (hb : b ∈ U), η (a * b) (U.mul_mem ha hb) = η a ha * η b hb)
    (hη1 : η 1 U.one_mem = 1) :
    ∃ (t : ℕ) (y : Fin t → AbsGaloisRat), (∀ j, y j ∈ U) ∧
      (∀ g ∈ U, ∃! j, ∃ h : (y j)⁻¹ * g ∈ U, η _ h = 1) ∧
      t * finrank k (Module.End.maxGenEigenspace u μ) ≤ finrank k X := by
  classical
  have key : ∀ g (hg : g ∈ U), u (R g v) = (μ / η g hg) • R g v := by
    intro g hg
    have := hcomm g hg v
    rw [huv, map_smul] at this
    rw [div_eq_inv_mul, mul_smul, this, smul_smul, inv_mul_cancel₀ (hη0 g hg), one_smul]
  have hne : ∀ g (hg : g ∈ U), R g v ≠ 0 := fun g hg h => hv0 (by rw [← (rep_apply_inv_cancel C hg v).2, h, map_zero])
  have hfin : {c | ∃ g, ∃ hg : g ∈ U, η g hg = c}.Finite := by
    refine ((Module.End.finite_hasEigenvalue u).image (fun ν => μ / ν)).subset ?_
    rintro c ⟨g, hg, rfl⟩
    exact ⟨μ / η g hg, Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (key g hg), hne g hg⟩, div_div_cancel₀ hμ0⟩
  set fs := hfin.toFinset
  let e := fs.equivFin
  have hy : ∀ j : Fin fs.card, ∃ g, ∃ hg : g ∈ U, η g hg = (e.symm j).1 :=
    fun j => hfin.mem_toFinset.1 (e.symm j).2
  choose y hyU hyη using hy
  have hinv : ∀ a (ha : a ∈ U), η a⁻¹ (U.inv_mem ha) = (η a ha)⁻¹ := by
    intro a ha
    have h1 := hηm a ha a⁻¹ (U.inv_mem ha)
    rw [etaCongr η (mul_inv_cancel a) _ U.one_mem, hη1] at h1
    exact eq_inv_of_mul_eq_one_right h1.symm
  have hmem : ∀ j g (hg : g ∈ U), (∃ h : (y j)⁻¹ * g ∈ U, η _ h = 1) ↔ η g hg = (e.symm j).1 := by
    intro j g hg
    rw [← hyη j]
    constructor
    · rintro ⟨h, h1⟩
      rw [etaCongr η rfl h (U.mul_mem (U.inv_mem (hyU j)) hg), hηm _ (U.inv_mem (hyU j)) _ hg, hinv _ (hyU j)] at h1
      exact ((inv_mul_eq_one₀ (hη0 _ _)).1 h1).symm
    · intro h1
      refine ⟨U.mul_mem (U.inv_mem (hyU j)) hg, ?_⟩
      rw [hηm _ (U.inv_mem (hyU j)) _ hg, hinv _ (hyU j), h1, inv_mul_cancel₀ (hη0 _ _)]
  refine ⟨fs.card, y, hyU, fun g hg => ?_, ?_⟩
  · have hc : η g hg ∈ fs := hfin.mem_toFinset.2 ⟨g, hg, rfl⟩
    refine ⟨e ⟨_, hc⟩, (hmem _ g hg).2 (by simp), fun j hj => ?_⟩
    have := (hmem j g hg).1 hj
    apply e.symm.injective
    rw [Equiv.symm_apply_apply]
    exact Subtype.ext this.symm
  · set ν : Fin fs.card → k := fun j => μ / η (y j) (hyU j)
    have hνi : ∀ i j, ν i = ν j → i = j := by
      intro i j h
      have h2 : η (y i) (hyU i) = η (y j) (hyU j) := by
        have := mul_left_cancel₀ hμ0 (by simpa only [ν, div_eq_mul_inv] using h)
        exact inv_injective this
      rw [hyη, hyη] at h2
      exact e.symm.injective (Subtype.ext h2)
    have hle : ∀ j, finrank k (Module.End.maxGenEigenspace u μ) ≤ finrank k (Module.End.maxGenEigenspace u (ν j)) := by
      intro j
      have hinj : Function.Injective (R (y j)) := fun a b h => by
        rw [← (rep_apply_inv_cancel C (hyU j) a).2, ← (rep_apply_inv_cancel C (hyU j) b).2, h]
      rw [(Submodule.equivMapOfInjective _ hinj _).finrank_eq]
      exact Submodule.finrank_mono (Submodule.map_le_iff_le_comap.2 fun x hx =>
        genMap u μ η hcomm hη0 (y j) (hyU j) x hx)
    calc fs.card * finrank k (Module.End.maxGenEigenspace u μ)
        = ∑ _j : Fin fs.card, finrank k (Module.End.maxGenEigenspace u μ) := by simp
      _ ≤ ∑ j : Fin fs.card, finrank k (Module.End.maxGenEigenspace u (ν j)) := Finset.sum_le_sum fun j _ => hle j
      _ = ∑ c ∈ Finset.univ.image ν, finrank k (Module.End.maxGenEigenspace u c) :=
          (Finset.sum_image (s := Finset.univ) (g := ν)
            (f := fun c => finrank k (Module.End.maxGenEigenspace u c)) fun i _ j _ h => hνi i j h).symm
      _ = finrank k (⨆ c ∈ Finset.univ.image ν, Module.End.maxGenEigenspace u c : Submodule k X) :=
          (finrankBiSup (Module.End.independent_maxGenEigenspace u) _).symm
      _ ≤ finrank k X := Submodule.finrank_le _

end AbstractCliffordTheory
end RegularReciprocity
end
end
section
noncomputable section
namespace RegularReciprocity
namespace AbstractCliffordTheory
open DworkFamily.St Module

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] [TopologicalSpace k] [T2Space k]
  {X : Type*} [AddCommGroup X] [Module k X] [FiniteDimensional k X]

theorem noSplit {U H : Subgroup AbsGaloisRat} {R : AbsGaloisRat → X →ₗ[k] X} (C : Ctx U H R) (M : IsMinimalCliffordPair U H R) (u : X →ₗ[k] X)
    (hu : u ≠ 0) (hH : ∀ h ∈ H, u ∘ₗ R h = R h ∘ₗ u) (htr : LinearMap.trace k X u = 0)
    (he : ∀ g ∈ U, ∃ c : k, R g ∘ₗ u ∘ₗ R g⁻¹ = c • u) : False := by
  classical
  choose η hη using he
  have hcomm : ∀ g (hg : g ∈ U) x, R g (u x) = η g hg • u (R g x) := fun g hg x => by
    have := LinearMap.congr_fun (hη g hg) (R g x)
    simp only [LinearMap.comp_apply, (rep_apply_inv_cancel C hg x).2, LinearMap.smul_apply] at this
    exact this
  have hη0 : ∀ g (hg : g ∈ U), η g hg ≠ 0 := by
    intro g hg h0
    apply hu; ext x
    have := congrArg (R g⁻¹) (hcomm g hg x)
    rw [(rep_apply_inv_cancel C hg _).2, h0, zero_smul, map_zero] at this
    exact this
  have hker : LinearMap.ker u = ⊥ := by
    rcases eq_bot_or_top_of_isMinimalCliffordPair C M (LinearMap.ker u) (fun g hg z hz => by
      rw [LinearMap.mem_ker] at hz ⊢
      have := hcomm g hg z
      rw [hz, map_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (hη0 g hg)) with h | h
    · exact h
    · exact absurd (LinearMap.ker_eq_top.1 h) hu
  have hnt : Nontrivial X := by
    by_contra hn; rw [not_nontrivial_iff_subsingleton] at hn; exact hu (Subsingleton.elim _ _)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue u
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have huv : u v = μ • v := Module.End.mem_eigenspace_iff.1 hv.1
  have hμ0 : μ ≠ 0 := fun h => hv.2 (by
    rw [h, zero_smul] at huv
    exact LinearMap.ker_eq_bot.1 hker (huv.trans (map_zero u).symm))
  by_cases hall : ∀ g (hg : g ∈ U), η g hg = 1
  · rcases eq_bot_or_top_of_isMinimalCliffordPair C M (Module.End.eigenspace u μ) (fun g hg z hz => by
      rw [Module.End.mem_eigenspace_iff] at hz ⊢
      have := hcomm g hg z
      rw [hall, one_smul, hz, map_smul] at this
      exact this.symm) with h | h
    · exact hv.2 (by
        have : v ∈ Module.End.eigenspace u μ := Module.End.mem_eigenspace_iff.2 huv
        rw [h] at this; exact this)
    · have hu' : u = μ • LinearMap.id := LinearMap.ext fun x => by
        have : x ∈ Module.End.eigenspace u μ := h ▸ Submodule.mem_top
        simpa using Module.End.mem_eigenspace_iff.1 this
      rw [hu', map_smul, LinearMap.trace_id, smul_eq_mul] at htr
      exact (mul_eq_zero.1 htr).elim hμ0 (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
  push Not at hall
  obtain ⟨g0, hg0, hne⟩ := hall
  have hηm : ∀ a (ha : a ∈ U) b (hb : b ∈ U), η (a * b) (U.mul_mem ha hb) = η a ha * η b hb := by
    intro a ha b hb
    obtain ⟨x, hx⟩ : ∃ x, u x ≠ 0 := by by_contra h; push Not at h; exact hu (LinearMap.ext h)
    have e := hcomm (a * b) (U.mul_mem ha hb) (R b⁻¹ (R a⁻¹ x))
    simp only [C.mul a ha b hb, LinearMap.comp_apply, (rep_apply_inv_cancel C hb _).1, (rep_apply_inv_cancel C ha _).1] at e
    rw [hcomm b hb, (rep_apply_inv_cancel C hb _).1, map_smul, hcomm a ha, (rep_apply_inv_cancel C ha _).1, smul_smul] at e
    exact (smul_left_injective k hx e).symm.trans (mul_comm _ _)
  have hηH : ∀ h (hh : h ∈ H), η h (C.hU hh) = 1 := by
    intro h hh
    obtain ⟨x, hx⟩ : ∃ x, u x ≠ 0 := by by_contra h; push Not at h; exact hu (LinearMap.ext h)
    have e := hcomm h (C.hU hh) x
    have e2 := LinearMap.congr_fun (hH h hh) x
    simp only [LinearMap.comp_apply] at e2
    rw [← e2] at e
    have e3 : (1 : k) • u (R h x) = η h (C.hU hh) • u (R h x) := by rw [one_smul]; exact e
    have hx' : u (R h x) ≠ 0 := by
      rw [e2]; intro h0; apply hx
      have := congrArg (R h⁻¹) h0; rwa [(rep_apply_inv_cancel C (C.hU hh) _).2, map_zero] at this
    exact (smul_left_injective k hx' e3).symm
  let U' : Subgroup AbsGaloisRat :=
    { carrier := {g | ∃ hg : g ∈ U, η g hg = 1}
      mul_mem' := fun {a b} ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨U.mul_mem ha hb, by rw [hηm a ha b hb, ea, eb, one_mul]⟩
      one_mem' := ⟨U.one_mem, by simpa using hηH 1 H.one_mem⟩
      inv_mem' := fun {a} ⟨ha, ea⟩ => ⟨U.inv_mem ha, by
        have := hηm a ha a⁻¹ (U.inv_mem ha)
        simp only [mul_inv_cancel] at this
        rw [show η 1 _ = 1 from hηH 1 H.one_mem, ea, one_mul] at this
        exact this.symm⟩ }
  have hHU' : H ≤ U' := fun h hh => ⟨C.hU hh, hηH h hh⟩
  have hU'U : U' ≤ U := fun g hg => hg.1
  let Z := Module.End.maxGenEigenspace u μ
  have hZn : Z ≠ ⊥ := fun h0 => hv.2 (by
    have : v ∈ Z := Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 huv)
    rw [h0] at this; exact this)
  have hZs : IsStableUnderSubgroup U' R Z := by
    rintro g ⟨hg, e1⟩ z hz
    have hz' : z ∈ Module.End.maxGenEigenspace u μ := hz
    show R g z ∈ Module.End.maxGenEigenspace u μ
    rw [Module.End.mem_maxGenEigenspace] at hz' ⊢
    obtain ⟨N, hN⟩ := hz'
    refine ⟨N, ?_⟩
    have hc : ∀ y, u (R g y) = R g (u y) := fun y => by rw [hcomm g hg, e1, one_smul]
    have key : ∀ (N : ℕ) y, ((u - μ • (1 : Module.End k X)) ^ N) (R g y) =
        R g (((u - μ • (1 : Module.End k X)) ^ N) y) := by
      intro N; induction N with
      | zero => intro y; simp
      | succ N ih =>
        intro y
        rw [pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply]
        simp [hc]
    rw [key, hN, map_zero]
  have hopen : IsOpen (U' : Set AbsGaloisRat) := openKer C u v μ hv.2 huv hμ0 η hcomm hη0
  have hrep : ∃ (t : ℕ) (y : Fin t → AbsGaloisRat), (∀ j, y j ∈ U) ∧ (∀ g ∈ U, ∃! j, (y j)⁻¹ * g ∈ U') ∧
      t * finrank k Z ≤ finrank k X := by
    exact repCount C u v μ hv.2 huv hμ0 η hcomm hη0 hηm (hηH 1 H.one_mem)
  obtain ⟨t, y, hy, hyr, hcnt⟩ := hrep
  have hZt : Z = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le Z)
    (M U' t y Z hopen hHU' hU'U hy hyr hZn hZs hcnt))
  have hnil : IsNilpotent (u - μ • 1) := by
    refine ⟨Module.End.maxGenEigenspaceIndex u μ, LinearMap.ext fun x => ?_⟩
    have hx : x ∈ Module.End.maxGenEigenspace u μ := show x ∈ Z from hZt ▸ Submodule.mem_top
    rw [Module.End.maxGenEigenspace_eq] at hx
    exact LinearMap.mem_ker.1 (Module.End.mem_genEigenspace_nat.1 hx)
  have ht := (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  rw [map_sub, htr, map_smul, LinearMap.trace_one, smul_eq_mul, zero_sub, neg_eq_zero] at ht
  exact (mul_eq_zero.1 ht).elim hμ0 (Nat.cast_ne_zero.2 Module.finrank_pos.ne')

theorem core {U H : Subgroup AbsGaloisRat} {R : AbsGaloisRat → X →ₗ[k] X} (C : Ctx U H R) (M : IsMinimalCliffordPair U H R) (Z : Submodule k X)
    (hZ : IsStableUnderSubgroup H R Z) : Z = ⊥ ∨ Z = ⊤ := by
  by_contra hn
  push Not at hn
  obtain ⟨Z', hZ', hc⟩ := ssH C M Z hZ
  set π : X →ₗ[k] X := Z.projection Z' hc with hπ
  have hπZ : ∀ z ∈ Z, π z = z := fun z hz => Submodule.projection_apply_of_mem_left hc hz
  have hπZ' : ∀ z ∈ Z', π z = 0 := fun z hz => Submodule.projection_apply_right hc ⟨z, hz⟩
  have hdec : ∀ x : X, x - π x ∈ Z' := fun x => Submodule.sub_projection_mem hc x
  have hπm : ∀ x, π x ∈ Z := fun x => Submodule.projection_apply_mem hc x
  have hπH : ∀ h ∈ H, π ∘ₗ R h = R h ∘ₗ π := fun h hh => by
    ext x
    simp only [LinearMap.comp_apply]
    have e1 : x = π x + (x - π x) := by abel
    conv_lhs => rw [e1, map_add, map_add, hπZ _ (hZ h hh _ (hπm x)),
      hπZ' _ (hZ' h hh _ (hdec x)), add_zero]
  let E0 : Submodule k (X →ₗ[k] X) :=
    { carrier := {u | (∀ h ∈ H, u ∘ₗ R h = R h ∘ₗ u) ∧ LinearMap.trace k X u = 0}
      add_mem' := fun {a b} ha hb => ⟨fun h hh => by
          rw [LinearMap.add_comp, LinearMap.comp_add, ha.1 h hh, hb.1 h hh], by
          rw [map_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨fun h _ => by simp, by simp⟩
      smul_mem' := fun c a ha => ⟨fun h hh => by
          rw [LinearMap.smul_comp, LinearMap.comp_smul, ha.1 h hh], by
          rw [map_smul, ha.2, smul_zero]⟩ }
  obtain ⟨z0, hz0, hz0'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn.1
  have hZ'b : Z' ≠ ⊥ := fun hb => hn.2 (by rw [hb] at hc; exact eq_top_of_isCompl_bot hc)
  obtain ⟨z1, hz1, hz1'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZ'b
  haveI : Nontrivial X := ⟨⟨z0, 0, hz0'⟩⟩
  have hE0 : E0 ≠ ⊥ := by
    intro hb
    set c : k := LinearMap.trace k X π / (finrank k X : k) with hcdef
    have hm : π - c • LinearMap.id ∈ E0 := ⟨fun h hh => by
        rw [LinearMap.sub_comp, LinearMap.comp_sub, hπH h hh, LinearMap.smul_comp, LinearMap.comp_smul,
          LinearMap.id_comp, LinearMap.comp_id], by
        have hf : (finrank k X : k) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
        rw [map_sub, map_smul, LinearMap.trace_id, smul_eq_mul, hcdef, div_mul_cancel₀ _ hf, sub_self]⟩
    rw [hb, Submodule.mem_bot, sub_eq_zero] at hm
    have e0 := LinearMap.congr_fun hm z0
    have e1 := LinearMap.congr_fun hm z1
    rw [hπZ z0 hz0] at e0
    rw [hπZ' z1 hz1] at e1
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at e0 e1
    rcases smul_eq_zero.1 e1.symm with h0 | h0
    · rw [h0, zero_smul] at e0; exact hz0' e0
    · exact hz1' h0
  let cj : AbsGaloisRat → (X →ₗ[k] X) →ₗ[k] (X →ₗ[k] X) := fun g =>
    { toFun := fun u => R g ∘ₗ u ∘ₗ R g⁻¹
      map_add' := fun a b => by rw [LinearMap.add_comp, LinearMap.comp_add]
      map_smul' := fun c a => by rw [LinearMap.smul_comp, LinearMap.comp_smul]; rfl }
  have cjv : ∀ g u, cj g u = R g ∘ₗ u ∘ₗ R g⁻¹ := fun _ _ => rfl
  have hRR : ∀ g ∈ U, R g⁻¹ ∘ₗ R g = LinearMap.id ∧ R g ∘ₗ R g⁻¹ = LinearMap.id := fun g hg =>
    ⟨LinearMap.ext fun x => (rep_apply_inv_cancel C hg x).2, LinearMap.ext fun x => (rep_apply_inv_cancel C hg x).1⟩
  have cjm : ∀ a ∈ U, ∀ b ∈ U, ∀ u, cj (a * b) u = cj a (cj b u) := fun a ha b hb u => by
    rw [cjv, cjv, cjv, C.mul a ha b hb, mul_inv_rev, C.mul _ (U.inv_mem hb) _ (U.inv_mem ha)]
    simp only [LinearMap.comp_assoc]
  have cjH : ∀ c ∈ H, ∀ u ∈ E0, cj c u = u := fun c hc u hu => by
    rw [cjv, ← LinearMap.comp_assoc, ← hu.1 c hc, LinearMap.comp_assoc, (hRR c (C.hU hc)).2, LinearMap.comp_id]
  have hs : ∀ a ∈ {T | ∃ g ∈ U, T = cj g}, ∀ e ∈ E0, a e ∈ E0 := by
    rintro _ ⟨g, hg, rfl⟩ u hu
    refine ⟨fun h hh => ?_, ?_⟩
    · have h' : g⁻¹ * h * g⁻¹⁻¹ ∈ H := C.nrm _ (U.inv_mem hg) h hh
      rw [inv_inv] at h'
      have e1 : R g⁻¹ ∘ₗ R h = R (g⁻¹ * h * g) ∘ₗ R g⁻¹ := by
        rw [C.mul _ (U.mul_mem (U.inv_mem hg) (C.hU hh)) _ hg, C.mul _ (U.inv_mem hg) _ (C.hU hh),
          LinearMap.comp_assoc, LinearMap.comp_assoc, (hRR g hg).2, LinearMap.comp_id]
      have e2 : R g ∘ₗ R (g⁻¹ * h * g) = R h ∘ₗ R g := by
        rw [C.mul _ (U.mul_mem (U.inv_mem hg) (C.hU hh)) _ hg, C.mul _ (U.inv_mem hg) _ (C.hU hh)]
        simp only [← LinearMap.comp_assoc, (hRR g hg).2, LinearMap.id_comp]
      show (R g ∘ₗ u ∘ₗ R g⁻¹) ∘ₗ R h = R h ∘ₗ (R g ∘ₗ u ∘ₗ R g⁻¹)
      rw [LinearMap.comp_assoc, LinearMap.comp_assoc, e1, ← LinearMap.comp_assoc (R g⁻¹) (R (g⁻¹ * h * g)) u,
        hu.1 _ h']
      rw [show R g ∘ₗ ((R (g⁻¹ * h * g) ∘ₗ u) ∘ₗ R g⁻¹) = (R g ∘ₗ R (g⁻¹ * h * g)) ∘ₗ u ∘ₗ R g⁻¹ by
        simp only [LinearMap.comp_assoc], e2]
      simp only [LinearMap.comp_assoc]
    · show LinearMap.trace k X (R g ∘ₗ (u ∘ₗ R g⁻¹)) = 0
      rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, (hRR g hg).1, LinearMap.comp_id]
      exact hu.2
  have hcm : ∀ a ∈ {T | ∃ g ∈ U, T = cj g}, ∀ b ∈ {T | ∃ g ∈ U, T = cj g}, ∀ e ∈ E0, a (b e) = b (a e) := by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩ u hu
    have hc : g * g' * (g' * g)⁻¹ ∈ H := by
      have := C.com g hg g' hg'
      rwa [show g * g' * (g' * g)⁻¹ = g * g' * g⁻¹ * g'⁻¹ by group]
    have e : g * g' = (g * g' * (g' * g)⁻¹) * (g' * g) := by group
    rw [← cjm g hg g' hg', ← cjm g' hg' g hg, e, cjm _ (C.hU hc) _ (U.mul_mem hg' hg),
      cjH _ hc _ (hs _ ⟨_, U.mul_mem hg' hg, rfl⟩ u hu)]
  obtain ⟨u, hu, hu0, hue⟩ := commEig _ hcm hE0 hs
  exact noSplit C M u hu0 hu.1 hu.2 fun g hg => hue (cj g) ⟨g, hg, rfl⟩

end AbstractCliffordTheory
end RegularReciprocity
end
end
section
open scoped Matrix
noncomputable section
namespace RegularReciprocity
namespace AbstractCliffordTheory
open DworkFamily.St St Module

variable {p n : ℕ} [Fact p.Prime]

structure StableSubspaceDatum (F : Fld) (r : Rep p n) (K : Fld) (W : Submodule (Ql p) (Fin n → Ql p)) : Prop where
  fin : IsFiniteOverRat K
  le : F ≤ K
  hH : ∀ g ∈ Gal F, eps p g = 1 → g ∈ Gal K
  ne : W ≠ ⊥
  st : ∀ g ∈ Gal K, ∀ w ∈ W, (r g).val *ᵥ w ∈ W
  cnt : ∃ (d : ℕ) (x : Fin d → AbsGaloisRat), Reps F K x ∧ d * finrank (Ql p) W ≤ n

theorem stableSubspaceDatum_top (F : Fld) (r : Rep p n) (hF : IsFiniteOverRat F) (hn : 0 < n) : StableSubspaceDatum F r F ⊤ := by
  refine ⟨hF, le_rfl, fun g hg _ => hg, ?_, fun _ _ _ _ => Submodule.mem_top, 1, fun _ => 1, ?_, ?_⟩
  · haveI : Nontrivial (Fin n → Ql p) := by
      haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      infer_instance
    exact top_ne_bot
  · exact ⟨fun _ => (Gal F).one_mem, fun g hg => ⟨0, by simpa using hg, fun j _ => Subsingleton.elim _ _⟩⟩
  · simp

theorem exMin (F : Fld) (r : Rep p n) (hF : IsFiniteOverRat F) (hn : 0 < n) : ∃ K W, StableSubspaceDatum F r K W ∧
    ∀ K' W', StableSubspaceDatum F r K' W' → finrank (Ql p) W ≤ finrank (Ql p) W' := by
  classical
  have hex : ∃ m, ∃ K W, StableSubspaceDatum F r K W ∧ finrank (Ql p) W = m := ⟨_, F, ⊤, stableSubspaceDatum_top F r hF hn, rfl⟩
  obtain ⟨K, W, hP, hd⟩ := Nat.find_spec hex
  refine ⟨K, W, hP, fun K' W' hP' => ?_⟩
  rw [hd]
  exact Nat.find_min' hex ⟨K', W', hP', rfl⟩

theorem eps_one (a : FAb) : eps p 1 = 1 := by
  have h := (a.2 p).2.2.2.1 1 1
  rw [one_mul] at h
  exact mul_left_cancel₀ h.2 (h.1.symm.trans (mul_one _).symm)

theorem eps_mul (a : FAb) (x y : AbsGaloisRat) : eps p (x * y) = eps p x * eps p y := ((a.2 p).2.2.2.1 x y).1

theorem eps_inv (a : FAb) (x : AbsGaloisRat) : eps p x⁻¹ * eps p x = 1 := by
  rw [← eps_mul a, inv_mul_cancel, eps_one a]

def GaloisInfKerCyclotomic (a : FAb) (p : ℕ) [Fact p.Prime] (F : Fld) : Subgroup AbsGaloisRat where
  carrier := {g | g ∈ Gal F ∧ eps p g = 1}
  mul_mem' := fun {x y} hx hy => ⟨(Gal F).mul_mem hx.1 hy.1, by rw [eps_mul a, hx.2, hy.2, one_mul]⟩
  one_mem' := ⟨(Gal F).one_mem, eps_one a⟩
  inv_mem' := fun {x} hx => ⟨(Gal F).inv_mem hx.1, by have := eps_inv (p := p) a x; rwa [hx.2, mul_one] at this⟩

open Classical in
def RestrictionToStableSubmodule (K : Fld) (r : Rep p n) (W : Submodule (Ql p) (Fin n → Ql p))
    (hst : ∀ g ∈ Gal K, ∀ w ∈ W, (r g).val *ᵥ w ∈ W) (g : AbsGaloisRat) : W →ₗ[Ql p] W :=
  if hg : g ∈ Gal K then (Matrix.toLin' (r g).val).restrict (fun w hw => by simpa using hst g hg w hw)
  else LinearMap.id

theorem rw_apply {K : Fld} {r : Rep p n} {W : Submodule (Ql p) (Fin n → Ql p)}
    {hst : ∀ g ∈ Gal K, ∀ w ∈ W, (r g).val *ᵥ w ∈ W} {g : AbsGaloisRat} (hg : g ∈ Gal K) (w : W) :
    (RestrictionToStableSubmodule K r W hst g w : Fin n → Ql p) = (r g).val *ᵥ w := by
  simp [RestrictionToStableSubmodule, hg, LinearMap.restrict_apply]

theorem rep_one {F : Fld} {r : Rep p n} (hr : IsRep F r) : r 1 = 1 := by
  have h := hr.1 1 (Gal F).one_mem 1 (Gal F).one_mem
  rw [one_mul] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem minIrr (g : GaloisCorrespondenceLaws) (a : FAb) (F : Fld) (r : Rep p n) (hr : IsRep F r) (K : Fld) (W : Submodule (Ql p) (Fin n → Ql p))
    (hP : StableSubspaceDatum F r K W) (hm : ∀ K' W', StableSubspaceDatum F r K' W' → finrank (Ql p) W ≤ finrank (Ql p) W') :
    ∀ Z ≤ W, (∀ h ∈ Gal F, eps p h = 1 → ∀ z ∈ Z, (r h).val *ᵥ z ∈ Z) → Z = ⊥ ∨ Z = W := by
  have hKF : Gal K ≤ Gal F := ((g.1 F K).1).2 hP.le
  set R := RestrictionToStableSubmodule K r W hP.st with hR
  have C : Ctx (Gal K) (GaloisInfKerCyclotomic a p F) R := by
    refine ⟨fun h hh => hP.hH h hh.1 hh.2, fun x hx y hy => ?_, ?_, fun x hx h hh => ?_, fun x hx y hy => ?_, ?_,
      (g.2.1 K hP.fin).1⟩
    · ext w
      simp only [LinearMap.comp_apply, hR, rw_apply ((Gal K).mul_mem hx hy), rw_apply hx, rw_apply hy]
      rw [hr.1 x (hKF hx) y (hKF hy), Units.val_mul, Matrix.mulVec_mulVec]
    · ext w
      simp only [hR, rw_apply (Gal K).one_mem, rep_one hr, Units.val_one, Matrix.one_mulVec, LinearMap.id_apply]
    · refine ⟨(Gal F).mul_mem ((Gal F).mul_mem (hKF hx) hh.1) ((Gal F).inv_mem (hKF hx)), ?_⟩
      rw [eps_mul a, eps_mul a, hh.2, mul_one, mul_comm, eps_inv a]
    · refine ⟨(Gal F).mul_mem ((Gal F).mul_mem ((Gal F).mul_mem (hKF hx) (hKF hy)) ((Gal F).inv_mem (hKF hx)))
        ((Gal F).inv_mem (hKF hy)), ?_⟩
      rw [eps_mul a, eps_mul a, eps_mul a, mul_assoc (eps p x), mul_comm (eps p y), ← mul_assoc, mul_assoc,
        mul_comm (eps p y), eps_inv a, mul_one, mul_comm, eps_inv a]
    · intro l w
      obtain ⟨l', hl'⟩ := LinearMap.exists_extend l
      refine ContinuousOn.congr (f := fun x => l' ((r x).val *ᵥ (w : Fin n → Ql p)))
        (((LinearMap.continuous_on_pi l').comp
          (continuous_id.matrix_mulVec continuous_const)).comp_continuousOn (hr.2.mono hKF)) ?_
      intro x hx
      simp only
      rw [← rw_apply (hst := hP.st) hx, ← hl']
      rfl
  have M : IsMinimalCliffordPair (Gal K) (GaloisInfKerCyclotomic a p F) R := by
    intro U' t y Z hUo hHU hUK hy hyr hZn hZs hcnt
    obtain ⟨K', hK'f, hK'⟩ := g.2.2.1 U' hUo
    obtain ⟨d, x, hx, hxd⟩ := hP.cnt
    have hK'F : Gal K' ≤ Gal F := hK' ▸ hUK.trans hKF
    have hle' : F ≤ K' := ((g.1 F K').1).1 hK'F
    have hP' : StableSubspaceDatum F r K' (Z.map W.subtype) := by
      refine ⟨hK'f, hle', fun h hh he => hK' ▸ hHU ⟨hh, he⟩, ?_, ?_, d * t,
        fun ij => x (finProdFinEquiv.symm ij).1 * y (finProdFinEquiv.symm ij).2, ?_, ?_⟩
      · intro e
        apply hZn
        refine eq_bot_iff.2 fun z hz => ?_
        have := Submodule.mem_map_of_mem (f := W.subtype) hz
        rw [e] at this
        exact (Submodule.mem_bot _).2 (Subtype.ext ((Submodule.mem_bot _).1 this))
      · rintro h hh _ ⟨z, hz, rfl⟩
        have hhU : h ∈ U' := hK' ▸ hh
        refine ⟨R h z, hZs h hhU z hz, ?_⟩
        show ((R h z : W) : Fin n → Ql p) = (r h).val *ᵥ (z : Fin n → Ql p)
        rw [hR, rw_apply (hUK hhU)]
      · refine ⟨fun ij => (Gal F).mul_mem (hx.1 _) (hKF (hy _)), fun h hh => ?_⟩
        obtain ⟨i, hi, hiu⟩ := hx.2 h hh
        obtain ⟨j, hj, hju⟩ := hyr _ hi
        refine ⟨finProdFinEquiv (i, j), ?_, ?_⟩
        · simp only [Equiv.symm_apply_apply]; rw [hK', mul_inv_rev, mul_assoc]; exact hj
        · intro ij hij
          simp only at hij
          rw [hK', mul_inv_rev, mul_assoc] at hij
          have hi' : (x (finProdFinEquiv.symm ij).1)⁻¹ * h ∈ Gal K := by
            have := (Gal K).mul_mem (hy (finProdFinEquiv.symm ij).2) (hUK hij)
            rwa [← mul_assoc, mul_inv_cancel, one_mul] at this
          have e1 := hiu _ hi'
          rw [e1] at hij
          have e2 := hju _ hij
          apply finProdFinEquiv.symm.injective
          rw [Equiv.symm_apply_apply]
          exact Prod.ext e1 e2
      · rw [Submodule.finrank_map_subtype_eq]
        calc d * t * finrank (Ql p) Z = d * (t * finrank (Ql p) Z) := mul_assoc _ _ _
          _ ≤ d * finrank (Ql p) W := Nat.mul_le_mul_left _ hcnt
          _ ≤ n := hxd
    have := hm K' _ hP'
    rwa [Submodule.finrank_map_subtype_eq] at this
  intro Z hZW hZ
  rcases core C M (Z.comap W.subtype) (fun h hh z hz => by
      show ((R h z : W) : Fin n → Ql p) ∈ Z
      rw [hR, rw_apply (hP.hH h hh.1 hh.2)]
      exact hZ h hh.1 hh.2 _ hz) with h0 | h0
  · left
    refine eq_bot_iff.2 fun z hz => ?_
    have : (⟨z, hZW hz⟩ : W) ∈ Z.comap W.subtype := hz
    rw [h0, Submodule.mem_bot] at this
    exact (Submodule.mem_bot _).2 (congrArg Subtype.val this)
  · right
    refine le_antisymm hZW fun w hw => ?_
    have : (⟨w, hw⟩ : W) ∈ Z.comap W.subtype := h0 ▸ Submodule.mem_top
    exact this

end AbstractCliffordTheory
end RegularReciprocity
end
end
section
open scoped Matrix
noncomputable section
namespace RegularReciprocity
namespace AbstractCliffordTheory
open DworkFamily.St St Module

variable {p n m : ℕ} [Fact p.Prime]

theorem exists_subspace_coordinates (W : Submodule (Ql p) (Fin n → Ql p)) : ∃ (P : Matrix (Fin (finrank (Ql p) W)) (Fin n) (Ql p))
    (Q : Matrix (Fin n) (Fin (finrank (Ql p) W)) (Ql p)), (∀ y, P *ᵥ (Q *ᵥ y) = y) ∧ (∀ w ∈ W, Q *ᵥ (P *ᵥ w) = w) ∧
    ∀ y, Q *ᵥ y ∈ W := by
  obtain ⟨C, hC⟩ := W.exists_isCompl
  set b := Module.finBasis (Ql p) W
  refine ⟨LinearMap.toMatrix' (b.equivFun.toLinearMap ∘ₗ W.projectionOnto C hC),
    LinearMap.toMatrix' (W.subtype ∘ₗ b.equivFun.symm.toLinearMap), fun y => ?_, fun w hw => ?_, fun y => ?_⟩
  · simp only [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [Submodule.subtype_apply, Submodule.projectionOnto_apply_left hC, LinearEquiv.apply_symm_apply]
  · simp only [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [Submodule.projectionOnto_apply_of_mem_left hC hw]
    rfl
  · simp only [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
    exact Submodule.coe_mem _

section
variable {K : Fld} {r : Rep p n} {W : Submodule (Ql p) (Fin n → Ql p)}
  {P : Matrix (Fin m) (Fin n) (Ql p)} {Q : Matrix (Fin n) (Fin m) (Ql p)}

def RestrictedMatrix (P : Matrix (Fin m) (Fin n) (Ql p)) (Q : Matrix (Fin n) (Fin m) (Ql p)) (r : Rep p n) (g : AbsGaloisRat) :
    Matrix (Fin m) (Fin m) (Ql p) := P * (r g).val * Q

theorem am_vec (g : AbsGaloisRat) (y : Fin m → Ql p) : RestrictedMatrix P Q r g *ᵥ y = P *ᵥ ((r g).val *ᵥ (Q *ᵥ y)) := by
  simp [RestrictedMatrix, Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem am_mul (hr : IsRep K r) (hst : ∀ g ∈ Gal K, ∀ w ∈ W, (r g).val *ᵥ w ∈ W)
    (hQW : ∀ w ∈ W, Q *ᵥ (P *ᵥ w) = w) (hQ : ∀ y, Q *ᵥ y ∈ W) {g h : AbsGaloisRat} (hg : g ∈ Gal K) (hh : h ∈ Gal K) :
    RestrictedMatrix P Q r g * RestrictedMatrix P Q r h = RestrictedMatrix P Q r (g * h) := by
  refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, am_vec]
  rw [hQW _ (hst h hh _ (hQ y)), hr.1 g hg h hh, Units.val_mul, ← Matrix.mulVec_mulVec]

theorem am_one (hr : IsRep K r) (hPQ : ∀ y, P *ᵥ (Q *ᵥ y) = y) : RestrictedMatrix P Q r 1 = 1 := by
  refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
  simp only [Matrix.toLin'_apply, am_vec, rep_one hr, Units.val_one, Matrix.one_mulVec, hPQ]

open Classical in
def Sg (K : Fld) (P : Matrix (Fin m) (Fin n) (Ql p)) (Q : Matrix (Fin n) (Fin m) (Ql p)) (r : Rep p n)
    (hm : ∀ g ∈ Gal K, ∀ h ∈ Gal K, RestrictedMatrix P Q r g * RestrictedMatrix P Q r h = RestrictedMatrix P Q r (g * h)) (h1 : RestrictedMatrix P Q r 1 = 1) : Rep p m :=
  fun g => if hg : g ∈ Gal K then
    ⟨RestrictedMatrix P Q r g, RestrictedMatrix P Q r g⁻¹, by rw [hm g hg _ ((Gal K).inv_mem hg), mul_inv_cancel, h1],
      by rw [hm _ ((Gal K).inv_mem hg) g hg, inv_mul_cancel, h1]⟩ else 1

theorem sg_val_eq_restrictedMatrix {hm : ∀ g ∈ Gal K, ∀ h ∈ Gal K, RestrictedMatrix P Q r g * RestrictedMatrix P Q r h = RestrictedMatrix P Q r (g * h)} {h1 : RestrictedMatrix P Q r 1 = 1}
    {g : AbsGaloisRat} (hg : g ∈ Gal K) : (Sg K P Q r hm h1 g).val = RestrictedMatrix P Q r g := by
  simp [Sg, hg]

end

theorem exists_induced_coordinates {F K : Fld} {r : Rep p n} {W : Submodule (Ql p) (Fin n → Ql p)} {d : ℕ} {x : Fin d → AbsGaloisRat}
    {P : Matrix (Fin m) (Fin n) (Ql p)} {Q : Matrix (Fin n) (Fin m) (Ql p)}
    (hr : IsRep F r) (hI : Irr F r) (hKF : Gal K ≤ Gal F) (hst : ∀ g ∈ Gal K, ∀ w ∈ W, (r g).val *ᵥ w ∈ W)
    (hPQ : ∀ y, P *ᵥ (Q *ᵥ y) = y) (hQW : ∀ w ∈ W, Q *ᵥ (P *ᵥ w) = w) (hQ : ∀ y, Q *ᵥ y ∈ W) (hWn : W ≠ ⊥)
    (hx : Reps F K x) (hxd : d * m ≤ n) :
    ∃ e : (Fin n → Ql p) ≃ₗ[Ql p] Fin d → Fin m → Ql p, ∀ g ∈ Gal F, ∀ v i i', (x i)⁻¹ * g * x i' ∈ Gal K →
      e ((r g).val *ᵥ v) i = RestrictedMatrix P Q r ((x i)⁻¹ * g * x i') *ᵥ e v i' := by
  classical
  let Φ : (Fin d → Fin m → Ql p) →ₗ[Ql p] Fin n → Ql p :=
    ∑ i, Matrix.toLin' (r (x i)).val ∘ₗ Matrix.toLin' Q ∘ₗ LinearMap.proj i
  have hΦ : ∀ f, Φ f = ∑ i, (r (x i)).val *ᵥ (Q *ᵥ f i) := fun f => by simp [Φ]
  have hΦs : ∀ j z, Φ (Pi.single j z) = (r (x j)).val *ᵥ (Q *ᵥ z) := fun j z => by
    rw [hΦ, Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, Matrix.mulVec_zero,
      Matrix.mulVec_zero]) (by simp), Pi.single_eq_same]
  have key : ∀ g ∈ Gal F, ∀ i j y, (x j)⁻¹ * g * x i ∈ Gal K →
      (r g).val *ᵥ ((r (x i)).val *ᵥ (Q *ᵥ y)) = (r (x j)).val *ᵥ (Q *ᵥ (RestrictedMatrix P Q r ((x j)⁻¹ * g * x i) *ᵥ y)) := by
    intro g hg i j y hc
    rw [am_vec, hQW _ (hst _ hc _ (hQ y)), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Units.val_mul, ← Units.val_mul, ← hr.1 _ hg _ (hx.1 i), ← hr.1 _ (hx.1 j) _ (hKF hc)]
    rw [show x j * ((x j)⁻¹ * g * x i) = g * x i by group, Matrix.mulVec_mulVec]
  have hτ : ∀ g ∈ Gal F, ∀ i, ∃! i', (x i)⁻¹ * g * x i' ∈ Gal K := fun g hg i => by
    obtain ⟨i', hi', hu⟩ := hx.2 _ ((Gal F).mul_mem ((Gal F).inv_mem hg) (hx.1 i))
    refine ⟨i', ?_, fun j hj => hu j ?_⟩
    · have := (Gal K).inv_mem hi'; simpa [mul_assoc] using this
    · have := (Gal K).inv_mem hj; simpa [mul_assoc] using this
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    rcases hI (LinearMap.range Φ) (by
      rintro g hg _ ⟨f, rfl⟩
      rw [hΦ, Matrix.mulVec_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      obtain ⟨j, hj, -⟩ := hx.2 _ ((Gal F).mul_mem hg (hx.1 i))
      rw [key g hg i j _ (by simpa [mul_assoc] using hj), ← hΦs]
      exact LinearMap.mem_range_self _ _) with h0 | h0
    · exfalso
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWn
      obtain ⟨i, -, -⟩ := hx.2 1 (Gal F).one_mem
      have hm : Φ (Pi.single i (P *ᵥ w)) ∈ LinearMap.range Φ := LinearMap.mem_range_self _ _
      rw [h0, Submodule.mem_bot, hΦs, hQW w hw] at hm
      apply hw0
      have := congrArg (fun v => (r (x i))⁻¹.val *ᵥ v) hm
      simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this
    · exact h0
  have hdim : finrank (Ql p) (Fin d → Fin m → Ql p) = finrank (Ql p) (Fin n → Ql p) := by
    have h1 : finrank (Ql p) (Fin d → Fin m → Ql p) = d * m := by
      rw [Module.finrank_pi_fintype]; simp
    have h2 := LinearMap.finrank_range_le Φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h2
    rw [h1, Module.finrank_fin_fun]; simp at h2 ⊢; omega
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj
  let E := LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  refine ⟨E.symm, fun g hg v i i' hc => ?_⟩
  choose τ hτ1 hτ2 using hτ g hg
  have hτi : Function.Injective τ := fun i1 i2 e => by
    obtain ⟨_, _, hu⟩ := hx.2 _ ((Gal F).mul_mem hg (hx.1 (τ i1)))
    have a1 := hu i1 (by simpa [mul_assoc] using hτ1 i1)
    have a2 := hu i2 (by rw [e]; simpa [mul_assoc] using hτ1 i2)
    rw [a1, a2]
  let eτ := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτi)
  set f := E.symm v with hf
  have hv : Φ f = v := by rw [hf]; exact E.apply_symm_apply v
  let f' : Fin d → Fin m → Ql p := fun j => RestrictedMatrix P Q r ((x j)⁻¹ * g * x (τ j)) *ᵥ f (τ j)
  have hf' : Φ f' = (r g).val *ᵥ v := by
    rw [hΦ, ← hv, hΦ, Matrix.mulVec_sum]
    simp only [f']
    rw [← Equiv.sum_comp eτ (fun j => (r g).val *ᵥ ((r (x j)).val *ᵥ (Q *ᵥ f j)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (key g hg (τ j) j (f (τ j)) (hτ1 j)).symm
  have : E.symm ((r g).val *ᵥ v) = f' := by rw [← hf']; exact E.symm_apply_apply f'
  rw [this]
  simp only [f']
  rw [hτ2 i i' hc]

theorem isRepK {F K : Fld} {r : Rep p n} (hr : IsRep F r) (hKF : Gal K ≤ Gal F) : IsRep K r :=
  ⟨fun a ha b hb => hr.1 a (hKF ha) b (hKF hb), hr.2.mono hKF⟩

theorem exists_induced_of_irreducible_pair (F : Fld) (r : Rep p n) (hr : IsRep F r) (hI : Irr F r) (K : Fld) (W : Submodule (Ql p) (Fin n → Ql p))
    (hP : StableSubspaceDatum F r K W) (hKF : Gal K ≤ Gal F)
    (hW : ∀ Z ≤ W, (∀ h ∈ Gal F, eps p h = 1 → ∀ z ∈ Z, (r h).val *ᵥ z ∈ Z) → Z = ⊥ ∨ Z = W) :
    ∃ (m d : ℕ) (x : Fin d → AbsGaloisRat) (σ : Rep p m), 0 < m ∧ IsRep K σ ∧ IrrInf K σ ∧ IsInd F K x σ r := by
  obtain ⟨P, Q, hPQ, hQW, hQ⟩ := exists_subspace_coordinates W
  have hrK := isRepK hr hKF
  have hm : ∀ g ∈ Gal K, ∀ h ∈ Gal K, RestrictedMatrix P Q r g * RestrictedMatrix P Q r h = RestrictedMatrix P Q r (g * h) :=
    fun g hg h hh => am_mul hrK hP.st hQW hQ hg hh
  have h1 : RestrictedMatrix P Q r 1 = 1 := am_one hrK hPQ
  set σ := Sg K P Q r hm h1 with hσ
  have hQinj : ∀ y y', Q *ᵥ y = Q *ᵥ y' → y = y' := fun y y' e => by rw [← hPQ y, e, hPQ]
  obtain ⟨d, x, hx, hxd⟩ := hP.cnt
  refine ⟨_, d, x, σ, Nat.pos_of_ne_zero fun h => hP.ne (Submodule.finrank_eq_zero.1 h), ⟨fun a ha b hb => ?_, ?_⟩, ?_, ?_⟩
  · exact Units.ext (by rw [Units.val_mul, sg_val_eq_restrictedMatrix ha, sg_val_eq_restrictedMatrix hb, sg_val_eq_restrictedMatrix ((Gal K).mul_mem ha hb), hm a ha b hb])
  · refine ContinuousOn.congr (f := fun g => P * (r g).val * Q)
      (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn hrK.2) ?_
    intro g hg
    simp only
    rw [sg_val_eq_restrictedMatrix hg]; rfl
  · intro V' hV'
    rcases hW (V'.map (Matrix.toLin' Q)) (by rintro w ⟨y, _, rfl⟩; simpa using hQ y) (by
      rintro h hh he _ ⟨y, hy, rfl⟩
      have hhK := hP.hH h hh he
      refine ⟨(σ h).val *ᵥ y, hV' h hhK he y hy, ?_⟩
      simp only [Matrix.toLin'_apply]
      rw [sg_val_eq_restrictedMatrix hhK, am_vec, hQW _ (hP.st h hhK _ (hQ y))]) with h0 | h0
    · left
      refine eq_bot_iff.2 fun y hy => (Submodule.mem_bot _).2 (hQinj _ _ ?_)
      have := Submodule.mem_map_of_mem (f := Matrix.toLin' Q) hy
      rw [h0] at this
      rw [Matrix.mulVec_zero]; simpa using this
    · right
      refine eq_top_iff.2 fun y _ => ?_
      have : Q *ᵥ y ∈ V'.map (Matrix.toLin' Q) := by rw [h0]; exact hQ y
      obtain ⟨y', hy', e⟩ := this
      have e' : y' = y := hQinj _ _ (by simpa using e)
      exact e' ▸ hy'
  · obtain ⟨e, he⟩ := exists_induced_coordinates hr hI hKF hP.st hPQ hQW hQ hP.ne hx hxd
    refine ⟨hx, e, fun g hg v i i' hc => ?_⟩
    rw [he g hg v i i' hc, sg_val_eq_restrictedMatrix hc]

end AbstractCliffordTheory
end RegularReciprocity
end
end
section
noncomputable section
namespace RegularReciprocity
open DworkFamily.St St

theorem aCliff (g : GaloisCorrespondenceLaws) (a : FAb) (bn : ABn) : ACliff := by
  intro p _ n F r hF hn hr hI
  obtain ⟨K, W, hP, hm⟩ := AbstractCliffordTheory.exMin F r hF hn
  obtain ⟨m, d, x, σ, hm0, hσ, hσi, hind⟩ :=
    AbstractCliffordTheory.exists_induced_of_irreducible_pair F r hr hI K W hP (((g.1 F K).1).2 hP.le) (AbstractCliffordTheory.minIrr g a F r hr K W hP hm)
  exact ⟨K, m, d, x, σ, hP.fin, hP.le, hP.hH, hm0, hσ, hσi, hind⟩

end RegularReciprocity

end
end
section
open scoped NumberField Matrix Pointwise
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.CliffordConjugateSum
open St
variable {p n : ℕ} [Fact p.Prime]

theorem max_smul {P : Ideal Zb} (hP : P.IsMaximal) (t : AbsGaloisRat) : (t • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_equiv _

theorem nat_smul {P : Ideal Zb} {m : ℕ} (t : AbsGaloisRat) : (m : Zb) ∈ t • P ↔ (m : Zb) ∈ P := by
  have e : t • (m : Zb) = m := map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb t) m
  conv_lhs => rw [← e]
  exact Ideal.smul_mem_pointwise_smul_iff

theorem off_smul {B : Finset ℕ} {P : Ideal Zb} (t : AbsGaloisRat) : Off B (t • P) ↔ Off B P := by
  simp only [Off, nat_smul]

theorem exists_prime_mem {P : Ideal Zb} (hP : P.IsPrime) : ∀ m : ℕ, m ≠ 0 → (m : Zb) ∈ P →
    ∃ q ∈ m.primeFactors, (q : Zb) ∈ P := by
  intro m
  induction m using Nat.recOnMul with
  | zero => exact fun h => absurd rfl h
  | one => exact fun _ h => absurd ((Ideal.eq_top_iff_one P).2 (by simpa using h)) hP.ne_top
  | prime q hq => exact fun _ h => ⟨q, by simp [hq], h⟩
  | mul a b ha hb =>
    intro h0 h
    rw [Nat.primeFactors_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
    rcases hP.mem_or_mem (by simpa using h : (a : Zb) * b ∈ P) with h | h
    · obtain ⟨q, x, y⟩ := ha (left_ne_zero_of_mul h0) h
      exact ⟨q, Finset.mem_union_left _ x, y⟩
    · obtain ⟨q, x, y⟩ := hb (right_ne_zero_of_mul h0) h
      exact ⟨q, Finset.mem_union_right _ x, y⟩

theorem good_set {F : Fld} [NumberField F] {φ : RamanujanSelberg.G F n → ℂ} (h : HasSatakeAlmostEverywhere φ) : ∃ B : Finset ℕ, ∀ (P : Ideal Zb)
    (v : RamanujanSelberg.Pl F), P.IsMaximal → Off B P → v.asIdeal = P.under (𝓞 F) → (p : Zb) ∉ P ∧ ∃ a, RamanujanSelberg.Sat v φ a := by
  classical
  have hf : {v : RamanujanSelberg.Pl F | ¬ ∃ a, RamanujanSelberg.Sat v φ a}.Finite := h
  refine ⟨insert p (hf.toFinset.biUnion fun v => (Ideal.absNorm v.asIdeal).primeFactors), fun P v hP hB hv =>
    ⟨hB p (Finset.mem_insert_self _ _) Fact.out, ?_⟩⟩
  by_contra hn
  have h1 : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 F) ∈ P.under (𝓞 F) := hv ▸ Ideal.absNorm_mem _
  obtain ⟨q, x, y⟩ := exists_prime_mem hP.isPrime (Ideal.absNorm v.asIdeal)
    (fun h0 => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0))
    (by simpa [Ideal.mem_comap] using h1)
  exact hB q (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨v, hf.mem_toFinset.2 hn, x⟩))
    (Nat.prime_of_mem_primeFactors x) y

theorem att_of_attAll {F : Fld} [NumberField F] {ι : Ql p ≃+* ℂ} {φ : RamanujanSelberg.G F n → ℂ} {e : ℤ} {ρ : Rep p n}
    (h : AttachedWhereFormUnramified ι φ e ρ) (s : HasSatakeAlmostEverywhere φ) : AttachedAlmostEverywhere ι φ e ρ := by
  obtain ⟨B, hB⟩ := good_set (p := p) s
  exact ⟨B, fun P v a b c => let ⟨x, y, z⟩ := hB P v a b c; ⟨y, z, (h P v y a x c z).2⟩⟩

theorem exists_place_under_maximal (F : Fld) [NumberField F] {P : Ideal Zb} (hP : P.IsMaximal) :
    ∃ v : RamanujanSelberg.Pl F, v.asIdeal = P.under (𝓞 F) := by
  have : (P.under (𝓞 F)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  exact ⟨⟨P.under (𝓞 F), this.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField this (RingOfIntegers.not_isField F)⟩, rfl⟩

theorem attachedAtConjUnramified_good {F : Fld} [NumberField F] {ι : Ql p ≃+* ℂ} {φ : RamanujanSelberg.G F n → ℂ} {e : ℤ} {ρ : Rep p n}
    (h : AttachedAtConjUnramified ι φ e ρ) (s : HasSatakeAlmostEverywhere φ) : ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F), P.IsMaximal → Off B P →
      v.asIdeal = P.under (𝓞 F) → ∃ a, RamanujanSelberg.Sat v φ a ∧ UnrAt F P ρ ∧ MatchAt ι e ρ P v a := by
  obtain ⟨B, hB⟩ := good_set (p := p) s
  refine ⟨B, fun P v hP hO hv => ?_⟩
  obtain ⟨u, a, w⟩ := hB P v hP hO hv
  refine ⟨a, w, h P v a hP u hv w fun c _ v' hv' => ?_⟩
  exact (hB (c • P) v' (max_smul hP c) ((off_smul c).2 hO) hv').2

theorem existsAlmostEverywhere_of_existsConjUnramified (h : GaloisRepExistsConjUnramified) : GaloisRepExistsAlmostEverywhere := fun p _ F _ ι f e a b c => by
  obtain ⟨ρ, x, y, z⟩ := h p F ι f e a b c
  obtain ⟨B, hB⟩ := attachedAtConjUnramified_good z c
  refine ⟨ρ, x, y, ⟨B, fun P s t => ?_⟩, ⟨B, fun P v s t u => ?_⟩⟩
  · obtain ⟨v, hv⟩ := exists_place_under_maximal F s
    obtain ⟨a, -, u, -⟩ := hB P v s t hv
    exact u
  · obtain ⟨a, w, -, m⟩ := hB P v s t u
    exact ⟨a, w, m⟩

theorem l3_cc (h : GaloisRepresentationExists) : GaloisRepExistsConjUnramified := fun p _ F _ ι f e a b c =>
  let ⟨ρ, x, y, z⟩ := h p F ι f e a b c; ⟨ρ, x, y, fun P v s t u w r _ => z P v s t u w r⟩

theorem reciprocityAtAllUnramified_of_l4_l3 {k : Kind} (l4 : FontaineMazurIrreducible k) (l3 : GaloisRepresentationExists) (i : GaloisRepresentationIrreducible) : ReciprocityAtAllUnramified k :=
  ⟨l4, fun p _ F _ ι f e a b c => let ⟨ρ, x, y, z⟩ := l3 p F ι f e a b c
    ⟨ρ, x, i p F ι f e a b c ρ x y (att_of_attAll z c), z⟩⟩

theorem ccAe : CcAe := ⟨l3_cc, existsAlmostEverywhere_of_existsConjUnramified, fun _ l4 l3 i => reciprocityAtAllUnramified_of_l4_l3 l4 l3 i⟩

end RegularReciprocity.CliffordConjugateSum
end
end
section
open scoped NumberField Matrix
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.CliffordConjugateSum
open St World
variable {W : World}

theorem infI_singleton₂ {k : Fld} (π : W.C k) (j : Qb →+* ℂ) : isobaricInfinityType ({π} : W.I k) j = W.inf π j := by
  simp [isobaricInfinityType]

theorem redPure (L : W.Laws) : World.RedPure := by
  intro k l4 p n _ F _ ι μ ρ a b c d
  obtain ⟨φ, e, cf, wt, -⟩ := l4 p n F ι μ ρ a b c d
  obtain ⟨π, -, -, hi⟩ := L.down F n φ a b cf
  have nk : Nice F := ⟨inferInstance, a⟩
  have hinf : ∀ j : Qb →+* Ql p, W.inf π (ι.toRingHom.comp j) =
      (μ j).map fun m : ℤ => ((n : ℂ) - 1 - e) / 2 - m := fun j => hi _ _ (by
    have := wt j
    rwa [← RingHom.comp_assoc] at this)
  have alg : Alg ({π} : W.I F) ((n : ℤ) - 1 - e) := by
    intro J z hz
    rw [infI_singleton₂] at hz
    have hJ : J = ι.toRingHom.comp (ι.symm.toRingHom.comp J) := by ext x; simp
    rw [hJ, hinf] at hz
    obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨m, by push_cast; ring⟩
  obtain ⟨-, hbar⟩ := L.ram F nk π _ alg
  refine ⟨(n : ℤ) - 1 - e, fun j j' h => ?_⟩
  have e1 : W.inf π (ι.toRingHom.comp j') = W.inf π (conjugateEmbedding₂ (ι.toRingHom.comp j)) :=
    ((L.bas F nk π).2.2.2.2 _).2 _ fun x hx => by
      have := h ⟨x, hx⟩
      simp only [conjugateEmbedding₂, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at this ⊢
      rw [this]; rfl
  rw [hbar, hinf, hinf, Multiset.map_map] at e1
  have ginj : Function.Injective fun m : ℤ => ((n : ℂ) - 1 - e) / 2 - m := by
    intro x y hxy
    have : (x : ℂ) = y := by simpa using hxy
    exact_mod_cast this
  refine Multiset.map_injective ginj ?_
  rw [e1, Multiset.map_map]
  refine Multiset.map_congr rfl fun m _ => ?_
  simp only [Function.comp_apply]
  push_cast; ring

end RegularReciprocity.CliffordConjugateSum
end
end
section
open scoped NumberField Matrix Polynomial
open NumberField DworkFamily.St Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.CliffordConjugateSum
open St World
variable {W : World}

theorem satI_singleton {k : Fld} (π : W.C k) (P : Ideal Zb) : satI ({π} : W.I k) P = W.sat π P := by
  simp [satI]
theorem sphI_singleton_iff₂ {k : Fld} (π : W.C k) (P : Ideal Zb) : isobaricSpherical ({π} : W.I k) P ↔ W.sph π P := by
  simp [isobaricSpherical]
theorem rank_single {k : Fld} (π : W.C k) : rank ({π} : W.I k) = W.rk π := by
  simp [rank]
theorem q_eq_qN_of_asIdeal_eq_under {F : Fld} [NumberField F] {P : Ideal Zb} {v : RamanujanSelberg.Pl F} (h : v.asIdeal = P.under (𝓞 F)) :
    RamanujanSelberg.q v = (qN F P : ℝ) := by
  simp only [RamanujanSelberg.q, qN, ← h, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem model (L : W.Laws) {p : ℕ} [Fact p.Prime] (F : Fld) [NumberField F] (hF : IsTotallyRealOrCM F) (ι : Ql p ≃+* ℂ)
    (f : RamanujanSelberg.Form F) (e : ℤ) (hr : UnitaryTraceFormula.RegAlgTw f e) : ∃ π : W.C F, W.rk π = f.n ∧
    (∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F) a, P.IsMaximal → v.asIdeal = P.under (𝓞 F) → RamanujanSelberg.Sat v f.φ a →
      W.sph π P ∧ W.sat π P = a) ∧
    Alg {π} ((f.n : ℤ) - 1 - e) ∧ Reg {π} ∧ ∀ ρ : Rep p f.n, AttachedAlmostEverywhere ι f.φ e ρ → FrobeniusSatakeMatch ι {π} ((f.n : ℤ) - 1 - e) ρ := by
  obtain ⟨π, hrk, hsa, hin⟩ := L.down F f.n f.φ hF f.pos f.cusp
  refine ⟨π, hrk, hsa, fun j z hz => ?_, fun j => ?_, fun ρ => ?_⟩
  · rw [infI_singleton₂] at hz
    obtain ⟨l, hl, -, hm⟩ := hr (j.comp (algebraMap F Qb))
    rw [hin j l hl] at hz
    obtain ⟨m, hm⟩ := hm z hz
    exact ⟨-m, by push_cast; linear_combination hm⟩
  · rw [infI_singleton₂]
    obtain ⟨l, hl, hnd, -⟩ := hr (j.comp (algebraMap F Qb))
    rw [hin j l hl]
    exact hnd
  · rintro ⟨B1, hB1⟩
    refine ⟨B1, fun P hP hO f' hf => ?_⟩
    obtain ⟨v, hv⟩ := exists_place_under_maximal F hP
    obtain ⟨a, ha, hm⟩ := hB1 P v hP hO hv
    rw [hm f' hf, satI_singleton, (hsa P v a hP hv ha).2]
    simp only [heckePoly, q_eq_qN_of_asIdeal_eq_under hv]

theorem unrAE_of_iso {p n : ℕ} [Fact p.Prime] {F : Fld} {ρ ρ0 : Rep p n} (h : Iso F ρ ρ0) (u : IsUnramifiedAlmostEverywhere F ρ0) :
    IsUnramifiedAlmostEverywhere F ρ := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨Bd, hB⟩ := u
  refine ⟨Bd, fun P hP hO g hg => ?_⟩
  have h1 := hX g (Subgroup.mem_inf.1 hg).2
  rw [hB P hP hO g hg] at h1
  calc ρ g = X⁻¹ * (X * ρ g * X⁻¹) * X := by group
    _ = 1 := by rw [← h1]; group

theorem redCris (B : Basic) (L : W.Laws) (K : W.Calc) (S : W.Skel) (Q : W.QuadBC) : W.RedCris := by
  intro l3 geo p _ F _ ι f e hF hr hs hp ρ hrep hss hatt P hP hpP j hj
  obtain ⟨ρ0, r0, s0, u0, a0⟩ := l3 p F ι f e hF hr hs
  have hunr : IsUnramifiedAlmostEverywhere F ρ := unrAE_of_iso (S.uniq.1 p f.n F ι f.φ e ρ ρ0 f.cusp hrep r0 hss s0 hatt a0) u0
  obtain ⟨π, hrk, hsa, alg, reg, hmtf⟩ := model L F hF ι f e hr
  have hmt := hmtf ρ hatt
  have hsph : ∀ P', P'.IsMaximal → (p : Zb) ∈ P' → W.sph π P' := fun P' hP' hp' => by
    obtain ⟨v, hv⟩ := exists_place_under_maximal F hP'
    obtain ⟨a, ha⟩ := hp v (by rw [hv, Ideal.mem_comap, map_natCast]; exact hp')
    exact (hsa P' v a hP' hv ha).1
  have nF : Nice F := ⟨inferInstance, hF⟩
  obtain ⟨E, π', hE, -, hcm, hbc⟩ := Q F nF π _ p F alg Fact.out inferInstance
  obtain ⟨_, hcm'⟩ := hcm
  have nK : Nice (F ⊔ E) := ⟨inferInstance, Or.inr hcm'⟩
  have hle : F ≤ F ⊔ E := le_sup_left
  have fdK : IsFiniteOverRat (F ⊔ E) := inferInstance
  have hres := (B.ops p f.n F ρ inferInstance hrep).2.2.2.2.2 (F ⊔ E) fdK hle
  have hrepK := hres.1
  have hunrK := hres.2.2.2.1 hunr
  have hssK := (B.bn p f.n F ρ inferInstance hrep).2.2.1 (F ⊔ E) fdK hle hss
  have hmt' : FrobeniusSatakeMatch ι {π'} _ ρ := (((K.m F nF p ι f.n {π} _ ρ hrep hunr).2 hmt).2.2.2.1 (F ⊔ E) {π'} nK hle).1 hbc
  have hrk' : W.rk π' = f.n := by
    have := ((K.m (F ⊔ E) nK p ι f.n {π'} _ ρ hrepK hunrK).2 hmt').1
    rwa [rank_single] at this
  have alg' : Alg {π'} ((f.n : ℤ) - 1 - e) := fun J z hz =>
    alg J z (by rwa [L.baseChangeInput F (F ⊔ E) nF nK hle {π} {π'} hbc J] at hz)
  have reg' : Reg {π'} := fun J => by rw [L.baseChangeInput F (F ⊔ E) nF nK hle {π} {π'} hbc J]; exact reg J
  have sph' : ∀ P', P'.IsMaximal → (p : Zb) ∈ P' → W.sph π' P' := fun P' hP' hp' => by
    have := (L.bcx F (F ⊔ E) nF nK hle {π} {π'} hbc P' hP' ((sphI_singleton_iff₂ π P').2 (hsph P' hP' hp'))).1
    exact (sphI_singleton_iff₂ π' P').1 this
  obtain ⟨μ, -, hc⟩ := geo p (F ⊔ E) ι π' _ f.n ρ ⟨inferInstance, hcm'⟩ hrk' alg' reg' (fun _ => sph') hrepK hssK hunrK hmt'
  have h1 := hc trivial P hP hpP j hj
  have hloc : localGaloisSubgroup j (F ⊔ E) P = localGaloisSubgroup j F P := by
    unfold localGaloisSubgroup
    congr 1
    rw [(B.gal.1 F E).2.1]
    apply le_antisymm
    · exact inf_le_inf_left _ inf_le_left
    · exact le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans (hE.2.2 P hP hpP)))
  rwa [hloc] at h1

end RegularReciprocity.CliffordConjugateSum
end
end
section
open scoped NumberField Matrix Polynomial
open NumberField DworkFamily.St Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.CliffordConjugateSum
open St World
variable {W : World}

def formOf (L : W.Laws) {k : Fld} [NumberField k] (hk : IsTotallyRealOrCM k) (π : W.C k) : RamanujanSelberg.Form k :=
  ⟨W.rk π, (L.bas k ⟨inferInstance, hk⟩ π).1, Classical.choose (L.up k (W.rk π) π hk rfl),
    (Classical.choose_spec (L.up k (W.rk π) π hk rfl)).1⟩

theorem formOf_sat (L : W.Laws) {k : Fld} [NumberField k] (hk : IsTotallyRealOrCM k) (π : W.C k) (P : Ideal Zb) (v : RamanujanSelberg.Pl k)
    (hP : P.IsMaximal) (hv : v.asIdeal = P.under (𝓞 k)) (hs : W.sph π P) :
    RamanujanSelberg.Sat v (formOf L hk π).φ (W.sat π P) :=
  (Classical.choose_spec (L.up k (W.rk π) π hk rfl)).2.1 P v hP hv hs

def isobaricSumOf (L : W.Laws) {k : Fld} [NumberField k] (hk : IsTotallyRealOrCM k) (A : W.I k) : RamanujanSelberg.RealIsobaricSum k :=
  ⟨A.toList.length, fun i => formOf L hk (A.toList.get i), fun _ => 0⟩

theorem sum_toList {α M : Type} [AddCommMonoid M] (g : α → M) (A : Multiset α) :
    ∑ i : Fin A.toList.length, g (A.toList.get i) = (A.map g).sum := by
  have key : ∀ l : List α, ∑ i : Fin l.length, g (l.get i) = (l.map g).sum := by
    intro l
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_get <;> simp
  rw [key]
  conv_rhs => rw [← Multiset.coe_toList A]
  rw [Multiset.map_coe, Multiset.sum_coe]

theorem rank_isobaricSumOf (L : W.Laws) {k : Fld} [NumberField k] (hk : IsTotallyRealOrCM k) (A : W.I k) :
    (isobaricSumOf L hk A).rank = rank A := by
  simp only [RamanujanSelberg.RealIsobaricSum.rank, isobaricSumOf, formOf, rank]
  exact sum_toList W.rk A

theorem isobaricSumOf_sat (L : W.Laws) {k : Fld} [NumberField k] (hk : IsTotallyRealOrCM k) (A : W.I k) (P : Ideal Zb) (v : RamanujanSelberg.Pl k)
    (hP : P.IsMaximal) (hv : v.asIdeal = P.under (𝓞 k)) (hs : isobaricSpherical A P) :
    (isobaricSumOf L hk A).HasIsobaricSatakeParameters v (satI A P) := by
  refine ⟨fun i => W.sat (A.toList.get i) P, fun i => formOf_sat L hk _ P v hP hv
    (hs _ (Multiset.mem_toList.1 (List.get_mem _ _))), ?_⟩
  simp only [isobaricSumOf, neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id']
  change satI A P = ∑ i : Fin A.toList.length, W.sat (A.toList.get i) P
  rw [sum_toList (fun π => W.sat π P) A]
  simp [satI, Multiset.bind, Multiset.join]

theorem exists_over {k : Fld} [NumberField k] (v : RamanujanSelberg.Pl k) : ∃ P : Ideal Zb, P.IsMaximal ∧ v.asIdeal = P.under (𝓞 k) := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨P, hP, hPv⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) v.asIdeal (by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have : x = 0 := (FaithfulSMul.algebraMap_injective (𝓞 k) Zb) (by simpa using hx)
    simp [this])
  exact ⟨P, hP, hPv.symm⟩

end RegularReciprocity.CliffordConjugateSum
end
end
section
open scoped NumberField Matrix Polynomial
open NumberField DworkFamily.St Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.CliffordConjugateSum
open St World
variable {W : World}

theorem res_div (B : Basic) {F L' : Fld} [NumberField F] [NumberField L'] {P : Ideal Zb} (hP : P.IsMaximal) {f : ℕ}
    (hq : qN L' P = qN F P ^ f) : f = resDeg L' P / resDeg F P := by
  obtain ⟨h1, h2, h3, -⟩ := (B.frob F inferInstance).1 P hP
  obtain ⟨-, h2', -⟩ := (B.frob L' inferInstance).1 P hP
  rw [h2', h2, ← pow_mul] at hq
  have := Nat.pow_right_injective (h1 : 2 ≤ qN ⊥ P) hq
  rw [this, Nat.mul_div_cancel_left _ h3]

theorem isPotentiallySpherical_of (B : Basic) (L : W.Laws) (K : W.Calc) {p n : ℕ} [Fact p.Prime] {F : Fld} [NumberField F]
    (hF : IsTotallyRealOrCM F) (ι : Ql p ≃+* ℂ) (π : W.C F) (w : ℤ) (ρ : Rep p n) (hrep : IsRep F ρ) (hunr : IsUnramifiedAlmostEverywhere F ρ)
    (hmt : FrobeniusSatakeMatch ι {π} w ρ) (φ : RamanujanSelberg.G F n → ℂ)
    (hφ : ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F), P.IsMaximal → v.asIdeal = P.under (𝓞 F) → W.sph π P → RamanujanSelberg.Sat v φ (W.sat π P))
    (L' : Fld) [NumberField L'] (A : W.I L') (hL : IsCMField L') (hle : F ≤ L') (hbc : IsBC {π} A)
    (hsp : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → isobaricSpherical A P) : IsPotentiallySpherical p φ := by
  have nF : Nice F := ⟨inferInstance, hF⟩
  have nL : Nice L' := ⟨inferInstance, Or.inr hL⟩
  have hres := (B.ops p n F ρ inferInstance hrep).2.2.2.2.2 L' inferInstance hle
  have hmt' : FrobeniusSatakeMatch ι A w ρ := (((K.m F nF p ι n {π} w ρ hrep hunr).2 hmt).2.2.2.1 L' A nL hle).1 hbc
  have hrk : rank A = n := ((K.m L' nL p ι n A w ρ hres.1 (hres.2.2.2.1 hunr)).2 hmt').1
  refine ⟨L', inferInstance, isobaricSumOf L (Or.inr hL) A, hL, hle, fun _ => rfl, (rank_isobaricSumOf L (Or.inr hL) A).trans hrk, ?_, ?_⟩
  · obtain ⟨B0, hB0⟩ := (L.bas F nF π).2.1
    refine ⟨B0, fun P v v' f hP hO hv hv' hq => ?_⟩
    have sp := hB0 P hP hO
    refine ⟨W.sat π P, hφ P v hP hv sp, ?_⟩
    have hx := L.bcx F L' nF nL hle {π} A hbc P hP ((sphI_singleton_iff₂ π P).2 sp)
    rw [res_div B hP hq, ← satI_singleton π P, ← hx.2]
    exact isobaricSumOf_sat L (Or.inr hL) A P v' hP hv' hx.1
  · intro v hv
    obtain ⟨P, hP, hPv⟩ := exists_over v
    have hpP : (p : Zb) ∈ P := by
      rw [hPv, Ideal.mem_comap, map_natCast] at hv
      exact hv
    exact ⟨_, isobaricSumOf_sat L (Or.inr hL) A P v hP hPv (hsp P hP hpP)⟩

theorem exists_form_weight_matching (L : W.Laws) {p n : ℕ} [Fact p.Prime] {F : Fld} [NumberField F] (hF : IsTotallyRealOrCM F) (ι : Ql p ≃+* ℂ)
    (μ : HTw p) (ρ : Rep p n) (π : W.C F) (w : ℤ) (hrk : W.rk π = n) (hmt : FrobeniusSatakeMatch ι {π} w ρ) (hwt : WtI ι {π} w μ) :
    ∃ φ : RamanujanSelberg.G F n → ℂ, RamanujanSelberg.IsCuspForm φ ∧ Wt ι φ ((n : ℤ) - 1 - w) μ ∧ AttachedAlmostEverywhere ι φ ((n : ℤ) - 1 - w) ρ ∧
      ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F), P.IsMaximal → v.asIdeal = P.under (𝓞 F) → W.sph π P →
        RamanujanSelberg.Sat v φ (W.sat π P) := by
  have nF : Nice F := ⟨inferInstance, hF⟩
  obtain ⟨φ, hc, hs, hi⟩ := L.up F n π hF hrk
  have hw : (n : ℤ) - 1 - ((n : ℤ) - 1 - w) = w := by ring
  refine ⟨φ, hc, fun j => ?_, ?_, hs⟩
  · have h1 := hi (ι.toRingHom.comp j)
    have h2 := hwt j
    rw [infI_singleton₂] at h2
    rw [h2, RingHom.comp_assoc] at h1
    convert h1 using 2
    push_cast
    ring
  · obtain ⟨B1, hB1⟩ := hmt
    obtain ⟨B2, hB2⟩ := (L.bas F nF π).2.1
    refine ⟨B1 ∪ B2, fun P v hP hO hv => ⟨W.sat π P, hs P v hP hv (hB2 P hP fun q hq => hO q (Finset.mem_union_right _ hq)),
      fun f hf => ?_⟩⟩
    rw [hB1 P hP (fun q hq => hO q (Finset.mem_union_left _ hq)) f hf, satI_singleton]
    simp only [heckePoly, q_eq_qN_of_asIdeal_eq_under hv, hw]

end RegularReciprocity.CliffordConjugateSum
end
end
section
open scoped NumberField Matrix Polynomial
open NumberField DworkFamily.St Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.CliffordConjugateSum
open St World
variable {W : World}

theorem alg_of_wtI {k : Fld} (π : W.C k) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (w : ℤ) (μ : HTw p)
    (h : WtI ι {π} w μ) : Alg {π} w := by
  intro J z hz
  have hJ : J = ι.toRingHom.comp (ι.symm.toRingHom.comp J) := by ext x; simp
  rw [hJ, h] at hz
  obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hz
  exact ⟨m, rfl⟩

theorem chain_le {F L : Fld} (h : GalChain F L) : F ≤ L := by
  induction h with
  | refl => exact le_rfl
  | tail _ h2 ih => exact ih.trans h2.1

theorem caseOne (lch : W.HeckeCharBecomesSpherical) {p : ℕ} [Fact p.Prime] {F : Fld} (nF : Nice F) (π : W.C F) (hrk : W.rk π = 1) :
    ∃ (L' : Fld) (_ : NumberField L') (A : W.I L'), IsCMField L' ∧ F ≤ L' ∧ IsBC {π} A ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → isobaricSpherical A P := by
  obtain ⟨L', χ', ⟨_, hcm⟩, hle, hbc, hsp⟩ := lch F nF π p hrk Fact.out
  exact ⟨L', inferInstance, {χ'}, hcm, hle, hbc, fun P hP hpP => (sphI_singleton_iff₂ χ' P).2 (hsp P hP hpP)⟩

theorem caseIrrInf (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (pa : W.PotentialAutomorphyAll .pcr) {p n : ℕ} [Fact p.Prime]
    {F : Fld} [NumberField F] (hF : IsTotallyRealOrCM F) (ι : Ql p ≃+* ℂ) (μ : HTw p) (ρ : Rep p n) (hn : 2 ≤ n)
    (hrg : RegGeom .pcr F μ ρ) (hii : IrrInf F ρ) (π : W.C F) (w : ℤ) (hmt : FrobeniusSatakeMatch ι {π} w ρ) (hwt : WtI ι {π} w μ) :
    ∃ (L' : Fld) (_ : NumberField L') (A : W.I L'), IsCMField L' ∧ F ≤ L' ∧ IsBC {π} A ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → isobaricSpherical A P := by
  have nF : Nice F := ⟨inferInstance, hF⟩
  obtain ⟨hCnc, hCroots, hCker, -⟩ := B.ab.2 p
  obtain ⟨_, hCcm⟩ := id hCnc
  have fdF' : IsFiniteOverRat (F ⊔ cyc (2 * p)) := (B.gal.1 F (cyc (2 * p))).2.2.1 inferInstance inferInstance
  have hgal : Gal (F ⊔ cyc (2 * p)) = Gal F ⊓ Gal (cyc (2 * p)) := (B.gal.1 F (cyc (2 * p))).2.1
  have cmF := B.cm.2.2.2.2 F inferInstance
  have cmC := B.cm.2.2.2.2 (cyc (2 * p)) inferInstance
  have cmF' := B.cm.2.2.2.2 (F ⊔ cyc (2 * p)) fdF'
  have nC := cmC.2.2.1.1 hCnc
  have niceF' : Nice (F ⊔ cyc (2 * p)) := cmF'.1.2 fun c c' hc hc' => by
    rw [hgal]
    exact Subgroup.mem_inf.2 ⟨cmF.1.1 nF c c' hc hc', cmC.1.1 nC.1 c c' hc hc'⟩
  have ncF' : IsCMNumberField₂ (F ⊔ cyc (2 * p)) := cmF'.2.2.1.2 ⟨niceF', fun c hc h => nC.2 c hc (by
    rw [hgal] at h
    exact (Subgroup.mem_inf.1 h).2)⟩
  obtain ⟨_, hF'cm⟩ := id ncF'
  have hle : F ≤ F ⊔ cyc (2 * p) := le_sup_left
  have g0 : Geo .pcr F μ ρ := ⟨hrg.rep, hrg.unr, hrg.loc, fun j => (hrg.reg j).2⟩
  have g1 := H.res p n .pcr F (F ⊔ cyc (2 * p)) μ ρ fdF' hle g0
  have rg' : RegGeom .pcr (F ⊔ cyc (2 * p)) μ ρ := ⟨g1.rep, g1.unr, g1.loc, hrg.reg⟩
  have ii' : IrrInf (F ⊔ cyc (2 * p)) ρ := fun V hV => hii V fun g hg he v hv =>
    hV g (by rw [hgal]; exact Subgroup.mem_inf.2 ⟨hg, hCker g he⟩) he v hv
  have stab : Stable (Gal (F ⊔ cyc (2 * p))) (F ⊔ cyc (2 * p)) := fun s hs x hx => by
    simp only [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff] at hs
    rw [hs x hx]
    exact hx
  obtain ⟨L', ncL', hch, -, π', w', hmt', hwt', hsph'⟩ := pa p n (F ⊔ cyc (2 * p)) ι μ ρ (F ⊔ cyc (2 * p)) ncF'
    (fun z hz => (le_sup_right : cyc (2 * p) ≤ F ⊔ cyc (2 * p)) (hCroots z hz)) hn rg' ii' trivial fdF' le_rfl stab
  obtain ⟨_, hL'cm⟩ := id ncL'
  have hleL : F ≤ L' := hle.trans (chain_le hch)
  have nL : Nice L' := ⟨inferInstance, Or.inr hL'cm⟩
  obtain ⟨A', hbc⟩ := L.bc F L' nF nL hleL {π}
  have hres := (B.ops p n F ρ inferInstance hrg.rep).2.2.2.2.2 L' inferInstance hleL
  have hmtA : FrobeniusSatakeMatch ι A' w ρ := (((K.m F nF p ι n {π} w ρ hrg.rep hrg.unr).2 hmt).2.2.2.1 L' A' nL hleL).1 hbc
  have cmL := (K.m L' nL p ι n A' w ρ hres.1 (hres.2.2.2.1 hrg.unr)).2 hmtA
  have un := cmL.2.2.1 {π'} w' hmt'
  have algA : Alg A' w := fun J z hz =>
    alg_of_wtI π ι w μ hwt J z (by rwa [L.baseChangeInput F L' nF nL hleL {π} A' hbc J] at hz)
  have tA := (((K.a L' nL).1 A').2.2.2.2.2.1 w algA).1
  have tπ := (((K.a L' nL).1 {π'}).2.2.2.2.2.1 w' (alg_of_wtI π' ι w' μ hwt')).1
  have hw : w = w' := un.2 (by omega) tA tπ
  have hA : A' = {π'} := un.1 hw
  exact ⟨L', inferInstance, {π'}, hL'cm, hleL, hA ▸ hbc, fun P hP hpP => (sphI_singleton_iff₂ π' P).2 (hsph' rfl P hP hpP)⟩

end RegularReciprocity.CliffordConjugateSum
end
end
section
open scoped NumberField Matrix Polynomial
open NumberField DworkFamily.St Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.CliffordConjugateSum
open St World

theorem eps_comm (B : Basic) {p : ℕ} [Fact p.Prime] (g x : AbsGaloisRat) : eps p (g⁻¹ * x⁻¹ * g * x) = 1 := by
  have h := (B.ab.2 p).2.2.2.1
  have hm : ∀ a b : AbsGaloisRat, eps p (a * b) = eps p a * eps p b := fun a b => (h a b).1
  have e1 : eps p 1 = 1 := by
    have h1 := hm 1 1
    rw [one_mul] at h1
    have h0 := (h 1 1).2
    exact (mul_left_cancel₀ h0 (by rw [mul_one]; exact h1)).symm
  have hi : ∀ a : AbsGaloisRat, eps p a⁻¹ * eps p a = 1 := fun a => by rw [← hm, inv_mul_cancel, e1]
  rw [hm, hm, hm]
  calc eps p g⁻¹ * eps p x⁻¹ * eps p g * eps p x = (eps p g⁻¹ * eps p g) * (eps p x⁻¹ * eps p x) := by ring
    _ = 1 := by rw [hi, hi, one_mul]

theorem normal_of (B : Basic) {p : ℕ} [Fact p.Prime] {F K : Fld} (hK : ∀ g ∈ Gal F, eps p g = 1 → g ∈ Gal K)
    (hKF : Gal K ≤ Gal F) {x g : AbsGaloisRat} (hx : x ∈ Gal F) (hg : g ∈ Gal K) : x⁻¹ * g * x ∈ Gal K := by
  have c : g⁻¹ * x⁻¹ * g * x ∈ Gal K :=
    hK _ (mul_mem (mul_mem (mul_mem (inv_mem (hKF hg)) (inv_mem hx)) (hKF hg)) hx) (eps_comm B g x)
  have e : x⁻¹ * g * x = g * (g⁻¹ * x⁻¹ * g * x) := by group
  rw [e]
  exact mul_mem hg c

theorem iso_conjugateRep_self {p m : ℕ} [Fact p.Prime] {K : Fld} {σ : Rep p m} (hrep : IsRep K σ) {x : AbsGaloisRat} (hx : x ∈ Gal K) :
    Iso K (conjugateRep x σ) σ := by
  refine ⟨σ x, fun g hg => ?_⟩
  have hc : x⁻¹ * g * x ∈ Gal K := mul_mem (mul_mem (inv_mem hx) hg) hx
  have h1 := hrep.1 x hx _ hc
  have h2 := hrep.1 g hg x hx
  have e : x * (x⁻¹ * g * x) = g * x := by group
  rw [e, h2] at h1
  simp only [conjugateRep]
  rw [← h1]
  group

theorem cliffGeo' (B : Basic) (H : Hodge) (hp : GeometricSummands .pcr) {p n : ℕ} [Fact p.Prime] {F : Fld} [NumberField F]
    (hF : IsTotallyRealOrCM F) (μ : HTw p) (ρ : Rep p n) (hn : 0 < n) (hrg : RegGeom .pcr F μ ρ) (hirr : Irr F ρ) :
    ∃ (K : Fld) (_ : NumberField K) (m d : ℕ) (x : Fin d → AbsGaloisRat) (σ : Rep p m) (ν : HTw p), F ≤ K ∧ IsTotallyRealOrCM K ∧ 0 < m ∧
      RegGeom .pcr K ν σ ∧ IrrInf K σ ∧ IsInd F K x σ ρ ∧ ∀ i, ∀ g ∈ Gal K, (x i)⁻¹ * g * x i ∈ Gal K := by
  obtain ⟨K, m, d, x, σ, fdK, hFK, hker, hm, hrepσ, hiiσ, hind⟩ := B.cliff p n F ρ inferInstance hn hrg.rep hirr
  have nfK : NumberField K := @NumberField.mk K _ _ fdK
  have hKF : Gal K ≤ Gal F := ((B.gal.1 F K).1).2 hFK
  have hnorm : ∀ i, ∀ g ∈ Gal K, (x i)⁻¹ * g * x i ∈ Gal K := fun i g hg =>
    normal_of B hker hKF (hind.1.1 i) hg
  have cmF := B.cm.2.2.2.2 F inferInstance
  have cmK := B.cm.2.2.2.2 K fdK
  have nF : Nice F := ⟨inferInstance, hF⟩
  have nK : Nice K := cmK.1.2 fun c c' hc hc' => hker _ (cmF.1.1 nF c c' hc hc') (by
    rw [((B.ab.2 p).2.2.2.1 c c').1, B.cm.2.2.2.1 p c hc, B.cm.2.2.2.1 p c' hc']
    norm_num)
  obtain ⟨_, hKc⟩ := nK
  have hsum := ((B.ind p m F K (Fin d) x σ fdK hFK hrepσ).2 n ρ hrg.rep hind).2.2.1 (Gal K)
    fun i g hg => ⟨hKF hg, hnorm i g hg⟩
  have g0 : Geo .pcr F μ ρ := ⟨hrg.rep, hrg.unr, hrg.loc, fun j => (hrg.reg j).2⟩
  have gK := H.res p n .pcr F K μ ρ fdK hFK g0
  obtain ⟨ν, hν⟩ := hp p n K (Fin d) (fun _ => m) μ ρ (fun i => conjugateRep (x i) σ) fdK hsum gK
  have gS := H.sum p n .pcr K (Fin d) (fun _ => m) ν ρ _ fdK hsum hν
  have hμ := (H.uniq p n .pcr .pcr K μ _ ρ fdK gK gS).1
  obtain ⟨i0, hi0, -⟩ := hind.1.2 1 (one_mem _)
  have hx0 : x i0 ∈ Gal K := by simpa using inv_mem hi0
  have gσ := H.iso p m .pcr K (ν i0) (conjugateRep (x i0) σ) σ fdK (iso_conjugateRep_self hrepσ hx0) (hν i0)
  refine ⟨K, nfK, m, d, x, σ, ν i0, hFK, hKc, hm, ⟨gσ.rep, gσ.unr, gσ.loc, fun j => ⟨?_, gσ.card j⟩⟩, hiiσ, hind, hnorm⟩
  have h1 := (hrg.reg j).1
  rw [congrFun hμ j] at h1
  exact Multiset.nodup_of_le (Finset.single_le_sum (f := fun i => ν i j) (fun i _ => Multiset.zero_le _)
    (Finset.mem_univ i0)) h1

end RegularReciprocity.CliffordConjugateSum
end
end
