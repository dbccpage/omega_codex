import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.BruhatDecomposition
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.OperatorProducts
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.DiagonalPermutation
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.UltrametricPerturbation
section

open IsDedekindDomain NumberField
open NormFunctor (GQ IwahoriPowerSubgroupPi IwahoriPowerSubgroup piQ)
open TameTaylorWilesSystems (Gv diagonalPowerOnSet)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace LocalGroupInclusion
section
variable {F : Type} [Field F] [NumberField F] {m : ℕ}

def transportAlongPlaceEq {v v' : HeightOneSpectrum (𝓞 F)} (h : v = v') : Gv v m ≃* Gv v' m := h ▸ MulEquiv.refl _

theorem transportAlongPlaceEq_mem_iff {v v' : HeightOneSpectrum (𝓞 F)} (h : v = v') (M : ℕ) (x : Gv v m) :
    transportAlongPlaceEq h x ∈ IwahoriPowerSubgroup v' m M ↔ x ∈ IwahoriPowerSubgroup v m M := by
  subst h; rfl

theorem trv_symm_mem_iwahoriPowerSubgroup_iff {v v' : HeightOneSpectrum (𝓞 F)} (h : v = v') (M : ℕ) (x : Gv v' m) :
    (transportAlongPlaceEq h).symm x ∈ IwahoriPowerSubgroup v m M ↔ x ∈ IwahoriPowerSubgroup v' m M := by
  subst h; rfl

theorem trv_diS_eq_diS {v v' : HeightOneSpectrum (𝓞 F)} (h : v = v') (ϖ : (TameTaylorWilesSystems.Fv v)ˣ) (ϖ' : (TameTaylorWilesSystems.Fv v')ˣ) (hϖ : ϖ' = h ▸ ϖ)
    (S : Finset (Fin m)) : transportAlongPlaceEq h (diagonalPowerOnSet ϖ S) = diagonalPowerOnSet ϖ' S := by
  subst h; subst hϖ; rfl

end
section
variable {F : Type} [Field F] [NumberField F] {m q : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {w₂ : Fin (q + q) → HeightOneSpectrum (𝓞 F)} (hw : ∀ i, w i = w₂ (Fin.castAdd q i))

def iota (z : GQ w m) : GQ w₂ m := fun k =>
  Fin.addCases (motive := fun k => Gv (w₂ k) m) (fun i => transportAlongPlaceEq (hw i) (z i)) (fun _ => 1) k

theorem iota_cast (z : GQ w m) (i : Fin q) : iota hw z (Fin.castAdd q i) = transportAlongPlaceEq (hw i) (z i) := by
  simp [iota]

theorem iota_nat (z : GQ w m) (i : Fin q) : iota hw z (Fin.natAdd q i) = 1 := by
  simp [iota]

def placesInclusionHom : GQ w m →* GQ w₂ m where
  toFun := iota hw
  map_one' := by
    funext k
    induction k using Fin.addCases with
    | left i => rw [iota_cast]; simp
    | right i => rw [iota_nat]; rfl
  map_mul' a b := by
    funext k
    induction k using Fin.addCases with
    | left i => simp only [Pi.mul_apply, iota_cast, map_mul]
    | right i => simp only [Pi.mul_apply, iota_nat, mul_one]

theorem placesInclusionHom_apply (z : GQ w m) : placesInclusionHom hw z = iota hw z := rfl

def rhoH : GQ w₂ m →* GQ w m where
  toFun c := fun i => (transportAlongPlaceEq (hw i)).symm (c (Fin.castAdd q i))
  map_one' := by funext i; simp
  map_mul' a b := by funext i; simp

theorem placesProjectionHom_apply (c : GQ w₂ m) (i : Fin q) : rhoH hw c i = (transportAlongPlaceEq (hw i)).symm (c (Fin.castAdd q i)) := rfl

theorem rho_iota (z : GQ w m) : rhoH hw (placesInclusionHom hw z) = z := by
  funext i; rw [placesProjectionHom_apply, placesInclusionHom_apply, iota_cast]; simp

theorem iota_inj : Function.Injective (placesInclusionHom (m := m) hw) := fun a b h => by
  rw [← rho_iota hw a, h, rho_iota]

end
end LocalGroupInclusion
end Classicality
end
end
section

open IsDedekindDomain NumberField
open NormFunctor (GQ IwahoriPowerSubgroupPi IwahoriPowerSubgroup piQ HyperspecialFactorData)
open TameTaylorWilesSystems (Gv diagonalPowerOnSet)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace InclusionDoubleCoset
open LocalGroupInclusion
section
variable {F : Type} [Field F] [NumberField F] {m q : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {w₂ : Fin (q + q) → HeightOneSpectrum (𝓞 F)} (hw : ∀ i, w i = w₂ (Fin.castAdd q i)) {M : ℕ}

theorem iotaH_mem_iwahoriPowerSubgroupPi {c : GQ w m} (hc : c ∈ IwahoriPowerSubgroupPi w m M) : placesInclusionHom hw c ∈ IwahoriPowerSubgroupPi w₂ m M := by
  rw [Subgroup.mem_pi] at hc ⊢
  intro k _
  induction k using Fin.addCases with
  | left i => rw [placesInclusionHom_apply, iota_cast, transportAlongPlaceEq_mem_iff]; exact hc i trivial
  | right i => rw [placesInclusionHom_apply, iota_nat]; exact Subgroup.one_mem _

theorem rhoH_mem_iwahoriPowerSubgroupPi {c : GQ w₂ m} (hc : c ∈ IwahoriPowerSubgroupPi w₂ m M) : rhoH hw c ∈ IwahoriPowerSubgroupPi w m M := by
  rw [Subgroup.mem_pi] at hc ⊢
  intro i _
  rw [placesProjectionHom_apply, trv_symm_mem_iwahoriPowerSubgroup_iff]
  exact hc _ trivial

theorem comp_cast (c : GQ w₂ m) (z g : GQ w m) (i : Fin q) :
    ((placesInclusionHom hw z)⁻¹ * (c * placesInclusionHom hw g)) (Fin.castAdd q i) = transportAlongPlaceEq (hw i) ((z⁻¹ * (rhoH hw c * g)) i) := by
  simp only [Pi.mul_apply, Pi.inv_apply, placesInclusionHom_apply, iota_cast, placesProjectionHom_apply, map_mul, map_inv, MulEquiv.apply_symm_apply]

theorem key_iff {c : GQ w₂ m} (hc : c ∈ IwahoriPowerSubgroupPi w₂ m M) (z g : GQ w m) :
    (placesInclusionHom hw z)⁻¹ * (c * placesInclusionHom hw g) ∈ IwahoriPowerSubgroupPi w₂ m M ↔ z⁻¹ * (rhoH hw c * g) ∈ IwahoriPowerSubgroupPi w m M := by
  rw [Subgroup.mem_pi, Subgroup.mem_pi]
  constructor
  · intro h i _
    have := h (Fin.castAdd q i) trivial
    rwa [comp_cast, transportAlongPlaceEq_mem_iff] at this
  · intro h k _
    induction k using Fin.addCases with
    | left i => rw [comp_cast, transportAlongPlaceEq_mem_iff]; exact h i trivial
    | right i =>
      simp only [Pi.mul_apply, Pi.inv_apply, placesInclusionHom_apply, iota_nat, inv_one, one_mul, mul_one]
      exact (Subgroup.mem_pi _).1 hc _ trivial

theorem placesInclusionHom_uniformizerDiagonal (π : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) (π₂ : ∀ k, (TameTaylorWilesSystems.Fv (w₂ k))ˣ) (hπ : ∀ i, π₂ (Fin.castAdd q i) = hw i ▸ π i)
    (i0 : Fin q) (S : Finset (Fin m)) : placesInclusionHom hw (piQ π i0 S) = piQ π₂ (Fin.castAdd q i0) S := by
  funext k
  induction k using Fin.addCases with
  | left i =>
    rw [placesInclusionHom_apply, iota_cast]
    unfold piQ
    by_cases hi : i = i0
    · subst hi
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
      exact trv_diS_eq_diS (hw i) _ _ (hπ i) S
    · have hi' : Fin.castAdd q i ≠ Fin.castAdd q i0 := fun h' => hi (Fin.castAdd_injective _ _ h')
      rw [Pi.mulSingle_eq_of_ne hi, Pi.mulSingle_eq_of_ne hi', map_one]
  | right i =>
    rw [placesInclusionHom_apply, iota_nat]
    unfold piQ
    have hi' : Fin.natAdd q i ≠ Fin.castAdd q i0 := fun h' => by
      have := congrArg Fin.val h'; simp at this; omega
    rw [Pi.mulSingle_eq_of_ne hi']

theorem doubleCosetSystem_placesInclusionHom {𝒢 : Type} [Group 𝒢] {K₂ : Subgroup 𝒢} (D₂ : HyperspecialFactorData w₂ m 𝒢 K₂) (g : GQ w m) (Z : Finset (GQ w m))
    (h1 : ∀ z ∈ Z, ∃ c ∈ IwahoriPowerSubgroupPi w m M, ∃ c' ∈ IwahoriPowerSubgroupPi w m M, z = c * g * c')
    (h2 : ∀ c ∈ IwahoriPowerSubgroupPi w m M, ∃! z, z ∈ Z ∧ z⁻¹ * (c * g) ∈ IwahoriPowerSubgroupPi w m M) :
    D₂.IsDoubleCosetList (IwahoriPowerSubgroupPi w₂ m M) (placesInclusionHom hw g) ((Z.val.map (placesInclusionHom hw)).map D₂.j) := by
  refine ⟨Z.map ⟨placesInclusionHom hw, iota_inj hw⟩, by rw [Finset.map_val]; rfl, ?_, ?_⟩
  · intro z₂ hz₂
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hz₂
    obtain ⟨c, hc, c', hc', rfl⟩ := h1 z hz
    exact ⟨placesInclusionHom hw c, iotaH_mem_iwahoriPowerSubgroupPi hw hc, placesInclusionHom hw c', iotaH_mem_iwahoriPowerSubgroupPi hw hc', by simp [map_mul]⟩
  · intro c hc
    obtain ⟨z, ⟨hz, hzc⟩, huniq⟩ := h2 (rhoH hw c) (rhoH_mem_iwahoriPowerSubgroupPi hw hc)
    refine ⟨placesInclusionHom hw z, ⟨Finset.mem_map_of_mem _ hz, (key_iff hw hc z g).2 hzc⟩, ?_⟩
    rintro z₂ ⟨hz₂, hz₂c⟩
    obtain ⟨z', hz', rfl⟩ := Finset.mem_map.1 hz₂
    have := huniq z' ⟨hz', (key_iff hw hc z' g).1 hz₂c⟩
    rw [this]; rfl

theorem comm_iota (y : GQ w₂ m) (hy : ∀ i, y (Fin.castAdd q i) = 1) (z : GQ w m) : Commute y (placesInclusionHom hw z) := by
  show y * _ = _ * y
  funext k
  induction k using Fin.addCases with
  | left i => simp [hy]
  | right i => simp [placesInclusionHom_apply, iota_nat]

end
end InclusionDoubleCoset
end Classicality
end
end
section

open NumberField
open NormFunctor (IwahoriPowerSubgroupPi GQ)

noncomputable section
namespace Classicality
namespace CosetCountStatement
def DoubleCosetCardCongruentOne : Prop := ∀ (F : Type) [Field F] [NumberField F] (q m M : ℕ) (w : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 F))
  (π u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ), (∀ i, NormFunctor.TaylorWilesLocalData₂ M (π i) (u i)) → ∀ (s : NormFunctor.WQ q m) (Zs : Finset (GQ w m)),
  (∀ z ∈ Zs, ∃ c ∈ IwahoriPowerSubgroupPi w m M, ∃ c' ∈ IwahoriPowerSubgroupPi w m M, z = c * NormFunctor.permElementPi s * c') →
  (∀ c ∈ IwahoriPowerSubgroupPi w m M, ∃! z, z ∈ Zs ∧ z⁻¹ * (c * NormFunctor.permElementPi s) ∈ IwahoriPowerSubgroupPi w m M) → (Zs.card : ZMod M) = 1
end CosetCountStatement
end Classicality
end
end
section

open NumberField
open NormFunctor (IwahoriPowerSubgroupPi IwQ GQ)

noncomputable section
namespace Classicality
namespace DoubleCosetCard
section gen
variable {G β : Type} [Group G]
theorem card_eq {U : Subgroup G} (C : Subgroup U) (f : U → β) (hs : Function.Surjective f)
    (hf : ∀ u u', f u = f u' ↔ u⁻¹ * u' ∈ C) : Nat.card (U ⧸ C) = Nat.card β := by
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift f fun a b h => (hf a b).2 (QuotientGroup.leftRel_apply.1 h)) ⟨?_, ?_⟩)
  · intro x y
    induction x using QuotientGroup.induction_on with | H a => ?_
    induction y using QuotientGroup.induction_on with | H b => ?_
    intro h
    exact QuotientGroup.eq.2 ((hf _ _).1 h)
  · intro b
    obtain ⟨u, rfl⟩ := hs b
    exact ⟨QuotientGroup.mk u, rfl⟩

theorem card_doubleCosetTransversal_eq_card_quotient {J : Subgroup G} {g : G} {Zs : Finset G} (hZ : ∀ z ∈ Zs, ∃ c ∈ J, ∃ c' ∈ J, z = c * g * c')
    (hU : ∀ c ∈ J, ∃! z, z ∈ Zs ∧ z⁻¹ * (c * g) ∈ J) : Zs.card = Nat.card (J ⧸ TameTaylorWilesSystems.cap J J g) := by
  choose f hf hu using fun c : J => hU c c.2
  rw [card_eq (TameTaylorWilesSystems.cap J J g) (fun c : J => (⟨f c, (hf c).1⟩ : Zs)) ?_ ?_, Nat.card_eq_fintype_card, Fintype.card_coe]
  · rintro ⟨z, hz⟩
    obtain ⟨c, hc, c', hc', rfl⟩ := hZ z hz
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    refine (hu ⟨c, hc⟩ _ ⟨hz, ?_⟩).symm
    convert J.inv_mem hc' using 1
    group
  · intro u u'
    rw [TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap]
    constructor
    · intro h
      have h' : f u = f u' := congrArg Subtype.val h
      have h1 := (hf u).2
      rw [h'] at h1
      convert J.mul_mem (J.inv_mem h1) (hf u').2 using 1
      push_cast
      group
    · intro h
      apply Subtype.ext
      show f u = f u'
      refine hu u' (f u) ⟨(hf u).1, ?_⟩
      convert J.mul_mem (hf u).2 h using 1
      push_cast
      group
end gen
section loc
variable {F : Type} [Field F] [NumberField F] {q m M : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 F)}

theorem mon_inv (s : NormFunctor.WQ q m) (i : Fin q) : TameTaylorWilesSystems.Mon (((NormFunctor.permElementPi (w := w) s)⁻¹ : GQ w m) i) := by
  have e : ((NormFunctor.permElementPi (w := w) s)⁻¹ : GQ w m) i = TameTaylorWilesSystems.ParahoricHeckeTheory.pw (s i) := by
    rw [Pi.inv_apply]
    show (NormFunctor.permutationElement₂ (w i) (s i))⁻¹ = _
    rw [NormFunctor.PermutationDoubleCosets.permutationElement_eq_perm_inv, TameTaylorWilesSystems.ParahoricHeckeTheory.permGL_inv, inv_inv]
  rw [e]
  exact TameTaylorWilesSystems.ParahoricHeckeTheory.mn_pw_perm (s i)

theorem card_quot_iwahoriPower_eq_card_quot_iwahori (s : NormFunctor.WQ q m) :
    Nat.card (IwahoriPowerSubgroupPi w m M ⧸ TameTaylorWilesSystems.cap (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (NormFunctor.permElementPi s)) =
      Nat.card (IwQ w m ⧸ TameTaylorWilesSystems.cap (IwQ w m) (IwQ w m) (NormFunctor.permElementPi s)) := by
  set g : GQ w m := NormFunctor.permElementPi s
  refine card_eq _ (fun c : IwahoriPowerSubgroupPi w m M =>
    (QuotientGroup.mk ⟨c, NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi M c.2⟩ : IwQ w m ⧸ TameTaylorWilesSystems.cap (IwQ w m) (IwQ w m) g)) ?_ ?_
  · intro y
    induction y using QuotientGroup.induction_on with | H y => ?_
    obtain ⟨u, hu, k, hk, e⟩ := NormFunctor.PermutationDoubleCosets.q2 (M := M) (g := g⁻¹) (x := (y : GQ w m)⁻¹) (mon_inv s) ((IwQ w m).inv_mem y.2)
    refine ⟨⟨k⁻¹, (IwahoriPowerSubgroupPi w m M).inv_mem hk⟩, QuotientGroup.eq.2 (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.2 ?_)⟩
    have hk' : k = (u * g⁻¹)⁻¹ * (g⁻¹ * (y : GQ w m)⁻¹) := by rw [e]; group
    convert (IwQ w m).inv_mem hu using 1
    push_cast
    rw [hk']
    group
  · intro u u'
    rw [QuotientGroup.eq, TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap, TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap]
    push_cast
    constructor
    · intro h
      refine NormFunctor.PermutationDoubleCosets.q1 (g := g⁻¹) (mon_inv s) h ?_
      convert (IwahoriPowerSubgroupPi w m M).mul_mem ((IwahoriPowerSubgroupPi w m M).inv_mem u.2) u'.2 using 1
      group
    · intro h
      exact NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi M h
end loc
end DoubleCosetCard
end Classicality
end
end
section

open NumberField
open NormFunctor (IwahoriPowerSubgroupPi IwQ GQ)

noncomputable section
namespace Classicality
namespace IwahoriCosetReps
section gen
variable {G : Type} [Group G]
theorem reps_card {U V : Subgroup G} {g : G} {X : Finset G} (hX : NormFunctor.FixedSubmoduleDiagonalResidue.IsDoubleCosetTransversal₃ U V g X) :
    X.card = Nat.card (U ⧸ TameTaylorWilesSystems.cap U V g) := by
  choose f hf hu using fun c : U => hX.2 c c.2
  rw [DoubleCosetCard.card_eq (TameTaylorWilesSystems.cap U V g) (fun c : U => (⟨f c, (hf c).1⟩ : X)) ?_ ?_, Nat.card_eq_fintype_card,
    Fintype.card_coe]
  · rintro ⟨x, hx⟩
    refine ⟨⟨x, hX.1 x hx⟩, Subtype.ext ?_⟩
    refine (hu ⟨x, hX.1 x hx⟩ x ⟨hx, ?_⟩).symm
    simp [V.one_mem]
  · intro u u'
    rw [TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap]
    constructor
    · intro h
      have h' : f u = f u' := congrArg Subtype.val h
      have h1 := (hf u).2
      rw [h'] at h1
      convert V.mul_mem (V.inv_mem h1) (hf u').2 using 1
      push_cast
      group
    · intro h
      apply Subtype.ext
      show f u = f u'
      refine hu u' (f u) ⟨(hf u).1, ?_⟩
      convert V.mul_mem (hf u).2 h using 1
      push_cast
      group
end gen
section loc
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
theorem card_iwahori_quotient_eq_prod (g : GQ w m) :
    Nat.card (IwQ w m ⧸ TameTaylorWilesSystems.cap (IwQ w m) (IwQ w m) g) =
      ∏ i, Nat.card (TameTaylorWilesSystems.IwahoriSubgroup₃ (w i) m ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.IwahoriSubgroup₃ (w i) m) (TameTaylorWilesSystems.IwahoriSubgroup₃ (w i) m) (g i)) := by
  choose X hX using fun i => NormFunctor.FixedSubmoduleDiagonalResidue.reps_ex (NormFunctor.FixedSubmoduleDiagonalResidue.loc_fin (M := 1) (NormFunctor.FixedSubmoduleDiagonalResidue.iwahori_le_maximalCompact₂ (v := w i))
    (NormFunctor.FixedSubmoduleDiagonalResidue.iwahoriPowerSubgroup_le_iwahori (v := w i)) (g i))
  rw [← reps_card (NormFunctor.FixedSubmoduleDiagonalResidue.reps_pi hX)]
  refine Eq.trans ?_ (Finset.prod_congr rfl fun i _ => reps_card (hX i))
  convert Fintype.card_piFinset X
end loc
end IwahoriCosetReps
end Classicality
end
end
section

open NumberField
open scoped Classical

noncomputable section
namespace Classicality
namespace IwahoriHeckeDegree
section
variable {G : Type} [Group G] (M : ℕ)
def leftRegularFunctionRep : Representation (ZMod M) G (G → ZMod M) where
  toFun g := LinearMap.funLeft (ZMod M) (ZMod M) (fun x : G => g⁻¹ * x)
  map_one' := LinearMap.ext fun f => funext fun x => by simp [LinearMap.funLeft_apply]
  map_mul' g h := LinearMap.ext fun f => funext fun x => by
    simp [LinearMap.funLeft_apply, Module.End.mul_apply, mul_assoc]
theorem leftRegularFunctionRep_apply (g : G) (f : G → ZMod M) (x : G) : leftRegularFunctionRep M g f x = f (g⁻¹ * x) := rfl
end
section loc
variable {F : Type} [Field F] [NumberField F] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} {a : ℕ}
theorem heckeOperator_trivial_char_eq_heckeOperator {A N : Type} [CommRing A] [AddCommGroup N] [Module A N] (ρ : Representation A (TameTaylorWilesSystems.Gv v a) N)
    (U V : Subgroup (TameTaylorWilesSystems.Gv v a)) (g : TameTaylorWilesSystems.Gv v a) : TameTaylorWilesSystems.hkR ρ U V 1 g = NormFunctor.hkG ρ U V g := by
  unfold TameTaylorWilesSystems.hkR NormFunctor.hkG
  congr 1
  funext c
  simp
theorem deg_one (M : ℕ) (hq : (Ideal.absNorm v.asIdeal : ZMod M) = 1) (g : TameTaylorWilesSystems.Gv v a) (hg : TameTaylorWilesSystems.Mon g)
    (hg' : TameTaylorWilesSystems.Mon g⁻¹) : (Nat.card (TameTaylorWilesSystems.IwahoriSubgroup₃ v a ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.IwahoriSubgroup₃ v a) (TameTaylorWilesSystems.IwahoriSubgroup₃ v a) g) : ZMod M) = 1 := by
  set I := TameTaylorWilesSystems.IwahoriSubgroup₃ v a
  set ρ := leftRegularFunctionRep (G := TameTaylorWilesSystems.Gv v a) M
  set δ : TameTaylorWilesSystems.Gv v a → ZMod M := fun x => if x ∈ I then 1 else 0 with hδd
  have hδv : ∀ u ∈ I, ∀ x, δ (u⁻¹ * x) = δ x := fun u hu x => by
    simp only [hδd]
    exact if_congr (I.mul_mem_cancel_left (I.inv_mem hu)) rfl rfl
  have hδI : δ ∈ TameTaylorWilesSystems.Iso ρ I 1 := by
    simp only [TameTaylorWilesSystems.Iso, Submodule.mem_iInf, LinearMap.mem_ker]
    intro u hu
    funext x
    simp [ρ, leftRegularFunctionRep_apply, hδv u hu x]
  have hδ : δ ∈ NormFunctor.fixedVectors₂ ρ I := by
    simp only [NormFunctor.fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker]
    intro u hu
    funext x
    simp [ρ, leftRegularFunctionRep_apply, hδv u hu x]
  have key := TameTaylorWilesSystems.h1 F v a (ZMod M) (TameTaylorWilesSystems.Gv v a → ZMod M) ρ hq g g⁻¹ hg hg' δ hδI
  rw [mul_inv_cancel, heckeOperator_trivial_char_eq_heckeOperator, heckeOperator_trivial_char_eq_heckeOperator, heckeOperator_trivial_char_eq_heckeOperator] at key
  have e := congrFun key 1
  obtain ⟨X, hX⟩ := NormFunctor.FixedSubmoduleDiagonalResidue.reps_ex (NormFunctor.FixedSubmoduleDiagonalResidue.loc_fin (M := 1) NormFunctor.FixedSubmoduleDiagonalResidue.iwahori_le_maximalCompact₂ NormFunctor.FixedSubmoduleDiagonalResidue.iwahoriPowerSubgroup_le_iwahori g)
  obtain ⟨X', hX'⟩ := NormFunctor.FixedSubmoduleDiagonalResidue.reps_ex (NormFunctor.FixedSubmoduleDiagonalResidue.loc_fin (M := 1) NormFunctor.FixedSubmoduleDiagonalResidue.iwahori_le_maximalCompact₂ NormFunctor.FixedSubmoduleDiagonalResidue.iwahoriPowerSubgroup_le_iwahori g⁻¹)
  have := NormFunctor.FixedSubmoduleDiagonalResidue.fin_of_reps hX'
  have hin : NormFunctor.hkG ρ I I g⁻¹ δ ∈ NormFunctor.fixedVectors₂ ρ I := NormFunctor.FixedSubmoduleDiagonalResidue.heckeOperator_mem_fixedSubmodule ρ hδ
  rw [NormFunctor.FixedSubmoduleDiagonalResidue.heckeOperator_eq_sum_of_transversal ρ (NormFunctor.FixedSubmoduleDiagonalResidue.reps_self I) hδ, NormFunctor.FixedSubmoduleDiagonalResidue.heckeOperator_eq_sum_of_transversal ρ hX hin, NormFunctor.FixedSubmoduleDiagonalResidue.heckeOperator_eq_sum_of_transversal ρ hX' hδ] at e
  simp only [Finset.sum_apply, leftRegularFunctionRep_apply, ρ, Finset.sum_singleton, mul_one, inv_one] at e
  rw [← IwahoriCosetReps.reps_card hX, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  obtain ⟨x₀, ⟨hx₀, h₀⟩, hu⟩ := hX'.2 1 I.one_mem
  have inner : ∀ x ∈ X, ∑ x' ∈ X', δ ((x' * g⁻¹)⁻¹ * (x * g)⁻¹) = 1 := by
    intro x hx
    rw [Finset.sum_eq_single x₀]
    · simp only [hδd]
      rw [if_pos]
      convert I.mul_mem h₀ (I.inv_mem (hX.1 x hx)) using 1
      group
    · intro x' hx' hne
      simp only [hδd]
      rw [if_neg]
      intro hmem
      apply hne
      refine hu x' ⟨hx', ?_⟩
      convert I.mul_mem hmem (hX.1 x hx) using 1
      group
    · intro h
      exact absurd hx₀ h
  rw [Finset.sum_congr rfl fun x hx => (inner x hx).symm]
  convert e using 1
  simp [hδd, I.one_mem]
end loc
end IwahoriHeckeDegree
end Classicality
end
end
section

open NumberField

noncomputable section
namespace Classicality
namespace CosetCountProof
section
variable {F : Type} [Field F] [NumberField F] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
theorem norm_one {M : ℕ} {π u : (TameTaylorWilesSystems.Fv v)ˣ} (hT : NormFunctor.TaylorWilesLocalData₂ M π u) : (Ideal.absNorm v.asIdeal : ZMod M) = 1 := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  obtain ⟨k, hk⟩ := hT.dvd
  have e : Ideal.absNorm v.asIdeal = M * k + 1 := by omega
  rw [e]
  push_cast
  simp
theorem monomial_permElement {m : ℕ} (σ : Equiv.Perm (Fin m)) : TameTaylorWilesSystems.Mon (NormFunctor.permutationElement₂ v σ) := by
  rw [NormFunctor.PermutationDoubleCosets.permutationElement_eq_perm_inv]
  exact TameTaylorWilesSystems.ParahoricHeckeTheory.mn_pw_perm σ⁻¹
end
theorem doubleCosetCardCongruentOne₂ : CosetCountStatement.DoubleCosetCardCongruentOne := by
  intro F _ _ q m M w π u hT s Zs hZ hU
  rw [DoubleCosetCard.card_doubleCosetTransversal_eq_card_quotient hZ hU, DoubleCosetCard.card_quot_iwahoriPower_eq_card_quot_iwahori s, IwahoriCosetReps.card_iwahori_quotient_eq_prod, Nat.cast_prod]
  exact Finset.prod_eq_one fun i _ =>
    IwahoriHeckeDegree.deg_one M (norm_one (hT i)) _ (monomial_permElement (s i)) (DoubleCosetCard.mon_inv s i)
end CosetCountProof
end Classicality
end
end
section

open NumberField
open NormFunctor (IwahoriPowerSubgroupPi GQ MaximalCompactAtQ IwQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CosetRepresentativeSum
theorem sum_reps {G ι V : Type} [Group G] [AddCommMonoid V] (J : Subgroup G) (S : Set G) (T : Finset ι)
    (f : ι → G) (Y : Finset G) (φ : G → V) (hφ : ∀ u, ∀ k ∈ J, φ (u * k) = φ u)
    (hf : ∀ t ∈ T, f t ∈ S) (hex : ∀ k ∈ S, ∃ t ∈ T, (f t)⁻¹ * k ∈ J)
    (hun : ∀ t ∈ T, ∀ t' ∈ T, (f t)⁻¹ * f t' ∈ J → t = t')
    (hY1 : ∀ y ∈ Y, y ∈ S) (hY2 : ∀ k ∈ S, ∃! y, y ∈ Y ∧ y⁻¹ * k ∈ J) :
    ∑ t ∈ T, φ (f t) = ∑ y ∈ Y, φ y := by
  choose! r hr using fun k (hk : k ∈ S) => (hY2 k hk).exists
  refine Finset.sum_bij (fun t _ => r (f t)) (fun t ht => (hr _ (hf t ht)).1) ?_ ?_ ?_
  · intro t1 h1 t2 h2 e
    refine hun t1 h1 t2 h2 ?_
    have a1 := (hr _ (hf t1 h1)).2
    have a2 := (hr _ (hf t2 h2)).2
    rw [e] at a1
    have : (f t1)⁻¹ * f t2 = ((r (f t2))⁻¹ * f t1)⁻¹ * ((r (f t2))⁻¹ * f t2) := by group
    rw [this]; exact J.mul_mem (J.inv_mem a1) a2
  · intro y hy
    obtain ⟨t, ht, hJ⟩ := hex y (hY1 y hy)
    refine ⟨t, ht, (hY2 _ (hf t ht)).unique (hr _ (hf t ht)) ⟨hy, ?_⟩⟩
    have : y⁻¹ * f t = ((f t)⁻¹ * y)⁻¹ := by group
    rw [this]; exact J.inv_mem hJ
  · intro t ht
    have e : f t = r (f t) * ((r (f t))⁻¹ * f t) := by group
    conv_lhs => rw [e]
    exact hφ _ _ (hr _ (hf t ht)).2
section cut
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin (q + q) → IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
theorem cast_of {i : Fin (q + q)} (h : (i : ℕ) < q) : ∃ j, i = Fin.castAdd q j := ⟨⟨i, h⟩, Fin.ext rfl⟩
theorem nat_of {i : Fin (q + q)} (h : ¬ (i : ℕ) < q) : ∃ j, i = Fin.natAdd q j :=
  ⟨⟨i - q, by omega⟩, Fin.ext (by simp; omega)⟩
def cut (x : GQ w m) : GQ w m := fun i => if (i : ℕ) < q then 1 else x i
theorem cut_mul (x y : GQ w m) : cut (x * y) = cut x * cut y := by
  funext i; simp only [cut, Pi.mul_apply]; split_ifs <;> simp
theorem cut_mem {U : ∀ i, Subgroup (TameTaylorWilesSystems.Gv (w i) m)} {x : GQ w m} (hx : x ∈ Subgroup.pi Set.univ U) :
    cut x ∈ Subgroup.pi Set.univ U := by
  intro i _
  simp only [cut]; split_ifs
  · exact (U i).one_mem
  · exact hx i trivial
theorem cut_one (x : GQ w m) (j : Fin q) : cut x (Fin.castAdd q j) = 1 := by
  simp [cut]
theorem cut_eq {x : GQ w m} (hx : ∀ j, x (Fin.castAdd q j) = 1) : cut x = x := by
  funext i; simp only [cut]; split_ifs with h
  · obtain ⟨j, rfl⟩ := cast_of h; exact (hx j).symm
  · rfl
theorem cut_cut (x : GQ w m) : cut (cut x) = cut x := cut_eq (cut_one x)
theorem cut_permElementPi (σ : NormFunctor.WQ (q + q) m) :
    cut (NormFunctor.permElementPi (w := w) σ) = NormFunctor.permElementPi (Fin.append (1 : NormFunctor.WQ q m) fun j => σ (Fin.natAdd q j)) := by
  funext i; simp only [cut, NormFunctor.permElementPi]; split_ifs with h
  · obtain ⟨j, rfl⟩ := cast_of h
    rw [Fin.append_left]; exact NormFunctor.DiagonalPermutationIdentities.permutationElement_one.symm
  · obtain ⟨j, rfl⟩ := nat_of h
    rw [Fin.append_right]
theorem permElementPi_one₂ (s : NormFunctor.WQ q m) (j : Fin q) :
    NormFunctor.permElementPi (w := w) (Fin.append (1 : NormFunctor.WQ q m) s) (Fin.castAdd q j) = 1 := by
  simp only [NormFunctor.permElementPi]; rw [Fin.append_left]; exact NormFunctor.DiagonalPermutationIdentities.permutationElement_one
theorem mul_one_at {x y : GQ w m} (hx : ∀ j, x (Fin.castAdd q j) = 1) (hy : ∀ j, y (Fin.castAdd q j) = 1) (j : Fin q) :
    (x * y) (Fin.castAdd q j) = 1 := by
  rw [Pi.mul_apply, hx, hy, one_mul]
theorem inv_one_at {x : GQ w m} (hx : ∀ j, x (Fin.castAdd q j) = 1) (j : Fin q) :
    x⁻¹ (Fin.castAdd q j) = 1 := by
  rw [Pi.inv_apply, hx, inv_one]
end cut
end CosetRepresentativeSum
end Classicality
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DeRhamReciprocity.N.IteratedPthRoots
namespace PrimitiveRootExistence
variable (p : ℕ) [Fact p.Prime]

def rt (a : PadicHodge.Qp p) : PadicHodge.Qp p :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq a (Fact.out : p.Prime).pos)

theorem pthRoot_pow (a : PadicHodge.Qp p) : rt p a ^ p = a :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq a (Fact.out : p.Prime).pos)

def iteratedPthRoot (q : PadicHodge.Qp p) : ℕ → PadicHodge.Qp p
  | 0 => q
  | n + 1 => rt p (iteratedPthRoot q n)

def iteratedPthRootFromOne (z : PadicHodge.Qp p) : ℕ → PadicHodge.Qp p
  | 0 => 1
  | n + 1 => iteratedPthRoot p z n

theorem exists_prim : ∃ z : PadicHodge.Qp p, IsPrimitiveRoot z p := by
  have : NeZero (p : PadicHodge.Qp p) := ⟨by exact_mod_cast (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p (PadicHodge.Qp p))
    (Polynomial.degree_cyclotomic_pos p _ (Fact.out : p.Prime).pos).ne'
  exact ⟨z, (Polynomial.isRoot_cyclotomic_iff).mp hz⟩

theorem sq_prim (z : PadicHodge.Qp p) (hz : IsPrimitiveRoot z p) : ∀ n, IsPrimitiveRoot (iteratedPthRoot p z n) (p ^ (n + 1)) := by
  intro n
  induction n with
  | zero => simpa [iteratedPthRoot] using hz
  | succ n ih =>
    rw [IsPrimitiveRoot.iff_orderOf]
    apply orderOf_eq_prime_pow
    · rw [show iteratedPthRoot p z (n + 1) = rt p (iteratedPthRoot p z n) from rfl, pow_succ', pow_mul, pthRoot_pow]
      exact ih.pow_ne_one_of_pos_of_lt (pow_pos (Fact.out : p.Prime).pos n).ne'
        (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (Nat.lt_succ_self n))
    · rw [show iteratedPthRoot p z (n + 1) = rt p (iteratedPthRoot p z n) from rfl, pow_succ' p (n + 1), pow_mul, pthRoot_pow]
      exact ih.pow_eq_one

end PrimitiveRootExistence
variable (p : ℕ) [Fact p.Prime]

open PrimitiveRootExistence in
theorem roots_property_holds : Rts p := by
  intro q _
  obtain ⟨z, hz⟩ := exists_prim p
  refine ⟨iteratedPthRoot p q, iteratedPthRootFromOne p z, rfl, fun n => pthRoot_pow p _, fun n => ⟨?_, ?_⟩⟩
  · cases n with
    | zero => simp [iteratedPthRootFromOne]
    | succ n => exact sq_prim p z hz n
  · cases n with
    | zero => simpa [iteratedPthRootFromOne, iteratedPthRoot] using hz.pow_eq_one
    | succ n => exact pthRoot_pow p _

end DeRhamReciprocity.N.IteratedPthRoots
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DeRhamReciprocity.N.IteratedPthRoots
variable (p : ℕ) [Fact p.Prime]

theorem tatePointEquivariance_holds : TatePointEquivariance₂ p := by
  intro hE s q u _ hq hsq hc
  obtain ⟨h0, hx, hy⟩ := hE s q u ‹_› hq hsq
  have hinj : Function.Injective s := s.injective
  have hns : ∀ x y, (TateCurveTheta.curveCondition (q : ℂ_[p])).toAffine.Nonsingular (s x) (s y) ↔
      (TateCurveTheta.curveCondition (q : ℂ_[p])).toAffine.Nonsingular x y := by
    intro x y
    have := WeierstrassCurve.Affine.map_nonsingular (W := (TateCurveTheta.curveCondition (q : ℂ_[p])).toAffine) hinj x y
    rwa [WeierstrassCurve.Affine.map, hc] at this
  unfold TateCurveTheta.tpt
  by_cases h : TateCurveTheta.thetaLogDerivIterate 0 (q : ℂ_[p]) u ≠ 0 ∧
      (TateCurveTheta.curveCondition (q : ℂ_[p])).toAffine.Nonsingular (TateCurveTheta.tateXCoordinate (q : ℂ_[p]) u) (TateCurveTheta.tateYCoordinate (q : ℂ_[p]) u)
  · rw [dif_pos h]
    have h' : TateCurveTheta.thetaLogDerivIterate 0 (q : ℂ_[p]) (Units.map s.toMonoidHom u) ≠ 0 := by
      rw [← h0 0]; exact (map_ne_zero s).mpr h.1
    have hn' : (TateCurveTheta.curveCondition (q : ℂ_[p])).toAffine.Nonsingular (TateCurveTheta.tateXCoordinate (q : ℂ_[p]) (Units.map s.toMonoidHom u))
        (TateCurveTheta.tateYCoordinate (q : ℂ_[p]) (Units.map s.toMonoidHom u)) := by
      rw [← hx, ← hy, hns]; exact h.2
    rw [dif_pos ⟨h', hn'⟩]
    simp only [EllipticTateModule.pm]
    rw [dif_pos (by rw [hx, hy]; exact hn')]
    simp [hx, hy]
  · rw [dif_neg h]
    have h' : ¬ (TateCurveTheta.thetaLogDerivIterate 0 (q : ℂ_[p]) (Units.map s.toMonoidHom u) ≠ 0 ∧
        (TateCurveTheta.curveCondition (q : ℂ_[p])).toAffine.Nonsingular (TateCurveTheta.tateXCoordinate (q : ℂ_[p]) (Units.map s.toMonoidHom u))
        (TateCurveTheta.tateYCoordinate (q : ℂ_[p]) (Units.map s.toMonoidHom u))) := by
      rintro ⟨ha, hb⟩
      refine h ⟨fun hz => ha ?_, ?_⟩
      · rw [← h0 0, hz, map_zero]
      · rw [← hns, hx, hy]; exact hb
    rw [dif_neg h']
    rfl

theorem openStabiliserSubgroupExists_holds : OpenStabiliserSubgroupExists p := by
  intro j M s hM
  let b := Module.finBasis ℚ M
  let T : Set (PadicHodge.Qp p) := (s : Set (PadicHodge.Qp p)) ∪ Set.range (fun i => j (b i : Qb))
  have : Finite T := (s.finite_toSet.union (Set.finite_range _)).to_subtype
  let E := IntermediateField.adjoin ℚ_[p] T
  have : FiniteDimensional ℚ_[p] E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hfix : ∀ γ ∈ E.fixingSubgroup, ∀ x ∈ T, γ x = x := fun γ hγ x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hγ x (IntermediateField.subset_adjoin _ _ hx)
  refine ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, ?_, ?_⟩
  · intro γ hγ
    show PadicHodge.res j γ ∈ M.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply j.injective
    rw [PadicHodge.res_spec]
    have hx' : x = ∑ i, ((b.repr ⟨x, hx⟩ i : ℚ) : Qb) * (b i : Qb) := by
      have := congrArg (fun y : M => (y : Qb)) (b.sum_repr ⟨x, hx⟩).symm
      simpa [Rat.smul_def] using this
    rw [hx', map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, map_ratCast, map_ratCast, hfix γ hγ _ (Or.inr ⟨i, rfl⟩)]
  · intro γ hγ x hx
    exact hfix γ hγ x (Or.inl hx)

end DeRhamReciprocity.N.IteratedPthRoots
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DeRhamReciprocity.N.IteratedPthRoots
namespace ClosedImageJInvariant
variable {p : ℕ} [Fact p.Prime]

theorem norm_map_eq_norm (x : PadicHodge.Qp p) : ‖cj p x‖ = ‖x‖ := PadicComplex.norm_extends p x

theorem closed_img (L : IntermediateField ℚ_[p] (PadicHodge.Qp p)) [FiniteDimensional ℚ_[p] L] :
    IsClosed ((L.toSubfield.map (cj p) : Subfield ℂ_[p]) : Set ℂ_[p]) := by
  let S : Submodule ℚ_[p] (PadicHodge.Qp p) := Subalgebra.toSubmodule L.toSubalgebra
  have : FiniteDimensional ℚ_[p] S := inferInstanceAs (FiniteDimensional ℚ_[p] L)
  have : CompleteSpace S := FiniteDimensional.complete ℚ_[p] S
  have hS : IsComplete (S : Set (PadicHodge.Qp p)) := completeSpace_coe_iff_isComplete.mp this
  have hi : Isometry (cj p) := AddMonoidHomClass.isometry_of_norm (cj p) norm_map_eq_norm
  have : IsComplete (cj p '' (S : Set (PadicHodge.Qp p))) := (isComplete_image_iff hi.isUniformInducing).mpr hS
  rw [Subfield.coe_map]
  exact this.isClosed

theorem j_eq_div (W : WeierstrassCurve (PadicHodge.Qp p)) [W.IsElliptic] : W.j = W.c₄ ^ 3 / W.Δ := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', div_eq_mul_inv, mul_comm]

end ClosedImageJInvariant
variable (p : ℕ) [Fact p.Prime]

open ClosedImageJInvariant in
theorem tateModelExists_holds : TateModelExists p := by
  intro hJ
  obtain ⟨C, hC⟩ := hJ
  refine ⟨C, ?_⟩
  intro M W j hO hlt
  set jW := j (W.c₄ ^ 3 / W.Δ) with hjW
  let L := IntermediateField.adjoin ℚ_[p] ({jW} : Set (PadicHodge.Qp p))
  have : FiniteDimensional ℚ_[p] L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral jW)
  obtain ⟨q, hqK, hq1, hΔ, hg2, hg3, hj⟩ := hC (L.toSubfield.map (cj p)) (cj p jW) (closed_img L)
    (Subfield.mem_map.mpr ⟨jW, IntermediateField.mem_adjoin_simple_self _ _, rfl⟩) (by rwa [norm_map_eq_norm])
  obtain ⟨q0, -, hq0⟩ := Subfield.mem_map.mp hqK
  obtain ⟨a, -, ha⟩ := Subfield.mem_map.mp hg2
  obtain ⟨b, -, hb⟩ := Subfield.mem_map.mp hg3
  let E : WeierstrassCurve (PadicHodge.Qp p) := ⟨0, 0, 0, -a / 4, -b / 4⟩
  have hEm : E.map (cj p) = TateCurveTheta.curveCondition (cj p q0) := by
    rw [hq0]
    ext <;> simp [E, TateCurveTheta.curveCondition, ha, hb, map_ofNat (cj p) 4]
  have hinj : Function.Injective (cj p) := (cj p).injective
  have hEΔ : E.Δ ≠ 0 := by
    intro h0; apply hΔ; rw [← hq0, ← hEm, WeierstrassCurve.map_Δ, h0, map_zero]
  have hWΔ : (W.map j).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero j).mpr hO.ne
  have : E.IsElliptic := (WeierstrassCurve.isElliptic_iff E).mpr (isUnit_iff_ne_zero.mpr hEΔ)
  have : (W.map j).IsElliptic := (WeierstrassCurve.isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hWΔ)
  have hjE : E.j = jW := by
    apply hinj
    rw [j_eq_div, map_div₀, map_pow, ← WeierstrassCurve.map_c₄, ← WeierstrassCurve.map_Δ, hEm, hq0, hj]
  have hjW : (W.map j).j = jW := by
    rw [j_eq_div, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, hjW, map_div₀, map_pow]
  obtain ⟨V, hV⟩ := WeierstrassCurve.exists_variableChange_of_j_eq (W.map j) E (hjW.trans hjE.symm)
  have hq0z : q0 ≠ 0 := by
    rintro rfl; apply q.ne_zero; rw [← hq0, map_zero]
  refine ⟨q0, E, V, hq0z, by rwa [← norm_map_eq_norm, hq0], hV, hEm, by rwa [hq0]⟩
end DeRhamReciprocity.N.IteratedPthRoots
end
end
section

namespace DeRhamReciprocity.N.IteratedPthRoots
namespace TateModelAssembly
variable (p : ℕ) [Fact p.Prime]

theorem four : TateModelExists p ∧ OpenStabiliserSubgroupExists p ∧ Rts p ∧ TatePointEquivariance₂ p :=
  ⟨tateModelExists_holds p, openStabiliserSubgroupExists_holds p, roots_property_holds p, tatePointEquivariance_holds p⟩

end TateModelAssembly
end DeRhamReciprocity.N.IteratedPthRoots

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DeRhamReciprocity.N.IteratedPthRoots
namespace RootMembership
variable {p : ℕ} [Fact p.Prime]

theorem root_mem (j : Qb →+* Ql p) (n : ℕ) (ζ : PadicHodge.Qp p) (h : ζ ^ (p ^ n) = 1) :
    ∃ x : Qb, x ^ (p ^ n) = 1 ∧ j x = ζ := by
  have hn : NeZero (p ^ n : ℕ) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ n)
  have hω' : IsPrimitiveRoot (j ω) (p ^ n) := hω.map_of_injective j.injective
  obtain ⟨i, -, hi⟩ := hω'.eq_pow_of_pow_eq_one h
  refine ⟨ω ^ i, ?_, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  · rw [map_pow, hi]

end RootMembership

theorem cyc_holds (p : ℕ) [Fact p.Prime] : Cyc p := by
  intro j γ n ζ h
  obtain ⟨x, hx, rfl⟩ := RootMembership.root_mem j n ζ h
  have hs : (PadicHodge.res j γ) x = x ^ ((PadicInt.toZModPow n) (EllipticTateModule.ez p (PadicHodge.res j γ) : ℤ_[p])).val :=
    cyclotomicCharacter.spec p ((PadicHodge.res j γ).toRingEquiv) x hx
  rw [← PadicHodge.res_spec, hs, map_pow]

end DeRhamReciprocity.N.IteratedPthRoots
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DeRhamReciprocity.N.IteratedPthRoots
namespace CompatiblePthRootGaloisAction
variable {p : ℕ} [Fact p.Prime]

theorem ne_zero_all (qs : ℕ → PadicHodge.Qp p) (h0 : qs 0 ≠ 0) (hq : ∀ n, qs (n + 1) ^ p = qs n) :
    ∀ n, qs n ≠ 0 := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => intro h; apply ih; rw [← hq n, h, zero_pow (Fact.out : p.Prime).ne_zero]

theorem pow_all (qs : ℕ → PadicHodge.Qp p) (hq : ∀ n, qs (n + 1) ^ p = qs n) :
    ∀ n, qs n ^ (p ^ n) = qs 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, hq n, ih]

theorem step (γ : PadicHodge.Γ p) (qs ζ : ℕ → PadicHodge.Qp p) (h0 : qs 0 ≠ 0) (hγ : γ (qs 0) = qs 0)
    (hq : ∀ n, qs (n + 1) ^ p = qs n) (hz : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (n : ℕ) :
    ∃ a : ℕ, γ (qs n) = ζ n ^ a * qs n := by
  have hn := ne_zero_all qs h0 hq n
  have h1 : (γ (qs n) / qs n) ^ (p ^ n) = 1 := by
    rw [div_pow, ← map_pow, pow_all qs hq n, hγ, div_self h0]
  obtain ⟨i, -, hi⟩ := (hz n).eq_pow_of_pow_eq_one h1
  exact ⟨i, by rw [hi, div_mul_cancel₀ _ hn]⟩

theorem pow_eq_pow_iff_modEq_of_isPrimitiveRoot (ζ : PadicHodge.Qp p) (k : ℕ) (hk : k ≠ 0) (hz : IsPrimitiveRoot ζ k) (a b : ℕ) :
    ζ ^ a = ζ ^ b ↔ a ≡ b [MOD k] := by
  have hf : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.2 ⟨k, Nat.pos_of_ne_zero hk, hz.pow_eq_one⟩
  rw [hf.pow_eq_pow_iff_modEq, ← hz.eq_orderOf]

end CompatiblePthRootGaloisAction

theorem kum_of_prime (p : ℕ) [Fact p.Prime] : KummerCocycle₂ p := by
  intro γ qs ζ h0 hγ hq hz
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  choose a ha using CompatiblePthRootGaloisAction.step γ qs ζ h0 hγ hq (fun n => (hz n).1)
  have hs : ∀ n, a (n + 1) ≡ a n [MOD p ^ n] := by
    intro n
    have hn := CompatiblePthRootGaloisAction.ne_zero_all qs h0 hq n
    have e : ζ n ^ a (n + 1) * qs n = ζ n ^ a n * qs n := by
      rw [← ha n]
      conv_rhs => rw [← hq n]
      rw [map_pow, ha (n + 1), mul_pow, ← pow_mul, mul_comm (a (n + 1)) p, pow_mul, (hz n).2, hq n]
    exact (CompatiblePthRootGaloisAction.pow_eq_pow_iff_modEq_of_isPrimitiveRoot _ _ (pow_ne_zero _ hp) (hz n).1 _ _).1 (mul_right_cancel₀ hn e)
  have hc : ∀ k1 k2, k1 ≤ k2 → a k2 ≡ a k1 [MOD p ^ k1] := by
    intro k1 k2 hk
    induction k2, hk using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (Nat.ModEq.of_dvd (pow_dvd_pow p hm) (hs m)).trans ih
  let f : ∀ k, Polynomial ℤ →+* ZMod (p ^ k) := fun k =>
    Polynomial.eval₂RingHom (Int.castRingHom (ZMod (p ^ k))) (a k : ZMod (p ^ k))
  have hf : ∀ (k1 k2) (hk : k1 ≤ k2),
      (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k1))).comp (f k2) = f k1 := by
    intro k1 k2 hk
    apply Polynomial.ringHom_ext
    · intro z; simp [f]
    · simp only [f, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_natCast]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (hc k1 k2 hk)
  refine ⟨PadicInt.lift hf Polynomial.X, fun n => ?_⟩
  have e1 : PadicInt.toZModPow n (PadicInt.lift hf Polynomial.X) = (a n : ZMod (p ^ n)) := by
    rw [← RingHom.comp_apply, PadicInt.lift_spec]; simp [f]
  have e2 : ((PadicInt.lift hf Polynomial.X).appr n : ZMod (p ^ n)) = (a n : ZMod (p ^ n)) := e1
  rw [ha n, (CompatiblePthRootGaloisAction.pow_eq_pow_iff_modEq_of_isPrimitiveRoot _ _ (pow_ne_zero _ hp) (hz n).1 _ _).2 ((ZMod.natCast_eq_natCast_iff _ _ _).1 e2)]

end DeRhamReciprocity.N.IteratedPthRoots
end
end
