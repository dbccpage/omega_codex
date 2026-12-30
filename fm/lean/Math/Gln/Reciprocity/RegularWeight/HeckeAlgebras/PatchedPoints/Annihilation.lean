import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.OperatorProducts
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.ConjugatePlacesInclusion
section

open ChangeOfWeight Filter IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PrincipalIdealNilpotence
theorem kill_q {A Δ : Type} [CommRing A] [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) (I m : Ideal A) (hI : I = m) (i k κ : ℕ) (hκ : k ≤ κ)
    (hk : (m ^ k • ⊤ : Submodule A M.X) ≤ M.F i) : (I ^ κ • ⊤ : Submodule A (M.q i).X) = ⊥ := by
  subst hI
  rw [eq_bot_iff]
  refine Submodule.smul_le.2 fun r hr v _ => ?_
  induction v using Submodule.Quotient.induction_on with
  | H w =>
    rw [Submodule.mem_bot]
    show Submodule.Quotient.mk (r • w) = (0 : M.X ⧸ M.F i)
    rw [Submodule.Quotient.mk_eq_zero]
    exact hk (Submodule.smul_mem_smul (Ideal.pow_le_pow_right hκ hr) trivial)

theorem nilP_span_singleton {A Δ : Type} [CommRing A] [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) (m : Ideal A) (h : IsTopologicallyNilpotentOn m M) (x : A) (hx : x ∈ m) :
    IsTopologicallyNilpotentOn (Ideal.span {x}) M := fun i => by
  obtain ⟨k, hk⟩ := h i
  refine ⟨k, le_trans (Submodule.smul_mono_left (Ideal.pow_right_mono ?_ k)) hk⟩
  exact (Ideal.span_singleton_le_iff_mem _).2 hx
end PrincipalIdealNilpotence
end Classicality
end
end
section

open scoped Classical

noncomputable section
namespace Classicality
namespace FreeActionTraceOnto
section
variable {H Z : Type} [Group H] [MulAction H Z] (G : Subgroup H)
def rp (z : Z) : Z := (Quotient.mk (MulAction.orbitRel G Z) z).out
theorem exists_smul_eq_orbitRep (z : Z) : ∃ g : G, g • z = rp G z := Quotient.mk_out (s := MulAction.orbitRel G Z) z
def ph (z : Z) : H := ((exists_smul_eq_orbitRep G z).choose : H)
theorem transporter_smul_eq_orbitRep (z : Z) : ph G z • z = rp G z := (exists_smul_eq_orbitRep G z).choose_spec
theorem transporter_mem (z : Z) : ph G z ∈ G := ((exists_smul_eq_orbitRep G z).choose).2
theorem orbitRep_smul₂ {k : H} (hk : k ∈ G) (z : Z) : rp G (k • z) = rp G z := by
  unfold rp; congr 1; exact Quotient.sound ⟨⟨k, hk⟩, rfl⟩
theorem transporter_smul (hfr : ∀ a b : H, ∀ z : Z, a • z = b • z → a = b) {k : H} (hk : k ∈ G) (z : Z) :
    ph G (k • z) = ph G z * k⁻¹ := by
  have h1 : (ph G (k • z) * k) • z = ph G z • z := by
    rw [mul_smul, transporter_smul_eq_orbitRep, transporter_smul_eq_orbitRep, orbitRep_smul₂ G hk]
  rw [← hfr _ _ _ h1, mul_inv_cancel_right]
end
section
variable {H Z V ι : Type} [Group H] [MulAction H Z] [AddCommMonoid V] (G G₂ : Subgroup H)
theorem onto (hle : G₂ ≤ G) (hfr : ∀ a b : H, ∀ z : Z, a • z = b • z → a = b) (Y : Finset ι) (jy : ι → H)
    (hjy : ∀ y ∈ Y, jy y ∈ G) (hrep : ∀ g ∈ G, ∃! y, y ∈ Y ∧ g * jy y ∈ G₂)
    (f : Z → V) (hf : ∀ k ∈ G, ∀ z, f (k • z) = f z) :
    ∃ f₂ : Z → V, (∀ k ∈ G₂, ∀ z, f₂ (k • z) = f₂ z) ∧ ∀ z, f z = ∑ y ∈ Y, f₂ ((jy y)⁻¹ • z) := by
  refine ⟨fun z => if ph G z ∈ G₂ then f z else 0, fun k hk z => ?_, fun z => ?_⟩
  · simp only [transporter_smul G hfr (hle hk), hf k (hle hk)]
    have : ph G z * k⁻¹ ∈ G₂ ↔ ph G z ∈ G₂ := by
      constructor
      · intro h; simpa using G₂.mul_mem h hk
      · intro h; exact G₂.mul_mem h (G₂.inv_mem hk)
    simp only [this]
  · obtain ⟨y₀, ⟨hy₀, hg₀⟩, hu⟩ := hrep _ (transporter_mem G z)
    have key : ∀ y ∈ Y, (if ph G ((jy y)⁻¹ • z) ∈ G₂ then f ((jy y)⁻¹ • z) else 0) =
        if y = y₀ then f z else 0 := by
      intro y hy
      have hj : (jy y)⁻¹ ∈ G := G.inv_mem (hjy y hy)
      rw [transporter_smul G hfr hj, inv_inv, hf _ hj]
      by_cases h : y = y₀
      · subst h; simp [hg₀]
      · have : ¬ ph G z * jy y ∈ G₂ := fun h' => h (hu y ⟨hy, h'⟩)
        simp [this, h]
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq' Y y₀, if_pos hy₀]
end
end FreeActionTraceOnto
end Classicality
end
end
section

open scoped Classical

noncomputable section
namespace Classicality
namespace FreeActionTraceKernel
open FreeActionTraceOnto
section
variable {H Z W ι κ : Type} [Group H] [MulAction H Z] [AddCommGroup W]
def Inv (G₂ : Subgroup H) (f : Z → W) : Prop := ∀ k ∈ G₂, ∀ z, f (k • z) = f z
def Dif (G₂ : Subgroup H) (d : κ → H) : AddSubgroup (Z → W) :=
  AddSubgroup.closure {h | ∃ i g, Inv G₂ g ∧ h = fun z => g ((d i)⁻¹ • z) - g z}
variable {G G₂ : Subgroup H}

theorem inv_tr (hn : ∀ g ∈ G, ∀ k, g⁻¹ * k * g ∈ G₂ ↔ k ∈ G₂) {t : H} (ht : t ∈ G) {g : Z → W} (hg : Inv G₂ g) :
    Inv G₂ (fun z => g (t⁻¹ • z)) := by
  intro k hk z
  show g (t⁻¹ • k • z) = g (t⁻¹ • z)
  have e : t⁻¹ • k • z = (t⁻¹ * k * t) • (t⁻¹ • z) := by
    rw [smul_smul, smul_smul, mul_assoc (t⁻¹ * k), mul_inv_cancel, mul_one]
  rw [e, hg _ ((hn t ht k).2 hk)]

theorem mono (hn : ∀ g ∈ G, ∀ k, g⁻¹ * k * g ∈ G₂ ↔ k ∈ G₂) (d : κ → H) (hd : ∀ i, d i ∈ G) {t : H}
    (ht : t ∈ Submonoid.closure (Set.range d)) :
    t ∈ G ∧ ∀ g : Z → W, Inv G₂ g → (fun z => g (t⁻¹ • z) - g z) ∈ Dif G₂ d := by
  induction ht using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨hd i, fun g hg => AddSubgroup.subset_closure ⟨i, g, hg, rfl⟩⟩
  | one =>
    refine ⟨G.one_mem, fun g hg => ?_⟩
    have e : (fun z => g ((1 : H)⁻¹ • z) - g z) = 0 := by funext z; simp
    rw [e]; exact zero_mem _
  | mul a b _ _ ha hb =>
    refine ⟨G.mul_mem ha.1 hb.1, fun g hg => ?_⟩
    have e : (fun z => g ((a * b)⁻¹ • z) - g z) =
        (fun z => (fun z' => g (b⁻¹ • z')) (a⁻¹ • z) - (fun z' => g (b⁻¹ • z')) z) + (fun z => g (b⁻¹ • z) - g z) := by
      funext z; simp only [Pi.add_apply, mul_inv_rev, mul_smul]; abel
    rw [e]
    exact add_mem (ha.2 _ (inv_tr hn hb.1 hg)) (hb.2 g hg)

theorem ker (hle : G₂ ≤ G) (hfr : ∀ a b : H, ∀ z : Z, a • z = b • z → a = b) (hn : ∀ g ∈ G, ∀ k, g⁻¹ * k * g ∈ G₂ ↔ k ∈ G₂)
    (Y : Finset ι) (jy : ι → H) (hjy : ∀ y ∈ Y, jy y ∈ G) (hrep : ∀ g ∈ G, ∃! y, y ∈ Y ∧ g * jy y ∈ G₂)
    (d : κ → H) (hd : ∀ i, d i ∈ G) (hgen : ∀ y ∈ Y, ∃ t ∈ Submonoid.closure (Set.range d), ∃ k ∈ G₂, jy y = t * k)
    (f : Z → W) (hf : Inv G₂ f) (h0 : ∀ z, ∑ y ∈ Y, f ((jy y)⁻¹ • z) = 0) : f ∈ Dif G₂ d := by
  have hph : ∀ z : Z, (ph G z)⁻¹ ∈ G := fun z => G.inv_mem (transporter_mem G z)
  choose lab hlab using fun (z : Z) => (hrep _ (hph z)).exists
  have lab_iff : ∀ z y, y ∈ Y → (lab z = y ↔ (ph G z)⁻¹ * jy y ∈ G₂) := by
    intro z y hy
    constructor
    · rintro rfl; exact (hlab z).2
    · intro h; exact (hrep _ (hph z)).unique (hlab z) ⟨hy, h⟩
  have exponent_mul_label_eq_one : ∀ k ∈ G₂, ∀ z, lab (k • z) = lab z := by
    intro k hk z
    refine ((lab_iff (k • z) (lab z) (hlab z).1).2 ?_)
    rw [transporter_smul G hfr (hle hk), mul_inv_rev, inv_inv, mul_assoc]
    exact G₂.mul_mem hk (hlab z).2
  have key : ∀ z y, y ∈ Y → (lab ((jy y)⁻¹ • z) = y ↔ (ph G z)⁻¹ ∈ G₂) := by
    intro z y hy
    rw [lab_iff _ y hy, transporter_smul G hfr (G.inv_mem (hjy y hy)), inv_inv, mul_inv_rev]
    exact hn (jy y) (hjy y hy) _
  let g : ι → Z → W := fun y z => if lab z = y then f z else 0
  have hg : ∀ y, Inv G₂ (g y) := by
    intro y k hk z
    simp only [g, exponent_mul_label_eq_one k hk z, hf k hk z]
  have hsum : ∀ z, f z = -∑ y ∈ Y, (g y ((jy y)⁻¹ • z) - g y z) := by
    intro z
    have e1 : ∑ y ∈ Y, g y z = f z := by
      simp only [g]
      rw [Finset.sum_ite_eq, if_pos (hlab z).1]
    have e2 : ∑ y ∈ Y, g y ((jy y)⁻¹ • z) = 0 := by
      by_cases hb : (ph G z)⁻¹ ∈ G₂
      · rw [← h0 z]
        refine Finset.sum_congr rfl fun y hy => ?_
        simp only [g, if_pos ((key z y hy).2 hb)]
      · refine Finset.sum_eq_zero fun y hy => ?_
        simp only [g]
        rw [if_neg fun h => hb ((key z y hy).1 h)]
    rw [Finset.sum_sub_distrib, e2, e1]; abel
  have hmem : ∀ y ∈ Y, (fun z => g y ((jy y)⁻¹ • z) - g y z) ∈ Dif G₂ d := by
    intro y hy
    obtain ⟨t, ht, k, hk, e⟩ := hgen y hy
    have e' : (fun z => g y ((jy y)⁻¹ • z) - g y z) = fun z => g y (t⁻¹ • z) - g y z := by
      funext z
      rw [e, mul_inv_rev, mul_smul, hg y _ (G₂.inv_mem hk)]
    rw [e']
    exact (mono hn d hd ht).2 _ (hg y)
  have ef : f = -∑ y ∈ Y, (fun z => g y ((jy y)⁻¹ • z) - g y z) := by
    funext z
    rw [hsum z, Pi.neg_apply, Finset.sum_apply]
  rw [ef]
  exact neg_mem (sum_mem fun y hy => hmem y hy)
end
end FreeActionTraceKernel
end Classicality
end
end
section

open NormFunctor (GQ IwQ IwahoriPowerSubgroupPi diamondElementPi TaylorWilesLocalData₂)
open scoped Classical

noncomputable section
namespace Classicality
namespace CharacterPowerGenerators
section
variable {F : Type} [Field F] [NumberField F] {q m M : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {ϖ u : (i : Fin q) → (TameTaylorWilesSystems.Fv (w i))ˣ}

theorem chi_one (hT : ∀ i, TaylorWilesLocalData₂ M (ϖ i) (u i)) : NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u (1 : GQ w m) = 0 :=
  funext fun z => congrFun (NormFunctor.IwahoriCosetClasses.diagonalExponents_one (m := m) (hT z.1)) z.2

theorem chi_pow (hT : ∀ i, TaylorWilesLocalData₂ M (ϖ i) (u i)) {x : GQ w m} (hx : x ∈ IwQ w m) (k : ℕ) :
    NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u (x ^ k) = k • NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u x := by
  induction k with
  | zero => simp [chi_one hT]
  | succ k ih => rw [pow_succ, NormFunctor.IwahoriCosetClasses.diagonalExponentsPi_mul hT (pow_mem hx k) hx, ih, succ_nsmul]

theorem gen (hT : ∀ i, TaylorWilesLocalData₂ M (ϖ i) (u i)) (hM : 0 < M) (P : Fin q × Fin m → Prop) {g : GQ w m} (hg : g ∈ IwQ w m)
    (hP : ∀ z, P z ∨ NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u g z = 0) :
    ∃ t ∈ Submonoid.closure (diamondElementPi u '' {z | P z}), ∃ k ∈ IwahoriPowerSubgroupPi w m M, g = t * k := by
  have hiw : ∀ z, diamondElementPi u z ∈ IwQ w m := NormFunctor.AntitoneHeckeRelation.diamondElementPi_mem_iwahoriPi fun i => (hT i).unit
  have key : ∀ S : Finset (Fin q × Fin m), ∃ t ∈ Submonoid.closure (diamondElementPi u '' {z | P z}), t ∈ IwQ w m ∧
      NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u t = ∑ z ∈ S, (NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u g z).val • Pi.single z (1 : ZMod M) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, one_mem _, by simp [chi_one hT]⟩
    | insert a S ha ih =>
      obtain ⟨t, ht, hti, hc⟩ := ih
      refine ⟨diamondElementPi u a ^ (NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u g a).val * t, Submonoid.mul_mem _ ?_ ht, mul_mem (pow_mem (hiw a) _) hti, ?_⟩
      · rcases hP a with h | h
        · exact pow_mem (Submonoid.subset_closure (Set.mem_image_of_mem (diamondElementPi u) (show a ∈ {z | P z} from h))) _
        · rw [h, ZMod.val_zero, pow_zero]; exact one_mem _
      · rw [NormFunctor.IwahoriCosetClasses.diagonalExponentsPi_mul hT (pow_mem (hiw a) _) hti, chi_pow hT (hiw a), NormFunctor.IwahoriCosetClasses.diagonalExponentsPi_diamondElementPi hT, hc, Finset.sum_insert ha]
  obtain ⟨t, ht, hti, hc⟩ := key Finset.univ
  have : NeZero M := ⟨hM.ne'⟩
  have hsum : ∑ z, (NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u g z).val • Pi.single z (1 : ZMod M) = NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u g := by
    funext y
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  refine ⟨t, ht, t⁻¹ * g, ?_, (mul_inv_cancel_left t g).symm⟩
  rw [NormFunctor.IwahoriCosetClasses.iwahoriPowerSubgroupPi_iff hT (mul_mem (inv_mem hti) hg), NormFunctor.IwahoriCosetClasses.diagonalExponentsPi_mul hT (inv_mem hti) hg]
  have hinv : NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u t⁻¹ = -NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u t := by
    have e := NormFunctor.IwahoriCosetClasses.diagonalExponentsPi_mul hT (inv_mem hti) hti
    rw [inv_mul_cancel, chi_one hT] at e
    exact eq_neg_of_add_eq_zero_left e.symm
  rw [hinv, hc, hsum, neg_add_cancel]
end
end CharacterPowerGenerators
end Classicality
end
end
section

open IsDedekindDomain NumberField
open NormFunctor (GQ IwahoriPowerSubgroupPi HyperspecialFactorData)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace CommutingDoubleCosets
section
variable {F : Type} [Field F] [NumberField F] {m q : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {w₂ : Fin (q + q) → HeightOneSpectrum (𝓞 F)} {M : ℕ}

theorem commute_of_disjoint_blocks {a b : GQ w₂ m} (ha : ∀ i, a (Fin.castAdd q i) = 1) (hb : ∀ i, b (Fin.natAdd q i) = 1) : Commute a b := by
  show a * b = b * a
  funext k
  induction k using Fin.addCases with
  | left i => simp [ha]
  | right i => simp [hb]

theorem dc2 (e : GQ w m →* GQ w₂ m) (hnat : ∀ z i, e z (Fin.natAdd q i) = 1)
    (hsur : ∀ x : GQ w₂ m, ∃ z, ∀ i, e z (Fin.castAdd q i) = x (Fin.castAdd q i))
    (hk : ∀ z, z ∈ IwahoriPowerSubgroupPi w m M ↔ e z ∈ IwahoriPowerSubgroupPi w₂ m M) (einj : Function.Injective e)
    {𝒢 : Type} [Group 𝒢] {K₂ : Subgroup 𝒢} (D₂ : HyperspecialFactorData w₂ m 𝒢 K₂) (g : GQ w m) (Zs : Finset (GQ w m))
    (h1 : ∀ z ∈ Zs, ∃ c ∈ IwahoriPowerSubgroupPi w m M, ∃ c' ∈ IwahoriPowerSubgroupPi w m M, z = c * g * c')
    (h2 : ∀ c ∈ IwahoriPowerSubgroupPi w m M, ∃! z, z ∈ Zs ∧ z⁻¹ * (c * g) ∈ IwahoriPowerSubgroupPi w m M) :
    D₂.IsDoubleCosetList (IwahoriPowerSubgroupPi w₂ m M) (e g) ((Zs.map ⟨e, einj⟩).val.map D₂.j) := by
  refine ⟨Zs.map ⟨e, einj⟩, rfl, ?_, ?_⟩
  · intro z₂ hz₂
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hz₂
    obtain ⟨c, hc, c', hc', rfl⟩ := h1 z hz
    exact ⟨e c, (hk c).1 hc, e c', (hk c').1 hc', by simp [map_mul]⟩
  · intro c hc
    obtain ⟨z, hz⟩ := hsur c
    have hez : e z ∈ IwahoriPowerSubgroupPi w₂ m M := by
      have hc' := hc
      rw [Subgroup.mem_pi] at hc' ⊢
      intro k _
      induction k using Fin.addCases with
      | left i => rw [hz]; exact hc' _ trivial
      | right i => rw [hnat]; exact Subgroup.one_mem _
    have hzK : z ∈ IwahoriPowerSubgroupPi w m M := (hk z).2 hez
    have hrK : (e z)⁻¹ * c ∈ IwahoriPowerSubgroupPi w₂ m M := Subgroup.mul_mem _ (Subgroup.inv_mem _ hez) hc
    have hr1 : ∀ i, ((e z)⁻¹ * c) (Fin.castAdd q i) = 1 := fun i => by
      simp only [Pi.mul_apply, Pi.inv_apply, hz, inv_mul_cancel]
    have hcom : Commute ((e z)⁻¹ * c) (e g) := commute_of_disjoint_blocks hr1 (hnat g)
    have key : ∀ u, (e u)⁻¹ * (c * e g) = e (u⁻¹ * (z * g)) * ((e z)⁻¹ * c) := fun u => by
      rw [map_mul, map_mul, map_inv]
      calc (e u)⁻¹ * (c * e g) = (e u)⁻¹ * (e z * ((e z)⁻¹ * c) * e g) := by group
        _ = (e u)⁻¹ * (e z * (e g * ((e z)⁻¹ * c))) := by rw [mul_assoc (e z), hcom.eq]
        _ = _ := by group
    have hiff : ∀ u, (e u)⁻¹ * (c * e g) ∈ IwahoriPowerSubgroupPi w₂ m M ↔ u⁻¹ * (z * g) ∈ IwahoriPowerSubgroupPi w m M := fun u => by
      rw [key, Subgroup.mul_mem_cancel_right _ hrK, ← hk]
    obtain ⟨u, ⟨hu, hu2⟩, huniq⟩ := h2 z hzK
    refine ⟨e u, ⟨Finset.mem_map_of_mem _ hu, (hiff u).2 hu2⟩, ?_⟩
    rintro v ⟨hv, hv2⟩
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.1 hv
    have := huniq u' ⟨hu', (hiff u').1 hv2⟩
    rw [this]
    rfl

end
end CommutingDoubleCosets
end Classicality
end
end
