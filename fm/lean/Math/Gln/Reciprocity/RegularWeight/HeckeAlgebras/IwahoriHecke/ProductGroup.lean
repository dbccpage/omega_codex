import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.OperatorProducts
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.BruhatDecomposition
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.InvariantsModuloIdeals
section

open TameTaylorWilesSystems (cap)

noncomputable section
namespace NormFunctor
namespace HeckeRepresentativeGluing
section gen
variable {T 𝒢 N : Type} [CommRing T] [Group 𝒢] [AddCommGroup N] [Module T N] (ρ : Representation T 𝒢 N)

theorem mem_fix {J : Subgroup 𝒢} {x : N} : x ∈ fixedVectors₂ ρ J ↔ ∀ u ∈ J, ρ u x = x := by
  simp [fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

theorem mem_cap {U V : Subgroup 𝒢} {g : 𝒢} {k : U} : k ∈ cap U V g ↔ g⁻¹ * k * g ∈ V := by
  rw [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨v, hv, e⟩
    have : (k : 𝒢) = g * v * g⁻¹ := by simpa [MulAut.conj_apply] using e.symm
    simpa [this, mul_assoc] using hv
  · intro h
    exact ⟨_, h, by simp [MulAut.conj_apply, mul_assoc]⟩

theorem term_eq {U V : Subgroup 𝒢} {g : 𝒢} {x : N} (hx : x ∈ fixedVectors₂ ρ V) {k k' : U}
    (h : (k : U ⧸ cap U V g) = k') : ρ (k * g) x = ρ (k' * g) x := by
  have h1 := mem_cap.1 (QuotientGroup.eq.1 h)
  have h2 := (mem_fix ρ).1 hx _ h1
  have : (k' : 𝒢) * g = k * g * (g⁻¹ * ((k⁻¹ * k' : U) : 𝒢) * g) := by simp [mul_assoc]
  have h3 : ρ (k' * g) x = ρ (k * g) (ρ (g⁻¹ * ((k⁻¹ * k' : U) : 𝒢) * g) x) := by
    rw [← Module.End.mul_apply, ← map_mul, ← this]
  rw [h3, h2]

theorem hkG_eq_sum_of_bijective_representatives {U V : Subgroup 𝒢} {g : 𝒢} {x : N} (hx : x ∈ fixedVectors₂ ρ V) [Finite (U ⧸ cap U V g)]
    {I : Type} [Fintype I] (r : I → U) (hb : Function.Bijective fun i => (r i : U ⧸ cap U V g)) :
    hkG ρ U V g x = ∑ i, ρ (r i * g) x := by
  cases nonempty_fintype (U ⧸ cap U V g)
  rw [hkG, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  symm
  refine Fintype.sum_bijective _ hb _ _ fun i => ?_
  exact term_eq ρ hx (QuotientGroup.out_eq' _).symm

theorem hkG_eq_sum_of_section {U V : Subgroup 𝒢} {g : 𝒢} {x : N} (hx : x ∈ fixedVectors₂ ρ V) [Fintype (U ⧸ cap U V g)]
    (r : U ⧸ cap U V g → U) (hr : ∀ c, (r c : U ⧸ cap U V g) = c) :
    hkG ρ U V g x = ∑ c, ρ (r c * g) x := by
  have hb : Function.Bijective fun i => (r i : U ⧸ cap U V g) := by
    have : (fun i => (r i : U ⧸ cap U V g)) = id := funext hr
    rw [this]; exact Function.bijective_id
  exact hkG_eq_sum_of_bijective_representatives ρ hx r hb
end gen

section pi
variable {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)] (Ks : ∀ i, Subgroup (G i))

abbrev ProductOfSubgroups : Subgroup (∀ i, G i) := Subgroup.pi Set.univ Ks
variable {Ks}
theorem mem_Kp_iff_forall {k : ∀ i, G i} : k ∈ ProductOfSubgroups Ks ↔ ∀ i, k i ∈ Ks i := by simp [Subgroup.mem_pi]

theorem mem_cap_Kp_iff_forall_conj_mem {g : ∀ i, G i} {k : ProductOfSubgroups Ks} :
    k ∈ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) g ↔ ∀ j, (g j)⁻¹ * (k : ∀ i, G i) j * g j ∈ Ks j := by
  rw [mem_cap, mem_Kp_iff_forall]; rfl

def onI (i : ι) (k : ProductOfSubgroups Ks) : ProductOfSubgroups Ks := ⟨Pi.mulSingle i ((k : ∀ i, G i) i), mem_Kp_iff_forall.2 fun j => by
  by_cases e : j = i
  · subst e; simpa using mem_Kp_iff_forall.1 k.2 j
  · simp [Pi.mulSingle_eq_of_ne e, one_mem]⟩
def updateOneAt (i : ι) (k : ProductOfSubgroups Ks) : ProductOfSubgroups Ks := ⟨Function.update (k : ∀ i, G i) i 1, mem_Kp_iff_forall.2 fun j => by
  by_cases e : j = i
  · subst e; simp [one_mem]
  · simpa [Function.update_of_ne e] using mem_Kp_iff_forall.1 k.2 j⟩
def glue (i : ι) (k k' : ProductOfSubgroups Ks) : ProductOfSubgroups Ks := ⟨Function.update (k' : ∀ i, G i) i ((k : ∀ i, G i) i), mem_Kp_iff_forall.2 fun j => by
  by_cases e : j = i
  · subst e; simpa using mem_Kp_iff_forall.1 k.2 j
  · simpa [Function.update_of_ne e] using mem_Kp_iff_forall.1 k'.2 j⟩

theorem mk_onI_eq_mk_cap_mulSingle (i : ι) (h : G i) (k : ProductOfSubgroups Ks) :
    ((onI i k : ProductOfSubgroups Ks) : ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h)) = k := by
  refine QuotientGroup.eq.2 (mem_cap_Kp_iff_forall_conj_mem.2 fun j => ?_)
  by_cases e : j = i
  · subst e; simp [onI, one_mem]
  · simpa [onI, Pi.mulSingle_eq_of_ne e] using mem_Kp_iff_forall.1 k.2 j

theorem mk_updateOneAt_eq_mk (i : ι) {b : ∀ i, G i} (hb : b i = 1) (k : ProductOfSubgroups Ks) :
    ((updateOneAt i k : ProductOfSubgroups Ks) : ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) b) = k := by
  refine QuotientGroup.eq.2 (mem_cap_Kp_iff_forall_conj_mem.2 fun j => ?_)
  by_cases e : j = i
  · subst e; simpa [updateOneAt, hb] using mem_Kp_iff_forall.1 k.2 j
  · simp [updateOneAt, Function.update_of_ne e, one_mem]

theorem glue_bij (i : ι) (h : G i) {b : ∀ i, G i} (hb : b i = 1) :
    Function.Bijective fun p : (ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h)) × (ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) b) =>
      ((glue i p.1.out p.2.out : ProductOfSubgroups Ks) : ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h * b)) := by
  have ati : (Pi.mulSingle i h * b) i = h := by simp [hb]
  have atj : ∀ j, j ≠ i → (Pi.mulSingle i h * b) j = b j := fun j e => by simp [Pi.mulSingle_eq_of_ne e]
  constructor
  · rintro ⟨c, d⟩ ⟨c', d'⟩ e
    have E := mem_cap_Kp_iff_forall_conj_mem.1 (QuotientGroup.eq.1 e)
    have h1 : c = c' := by
      rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c']
      refine QuotientGroup.eq.2 (mem_cap_Kp_iff_forall_conj_mem.2 fun j => ?_)
      by_cases e : j = i
      · subst e
        have := E j
        rw [ati] at this
        simpa [glue] using this
      · simpa [Pi.mulSingle_eq_of_ne e] using
          mul_mem (inv_mem (mem_Kp_iff_forall.1 c.out.2 j)) (mem_Kp_iff_forall.1 c'.out.2 j)
    have h2 : d = d' := by
      rw [← QuotientGroup.out_eq' d, ← QuotientGroup.out_eq' d']
      refine QuotientGroup.eq.2 (mem_cap_Kp_iff_forall_conj_mem.2 fun j => ?_)
      by_cases e : j = i
      · subst e
        simpa [hb] using mul_mem (inv_mem (mem_Kp_iff_forall.1 d.out.2 j)) (mem_Kp_iff_forall.1 d'.out.2 j)
      · have := E j
        rw [atj j e] at this
        simpa [glue, Function.update_of_ne e] using this
    simp [h1, h2]
  · intro c
    induction c using QuotientGroup.induction_on with
    | H k =>
    refine ⟨((k : ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h)), (k : ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) b)), ?_⟩
    refine QuotientGroup.eq.2 (mem_cap_Kp_iff_forall_conj_mem.2 fun j => ?_)
    by_cases e : j = i
    · subst e
      have := mem_cap_Kp_iff_forall_conj_mem.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq'
        (k : ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle j h)))) j
      rw [ati]
      simpa [glue] using this
    · have := mem_cap_Kp_iff_forall_conj_mem.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq'
        (k : ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) b))) j
      rw [atj j e]
      simpa [glue, Function.update_of_ne e] using this

variable {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] (ρ : Representation T (∀ i, G i) N)

theorem hkG_product_formula_mulSingle (i : ι) (h : G i) {b : ∀ i, G i} (hb : b i = 1)
    [Finite (ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h))] [Finite (ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) b)]
    [Finite (ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h * b))] {x : N} (hx : x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks))
    (hax : hkG ρ (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h) x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks))
    (hbx : hkG ρ (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) b x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks)) :
    hkG ρ (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h * b) x =
        hkG ρ (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h) (hkG ρ (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) b x) ∧
      hkG ρ (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h * b) x =
        hkG ρ (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) b (hkG ρ (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h) x) := by
  cases nonempty_fintype (ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h))
  cases nonempty_fintype (ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) b)
  have A : ∀ y ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks), hkG ρ (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h) y =
      ∑ c : ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h), ρ (onI i c.out * Pi.mulSingle i h) y := fun y hy =>
    hkG_eq_sum_of_section ρ hy (fun c => onI i c.out) fun c => by rw [mk_onI_eq_mk_cap_mulSingle, QuotientGroup.out_eq']
  have B : ∀ y ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks), hkG ρ (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) b y =
      ∑ c : ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) b, ρ (updateOneAt i c.out * b) y := fun y hy =>
    hkG_eq_sum_of_section ρ hy (fun c => updateOneAt i c.out) fun c => by rw [mk_updateOneAt_eq_mk i hb, QuotientGroup.out_eq']
  have C := hkG_eq_sum_of_bijective_representatives ρ hx (fun p : (ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h)) × (ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) b) =>
    glue i p.1.out p.2.out) (glue_bij i h hb)
  have t1 : ∀ k k' : ProductOfSubgroups Ks, ((glue i k k' : ProductOfSubgroups Ks) : ∀ i, G i) * (Pi.mulSingle i h * b) =
      (onI i k * Pi.mulSingle i h) * (updateOneAt i k' * b) := fun k k' => by
    funext j
    by_cases e : j = i
    · subst e; simp [glue, onI, updateOneAt, hb]
    · simp [glue, onI, updateOneAt, Pi.mulSingle_eq_of_ne e, Function.update_of_ne e]
  have t2 : ∀ k k' : ProductOfSubgroups Ks, ((glue i k k' : ProductOfSubgroups Ks) : ∀ i, G i) * (Pi.mulSingle i h * b) =
      (updateOneAt i k' * b) * (onI i k * Pi.mulSingle i h) := fun k k' => by
    funext j
    by_cases e : j = i
    · subst e; simp [glue, onI, updateOneAt, hb]
    · simp [glue, onI, updateOneAt, Pi.mulSingle_eq_of_ne e, Function.update_of_ne e]
  constructor
  · rw [C, A _ hbx, B _ hx, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [t1, map_mul, Module.End.mul_apply]
  · rw [C, B _ hax, A _ hx, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [t2, map_mul, Module.End.mul_apply]
end pi
end HeckeRepresentativeGluing
end NormFunctor
end
end
section

open TameTaylorWilesSystems (cap)
open NormFunctor.HeckeRepresentativeGluing

noncomputable section
namespace NormFunctor
namespace TrivialComponentSubgroup
variable {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)] (Ks : ∀ i, Subgroup (G i))
variable {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] (ρ : Representation T (∀ i, G i) N)

def trivialAtSubgroup (i : ι) : Subgroup (∀ i, G i) := ProductOfSubgroups Ks ⊓ (Pi.evalMonoidHom G i).ker
variable {Ks}
omit [DecidableEq ι] in
theorem mem_trivialAtSubgroup_iff {i : ι} {k : ∀ i, G i} : k ∈ trivialAtSubgroup Ks i ↔ k ∈ ProductOfSubgroups Ks ∧ k i = 1 := by
  simp [trivialAtSubgroup, Subgroup.mem_inf, MonoidHom.mem_ker]

theorem mulSingle_comm_of_mem_trivialAtSubgroup {i : ι} (h : G i) {k : ∀ i, G i} (hk : k ∈ trivialAtSubgroup Ks i) :
    Pi.mulSingle i h * k = k * Pi.mulSingle i h := by
  funext j
  by_cases e : j = i
  · subst e; simp [(mem_trivialAtSubgroup_iff.1 hk).2]
  · simp [Pi.mulSingle_eq_of_ne e]

theorem mulSingle_mem_fixS_trivialAtSubgroup {i : ι} (h : G i) {x : N} (hx : x ∈ fixedVectors₂ ρ (trivialAtSubgroup Ks i)) :
    ρ (Pi.mulSingle i h) x ∈ fixedVectors₂ ρ (trivialAtSubgroup Ks i) := by
  refine (mem_fix ρ).2 fun k hk => ?_
  rw [← Module.End.mul_apply, ← map_mul, ← mulSingle_comm_of_mem_trivialAtSubgroup h hk, map_mul, Module.End.mul_apply,
    (mem_fix ρ).1 hx k hk]

variable (Ks) in
def factorRepOnFixedVectors (i : ι) : Representation T (G i) (fixedVectors₂ ρ (trivialAtSubgroup Ks i)) :=
  { toFun := fun h => (ρ (Pi.mulSingle i h)).restrict fun _ hx => mulSingle_mem_fixS_trivialAtSubgroup ρ h hx
    map_one' := by
      ext x
      simp
    map_mul' := fun a b => by
      ext x
      simp [Pi.mulSingle_mul, map_mul] }

theorem coe_factorRepOnFixedVectors (i : ι) (h : G i) (x : fixedVectors₂ ρ (trivialAtSubgroup Ks i)) :
    ((factorRepOnFixedVectors Ks ρ i h x : fixedVectors₂ ρ (trivialAtSubgroup Ks i)) : N) = ρ (Pi.mulSingle i h) x := rfl

def mulSingleInProductSubgroup (i : ι) (u : Ks i) : ProductOfSubgroups Ks := ⟨Pi.mulSingle i u, mem_Kp_iff_forall.2 fun j => by
  by_cases e : j = i
  · subst e; simp
  · simp [Pi.mulSingle_eq_of_ne e, one_mem]⟩

theorem fix_of_fix {i : ι} {x : fixedVectors₂ ρ (trivialAtSubgroup Ks i)} (hx : (x : N) ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks)) :
    x ∈ fixedVectors₂ (factorRepOnFixedVectors Ks ρ i) (Ks i) := by
  refine (mem_fix _).2 fun u hu => Subtype.ext ?_
  rw [coe_factorRepOnFixedVectors]
  exact (mem_fix ρ).1 hx _ (mulSingleInProductSubgroup i ⟨u, hu⟩).2

theorem fix_of_loc {i : ι} {x : fixedVectors₂ ρ (trivialAtSubgroup Ks i)} (hx : x ∈ fixedVectors₂ (factorRepOnFixedVectors Ks ρ i) (Ks i)) :
    (x : N) ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks) := by
  refine (mem_fix ρ).2 fun k hk => ?_
  have e : k = Pi.mulSingle i (k i) * Function.update k i 1 := by
    funext j
    by_cases e : j = i
    · subst e; simp
    · simp [Pi.mulSingle_eq_of_ne e, Function.update_of_ne e]
  have h1 : Function.update k i 1 ∈ trivialAtSubgroup Ks i := mem_trivialAtSubgroup_iff.2 ⟨(updateOneAt i ⟨k, hk⟩).2, by simp⟩
  have h2 := congrArg Subtype.val ((mem_fix _).1 hx (k i) (mem_Kp_iff_forall.1 hk i))
  rw [coe_factorRepOnFixedVectors] at h2
  rw [e, map_mul, Module.End.mul_apply, (mem_fix ρ).1 x.2 _ h1]
  simpa using h2

theorem emb_inj (i : ι) (h : G i) : Function.Injective fun c : Ks i ⧸ cap (Ks i) (Ks i) h =>
    ((mulSingleInProductSubgroup i c.out : ProductOfSubgroups Ks) : ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h)) := by
  intro c c' e
  have E := mem_cap_Kp_iff_forall_conj_mem.1 (QuotientGroup.eq.1 e) i
  rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c']
  refine QuotientGroup.eq.2 (mem_cap.2 ?_)
  simpa [mulSingleInProductSubgroup] using E

theorem emb_surj (i : ι) (h : G i) : Function.Surjective fun c : Ks i ⧸ cap (Ks i) (Ks i) h =>
    ((mulSingleInProductSubgroup i c.out : ProductOfSubgroups Ks) : ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h)) := by
  intro c
  induction c using QuotientGroup.induction_on with
  | H k =>
  refine ⟨((⟨(k : ∀ i, G i) i, mem_Kp_iff_forall.1 k.2 i⟩ : Ks i) : Ks i ⧸ cap (Ks i) (Ks i) h), ?_⟩
  refine QuotientGroup.eq.2 (mem_cap_Kp_iff_forall_conj_mem.2 fun j => ?_)
  by_cases e : j = i
  · subst e
    have := mem_cap.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq'
      ((⟨(k : ∀ i, G i) j, mem_Kp_iff_forall.1 k.2 j⟩ : Ks j) : Ks j ⧸ cap (Ks j) (Ks j) h)))
    simpa [mulSingleInProductSubgroup] using this
  · simpa [mulSingleInProductSubgroup, Pi.mulSingle_eq_of_ne e] using mem_Kp_iff_forall.1 k.2 j

theorem fin_loc (i : ι) (h : G i) [Finite (ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h))] :
    Finite (Ks i ⧸ cap (Ks i) (Ks i) h) := Finite.of_injective _ (emb_inj i h)

theorem coe_hkG_factorRepOnFixedVectors (i : ι) (h : G i) [Finite (ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h))]
    (x : fixedVectors₂ ρ (trivialAtSubgroup Ks i)) (hx : (x : N) ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks)) :
    ((hkG (factorRepOnFixedVectors Ks ρ i) (Ks i) (Ks i) h x : fixedVectors₂ ρ (trivialAtSubgroup Ks i)) : N) =
      hkG ρ (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h) x := by
  have := fin_loc (Ks := Ks) i h
  cases nonempty_fintype (Ks i ⧸ cap (Ks i) (Ks i) h)
  rw [hkG_eq_sum_of_bijective_representatives ρ hx (fun c : Ks i ⧸ cap (Ks i) (Ks i) h => mulSingleInProductSubgroup i c.out) ⟨emb_inj i h, emb_surj i h⟩,
    hkG, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [coe_factorRepOnFixedVectors, Pi.mulSingle_mul]
  rfl

theorem nrm_loc {L L' : Type} (i : ι) (M : ℕ) (e : L → G i) (E : L' → ∀ i, G i) (f : L → L')
    (hE : ∀ l, E (f l) = Pi.mulSingle i (e l)) {z : fixedVectors₂ ρ (trivialAtSubgroup Ks i)}
    (hz : z ∈ ratioNormSpan (factorRepOnFixedVectors Ks ρ i) (Ks i) M e) : (z : N) ∈ ratioNormSpan ρ (ProductOfSubgroups Ks) M E := by
  have : ratioNormSpan (factorRepOnFixedVectors Ks ρ i) (Ks i) M e ≤ (ratioNormSpan ρ (ProductOfSubgroups Ks) M E).comap (fixedVectors₂ ρ (trivialAtSubgroup Ks i)).subtype := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, l', y, hy, rfl⟩
    refine Submodule.subset_span ⟨f l, f l', y, fix_of_loc ρ hy, ?_⟩
    simp only [Submodule.subtype_apply]
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coe_factorRepOnFixedVectors, hE, hE]
    simp [Pi.mulSingle_mul, Pi.mulSingle_pow, Pi.mulSingle_inv]
  exact this hz

theorem loc_of {L L' : Type} (i : ι) (M : ℕ) (e : L → G i) (E : L' → ∀ i, G i) (f : L → L')
    (hE : ∀ l, E (f l) = Pi.mulSingle i (e l)) (h h' : G i)
    [Finite (ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h))]
    [Finite (ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h'))]
    [Finite (ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i (h * h')))] {x : N} (hx : x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks))
    (hf : hkG ρ (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h') x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks))
    (H : ∀ x' ∈ fixedVectors₂ (factorRepOnFixedVectors Ks ρ i) (Ks i), hkG (factorRepOnFixedVectors Ks ρ i) (Ks i) (Ks i) h (hkG (factorRepOnFixedVectors Ks ρ i) (Ks i) (Ks i) h' x') -
      hkG (factorRepOnFixedVectors Ks ρ i) (Ks i) (Ks i) (h * h') x' ∈ ratioNormSpan (factorRepOnFixedVectors Ks ρ i) (Ks i) M e) :
    hkG ρ (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h) (hkG ρ (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i h') x) -
      hkG ρ (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) (Pi.mulSingle i (h * h')) x ∈ ratioNormSpan ρ (ProductOfSubgroups Ks) M E := by
  have ho : x ∈ fixedVectors₂ ρ (trivialAtSubgroup Ks i) := (mem_fix ρ).2 fun k hk => (mem_fix ρ).1 hx k (mem_trivialAtSubgroup_iff.1 hk).1
  have h1 := coe_hkG_factorRepOnFixedVectors ρ i h' ⟨x, ho⟩ hx
  have h2 := coe_hkG_factorRepOnFixedVectors ρ i (h * h') ⟨x, ho⟩ hx
  have h3 := coe_hkG_factorRepOnFixedVectors ρ i h (hkG (factorRepOnFixedVectors Ks ρ i) (Ks i) (Ks i) h' ⟨x, ho⟩) (by rw [h1]; exact hf)
  have := nrm_loc ρ i M e E f hE (H ⟨x, ho⟩ (fix_of_fix ρ hx))
  rw [Submodule.coe_sub, h3, h2, h1] at this
  exact this
end TrivialComponentSubgroup
end NormFunctor
end
end
section

open TameTaylorWilesSystems (cap)
open NormFunctor.HeckeRepresentativeGluing

noncomputable section
namespace NormFunctor
namespace ProductHeckeRelations
variable {ι L : Type} [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)] (Ks : ∀ i, Subgroup (G i))
variable {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] (ρ : Representation T (∀ i, G i) N)

abbrev productHeckeOp (g : ∀ i, G i) : Module.End T N := hkG ρ (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) g

structure Data (M : ℕ) (δ : L → ∀ i, G i) (Mo : ∀ i, G i → Prop) : Prop where
  pos : L → 0 < M
  monoidOneMem : ∀ i, Mo i 1
  monoidMulMem : ∀ i a b, Mo i a → Mo i b → Mo i (a * b)
  fin : ∀ g, Finite (ProductOfSubgroups Ks ⧸ cap (ProductOfSubgroups Ks) (ProductOfSubgroups Ks) g)
  fix : ∀ g, ∀ x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks), productHeckeOp Ks ρ g x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks)
  one : ∀ x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks), productHeckeOp Ks ρ 1 x = x
  pow : ∀ z, δ z ^ M ∈ ProductOfSubgroups Ks
  dia : ∀ x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks), ∀ z, productHeckeOp Ks ρ (δ z) x = ρ (δ z) x
  left : ∀ x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks), ∀ g z, ρ (δ z) (productHeckeOp Ks ρ g x) = productHeckeOp Ks ρ (δ z * g) x
  right : ∀ x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks), ∀ g z, productHeckeOp Ks ρ g (ρ (δ z) x) = productHeckeOp Ks ρ (g * δ z) x
  perm : ∀ g : ∀ i, G i, (∀ i, Mo i (g i)) → ∀ z, ∃ z', g * δ z = δ z' * g
  loc : ∀ i (h h' : G i), Mo i h → Mo i h' → ∀ x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks),
    productHeckeOp Ks ρ (Pi.mulSingle i h) (productHeckeOp Ks ρ (Pi.mulSingle i h') x) - productHeckeOp Ks ρ (Pi.mulSingle i (h * h')) x ∈
      ratioNormSpan ρ (ProductOfSubgroups Ks) M δ

variable {Ks ρ} {M : ℕ} {δ : L → ∀ i, G i} {Mo : ∀ i, G i → Prop} (D : Data Ks ρ M δ Mo)
include D

theorem delta_apply_mem_fixS {x : N} (hx : x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks)) (z : L) : ρ (δ z) x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks) := by
  rw [← D.dia x hx]; exact D.fix _ x hx

theorem pow_fix {x : N} (hx : x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks)) (z : L) (n : ℕ) : ρ (δ z ^ n) x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply]
    exact delta_apply_mem_fixS D ih z

theorem inv_eq {x : N} (hx : x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks)) (z : L) : ρ (δ z)⁻¹ x = ρ (δ z ^ (M - 1)) x := by
  have e : (δ z)⁻¹ = δ z ^ (M - 1) * (δ z ^ M)⁻¹ := by
    obtain ⟨n, hn⟩ : ∃ n, M = n + 1 := ⟨M - 1, by have := D.pos z; omega⟩
    subst hn
    rw [Nat.add_sub_cancel, pow_succ', mul_inv_rev, mul_inv_cancel_left]
  rw [e, map_mul, Module.End.mul_apply, (mem_fix ρ).1 hx _ (inv_mem (D.pow z))]

theorem inv_fix {x : N} (hx : x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks)) (z : L) : ρ (δ z)⁻¹ x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks) := by
  rw [inv_eq D hx]; exact pow_fix D hx z _

omit D in
theorem rho_inv (z : L) (y : N) : ρ (δ z) (ρ (δ z)⁻¹ y) = y := by
  rw [← Module.End.mul_apply, ← map_mul]; simp

theorem productHeckeOp_delta_swap {c : ∀ i, G i} {z z' : L} (e : c * δ z = δ z' * c) {y : N} (hy : y ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks)) :
    productHeckeOp Ks ρ c (ρ (δ z) y) = ρ (δ z') (productHeckeOp Ks ρ c y) := by
  rw [D.right y hy, D.left y hy, e]

theorem swap_inv {c : ∀ i, G i} {z z' : L} (e : c * δ z = δ z' * c) {y : N} (hy : y ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks)) :
    productHeckeOp Ks ρ c (ρ (δ z)⁻¹ y) = ρ (δ z')⁻¹ (productHeckeOp Ks ρ c y) := by
  have h := productHeckeOp_delta_swap D e (inv_fix D hy z)
  rw [rho_inv] at h
  have key : ∀ w : N, ρ (δ z')⁻¹ (ρ (δ z') w) = w := fun w => by
    rw [← Module.End.mul_apply, ← map_mul]; simp
  conv_rhs => rw [h, key]

theorem swap_pow {c : ∀ i, G i} {a b a' b' : L} (e : c * δ a = δ a' * c) (e' : c * δ b = δ b' * c) (n : ℕ) :
    ∀ {y : N}, y ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks) → ρ ((δ a * (δ b)⁻¹) ^ n) y ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks) ∧
      productHeckeOp Ks ρ c (ρ ((δ a * (δ b)⁻¹) ^ n) y) = ρ ((δ a' * (δ b')⁻¹) ^ n) (productHeckeOp Ks ρ c y) := by
  induction n with
  | zero => intro y hy; simpa using hy
  | succ n ih =>
    intro y hy
    have h1 : ρ (δ a * (δ b)⁻¹) y = ρ (δ a) (ρ (δ b)⁻¹ y) := by rw [map_mul, Module.End.mul_apply]
    have h2 := inv_fix D hy b
    have h3 : ρ (δ a * (δ b)⁻¹) y ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks) := by rw [h1]; exact delta_apply_mem_fixS D h2 a
    have h4 : productHeckeOp Ks ρ c (ρ (δ a * (δ b)⁻¹) y) = ρ (δ a' * (δ b')⁻¹) (productHeckeOp Ks ρ c y) := by
      rw [h1, productHeckeOp_delta_swap D e h2, swap_inv D e' hy, map_mul, Module.End.mul_apply]
    obtain ⟨h5, h6⟩ := ih h3
    have e1 : ρ ((δ a * (δ b)⁻¹) ^ n * (δ a * (δ b)⁻¹)) y = ρ ((δ a * (δ b)⁻¹) ^ n) (ρ (δ a * (δ b)⁻¹) y) := by
      rw [map_mul, Module.End.mul_apply]
    have e2 : ∀ w : N, ρ ((δ a' * (δ b')⁻¹) ^ n * (δ a' * (δ b')⁻¹)) w =
        ρ ((δ a' * (δ b')⁻¹) ^ n) (ρ (δ a' * (δ b')⁻¹) w) := fun w => by
      rw [map_mul, Module.End.mul_apply]
    rw [pow_succ, pow_succ, e1, e2]
    exact ⟨h5, by rw [h6, h4]⟩

theorem stab {c : ∀ i, G i} (hc : ∀ i, Mo i (c i)) {z : N} (hz : z ∈ ratioNormSpan ρ (ProductOfSubgroups Ks) M δ) :
    productHeckeOp Ks ρ c z ∈ ratioNormSpan ρ (ProductOfSubgroups Ks) M δ := by
  have : ratioNormSpan ρ (ProductOfSubgroups Ks) M δ ≤ (ratioNormSpan ρ (ProductOfSubgroups Ks) M δ).comap (productHeckeOp Ks ρ c) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, l', y, hy, rfl⟩
    obtain ⟨a', ha⟩ := D.perm c hc l
    obtain ⟨b', hb⟩ := D.perm c hc l'
    refine Submodule.subset_span ⟨a', b', productHeckeOp Ks ρ c y, D.fix c y hy, ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun n _ => (swap_pow D ha hb n hy).2
  exact this hz

def piecewiseOne (S : Finset ι) (g : ∀ i, G i) : ∀ i, G i := fun i => if i ∈ S then g i else 1

omit D in
theorem piecewiseOne_insert {S : Finset ι} {i : ι} (hi : i ∉ S) (g : ∀ i, G i) :
    piecewiseOne (insert i S) g = Pi.mulSingle i (g i) * piecewiseOne S g := by
  funext j
  by_cases e : j = i
  · subst e; simp [piecewiseOne, hi]
  · simp [piecewiseOne, e]

omit D in
theorem piecewiseOne_apply_of_notMem {S : Finset ι} {i : ι} (hi : i ∉ S) (g : ∀ i, G i) : piecewiseOne S g i = 1 := by simp [piecewiseOne, hi]

theorem mo_piecewiseOne {g : ∀ i, G i} (hg : ∀ i, Mo i (g i)) (S : Finset ι) (i : ι) : Mo i (piecewiseOne S g i) := by
  by_cases h : i ∈ S
  · simpa [piecewiseOne, h] using hg i
  · simpa [piecewiseOne, h] using D.monoidOneMem i

theorem mo_mulSingle_apply {i : ι} {h : G i} (hh : Mo i h) (j : ι) : Mo j (Pi.mulSingle i h j) := by
  by_cases e : j = i
  · subst e; simpa using hh
  · simpa [Pi.mulSingle_eq_of_ne e] using D.monoidOneMem j

theorem productHeckeOp_piecewiseOne_mul_sub_mem_nrmS {g g' : ∀ i, G i} (hg : ∀ i, Mo i (g i)) (hg' : ∀ i, Mo i (g' i)) (S : Finset ι) :
    ∀ x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks), productHeckeOp Ks ρ (piecewiseOne S g) (productHeckeOp Ks ρ (piecewiseOne S g') x) - productHeckeOp Ks ρ (piecewiseOne S (g * g')) x ∈
      ratioNormSpan ρ (ProductOfSubgroups Ks) M δ := by
  have F := D.fin
  induction S using Finset.induction_on with
  | empty =>
    intro x hx
    have e : ∀ f : ∀ i, G i, piecewiseOne ∅ f = 1 := fun f => by funext j; simp [piecewiseOne]
    rw [e, e, e, D.one x hx, D.one x hx, sub_self]
    exact zero_mem _
  | insert i S hi ih =>
    intro x hx
    have mulF : ∀ (h : G i) {b : ∀ i, G i}, b i = 1 → ∀ y ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks),
        productHeckeOp Ks ρ (Pi.mulSingle i h * b) y = productHeckeOp Ks ρ (Pi.mulSingle i h) (productHeckeOp Ks ρ b y) ∧
        productHeckeOp Ks ρ (Pi.mulSingle i h * b) y = productHeckeOp Ks ρ b (productHeckeOp Ks ρ (Pi.mulSingle i h) y) :=
      fun h b hb y hy => HeckeRepresentativeGluing.hkG_product_formula_mulSingle ρ i h hb hy (D.fix _ y hy) (D.fix _ y hy)
    set b := piecewiseOne S g
    set b' := piecewiseOne S g'
    have hb : b i = 1 := piecewiseOne_apply_of_notMem hi g
    have hb' : b' i = 1 := piecewiseOne_apply_of_notMem hi g'
    have hB : piecewiseOne S (g * g') i = 1 := piecewiseOne_apply_of_notMem hi (g * g')
    have fb' := D.fix b' x hx
    have fbb := D.fix b _ fb'
    have fB := D.fix (piecewiseOne S (g * g')) x hx
    rw [piecewiseOne_insert hi, piecewiseOne_insert hi, piecewiseOne_insert hi]
    rw [(mulF (g' i) hb' x hx).1, (mulF (g i) hb _ (D.fix _ _ fb')).1,
      ← (mulF (g' i) hb _ fb').2, (mulF (g' i) hb _ fb').1, (mulF ((g * g') i) hB x hx).1]
    have e1 := D.loc i (g i) (g' i) (hg i) (hg' i) _ fbb
    have e2 := stab D (mo_mulSingle_apply D (D.monoidMulMem i _ _ (hg i) (hg' i))) (ih x hx)
    rw [map_sub] at e2
    have := add_mem e1 e2
    simpa [Pi.mul_apply] using this

theorem rel_all [Fintype ι] {g g' : ∀ i, G i} (hg : ∀ i, Mo i (g i)) (hg' : ∀ i, Mo i (g' i)) {x : N}
    (hx : x ∈ fixedVectors₂ ρ (ProductOfSubgroups Ks)) : productHeckeOp Ks ρ g (productHeckeOp Ks ρ g' x) - productHeckeOp Ks ρ (g * g') x ∈ ratioNormSpan ρ (ProductOfSubgroups Ks) M δ := by
  have e : ∀ f : ∀ i, G i, piecewiseOne Finset.univ f = f := fun f => by funext j; simp [piecewiseOne]
  simpa [e] using productHeckeOp_piecewiseOne_mul_sub_mem_nrmS D hg hg' Finset.univ x hx
end ProductHeckeRelations
end NormFunctor
end
end
section

open scoped NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv Mon uniformiserDiagonal₂ diagonalPowerOnSet)
open NormFunctor.HeckeRepresentativeGluing NormFunctor.TrivialComponentSubgroup NormFunctor.ProductHeckeRelations

noncomputable section
namespace NormFunctor
namespace ProductHeckeOperators
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m : ℕ}

theorem mon_one : Mon (1 : Gv v m) :=
  ⟨1, fun i j h => by
    have h' : i ≠ j := h
    exact Matrix.one_apply_ne h'⟩

theorem mon_mul {a b : Gv v m} (ha : Mon a) (hb : Mon b) : Mon (a * b) := by
  obtain ⟨π, hπ⟩ := ha
  obtain ⟨π', hπ'⟩ := hb
  refine ⟨π * π', fun i j h => ?_⟩
  rw [Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases e : k = π' j
  · subst e; rw [hπ i _ h, zero_mul]
  · rw [hπ' k j e, mul_zero]

theorem mul_diagonalUnitAt_of_monomial {g : Gv v m} {π : Equiv.Perm (Fin m)} (hπ : ∀ i j, i ≠ π j → g.val i j = 0) (u : (Fv v)ˣ)
    (l : Fin m) : g * diagonalUnitAt u l = diagonalUnitAt u (π l) * g := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  by_cases e : i = π j
  · subst e
    simp [diagonalUnitAt, diagonalPowerOnSet, uniformiserDiagonal₂, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  · simp [diagonalUnitAt, diagonalPowerOnSet, uniformiserDiagonal₂, Matrix.mul_diagonal, Matrix.diagonal_mul, hπ i j e]

variable {q : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}

theorem mon_pi {g : GQ w m} (hg : ∀ i, Mon (g i)) (u : ∀ i, (Fv (w i))ˣ) (z : Fin q × Fin m) :
    ∃ z', g * diamondElementPi u z = diamondElementPi u z' * g := by
  obtain ⟨i, l⟩ := z
  obtain ⟨π, hπ⟩ := hg i
  refine ⟨(i, π l), ?_⟩
  funext j
  by_cases e : j = i
  · subst e; simpa [diamondElementPi] using mul_diagonalUnitAt_of_monomial hπ (u j) l
  · simp [diamondElementPi, Pi.mulSingle_eq_of_ne e]

theorem pos_of {M : ℕ} {ϖ u : (Fv v)ˣ} (h : TaylorWilesLocalData₂ M ϖ u) : 0 < M := by
  rcases Nat.eq_zero_or_pos M with rfl | h0
  · have h1 := Nat.eq_zero_of_zero_dvd h.dvd
    have h2 : Ideal.absNorm v.asIdeal ≠ 0 := fun e => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    have h3 : Ideal.absNorm v.asIdeal ≠ 1 := fun e => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)
    omega
  · exact h0
end ProductHeckeOperators

namespace C
theorem hManyM (h : ProPIwahoriHeckeModNormsOnePlace) (h' : HExact) : ProPIwahoriHeckeModNormsManyPlaces := by
  intro F _ _ q w m M ϖ u T N _ _ _ ρ hT hm g g' hg hg' x hx
  obtain ⟨H1, H2, H3⟩ := h' F q w m M ϖ u T N ρ hT hm
  have HK := H1 (IwahoriPowerSubgroupPi w m M) (Or.inr (Or.inr rfl)) (IwahoriPowerSubgroupPi w m M) (Or.inr (Or.inr rfl))
  have D : ProductHeckeRelations.Data (fun i => IwahoriPowerSubgroup (w i) m M) ρ M (diamondElementPi u) (fun _ g => Mon g) :=
    { pos := fun z => ProductHeckeOperators.pos_of (hT z.1)
      monoidOneMem := fun _ => ProductHeckeOperators.mon_one
      monoidMulMem := fun _ _ _ => ProductHeckeOperators.mon_mul
      fin := fun g => (HK g).1
      fix := fun g x hx => (HK g).2 x hx
      one := fun x hx => (H3 x hx).1
      pow := fun z => (H2 z).1
      dia := fun x hx z => (H3 x hx).2.1 z
      left := fun x hx g z => ((H3 x hx).2.2.1 g z).1
      right := fun x hx g z => ((H3 x hx).2.2.1 g z).2
      perm := fun g hg z => ProductHeckeOperators.mon_pi hg u z
      loc := fun i a b ha hb x hx => by
        haveI := (HK (Pi.mulSingle i a)).1
        haveI := (HK (Pi.mulSingle i b)).1
        haveI := (HK (Pi.mulSingle i (a * b))).1
        exact TrivialComponentSubgroup.loc_of ρ i M (diagonalUnitAt (u i)) (diamondElementPi u) (fun l => (i, l)) (fun l => rfl) a b hx
          ((HK _).2 x hx)
          fun x' hx' => h F (w i) m M (ϖ i) (u i) T _ _ (hT i) hm a b ha hb x' hx' }
  exact ProductHeckeRelations.rel_all D hg hg' hx
end C
end NormFunctor
end
end
section

open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.CoefficientFunctionIso
open NormFunctor.FixedSubmoduleDiagonalResidue NormFunctor.CoinducedFixedVectors NormFunctor.CharacterTraceInvariance

variable {𝒢 : Type} [Group 𝒢] {Δ : Type} [AddCommGroup Δ] [Fintype Δ]
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] {ρ : Representation T 𝒢 N}
  {A : Type} [CommRing A] {a : A →+* T} {K : Subgroup 𝒢} {κ : Type} {e : N ≃+ (K → κ → A)}
  (he : CoHyp ρ a e) {I K1 : Subgroup 𝒢} (hIK : I ≤ K) {χ : 𝒢 → Δ} (hχ : IsSurjectiveHomWithKernel I K1 χ)

def toFn (hIK : I ≤ K) (hχ : IsSurjectiveHomWithKernel I K1 χ) (x : N) (p : (K ⧸ I.subgroupOf K) × κ) : AddMonoidAlgebra A Δ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun δ => e x (p.1.out * quotientHomSectionIn hIK hχ (-δ)) p.2)

theorem toFn_coeff (x : N) (p : (K ⧸ I.subgroupOf K) × κ) (δ : Δ) :
    (toFn (e := e) hIK hχ x p).coeff δ = e x (p.1.out * quotientHomSectionIn hIK hχ (-δ)) p.2 := by
  simp [toFn, AddMonoidAlgebra.coeff_ofCoeff]

include he hIK hχ

theorem iso_ex : ∃ (κ' : Type) (E : fixedVectors₂ ρ K1 ≃+ (κ' → AddMonoidAlgebra A Δ)),
    (∀ c x, E (a c • x) = c • E x) ∧ ∀ (h : 𝒢), h ∈ I → ∀ (x x' : fixedVectors₂ ρ K1), (x' : N) = ρ h x →
      E x' = (AddMonoidAlgebra.single (χ h) 1 : AddMonoidAlgebra A Δ) • E x := by
  let f : fixedVectors₂ ρ K1 →+ ((K ⧸ I.subgroupOf K) × κ → AddMonoidAlgebra A Δ) :=
    { toFun := fun x => toFn (e := e) hIK hχ (x : N)
      map_zero' := by
        funext p; refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun δ => ?_)
        rw [toFn_coeff]; simp
      map_add' := fun x x' => by
        funext p; refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun δ => ?_)
        rw [Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, toFn_coeff, toFn_coeff, toFn_coeff]
        simp }
  have hK1 : K1 ≤ K := hχ.subI.trans hIK
  have hinj : Function.Injective f := by
    intro x x' hxx
    refine Subtype.ext (e.injective (funext fun y => ?_))
    rw [point he hIK hχ x.2, point he hIK hχ x'.2]
    funext k
    have := congrArg (fun F => (F (QuotientGroup.mk y, k)).coeff (-cosetPosition I χ y)) hxx
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toFn_coeff, neg_neg] at this
    exact this
  have hsurj : Function.Surjective f := by
    intro F
    have hx : e.symm (fun y k => (F (QuotientGroup.mk y, k)).coeff (-cosetPosition I χ y)) ∈ fixedVectors₂ ρ K1 :=
      fix_of he hK1 _ fun y j hj => by
        rw [cosetPosition_mul hIK hχ y j (hχ.subI hj), (hχ.kerH _ (hχ.subI hj)).1 hj, add_zero,
          QuotientGroup.mk_mul_of_mem _ ((Subgroup.mem_subgroupOf).2 (hχ.subI hj))]
    refine ⟨⟨_, hx⟩, funext fun p => AddMonoidAlgebra.coeff_injective (Finsupp.ext fun δ => ?_)⟩
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toFn_coeff, e.apply_symm_apply, mk_sec hIK hχ,
      cosetPosition_out_mul_section hIK hχ, neg_neg]
  refine ⟨(K ⧸ I.subgroupOf K) × κ, AddEquiv.ofBijective f ⟨hinj, hsurj⟩, fun c x => ?_, fun h hh x x' hx' => ?_⟩
  · funext p; refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun δ => ?_)
    change (toFn (e := e) hIK hχ ((a c • x : fixedVectors₂ ρ K1) : N) p).coeff δ =
      (c • toFn (e := e) hIK hχ (x : N) p).coeff δ
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, toFn_coeff, toFn_coeff, Submodule.coe_smul, he.smul]
    rfl
  · funext p; refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun δ => ?_)
    change (toFn (e := e) hIK hχ (x' : N) p).coeff δ =
      (AddMonoidAlgebra.single (χ h) 1 * toFn (e := e) hIK hχ (x : N) p).coeff δ
    rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, toFn_coeff, toFn_coeff, hx']
    have := he.actK ⟨h, hIK hh⟩ (x : N) (p.1.out * quotientHomSectionIn hIK hχ (-δ))
    simp only at this
    rw [this]
    refine congrFun (same he hIK hχ x.2 _ _ ?_ ?_) p.2
    · simp only [quotientHomSectionIn, mul_inv_rev, Subgroup.coe_mul, InvMemClass.coe_inv, mul_assoc, inv_mul_cancel_left]
      exact I.mul_mem (I.inv_mem (sec_mem hχ _)) (I.mul_mem (sec_mem hχ _) hh)
    · simp only [quotientHomSectionIn, mul_inv_rev, Subgroup.coe_mul, InvMemClass.coe_inv, mul_assoc, inv_mul_cancel_left]
      rw [hχ.addH _ (I.inv_mem (sec_mem hχ _)) _ (I.mul_mem (sec_mem hχ _) hh), hχ.addH _ (sec_mem hχ _) _ hh,
        chi_inv hχ (sec_mem hχ _), sec_chi hχ, sec_chi hχ]
      abel

end NormFunctor.CoefficientFunctionIso
end
end
section

open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.ParahoricLineConstancy
open NormFunctor.FixedSubmoduleDiagonalResidue NormFunctor.CoinducedFixedVectors

variable {𝒢 : Type} [Group 𝒢] {K I P : Subgroup 𝒢} {s : 𝒢}

structure IsRankOneBruhatDecomposition (K I P : Subgroup 𝒢) (s : 𝒢) : Prop where
  iwahori_le_parahoric : I ≤ P
  parahoric_le_maximal : P ≤ K
  memP : s ∈ P
  nmem : s ∉ I
  decP : ∀ p ∈ P, p ∉ I → ∃ c ∈ I, s⁻¹ * (c⁻¹ * p) ∈ I

section line
variable (hL : IsRankOneBruhatDecomposition K I P s)
include hL

def bruhatCellCosetMap (o : Option (I ⧸ TameTaylorWilesSystems.cap I I s)) : P ⧸ I.subgroupOf P :=
  match o with
  | none => QuotientGroup.mk 1
  | some c => QuotientGroup.mk ⟨(c.out : 𝒢) * s, P.mul_mem (hL.iwahori_le_parahoric c.out.2) hL.memP⟩

theorem bruhatCellCosetMap_bijective : Function.Bijective (bruhatCellCosetMap hL) := by
  constructor
  · have key : ∀ c : I ⧸ TameTaylorWilesSystems.cap I I s, bruhatCellCosetMap hL none ≠ bruhatCellCosetMap hL (some c) := by
      intro c h
      have := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 h)
      simp only [inv_one, one_mul] at this
      exact hL.nmem (by simpa using I.mul_mem (I.inv_mem c.out.2) this)
    rintro (_ | c) (_ | c') h
    · rfl
    · exact absurd h (key c')
    · exact absurd h.symm (key c)
    · have := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 h)
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv, mul_inv_rev] at this
      congr 1
      rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c']
      refine QuotientGroup.eq.2 (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.2 ?_)
      simpa [mul_assoc] using this
  · intro p
    by_cases hp : (p.out : 𝒢) ∈ I
    · refine ⟨none, ?_⟩
      rw [← QuotientGroup.out_eq' p]
      exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (by simpa using hp))
    · obtain ⟨c, hc, hcp⟩ := hL.decP _ p.out.2 hp
      refine ⟨some (QuotientGroup.mk ⟨c, hc⟩), ?_⟩
      rw [← QuotientGroup.out_eq' p]
      obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul (TameTaylorWilesSystems.cap I I s) (⟨c, hc⟩ : I)
      have hj' := TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.1 j.2
      refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
      simp only [bruhatCellCosetMap, Subgroup.coe_mul, InvMemClass.coe_inv, hj, mul_inv_rev]
      have e1 : (s⁻¹ * ((j : 𝒢)⁻¹ * c⁻¹)) * (p.out : 𝒢) = (s⁻¹ * (j : 𝒢) * s)⁻¹ * (s⁻¹ * (c⁻¹ * p.out)) := by group
      rw [e1]
      exact I.mul_mem (I.inv_mem hj') hcp

theorem fin_P [Finite (I ⧸ TameTaylorWilesSystems.cap I I s)] : Finite (P ⧸ I.subgroupOf P) :=
  Finite.of_surjective _ (bruhatCellCosetMap_bijective hL).2

variable {B : Type} [AddCommGroup B] (f : K → B) (hf : ∀ (y j : K), (j : 𝒢) ∈ I → f (y * j) = f y)
include hf

theorem f_out (y : K) (g : P) : f (y * ⟨((QuotientGroup.mk g : P ⧸ I.subgroupOf P).out : 𝒢), hL.parahoric_le_maximal (Subtype.prop _)⟩) =
    f (y * ⟨g, hL.parahoric_le_maximal g.2⟩) := by
  obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul (I.subgroupOf P) g
  have hjI : ((j : P) : 𝒢) ∈ I := Subgroup.mem_subgroupOf.1 j.2
  have e1 : (y * ⟨((QuotientGroup.mk g : P ⧸ I.subgroupOf P).out : 𝒢), hL.parahoric_le_maximal (Subtype.prop _)⟩ : K) =
      y * ⟨g, hL.parahoric_le_maximal g.2⟩ * ⟨((j : P) : 𝒢), hL.parahoric_le_maximal (j : P).2⟩ := by
    apply Subtype.ext; simp [hj, mul_assoc]
  rw [e1, hf _ _ hjI]

theorem line_sum [Fintype (I ⧸ TameTaylorWilesSystems.cap I I s)] [Fintype (P ⧸ I.subgroupOf P)] (y : K) :
    f y + ∑ c : I ⧸ TameTaylorWilesSystems.cap I I s, f (y * ⟨(c.out : 𝒢) * s, hL.parahoric_le_maximal (P.mul_mem (hL.iwahori_le_parahoric c.out.2) hL.memP)⟩) =
      ∑ p : P ⧸ I.subgroupOf P, f (y * ⟨(p.out : 𝒢), hL.parahoric_le_maximal (Subtype.prop _)⟩) := by
  rw [← (bruhatCellCosetMap_bijective hL).sum_comp, Fintype.sum_option]
  congr 1
  · simp only [bruhatCellCosetMap]
    rw [f_out hL f hf y 1]
    exact congrArg f (Subtype.ext (by simp))
  · refine Finset.sum_congr rfl fun c _ => ?_
    simp only [bruhatCellCosetMap]
    rw [f_out hL f hf y]

theorem line_inv [Fintype (P ⧸ I.subgroupOf P)] (y : K) (q : P) :
    ∑ p : P ⧸ I.subgroupOf P, f (y * ⟨q, hL.parahoric_le_maximal q.2⟩ * ⟨(p.out : 𝒢), hL.parahoric_le_maximal (Subtype.prop _)⟩) =
      ∑ p : P ⧸ I.subgroupOf P, f (y * ⟨(p.out : 𝒢), hL.parahoric_le_maximal (Subtype.prop _)⟩) := by
  refine Fintype.sum_equiv (MulAction.toPerm q) _ _ fun p => ?_
  rw [MulAction.toPerm_apply]
  conv_rhs => rw [← QuotientGroup.out_eq' p]
  have : (q • (QuotientGroup.mk p.out : P ⧸ I.subgroupOf P)) = QuotientGroup.mk (q * p.out) := rfl
  rw [this, f_out hL f hf y]
  congr 1; apply Subtype.ext; simp [mul_assoc]

end line

section mod
variable {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] {ρ : Representation T 𝒢 N}
  {A : Type} [CommRing A] {a : A →+* T} {κ : Type} {e : N ≃+ (K → κ → A)} (he : CoHyp ρ a e)
include he

theorem line_step (hL : IsRankOneBruhatDecomposition K I P s) [Finite (I ⧸ TameTaylorWilesSystems.cap I I s)] [Finite A] (𝔠 𝔠' : Ideal A)
    (h2 : ∀ c, 2 * c ∈ 𝔠 → c ∈ 𝔠') {x : N} (hx : x ∈ fixedVectors₂ ρ I)
    (hyp : hkG ρ I I s x - x ∈ 𝔠.map a • fixedVectors₂ ρ I) (y : K) (q : P) (k : κ) :
    e x (y * ⟨q, hL.parahoric_le_maximal q.2⟩) k - e x y k ∈ 𝔠' := by
  have hIK := hL.iwahori_le_parahoric.trans hL.parahoric_le_maximal
  have := Fintype.ofFinite (I ⧸ TameTaylorWilesSystems.cap I I s)
  have : Finite (P ⧸ I.subgroupOf P) := fin_P hL
  have := Fintype.ofFinite (P ⧸ I.subgroupOf P)
  have hmem : hkG ρ I I s x - x ∈ fixedVectors₂ ρ I := sub_mem (heckeOperator_mem_fixedSubmodule ρ hx) hx
  have hv := (smul_iff he hIK 𝔠 hmem).1 hyp
  have hf : ∀ (y j : K), (j : 𝒢) ∈ I → e x (y * j) = e x y := (fix_iff he hIK).1 hx
  set S : K → κ → A := fun y => ∑ p : P ⧸ I.subgroupOf P, e x (y * ⟨(p.out : 𝒢), hL.parahoric_le_maximal (Subtype.prop _)⟩)
  have hS : ∀ y : K, e (hkG ρ I I s x) y = S y - e x y := by
    intro y
    rw [heckeOperator_apply_functionModel he hIK (hL.parahoric_le_maximal hL.memP)]
    have := line_sum hL (e x) hf y
    rw [eq_sub_iff_add_eq, add_comm]; exact this
  have hq : S (y * ⟨q, hL.parahoric_le_maximal q.2⟩) = S y := line_inv hL (e x) hf y q
  have a1 := hv y k
  have a2 := hv (y * ⟨q, hL.parahoric_le_maximal q.2⟩) k
  rw [map_sub, Pi.sub_apply, hS] at a1 a2
  rw [hq] at a2
  apply h2
  have := 𝔠.sub_mem a1 a2
  simp only [Pi.sub_apply] at this
  convert this using 1
  ring

theorem const_of {x : N} (𝔠' : Ideal A) (S0 : Set 𝒢) (hK : K ≤ Subgroup.closure S0)
    (hS0 : ∀ g ∈ S0, ∃ hg : g ∈ K, ∀ (y : K) k, e x (y * ⟨g, hg⟩) k - e x y k ∈ 𝔠') (y : K) (k : κ) :
    e x y k - e x 1 k ∈ 𝔠' := by
  have key : ∀ g (hg : g ∈ Subgroup.closure S0), ∃ hg : g ∈ K, ∀ (y : K) k, e x (y * ⟨g, hg⟩) k - e x y k ∈ 𝔠' := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact hS0 g hg
    | one => exact ⟨K.one_mem, fun y k => by
        have : (y * ⟨1, K.one_mem⟩ : K) = y := Subtype.ext (by simp)
        rw [this, sub_self]; exact 𝔠'.zero_mem⟩
    | mul g h _ _ h1 h2 =>
      obtain ⟨hg, h1⟩ := h1
      obtain ⟨hh, h2⟩ := h2
      refine ⟨K.mul_mem hg hh, fun y k => ?_⟩
      have : (y * ⟨g * h, K.mul_mem hg hh⟩ : K) = y * ⟨g, hg⟩ * ⟨h, hh⟩ := Subtype.ext (by simp [mul_assoc])
      rw [this]
      have := 𝔠'.add_mem (h2 (y * ⟨g, hg⟩) k) (h1 y k)
      convert this using 1; abel
    | inv g _ h1 =>
      obtain ⟨hg, h1⟩ := h1
      refine ⟨K.inv_mem hg, fun y k => ?_⟩
      have := 𝔠'.neg_mem (h1 (y * ⟨g⁻¹, K.inv_mem hg⟩) k)
      have e1 : (y * ⟨g⁻¹, K.inv_mem hg⟩ * ⟨g, hg⟩ : K) = y := Subtype.ext (by simp [mul_assoc])
      rw [e1] at this
      convert this using 1; abel
  obtain ⟨hy, hy'⟩ := key y (hK y.2)
  have := hy' 1 k
  have e1 : ((1 : K) * ⟨y, hy⟩ : K) = y := Subtype.ext (by simp)
  rwa [e1] at this

end mod
end NormFunctor.ParahoricLineConstancy
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx)
set_option linter.unusedSimpArgs false

noncomputable section
namespace NormFunctor.ParahoricSwapGeneration
open NormFunctor.ParahoricBruhatDecomposition

variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}

def simpleParahoricAt (i : Fin q) (j0 : Fin m) : Subgroup (GQ w m) :=
  Subgroup.pi Set.univ fun l => if l = i then TameTaylorWilesSystems.Par (w l) (simpleTranspositionBlocks j0) else IwahoriSubgroup₃ (w l) m

def transpositionElementAt (i : Fin q) (j0 j1 : Fin m) : GQ w m := permElementPi (Pi.mulSingle i (Equiv.swap j0 j1))

theorem transpositionElementAt_apply (i : Fin q) (j0 j1 : Fin m) (l : Fin q) :
    (transpositionElementAt (w := w) i j0 j1) l = if l = i then permutationElement₂ (w l) (Equiv.swap j0 j1) else 1 := by
  simp only [transpositionElementAt, permElementPi]
  split_ifs with h
  · subst h; rw [Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h, permutationElement_one₂]

theorem mulSingle_mem_IwQ (i : Fin q) {g : Gv (w i) m} (hg : g ∈ IwahoriSubgroup₃ (w i) m) :
    (Pi.mulSingle i g : GQ w m) ∈ IwQ w m := by
  intro l _
  by_cases h : l = i
  · subst h; rw [Pi.mulSingle_eq_same]; exact hg
  · rw [Pi.mulSingle_eq_of_ne h]; exact (IwahoriSubgroup₃ (w l) m).one_mem

theorem lineQ (i : Fin q) {j0 j1 : Fin m} (hj : j1.val = j0.val + 1) :
    ParahoricLineConstancy.IsRankOneBruhatDecomposition (MaximalCompactAtQ w m) (IwQ w m) (simpleParahoricAt i j0) (transpositionElementAt i j0 j1) := by
  refine ⟨fun g hg l _ => ?_, fun g hg l _ => ?_, fun l _ => ?_, fun h => ?_, fun p hp hpn => ?_⟩
  · have := hg l (Set.mem_univ _)
    simp only [simpleParahoricAt]; split_ifs with h
    · subst h; exact iwahori_le_parahoric_simpleTransposition j0 this
    · exact this
  · have := hg l (Set.mem_univ _)
    simp only [simpleParahoricAt] at this; split_ifs at this with h
    · exact par_le _ this
    · exact iwahori_le_Kx this
  · rw [transpositionElementAt_apply]; simp only [simpleParahoricAt]; split_ifs with h
    · subst h; exact swap_mem hj
    · exact (IwahoriSubgroup₃ (w l) m).one_mem
  · have := h i (Set.mem_univ _)
    rw [transpositionElementAt_apply, if_pos rfl] at this
    exact permutationElement_swap_notMem_iwahori hj this
  · have hpi : p i ∉ IwahoriSubgroup₃ (w i) m := by
      intro hi; apply hpn; intro l _
      by_cases h : l = i
      · subst h; exact hi
      · have := hp l (Set.mem_univ _); simp only [simpleParahoricAt, if_neg h] at this; exact this
    have hpP : p i ∈ TameTaylorWilesSystems.Par (w i) (simpleTranspositionBlocks j0) := by
      have := hp i (Set.mem_univ _); simp only [simpleParahoricAt, if_pos rfl] at this; exact this
    obtain ⟨c, hc, hcp⟩ := decP hj hpP hpi
    refine ⟨Pi.mulSingle i c, mulSingle_mem_IwQ i hc, fun l _ => ?_⟩
    simp only [Pi.mul_apply, Pi.inv_apply, transpositionElementAt_apply]
    by_cases h : l = i
    · subst h; rw [if_pos rfl, Pi.mulSingle_eq_same]; exact hcp
    · rw [if_neg h, Pi.mulSingle_eq_of_ne h]
      simp only [inv_one, one_mul]
      have := hp l (Set.mem_univ _); simp only [simpleParahoricAt, if_neg h] at this; exact this

theorem closure_iwahori_union_simple_transpositions (n : ℕ) : MaximalCompactAtQ w (n + 1) ≤ Subgroup.closure ((IwQ w (n + 1) : Set (GQ w (n + 1))) ∪
    Set.range fun p : Fin q × Fin n => transpositionElementAt (w := w) p.1 p.2.castSucc p.2.succ) := by
  rw [Subgroup.pi_le_iff]
  intro i
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨u1, hu1, π, u2, hu2, rfl⟩ := bruhat_K hg
  rw [map_mul, map_mul]
  have sub : ∀ x ∈ IwQ w (n + 1), x ∈ Subgroup.closure ((IwQ w (n + 1) : Set (GQ w (n + 1))) ∪
      Set.range fun p : Fin q × Fin n => transpositionElementAt (w := w) p.1 p.2.castSucc p.2.succ) :=
    fun x hx => Subgroup.subset_closure (Or.inl hx)
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (sub _ (mulSingle_mem_IwQ i hu1)) ?_) (sub _ (mulSingle_mem_IwQ i hu2))
  have h1 := Subgroup.mem_map_of_mem (MonoidHom.mulSingle (fun l => Gv (w l) (n + 1)) i) (prm_mem_closure_simple_transpositions (v := w i) n π)
  rw [MonoidHom.map_closure] at h1
  refine Subgroup.closure_mono ?_ h1
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  refine Or.inr ⟨(i, j), funext fun l => ?_⟩
  simp only [MonoidHom.mulSingle_apply, transpositionElementAt_apply]
  split_ifs with h
  · subst h; rw [Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h]

end NormFunctor.ParahoricSwapGeneration
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx)

noncomputable section
namespace NormFunctor.DiamondGroupGenerators
open NormFunctor.FixedSubmoduleDiagonalResidue NormFunctor.CoinducedFixedVectors NormFunctor.CharacterTraceInvariance

variable {F : Type} [Field F] [NumberField F] {q m M : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {ϖ u : ∀ i, (Fv (w i))ˣ}

theorem finite_zmod_functions_of_taylorWilesLocalData (hT : ∀ i, TaylorWilesLocalData₂ M (ϖ i) (u i)) : Finite (Fin q × Fin m → ZMod M) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact Finite.of_subsingleton
  · have := IwahoriCosetClasses.pos_of (hT ⟨0, hq⟩)
    have: NeZero M := ⟨this.ne'⟩
    infer_instance

theorem mem_closure_range_chiQ_diamondElementPi (hT : ∀ i, TaylorWilesLocalData₂ M (ϖ i) (u i)) (δ : Fin q × Fin m → ZMod M) :
    δ ∈ AddSubmonoid.closure (Set.range fun z => IwahoriCosetClasses.diagonalExponentsPi M u (diamondElementPi u z)) := by
  rw [← Finset.univ_sum_single δ]
  refine AddSubmonoid.sum_mem _ fun z _ => ?_
  have := IwahoriCosetClasses.pos_of (hT z.1)
  have: NeZero M := ⟨this.ne'⟩
  have e1 : Pi.single z (δ z) = (δ z).val • IwahoriCosetClasses.diagonalExponentsPi M u (diamondElementPi u z) := by
    rw [IwahoriCosetClasses.diagonalExponentsPi_diamondElementPi hT, ← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [e1]
  exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self z)) _

theorem chiH_chiQ_of_diamondElementPi_mem (hT : ∀ i, TaylorWilesLocalData₂ M (ϖ i) (u i)) (hdia : ∀ z, diamondElementPi u z ∈ IwQ w m) :
    IsSurjectiveHomWithKernel (IwQ w m) (IwahoriPowerSubgroupPi w m M) (IwahoriCosetClasses.diagonalExponentsPi M u) := by
  refine ⟨fun g hg l _ => iwahoriPowerSubgroup_le_iwahori (hg l (Set.mem_univ _)), fun g hg h hh => IwahoriCosetClasses.diagonalExponentsPi_mul hT hg hh,
    fun g hg => IwahoriCosetClasses.iwahoriPowerSubgroupPi_iff hT hg, fun δ => ?_⟩
  induction mem_closure_range_chiQ_diamondElementPi hT δ using AddSubmonoid.closure_induction with
  | mem δ hδ => obtain ⟨z, rfl⟩ := hδ; exact ⟨_, hdia z, rfl⟩
  | zero =>
    refine ⟨1, one_mem _, ?_⟩
    have := IwahoriCosetClasses.diagonalExponentsPi_mul hT (one_mem (IwQ w m)) (one_mem (IwQ w m))
    rw [mul_one] at this
    exact left_eq_add.1 this
  | add δ δ' _ _ h1 h2 =>
    obtain ⟨g, hg, rfl⟩ := h1
    obtain ⟨g', hg', rfl⟩ := h2
    exact ⟨g * g', mul_mem hg hg', IwahoriCosetClasses.diagonalExponentsPi_mul hT hg hg'⟩

end NormFunctor.DiamondGroupGenerators

namespace NormFunctor.C
open NormFunctor.FixedSubmoduleDiagonalResidue NormFunctor.CoinducedFixedVectors NormFunctor.CharacterTraceInvariance NormFunctor.DiamondGroupGenerators

theorem hCoindM (h' : NormFunctor.C.HExact) : NormFunctor.C.HCoind := by
  intro F _ _ q w m M ϖ u T N _ _ _ ρ hT hm A _ _ a hco
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨κ, e, he1, he2⟩ := hco
  have he : CoHyp ρ a e := ⟨he1, he2⟩
  obtain ⟨hfin, hdia, -⟩ := h' F q w (n + 1) M ϖ u T N ρ hT hm
  have mK : MaximalCompactAtQ w (n + 1) ∈ ({MaximalCompactAtQ w (n + 1), IwQ w (n + 1), IwahoriPowerSubgroupPi w (n + 1) M} : Set _) := Set.mem_insert _ _
  have mI : IwQ w (n + 1) ∈ ({MaximalCompactAtQ w (n + 1), IwQ w (n + 1), IwahoriPowerSubgroupPi w (n + 1) M} : Set _) :=
    Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have m1 : IwahoriPowerSubgroupPi w (n + 1) M ∈ ({MaximalCompactAtQ w (n + 1), IwQ w (n + 1), IwahoriPowerSubgroupPi w (n + 1) M} : Set _) :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  have hIK : IwQ w (n + 1) ≤ MaximalCompactAtQ w (n + 1) := fun g hg l _ => ParahoricBruhatDecomposition.iwahori_le_Kx (hg l (Set.mem_univ _))
  have hχ := chiH_chiQ_of_diamondElementPi_mem hT (fun z => (hdia z).2)
  have hK1 : IwahoriPowerSubgroupPi w (n + 1) M ≤ MaximalCompactAtQ w (n + 1) := hχ.subI.trans hIK
  have:= finite_zmod_functions_of_taylorWilesLocalData (m := n + 1) hT
  have:= Fintype.ofFinite (Fin q × Fin (n + 1) → ZMod M)
  have:= fin_quot hχ
  have:= Fintype.ofFinite (IwQ w (n + 1) ⧸ TameTaylorWilesSystems.cap (IwQ w (n + 1)) (IwahoriPowerSubgroupPi w (n + 1) M) 1)
  have: Finite (MaximalCompactAtQ w (n + 1) ⧸ TameTaylorWilesSystems.cap (MaximalCompactAtQ w (n + 1)) (IwahoriPowerSubgroupPi w (n + 1) M) 1) := (hfin _ mK _ m1 1).1
  refine ⟨?_, fixedVectors_isProductOfCopies he, fun y hy => TraceSurjectivity.tr_surj he hIK hχ hy, fun y hy => TraceSurjectivity.exists_heckeOperator_one_eq_of_mem_fixed he hK1 hy,
    fun 𝔠 x hx => TraceKernelCriterion.tr_iff he hIK hχ (fun z => (hdia z).2) (mem_closure_range_chiQ_diamondElementPi hT) 𝔠 hx, fun 𝔠 y hy hy' => ?_, ?_⟩
  · obtain ⟨κ', E, hE1, hE2⟩ := CoefficientFunctionIso.iso_ex he hIK hχ
    refine ⟨κ', E, hE1, fun z x x' hx' => ?_⟩
    rw [hE2 _ (hdia z).2 x x' hx', IwahoriCosetClasses.diagonalExponentsPi_diamondElementPi hT]
  · have hyI : y ∈ fixedVectors₂ ρ (IwQ w (n + 1)) := fixedSubmodule_antitone ρ hIK hy
    exact (smul_iff he le_rfl 𝔠 hy).2 ((smul_iff he hIK 𝔠 hyI).1 hy')
  · intro 𝔠 𝔠' h2 x hx hyp
    have hyK : e.symm (fun _ => e x 1) ∈ fixedVectors₂ ρ (MaximalCompactAtQ w (n + 1)) := fix_of he le_rfl _ fun _ _ _ => rfl
    refine ⟨_, hyK, ?_⟩
    have hmem : x - e.symm (fun _ => e x 1) ∈ fixedVectors₂ ρ (IwQ w (n + 1)) := sub_mem hx (fixedSubmodule_antitone ρ hIK hyK)
    refine (smul_iff he hIK 𝔠' hmem).2 fun y k => ?_
    rw [map_sub, e.apply_symm_apply, Pi.sub_apply]
    refine ParahoricLineConstancy.const_of he 𝔠' _ (ParahoricSwapGeneration.closure_iwahori_union_simple_transpositions n) ?_ y k
    rintro g (hg | ⟨⟨i, j⟩, rfl⟩)
    · refine ⟨hIK hg, fun y k => ?_⟩
      rw [(fix_iff he hIK).1 hx y ⟨g, hIK hg⟩ hg, sub_self]
      exact 𝔠'.zero_mem
    · have hj : (j.succ : Fin (n + 1)).val = (j.castSucc : Fin (n + 1)).val + 1 := by simp
      have hL := ParahoricSwapGeneration.lineQ (w := w) i hj
      have: Finite (IwQ w (n + 1) ⧸ TameTaylorWilesSystems.cap (IwQ w (n + 1)) (IwQ w (n + 1)) (ParahoricSwapGeneration.transpositionElementAt i j.castSucc j.succ)) :=
        (hfin _ mI _ mI _).1
      exact ⟨hL.parahoric_le_maximal hL.memP, fun y k => ParahoricLineConstancy.line_step he hL 𝔠 𝔠' h2 hx
        (hyp (Pi.mulSingle i (Equiv.swap j.castSucc j.succ))) y ⟨_, hL.memP⟩ k⟩

end NormFunctor.C
end
end
section

namespace NormFunctor
open C
theorem hMany_holds : ProPIwahoriHeckeModNormsManyPlaces := hManyM proP_iwahoriHecke_mod_norms_one_place hExactM
theorem hLevel_holds : HLevel := hLevelM hExactM
theorem hCoind_holds : HCoind := hCoindM hExactM
theorem hAsm_holds : LevelDiamondHeckeModule := hAsm_of_hMany_of_hExact_of_hLevel_of_hCoind hMany_holds hExactM hLevel_holds hCoind_holds
end NormFunctor
end
