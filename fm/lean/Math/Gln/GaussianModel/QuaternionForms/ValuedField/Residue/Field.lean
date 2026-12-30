import Gln.GaussianModel.QuaternionForms.ValuedField.Splitting.Splittings
import Gln.GaussianModel.QuaternionForms.Rings.Subring

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology

variable {E E' : Type} [VField E] [VField E'] {β ι : Type*} [MulAction 𝔖 β] {z : β}

namespace Valued.Residue
open Valued.Basic

theorem exists_regular (a : 𝒪 E) : ∃ c b : 𝒪 E, rks 0 ((c : E) - a) = 0 ∧ c * b * c = c := by
  obtain ⟨b, h⟩ := exists_splits 0 (a : E)
  lift b to 𝒪 E using by simpa using h.inv
  exact ⟨a * b * a, b, (rks_sub_comm ..).trans h.null, 𝒪.ext (by simp [← mul_assoc, assoc₃ h.quasi])⟩

theorem rks_regular {a b : 𝒪 E} (h : a * b * a = a) : rks 0 (a : E) = ‖(a : E)‖ := rks_of_regular b.v_nonneg (mod_cast h) le_rfl

variable (E) in
def con : RingCon (𝒪 E) := TwoSidedIdeal.ringCon <| .mk' {a : 𝒪 E | rks 0 (a : E) = 0} (by simp)
  (fun h k => (rks_add_of_rks_eq_zero k _).trans h) (by simp)
  (fun {a _} h => ((rks_int_mul_le a.v_nonneg 0 _).trans_eq h).antisymm (rks_nonneg ..))
  fun {_ b} h => ((rks_mul_int_le b.v_nonneg 0 _).trans_eq h).antisymm (rks_nonneg ..)

variable (E) in
def Quo : Type := (con E).Quotient

instance : Ring (Quo E) := inferInstanceAs (Ring (con E).Quotient)

def cls : 𝒪 E →+* Quo E := (con E).mk'

theorem cls_surjective : Surjective (cls (E := E)) := Quotient.mk_surjective
theorem cls_eq {a b : 𝒪 E} : cls a = cls b ↔ rks 0 ((a : E) - b) = 0 := (con E).eq

instance : SMul 𝔖 (Quo E) := ⟨fun g x => cls (g • surjInv cls_surjective x)⟩
instance : Norm (Quo E) := ⟨fun x => rks 0 ((surjInv cls_surjective x : 𝒪 E) : E)⟩

theorem smul_cls (g : 𝔖) (a : 𝒪 E) : g • cls a = cls (g • a) := cls_eq.2 (by simpa [← smul_sub] using cls_eq.1 (surjInv_eq cls_surjective (cls a)))

theorem norm_cls (a : 𝒪 E) : ‖cls a‖ = rks 0 (a : E) := by
  simpa using! rks_add_of_rks_eq_zero (cls_eq.1 (surjInv_eq cls_surjective (cls a))) a

instance : MulSemiringAction 𝔖 (Quo E) where
  one_smul := by simp [cls_surjective.forall, smul_cls]
  mul_smul := by simp [cls_surjective.forall, smul_cls, mul_smul]
  smul_zero g := by simpa using smul_cls g (0 : 𝒪 E)
  smul_one g := by simpa using smul_cls g (1 : 𝒪 E)
  smul_add g := cls_surjective.forall₂.2 fun a b => by simpa [smul_cls] using smul_cls g (a + b)
  smul_mul g := cls_surjective.forall₂.2 fun a b => by simpa [smul_cls] using smul_cls g (a * b)

def hom : 𝒪 E →ᵣ Quo E := ⟨cls, fun g a => (smul_cls g a).symm⟩

instance : NormedAddCommGroup (Quo E) := AddGroupNorm.toNormedAddCommGroup {
  toFun := norm
  map_zero' := by simpa using norm_cls (0 : 𝒪 E)
  add_le' := cls_surjective.forall₂.2 fun a b => by simp only [← map_add, norm_cls]; exact rks_add_le ..
  neg' := cls_surjective.forall.2 fun a => by simpa [norm_cls] using norm_cls (-a)
  eq_zero_of_map_eq_zero' := cls_surjective.forall.2 fun a => by simpa [norm_cls] using (cls_eq (a := a) (b := 0)).2 }

theorem exists_cls (x : Quo E) : ∃ a b : 𝒪 E, cls a = x ∧ a * b * a = a := by
  obtain ⟨a, rfl⟩ := cls_surjective x
  simpa only [cls_eq] using exists_regular a

theorem exists_cls_apart {x : Quo E} (h : x ⫫ z) : ∃ a b : 𝒪 E, cls a = x ∧ a * b * a = a ∧ (a, b) ⫫ z := by
  obtain ⟨a, b, rfl, q⟩ := exists_cls x
  obtain ⟨g, i, k⟩ := h.exists_copy (a, b)
  exact ⟨g • a, g • b, by rw [← smul_cls, i], by simp only [← smul_mul', q], k⟩

theorem exists_cls_rank (x : Quo E) : ∃ a : 𝒪 E, cls a = x ∧ ‖(a : E)‖ = ‖x‖ :=
  let ⟨a, _, e, q⟩ := exists_cls x; ⟨a, e, by rw [← e, norm_cls, rks_regular q]⟩

theorem complete : CompleteSpace (Quo E) := NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun x h => by
  choose a e r using fun n => exists_cls_rank (x n)
  obtain ⟨b, t⟩ := Summable.of_norm (f := fun n => (a n : E)) (by simpa only [r])
  replace t := t.tendsto_sum_nat
  lift b to 𝒪 E using (isClosed_le_v 0).mem_of_tendsto t (.of_forall fun n => le_v_sum (by simp))
  refine ⟨cls b, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (by simp) (fun n => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 t))⟩
  simp only [← e, ← 𝒪.incl_apply, ← map_sum, ← map_sub, norm_cls]; exact rks_le_rank ..

theorem tensor {x y : Quo E} (h : x ⫫ y) : x * y = y * x ∧ ‖x * y‖ = ‖x‖ * ‖y‖ := by
  obtain ⟨a, c, rfl, p, k⟩ := exists_cls_apart h
  obtain ⟨b, d, rfl, q, l⟩ := exists_cls_apart k.symm
  simp only [apart_prod, prod_apart] at l
  obtain ⟨⟨ba, da⟩, bc, -⟩ := l
  have : a * b * (c * d) * (a * b) = a * b := by rw [bc.comm.mul_mul_mul_comm, (ba.comm.mul_left da.comm).mul_mul_mul_comm, p, q]
  simp only [← map_mul, norm_cls, rks_regular p, rks_regular q, rks_regular this, ba.comm.eq, true_and]
  rw [𝒪.coe_mul]; exact Apart.rank_mul (by apart)

theorem swaps (g : 𝔖) (T : Set Site) (x : ℕ → Quo E) (c : T.Countable) (f : ∀ s ∈ T, g s = s) :
    ∃ θ ∈ (hom.comp (𝒪.ofConst E)).range, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ n, θ * x n = g • x n * θ := by
  choose a e using fun n => cls_surjective (x n)
  obtain ⟨θ, m, u, l, q⟩ := CField.swaps_const g T (fun n => (a n : E)) c f
  lift θ to Const E using m
  refine ⟨cls (𝒪.ofConst E θ), ⟨θ, rfl⟩, ((Const.isUnit_coe.1 u).map _).map _, hom.lies (NHom.lies _ (Const.lies_coe.1 l)), fun n => ?_⟩
  simp only [← e, smul_cls, ← map_mul]; exact congrArg _ (𝒪.ext (q n))

theorem norm_const (c : Const E) : ‖hom.comp (𝒪.ofConst E) c‖ = ‖c‖ := (norm_cls _).trans (NHom.rks_field _ c le_rfl)

theorem fraction : ∃ x ∈ (hom.comp (𝒪.ofConst E)).range, 0 < ‖x‖ ∧ ‖x‖ < 1 :=
  let ⟨c, h⟩ := OpField.exists_fraction (R := Const E); ⟨hom.comp (𝒪.ofConst E) c, ⟨c, rfl⟩, by rwa [norm_const]⟩

theorem norm_add {x y : Quo E} (p : x * y = 0) (q : y * x = 0) (h : ∃ e, cls e = x ∧ e * e = e) : ‖x + y‖ = ‖x‖ + ‖y‖ := by
  obtain ⟨e, rfl, i⟩ := h
  obtain ⟨f, rfl⟩ := cls_surjective y
  replace i : (e : E) * e = e := mod_cast i
  rw [show cls f = cls ((1 - e) * f * (1 - e)) by simp [mul_sub, sub_mul, p, q], ← map_add]
  simp only [norm_cls, 𝒪.coe_add]
  exact rks_add_of_blocks e.v_nonneg e.v_nonneg i (by simp [← mul_assoc, mul_sub, i]) i (by simp [mul_assoc, sub_mul, i]) 0

theorem exists_idem {x : Quo E} (i : x * x = x) : ∃ e, cls e = x ∧ e * e = e := by
  obtain ⟨a, b, rfl, q⟩ := exists_cls x
  exact ⟨a * b + a * (1 - a * b), by simp [mul_sub, ← mul_assoc, i], by linear_combination (norm := noncomm_ring) (1 - a) * q * (b + 1 - a * b)⟩

variable (E) in
@[instance_reducible] def field : CField (Quo E) where
  dist_eq := NormedAddCommGroup.dist_eq
  norm_one := by simpa using norm_const (1 : Const E)
  rank_mul_le_left := cls_surjective.forall₂.2 fun a b => by simp only [← map_mul, norm_cls]; exact rks_mul_int_le b.v_nonneg ..
  rank_mul_le_right := cls_surjective.forall₂.2 fun a b => by simp only [← map_mul, norm_cls]; exact rks_int_mul_le a.v_nonneg ..
  rank_add i _ p q := norm_add p q (exists_idem i)
  regular x := let ⟨a, b, e, q⟩ := exists_cls x; ⟨cls b, by simp only [← e, ← map_mul, q]⟩
  complete := complete
  lies := cls_surjective.forall.2 fun a => hom.lies (Nominal.lies a)
  tensor := tensor
  exists_fraction := fraction.imp fun _ h => h.2
  swaps g T x c f := (swaps g T x c f).imp fun _ h => h.2
  const := (hom.comp (𝒪.ofConst E)).range.toSubring
  isClosed_const := (AddMonoidHomClass.isometry_of_norm _ norm_const).isClosedEmbedding.isClosed_range
  smul_const := NSubring.smul_mem' _
  regular_const := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨d, q⟩ := OpField.regular c
    exact ⟨_, ⟨d, rfl⟩, by simp only [← map_mul, q]⟩
  fraction_const := fraction
  swaps_const := swaps

end Valued.Residue
open Valued.Residue

def Res (E : Type) [VField E] : Type := Quo E

instance Res.cField : CField (Res E) := field E

def red : 𝒪 E →ᵣ Res E := hom

variable {a b : 𝒪 E} {x : Res E}

theorem red_surjective : Surjective (red : 𝒪 E → Res E) := cls_surjective
@[simp] theorem rank_red (a : 𝒪 E) : ‖red a‖ = rks 0 (a : E) := norm_cls a
theorem red_eq_zero : red a = 0 ↔ rks 0 (a : E) = 0 := by rw [← rank_red, norm_eq_zero]
theorem red_eq_red : red a = red b ↔ rks 0 ((a : E) - b) = 0 := cls_eq
theorem red_eq_zero_of_pos (h : 0 < v (a : E)) : red a = 0 := red_eq_zero.2 (rks_eq_zero h)
@[simp] theorem isUnit_red : IsUnit (red a) ↔ IsUnit a := by simp [isUnit_iff_rank, 𝒪.isUnit_iff_within, within_iff_rks]
theorem Res.mem_consts : x ∈ consts (Res E) ↔ ∃ c, red (𝒪.ofConst E c) = x := .rfl

theorem exists_red_eq (x : Res E) : ∃ a : 𝒪 E, red a = x ∧ ‖(a : E)‖ = ‖x‖ := exists_cls_rank x

theorem exists_red_eq_apart (h : x ⫫ z) : ∃ a : 𝒪 E, red a = x ∧ a ⫫ z := by
  obtain ⟨a, rfl⟩ := red_surjective x
  exact red.exists_preimage_apart h

theorem exists_idem_red_eq (i : x * x = x) : ∃ e : 𝒪 E, red e = x ∧ e * e = e := exists_idem i

theorem 𝒪.regular_iff : (∃ b, a * b * a = a) ↔ rks 0 (a : E) = ‖(a : E)‖ := by
  refine ⟨fun ⟨_, h⟩ => rks_regular h, fun k => ?_⟩
  obtain ⟨b, h⟩ := exists_splits 0 (a : E)
  exact ⟨mk b (by simpa using h.inv), ext (norm_sub_eq_zero_iff.1 (h.rank_rest.trans (by rw [k, sub_self]))).symm⟩

theorem Res.exists_lift {R : Type} [NRing R] (φ : 𝒪 E →ᵣ R) (h : ∀ a : 𝒪 E, rks 0 (a : E) = 0 → φ a = 0) :
    ∃ ψ : Res E →ᵣ R, ∀ a, ψ (red a) = φ a := red.exists_descend red_surjective φ fun a k => h a (red_eq_zero.1 k)

theorem Valued.Residue.exists_res (φ : E →ᵥ E') : ∃ ψ : Res E →ₒ Res E', ∀ a, ψ (red a) = red (φ.int a) :=
  let ⟨ψ, h⟩ := Res.exists_lift (red.comp φ.int) (by simp [red_eq_zero]); ⟨ψ.toOpHom, h⟩

def ValuedFieldHom.res (φ : E →ᵥ E') : Res E →ₒ Res E' := (exists_res φ).choose
@[simp] theorem ValuedFieldHom.res_red (φ : E →ᵥ E') (a : 𝒪 E) : φ.res (red a) = red (φ.int a) := (exists_res φ).choose_spec a

end QuaternionForms
