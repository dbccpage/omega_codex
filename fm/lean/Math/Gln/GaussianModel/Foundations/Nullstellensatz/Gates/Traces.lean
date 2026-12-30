import Gln.GaussianModel.Foundations.Nullstellensatz.Gates.GroupAlgebra
import Gln.GaussianModel.Foundations.Nullstellensatz.Gates.Determinant

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Gates
open Equiv Filter Finsupp Existence.Model
open scoped ComplexOrder

variable {R : Type} [Field R] {γ δ : Aut R} {π σ : Perm Pt} {S T : Set Site} {a b c : Big R} {p q : Pt}

structure Triangular (γ : Aut R) (π : Perm Pt) : Prop where
  level (p : Pt) : (π p).2 = p.2
  diag (x : Pt →₀ R) (q : Pt) : (∀ p : Pt, p.2 < q.2 → x p = 0) → γ x (π q) = x q
  finite : ∀ᶠ q in cofinite, ∀ x, γ x (π q) = x q

theorem triangular_permute (h : ∀ p, (π p).2 = p.2) : Triangular (permute π : Aut R) π := ⟨h, by simp, by simp⟩

namespace Triangular
variable (h : Triangular γ π)
include h

theorem mul (k : Triangular δ σ) : Triangular (γ * δ) (π * σ) := ⟨fun p => (h.level _).trans (k.level p), fun x q z =>
  (h.diag _ _ (σ.surjective.forall.2 fun p l => by
    rw [k.level, k.level] at l; exact (k.diag x p fun r m => z r (m.trans l)).trans (z p l))).trans (k.diag x q z),
  ((σ.injective.tendsto_cofinite.eventually h.finite).and k.finite).mono fun _ e x => (e.1 _).trans (e.2 x)⟩

theorem inv : Triangular γ⁻¹ π⁻¹ := by
  refine ⟨fun p => by simpa using (h.level (π.symm p)).symm, γ.surjective.forall.2 fun x => π.surjective.forall.2 fun q z => ?_,
    (π.symm.injective.tendsto_cofinite.eventually h.finite).mono fun _ e x => by simpa using (e (γ.symm x)).symm⟩
  have (l : Fin 3) : ∀ s, l < q.2 → x (s, l) = 0 := by
    induction l using WellFoundedLT.induction with | _ l ih
    exact fun s m => (h.diag x _ fun p k => ih p.2 k p.1 (k.trans m)).symm.trans (z _ (by simpa [h.level]))
  simpa using (h.diag x q fun p => this _ _).symm

theorem apply_single (l : q.2 ≤ p.2) : γ (single p 1) (π q) = single p (1 : R) q := h.diag _ _ fun r m => single_eq_of_ne (by grind)

theorem fixes (w : Within S γ) (p : Pt) (n : p.1 ∉ S) : π p = p := by
  simpa [w.2 (single p 1) fun r m => single_eq_of_ne (by grind), single_apply, eq_comm] using h.apply_single (le_refl p.2)

theorem hasDet : HasDet (γ * permute π⁻¹).toLinearMap 1 := by
  replace h := h.mul (triangular_permute h.inv.level); rw [mul_inv_cancel] at h
  generalize γ * permute π⁻¹ = γ at h
  obtain ⟨I, c⟩ : ∃ I, Changes I γ.toLinearMap := ⟨(eventually_cofinite.1 h.finite).toFinset, fun x p n => by simp at n; exact n x⟩
  have e (p q : I) (l : p.1.2 ≤ q.1.2) : block I γ.toLinearMap p q = (1 : Matrix I I R) p q := by rw [← block_one]; exact h.apply_single l
  convert c.hasDet
  rw [Matrix.BlockTriangular.det (b := fun p : I => OrderDual.toDual p.1.2) fun p q l => (e p q (le_of_lt l)).trans (Matrix.one_apply_ne fun e => l.ne (by rw [e]))]
  refine (Finset.prod_eq_one fun l _ => .trans (congrArg _ (Matrix.ext fun p q => (e _ _ (p.2.trans q.2.symm).ge).trans ?_)) Matrix.det_one).symm
  simp [Matrix.one_apply, Subtype.val_inj]

theorem exists_part {α β : Aut R} (a : Within S α) (b : Within Sᶜ β) (e : γ = α * β) : ∃ σ, Triangular α σ := by
  classical
  have keep {S} {α β : Aut R} (a : Within S α) (b : Within Sᶜ β) (e : γ = α * β) (p) (m : (π p).1 ∈ S) : p.1 ∈ S := by
    by_contra n
    have := h.apply_single (le_refl p.2)
    rw [e, a.apply_left b m, a.2 _ fun r m => single_eq_of_ne (by grind), single_eq_of_ne (by grind)] at this; simp at this
  have back (p : Pt) (m : p.1 ∈ S) : (π p).1 ∈ S := by_contra fun n => keep b (by simpa) (e.trans (a.commute b)) p n m
  let σ : Perm Pt := .ofSubtype (π.subtypePerm (p := (·.1 ∈ S)) fun p => ⟨keep a b e p, back p⟩)
  have k (q) : (σ q).2 = q.2 ∧ ∀ x, γ x (π q) = x q → α x (σ q) = x q := by
    by_cases m : q.1 ∈ S
    · rw [show σ q = π q from Perm.ofSubtype_apply_of_mem (a := q) _ m]
      exact ⟨h.level q, fun x => by rw [e, a.apply_left b (back q m)]; exact id⟩
    · rw [show σ q = q from Perm.ofSubtype_apply_of_not_mem _ m]; exact ⟨rfl, fun x _ => a.1 x q m⟩
  exact ⟨σ, fun q => (k q).1, fun x q z => (k q).2 x (h.diag x q z), h.finite.mono fun q z x => (k q).2 x (z x)⟩

end Triangular

variable (R) in
def tri : Subgroup (Big R) where
  carrier := {a | ∃ π, Triangular a.1 π ∧ a.2 = (permute π, 1)}
  one_mem' := ⟨1, by simpa using triangular_permute (R := R) (π := 1) fun _ => rfl, by simp; rfl⟩
  mul_mem' := fun ⟨_, h, e⟩ ⟨_, k, f⟩ => ⟨_, h.mul k, by simp [e, f, permute_mul]⟩
  inv_mem' := fun ⟨_, h, e⟩ => ⟨_, h.inv, by simp [e, permute_inv]⟩

theorem both_tri (h : ∀ p, (π p).2 = p.2) : both R π ∈ tri R := ⟨π, triangular_permute h, rfl⟩

theorem sited_tri : a ∈ tri R → Within S a.1 → a ∈ sited S := fun ⟨_, h, e⟩ w => ⟨w, e ▸ within_permute (h.fixes w)⟩

theorem tri_eq_one (m : a ∈ tri R) (o : a.1 = 1) : a = 1 := by
  obtain ⟨π, h, e⟩ := m
  exact Prod.ext o (by simp [e, show π = 1 from Equiv.ext fun p => h.fixes (S := ∅) (by simp [o]) p id])

theorem swap_tri (l : p.2 = q.2) : both R (swap p q) ∈ small (tri R) :=
  ⟨both_tri (by grind), {p.1, q.1}, by simp, within_swap (by simp) (by simp), within_swap (by simp) (by simp)⟩

theorem gate_mem_small_tri (l : p.2 < q.2) : (gate p q, 1) ∈ small (tri R) := by
  have n : p ≠ q := by grind
  exact ⟨⟨1, ⟨fun _ => rfl, fun x r z => by have := z p; simp [gate_apply_of_ne n]; grind, (eventually_cofinite_ne q).mono fun r m x => by simp [gate_apply_of_ne n, m]⟩,
    by simp; rfl⟩, {p.1, q.1}, by simp, within_gate_of_mem (by simp) (by simp), .one⟩

theorem upward_le_tri : upward R ≤ (small (tri R)).map (.fst ..) := (Subgroup.closure_le _).2 <| by
  rintro _ ⟨p, q, ⟨l, rfl⟩ | ⟨l, rfl⟩⟩; exacts [⟨_, swap_tri l, rfl⟩, ⟨_, gate_mem_small_tri l, rfl⟩]

open Classical in
def plain (a : Big R) : ℂ := if a.1 = 1 then 1 else 0

open Classical in
def signed (a : Big R) : ℂ := if a.1 = 1 ∧ a.2.1 = 1 then 1 else 0

theorem isCharacter_ker {G H : Type} [Group G] [Group H] (f : G →* H) {φ : G → ℂ} (h : ∀ a, f a = 1 → φ a = 1) (k : ∀ a, f a ≠ 1 → φ a = 0) : IsCharacter φ := by
  refine ⟨h 1 f.map_one, fun a b => ?_, posSemidef_extend f.ker k ?_⟩
  · have : f (a * b) = 1 ↔ f (b * a) = 1 := by simp [mul_eq_one_comm]
    grind
  exact posSemidef_of_local fun _ => ⟨_, posSemidef_prod (K := fun (_ : Unit) _ _ => 0) (fun _ => .zero) ∅, fun a _ b _ => h _ (a⁻¹ * b).2⟩

theorem isTrace_plain {P} (l : tri R ≤ P) : IsTrace P plain := ⟨fun _ => l (both_tri fun _ => rfl),
  isCharacter_ker ((MonoidHom.fst ..).comp P.subtype) (by simp [plain]) (by simp [plain]),
  fun _ _ h k => by have := h.1.mul_eq_one k.1; simp only [plain, Prod.fst_mul]; grind, by simp [plain]⟩

theorem isTrace_signed {P} (l : tri R ≤ P) : IsTrace P signed := ⟨fun _ => l (both_tri fun _ => rfl),
  isCharacter_ker (((MonoidHom.id _).prodMap (.fst ..)).comp P.subtype) (fun _ => by simp [signed, Prod.ext_iff]) (fun _ => by simp [signed, Prod.ext_iff]),
  fun _ _ h k => by have := h.1.mul_eq_one k.1; have := h.2.mul_eq_one k.2; simp only [signed, Prod.fst_mul, Prod.snd_mul]; grind, by simp +contextual [signed]⟩

variable (R) in
def twisted : Subgroup (Big R) where
  carrier := {a | Signed a.2.1 ∧ ∃ (π : Perm Pt) (s : ℤˣ), HasDet (a.1 * permute π).toLinearMap (Int.cast (s : ℤ)) ∧ HasDet (a.2.1 * permute π).toLinearMap (Int.cast (s * a.2.2).val)}
  one_mem' := ⟨by simpa using signed_permute 1, 1, 1, by simpa using HasDet.one, by simpa using HasDet.one⟩
  mul_mem' := fun ⟨s, π, c, h, h'⟩ ⟨t, σ, d, k, k'⟩ => by
    have e {R : Type} [Field R] {γ δ : Aut R} {c d : ℤˣ} (h : HasDet (γ * permute π).toLinearMap (Int.cast (c : ℤ))) (k : HasDet (δ * permute σ).toLinearMap (Int.cast (d : ℤ))) :
        HasDet (γ * δ * permute (σ * π)).toLinearMap (Int.cast (d * c).val) := by
      convert (k.conj γ).mul h using 1; exacts [LinearMap.ext (by simp [permute_mul]), by simp]
    exact ⟨s.mul t, _, _, e h k, by convert e h' k' using 3; simp only [Prod.snd_mul]; ac_rfl⟩
  inv_mem' := fun ⟨s, π, c, h, h'⟩ => by
    have e {R : Type} [Field R] {γ : Aut R} {c : ℤˣ} (h : HasDet (γ * permute π).toLinearMap (Int.cast (c : ℤ))) : HasDet (γ⁻¹ * permute π⁻¹).toLinearMap (Int.cast (c : ℤ)) := by
      convert h.inv.conj γ⁻¹ using 1
      exacts [congrArg LinearEquiv.toLinearMap (show _ = γ⁻¹ * (γ * permute π)⁻¹ * γ by simp [permute_inv, mul_assoc]), by obtain rfl | rfl := Int.units_eq_one_or c <;> simp]
    exact ⟨s.inv.1, _, _, e h, by simpa using e h'⟩

theorem tri_le_twisted : tri R ≤ twisted R := fun _ ⟨π, h, e⟩ =>
  ⟨e ▸ signed_permute π, π⁻¹, 1, by simpa using h.hasDet, by simpa [e, permute_inv, -LinearEquiv.coe_toLinearMap_mul] using HasDet.one⟩

theorem hasDet_twisted {a} (m : a ∈ twisted (ZMod 3)) (o : a.1 = 1) : HasDet a.2.1.toLinearMap (Int.cast (a.2.2 : ℤ)) := by
  obtain ⟨-, π, c, h, k⟩ := m
  rw [o, one_mul] at h
  obtain ⟨s, e⟩ := h.sign
  obtain rfl := (by decide : ∀ c s : ℤˣ, ((c : ℤ) : ZMod 3) = (s : ℤ) → c = s) c s (h.unique (e _))
  convert k.mul (e ℝ).inv using 1
  exacts [LinearMap.ext (by simp), by obtain rfl | rfl := Int.units_eq_one_or c <;> simp]

open Classical in
def super (a : Big (ZMod 3)) : ℂ := if a.1 = 1 then halfDet a.2.1 else 0

theorem super_twist {a} (m : a ∈ twisted (ZMod 3)) : (a.2.2 : ℤ) * super a = super a := by
  unfold super; split_ifs with o; exacts [mod_cast m.1.twist (hasDet_twisted m o), mul_zero _]

theorem isTrace_super : IsTrace (twisted (ZMod 3)) super where
  mem _ := tri_le_twisted (both_tri fun _ => rfl)
  zero := by simp +contextual [super]
  mul {a b _} m n h k := by
    by_cases x : a.1 = 1 <;> by_cases y : b.1 = 1 <;> simp [super, x, y, Within.mul_eq_one h.1 k.1]
    exact mod_cast halfDet_mul (hasDet_twisted m x) (hasDet_twisted n y) h.2 k.2
  char := by
    classical
    obtain ⟨H, h⟩ : ∃ H : Subgroup (twisted (ZMod 3)), ∀ a, a ∈ H ↔ a.1.1 = 1 := ⟨((MonoidHom.fst ..).comp (Subgroup.subtype _)).ker, fun _ => .rfl⟩
    refine ⟨by simp [super], fun a b => ?_, posSemidef_extend (φ := fun a : twisted (ZMod 3) => super a) H (by simp +contextual [super, h]) (posSemidef_of_local fun s => ?_)⟩
    · exact ite_congr (propext (mul_eq_one_comm (a := a.1.1))) (fun _ => congrArg _ (halfDet_comm a.1.2.1 b.1.2.1)) fun _ => rfl
    have d (a : H) := hasDet_twisted a.1.2 ((h _).1 a.2)
    obtain ⟨I, c⟩ := (s.eventually_all.2 fun a _ => (d a).and (d a).inv).exists
    obtain ⟨n, v, e⟩ := exists_gram I
    let w (a : H) : EuclideanSpace ℂ (Fin n) := .toLp 2 (v a.1.1.2.1 ·)
    refine ⟨_, posSemidef_of_form (K := fun a b => inner ℂ (w a) (w b)) (by simp) fun s c => by rw [form_inner, inner_self_eq_norm_sq_to_K]; positivity,
      fun a x b y => (ite_eq_left ((h _).1 (a⁻¹ * b).2)).trans ?_⟩
    simp [w, e _ _ a.1.2.1 (c a x).2.1 (c b y).1.1, PiLp.inner_apply, mul_comm]

end GaussianFoundations.Nullstellensatz.Gates
