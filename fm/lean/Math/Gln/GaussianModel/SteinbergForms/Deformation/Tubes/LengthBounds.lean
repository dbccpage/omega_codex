import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Length

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Half.Coef Submodule
open SteinbergRankThree.Datum (ℓ)
open scoped Pointwise

variable [SteinbergRankThree.Datum] {𝕜 : Coef} {V W α : Type*} [AddCommGroup V] [Module 𝕜.int V] [AddCommGroup W] [Module 𝕜.int W]
  {X Y Z X' Z' : Submodule 𝕜.int V} {e e' : ℝ} {D : ℕ}

structure Thin (X Z : Submodule 𝕜.int V) (e : ℝ) : Prop where
  fin : FiniteMod X Z
  le : ordLen X Z ≤ e

theorem thin_of_fin (h : FiniteMod X Z) : Thin X Z (ordLen X Z) := ⟨h, le_rfl⟩

theorem thin_congr {X' Z' : Submodule 𝕜.int W} (h : Z.toAddSubgroup.relIndex X.toAddSubgroup = Z'.toAddSubgroup.relIndex X'.toAddSubgroup) :
    Thin X Z e ↔ Thin X' Z' e := by
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> simp_all only [FiniteMod, ordLen, ne_eq, not_false_eq_true]

theorem thin_map_iff (f : V →ₗ[𝕜.int] W) {Z} : Thin (X.map f) Z e ↔ Thin X (Z.comap f) e :=
  thin_congr (Z.toAddSubgroup.relIndex_comap f.toAddMonoidHom X.toAddSubgroup).symm

@[simp] theorem thin_sup_iff : Thin (X ⊔ Z) Z e ↔ Thin X Z e := thin_congr (by simp [sup_toAddSubgroup])

@[simp] theorem thin_inf_iff : Thin X (X ⊓ Z) e ↔ Thin X Z e := thin_congr (AddSubgroup.inf_relIndex_left X.toAddSubgroup Z.toAddSubgroup)

theorem thin_of_le (h : X ≤ Z) (p : 0 ≤ e) : Thin X Z e :=
  ⟨by rw [FiniteMod, AddSubgroup.relIndex_eq_one.2 (by exact h)]; simp, (ordLen_of_le h).trans_le p⟩

namespace Thin

theorem nonneg (h : Thin X Z e) : 0 ≤ e := (ordLen_nonneg ..).trans h.le

theorem weaken (h : Thin X Z e) (l : e ≤ e') : Thin X Z e' := ⟨h.fin, h.le.trans l⟩

theorem mono (h : Thin X Z e) (x : X' ≤ X) (z : Z ≤ Z') : Thin X' Z' e := ⟨(h.fin.mono_left x).mono_right z, (ordLen_mono x z h.fin).trans h.le⟩

theorem mono' (h : Thin X Z e) (x : X' ≤ X ⊔ Z') (z : Z ≤ Z') : Thin X' Z' e := (thin_sup_iff.2 (h.mono le_rfl z)).mono x le_rfl

theorem trans (h : Thin X Y e) (k : Thin Y Z e') : Thin X Z (e + e') := by
  have a := thin_inf_iff.2 h
  have b := thin_inf_iff.2 (k.mono (inf_le_right (a := X)) le_rfl)
  have f : FiniteMod X (X ⊓ Y ⊓ Z) := AddSubgroup.relIndex_ne_zero_trans b.fin a.fin
  exact mono ⟨f, ordLen_add inf_le_left inf_le_left f ▸ add_le_add a.le b.le⟩ le_rfl inf_le_right

theorem sup (h : Thin X Z e) (k : Thin Y Z e') : Thin (X ⊔ Y) Z (e + e') :=
  (h.mono' (Z' := Y ⊔ Z) (by order) le_sup_right).trans (thin_sup_iff.2 k)

theorem map (h : Thin X Z e) (f : V →ₗ[𝕜.int] W) : Thin (X.map f) (Z.map f) e := (thin_map_iff f).2 (h.mono le_rfl (le_comap_map ..))

theorem comap (h : Thin X Z e) (f : W →ₗ[𝕜.int] V) : Thin (X.comap f) (Z.comap f) e := (thin_map_iff f).1 (h.mono (map_comap_le ..) le_rfl)

theorem inf (h : Thin X Z e) (Y) : Thin (Y ⊓ X) (Y ⊓ Z) e := (thin_inf_iff.2 (h.mono (inf_le_right (a := Y)) le_rfl)).mono le_rfl (by order)

theorem iSup [Fintype α] {X : α → Submodule 𝕜.int V} {e : α → ℝ} (h : ∀ a, Thin (X a) Z (e a)) : Thin (⨆ a, X a) Z (∑ a, e a) := by
  rw [← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => exact thin_of_le bot_le le_rfl
  | cons a s _ k => rw [Finset.sup_cons, Finset.sum_cons]; exact (h a).sup k

end Thin

@[simp] theorem ell_ne_zero : (ℓ : 𝕜.int) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero

theorem ordLen_ell_pow (𝕜 : Coef) (D : ℕ) : ordLen ⊤ (Ideal.span {(ℓ : 𝕜.int) ^ D}) = D := by
  have : (1 : ℝ) < ℓ := one_lt_ell
  rw [ordLen, top_toAddSubgroup, AddSubgroup.relIndex_top_right, logb_index (pow_ne_zero _ ell_ne_zero)]
  simp [Real.logb_pow, this]

theorem thin_ell_pow (𝕜 : Coef) (D : ℕ) : Thin ⊤ (Ideal.span {(ℓ : 𝕜.int) ^ D}) D := by
  obtain rfl | n := eq_or_ne D 0
  · exact thin_of_le (by simp) (by simp)
  refine ⟨fun e => n ?_, (ordLen_ell_pow ..).le⟩
  have := ordLen_ell_pow 𝕜 D
  rw [ordLen, e] at this; simpa using this.symm

theorem thin_span [Fintype α] {x : α → V} (h : ∀ a, (ℓ : 𝕜.int) ^ D • x a ∈ Z) : Thin (span 𝕜.int (.range x)) Z (Fintype.card α * D) := by
  rw [span_range_eq_iSup]
  refine (Thin.iSup (e := fun _ => D) fun a => ?_).weaken (by simp)
  rw [LinearMap.span_singleton_eq_range, ← Submodule.map_top, thin_map_iff]
  exact (thin_ell_pow 𝕜 D).mono le_rfl ((Ideal.span_singleton_le_iff_mem _).2 (h a))

theorem thin_finset {s : Finset V} (h : ∀ x ∈ s, (ℓ : 𝕜.int) ^ D • x ∈ Z) : Thin (span 𝕜.int s) Z (s.card * D) := by
  simpa using thin_span (x := ((↑) : s → V)) fun a => h a a.2

theorem relIndex_pi [Fintype α] {R : Type*} [Ring R] [Module R V] (X Z : α → Submodule R V) :
    (pi .univ Z).toAddSubgroup.relIndex (pi .univ X).toAddSubgroup = ∏ a, (Z a).toAddSubgroup.relIndex (X a).toAddSubgroup := by
  let f : (pi .univ X).toAddSubgroup →+ ∀ a, X a ⧸ (Z a).comap (X a).subtype :=
    { toFun x a := Submodule.Quotient.mk ⟨x.1 a, x.2 a trivial⟩, map_zero' := rfl, map_add' _ _ := rfl }
  have k : f.ker = (pi .univ Z).toAddSubgroup.addSubgroupOf _ := by
    ext x; exact funext_iff.trans (forall_congr' fun a => (Submodule.Quotient.mk_eq_zero _).trans (by simp))
  have s : Function.Surjective f := fun y => by
    choose x e using fun a => Submodule.Quotient.mk_surjective _ (y a)
    exact ⟨⟨fun a => (x a).1, fun a _ => (x a).2⟩, funext e⟩
  rw [AddSubgroup.relIndex, ← k, AddSubgroup.index_ker, f.range_eq_top.2 s, AddSubgroup.card_top, Nat.card_pi]; rfl

section

variable [Fintype α] {X Z : α → Submodule 𝕜.int V}

theorem finiteMod_pi (h : ∀ a, FiniteMod (X a) (Z a)) : FiniteMod (pi .univ X) (pi .univ Z) := by
  rw [FiniteMod, relIndex_pi]; exact Finset.prod_ne_zero_iff.2 fun a _ => h a

theorem ordLen_pi (h : ∀ a, FiniteMod (X a) (Z a)) : ordLen (pi .univ X) (pi .univ Z) = ∑ a, ordLen (X a) (Z a) := by
  rw [ordLen, relIndex_pi, Nat.cast_prod, Real.logb_prod _ _ fun a _ => Nat.cast_ne_zero.2 (h a)]; rfl

theorem Thin.pi {e : α → ℝ} (h : ∀ a, Thin (X a) (Z a) (e a)) : Thin (pi .univ X) (pi .univ Z) (∑ a, e a) :=
  ⟨finiteMod_pi fun a => (h a).fin, (ordLen_pi fun a => (h a).fin).trans_le (Finset.sum_le_sum fun a _ => (h a).le)⟩

end

theorem thin_ker (f : V →ₗ[𝕜.int] W) {Z' : Submodule 𝕜.int W} (h : FiniteMod X Z) (z : Z ≤ Z'.comap f) :
    Thin (X ⊓ Z'.comap f) Z (ordLen X Z - ordLen (X.map f) Z') := by
  have := ordLen_add (inf_le_inf_left X z) inf_le_left (thin_inf_iff.2 (thin_of_fin h)).fin
  rw [ordLen_inf, ordLen_inf, show X ⊓ Z = X ⊓ Z'.comap f ⊓ Z by order, ordLen_inf, ← ordLen_map] at this
  exact ⟨h.mono_left inf_le_left, by linarith⟩

theorem Thin.ker {f : V →ₗ[𝕜.int] V} (k : Thin X (X.map f ⊔ Z) e) (h : FiniteMod X Z) (l : Z ≤ X) (x : X.map f ≤ X) (z : Z ≤ Z.comap f) :
    Thin (X ⊓ Z.comap f) Z e := by
  have := ordLen_add le_sup_right (sup_le x l) h
  rw [ordLen_sup] at this
  exact (thin_ker f h z).weaken (by linarith [k.le])

theorem Thin.torsion {c : 𝕜.int} (k : Thin X (c • X ⊔ Z) e) (h : FiniteMod X Z) (l : Z ≤ X) (y : Y ≤ X) (z : ∀ x ∈ Y, c • x ∈ Z) : Thin Y Z e :=
  (Thin.ker (f := DistribSMul.toLinearMap _ _ c) k h l (smul_le_self_of_tower c X) fun _ => Z.smul_mem c).mono (le_inf y z) le_rfl

end SteinbergForms.Deform.Tube
