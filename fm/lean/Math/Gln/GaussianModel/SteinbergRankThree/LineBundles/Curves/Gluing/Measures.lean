import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Gluing.EulerCharacteristics
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Gluing.VectorMeasureIntegral

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Gluing
open CategoryTheory NefGradedModule
open scoped Classical
universe u
variable {M : Weights} {C : Coefficients} (F : Factor M C) (n : ℕ) (j : Fin C.m) {j' : Fin C.m} {U V : Set C.X}

theorem measurable_cell (u : MeasurableSet U) : MeasurableSet (C.colour ⁻¹' {j} ∩ U) := (C.measurable_colour trivial).inter u

theorem tame_coef : Tame C.coef :=
  let ⟨c, h⟩ := C.bounded; ⟨measurable_pi_iff.2 C.measurable, .Icc 0 fun _ => c, isCompact_Icc, fun x => ⟨C.nonneg x, h x⟩⟩

def eqn (U : Set C.X) : eff F :=
  if u : MeasurableSet U then n • ⟨_, F.bump_nonneg (measurable_cell j u), F.bump_mem (measurable_cell j u)⟩ else 0

theorem coe_eqn (u : MeasurableSet U) : (eqn F n j U).1 = n • F.bump (C.colour ⁻¹' {j} ∩ U) := by simp [eqn, u]

theorem eqn_add (k U) : eqn F (n + k) j U = eqn F n j U + eqn F k j U := by unfold eqn; split_ifs <;> simp [add_nsmul]

theorem eqn_union (u : MeasurableSet U) (v : MeasurableSet V) (d : Disjoint U V) : eqn F n j (U ∪ V) = eqn F n j U + eqn F n j V := by
  ext; simp [coe_eqn, u, v, Set.inter_union_distrib_left, F.bump_union (measurable_cell j u) (measurable_cell j v) (by grind)]

theorem eqn_compl (u : MeasurableSet U) : eqn F n j .univ = eqn F n j U + eqn F n j Uᶜ := by
  simpa using eqn_union F n j u u.compl disjoint_compl_right

variable {F n j}

theorem coprime_eqn (u : MeasurableSet U) (v : MeasurableSet V) (h : F.bump (C.colour ⁻¹' {j} ∩ U) ⊓ F.bump (C.colour ⁻¹' {j'} ∩ V) = 0) :
    Coprime (eqn F n j U) (eqn F n j' V) := by
  simpa only [Coprime, coe_eqn, u, v] using F.coprime n (measurable_cell j u) (measurable_cell j' v) h

theorem coprime_of_disjoint (u : MeasurableSet U) (v : MeasurableSet V) (d : Disjoint U V) : Coprime (eqn F n j U) (eqn F n j V) :=
  coprime_eqn u v (F.bump_inf (j := j) (measurable_cell j u) (measurable_cell j v) (by grind) (by grind))

variable {R : Type u} [Ring R] [Length R] {P Q : NefGradedModule M R} [Fact P.Good] [Fact Q.Good] {δ ε : eff F} {A B D : Def F P}

structure Piece (δ : eff F) (A B : Def F P) : Prop where
  le : B ≤ A
  kills : Kills δ A.1 B

namespace Piece

theorem refl : Piece δ A A := ⟨le_rfl, .refl⟩
theorem trans (h : Piece δ A D) (k : Piece ε D B) : Piece (δ + ε) A B := ⟨k.le.trans h.le, h.kills.trans k.kills⟩
theorem inf (h : Piece δ A B) (D) : Piece δ (A ⊓ D) (B ⊓ D) := ⟨inf_le_inf_right D h.le, h.kills.inf .refl⟩
theorem sup (h : Piece δ A B) (D) : Piece δ (A ⊔ D) (B ⊔ D) := ⟨sup_le_sup_right h.le D, h.kills.sup .refl⟩
theorem map (h : Piece δ A B) (u : P ⟶ Q) : Piece δ (Def.map u A) (Def.map u B) := ⟨(Def.gc u).monotone_l h.le, h.kills.map u⟩
theorem upper (h : Piece δ A B) (l : B ≤ D) (r : D ≤ A) : Piece δ A D := ⟨r, h.kills.mono le_rfl l⟩
theorem lower (h : Piece δ A B) (l : B ≤ D) (r : D ≤ A) : Piece δ D B := ⟨l, h.kills.mono r le_rfl⟩

theorem of_image (δ) (l : B ≤ A) : Piece δ A (image δ A ⊔ B) := ⟨sup_le (image_le δ A) l, (onto_image δ A).kills.mono le_rfl le_sup_left⟩

theorem split (h : Piece (δ + ε) A B) : ∃ D, Piece δ A D ∧ Piece ε D B :=
  ⟨_, of_image δ h.le, le_sup_right, ((onto_image δ A).cancel h.kills).sup_le .refl⟩

theorem vec_eq (h : Piece δ A B) (k : Piece ε A B) (c : Coprime δ ε) : vec A = vec B := by simpa [h.le] using c.vec_sup h.kills k.kills

theorem cut (h : Piece (eqn F n j .univ) A B) (u : MeasurableSet U) : ∃ D, Piece (eqn F n j U) A D ∧ Piece (eqn F n j Uᶜ) D B :=
  split (eqn_compl F n j u ▸ h)

end Piece

variable (n j) in
def charge (A B : Def F P) (U : Set C.X) : C.T → ℝ := if MeasurableSet U then vec A - vec (image (eqn F n j U) A ⊔ B) else 0

theorem charge_eq (u : MeasurableSet U) (h : Piece (eqn F n j U) A D) (k : Piece (eqn F n j Uᶜ) D B) : charge n j A B U = vec A - vec D := by
  have c : Coprime (eqn F n j U) _ := coprime_of_disjoint u u.compl disjoint_compl_right
  have (ε : eff F) : Kills ε (image (eqn F n j U) A ⊔ B).1 D := ((onto_image _ A).cancel (h.kills.trans .refl)).sup_le (.of_le k.le)
  rw [charge, ite_eq_left u, ← c.vec_sup (this _) (this _), sup_comm _ D,
    c.vec_sup ((Piece.of_image _ (k.le.trans h.le)).kills.mono h.le le_rfl) (k.kills.mono le_rfl le_sup_right)]

theorem exists_charge (l : B ≤ A) (n j U) : ∃ D, B ≤ D ∧ D ≤ A ∧ charge n j A B U = vec A - vec D := by
  unfold charge; split_ifs
  exacts [⟨_, le_sup_right, (Piece.of_image _ l).le, rfl⟩, ⟨A, by simpa⟩]

theorem bump_empty : F.bump ∅ = 0 := by simpa using F.bump_union .empty .empty (by simp)

theorem curve_le_base (j : Fin C.m) (t) : F.base - ∑ i, F.curve t i ∈ F.cone := by
  simpa [show Set.Iio (⟨0, j.pos⟩ : Fin C.m) = ∅ by grind, bump_empty] using F.le_base ⟨0, j.pos⟩ t

theorem vec_le_top (j : Fin C.m) (A : Def F P) : vec A ≤ vec (⊤ : Def F P) := vec_le_of_onto .zero 0 (by simpa using curve_le_base j) le_top

namespace Piece
variable (h : Piece (eqn F n j .univ) A B)
include h

theorem isCharge : IsCharge (charge n j A B) where
  union {U V} u v d := by
    obtain ⟨D, p, q⟩ := h.cut (u.union v)
    have e := eqn_compl F n j (u.union v)
    rw [charge_eq (u.union v) p q]; rw [eqn_union F n j u v d] at p e
    obtain ⟨X, x, x'⟩ := p.split
    obtain ⟨Y, y, y'⟩ := split (add_comm (eqn F n j U) _ ▸ p)
    have c : Coprime (eqn F n j U) _ := coprime_of_disjoint u v d
    rw [charge_eq u x (by convert x'.trans q using 1; simpa [eqn_compl F n j u, add_assoc] using e),
      charge_eq v y (by convert y'.trans q using 1; simpa [eqn_compl F n j v, add_assoc, add_left_comm (eqn F n j U)] using e)]
    linear_combination -(x.upper le_sup_left (sup_le x.le y.le)).vec_eq (y.upper le_sup_right (sup_le x.le y.le)) c +
      (x'.lower (le_inf x'.le y'.le) inf_le_left).vec_eq (y'.lower (le_inf x'.le y'.le) inf_le_right) c.symm - vec_sup_add_inf X Y
  bounded := ⟨vec A - vec (⊤ : Def F P), fun U => by obtain ⟨D, -, -, e⟩ := exists_charge h.le n j U; grw [e, vec_le_top j D]⟩

theorem charge_inf_sup (K) : charge n j A B = charge n j (A ⊓ K) (B ⊓ K) + charge n j (A ⊔ K) (B ⊔ K) := funext fun U => by
  by_cases u : MeasurableSet U
  · obtain ⟨D, p, q⟩ := h.cut u
    rw [Pi.add_apply, charge_eq u p q, charge_eq u (p.inf K) (q.inf K), charge_eq u (p.sup K) (q.sup K)]
    linear_combination vec_sup_add_inf D K - vec_sup_add_inf A K
  · simp [charge, u]

theorem charge_ker_map (f : P ⟶ Q) :
    charge n j A B = charge n j (A ⊓ Def.comap f ⊥) (B ⊓ Def.comap f ⊥) + charge n j (Def.map f A) (Def.map f B) := funext fun U => by
  by_cases u : MeasurableSet U
  · obtain ⟨D, p, q⟩ := h.cut u
    rw [Pi.add_apply, charge_eq u p q, charge_eq u (p.inf _) (q.inf _), charge_eq u (p.map f) (q.map f)]
    linear_combination vec_ker_add_map f D - vec_ker_add_map f A
  · simp [charge, u]

theorem charge_add (k) : charge (n + k) j A B = charge n j A B := funext fun U => by
  by_cases u : MeasurableSet U
  · obtain ⟨D, p, q⟩ := h.cut u
    rw [charge_eq u p q, charge_eq u (eqn_add F .. ▸ p.trans refl) (eqn_add F .. ▸ q.trans refl)]
  · simp [charge, u]

end Piece

theorem exists_projection {T ι : Type*} [Fintype T] (w : ι → T → ℝ) : ∃ π : (T → ℝ) →L[ℝ] T → ℝ,
    (∀ v i, π v ⬝ᵥ w i = v ⬝ᵥ w i) ∧ ∀ v, (∀ i, v ⬝ᵥ w i = 0) → π v = 0 := by
  let f : (T → ℝ) →ₗ[ℝ] ι → ℝ := Matrix.vecMulLinear (.of fun t i => w i t)
  obtain ⟨g, e⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  exact ⟨(g ∘ₗ f.rangeRestrict).toContinuousLinearMap, fun v i => congr(($e (f.rangeRestrict v)).1 i),
    fun v h => by simp [show f.rangeRestrict v = 0 from Subtype.ext (funext h)]⟩

theorem Piece.agree (h : Piece (eqn F 1 j .univ) A B) (k : Piece (eqn F 1 j' .univ) A B) :
    integral (charge 1 j A B) C.coef = integral (charge 1 j' A B) C.coef := by
  obtain rfl | ne := eq_or_ne j j'; rfl
  obtain ⟨π, e, z⟩ := exists_projection fun D : Set.Icc B A => vec A - vec D.1
  replace e (j v U) : π v ⬝ᵥ charge 1 j A B U = v ⬝ᵥ charge 1 j A B U := by
    obtain ⟨D, l, r, s⟩ := exists_charge h.le 1 j U
    exact s ▸ e v ⟨D, l, r⟩
  have t : Tame (π ∘ C.coef) := let ⟨m, K, c, l⟩ := tame_coef (C := C); ⟨π.measurable.comp m, _, c.image π.continuous, fun x => ⟨_, l x, rfl⟩⟩
  have c {S} (s : MeasurableSet S) : Coprime (eqn F 1 j (π ∘ C.coef ⁻¹' S)) (eqn F 1 j' (π ∘ C.coef ⁻¹' S)ᶜ) := by
    have u := t.1 s
    refine coprime_eqn u u.compl (not_not.1 fun o => ?_)
    obtain ⟨x, ⟨-, p⟩, y, ⟨-, q⟩, a⟩ := F.agree (measurable_cell j u) (measurable_cell j' u.compl) (by simp) (by simp) ne o
    have := z (C.coef x - C.coef y) fun ⟨D, l, r⟩ => by
      rw [vec, vec, ← map_sub]
      exact a _ (by simpa only [coe_eqn F _ _ .univ, one_smul, Set.inter_univ] using isForm r (h.upper l r).kills (k.upper l r).kills)
    simp_all [sub_eq_zero]
  rw [← h.isCharge.integral_comp tame_coef π (e j), ← k.isCharge.integral_comp tame_coef π (e j')]
  refine h.isCharge.integral_congr t k.isCharge fun S s => ?_
  obtain ⟨X, x, x'⟩ := h.cut (t.1 s)
  obtain ⟨Y, y, y'⟩ := k.cut (t.1 s)
  have d := c s.compl
  rw [Set.preimage_compl, compl_compl] at d
  rw [charge_eq (t.1 s) x x', charge_eq (t.1 s) y y', ← (c s).vec_sup (x.kills.mono y.le le_rfl) (y'.kills.mono le_rfl x'.le), sup_comm,
    d.vec_sup (x'.kills.mono le_rfl y'.le) (y.kills.mono x.le le_rfl)]

end SteinbergRankThree.Bundles.Curves.Gluing
