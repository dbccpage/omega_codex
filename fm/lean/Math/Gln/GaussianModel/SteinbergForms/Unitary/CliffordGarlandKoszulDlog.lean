import Gln.GaussianModel.SteinbergForms.Unitary.Cech
import Gln.GaussianModel.SteinbergForms.Unitary.BalancedForms.Main

namespace SteinbergForms.Unitary
open Minors Finset Module

variable {m q p n : ℕ} {E F Y : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {e c d : Fin (m + 1) → End ℝ E} {x : E}

namespace IsHecke
variable (h : IsHecke q e)
include h

theorem of_separating [Fintype Y] {f : _ → End ℝ F} (φ : Y → F →ₗ[ℝ] E) (eq : ∀ y k x, φ y (f k x) = e k (φ y x)) (inj : ∀ x, (∀ y, φ y x = 0) → x = 0) :
    IsHecke q f := by
  have i {a b} (k : ∀ y, φ y a = φ y b) : a = b := sub_eq_zero.1 (inj _ (by simp [k]))
  have := h.finite
  obtain ⟨B, s, p, a⟩ := h.inner
  refine ⟨h.one_lt, h.two_le, .of_injective (.pi φ) fun _ _ k => i (congrFun k), fun k => ?_, fun a b => ?_, fun k => ?_,
    ⟨∑ y, B.compl₁₂ (φ y) (φ y), fun x _ => by simp [s (φ _ x)], fun x n => ?_, by simp [eq, a]⟩, fun k => inj _ fun y => h.free (by simp [← eq, k])⟩
  · exact LinearMap.ext fun x => i fun y => by simpa [eq] using congr($(h.idem k) (φ y x))
  · exact LinearMap.ext fun x => i fun y => by simpa [eq] using congr($((h.comm a b).eq) (φ y x))
  · exact LinearMap.ext fun x => i fun y => by simpa [eq] using congr($(h.braid k) (φ y x))
  obtain ⟨y, n⟩ := not_forall.1 (mt (inj x) n)
  simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply]
  exact sum_pos' (fun y _ => (eq_or_ne (φ y x) 0).elim (by simp +contextual) (p _ · |>.le)) ⟨y, mem_univ _, p _ n⟩

theorem restrict {U : Submodule ℝ E} (s : ∀ k, ∀ x ∈ U, e k x ∈ U) : IsHecke q fun k => (e k).restrict (s k) :=
  h.of_separating (fun _ : Unit => U.subtype) (fun _ _ _ => rfl) (by simp)

theorem exists_harmonic : ∃ H : End ℝ E, (∀ k x, e k (H x) = 0 ∧ H (e k x) = 0) ∧ (∀ x, (∀ k, e k x = 0) → H x = x) ∧
    ∀ T, (∀ k, Commute T (e k)) → Commute T H := by
  have := h.finite
  obtain ⟨B, -, p, a⟩ := h.inner
  have z {x} (k : B x x = 0) : x = 0 := by_contra (p x · |>.ne' k)
  have ker (x) : (∑ k, e k) x = 0 ↔ ∀ k, e k x = 0 := by
    refine ⟨fun s k => z ((sum_eq_zero_iff_of_nonneg (f := fun k => B (e k x) (e k x)) fun k _ =>
      (eq_or_ne (e k x) 0).elim (by simp +contextual) (p _ · |>.le)).1 ?_ k (mem_univ k)), by simp +contextual⟩
    simpa [a, ← End.mul_apply, h.idem] using congr(B x $s)
  have c : IsCompl (LinearMap.ker (∑ k, e k)) (LinearMap.range (∑ k, e k)) :=
    (Submodule.isCompl_iff_disjoint _ _ (by rw [add_comm, LinearMap.finrank_range_add_finrank_ker])).2 <| Submodule.disjoint_def.2 fun x k ⟨y, s⟩ =>
      z (by simpa [← a, (ker x).1 k] using congr(B x $s.symm))
  obtain ⟨H, one, two, three⟩ : ∃ H : End ℝ E, (∀ x k, e k (H x) = 0) ∧ (∀ x y, (∀ k, e k x = 0) → H (x + (∑ k, e k) y) = x) ∧ ∀ x, ∃ y, x = H x + (∑ k, e k) y := by
    refine ⟨Submodule.projection _ _ c, fun x => (ker _).1 (Submodule.projection_apply_mem c x), fun x y k => ?_, fun x => ?_⟩
    · rw [map_add, (Submodule.projection_apply_eq_zero_iff c).2 ⟨y, rfl⟩, add_zero, Submodule.projection_eq_self_iff]; exact (ker x).2 k
    obtain ⟨y, s⟩ := Submodule.sub_projection_mem c x
    exact ⟨y, by rw [s, add_sub_cancel]⟩
  refine ⟨H, fun k x => ⟨one x k, ?_⟩, fun x k => by simpa using two x 0 k, fun T t => LinearMap.ext fun x => ?_⟩
  · obtain ⟨y, s⟩ := three (e k x)
    exact z (by simpa [← a, one] using congr(B (H (e k x)) $s.symm))
  obtain ⟨y, s⟩ := three x
  have t (k x) : e k (T x) = T (e k x) := congr($((t k).eq.symm) x)
  refine (two (T (H x)) (T y) (by simp [t, one])).symm.trans (congrArg H ?_)
  simpa [t] using congr(T $s.symm)

end IsHecke

theorem mem_ofDegree : x ∈ ofDegree c d p ↔ ∑ k, c k (d k x) = (p : ℝ) • x := by simp [ofDegree]

theorem mem_walls {S} : x ∈ walls q e c d S ↔ ∀ k ∉ S, e k x + normal q c d k x = x := by simp [walls]

namespace Clifford
variable (h : IsClifford c d)
include h

theorem dc (k l x) : d k (c l x) = (if k = l then x else 0) - c l (d k x) :=
  eq_sub_of_add_eq (congr($(h.dc k l) x).trans (by split <;> rfl))

theorem cc (k l x) : c k (c l x) = -c l (c k x) := eq_neg_of_add_eq_zero_left congr($(h.cc k l) x)

theorem dd (k l x) : d k (d l x) = -d l (d k x) := eq_neg_of_add_eq_zero_left congr($(h.dd k l) x)

theorem cdc (k j l x) : c k (d j (c l x)) = c l (c k (d j x)) + if j = l then c k x else 0 := by
  rw [dc h, map_sub, cc h k l, apply_ite (c k), map_zero, sub_neg_eq_add, add_comm]

theorem koszul_comm_c_d_d (k j l x) : c k (d j (d l x)) = d l (c k (d j x)) - if l = k then d j x else 0 := by rw [dc h, dd h j l]; simp

theorem eq_zero {s : Finset _} {t : ℝ} (k : ∑ k ∈ s, c k (d k x) = t • x) (o : t < 0 ∨ #s < t) : x = 0 := by
  induction s using Finset.induction_on generalizing x t with
  | empty => exact (smul_eq_zero.1 k.symm).resolve_left (by simpa using o)
  | insert a s n i =>
    rw [sum_insert n] at k; rw [card_insert_of_notMem n] at o; push_cast at o
    have z : d a x = 0 := i (t := t - 1) (by
      have u : d a (d a x) = 0 := by linear_combination (norm := module) (2⁻¹ : ℝ) • dd h a a x
      have := congr(d a $k)
      rw [map_add, dc h a a, u] at this
      simpa [koszul_comm_c_d_d h, n, sub_smul, eq_sub_iff_add_eq'] using this) (by grind)
    exact i (t := t) (by simpa [z] using k) (by grind)

theorem degree_c (l x) : ∑ k, c k (d k (c l x)) = c l (∑ k, c k (d k x) + x) := by simp [cdc h, sum_add_distrib]

theorem degree_d (l x) : ∑ k, c k (d k (d l x)) = d l (∑ k, c k (d k x) - x) := by simp [koszul_comm_c_d_d h]

theorem homotopy (l x) : (∑ k, c k) (d l x) = x - d l ((∑ k, c k) x) := by simp [dc h]

theorem normal_sum (k x) : normal q c d k ((∑ k, c k) x) = (∑ k, c k) (normal q c d k x) := by
  have a (j) : c k (d j ((∑ k, c k) x)) = (∑ k, c k) (c k (d j x)) + c k x := by simp [cdc h, sum_add_distrib]
  generalize ∑ k, c k = ε at a
  simp [normal, a]; match_scalars <;> field_simp; ring

theorem degree_mem {S} (ec : ∀ k l x, e k (c l x) = c l (e k x)) (ed : ∀ k l x, e k (d l x) = d l (e k x)) (w : x ∈ walls q e c d S) :
    ∑ k, c k (d k x) ∈ walls q e c d S := by
  obtain ⟨D, deg⟩ : ∃ D : End ℝ E, ∀ x, D x = ∑ k, c k (d k x) := ⟨∑ k, c k * d k, by simp⟩
  have a (k l) : D (c k (d l x)) = c k (d l (D x)) := by rw [deg, degree_c h, degree_d h, map_sub, sub_add_cancel, deg]
  have b (k) : D (e k x) = e k (D x) := by simp [deg, ec, ed]
  exact deg x ▸ mem_walls.2 fun k n => by simpa [normal, a, b] using congrArg D (mem_walls.1 w k n)

end Clifford

open Clifford
variable (h : IsHecke q e) (cl : IsClifford c d) (ec : ∀ k l x, e k (c l x) = c l (e k x)) (ed : ∀ k l x, e k (d l x) = d l (e k x))
include h cl ec ed

theorem IsHecke.exactAt (le : p ≤ m) (harm : p = 0 → ∀ x, (∀ k, e k x = 0) → x = 0) (short : n ≤ m + 1) : ExactAt (walls q e c d · ⊓ ofDegree c d p) n := by
  have acyclic {p n} (a : 0 < p) (b : p ≤ m) := (h.acyclic cl (fun k l => LinearMap.ext (ec k l)) (fun k l => LinearMap.ext (ed k l)) a b).exactAt (n := n)
  obtain rfl | pos := p.eq_zero_or_pos
  swap; · exact acyclic pos le
  let V (p S) := walls q e c d S ⊓ ofDegree c d p
  have mono (p) : Monotone (V p) := fun _ _ s => inf_le_inf_right _ (biInf_mono fun _ => mt (@s _))
  have into (p S x) (k : x ∈ V p S) : (∑ k, c k) x ∈ V (p + 1) S ⊓ LinearMap.ker (∑ k, c k) := by
    refine ⟨⟨mem_walls.2 fun l n => ?_, ?_⟩, ?_⟩
    · rw [normal_sum cl]; simpa only [map_add, LinearMap.sum_apply, map_sum, ec] using congrArg (∑ k, c k :) (mem_walls.1 k.1 l n)
    · rw [LinearMap.sum_apply]; exact Submodule.sum_mem _ fun l _ => mem_ofDegree.2 (by rw [degree_c cl, mem_ofDegree.1 k.2]; simp [add_smul])
    have : ∑ k, ∑ l, c l (c k x) = -∑ k, ∑ l, c l (c k x) := by rw [sum_comm]; simp only [← sum_neg_distrib, ← cc cl]; exact sum_comm
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sum_apply, map_sum]
    linear_combination (norm := module) (2⁻¹ : ℝ) • this
  have onto (p S) : Set.Nonempty S → V (p + 1) S ⊓ LinearMap.ker (∑ k, c k) ≤ (V p S).map (∑ k, c k) := fun ⟨v, m⟩ x ⟨⟨a, b⟩, (z : _ = _)⟩ =>
    ⟨d v x, ⟨mem_walls.2 fun k n => by simpa [normal, koszul_comm_c_d_d cl, ed, ne_of_mem_of_not_mem m n] using congrArg (d v) (mem_walls.1 a k n),
      mem_ofDegree.2 (by rw [degree_d cl, mem_ofDegree.1 b]; simp [add_smul])⟩, by rw [homotopy cl, z, map_zero, sub_zero]⟩
  suffices ∀ p, p + n ≤ m + 1 → ExactAt (V (p + 1) · ⊓ LinearMap.ker (∑ k, c k)) n from
    (this 0 (by omega)).comap _ (into 0) (onto 0) (mono 0) fun S x k z => by
      have : d 0 x = 0 := eq_zero cl (s := univ) (t := -1) (by rw [degree_d cl, mem_ofDegree.1 k.2]; simp) (by simp)
      simpa only [this, z, map_zero, sub_zero] using (homotopy cl 0 x).symm
  clear short
  induction n with
  | zero => exact fun _ _ => .zero
  | succ n i =>
    intro p l
    by_cases o : p < m
    · exact (acyclic p.succ_pos o).ker _ (into _) (onto _) (i _ (by omega)) (mono _)
    obtain ⟨rfl, rfl⟩ : m = p ∧ n = 0 := by omega
    have one : (1 : Fin (m + 1)) ≠ 0 := by have := h.two_le; simp; omega
    refine fun z a b => ⟨0, .zero, fun | [v], _ => .trans (by simp) (harm rfl _ fun k => ?_).symm⟩
    rw [show z [v] = z [k + 1] by simpa [delta_cons, sub_eq_zero] using b [k + 1, v] rfl]
    obtain ⟨⟨w, t⟩, -⟩ := a.2 [k + 1]
    generalize z [k + 1] = x at w t
    have top : c k x = 0 := eq_zero cl (s := univ) (t := (m + 1 : ℕ) + 1) (by rw [degree_c cl, mem_ofDegree.1 t]; simp [add_smul]) (by simp)
    have (j : Fin (m + 1)) : c k (d j x) = if j = k then x else 0 := (sub_eq_zero.1 (by rw [← dc cl, top, map_zero])).symm
    simpa [normal, this, one] using mem_walls.1 w k (by simp [one])

theorem IsHecke.exactAt_on {U : Submodule ℝ E} (se : ∀ k, ∀ x ∈ U, e k x ∈ U) (sc : ∀ k, ∀ x ∈ U, c k x ∈ U) (sd : ∀ k, ∀ x ∈ U, d k x ∈ U) (le : p ≤ m)
    (harm : p = 0 → ∀ x ∈ U, (∀ k, e k x = 0) → x = 0) (short : n ≤ m + 1) : ExactAt (walls q e c d · ⊓ ofDegree c d p ⊓ U) n := by
  have k := (h.restrict se).exactAt (c := fun k => (c k).restrict (sc k)) (d := fun k => (d k).restrict (sd k))
    ⟨fun k l => by ext x; exact congr($(cl.cc k l) x), fun k l => by ext x; exact congr($(cl.dd k l) x),
      fun k l => by ext x; refine congr($(cl.dc k l) x).trans ?_; split <;> rfl⟩
    (fun _ _ _ => Subtype.ext (ec ..)) (fun _ _ _ => Subtype.ext (ed ..)) le (fun z x k => Subtype.ext (harm z x x.2 fun l => congr($(k l).1))) short
  have eq (S) (x : U) : x ∈ walls q (fun k => (e k).restrict (se k)) (fun k => (c k).restrict (sc k)) (fun k => (d k).restrict (sd k)) S ⊓
      ofDegree (fun k => (c k).restrict (sc k)) (fun k => (d k).restrict (sd k)) p ↔ x.1 ∈ walls q e c d S ⊓ ofDegree c d p := by
    simp [mem_walls, mem_ofDegree, normal, Subtype.ext_iff]
  exact k.map U.subtype (fun S x m => ⟨(eq S x).1 m, x.2⟩) (fun S _ x m => ⟨⟨x, m.2⟩, (eq S _).2 m.1, rfl⟩) Subtype.val_injective

end SteinbergForms.Unitary
