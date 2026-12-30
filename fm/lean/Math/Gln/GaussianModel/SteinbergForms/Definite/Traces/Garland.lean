import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Module

namespace SteinbergForms.Definite.Traces
open Module Finset Submodule
open scoped RealInnerProductSpace

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A B Z : Submodule ℝ E} {κ α β : ℝ} {x y : E}

noncomputable def quad (α β : ℝ) (x y : E) := α * ‖x‖ ^ 2 + 2 * ⟪x, y⟫ + β * ‖y‖ ^ 2

theorem quad_comm : quad α β x y = quad β α y x := by simp only [quad, real_inner_comm x]; ring

theorem abs_inner_le {s t : ℝ} (p : 0 ≤ s) (q : 0 ≤ t) (h : ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ s * t) : |2 * ⟪x, y⟫| ≤ s + t := by
  have := real_inner_mul_inner_self_le x y
  simp only [real_inner_self_eq_norm_sq] at this
  exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (s - t)]) (add_nonneg p q)

theorem quad_add {z w} (p : x ∈ Zᗮ) (q : y ∈ Zᗮ) (a : z ∈ Z) (b : w ∈ Z) : quad α β (x + z) (y + w) = quad α β x y + quad α β z w := by
  simp only [quad, norm_add_sq_real, inner_add_left, inner_add_right, q _ a, inner_left_of_mem_orthogonal a p, inner_left_of_mem_orthogonal b p,
    inner_left_of_mem_orthogonal b q]
  ring

variable [FiniteDimensional ℝ E]

def Angle (κ : ℝ) (A B : Submodule ℝ E) : Prop := ∀ x ∈ A, x ∈ (A ⊓ B)ᗮ → ‖B.starProjection x‖ ^ 2 ≤ κ * ‖x‖ ^ 2

theorem sub_proj_mem (h : Z ≤ A) (x) : x - A.starProjection x ∈ Zᗮ := orthogonal_le h (sub_starProjection_mem_orthogonal x)

theorem proj_mem (h : Z ≤ A) (p : x ∈ Zᗮ) : A.starProjection x ∈ Zᗮ := (sub_mem_iff_right _ p).1 (sub_proj_mem h x)

theorem inner_proj (h : y ∈ A) : ⟪A.starProjection x, y⟫ = ⟪x, y⟫ := by rw [inner_starProjection_left_eq_right, starProjection_eq_self_iff.2 h]

theorem exists_sum_proj {I : Finset ι} {V : ι → Submodule ℝ E} (h : x ∈ Z ⊔ I.sup V) : ∃ v ∈ Zᗮ, x - ∑ k ∈ I, (V k).starProjection v ∈ Z := by
  have le : Z ⊔ I.sup V ≤ Z ⊔ Zᗮ.map (∑ k ∈ I, (V k).starProjection.toLinearMap) := by
    refine sup_le le_sup_left (Finset.sup_le fun k m => orthogonal_le_orthogonal_iff.1 fun y p => ?_)
    have e := p _ (mem_sup_right ⟨y, orthogonal_le le_sup_left p, rfl⟩)
    simp only [LinearMap.sum_apply, sum_inner, ContinuousLinearMap.coe_coe] at e
    rw [sum_congr rfl fun k _ => (real_inner_comm ..).trans (inner_proj (starProjection_apply_mem (V k) y)).symm] at e
    exact (starProjection_apply_eq_zero_iff _).1 (inner_self_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => real_inner_self_nonneg).1 e k m))
  obtain ⟨z, p, _, ⟨v, q, rfl⟩, rfl⟩ := mem_sup.1 (le h)
  exact ⟨v, q, by simpa⟩

namespace Angle

theorem nonneg (h : Angle (α * β) A B) (a : 0 ≤ α) (b : 0 ≤ β) (p : x ∈ A) (q : y ∈ B) (o : x ∈ (A ⊓ B)ᗮ) : 0 ≤ quad α β x y := by
  have := (abs_le.1 (abs_inner_le (x := B.starProjection x) (y := y) (s := α * ‖x‖ ^ 2) (t := β * ‖y‖ ^ 2) (by positivity) (by positivity)
    (by grw [h x p o]; exact le_of_eq (by ring)))).1
  rw [inner_proj q] at this
  unfold quad; linarith

theorem nonneg_of_sub (h : Angle (α * β) A B) (a : 0 ≤ α) (b : 0 ≤ β) (v) : 0 ≤ quad α β (A.starProjection v) (B.starProjection v) := by
  have z := starProjection_apply_mem (A ⊓ B) v
  have o {C} (le : A ⊓ B ≤ C) : C.starProjection v - (A ⊓ B).starProjection v ∈ (A ⊓ B)ᗮ := by
    simpa using sub_mem (sub_proj_mem (le_refl (A ⊓ B)) v) (sub_proj_mem le v)
  have e := quad_add (α := α) (β := β) (o inf_le_left) (o inf_le_right) z z
  simp only [sub_add_cancel] at e
  rw [e]
  exact add_nonneg (h.nonneg a b (sub_mem (by simp) z.1) (sub_mem (by simp) z.2) (o inf_le_left)) (by rw [quad, real_inner_self_eq_norm_sq]; positivity)

theorem orthogonal (h : Angle κ B A) (le : κ ≤ 1) : Angle κ Aᗮ Bᗮ := fun x p o => by
  rw [inf_orthogonal, orthogonal_orthogonal] at o
  obtain ⟨b, q, o, a⟩ : ∃ b ∈ B, b ∈ (B ⊓ A)ᗮ ∧ b - x ∈ A := by
    obtain ⟨a, m, b, q, rfl⟩ := mem_sup.1 o
    have z := starProjection_apply_mem (B ⊓ A) b
    exact ⟨_, sub_mem q z.1, sub_proj_mem le_rfl b, by convert A.neg_mem (A.add_mem m z.2) using 1; abel⟩
  have k := h b q o
  rw [eq_starProjection_of_mem_orthogonal a (by simpa), norm_sub_sq_real] at k
  have e := p _ a
  rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at e
  have l := norm_starProjection_apply_le Bᗮ (x - (1 - κ) • b)
  rw [map_sub, map_smul, (starProjection_apply_eq_zero_iff _).2 (le_orthogonal_orthogonal _ q), smul_zero, sub_zero] at l
  grw [l, norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm, e, Real.norm_of_nonneg (sub_nonneg.2 le)]
  rw [e] at k
  nlinarith [mul_le_mul_of_nonneg_left k (sub_nonneg.2 le)]

theorem sup {a a' b b' s t : ℝ} (h : Angle (α * β) A B) (l : Angle (a * a') A Z) (r : Angle (b * b') B Z)
    (pos : 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ a ∧ 0 ≤ a' ∧ 0 ≤ b ∧ 0 ≤ b') (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (es : s * (1 - a * a') = α + a * b') (et : t * (1 - b * b') = β + b * a') : Angle (s * t) (Z ⊔ A) (Z ⊔ B) := fun x p o => by
  obtain ⟨_, _, _, _, _, _⟩ := pos
  have key (y) (q : y ∈ Z ⊔ B) (o' : y ∈ ((Z ⊔ A) ⊓ (Z ⊔ B))ᗮ) : 0 ≤ quad s t x y := by
    obtain ⟨v, m, e⟩ := exists_sum_proj (x := x + y) (Z := Z) (I := univ) (V := (cond · A B)) <| add_mem
      (sup_le_sup_left (le_sup (f := (cond · A B)) (mem_univ true)) Z p) (sup_le_sup_left (le_sup (f := (cond · A B)) (mem_univ false)) Z q)
    simp only [Fintype.sum_bool, cond] at e
    have k := h.nonneg_of_sub ‹_› ‹_› v
    have ma := starProjection_apply_mem A v
    have mb := starProjection_apply_mem B v
    replace l := l _ ma (proj_mem inf_le_left (orthogonal_le inf_le_right m))
    replace r := r _ mb (proj_mem inf_le_left (orthogonal_le inf_le_right m))
    generalize A.starProjection v = u at *
    generalize B.starProjection v = w at *
    have c := (abs_le.1 (abs_inner_le (x := Z.starProjection u) (y := Z.starProjection w) (s := a * b' * ‖u‖ ^ 2) (t := b * a' * ‖w‖ ^ 2)
      (by positivity) (by positivity) (by grw [l, r]; exact le_of_eq (by ring)))).2
    have i (u w) : ⟪u - Z.starProjection u, w - Z.starProjection w⟫ = ⟪u, w⟫ - ⟪Z.starProjection u, Z.starProjection w⟫ := by
      simp only [inner_sub_left, inner_sub_right, inner_proj (starProjection_apply_mem Z w), inner_starProjection_left_eq_right Z u w]; ring
    have n : 0 ≤ quad s t (u - Z.starProjection u) (w - Z.starProjection w) := by
      simp only [quad, ← real_inner_self_eq_norm_sq, i]
      simp only [quad, real_inner_self_eq_norm_sq] at k ⊢
      have := mul_le_mul_of_nonneg_left l hs.1; have := mul_le_mul_of_nonneg_left r ht.1
      linarith [congrArg (· * ‖u‖ ^ 2) es, congrArg (· * ‖w‖ ^ 2) et]
    have zu := starProjection_apply_mem Z u
    have zw := starProjection_apply_mem Z w
    have e : u - Z.starProjection u - x = y - (w - Z.starProjection w) := sub_eq_zero.1 <| disjoint_def.1 Z.orthogonal_disjoint _
      (by convert Z.neg_mem (add_mem e (add_mem zu zw)) using 1; abel) <| by
        convert sub_mem (add_mem (sub_proj_mem (le_refl Z) u) (sub_proj_mem le_rfl w)) (orthogonal_le (le_inf le_sup_left le_sup_left) (add_mem o o')) using 1; abel
    have z : u - Z.starProjection u - x ∈ (Z ⊔ A) ⊓ (Z ⊔ B) :=
      mem_inf.2 ⟨sub_mem (sub_mem (mem_sup_right ma) (mem_sup_left zu)) p, e ▸ sub_mem q (sub_mem (mem_sup_right mb) (mem_sup_left zw))⟩
    have f := quad_add (α := s) (β := t) o o' z (neg_mem z)
    rw [add_sub_cancel, e, ← sub_eq_add_neg, sub_sub_cancel] at f
    refine n.trans (f.trans_le (add_le_of_nonpos_right ?_))
    generalize y - (w - Z.starProjection w) = z
    simp only [quad, norm_neg, inner_neg_right, real_inner_self_eq_norm_sq]
    grw [hs.2, ht.2]; linarith only
  have d := discrim_le_zero (a := t * ‖(Z ⊔ B).starProjection x‖ ^ 2) (b := 2 * ‖(Z ⊔ B).starProjection x‖ ^ 2) (c := s * ‖x‖ ^ 2) fun c => by
    have k := key _ (smul_mem _ c (starProjection_apply_mem _ x)) (smul_mem _ c (proj_mem inf_le_right o))
    rw [quad, inner_smul_right, ← inner_proj (starProjection_apply_mem _ x), real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at k
    linarith only [k]
  have n : 0 ≤ s * t * ‖x‖ ^ 2 := mul_nonneg (mul_nonneg hs.1 ht.1) (sq_nonneg _)
  generalize ‖(Z ⊔ B).starProjection x‖ ^ 2 = y at *
  rw [discrim] at d
  by_contra! lt
  nlinarith only [d, mul_pos (n.trans_lt lt) (sub_pos.2 lt)]

end Angle

variable [DecidableEq ι] {I : Finset ι} {c : ι → ι → ℝ} {V : ι → Submodule ℝ E} {a : ι}

structure Apart (I : Finset ι) (c : ι → ι → ℝ) (V : ι → Submodule ℝ E) : Prop where
  nonneg {k l} : k ∈ I → l ∈ I → 0 ≤ c k l
  sum {k} : k ∈ I → ∑ l ∈ I.erase k, c k l < 1
  angle {k l} : k ∈ I → l ∈ I → k ≠ l → Angle (c k l * c l k) (V k) (V l)

theorem lt_of_sum {k l} (pos : ∀ l ∈ I, 0 ≤ c k l) (h : ∑ l ∈ I.erase k, c k l < 1) (p : l ∈ I) (z : k ≠ l) : c k l < 1 :=
  (single_le_sum (fun l m => pos l (mem_of_mem_erase m)) (mem_erase.2 ⟨z.symm, p⟩)).trans_lt h

namespace Apart

theorem link (h : Apart (insert a I) c V) (z : a ∉ I) : ∃ c, Apart I c (V a ⊓ V ·) := by
  have A := mem_insert_self a I
  have M {k} : k ∈ I → k ∈ insert a I := mem_insert_of_mem
  have N {k} (p : k ∈ I) : k ≠ a := ne_of_mem_of_not_mem p z
  have lt {k l} (p : k ∈ insert a I) := lt_of_sum (l := l) (fun _ => h.nonneg p) (h.sum p)
  have D {k} (p : k ∈ I) : 0 < 1 - c k a * c a k :=
    sub_pos.2 ((mul_le_of_le_one_right (h.nonneg (M p) A) (lt A (M p) (N p).symm).le).trans_lt (lt (M p) A (N p)))
  let d (k l) := (c k l + c k a * c a l) / (1 - c k a * c a k)
  have pos {k l} (p : k ∈ I) (q : l ∈ I) : 0 ≤ d k l :=
    div_nonneg (add_nonneg (h.nonneg (M p) (M q)) (mul_nonneg (h.nonneg (M p) A) (h.nonneg A (M q)))) (D p).le
  have sum {k} (p : k ∈ I) : ∑ l ∈ I.erase k, d k l < 1 := by
    have u := h.sum (M p); have v := h.sum A
    rw [erase_insert_of_ne (N p).symm, sum_insert (by simp [z])] at u
    rw [erase_insert z, ← add_sum_erase _ _ p] at v
    simp only [d, ← sum_div, div_lt_one (D p), sum_add_distrib, ← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left v.le (h.nonneg (M p) A)]
  refine ⟨d, pos, sum, fun {k l} p q e => ?_⟩
  have le {k l} (p : k ∈ I) (q : l ∈ I) (e : k ≠ l) := (lt_of_sum (fun _ => pos p) (sum p) q e).le
  have o {k l} (p : k ∈ insert a I) (q : l ∈ insert a I) (e : k ≠ l) : Angle (c k l * c l k) (V k)ᗮ (V l)ᗮ :=
    mul_comm (c l k) _ ▸ (h.angle q p e.symm).orthogonal ((mul_le_of_le_one_left (h.nonneg p q) (lt q p e.symm).le).trans (lt p q e).le)
  have := ((o (M q) (M p) e.symm).sup (s := d l k) (t := d k l) (o (M q) A (N q)) (o (M p) A (N p))
    ⟨h.nonneg (M q) (M p), h.nonneg (M p) (M q), h.nonneg (M q) A, h.nonneg A (M q), h.nonneg (M p) A, h.nonneg A (M p)⟩
    ⟨pos q p, le q p e.symm⟩ ⟨pos p q, le p q e⟩ (div_mul_cancel₀ _ (D q).ne') (div_mul_cancel₀ _ (D p).ne')).orthogonal
    ((mul_le_of_le_one_left (pos p q) (le q p e.symm)).trans (le p q e))
  simpa only [← inf_orthogonal, orthogonal_orthogonal, mul_comm (d l k)] using this

theorem distrib (h : Apart (insert a I) c V) (z : a ∉ I) : V a ⊓ I.sup V = I.sup (V a ⊓ V ·) := by
  have le : I.sup (V a ⊓ V ·) ≤ V a ⊓ I.sup V := Finset.sup_le fun k p => inf_le_inf_left _ (le_sup p)
  rw [← sup_orthogonal_inf_of_hasOrthogonalProjection le, sup_eq_left]
  rintro x ⟨o, p, q⟩
  obtain ⟨v, -, e⟩ := exists_sum_proj (Z := ⊥) (mem_sup_right (neg_mem (x := x) q))
  let y (k) := if k = a then x else (V k).starProjection v
  have zero : ∑ k ∈ insert a I, y k = 0 := by
    rw [sum_insert z, sum_congr rfl (g := fun k => (V k).starProjection v) fun k p => by simp [y, ne_of_mem_of_not_mem p z], ← sub_eq_zero.1 ((mem_bot _).1 e)]; simp [y]
  have A := mem_insert_self a I
  have first {l} (m : l ∈ insert a I) (e : l ≠ a) : 0 ≤ quad (c a l) (c l a) (y a) (y l) := by
    simpa [y, e] using (h.angle A m e.symm).nonneg (h.nonneg A m) (h.nonneg m A) p (starProjection_apply_mem _ v)
      (orthogonal_le (le_sup (f := (V a ⊓ V ·)) ((mem_insert.1 m).resolve_left e)) o)
  clear p q
  generalize insert a I = J at *
  have pos : 0 ≤ ∑ k ∈ J, ∑ l ∈ J.erase k, quad (c k l) (c l k) (y k) (y l) := sum_nonneg fun k p => sum_nonneg fun l q => by
    obtain ⟨e, q⟩ := mem_erase.1 q
    obtain rfl | s := eq_or_ne k a
    · exact first q e
    obtain rfl | t := eq_or_ne l a
    · exact (first p s).trans_eq quad_comm
    simpa [y, s, t] using (h.angle p q e.symm).nonneg_of_sub (h.nonneg p q) (h.nonneg q p) v
  simp only [quad, sum_add_distrib] at pos
  rw [sum_comm' (f := fun k l => c l k * ‖y l‖ ^ 2) (t' := J) (s' := J.erase) (by grind), ← sum_add_distrib, ← sum_add_distrib,
    sum_congr rfl (g := fun k => 2 * (∑ l ∈ J.erase k, c k l - 1) * ‖y k‖ ^ 2) fun k p => by
      rw [← sum_mul, ← mul_sum, ← inner_sum, sum_erase_eq_sub (f := y) p, zero]; simp; ring] at pos
  obtain rfl | e := eq_or_ne x 0
  · exact zero_mem _
  exact (pos.not_gt (sum_neg' (fun k p => mul_nonpos_of_nonpos_of_nonneg (by linarith [h.sum p]) (sq_nonneg _))
    ⟨a, A, mul_neg_of_neg_of_pos (by linarith [h.sum A]) (by simp [y, e])⟩)).elim

theorem euler (h : Apart I c V) {U} (le : ∀ k, V k ≤ U) :
    ∑ J ∈ I.powerset, (-1 : ℝ) ^ #J * finrank ℝ ↥(U ⊓ J.inf V) = finrank ℝ U - finrank ℝ ↥(I.sup V) := by
  induction I using Finset.induction_on generalizing c V U with
  | empty => rw [powerset_empty, sum_singleton, inf_empty, inf_top_eq, sup_empty]; simp
  | insert a I z last =>
    obtain ⟨d, k⟩ := h.link z
    have M {k} : k ∈ I → k ∈ insert a I := mem_insert_of_mem
    have e := congrArg (Nat.cast (R := ℝ)) (finrank_sup_add_finrank_inf_eq (V a) (I.sup V))
    rw [h.distrib z] at e
    rw [sum_powerset_insert z, last (c := c) ⟨fun p q => h.nonneg (M p) (M q), fun p => (h.sum (M p)).trans_le' <| sum_le_sum_of_subset_of_nonneg
      (erase_subset_erase _ (subset_insert ..)) fun _ q _ => h.nonneg (M p) (mem_of_mem_erase q), fun p q => h.angle (M p) (M q)⟩ le, sup_insert,
      sum_congr rfl (g := fun J => -((-1 : ℝ) ^ #J * finrank ℝ ↥(V a ⊓ J.inf (V a ⊓ V ·)))), sum_neg_distrib, last k fun _ => inf_le_left]
    · push_cast at e; linarith
    intro J p
    rw [card_insert_of_notMem fun m => z (mem_powerset.1 p m), show U ⊓ (insert a J).inf V = V a ⊓ J.inf (V a ⊓ V ·) by
      ext x; have := @le a x; simp only [Submodule.mem_inf, mem_finsetInf]; grind]
    ring

end Apart

theorem angle_of_braid {t : ℝ} (le : t ≤ κ) (h : ∀ x, A.starProjection (B.starProjection (A.starProjection x)) - t • A.starProjection x ∈ B) : Angle κ A B := fun x p o => by
  have e := o _ ⟨A.sub_mem (starProjection_apply_mem ..) (A.smul_mem _ (starProjection_apply_mem ..)), h x⟩
  rw [starProjection_eq_self_iff.2 p, inner_sub_left, inner_proj p, real_inner_comm, ← inner_proj (starProjection_apply_mem B x), real_inner_smul_left, sub_eq_zero] at e
  simp only [real_inner_self_eq_norm_sq] at e
  grw [e, le]

theorem euler_of_symm [Fintype ι] (e : ι → End ℝ E) (idem : ∀ k x, e k (e k x) = e k x) (symm : ∀ k x y, ⟪e k x, y⟫ = ⟪x, e k y⟫) (pos : ∀ k l, 0 ≤ c k l)
    (sum : ∀ k, ∑ l, c k l < 1) (braid : ∀ k l, ∃ t ≤ c k l * c l k, ∀ x, e k (e l (e k x)) - t • e k x ∈ (e l).range) :
    ∑ J : Finset ι, (-1 : ℝ) ^ #J * finrank ℝ ↥(J.inf fun k => (e k).range) = finrank ℝ ↥(⨅ k, (e k).ker) := by
  have p (k x) : (e k).range.starProjection x = e k x :=
    eq_starProjection_of_mem_orthogonal ⟨x, rfl⟩ (by rintro _ ⟨y, rfl⟩; rw [symm]; simp [idem])
  have h : Apart univ c fun k => (e k).range := ⟨fun _ _ => pos _ _, fun _ => (sum_le_univ_sum_of_nonneg (pos _)).trans_lt (sum _), fun {k l} _ _ _ =>
    (braid k l).elim fun t h => angle_of_braid h.1 (by simpa only [p] using h.2)⟩
  have o : ⨅ k, (e k).ker = (univ.sup fun k => (e k).range)ᗮ := by
    rw [sup_univ_eq_iSup, ← iInf_orthogonal]
    exact iInf_congr fun k => ext fun x => by rw [← starProjection_apply_eq_zero_iff, p]; rfl
  have k := h.euler fun _ => le_top
  rw [powerset_univ, finrank_top, ← finrank_add_finrank_orthogonal (univ.sup fun k => (e k).range), Nat.cast_add, add_sub_cancel_left] at k
  rw [o, ← k]
  exact sum_congr rfl fun J _ => by rw [top_inf_eq]

theorem euler_of_form [Fintype ι] {N : Type} [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N] (e : ι → End ℝ N) (idem : ∀ k x, e k (e k x) = e k x)
    (B : N →ₗ[ℝ] N →ₗ[ℝ] ℝ) (comm : ∀ x y, B x y = B y x) (nonneg : ∀ x, 0 ≤ B x x) (definite : ∀ x, B x x = 0 → x = 0)
    (symm : ∀ k x y, B (e k x) y = B x (e k y)) (pos : ∀ k l, 0 ≤ c k l)
    (sum : ∀ k, ∑ l, c k l < 1) (braid : ∀ k l, ∃ t ≤ c k l * c l k, ∀ x, e k (e l (e k x)) - t • e k x ∈ (e l).range) :
    ∑ J : Finset ι, (-1 : ℝ) ^ #J * finrank ℝ ↥(J.inf fun k => (e k).range) = finrank ℝ ↥(⨅ k, (e k).ker) :=
  let core : InnerProductSpace.Core ℝ N :=
    { inner x y := B x y, conj_inner_symm x y := comm y x, re_inner_nonneg := nonneg, add_left := by simp, smul_left := by simp, definite := definite }
  let _ := core.toNormedAddCommGroup
  let _ := InnerProductSpace.ofCore core.toCore
  euler_of_symm e idem symm pos sum braid

end SteinbergForms.Definite.Traces
