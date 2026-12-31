import Gln.GaussianModel.SteinbergForms.Unitary.CliffordGarlandKoszulDlog
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

noncomputable section
namespace SteinbergForms.Definite.Count
open Minors SteinbergForms.Unitary Finset Module

variable {C E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {m q n : ℕ} {V : Set C → Submodule ℝ E} {z w : List C → E} {l : List C}

theorem delta_eq (h : ∀ k ⊆ l, k.length + 1 = l.length → z k = w k) : delta z l = delta w l := by
  simpa [sub_eq_zero] using delta_mem (z := z - w) (U := ⊥) fun k a b => sub_eq_zero.2 (h k a b)

theorem exists_relative (T : Finset C) {W : Set C → Submodule ℝ E} (long : #T ≤ n) (a : Monotone V) (b : Monotone W) (le : ∀ S, ¬S ⊆ ↑T → V S ≤ W S)
    (mem : ∀ l, l.length = n + 1 → z l ∈ V {v | v ∈ l}) (closed : ∀ l, l.length = n + 2 → delta z l ∈ W {v | v ∈ l}) :
    ∃ w : List C → E, (∀ l, l.length = n → w l ∈ V {v | v ∈ l}) ∧ ∀ l, l.length = n + 1 → z l - delta w l ∈ W {v | v ∈ l} := by
  classical
  induction T using Finset.induction_on generalizing n V W z with
  | empty => exact ⟨0, by simp, fun l t => by simpa using le _ (fun s => (List.exists_mem_of_length_eq_add_one t).elim fun _ k => by simpa using s k) (mem l t)⟩
  | insert s T new ih =>
    rw [card_insert_of_notMem new] at long
    obtain _ | n := n; · omega
    have cons (l : List C) : {v | v ∈ s :: l} = insert s {v | v ∈ l} := by ext; simp
    have ins : Monotone fun S : Set C => insert s S := fun _ _ => Set.insert_subset_insert
    have cl (l) (t : l.length = n + 2) : delta z (s :: l) ∈ W (insert s {v | v ∈ l}) := cons l ▸ closed _ (by simpa)
    obtain ⟨y, -, k⟩ := ih (n := n) (z := (z <| s :: ·)) (by omega) (a.comp ins) (a.sup (b.comp ins))
      (fun S o => by
        by_cases k : s ∈ S
        · simp [k]
        exact le_sup_of_le_right (le _ (by push_cast; grind)))
      (fun l t => by simpa only [cons] using! mem (s :: l) (by simpa))
      fun l t => by simpa [delta_cons] using Submodule.sub_mem_sup (mem l t) (cl l t)
    choose! w p u r e using fun l t => Submodule.mem_sup.1 (k l t)
    obtain ⟨x, c, d⟩ := ih (n := n + 1) (z := z - delta w) (by omega) (a.inf (b.comp ins)) b
      (fun S o => by
        by_cases k : s ∈ S
        · simp [k]
        exact inf_le_of_left_le (le _ (by push_cast; grind)))
      (fun l t => ⟨(V _).sub_mem (mem l t) (delta_mem fun k s _ => a s (p k (by omega))), by
        have : delta (w + u) l = delta ((z <| s :: ·) - delta y) l := delta_congr fun k _ => e k (by omega)
        have k := add_mem (cl l t) (delta_mem (l := l) fun k s _ => b (ins s) (r k (by omega)))
        rw [map_add, Pi.add_apply, ← eq_sub_iff_add_eq'] at this
        simpa [this, delta_cons] using k⟩) (by simpa using closed)
    exact ⟨w + x, fun l t => add_mem (p l t) (c l t).1, by simpa [sub_sub] using d⟩

theorem isChain_ite (pos : n ≠ 0) (h : ∀ l, l.length = n → w l ∈ V {v | v ∈ l}) : IsChain V fun l => if l.length = n then w l else 0 :=
  ⟨by simp [pos.symm], fun l => by dsimp only; split; exacts [h l ‹_›, zero_mem _]⟩

theorem delta_ite (t : l.length = n + 1) : delta (fun l => if l.length = n then w l else 0) l = delta w l := delta_congr fun _ _ => ite_eq_left (by omega)

theorem exactAt_long {V : Set (Fin (m + 1)) → Submodule ℝ E} (mono : Monotone V) (long : m + 1 < n) : ExactAt V n := fun z c d => by
  obtain _ | n := n; · omega
  obtain ⟨w, a, b⟩ := exists_relative univ (n := n) (W := fun _ => ⊥) (by simp; omega) mono monotone_const (by simp) (fun l _ => c.2 l) d
  exact ⟨_, isChain_ite (by omega) a, fun l t => (delta_ite t).trans (sub_eq_zero.1 (b l t)).symm⟩

theorem exactAt_quotient {W : Set C → Submodule ℝ F} (L : E →ₗ[ℝ] F) (into : ∀ S, ∀ x ∈ V S, L x ∈ W S) (onto : ∀ S, S.Nonempty → W S ≤ (V S).map L)
    (h : ExactAt V n) (k : ExactAt (V · ⊓ L.ker) (n + 1)) (mono : Monotone V) : ExactAt W n := fun z c d => by
  obtain ⟨y, o, rfl⟩ := c.lift onto
  obtain ⟨u, a, b⟩ := k _ (isChain_ite n.succ_ne_zero fun l t => ⟨(o.delta mono).2 l, (map_delta ..).trans (d l t)⟩) fun l t => (delta_ite t).trans (by simp)
  obtain ⟨w, p, e⟩ := h _ (o.sub ⟨a.1, (a.2 · |>.1)⟩) fun l t => by simp [b l t, t]
  exact ⟨_, p.map L into, fun l t => by simpa [← map_delta, e l t] using (a.2 l).2⟩

open Clifford
variable {e c d : Fin (m + 1) → End ℝ E}

theorem span_degrees (cl : IsClifford c d) (s : Finset _) (x) : x ∈ Submodule.span ℝ {x | ∃ p ≤ #s, ∑ k ∈ s, c k (d k x) = (p : ℝ) • x} := by
  induction s using Finset.induction_on with
  | empty => exact Submodule.subset_span ⟨0, by simp⟩
  | insert a s new ih =>
    refine Submodule.span_le.2 ?_ ih
    rintro x ⟨p, l, e⟩
    have u : d a (d a x) = 0 := by linear_combination (norm := module) (2⁻¹ : ℝ) • dd cl a a x
    have v : d a (c a (d a x)) = d a x := by simp [dc cl, u]
    have k : ∑ k ∈ s, c k (d k (c a (d a x))) = (p : ℝ) • c a (d a x) := by
      rw [← map_smul, ← map_smul, ← e, map_sum, map_sum]
      exact sum_congr rfl fun k o => by have := ne_of_mem_of_not_mem o new; rw [cdc cl, koszul_comm_c_d_d cl]; simp [this, this.symm]
    rw [← sub_add_cancel x (c a (d a x)), card_insert_of_notMem new]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨p, by omega, by simp [new, v, k, e, smul_sub]⟩)
      (Submodule.subset_span ⟨p + 1, by omega, by simp [new, v, k, add_smul, add_comm]⟩)

variable (h : IsHecke q e) (cl : IsClifford c d) (ec : ∀ k l x, e k (c l x) = c l (e k x)) (ed : ∀ k l x, e k (d l x) = d l (e k x))
include h cl ec ed

theorem exactAt_degree (harm : ∀ x, (∀ k, e k x = 0) → x = 0) {p} (le : p ≤ m + 1) : ExactAt (walls q e c d · ⊓ ofDegree c d p) n := by
  let V (p S) := walls q e c d S ⊓ ofDegree c d p
  have mono (p) : Monotone (V p) := fun _ _ s => inf_le_inf_right _ (biInf_mono fun _ => mt (@s _))
  have low {p} (le : p ≤ m) (n) : ExactAt (V p) n := (le_or_gt n (m + 1)).elim (h.exactAt cl ec ed le fun _ => harm) (exactAt_long (mono p))
  obtain lt | rfl := le.lt_or_eq
  · exact low (by omega) n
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
  suffices ∀ p ≤ m + 1, ∀ n, ExactAt (V p · ⊓ LinearMap.ker (∑ k, c k)) n from (this _ le n).congr fun S x => ⟨(·.1), fun k =>
    ⟨k, Clifford.eq_zero cl (mem_ofDegree.1 (into _ S x k).1.2) (by simp)⟩⟩
  intro p l
  induction p with
  | succ p ih => exact fun n => exactAt_quotient _ (into p) (onto p) (low (by omega) n) (ih (by omega) _) (mono p)
  | zero =>
    refine fun n z a _ => ⟨0, .zero, fun l _ => ?_⟩
    obtain ⟨k, (o : _ = _)⟩ := a.2 l
    have : d 0 (z l) = 0 := Clifford.eq_zero cl (s := univ) (t := -1) (by rw [degree_d cl, mem_ofDegree.1 k.2]; simp) (by simp)
    simpa only [this, o, map_zero, sub_zero, Pi.zero_apply] using homotopy cl 0 (z l)

theorem exactAt_walls (harm : ∀ x, (∀ k, e k x = 0) → x = 0) : ExactAt (walls q e c d) n := by
  obtain ⟨D, deg⟩ : ∃ D : End ℝ E, ∀ x, ∑ k, c k (d k x) = D x := ⟨∑ k, c k * d k, by simp⟩
  obtain ⟨π, eq⟩ : ∃ π : ℕ → _, ∀ i, Polynomial.aeval D (Lagrange.basis (range (m + 2)) (Nat.cast : ℕ → ℝ) i) = π i := ⟨_, fun _ => rfl⟩
  have eig {p x} (k : x ∈ ofDegree c d p) (l : p ≤ m + 1) (i) : π i x = if i = p then x else 0 := by
    rw [← eq, End.aeval_apply_of_mem_apply_eq_smul ((deg x).symm.trans (mem_ofDegree.1 k))]; split
    · rw [‹i = p›, Lagrange.eval_basis_self Nat.cast_injective.injOn (mem_range_succ_iff.2 l), one_smul]
    rw [Lagrange.eval_basis_of_ne ‹_› (mem_range_succ_iff.2 l), zero_smul]
  have all (x) : ∑ i ∈ range (m + 2), π i x = x ∧ ∀ i, π i x ∈ ofDegree c d i := by
    induction span_degrees cl univ x using Submodule.span_induction with
    | mem r k =>
      obtain ⟨p, l, k⟩ := k
      rw [card_univ, Fintype.card_fin] at l; rw [← mem_ofDegree] at k
      simp only [eig k l]; exact ⟨by simp; omega, fun i => by split; exacts [‹i = _› ▸ k, zero_mem _]⟩
    | zero => simp
    | add _ _ _ _ a b => simpa [sum_add_distrib, a.1, b.1] using fun i => add_mem (a.2 i) (b.2 i)
    | smul t _ _ a => simpa [← smul_sum, a.1] using fun i => Submodule.smul_mem _ t (a.2 i)
  exact .of_sum (range (m + 2)) π 1 (fun p l => exactAt_degree h cl ec ed harm (mem_range_succ_iff.1 l)) (fun _ _ _ k => k.1) fun S x k =>
    ⟨(all x).1, fun p _ => ⟨eq p ▸ Polynomial.aeval_apply_smul_mem_of_le_comap k _ D fun x k => Submodule.mem_comap.2 (deg x ▸ degree_mem cl ec ed k), (all x).2 p⟩⟩

theorem exactAt_on {U : Submodule ℝ E} (se : ∀ k, ∀ x ∈ U, e k x ∈ U) (sc : ∀ k, ∀ x ∈ U, c k x ∈ U) (sd : ∀ k, ∀ x ∈ U, d k x ∈ U)
    (harm : ∀ x ∈ U, (∀ k, e k x = 0) → x = 0) : ExactAt (walls q e c d · ⊓ U) n := by
  have k := exactAt_walls (n := n) (h.restrict se) (c := fun k => (c k).restrict (sc k)) (d := fun k => (d k).restrict (sd k))
    ⟨fun k l => by ext x; exact congr($(cl.cc k l) x), fun k l => by ext x; exact congr($(cl.dd k l) x),
      fun k l => by ext x; refine congr($(cl.dc k l) x).trans ?_; split <;> rfl⟩
    (fun _ _ _ => Subtype.ext (ec ..)) (fun _ _ _ => Subtype.ext (ed ..)) fun x k => Subtype.ext (harm x x.2 fun l => congr($(k l).1))
  have eq (S) (x : U) : x ∈ walls q (fun k => (e k).restrict (se k)) (fun k => (c k).restrict (sc k)) (fun k => (d k).restrict (sd k)) S ↔
      x.1 ∈ walls q e c d S := by simp [mem_walls, normal, Subtype.ext_iff]
  exact k.map U.subtype (fun S x m => ⟨(eq S x).1 m, x.2⟩) (fun S _ x m => ⟨⟨x, m.2⟩, (eq S _).2 m.1, rfl⟩) Subtype.val_injective

end SteinbergForms.Definite.Count
