import Gln.GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.ApproximateMatching
import Gln.GaussianModel.AllRanks.Transport.Matching
import Gln.GaussianModel.AllRanks.Transport.GenericPoints

noncomputable section

namespace FormsAsCovers.Sheaf.Pigeon

open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub Grand.Transport Finset
open scoped Polynomial

variable {Ω c β Φ : Type} [OpField Ω] [Fintype c] [Fintype β] {C C' : (lin Ω).Sub c} {D : β × c → Ω} {S T : Set Site} {R : ℕ} {δ η θ : ℝ}

variable (C D) in
def lift : (lin Ω).Sub (β × c) := (diag fun u => toOp Ω (D u)).image (C.map (.pull Prod.snd))

theorem mem_lift {y} : y ∈ lift C D ↔ ∃ x ∈ C, (fun u => D u * x u.2) = y := by simp [lift]; rfl

theorem on_lift (o : On T C) (l : ∀ u, Lies T (D u)) : On T (lift C D) := by
  have := on_diag fun u => (toOp Ω).lies_iff.2 (l u)
  exact (On T).relImage this (by in_class)

theorem exc_lift_le : exc (lift C D) (lift C' D) ≤ exc C C' := (Lin.Map.excess_image_le₄ ..).trans (excess_map_le₃ ..)

theorem lies_eval {f : Polynomial Ω} (h : ∀ k, Lies T (f.coeff k)) (a z : ℕ) : Lies T (f.eval (a * z : Ω)) := by
  rw [Polynomial.eval_eq_sum_range]
  exact (lying Ω T).sum_mem fun k _ => mul_mem (h k) (pow_mem (mul_mem (natCast_mem ..) (natCast_mem ..)) _)

theorem exists_general [Algebra ℚ Ω] (C : (lin Ω).Sub c) (p : 0 < η) :
    ∃ x ∈ C, ∀ B : Finset c, rk (C.map (.pull (Subtype.val : B → c))) ≤ ∑ v ∈ B, ‖(x v : Ω)‖ + η * Fintype.card c := by
  classical
  have this (s : Finset c) : ∃ x ∈ C, ∀ v ∈ s, rk (C.map (.pull fun _ : Unit => v)) - η < ‖(x v : Ω)‖ := by
    induction s using Finset.induction with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | insert v s _ ih =>
      obtain ⟨y, n, ih⟩ := ih
      obtain ⟨e, h, -⟩ := Converse.exists_line (C.map (.pull fun _ : Unit => v))
      obtain ⟨x, m, k⟩ := Lin.Sub.mem_map.1 (h ▸ Converse.self_mem_line)
      have k : x v = e := by simpa using congrFun k ()
      obtain ⟨t, l⟩ := ((eventually_norm_left (A := Ω) (a := x v) (r := rk (C.map (.pull fun _ : Unit => v)) - η) (y v) (by simpa [← h, k])).and
        (s.eventually_all.2 fun w m => eventually_norm_right (A := Ω) (x w) (ih w m))).exists
      exact ⟨_, add_mem (Converse.mul_mem m (t • 1)) n, by simpa using l⟩
  obtain ⟨x, m, h⟩ := this univ
  refine ⟨x, m, fun B => calc
    _ ≤ rk ((Lin.Sub.pi fun v : B => C.map (.pull fun _ : Unit => v.1)).map (.pull (·, ()))) := rk_mono fun y k => ?_
    _ ≤ ∑ v : B, (‖(x v : Ω)‖ + η) := (rk_map_le ..).trans (by rw [rk_pi]; exact sum_le_sum fun v _ => by linarith [h v (mem_univ _)])
    _ ≤ _ := by rw [sum_coe_sort B fun v => ‖(x v : Ω)‖ + η, sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm]; gcongr; exact card_le_univ _⟩
  obtain ⟨w, n, rfl⟩ := Lin.Sub.mem_map.1 k
  exact Lin.Sub.mem_map.2 ⟨(w ·.1), Lin.Sub.mem_pi.2 fun v => Lin.Sub.mem_map.2 ⟨w, n, by ext; simp⟩, by ext; simp⟩

theorem exists_means (Q : Bool → Partition (lin Ω) (Fin R)) (dis : ∀ a, Q true a = ⊥ ∨ Q false a = ⊥) (on : ∀ b, (Q b).In (On S)) :
    ∃ w : Means Ω R, ∀ b, Lies S (w.Λ b) ∧ ∀ a (x : Ω) (k : ℕ), (fun _ => x) ∈ Q b a → w.Λ b ^ k * x = ((a.1 + 1 : ℕ) : Ω) ^ k * x := by
  classical
  choose e val zero mem using fun b => exists_op (Q b)
  refine ⟨⟨fun b => ofOp Ω (e b fun a => (a.1 + 1 : ℕ)), fun b => ({a | Q b a ≠ ⊥} : Finset _).image (·.1 + 1), ?_,
    fun b => image_subset_iff.2 fun a _ => mem_Icc.2 ⟨by simp, a.2⟩, fun b => ?_⟩, fun b => ⟨(ofOp Ω).lies_iff.2 (Op.lies_iff.2 (mem _ _ _ (on _))), fun a x k m => ?_⟩⟩
  · rw [disjoint_image fun _ _ => by simp [Fin.val_inj], disjoint_filter]; exact fun a _ => by have := dis a; tauto
  · refine (Polynomial.aeval_algHom_apply ((ofOp Ω).toRingHom.comp (e b)).toIntAlgHom ..).trans ((congrArg (ofOp Ω) (zero b _ fun a n => ?_)).trans (map_zero _))
    rw [map_prod, Finset.prod_apply]; exact prod_eq_zero (mem_image_of_mem _ (a := a) (by simpa)) (by simp)
  · dsimp only; rw [← map_pow, ← map_pow, ← toOp_apply, toOp_ofOp, val b _ a x m]; simp

theorem exists_words [Algebra ℚ Ω] {p : Φ → c → Op (lin Ω)} {V : Set Φ} (h : Grand.Transport.Pigeon p V (fun _ : Unit => Option β) R η) {f : Option β → c → Polynomial Ω}
    (z : c → ℕ) (one : ∀ v, f none v = 1) (cS : S.Countable) (cT : T.Countable) (new : ∀ g ∈ V, ∀ v, Lies T (p g v)) (oC : On (S \ T) C)
    (old : ∀ i v k, Lies (S \ T) ((f i v).coeff k)) (inv : exc (spread p V C) C ≤ δ) (pos : 0 < η) :
    ∃ (w : Means Ω R) (x : Bool → c → Ω), (∀ b, Lies Sᶜ (w.Λ b) ∧ x b ∈ C) ∧ (∀ b v, ‖x false v‖ ≤ ‖x b v‖) ∧
      (∀ B : Finset c, rk (C.map (.pull (Subtype.val : B → c))) ≤ ∑ v ∈ B, ‖x false v‖ + (4 * δ + 2 * η * Fintype.card c)) ∧
      ∀ v, QuaternionForms.Mx.rk (.of fun b i => (f i v).eval (w.Λ b * z v) * x b v) ≤ 1 := by
  let D (l : Ω) (u : Option β × c) := (f u.1 u.2).eval (l * z u.2)
  let P (a : Fin R) := lift C (D (a.1 + 1 : ℕ))
  have oP a : On (S \ T) (P a) := on_lift oC fun _ => lies_eval (old _ _) ..
  obtain ⟨Q, φ, dis, on, unit, near⟩ := h ⊤ (fun a _ => P a) S T δ cS cT new (by in_class) (fun a _ => On.mono (oP a) fun _ m => m.2) (fun _ _ _ _ => by simp) fun a _ => by
    refine le_trans (excess_mono₃ (spread_le_iff.2 fun g m y k => ?_) le_rfl) (exc_lift_le.trans inv)
    obtain ⟨x, n, rfl⟩ := mem_lift.1 k
    refine mem_lift.2 ⟨_, mem_spread m n, funext fun u => ?_⟩
    exact congr($((Lies.apart ((toOp Ω).lies_iff.2 (lies_eval (old u.1 u.2) (a.1 + 1) (z u.2))) (new g m u.2) Set.disjoint_sdiff_left).commute.eq) (x u.2))
  replace on b : (Q b).In (On Sᶜ) := fun a => On.mono (on b a) (by simp)
  obtain ⟨w, val⟩ := exists_means Q dis on
  have le b : (Q b).mix P ≤ lift C (D (w.Λ b)) := (Q b).mix_le_iff'.2 fun a y m => by
    obtain ⟨x, k, rfl⟩ := mem_lift.1 m.1
    refine mem_lift.2 ⟨x, k, funext fun u => ?_⟩
    have := fun k => (val b).2 a (x u.2) k (by simpa [D, one] using mem_pow.1 m.2 (none, u.2))
    have e (l : Ω) (k : ℕ) : (l * z u.2) ^ k = z u.2 ^ k * l ^ k := by rw [← (Nat.cast_commute _ l).eq, (Nat.cast_commute _ l).mul_pow]
    simp only [D, Polynomial.eval_eq_sum_range, sum_mul, e, mul_assoc, this]
  let Y := (diag fun u : Option β × c => φ u.2).image ((Q true).mix P) ⊓ (Q false).mix P
  have all : ((Q false).mix P).map (.pull (none, ·)) = C := by
    rw [← (Q false).mix_map _ fun a => (on _).off_compl (On.mono (oP a) Set.sdiff_subset)]
    refine .trans (congrArg _ (funext fun a => ?_)) ((Q false).mix_const ((on _).off_compl (On.mono oC Set.sdiff_subset)))
    ext x; simp [P, mem_lift, D, one, Function.comp_def]
  have small : exc C (Y.map (.pull (none, ·))) ≤ 4 * δ + η * Fintype.card c := by
    conv_lhs => rw [← all]
    refine (excess_map_le₃ ..).trans ((excess_inf_le₂ ..).trans ?_)
    rw [excess_eq_zero₂.2 le_rfl, add_zero]
    exact (excess_le_dist₂ ..).trans (dist_comm .. |>.trans_le (by simpa using near ()))
  obtain ⟨_, m, large⟩ := exists_general (Y.map (.pull (none, ·))) pos
  obtain ⟨y, ⟨a, b⟩, rfl⟩ := Lin.Sub.mem_map.1 m
  obtain ⟨y', a, e⟩ := Lin.Map.mem_image.1 a
  obtain ⟨x, a, rfl⟩ := mem_lift.1 (le _ a)
  obtain ⟨x', b, rfl⟩ := mem_lift.1 (le _ b)
  replace e i v : ofOp Ω (φ v) * (D (w.Λ true) (i, v) * x v) = D (w.Λ false) (i, v) * x' v := by rw [← toOp_apply, toOp_ofOp]; exact congrFun e (i, v)
  refine ⟨w, (cond · x x'), fun k => ⟨(val k).1, by cases k <;> assumption⟩, Bool.forall_bool.2 ⟨fun _ => le_rfl, fun v => ?_⟩, fun B => ?_, fun v => ?_⟩
  · exact (congrArg norm (show ofOp Ω (φ v) * x v = x' v by simpa [D, one] using e none v)).ge.trans (rank_mul_le_right ..)
  · have p := (excess_map_le₃ (.pull (Subtype.val : B → c)) ..).trans small
    have q := (large B).trans (c := ∑ v ∈ B, ‖x' v‖ + η * Fintype.card c) (by simp [D, one])
    rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂] at p
    simp only [Bool.cond_false]
    linarith [rk_mono (inf_le_right (a := C.map (.pull (Subtype.val : B → c))) (b := (Y.map (.pull (none, ·))).map (.pull Subtype.val)))]
  refine le_trans (le_of_eq ?_) ((QuaternionForms.Mx.rk_mul_le_left (.of fun b (_ : Unit) => cond b 1 (ofOp Ω (φ v))) (.of fun _ i => D (w.Λ true) (i, v) * x v)).trans
    ((QuaternionForms.Mx.rk_le_cols _).trans (by simp)))
  congr 1; ext (_ | _) i <;> simp [Matrix.mul_apply, e] <;> rfl

end FormsAsCovers.Sheaf.Pigeon
