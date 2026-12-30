import Gln.GaussianModel.RationalPoints.Height.Basic
import Gln.GaussianModel.RationalPoints.Height.OnePointLifting
import Gln.GaussianModel.RationalPoints.Height.Product

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology Point
variable {k : Type} [Field k] [Ground k] {σ X Y : Type} {I : Type*} [Fintype σ] [Variety k X] [Variety k Y] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  {e : I → ℝ}

theorem NearExact.prod {P : I → LPoint X L} {Q : I → LPoint Y L} (p : NearExact P e) (q : NearExact Q e) (s : ∀ i, (P i).Separate (Q i)) :
    NearExact (fun i => (P i).prod (Q i)) e := p.of_isProd q (fun i _ _ _ _ => @s i _ _ _ _) fun i => (s i).commute.isProd

theorem LPoint.Exact.prod {P : LPoint X L} {Q : LPoint Y L} (p : P.Exact) (q : Q.Exact) (s : P.Separate Q) : (P.prod Q).Exact :=
  (p.nearExact.prod q.nearExact fun _ => s).exact (i := ()) rfl

namespace Point

theorem nearExact_toL {P : I → Point k L} (h : ∀ i, Bdl (P i line)) : NearExact (fun i => (P i).toL) fun i => (P i).slack :=
  ⟨fun i => toL_in (h i), fun i => slack_nonneg (h i), fun f E F a b q => (Height.exists_loss_le (L := L) f a b q).imp fun C l i => by
    rw [loss, ← LPoint.image _ f a b q, ← LPoint.ker_eq _ f a (a.ker b f q) fun _ _ => .rfl]; simp only [toL_apply, slack]; linarith [l _ (h i)]⟩

theorem nearExact_pi {P : I → σ → Point k L} (h : ∀ i j, Bdl (P i j line)) (d : ∀ i, OnDistinctSites (P i)) :
    NearExact (fun i => pi (P i)) fun i => ∑ j, (P i j).slack := by
  classical
  suffices ∀ s : Finset σ, ∃ m : Morphism fun (p : σ → M k) j => (if j ∈ s then 1 else 0) • p j,
    NearExact (fun i => (pi (P i)).map _ m) fun i => ∑ j, (P i j).slack by obtain ⟨_, h⟩ := this .univ; simpa using h
  refine fun s => ⟨by fun_prop, ?_⟩
  induction s using Finset.induction with
  | empty =>
    simpa [LPoint.map_eq_const] using ((nearExact_toL (P := fun _ : I => (0 : Point k L)) fun _ => zero_mem).map (.const fun _ : σ => (0 : M k))).mono
      fun i => slack_zero.trans_le (Finset.sum_nonneg (s := .univ) fun j _ => slack_nonneg (h i j))
  | insert j s hj ih =>
    have one := (nearExact_toL (h · j)).mono fun i => Finset.single_le_sum (fun j _ => slack_nonneg (h i j)) (Finset.mem_univ j)
    have sep i : ((pi (P i)).map fun p j => (if j ∈ s then 1 else 0) • p j).Separate (P i j).toL := .of_lines fun (l : σ) _ => by
      rw [LPoint.map_lines]
      by_cases m : l ∈ s
      · simpa [m, (d i).joint.pi_apply] using d i (ne_of_mem_of_not_mem m hj)
      · have : Indep ((pi (P i)).point (fun _ => 0) line) (P i j line) := by rw [LPoint.point_zero]; exact zero_mem (K := Apart _)
        rw [LPoint.point_line _] at this; simpa [m] using this
    convert (ih.prod one sep).map (φ := fun p l => p.1 l + (if l = j then 1 else 0) • p.2) (by fun_prop) using 2 with i
    have : LPoint.prod _ _ = (pi (P i)).map fun p => (fun j => (if j ∈ s then 1 else 0) • p j, p j) := LPoint.ext_line
      (P := .prod ((pi (P i)).map fun p j => (if j ∈ s then 1 else 0) • p j) (P i j).toL) (by simp) <| Sum.forall.2
      ⟨fun l => ((sep i).commute.prod_fst (.lineOf l)).trans (by rw [LPoint.map_apply _ _ (.lineOf l)]; simp [LPoint.map_lines]),
        fun l => ((sep i).commute.prod_snd .line).trans (by simp [LPoint.map_lines, (d i).joint.pi_apply])⟩
    rw [this, LPoint.map_map]; congr 1; ext p l; by_cases e : l = j <;> simp [e, hj]

theorem exact_of_slack {P : Point k L} (h : Bdl (P line)) (z : P.slack = 0) : P.toL.Exact := (nearExact_toL fun _ => h).exact (i := ()) z

theorem exact_pi {P : σ → Point k L} (h : ∀ j, Bdl (P j line)) (d : OnDistinctSites P) (z : ∀ j, (P j).slack = 0) : (pi P).Exact :=
  (nearExact_pi (fun _ => h) fun _ => d).exact (i := ()) (by simp [z])

end Point
end GaussianFoundations.Points
