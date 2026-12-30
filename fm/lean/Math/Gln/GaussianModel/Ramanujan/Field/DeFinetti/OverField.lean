import Gln.GaussianModel.Ramanujan.Field.DeFinetti.InnerSymmetries
import Gln.GaussianModel.Ramanujan.Field.Defs

noncomputable section
namespace RamanujanBound
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Function

variable {R G J : Type} [OpField R] [MulAction Laurent.Sym G] {l : Filter J} [l.NeBot] {N : J → Lin} [∀ i, Ranked (N i)]

open DeFinettiTheory in
theorem Registers.exists_lin (Z : Registers R G l N) : ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (_ : Products L) (j : R →ₒ Op L) (A : G → Op L),
    (∀ (g : Laurent.Sym) x, A (g • x) = g • A x) ∧ (∀ x r, Z.Test x r → ‖A x‖ = r) ∧ ∀ w : FreeRing (R ⊕ G),
      (∀ g : Laurent.Sym, ∀ᶠ i in l, FreeRing.lift (Sum.elim (Z.ρ i) fun x => Z.op i (g • x)) w = 0) → FreeRing.lift (Sum.elim j A) w = 0 := by
  obtain ⟨Y⟩ := Limit.nonempty Z
  obtain ⟨L, _, _, _, A, h⟩ := DeFinettiTheory.exists_products (Y := Y.symmetric) (f := Sum.elim Y.ρ Y.op) (by
    rintro (a | x)
    · exact (exists_lies a).imp fun S o => ⟨o.1, by simpa [Y.τ_one, Limit.symmetric] using Limit.Gen.old (Y := Y) (π := 1) o.2 (by simp [moved]) (by simp [moved])⟩
    · exact ⟨_, (Z.supp x).countable_toSet, .new le_rfl⟩) Sum.inl (fun _ _ => rfl) Y.ρ fun _ => rfl
  obtain ⟨j, e⟩ := exists_ringHom_of_rel h.rel Sum.inl Y.ρ fun _ => rfl
  refine ⟨L, _, _, _, ⟨j, fun g a => by rw [e, e, ← h.smul]; rfl, norm_ringHom j⟩, fun x => A (.inr x), fun g x => h.smul g (.inr x), fun x r t => ?_, fun w k => ?_⟩
  swap; · convert h.rel w (Y.rel w k); ext1 (_ | _) <;> simp [e]
  obtain ⟨y, u, s, z⟩ := Z.exists_prev t
  refine (h.norm (.inr x) (Z.supp x).countable_toSet ⟨_, _, .of t le_rfl, by simp⟩ ⟨_, _, .of u s, funext fun g => ?_⟩).trans (Y.innerSymmetryTests.norm_op t)
  simpa using (Y.innerSymmetryTests.exists_ker (Z.test_smul g t) (Z.test_smul g u) (Y.op_mul z g)).symm

theorem Registers.exists_field (Z : Registers R G l N) : ∃ (R' : Type) (_ : OpField R') (j : R →ₒ R') (A : G → R'),
    (∀ (g : Laurent.Sym) x, A (g • x) = g • A x) ∧ (∀ x r, Z.Test x r → ‖A x‖ = r) ∧ ∀ v w : FreeRing (R ⊕ G),
      (∀ g : Laurent.Sym, ∀ᶠ i in l, FreeRing.lift (Sum.elim (Z.ρ i) fun x => Z.op i (g • x)) v = FreeRing.lift (Sum.elim (Z.ρ i) fun x => Z.op i (g • x)) w) →
        FreeRing.lift (Sum.elim j A) v = FreeRing.lift (Sum.elim j A) w :=
  let ⟨L, _, _, _, j, A, a, b, c⟩ := Z.exists_lin; ⟨Op L, _, j, A, a, b, fun v w => by simpa only [map_sub, sub_eq_zero] using c (v - w)⟩

def moveOp {L : Lin} [Sited L] (e : Site ↪ Site) : Op L →+* Op L := Op.mapHom (TestsBoundedBy.move e).toHom

theorem lies_moveOp {L : Lin} [Sited L] (e : Site ↪ Site) (x : Op L) : Lies (Set.range e) (moveOp e x) := by
  rw [Op.lies_iff, moveOp, Op.mapHom_apply, Op.graph_map]; exact SteinbergRankThree.Bundles.DeFinettiTheory.on_move e _

theorem even_apart_odd {L : Lin} [Sited L] (x y : Op L) : moveOp TestsBoundedBy.even x ⫫ moveOp TestsBoundedBy.odd y :=
  (lies_moveOp _ x).apart (lies_moveOp _ y) (by simp [Set.disjoint_left])

end RamanujanBound
