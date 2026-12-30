import Mathlib

set_option autoImplicit false

open Topology Function Matrix

namespace MainClauses.ArithmeticGeometry.Name

namespace ConjugacyCaseCondition

section
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] {j : G →* H} (c : Continuous j)
include c

theorem map_closure (N : Subgroup G) : N.topologicalClosure.map j = (N.map j).topologicalClosure :=
  SetLike.coe_injective (c.isClosedMap.closure_image_eq_of_continuous c (N : Set G)).symm

theorem map_component [T2Space G] (o : Surjective j) : (Subgroup.connectedComponentOfOne G).map j = Subgroup.connectedComponentOfOne H := by
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    have := c.image_connectedComponent_subset 1 ⟨x, hx, rfl⟩
    rwa [map_one] at this
  · have op := (MonoidHom.isOpenQuotientMap_of_isQuotientMap (φ := j) (IsQuotientMap.of_surjective_continuous o c)).isOpenMap
    by_contra n
    have : Nonempty {Z : Set G // IsClopen Z ∧ 1 ∈ Z} := ⟨⟨Set.univ, isClopen_univ, trivial⟩⟩
    obtain ⟨Z, e⟩ := ((isClosed_singleton (x := y)).preimage c).isCompact.elim_directed_family_closed (fun Z : {Z : Set G // IsClopen Z ∧ 1 ∈ Z} => Z.1) (fun Z => Z.2.1.1)
      (Set.disjoint_left.2 fun x a b => n ⟨x, (connectedComponent_eq_iInter_isClopen (1 : G)).ge b, a⟩)
      fun Z Z' => ⟨⟨Z.1 ∩ Z'.1, Z.2.1.inter Z'.2.1, Z.2.2, Z'.2.2⟩, Set.inter_subset_left, Set.inter_subset_right⟩
    have cl : IsClopen (j '' Z.1) := ⟨c.isClosedMap _ Z.2.1.1, op _ Z.2.1.2⟩
    obtain ⟨x, a, b⟩ := cl.connectedComponent_subset (x := 1) ⟨1, Z.2.2, map_one j⟩ hy
    exact Set.disjoint_left.1 e b a
end

theorem split {G Z : Type} [Group G] [TopologicalSpace G] {l n m : ℕ} [CompactSpace (unitaryGroup (Fin n) ℂ)] [CompactSpace (unitaryGroup (Fin m) ℂ)] {φ : Z → G} (d : DenseRange φ)
    (r : G →ₜ* unitaryGroup (Fin l) ℂ) (a : Z → unitaryGroup (Fin n) ℂ) (b : Z → unitaryGroup (Fin m) ℂ) (X : Matrix (Fin l) (Fin n ⊕ Fin m) ℂ) (Y : Matrix (Fin n ⊕ Fin m) (Fin l) ℂ)
    (xy : X * Y = 1) (yx : Y * X = 1) (h : ∀ z, (r (φ z)).val * X = X * fromBlocks (a z).val 0 0 (b z).val) :
    ∃ t : G →ₜ* unitaryGroup (Fin n) ℂ × unitaryGroup (Fin m) ℂ, (∀ z, t (φ z) = (a z, b z)) ∧ ∀ g, t g = 1 → r g = 1 := by
  let f (p : unitaryGroup (Fin n) ℂ × unitaryGroup (Fin m) ℂ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ := fromBlocks p.1.val 0 0 p.2.val
  have fc : Continuous f := (continuous_subtype_val.comp continuous_fst).matrix_fromBlocks continuous_const continuous_const (continuous_subtype_val.comp continuous_snd)
  have fi : Injective f := fun p q e => Prod.ext (Subtype.ext (fromBlocks_inj.1 e).1) (Subtype.ext (fromBlocks_inj.1 e).2.2.2)
  have fm (p q) : f (p * q) = f p * f q := by simp [f, fromBlocks_multiply]
  have f1 : f 1 = 1 := by simp [f]
  have emb := fc.isClosedEmbedding fi
  let F (g : G) := Y * ((r g).val * X)
  have Fc : Continuous F := continuous_const.matrix_mul ((continuous_subtype_val.comp r.continuous).matrix_mul continuous_const)
  have Fz (z) : f (a z, b z) = F (φ z) := by
    show _ = Y * (_ * X)
    rw [h, ← Matrix.mul_assoc, yx, Matrix.one_mul]
  have back (g) : X * F g = (r g).val * X := by
    show X * (Y * _) = _
    rw [← Matrix.mul_assoc, xy, Matrix.one_mul]
  have Fm (g g') : F (g * g') = F g * F g' := by
    show Y * (_ * X) = Y * (_ * X) * F g'
    rw [Matrix.mul_assoc, Matrix.mul_assoc, back, map_mul, Submonoid.coe_mul, Matrix.mul_assoc]
  have ex (g) : ∃ p, f p = F g := d.induction_on (p := fun g => F g ∈ Set.range f) g (emb.isClosed_range.preimage Fc) fun z => ⟨_, Fz z⟩
  choose t ht using ex
  refine ⟨⟨MonoidHom.mk' t fun g g' => fi (by rw [fm, ht, ht, ht, Fm]), emb.isInducing.continuous_iff.2 (Fc.congr fun g => (ht g).symm)⟩, fun z => fi ((ht _).trans (Fz z).symm), fun g e => Subtype.ext ?_⟩
  have e : t g = 1 := e
  have := congrArg (· * Y) (back g)
  simp only [← ht, e, f1, Matrix.mul_one, Matrix.mul_assoc, xy] at this
  exact this.symm

end ConjugacyCaseCondition

end MainClauses.ArithmeticGeometry.Name
