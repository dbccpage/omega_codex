import Gln.GaussianModel.Foundations.Integers.ExtensionPlaces

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Integers Lin.Sub Filter Topology GaussianFoundations.Galois GaussianFoundations.Places MeasureTheory Set BoundedContinuousFunction
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] (φ : WeakExt L L') {ι α : Type} [Finite ι]
  {ν : Measure L.Place} {ν' : Measure L'.Place} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

private theorem rk_inf_eq {β : Type*} [Lattice β] [OrderBot β] [RankLattice β] (a b : β) : rk (a ⊓ b) = (rk a + rk b - dist a b) / 2 := by
  rw [dist_eq_rk]; linarith [rk_sup_add_inf a b]

private def meets (X Y : α → L.Sub ι) (v : L.Place) (a : α) : Icc (0 : ℝ) (Nat.card ι) := ⟨rk (val v (X a) ⊓ val v (Y a)), rk_nonneg _, rk_le_card _⟩

private theorem measurable_meets (X Y : α → L.Sub ι) : Measurable (meets X Y) :=
  measurable_pi_iff.2 fun a => Measurable.subtype_mk (Continuous.measurable (by simp only [rk_inf_eq, Spec.rk_eq]; fun_prop))

theorem joint_law_of_means [Countable α] (X Y : α → L.Sub ι) {s : Set (α → ℝ)} (m : MeasurableSet s)
    (mean : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), ∫ v, dist (val v (φ X)) (val v (φ Y)) ∂ν' = ∫ v, dist (val v X) (val v Y) ∂ν) :
    ν' {v | (fun a => dist (val v (φ (X a))) (val v (φ (Y a)))) ∈ s} =
      ν {v | (fun a => dist (val v (X a)) (val v (Y a))) ∈ s} := by
  let x (a : α) : (α → Icc (0 : ℝ) (Nat.card ι)) →ᵇ ℝ := mkOfCompact ⟨fun f => f a, by fun_prop⟩
  have key : ν'.map (meets (fun a => φ (X a)) fun a => φ (Y a)) = ν.map (meets X Y) := by
    refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := ⟨Algebra.adjoin ℝ (range x), fun h => h⟩) (fun f g ne => ?_) fun f h => ?_
    · obtain ⟨a, ne⟩ := Function.ne_iff.1 ne
      exact ⟨_, ⟨_, ⟨x a, Algebra.subset_adjoin ⟨a, rfl⟩, rfl⟩, rfl⟩, Subtype.val_injective.ne ne⟩
    replace h : f ∈ Submodule.span ℝ (Submonoid.closure (range x)) := (Algebra.adjoin_eq_span ℝ _).le h
    induction h using Submodule.span_induction with
    | zero => simp
    | add f g _ _ a b => simp [integral_add (f.integrable _) (g.integrable _), a, b]
    | smul c f _ a => simp [integral_const_mul, a]
    | mem f h =>
      obtain ⟨κ, _, A, B, e, e'⟩ : ∃ (κ : Type) (_ : Finite κ) (A B : L.Sub κ), (∀ v, f (meets X Y v) = rk (val v A ⊓ val v B)) ∧
          ∀ v, f (meets (fun a => φ (X a)) (fun a => φ (Y a)) v) = rk (val v (φ A) ⊓ val v (φ B)) := by
        induction h using Submonoid.closure_induction with
        | mem f h => obtain ⟨a, rfl⟩ := h; exact ⟨ι, ‹_›, X a, Y a, fun _ => rfl, fun _ => rfl⟩
        | one => exact ⟨Unit, inferInstance, ⊤, ⊤, by simp⟩
        | mul f g _ _ a b =>
          obtain ⟨κ, _, A, B, e, e'⟩ := a
          obtain ⟨μ, _, A', B', k, k'⟩ := b
          obtain ⟨S, c, a, b, a', b'⟩ := Site.exists_large ((eventually_on A).and ((eventually_on B).and ((eventually_on A').and (eventually_on B'))))
          obtain ⟨π, d⟩ := Site.exists_disjoint c c
          have mul {L : Lin} [World L] [Sheaves L] [Places L] (v : L.Place) {A B : L.Sub κ} {A' B' : L.Sub μ} (a : On S A) (b : On S B) (a' : On S A')
              (b' : On S B') : rk (val v A ⊓ val v B) * rk (val v A' ⊓ val v B') = rk (val v (A.tens (perm π A')) ⊓ val v (B.tens (perm π B'))) := by
            replace a' := On.compl (On.image a' π) d
            replace b' := On.compl (On.image b' π) d
            rw [val_tens v ⟨S, a, a'⟩, val_tens v ⟨S, b, b'⟩, tens_inf_tens, Tensor.rk_tens ((On S).inf (on_val v a) (on_val v b))
              ((On _).inf (on_val v a') (on_val v b')), val_perm, val_perm, ← Hom.map_inf, Emb.rk_eq]
          let j : SitedFieldEmbedding L L' := ⟨φ.toEmb, φ.map_perm⟩
          refine ⟨_, inferInstance, A.tens (perm π A'), B.tens (perm π B'), fun v => ?_, fun v => ?_⟩
          · rw [← mul v a b a' b', ← e, ← k]; rfl
          · simp only [tens, Hom.map_inf, Lax.map_left, Lax.map_right, φ.map_perm]
            exact (congrArg₂ _ (e' v) (k' v)).trans (mul v (j.on a) (j.on b) (j.on a') (j.on b'))
      simp [integral_map (measurable_meets ..).aemeasurable f.continuous.aestronglyMeasurable, e, e', rk_inf_eq, integral_div,
        integral_sub (integrable_const _) (integrable_dist_val ..), mean]
  have := congrArg (· ((fun f a => rk (X a) + rk (Y a) - 2 * (f a).1) ⁻¹' s)) key
  have t : MeasurableSet ((fun (f : α → Icc (0 : ℝ) (Nat.card ι)) a => rk (X a) + rk (Y a) - 2 * (f a).1) ⁻¹' s) := m.preimage (by fun_prop)
  simp only [Measure.map_apply (measurable_meets ..) t] at this
  simpa [preimage, meets, rk_inf_eq, mul_div_cancel₀] using this

end RankTwoForms.Square
