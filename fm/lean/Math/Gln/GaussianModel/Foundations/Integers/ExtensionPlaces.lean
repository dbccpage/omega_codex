import Gln.GaussianModel.Foundations.Integers.ThetaCode
import Gln.GaussianModel.Foundations.Places.QuotientProducts

noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Places MeasureTheory Set BoundedContinuousFunction
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] (φ : WeakExt L L') (D : PrimeDivisors L Nat.Primes)
  (p : Nat.Primes) {ι α : Type} [Finite ι] {Z : Flow}

theorem integral_dist_ext (X Y : L.Sub ι) :
    ∫ v, dist (val v (φ X)) (val v (φ Y)) ∂placesOver (φ.primes D) p = ∫ v, dist (val v X) (val v Y) ∂placesOver D p := by
  simp only [integral_placesOver]
  refine tendsto_nhds_unique (tendsto_distAt ((φ.primes D).div_nonneg p) _ _) ?_
  simpa only [φ.primes_div, ← map_smul, φ.distAt_eq, φ.divisorDegree_div] using tendsto_distAt (D.div_nonneg p) X Y

private theorem rk_inf_eq {β : Type*} [Lattice β] [OrderBot β] [RankLattice β] (a b : β) : rk (a ⊓ b) = (rk a + rk b - dist a b) / 2 := by
  rw [dist_eq_rk]; linarith [rk_sup_add_inf a b]

private def meets (X Y : α → L.Sub ι) (v : L.Place) (a : α) : Icc (0 : ℝ) (Nat.card ι) := ⟨rk (val v (X a) ⊓ val v (Y a)), rk_nonneg _, rk_le_card _⟩

private theorem measurable_meets (X Y : α → L.Sub ι) : Measurable (meets X Y) :=
  measurable_pi_iff.2 fun a => Measurable.subtype_mk (Continuous.measurable (by simp only [rk_inf_eq, Spec.rk_eq]; fun_prop))

theorem joint_law [Countable α] (X Y : α → L.Sub ι) {s : Set (α → ℝ)} (m : MeasurableSet s) :
    placesOver (φ.primes D) p {v | (fun a => dist (val v (φ (X a))) (val v (φ (Y a)))) ∈ s} =
      placesOver D p {v | (fun a => dist (val v (X a)) (val v (Y a))) ∈ s} := by
  let x (a : α) : (α → Icc (0 : ℝ) (Nat.card ι)) →ᵇ ℝ := mkOfCompact ⟨fun f => f a, by fun_prop⟩
  have key : (placesOver (φ.primes D) p).map (meets (fun a => φ (X a)) fun a => φ (Y a)) = (placesOver D p).map (meets X Y) := by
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
        integral_sub (integrable_const _) (integrable_dist_val ..), integral_dist_ext]
  have := congrArg (· ((fun f a => rk (X a) + rk (Y a) - 2 * (f a).1) ⁻¹' s)) key
  have t : MeasurableSet ((fun (f : α → Icc (0 : ℝ) (Nat.card ι)) a => rk (X a) + rk (Y a) - 2 * (f a).1) ⁻¹' s) := m.preimage (by fun_prop)
  simp only [Measure.map_apply (measurable_meets ..) t] at this
  simpa [preimage, meets, rk_inf_eq, mul_div_cancel₀] using this

variable {S : Set Z} {B : Z → L.Sub ι}

theorem placesOver_exists_ext (s : IsCompact S) (c : Continuous B) (Y : L.Sub ι) :
    placesOver (φ.primes D) p {v | ¬∃ u ∈ S, val v (φ (B u)) = val v (φ Y)} = placesOver D p {v | ¬∃ u ∈ S, val v (B u) = val v Y} := by
  obtain ⟨T, sub, count, d⟩ := s.isSeparable.exists_countable_dense_subset
  have := count.to_subtype
  have e {β : Type} [MetricSpace β] {f : Z → β} (c : Continuous f) y : (∀ n : ℕ, ∃ a : T, dist (f a) y < 1 / (n + 1)) ↔ ∃ u ∈ S, f u = y := by
    have : closure (f '' T) = f '' S := (closure_minimal (image_mono sub) (s.image c).isClosed).antisymm ((image_mono d).trans (image_closure_subset_closure_image c))
    rw [← mem_image, ← this, image_eq_range, Metric.mem_closure_range_iff_nat]; simp only [dist_comm]
  convert joint_law φ D p (fun a : T => B a) (fun _ => Y) (s := {f | ¬∀ n : ℕ, ∃ a, f a < 1 / (n + 1)}) (measurableSet_setOfPred.2 (by fun_prop)) using 4
  · exact (e ((val _).continuous.comp (φ.continuous.comp c)) _).symm.not
  · exact (e ((val _).continuous.comp c) _).symm.not

theorem placesOver_iUnion_le {I : Type*} [Nonempty I] {U : I → Set L.Place} (o : ∀ i, IsOpen (U i)) (d : Directed (· ⊆ ·) U) {ε}
    (h : ∀ i, placesOver D p (U i) ≤ ε) : placesOver D p (⋃ i, U i) ≤ ε := by
  obtain ⟨T, sub, c, ae⟩ := (placesOver D p).exists_ae_subset_biUnion_countable (C := range U) (forall_mem_range.2 fun i => (o i).measurableSet)
  have m : MeasurableSet (⋃₀ T) := (isOpen_sUnion fun _ k => (sub k).elim fun i e => e ▸ o i).measurableSet
  have e {P : L.Place → Prop} : (∀ᵐ v ∂placesOver D p, P v) ↔ ∀ᵐ v, 0 < order (D.div p) v → P v :=
    (ae_withDensity_iff (measurable_order _).ennreal_ofReal).trans (by simp)
  have k := ae_forall_of_isClosed (P := fun i v => v ∉ U i) (m.compl.inter (measurableSet_lt measurable_const (measurable_order (D.div p))))
    (fun i => (o i).isClosed_compl) fun i => (e.1 (ae _ ⟨i, rfl⟩)).mono fun v h s m => s.1 (h s.2 m)
  refine (measure_mono_ae (t := ⋃₀ T) (e.2 (k.mono fun v h l m => by_contra fun n => (mem_iUnion.1 m).elim (h ⟨n, l⟩)))).trans ?_
  have := c.to_subtype
  choose f hf using fun t : T => sub t.2
  rw [sUnion_eq_iUnion, iUnion_eq_iUnion_finset, Monotone.measure_iUnion (s := fun s : Finset T => ⋃ i ∈ s, i.1) fun _ _ l => biUnion_subset_biUnion_left l]
  refine iSup_le fun s => ?_
  classical
  obtain ⟨i, l⟩ := d.finset_le (s.image f)
  exact (measure_mono (iUnion₂_subset fun t m => hf t ▸ l _ (Finset.mem_image_of_mem f m))).trans (h i)

theorem isClosed_exists_val (s : IsCompact S) (c : Continuous B) (Y : L.Sub ι) : IsClosed {v : L.Place | ∃ u ∈ S, val v (B u) = val v Y} := by
  have := isCompact_iff_compactSpace.1 s
  have k : Continuous fun x : L.Sub ι × L.Place => dist (val x.2 x.1) (val x.2 Y) :=
    continuous_prod_of_continuous_lipschitzWith _ 1 (fun X => continuous_dist_val X Y) fun v => .mk_one fun X X' =>
      (dist_dist_dist_le_left ..).trans ((val v).dist_le X X')
  convert isClosedMap_snd_of_compactSpace (X := S) _ (isClosed_eq (k.comp ((c.comp continuous_subtype_val).prodMap continuous_id)) (continuous_const (y := 0)))
  ext; simp; exact bex_def.symm

theorem Acts.placesOver_periods_le {F : SubField L} (ρ : Acts Z F) (s : IsCompact S) : placesOver D p {v | ¬∃ u ∈ S, u ∈ ρ.periods v} ≤
    placesOver (φ.primes D) p {v | ¬∃ u ∈ S, ∀ (ι : Type) [Finite ι] (B : L.Sub ι), F B → val v (φ (ρ u B)) = val v (φ B)} := by
  let I := Σ' (ι : Type) (_ : Finite ι) (B : L.Sub ι), F B
  let P (v : L.Place) : I → Set Z := fun ⟨_, _, B, _⟩ => {u | val v (ρ u B) = val v B}
  have : Nonempty I := ⟨Unit, inferInstance, ⊤, by simp⟩
  have dir (i j : I) : ∃ k, ∀ v, P v k ⊆ P v i ∩ P v j := by
    obtain ⟨ι, _, B, b⟩ := i
    obtain ⟨κ, _, C, c⟩ := j
    refine ⟨⟨_, inferInstance, _, F.prod b c⟩, fun v u (h : _ = _) => ?_⟩
    rw [← dist_eq_zero, PHom.map_prod _ b c, Lax.map_prod, Lax.map_prod, dist_prod, add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg] at h
    exact h.imp dist_eq_zero.1 dist_eq_zero.1
  refine (measure_mono fun v h => ?_).trans (placesOver_iUnion_le D p (U := fun i => {v | ¬∃ u ∈ S, u ∈ P v i})
    (fun ⟨_, _, B, b⟩ => (isClosed_exists_val s (ρ.continuous b) B).isOpen_compl)
    (fun i j => (dir i j).imp fun k h => ⟨fun v => mt (.imp fun _ => .imp_right fun m => (h v m).1), fun v => mt (.imp fun _ => .imp_right fun m => (h v m).2)⟩)
    fun ⟨ι, _, B, b⟩ => (placesOver_exists_ext φ D p s (ρ.continuous b) B).ge.trans (measure_mono fun v => mt (.imp fun _ => .imp_right fun h => h ι B b)))
  by_contra n
  have c : ∀ i, IsClosed (P v i) := fun ⟨_, _, B, b⟩ => isClosed_eq ((val v).continuous.comp (ρ.continuous b)) continuous_const
  obtain ⟨i, e⟩ := s.elim_directed_family_closed (P v) c (by
    rw [Set.disjoint_left]; exact fun u m k => h ⟨u, m, fun ι _ B b => mem_iInter.1 k ⟨ι, ‹_›, B, b⟩⟩) fun i j => (dir i j).imp fun k h => subset_inter_iff.1 (h v)
  exact n (mem_iUnion.2 ⟨i, fun ⟨u, m, k⟩ => Set.disjoint_left.1 e m k⟩)

end GaussianFoundations.Integers
