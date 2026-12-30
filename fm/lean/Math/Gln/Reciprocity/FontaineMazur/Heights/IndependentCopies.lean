import Gln.Reciprocity.FontaineMazur.Heights.Basic

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

open CenteredFamily

theorem pi_coneAdd (x y : ι → CenteredFamily X Γ) :
    CenteredFamily.pi (fun i => x i ∔ y i) = .pi x ∔ .pi y := by
  refine eq_coneAdd_of_inner_eq_add ?_ ?_ ?_ <;> simp only [inner_pi, ← sum_add_distrib] <;>
    refine sum_congr rfl fun i _ => ?_
  · rw [EuclideanCone.inner_self, norm_coneAdd_sq_eq_inner_add_inner]
  · rw [inner_self_coneAdd, EuclideanCone.inner_self]
  · rw [coneAdd_comm, inner_self_coneAdd, EuclideanCone.inner_self, add_comm]

theorem norm_pi_sq (x : ι → CenteredFamily X Γ) : ‖CenteredFamily.pi x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  simp only [← EuclideanCone.inner_self, inner_pi]

theorem pi_smul (t : ℝ≥0) (x : ι → CenteredFamily X Γ) :
    CenteredFamily.pi (fun i => t • x i) = t • .pi x := by
  simp only [CenteredFamily.pi, comap_smul]
  exact (map_coneSum (f := (t • ·)) (EuclideanCone.smul_zero t) (smul_coneAdd t) _ _).symm

theorem dist_pi_sq (x y : ι → CenteredFamily X Γ) :
    dist (CenteredFamily.pi x) (.pi y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  simp only [dist_sq_eq, norm_pi_sq, inner_pi, sum_sub_distrib, sum_add_distrib, mul_sum]

theorem inner_pi_comap (x : ι → CenteredFamily X Γ) (i : ι) (z : CenteredFamily X Γ) :
    ⟪CenteredFamily.pi x, z.comap _ (isBalanced_eval i)⟫ = ⟪x i, z⟫ := by
  classical
  rw [← pi_single, inner_pi, sum_eq_single i] <;> simp +contextual

theorem eq_pi {x : ι → CenteredFamily X Γ} {z : CenteredFamily X (ι → Γ)} (short : ‖z‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2)
    (le : ∀ i, ‖x i‖ ^ 2 ≤ ⟪z, (x i).comap _ (isBalanced_eval i)⟫) : z = .pi x := by
  refine eq_of_norm_sq_add_norm_sq_le_two_mul_inner ?_
  have : ∑ i, ‖x i‖ ^ 2 ≤ ⟪z, .pi x⟫ := (sum_le_sum fun i _ => le i).trans (sum_inner_le_inner_coneSum ..)
  rw [norm_pi_sq]
  linarith

omit [Fintype ι] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ] in
variable (ι) in
theorem isBalanced_each {f : Δ → Γ} (hf : IsBalanced f) : IsBalanced fun (d : ι → Δ) i => f (d i) :=
  IsBalanced.piMap (f := fun _ => f) fun _ => hf

theorem pi_comap (x : ι → CenteredFamily X Γ) {f : Δ → Γ} (hf : IsBalanced f) :
    CenteredFamily.pi (fun i => (x i).comap f hf) = (CenteredFamily.pi x).comap _ (isBalanced_each ι hf) := by
  refine CenteredFamily.ext fun E hE => ?_
  rw [comap_apply _ _ _ hE, pi_apply _ hE, pi_apply _ (hE.comp (isBalanced_each ι hf))]
  exact coneSum_congr fun i _ => comap_apply _ _ _ (hE.comp (isBalanced_eval i))

theorem pi_prod (x : ι → CenteredFamily X Γ) (y : ι → CenteredFamily X Δ) :
    CenteredFamily.pi (fun i => (x i).prod (y i)) = ((CenteredFamily.pi x).prod (.pi y)).comap _
      (.of_bijective (Equiv.arrowProdEquivProdArrow ι (fun _ => Γ) fun _ => Δ).bijective) := by
  simp only [CenteredFamily.prod, pi_coneAdd, pi_comap, comap_add, CenteredFamily.comap_comap]
  rfl

theorem pi_equiv (x : κ → CenteredFamily X Γ) (e : ι ≃ κ) :
    (CenteredFamily.pi fun i => x (e i)).comap (fun (d : κ → Γ) i => d (e i)) (isBalanced_restrict e.injective) = .pi x := by
  refine eq_pi (by rw [norm_comap, norm_pi_sq, e.sum_comp fun k => ‖x k‖ ^ 2]) (e.surjective.forall.2 fun i => ?_)
  have := inner_comap (CenteredFamily.pi fun i => x (e i)) ((x (e i)).comap _ (isBalanced_eval i)) _
    (isBalanced_restrict (α := fun _ => Γ) e.injective)
  rw [inner_pi_comap, CenteredFamily.comap_comap, EuclideanCone.inner_self] at this
  exact this.ge

theorem pi_pi (x : ι → κ → CenteredFamily X Γ) :
    (CenteredFamily.pi fun i => .pi (x i)).comap _ (.of_bijective (Equiv.curry ι κ Γ).bijective) =
      .pi fun p : ι × κ => x p.1 p.2 := by
  refine eq_pi (by simp only [norm_comap, norm_pi_sq, Fintype.sum_prod_type, le_rfl]) fun ⟨i, k⟩ => ?_
  have := inner_comap (CenteredFamily.pi fun i => .pi (x i))
    (((x i k).comap _ (isBalanced_eval (α := fun _ => Γ) k)).comap _ (isBalanced_eval i)) _
    (.of_bijective (Equiv.curry ι κ Γ).bijective)
  rw [inner_pi_comap, inner_pi_comap, CenteredFamily.comap_comap, CenteredFamily.comap_comap,
    EuclideanCone.inner_self] at this
  exact this.ge

omit [Fintype ι] [Fintype κ] in
theorem coneSum_induction_family {Y : Type*} [CatZeroCone Y] (u : κ → ι → Y) {P : Finset ι → (κ → Y) → Prop}
    (s : Finset ι) (zero : P ∅ fun _ => 0)
    (step : ∀ i t (hi : i ∉ t) x, P t x → P (t.cons i hi) fun k => u k i ∔ x k) :
    P s fun k => coneSum s (u k) := by
  classical
  suffices ∀ l : List ι, l.Nodup → P l.toFinset fun k => (l.map (u k)).foldr (· ∔ ·) 0 by
    simpa [coneSum] using this s.toList s.nodup_toList
  intro l
  induction l with
  | nil => exact fun _ => zero
  | cons i l ih =>
    rw [List.nodup_cons]
    intro h
    have hi : i ∉ l.toFinset := by simpa using h.1
    simpa using step i _ hi _ (ih h.2)

omit [Fintype ι] [Finite Γ] [Nonempty Γ] in
theorem dependsOnVar_cons {E : SampleSpace → ι → Γ} {i : ι} {t : Finset ι} (hi : i ∉ t) {x y : X}
    (hx : DependsOnVar x (E · i)) (hy : DependsOnVar y (tuple fun j : t => (E · j))) :
    DependsOnVar (x ∔ y) (tuple fun j : t.cons i hi => (E · j)) :=
  (hx.mono fun _ _ h => congrFun h ⟨i, mem_cons_self ..⟩).coneAdd
    (hy.mono fun _ _ h => funext fun j => congrFun h ⟨j, mem_cons_of_mem j.2⟩)

theorem condProj_congr {α β : Type} {Z : SampleSpace → α} {Z' : SampleSpace → β} (h : Z.FactorsThrough Z')
    (h' : Z'.FactorsThrough Z) (u : X) : condProj Z u = condProj Z' u :=
  ((dependsOnVar_condProj Z u).mono h).eq_condProj_of_dist_le
    (((dependsOnVar_condProj Z' u).mono h').dist_condProj_le u)

theorem pi_map (x : ι → CenteredFamily X Γ) {f : Γ → Δ} (hf : IsBalanced f) :
    CenteredFamily.pi (fun i => (x i).map f hf) = (CenteredFamily.pi x).map _ (isBalanced_each ι hf) := by
  obtain ⟨E, hE⟩ : ∃ E : SampleSpace → ι → Γ, Uniform E := ⟨_, uniform_uniformVariable _⟩
  refine eq_of_apply_eq ((fun d i => f (d i)) ∘ E) ?_
  rw [CenteredFamily.map_apply _ _ _ hE, pi_apply _ hE, pi_apply _ (hE.comp (isBalanced_each ι hf))]
  have key := coneSum_induction_on₂ (u := fun i => x i (E · i)) (w := fun i => (x i).map f hf (f ∘ (E · i)))
    (P := fun t a b => IsCentered a ∧ DependsOnVar a (tuple fun j : t => (E · j)) ∧
      b = condProj (tuple fun j : t => f ∘ (E · j)) a) univ
    ⟨inferInstance, .zero _, (DependsOnVar.zero _).condProj_eq_self.symm⟩ (by
      rintro i - t hi a _ ⟨_, on, rfl⟩
      have hEi : Uniform (E · i) := hE.comp (isBalanced_eval i)
      refine ⟨inferInstance, dependsOnVar_cons hi ((x i).dependsOnVar hEi) on, ?_⟩
      rw [CenteredFamily.map_apply _ _ _ hEi,
        ← (Uniform.independent_of_notMem (E := fun i => (E · i)) hE hi).condProj_pair_coneAdd
          (Y := f ∘ (E · i)) (Y' := tuple fun j : t => f ∘ (E · j))
          ((x i).dependsOnVar hEi) on (fun _ _ h => congrArg f h)
          (fun _ _ h => funext fun j => congrArg f (congrFun h j))]
      apply condProj_congr <;> intro o o' <;> simp [funext_iff, pair, tuple, -cons_eq_insert])
  refine key.2.2.trans (condProj_congr ?_ ?_ _) <;> intro o o' <;> simp [funext_iff, tuple]

end FontaineMazurTheory.Heights
