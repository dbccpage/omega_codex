import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Homomorphisms
import Gln.GaussianModel.MaassForms.RichFields.Subfield

namespace SteinbergRankThree.Bundles

open GaussianFoundations GaussianFoundations.Galois Maass Equiv Lin.Sub
open GaussianFoundations.Laurent (Op Products)

variable {L F : Lin} [Tensor L] [Tensor F]

theorem closed_equalizer (φ ψ : Emb L F) : (Class.equalizer φ.toHom ψ.toHom).Closed := fun _ _ =>
  isClosed_eq (Isometry.of_dist_eq φ.dist_eq).continuous (Isometry.of_dist_eq ψ.dist_eq).continuous

theorem swaps_gen {α : Type} {ι : α → Type} [∀ a, Finite (ι a)] {A : ∀ a, F.Sub (ι a)} {k : SubField F}
    (h : ∀ (g : Perm Site) (R : Set Site), R.Countable → (∀ s ∈ R, g s = s) → ∀ t : Finset (Perm Site × α), ∃ θ : Op F,
      IsUnit θ ∧ k θ.graph ∧ On Rᶜ θ.graph ∧ ∀ p ∈ t, turn θ.graph (perm p.1 (A p.2)) = perm g (perm p.1 (A p.2))) : k.Swaps (.gen A) := by
  classical
  intro g R c f _ _ X x ε pos
  obtain ⟨β, _, p, a, E, e, d⟩ := SubField.exists_expr (k := ⊥) (A := A) (X := X) (by simpa) (half_pos pos)
  have := Fintype.ofFinite β
  obtain ⟨θ, u, m, o, t⟩ := h g R c f (Finset.univ.image fun b => (p b, a b))
  refine ⟨_, m, o, Op.isPacking_graph.2 u, ?_⟩
  let φ := Op.turnEmb u
  replace t b : φ (perm (p b) (A (a b))) = perm g (perm (p b) (A (a b))) := t (p b, a b) (Finset.mem_image_of_mem _ (Finset.mem_univ b))
  replace e : φ (perm 1 E) = perm g (perm 1 E) := Laurent.core_apply.1 ((bot_le : ⊥ ≤ Laurent.core _ (closed_equalizer φ (perm g))) e) 1
  rw [perm_one] at e
  set Y := E.relImage (.sigma fun b => perm (p b) (A (a b)))
  have q : φ Y = perm g Y := by simp [Y, e, t]
  have := dist_triangle_right (φ X) (perm g X) (φ Y)
  rw [φ.dist_eq, q, Emb.dist_eq] at this
  exact this.trans_lt (by linarith)

variable [Complete L] [Products L] [Complete F] {A : Type} [Ring A]

theorem exists_isometric {a : A →+* Op L} {b : A →+* Op F} (d : DenseRange a) (l : ∀ x, ‖b x‖ ≤ ‖a x‖) :
    ∃ φ : Op L →+* Op F, (∀ x, φ (a x) = b x) ∧ ∀ x, ‖φ x‖ = ‖x‖ := by
  let _ := Op.normed (L := F)
  let _ := PseudoMetricSpace.induced a inferInstance
  have left (x y : Op F) : ‖x * y‖ ≤ ‖x‖ := rk_mono Op.range_mul_le
  have right (x y : Op F) : ‖x * y‖ ≤ ‖y‖ := by
    simpa only [Op.rk_ker, sub_le_sub_iff_left] using rk_mono (show y.ker ≤ (x * y).ker from fun _ => by simp +contextual)
  have : CompleteSpace (Op F) := Op.isUniformEmbedding_graph.completeSpace <| IsClosed.isComplete <| by
    simp only [Set.range, Op.exists_graph]
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))
  have : ContinuousMul (Op F) := ⟨continuous_prod_of_continuous_lipschitzWith _ 1
    (fun x => AddMonoidHomClass.continuous_of_bound (AddMonoidHom.mulLeft x) 1 (by simp [right]))
    fun y => .mk_one (by simp [dist_eq_norm, ← sub_mul, left])⟩
  have : IsTopologicalSemiring (Op F) := {}
  have i : IsUniformInducing a := ⟨rfl⟩
  have u : UniformContinuous b := LipschitzWith.uniformContinuous <| .mk_one fun x y =>
    show _ ≤ dist (a x) (a y) by simpa [dist_eq_norm] using l (x - y)
  obtain ⟨φ, c, e⟩ : ∃ φ : Op L →+* Op F, Continuous φ ∧ ∀ x, φ (a x) = b x :=
    ⟨IsDenseInducing.extendRingHom i d u, (uniformContinuous_uniformly_extend i d u).continuous, uniformly_extend_of_ind i d u⟩
  have le x : ‖φ x‖ ≤ ‖x‖ := d.induction_on x (isClosed_le c.norm continuous_norm) (by simpa [e])
  refine ⟨φ, e, fun x => (le x).antisymm ?_⟩
  obtain ⟨y, r⟩ := x.regular
  have s := (norm_le_insert' 1 (φ x * φ y)).trans (add_le_add (left ..) (show _ ≤ ‖1 - x * y‖ by simpa using le (1 - x * y)))
  rw [Laurent.rank_one_sub (by rw [← mul_assoc, r]), Laurent.rank_mul_quasi r, show ‖(1 : Op F)‖ = 1 by simp [← Op.rk_range]] at s
  linarith

theorem exists_fEmb_of_dense {a : A →+* Op L} {b : A →+* Op F} (d : DenseRange a) (l : ∀ x, ‖b x‖ ≤ ‖a x‖)
    (c : ∀ (g : Perm Site) x, ∃ y, g • a x = a y ∧ g • b x = b y) : ∃ j : SitedFieldEmbedding L F, ∀ x, j (a x).graph = (b x).graph := by
  obtain ⟨φ, e, r⟩ := exists_isometric d l
  let _ := Op.normed (L := F)
  have k := Op.continuous_graph.comp (AddMonoidHomClass.isometry_of_norm φ r).continuous
  have s (g : Perm Site) x : φ (g • x) = g • φ x := by
    rw [← Op.graph_inj, Op.graph_smul]
    refine d.induction_on x (isClosed_eq (k.comp (continuous_const_smul g)) ((Isometry.of_dist_eq (perm g).dist_eq).continuous.comp k)) fun x => ?_
    obtain ⟨y, p, q⟩ := c g x
    simp [p, e, ← q]
  obtain ⟨σ, h⟩ := Laurent.exists_partialFieldEmb_graph_eq (.id (Op L)) φ (.id _) r (by simp [s]) fun g x => ⟨g • x, by simp [s]⟩
  exact ⟨σ.after (.id L) fun _ _ => Laurent.mem_of_graphs (Laurent.generated_self (RingHom.id (Op L))), fun x => e x ▸ h (a x)⟩

end SteinbergRankThree.Bundles
