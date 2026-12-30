import Gln.GaussianModel.Foundations.Laurent.RichFields.Basic

noncomputable section
namespace GaussianFoundations.Laurent
open Lin.Sub Function Op Filter Topology Set
open Galois (SubField SitedFieldEmbedding turn)
open Inertia (Rich)
variable {F L L' : Lin} [Tensor F] [Tensor L] [Tensor L'] {ι R : Type} [Finite ι] [OpField R] {I : Type*} {k N : SubField L} {X : L.Sub ι}

def asymptotic (l : Filter I) (σ τ : I → Emb L L') : Class L where
  Mem X := Tendsto (fun i => dist (σ i X) (τ i X)) l (𝓝 0)
  top := by simp [tendsto_const_nhds]
  inf h k := squeeze_zero (fun _ => dist_nonneg) (fun i => by simpa using dist_inf_inf ..) (add_zero (0 : ℝ) ▸ h.add k)
  map h := squeeze_zero (fun _ => dist_nonneg) (fun i => by simpa using dist_map_le ..) h
  comap h := squeeze_zero (fun _ => dist_nonneg) (fun i => by simpa using dist_comap_le ..) h

theorem closed_asymptotic (l : Filter I) (σ τ : I → Emb L L') : (asymptotic l σ τ).Closed := fun _ _ => isClosed_of_closure_subset fun X h =>
  Metric.tendsto_nhds.2 fun ε p => by
    obtain ⟨Y, m, d⟩ := Metric.mem_closure_iff.1 h _ (div_pos p three_pos)
    filter_upwards [Tendsto.eventually_lt_const (div_pos p three_pos) m] with i e
    have := dist_triangle4 (σ i X) (σ i Y) (τ i Y) (τ i X)
    simp [dist_comm Y] at this ⊢; linarith

theorem swaps_reach (h : k.Rich) : k.Swaps (reach k) := by
  intro g R d f ι _ X x ε p
  obtain ⟨S, cS, oS⟩ := exists_on X
  let A := S ∪ R ∪ g '' (S ∪ R)
  obtain ⟨r, l, c, m⟩ := exists_countable_hull (s := elems k.toClass ∪ elems (On Aᶜ)) (t := {⟨X⟩})
    (by simpa [elems] using reach_apply.1 x 1 A ((cS.union d).union ((cS.union d).image g))) (by simp)
  have := (c.mono (inter_subset_left (t := elems (On Aᶜ)))).to_subtype
  obtain ⟨T, s, cT, oT⟩ := On.exists_countable_family fun e : ↥(r ∩ elems (On Aᶜ)) => e.2.2
  obtain ⟨d₁, d₂⟩ := disjoint_union_left.1 (subset_compl_iff_disjoint_left.1 s)
  obtain ⟨π, e, e'⟩ := Site.exists_glue₂ (cS.union d) cT g 1 d₁ (by simpa using d₂)
  have near (i : Finset (elems k.toClass) × ℕ) : ∃ (θ : Op L) (u : IsUnit θ), k θ.graph ∧ On (R ∪ T)ᶜ θ.graph ∧
      ∀ y ∈ i.1, dist (turnEmb u y.1.X) (perm π y.1.X) ≤ 1 / (i.2 + 1) := by
    obtain ⟨_, m, o, p, d⟩ := h.swaps π _ (d.union cT) (fun s m => m.elim (fun m => (e s (.inr m)).trans (f s m)) (e' s))
      (k.sigma fun n => (i.1.equivFin.symm n).1.2) (1 / (i.2 + 1)) (by positivity)
    obtain ⟨θ, u, rfl⟩ := exists_unit p
    rw [← turnEmb_apply u, Lax.map_sigma, Lax.map_sigma, dist_sigma] at d
    refine ⟨θ, u, m, o, Subtype.forall'.2 (i.1.equivFin.symm.surjective.forall.2 fun n => le_trans ?_ d.le)⟩
    apply Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ n)
  choose θ u a o q using near
  have := (hull_le (closed_asymptotic (atTop ×ˢ atTop) (fun i => turnEmb (u i)) fun _ => perm π)).2 (fun y j => ?_) (m rfl)
  · obtain ⟨i, l⟩ := (Tendsto.eventually_lt_const p this).exists
    exact ⟨_, a i, On.mono (o i) (by simp), isPacking_graph.2 (u i), On.congr (On.inl oS) e ▸ l⟩
  obtain n | n := l j
  · exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (((eventually_ge_atTop {⟨y, n⟩}).prod_inl _).mono fun i l => q i ⟨y, n⟩ (l (by simp)))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd)
  have p := oT ⟨y, j, n⟩
  exact tendsto_const_nhds.congr fun i => zero_eq_dist.2 <|
    ((isPacking_graph.2 (u i)).pack_left (On.indep_compl (On.inr p) (o i))).trans (On.fixed p e').symm

theorem reach_of_near (h : ∀ g, ∀ ε > 0, ∃ θ : (Op L)ˣ, k θ.1.graph ∧ dist (turn θ.1.graph X) (perm g X) < ε) : reach k X := by
  refine reach_apply.2 fun g A c => (closed_hull ι).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨S, d, o⟩ := exists_on X
  obtain ⟨π, a⟩ := Site.exists_disjoint d c
  obtain ⟨θ, m, l⟩ := h (g⁻¹ * π) ε p
  refine ⟨perm g (turn θ⁻¹.1.graph (perm (g⁻¹ * π) X)), ?_, ?_⟩
  · have a : hull (elems k.toClass ∪ elems (On Aᶜ)) (perm π X) := subset_hull (a := ⟨_⟩) (.inr (On.mono (On.image o π) a.subset_compl_left))
    have b : hull (elems k.toClass ∪ elems (On Aᶜ)) (perm g θ⁻¹.1.graph) :=
      subset_hull (a := ⟨_⟩) (.inl (k.perm_mem g (graph_of_inverse θ.mul_inv θ.inv_mul ▸ k.comap m)))
    rw [Galois.map_turn, ← perm_mul, mul_inv_cancel_left, mem_ofPred]; unfold turn pack packAlong; in_class
  · rw [Emb.dist_eq, ← (turnEmb θ.isUnit).dist_eq]
    refine lt_of_eq_of_lt (congrArg _ ?_) l
    ext; simp [mem_turn_graph, ← mul_apply]

theorem swaps_iff_le_reach (h : k.Rich) : k.Swaps N ↔ N ≤ reach k := ⟨fun s _ _ _ x => reach_of_near fun g ε p => by
  obtain ⟨_, m, -, v, d⟩ := s g ∅ (by simp) (by simp) x ε p
  obtain ⟨θ, u, rfl⟩ := exists_unit v
  exact ⟨u.unit, m, d⟩, (swaps_reach h).mono le_rfl⟩

theorem reach_image [Complete L] (h : k.Rich) (σ : SitedFieldEmbedding L L') : reach (k.image σ) (σ X) ↔ reach k X := by
  rw [← SubField.preimage_apply, ← SubField.single_le, ← SubField.gc, ← swaps_iff_le_reach (h.image σ), ← SubField.single_le, ← swaps_iff_le_reach h]
  exact ⟨.of_image σ, (·.image σ)⟩

theorem mem_reach_ops [Complete F] [Rich F] {φ : SitedFieldEmbedding F (lin R)} {x : R} : x ∈ (reach φ.range).ops ↔ ∀ (g : Sym) (S : Set Site), S.Countable →
    (∀ s ∈ S, g s = s) → ∀ ε > 0, ∃ θ : Op F, IsUnit θ ∧ On Sᶜ θ.graph ∧ ‖φ.ops θ * x - g • x * φ.ops θ‖ < ε := by
  have key {θ : Op F} (u : IsUnit θ) (g : Sym) :
      dist (turn (φ θ.graph) (toOp R x).graph) (perm g (toOp R x).graph) = 2 * ‖φ.ops θ * x - g • x * φ.ops θ‖ := by
    obtain ⟨v, e⟩ := u.map φ.ops
    rw [← graph_ops, ← e, (turn_graph (y := toOp R (v * x * v⁻¹.1)) (v.isUnit.map _)).2 (by simp only [← map_mul, Units.inv_mul_cancel_right]),
      ← graph_smul, dist_graph, ← map_smul, ← map_sub, OpHom.rank_map, ← rank_mul_unit v.isUnit, sub_mul, Units.inv_mul_cancel_right]
  refine ⟨fun h g S c f ε p => ?_, fun h => reach_of_near fun g ε p => ?_⟩
  · obtain ⟨_, ⟨Θ, -, rfl⟩, o, v, d⟩ := swaps_reach (Inertia.Rich.out.image φ) g S c f (mem_ops.1 h) (2 * ε) (by positivity)
    obtain ⟨θ, u, rfl⟩ := exists_unit (SubField.isPacking_of_emb φ v)
    exact ⟨θ, u, φ.on_iff.1 o, by linarith [key u g]⟩
  · obtain ⟨θ, u, -, d⟩ := h g ∅ (by simp) (by simp) _ (half_pos p)
    refine ⟨((u.map φ.ops).map (toOp R)).unit, ?_⟩
    rw [IsUnit.unit_spec, graph_ops]; exact ⟨φ.range_self _, (key u g).trans_lt (by linarith)⟩

end GaussianFoundations.Laurent
