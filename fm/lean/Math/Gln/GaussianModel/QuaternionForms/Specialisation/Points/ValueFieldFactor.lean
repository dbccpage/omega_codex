import Gln.GaussianModel.QuaternionForms.Specialisation.Points.Embedding
import Gln.GaussianModel.QuaternionForms.ValuedField.Defs
import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.ActionComparison

noncomputable section
namespace QuaternionForms.SpecialPoints
open GaussianFoundations GaussianFoundations.Laurent Function Lin.Sub
open GaussianFoundations.Galois (Point SitedFieldEmbedding SubField turn)

variable {L E : Type} [CField L] [OpField E] {Λ Ω Ω' : Lin} [Tensor Λ] [Tensor Ω] [Tensor Ω'] {ι : Type} [Finite ι]

variable (L) in
theorem sameConstants : (Const.incl L).SameConstants := fun g T x c f =>
  let ⟨θ, m, u, l, e⟩ := CField.swaps_const g T x c f
  ⟨.mk θ m, Const.isUnit_coe.1 u, Const.lies_coe.1 l, e⟩

theorem value_turn {x : Spec Λ Ω} {a b} (h : HasValue x a b) (u : IsUnit b) (X : Λ.Sub ι) : turn b.graph (x X) = x (turn a.graph X) := by
  refine eq_of_le_of_rk_le (fun w m => ?_) (by simp [Galois.rk_turn, u, (h.inverse u).1])
  obtain ⟨v, n, rfl⟩ := Op.mem_turn_graph.1 m
  exact HasValue.family (fun _ => h) id (fun v m => Op.mem_turn_graph.2 ⟨v, m, rfl⟩) v n

theorem exists_products [Complete Ω] (x : Point (lin L) Ω) (h : ∀ c ∈ consts L, ∃ b, HasValue x.toSpec (toOp L c) b) :
    ∃ N : SubField Ω, HasProducts N ∧ ∀ {ι : Type} [Finite ι] (X : (lin L).Sub ι), N (x X) := by
  obtain ⟨ψ, p⟩ := exists_values (.of ((toOp L).comp (Const.incl L))) x fun c => h c c.mem
  obtain ⟨σ, s⟩ := exists_fEmb ψ
  let f (e : Elem (lin L)) : Elem Ω := ⟨x e.X⟩
  let N := core (hull (Set.range f)) closed_hull
  have m {ι : Type} [Finite ι] (X : (lin L).Sub ι) : N (x X) := core_apply.2 fun g => x.map_perm g X ▸ subset_hull (a := f ⟨_⟩) ⟨_, rfl⟩
  have n c : N (ψ c).graph := p c ▸ m _
  have l : σ.range ≤ N := σ.range_le.2 fun _ _ => mem_of_graphs (P := N.toClass.preimage σ.toHom) (toOp_surjective.forall.2 fun c => by simpa [s] using n c)
  refine ⟨N, hasProducts_iff.2 ⟨((hasProducts_range σ).2 inferInstance).1.mono l,
    (Exchanges.hull (s := Set.range f) fun t l c g R d r => ?_).mono le_rfl fun e m => by simpa [elems] using (core_apply (c := closed_hull)).1 m 1⟩, m⟩
  have : Nonempty (Elem (lin L)) := ⟨⟨(⊤ : (lin L).Sub Unit)⟩⟩
  obtain ⟨θ, k, u, o, e⟩ := OpHom.sameConstants_iff.1 (sameConstants L) _ (Set.subset_univ _) (c.image (invFun f)) g R d r
  obtain ⟨θ, rfl⟩ := toOp_surjective θ
  obtain ⟨θ, rfl⟩ := (OpHom.range_toLin _).1 k
  replace u : IsUnit (ψ θ) := (isUnit_map ψ).2 (by simpa [isUnit_iff_rank] using u)
  refine ⟨ψ θ, n θ, u, Op.lies_iff.2 (p θ ▸ x.on (Op.lies_iff.1 o)), fun y m => ?_⟩
  rw [← invFun_eq (l m)]
  exact (value_turn (p θ) u _).trans ((congrArg (x ·) (e _ ⟨y, m, rfl⟩)).trans (x.map_perm ..))

theorem finite_iff {x : Point Λ Ω} {Λ' : Lin} [Tensor Λ'] {y : Point Λ' Ω'} (i : SitedFieldEmbedding Ω Ω') {a : Op Λ} {a' : Op Λ'} (e : i (x a.graph) = y a'.graph) :
    (∃ b, HasValue x.toSpec a b) ↔ ∃ b, HasValue y.toSpec a' b := by
  rw [HasValue.exists_iff, HasValue.exists_iff, ← i.eq_iff]; simp [e]

theorem exists_factor (φ : OpsIn L Λ) (x : Point Λ Ω) (h : ∀ c ∈ consts L, ∃ b, HasValue x.toSpec (φ c) b) :
    ∃ (E : Type) (_ : OpField E) (Ω' : Lin) (_ : Tensor Ω') (i : SitedFieldEmbedding Ω Ω') (σ : SitedFieldEmbedding (lin E) Ω') (y : Point (lin L) (lin E)),
      (∀ a, σ (y (toOp L a).graph) = i (x (φ a).graph)) ∧ ∀ a, (∃ b, HasValue y.toSpec (toOp L a) b) ↔ ∃ b, HasValue x.toSpec (φ a) b := by
  obtain ⟨Ω', _, _, ⟨i⟩⟩ := exists_complete Ω
  obtain ⟨x', e⟩ : ∃ x' : Point (lin L) Ω', ∀ a, i (x (φ a).graph) = x' (toOp L a).graph :=
    let ⟨τ, t⟩ := exists_fEmb φ; ⟨comp i.toPoint (comp x τ.toPoint), fun a => by simp [t]⟩
  obtain ⟨N, p, m⟩ := exists_products x' fun c m => (finite_iff i (e c)).1 (h c m)
  have := p.lin
  let y : Point (lin L) N.lin := ⟨⟨⟨fun X => N.toLin (x' X), N.incl.eq_iff.1 (by rw [N.incl_toLin (m _)]; simp),
    N.incl.eq_iff.1 (by rw [N.incl_toLin (m _)]; simp), fun l => N.incl.le_iff.1 (by simpa [m] using x'.le_comap l)⟩, by simp [m]⟩,
    fun g X => by simp [N.toLin.map_perm g (m X)]⟩
  have k a : (N.incl.comp (ofOp (Op N.lin)).toSitedFieldEmbedding) (comp (toOp (Op N.lin)).toSitedFieldEmbedding.toPoint y (toOp L a).graph) = x' (toOp L a).graph := by
    change N.incl ((ofOp (Op N.lin)).toSitedFieldEmbedding.comp (toOp (Op N.lin)).toSitedFieldEmbedding (N.toLin _)) = _
    simp [-SitedFieldEmbedding.comp_apply, ← OpHom.toFEmb_comp, m]
  exact ⟨_, _, _, _, i, _, _, fun a => (k a).trans (e a).symm, fun a => (finite_iff _ (k a)).trans (finite_iff i (e a)).symm⟩

theorem finite_resolvent (x : Point (lin L) (lin E)) (h : ∀ c ∈ consts L, ∃ b, HasValue x.toSpec (toOp L c) b) {a ρ : L} {γ : Const L}
    (g : IsGeneric (Const.incl L).toNHom {a} γ) (r : (a - γ) * ρ = 1) : ∃ b, HasValue x.toSpec (toOp L ρ) b := by
  obtain ⟨j, p⟩ : ∃ j : Const L →ᵣ E, ∀ c : Const L, HasValue x.toSpec (toOp L c) (toOp E (j c)) :=
    let ⟨ψ, p⟩ := exists_values (.of ((toOp L).comp (Const.incl L))) x fun c => h c c.mem
    ⟨⟨(ofOp E).toRingHom.comp ψ.toRingHom, by simp⟩, by simpa using p⟩
  have k := (p γ).rel_resolvent (a' := toOp L a) (ρ := toOp L ρ) (by simpa using congrArg (toOp L) r) (by simpa using congrArg (toOp L) (mul_symm r))
  let X := (Converse.mod (x (toOp L a).graph)).map ((LinearMap.proj (Sum.inl ())).prod (.proj (Sum.inr ())))
  have m (y : E × E) : y ∈ X ↔ (x (toOp L a).graph).Rel (fun _ => y.1) fun _ => y.2 :=
    ⟨fun ⟨v, m, e⟩ => e ▸ mem_iff_rel.1 m, fun m => ⟨_, m, rfl⟩⟩
  obtain q | q := g E j X ((Converse.fg_mod _).map _) <| by
    rintro ⟨g, θ⟩ ⟨u, e⟩ _ ⟨v, m, rfl⟩
    have t := value_turn (p θ) ((u.map j).map _) (toOp L a).graph
    rw [(Op.turn_graph (y := g • toOp L a) ((Const.isUnit_coe.2 u).map _)).2 (by simpa using congrArg (toOp L) (e a rfl)), Op.graph_smul, x.map_perm] at t
    obtain ⟨w, m, e⟩ := Op.mem_turn_graph.1 (t.ge (show g • v ∈ g • x (toOp L a).graph from Converse.mem_smul.2 (by rwa [inv_smul_smul])))
    exact ⟨_, ⟨w, m, rfl⟩, Prod.ext (congrFun e _).symm (congrFun e _).symm⟩
  · refine HasValue.exists_iff.2 (bot_unique fun u n => funext fun _ => q (u ()) ((m _).2 ((k ..).2 ?_)))
    simpa [Lin.Sub.Rel, toOp_apply (x := j γ) (a := u ()), Pi.zero_def] using n
  · refine HasValue.exists_iff_top.2 (top_unique fun w _ => ?_)
    obtain ⟨y, n, e⟩ := q (w ())
    rw [show w = fun _ => y.2 - j γ * y.1 from funext fun _ => e.symm]
    exact mem_map_fst.2 ⟨_, (k ..).1 ((m _).1 n)⟩

end QuaternionForms.SpecialPoints
