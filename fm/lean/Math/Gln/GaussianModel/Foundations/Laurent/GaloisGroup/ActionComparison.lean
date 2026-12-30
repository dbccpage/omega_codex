import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.Defs
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.GeneratedSubfields

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Filter
open Galois (SubField SitedFieldEmbedding)
variable {R R' L L' E F : Type} [OpField R] [OpField R'] [OpField L] [OpField L'] [OpField E] [OpField F]
  {K M : Lin} [Tensor K] [Complete K] [Products K] [Tensor M] [Complete M] [Products M] {Δ : Type} [Group Δ] [TopologicalSpace Δ]

namespace OpHom
variable {φ : R →ₒ L} {ψ : L →ₒ E}

theorem exists_comp_eq (χ : R →ₒ E) (ψ : L →ₒ E) (h : ∀ x, χ x ∈ range ψ) : ∃ φ, ψ.comp φ = χ :=
  Generates.exists_factor (generates_of_dense denseRange_id) χ ψ h

theorem toLin_eq_iff {σ : SitedFieldEmbedding (lin R) (lin L)} : φ.toLin = σ ↔ ∀ x, σ (toOp R x).graph = (toOp L (φ x)).graph :=
  ⟨fun h => by simp [← h], fun h => fEmb_ext (toOp_surjective.forall.2 (by simp [h]))⟩

theorem toLin_comp_eq (ψ : L →ₒ E) (φ : R →ₒ L) : (ψ.comp φ).toLin = ψ.toLin.comp φ.toLin := by simp [toLin_eq_iff]

theorem exists_toLin (σ : SitedFieldEmbedding (lin R) (lin L)) : ∃ φ : R →ₒ L, φ.toLin = σ :=
  ⟨(ofOp L).comp ((ofFEmb σ).comp (toOp R)), by simp [toLin_eq_iff]⟩

theorem sameConstants_of_dense {A : Type*} {a : A → L} (d : DenseRange a) (h : ∀ (g : Sym) (S : Set Site) (x : ℕ → A), S.Countable → (∀ s ∈ S, g s = s) →
    ∃ θ : R, IsUnit θ ∧ Lies Sᶜ θ ∧ ∀ n, φ θ * a (x n) = g • a (x n) * φ θ) : φ.SameConstants := fun g S x c f => by
  choose y m l using fun n => mem_closure_iff_seq_limit.1 (d (x n))
  choose z e using m
  refine (h g S (Nat.unpaired z) c f).imp fun θ k => ⟨k.1, k.2.1, fun n => ?_⟩
  exact (isClosed_eq (continuous_const_mul _) ((continuous_const_smul g).mul_const _)).mem_of_tendsto (l n)
    (.of_forall fun i => by simpa [e] using k.2.2 (n.pair i))

theorem sameConstants_of_surjective (s : Surjective φ) : φ.SameConstants := sameConstants_of_dense s.denseRange fun g S x c f =>
  (OpField.swaps g S x c f).imp fun _ k => ⟨k.1, k.2.1, fun n => by simpa using congrArg φ (k.2.2 n)⟩

theorem SameConstants.left (h : (ψ.comp φ).SameConstants) : ψ.SameConstants := fun g S x c f =>
  let ⟨θ, u, l, e⟩ := h g S x c f; ⟨φ θ, u.map φ, by simpa, e⟩

theorem SameConstants.right (h : (ψ.comp φ).SameConstants) : φ.SameConstants := fun g S x c f =>
  (h g S (ψ ∘ x) c f).imp fun _ k => ⟨k.1, k.2.1, fun n => ψ.injective (by simpa using k.2.2 n)⟩

theorem SameConstants.comp (k : ψ.SameConstants) (h : φ.SameConstants) : (ψ.comp φ).SameConstants := fun g S x c f => by
  obtain ⟨A, a, l⟩ := exists_lies x
  obtain ⟨p, d⟩ := Site.exists_disjoint a ((a.union c).union ((a.union c).image g))
  rw [disjoint_union_left] at d
  obtain ⟨q, q₁, q₂⟩ := Site.exists_glue₂ (a.union c) (a.image p) g 1 d.1 (by simpa using d.2)
  obtain ⟨θ, u, -, e⟩ := k p ∅ x countable_empty (by simp)
  obtain ⟨η, v, o, i⟩ := h q _ (fun _ => θ) (c.union (a.image p)) fun s m => m.elim (fun m => (q₁ s (.inr m)).trans (f s m)) (q₂ s)
  refine ⟨η, v, o.mono (by simp), fun n => ((u.map (MulSemiringAction.toRingHom Sym L q)).map ψ).mul_left_cancel ?_⟩
  have r := congrArg (q • ·) (e n)
  simp only [smul_mul', ((l.apply n).image p).fixed q₂, (l.apply n).congr fun s m => q₁ s (.inl m)] at r
  replace i : q • ψ θ * ψ (φ η) = ψ (φ η) * ψ θ := by simpa using congrArg ψ (i 0).symm
  have m := (Lies.apart ((ψ.comp φ).lies_iff.2 o) ((l.apply n).image p) (by grind)).commute
  simp only [MulSemiringAction.toRingHom_apply, map_smul, comp_apply] at m ⊢
  rw [← mul_assoc, i, mul_assoc, e, m.left_comm, ← i, ← mul_assoc, ← r, mul_assoc]

theorem sameConstants_congr {φ' : R' →ₒ L'} {α : R →ₒ R'} {β : L →ₒ L'} (a : Surjective α) (b : Surjective β) (e : φ'.comp α = β.comp φ) :
    φ.SameConstants ↔ φ'.SameConstants :=
  ⟨fun h => .left (e ▸ (sameConstants_of_surjective b).comp h), fun h => .right (e ▸ h.comp (sameConstants_of_surjective a))⟩

theorem sameConstants_ofFEmb {σ : SitedFieldEmbedding K M} : (ofFEmb σ).SameConstants ↔ Exchanges σ.range univ := by
  refine ⟨fun h => (exchanges_generated (x := id) (by simp) fun g S x c f => ?_).mono le_rfl fun e _ => mem_of_graphs (generated_self id) e.X,
    fun h g S x c f => ?_⟩
  · obtain ⟨θ, u, l, e⟩ := h g S x c f
    exact ⟨_, (range_graph_iff σ).2 ⟨θ, rfl⟩, u.map _, by simpa, e⟩
  · obtain ⟨θ, m, u, l, e⟩ := h (range fun n => ⟨(x n).graph⟩) (subset_univ _) (countable_range _) g S c f
    obtain ⟨θ, rfl⟩ := (range_graph_iff σ).1 m
    exact ⟨θ, by simpa [isUnit_iff_rank] using u, by simpa using l, fun n => (Op.turn_graph u).1 (by simpa using e _ ⟨n, rfl⟩)⟩

theorem sameConstants_iff : φ.SameConstants ↔ Exchanges φ.toLin.range univ :=
  (sameConstants_congr toOp_surjective toOp_surjective (by ext1; simp [toLin])).trans sameConstants_ofFEmb

end OpHom

theorem Exchanges.hasProducts {σ : SitedFieldEmbedding K M} {N : SubField M} (h : Exchanges σ.range univ) (l : σ.range ≤ N) : HasProducts N :=
  hasProducts_iff.2 ⟨((hasProducts_range σ).2 inferInstance).1.mono l, h.mono l (subset_univ _)⟩

theorem HasProducts.le_of_graphs {N N' : SubField M} (h : HasProducts N) (l : ∀ x : Op M, N x.graph → N' x.graph) : N ≤ N' := by
  have := h.lin
  rw [← N.range_incl, SitedFieldEmbedding.range_le]
  exact fun _ _ => mem_of_graphs (P := (N'.preimage N.incl).toClass) fun x => by simpa using l (OpHom.ofFEmb N.incl x)

def IsOpSubfield (S : Set L) : Prop := ∃ N : SubField (lin L), ∀ x, x ∈ S ↔ N (toOp L x).graph

namespace IsOpSubfield
variable {S : Set L}

theorem range (φ : R →ₒ L) : IsOpSubfield (range φ) := ⟨_, fun _ => φ.range_toLin.symm⟩

theorem equalizer (φ ψ : L →ₒ E) : IsOpSubfield {x | φ x = ψ x} := ⟨.equalizer φ.toLin ψ.toLin, by simp [(toOp E).injective.eq_iff]⟩

theorem preimage (h : IsOpSubfield S) (φ : R →ₒ L) : IsOpSubfield (φ ⁻¹' S) := let ⟨N, e⟩ := h; ⟨N.preimage φ.toLin, by simp [e]⟩

theorem iInter {I : Sort*} {S : I → Set L} (h : ∀ i, IsOpSubfield (S i)) : IsOpSubfield (⋂ i, S i) := by
  choose N e using h; exact ⟨⨅ i, N i, by simp [e]⟩

theorem exists_field (h : IsOpSubfield S) {φ : R →ₒ L} (c : φ.SameConstants) (l : ∀ x, φ x ∈ S) :
    ∃ (E : Type) (_ : OpField E) (i : R →ₒ E) (j : E →ₒ L), j.comp i = φ ∧ Set.range j = S := by
  obtain ⟨N, e⟩ := h
  have := ((OpHom.sameConstants_iff.1 c).hasProducts (φ.range_toLin_le fun x => (e _).1 (l x))).lin
  have r : Set.range ((ofOp L).comp (.ofFEmb N.incl)) = S := Set.ext fun x => by
    have := range_graph_iff N.incl (y := toOp L x)
    rw [N.range_incl] at this; simp [e, this, ← (toOp L).injective.eq_iff]
  obtain ⟨i, q⟩ := φ.exists_comp_eq _ fun x => r.ge (l x)
  exact ⟨_, _, i, _, q, r⟩

end IsOpSubfield

namespace OpAction
variable (ρ : OpAction Δ L) {φ : R →ₒ L}

def ofAction (ρ : Galois.Action Δ M) : OpAction Δ (Op M) where
  toFun d := .ofFEmb (ρ d⁻¹)
  one_apply _ := Op.graph_inj.1 (by simp [ρ.one_apply])
  mul_apply _ _ _ := Op.graph_inj.1 (by simp [ρ.mul_apply])
  continuous x := by
    simp only [Op.isUniformEmbedding_graph.isEmbedding.continuous_iff, comp_def, graph_ofFEmb, continuous_iff_continuousAt (f := fun d : Δ => ρ d⁻¹ _)]
    refine fun d => tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 ((ρ.continuous (ρ d⁻¹ x.graph)).tendsto d)).congr fun e => ?_)
    simpa [dist_comm] using (ρ e).isometry.dist_eq (ρ e⁻¹ x.graph) (ρ d⁻¹ x.graph)

@[simp] theorem ofAction_apply (ρ : Galois.Action Δ M) (d) : ofAction ρ d = .ofFEmb (ρ d⁻¹) := rfl

theorem faithful_ofAction {ρ : Galois.Action Δ M} : (ofAction ρ).Faithful ↔ ρ.Faithful := by
  rw [Faithful, inv_surjective.forall]
  simp only [← Op.graph_inj, ofAction_apply, inv_inv, graph_ofFEmb, inv_eq_one]
  exact forall_congr' fun d => imp_congr_left ⟨fun h => by simp [fEmb_ext (τ := .id M) h], fun h _ => h ..⟩

variable [IsTopologicalGroup Δ]

def toAction : Galois.Action Δ (lin L) where
  toFun d := (ρ d⁻¹).toLin
  one_apply _ := by rw [OpHom.toLin_eq_iff (σ := .id _) |>.2] <;> simp
  mul_apply d e _ := by rw [OpHom.toLin_eq_iff (σ := (ρ e⁻¹).toLin.comp (ρ d⁻¹).toLin) |>.2] <;> simp
  continuous := mem_of_graphs (P := ⟨fun X => Continuous fun d => (ρ d⁻¹).toLin X, by simp [continuous_const],
    fun h k => by simpa using h.inf k, fun h => by simp only [Hom.map_map]; fun_prop, fun h => by simp only [Hom.map_comap]; fun_prop⟩) <|
      toOp_surjective.forall.2 fun x => by have := ρ.continuous x; simp only [OpHom.toLin_graph]; exact Op.continuous_graph.comp ((toOp L).continuous.comp (this.comp continuous_inv))

@[simp] theorem toAction_apply (d) : ρ.toAction d = (ρ d⁻¹).toLin := rfl

variable {ρ}

theorem faithful_iff : ρ.Faithful ↔ ρ.toAction.Faithful := by
  simp [← faithful_ofAction, Faithful, toOp_surjective.forall, OpHom.toLin, (toOp L).injective.eq_iff]

variable [CompactSpace Δ]

theorem over_ofAction {ρ : Galois.Action Δ M} {σ : SitedFieldEmbedding K M} : (ofAction ρ).Over (.ofFEmb σ) ↔ ρ.fixed = σ.range := by
  have e (x : Op M) : (∀ d, ofAction ρ d x = x) ↔ ρ.fixed x.graph := by rw [inv_surjective.forall]; simp [← Op.graph_inj]
  have p := (hasProducts_range σ).2 inferInstance
  refine ⟨fun h => ?_, fun h => ⟨fun {x} => by rw [e, h, range_graph_iff]; rfl, OpHom.sameConstants_ofFEmb.2 ?_⟩⟩
  · replace e x := ((range_graph_iff σ).trans h.mem_range).trans (e x)
    have l := p.le_of_graphs fun x => (e x).1
    exact le_antisymm (((OpHom.sameConstants_ofFEmb.1 h.constants).hasProducts l).le_of_graphs fun x => (e x).2) l
  · exact p.exchanges.reach.mono le_rfl fun _ _ => le_reach_of_galois (h ▸ ρ.isGalois).top p.rich trivial

theorem over_iff : ρ.Over φ ↔ ρ.toAction.fixed = φ.toLin.range := by
  have c := φ.sameConstants_iff.trans OpHom.sameConstants_ofFEmb.symm
  have e : (∀ x, x ∈ range (OpHom.ofFEmb φ.toLin) ↔ ∀ d, ofAction ρ.toAction d x = x) ↔ ∀ x, x ∈ range φ ↔ ∀ d, ρ d x = x := by
    simp [toOp_surjective.forall, toOp_surjective.exists, OpHom.toLin, (toOp L).injective.eq_iff]
  exact Iff.trans ⟨fun h => ⟨e.2 (@h.1) _, c.1 h.2⟩, fun h => ⟨e.1 (@h.1) _, c.2 h.2⟩⟩ over_ofAction

end OpAction
end GaussianFoundations.Laurent
