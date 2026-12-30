import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SiteGrouping
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.ClosedConstants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.GenericBaseChange

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent FormsAsCovers.Powers Closed
open Grand (Arith)
open Grand.Variety (Consts Serves emb)
open OpHom (ofFEmb)

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Products Ω] [Tensor Ω'] [Complete Ω'] [Products Ω'] {K₀ F₀ K E : Type} [OpField K₀] [OpField F₀] [Consts K₀ F₀]
  [OpField K] [OpField E] [Consts K E] [Serves K E]

theorem exists_lift (N : SubField Ω) [Products N.lin] (φ : K →ₒ Op Ω) (h : ∀ x, N (φ x).graph) : ∃ ψ : K →ₒ Op N.lin, ∀ x, ofFEmb N.incl (ψ x) = φ x := by
  have k (x) : (φ.comp (ofOp K)).toSitedFieldEmbedding (toOp K x).graph = (φ x).graph := by rw [OpHom.toFEmb_graph, OpHom.comp_apply, ofOp_toOp]
  have m ⦃ι : Type⦄ [Finite ι] (X : (lin K).Sub ι) : N ((φ.comp (ofOp K)).toSitedFieldEmbedding X) :=
    mem_of_graphs (P := N.toClass.preimage (φ.comp (ofOp K)).toSitedFieldEmbedding.toHom) (toOp_surjective.forall.2 fun x => (congrArg (N ·) (k x)).mpr (h x)) X
  refine ⟨(ofFEmb ((φ.comp (ofOp K)).toSitedFieldEmbedding.codRestrict N m)).comp (toOp K), fun x => Op.graph_inj.1 ?_⟩
  rw [graph_ofFEmb, OpHom.comp_apply, graph_ofFEmb, ← k]; simp

theorem range_le {N : SubField Ω} (φ : Op Ω' →ₒ Op Ω) (h : ∀ x, N (φ x).graph) : φ.toSitedFieldEmbedding.range ≤ N := fun _ _ _ m =>
  let ⟨X, e⟩ := (SitedFieldEmbedding.range_apply _).1 m
  e ▸ mem_of_graphs (P := N.toClass.preimage φ.toSitedFieldEmbedding.toHom) (fun x => (congrArg (N ·) (φ.toFEmb_graph x)).mpr (h x)) X

structure ConstantCompositum (c : Change K₀ F₀ K E) where
  F : Type
  [field : OpField F]
  [consts : Consts K F]
  ι : F →ₒ E
  hom : F₀ →ₒ F
  const (a : K) : ι (emb _ _ a) = emb _ _ a
  same (s : F₀) : ι (hom s) = c.hom s
  generates : Generates (Sum.elim (emb K F) hom)
  j : K₀ →ₒ K
  j_eq : c.j = j

attribute [instance] ConstantCompositum.field ConstantCompositum.consts

namespace ConstantCompositum
variable {c : Change K₀ F₀ K E} (U : ConstantCompositum c)

instance serves : Serves K U.F := ⟨fun g T x a b => (Serves.out (K := K) g T (U.ι <| x ·) a b).imp fun θ => .imp_right <| .imp_right fun e n => U.ι.injective <| by
  change U.ι (emb K _ θ * _) = U.ι (_ * emb K _ θ)
  rw [map_mul, map_mul, U.const, map_smul]; exact e n⟩

abbrev change : Change K₀ F₀ K U.F := ⟨U.j, U.hom, fun a => U.ι.injective (by rw [U.same, U.const, c.const, U.j_eq]), fun a s ε p =>
  (c.shadow a s ε p).imp fun _ => .imp_right fun h x m => by rw [← U.ι.rank_map, map_mul, U.same, U.const]; exact h x m⟩

instance instNonempty : Nonempty (ConstantCompositum c) := by
  let N := (emb K E).toLin.range ⊔ c.hom.toLin.range
  have : Products N.lin := (Grand.Volume.Exact.hasProducts _ le_sup_left).lin
  obtain ⟨j, a⟩ := exists_lift N ((toOp E).comp (emb K E)) fun x => SubField.sup_left ((OpHom.range_toLin _).2 ⟨x, rfl⟩)
  obtain ⟨f, b⟩ := exists_lift N ((toOp E).comp c.hom) fun x => SubField.sup_right ((OpHom.range_toLin _).2 ⟨x, rfl⟩)
  let _ : Consts K (Op N.lin) := ⟨j⟩
  refine ⟨Op N.lin, (ofOp E).comp (ofFEmb N.incl), f, fun x => (congrArg (ofOp E) (a x)).trans (ofOp_toOp _), fun x => (congrArg (ofOp E) (b x)).trans (ofOp_toOp _), fun φ M h y => ?_, _, rfl⟩
  let P : SubField N.lin := ⟨M.toClass.preimage φ.toSitedFieldEmbedding.toHom, M.closed.preimage _, fun g X m => (congrArg (M ·) (φ.toSitedFieldEmbedding.map_perm g X)).mpr (M.perm_mem g m)⟩
  have mem (x : Op N.lin) : P x.graph ↔ M (φ x).graph := by rw [← φ.toFEmb_graph]; rfl
  have k {x z} (m : M (φ x).graph) (e : ofFEmb N.incl x = z) : P.image N.incl z.graph := ⟨_, (mem x).2 m, e ▸ (graph_ofFEmb ..).symm⟩
  obtain ⟨X, m, e⟩ := (sup_le (range_le _ fun _ => k (h (.inl _)) (a _)) (range_le _ fun _ => k (h (.inr _)) (b _)) : N ≤ P.image N.incl) (N.incl_mem y.graph)
  exact (mem y).1 ((show X = y.graph by simpa using e) ▸ m)

end ConstantCompositum

theorem graph_mul {N : SubField Ω} {a b : Op Ω} (x : N a.graph) (y : N b.graph) : N (a * b).graph := by rw [Op.graph_mul]; exact Class.relComp _ x y

theorem generates_bunch {c : Change K₀ F₀ K E} (h : Generates (Sum.elim (emb K E) c.hom)) :
    Generates (Sum.elim (emb (Bunch K) (Bunch E)) (c.trans Bunch.change).hom) := fun φ M m (y : E) => by
  obtain ⟨θ, e⟩ := Bunch.exists_conj (K := K) (.refl _) fun _ => y
  replace e : emb (Bunch K) (Bunch E) (Bunch.of θ.1) * Bunch.incl y * emb (Bunch K) (Bunch E) (Bunch.of θ⁻¹.1) = y :=
    (e 0).trans ((QuaternionForms.move_eq (g := 1) _ (Nominal.lies y) fun _ _ => rfl).trans (one_smul ..))
  rw [← e, map_mul, map_mul]
  exact graph_mul (graph_mul (m (.inl _)) (h (φ.comp Bunch.incl) M (Sum.rec (fun a => (congrArg (fun x => M (φ x).graph) (Bunch.change.const a)).mpr (m (.inl _))) (m <| .inr ·)) y)) (m (.inl _))

theorem sup_eq_top {f : Op Ω →ₒ E} (gen : Generates (Sum.elim (emb K E) f)) : (emb K E).toLin.range ⊔ ((toOp E).comp f).toSitedFieldEmbedding.range = ⊤ :=
  top_unique fun _ _ X _ => mem_of_graphs (toOp_surjective.forall.2 (gen (toOp E) (_ ⊔ _) (Sum.rec (fun x => SubField.sup_left ((OpHom.range_toLin _).2 ⟨x, rfl⟩))
    fun x => SubField.sup_right ((SitedFieldEmbedding.range_apply _).2 ⟨_, OpHom.toFEmb_graph ((toOp E).comp f) x⟩)))) X

theorem exists_extension {L : Lin} [World L] [Arith L] {F : CoverField L} [IsCover F] (c : Change (Op F.sqConsts.lin) (Op F.Sq) K E) (gen : Generates (Sum.elim (emb K E) c.hom))
    {k : SubField Ω} {σ : SitedFieldEmbedding F.Sq Ω} (h : IsGeneric k σ) (j : K →ₒ Op Ω) (mem : ∀ a, k (j a).graph) (e : ∀ a, j (c.j a) = ofFEmb σ (emb _ _ a)) :
    ∃ φ : E →ₒ Op Ω, (∀ a, φ (emb K E a) = j a) ∧ ∀ s, φ (c.hom s) = ofFEmb σ s := by
  obtain ⟨r, inv⟩ := (emb K E).toLin.exists_inverse
  have val {ι : Type} [Finite ι] (X : (lin K).Sub ι) : (j.comp (ofOp K)).toSitedFieldEmbedding.compPartialFieldEmb r ((emb K E).toLin X) = (j.comp (ofOp K)).toSitedFieldEmbedding X := congrArg ((j.comp (ofOp K)).toSitedFieldEmbedding ·) (inv X)
  obtain ⟨τ, a, b⟩ := exists_square_emb (.of_change c) h (sup_eq_top gen)
    ((j.comp (ofOp K)).toSitedFieldEmbedding.compPartialFieldEmb r) (by rintro _ _ _ ⟨X, -, rfl⟩; exact range_le (j.comp (ofOp K)) (fun _ => mem _) ((SitedFieldEmbedding.range_apply _).2 ⟨r X, rfl⟩)) fun _ _ C => by
      obtain ⟨X, eq⟩ := F.sqConsts.exists_incl ((SitedFieldEmbedding.range_apply _).2 ⟨C, rfl⟩)
      have x : (emb K E).toLin.comp ((toOp K).comp c.j).toSitedFieldEmbedding = ((toOp E).comp c.hom).toSitedFieldEmbedding.comp (ofFEmb F.sqConsts.incl).toSitedFieldEmbedding := by
        rw [OpHom.toLin, ← OpHom.toFEmb_comp, ← OpHom.toFEmb_comp]
        exact congrArg _ (DFunLike.ext _ _ fun a => congrArg (toOp E) ((congrArg (emb K E) (ofOp_toOp (c.j a))).trans (c.const a).symm))
      have y : (j.comp (ofOp K)).toSitedFieldEmbedding.comp ((toOp K).comp c.j).toSitedFieldEmbedding = (ofFEmb σ).toSitedFieldEmbedding.comp (ofFEmb F.sqConsts.incl).toSitedFieldEmbedding := by
        rw [← OpHom.toFEmb_comp, ← OpHom.toFEmb_comp]; exact congrArg _ (DFunLike.ext _ _ fun a => (congrArg j (ofOp_toOp (c.j a))).trans (e a))
      simp only [OpHom.toFEmb_ofFEmb] at x y
      rw [← eq]; exact congr($y X).symm.trans ((val _).symm.trans (congrArg ((j.comp (ofOp K)).toSitedFieldEmbedding.compPartialFieldEmb r ·) congr($x X)))
  refine ⟨(ofFEmb τ).comp (toOp E), fun x => Op.graph_inj.1 ?_, fun s => Op.graph_inj.1 ?_⟩ <;> rw [OpHom.comp_apply, graph_ofFEmb]
  · rw [a ((OpHom.range_toLin _).2 ⟨x, rfl⟩), ← OpHom.toLin_graph, val, OpHom.toFEmb_graph, OpHom.comp_apply, ofOp_toOp]
  · rw [graph_ofFEmb, ← b, OpHom.toFEmb_graph]; rfl

section
variable {L : Lin} [World L] [Arith L] {F : CoverField L} [IsCover F] {c : Change (Op F.sqConsts.lin) (Op F.Sq) K E} (U : ConstantCompositum c) (c' : Change (Op F.sqConsts.lin) (Op F.Sq) K E) (e : c.j = c'.j)
include e

theorem ConstantCompositum.exists_hom : ∃ ι : U.F →ₒ E, (∀ a : K, ι (emb _ _ a) = emb _ _ a) ∧ ∀ s, ι (U.hom s) = c'.hom s := by
  obtain ⟨φ, a, b⟩ := exists_extension U.change U.generates (.of_change c') ((toOp E).comp (emb K E)) (fun x => (OpHom.range_toLin _).2 ⟨x, rfl⟩) fun x => by
    rw [OpHom.ofFEmb_toFEmb]; exact congrArg (toOp E) ((congrArg (emb K E <| · x) (U.j_eq.symm.trans e)).trans (c'.const x).symm)
  rw [OpHom.ofFEmb_toFEmb] at b
  exact ⟨(ofOp E).comp φ, fun x => (congrArg (ofOp E) (a x)).trans (ofOp_toOp _), fun x => (congrArg (ofOp E) (b x)).trans (ofOp_toOp _)⟩

abbrev ConstantCompositum.along : ConstantCompositum c' := ⟨U.F, (U.exists_hom c' e).choose, U.hom, (U.exists_hom c' e).choose_spec.1, (U.exists_hom c' e).choose_spec.2, U.generates, U.j, e ▸ U.j_eq⟩

end

end FormsAsCovers.Summit.Prime.Yoneda
