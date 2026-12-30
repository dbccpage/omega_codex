import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.BandOfCovers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.GroupedSites
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.Main

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent GaussianFoundations.Integers Maass FormsAsCovers.Powers Closed Filter
open Grand (Arith)
open Grand.Variety (Consts HasPoints emb late)
open OpHom (ofFEmb)

variable {L : Lin} [World L] [Arith L] {K E F : Type} [OpField K] [OpField E] [OpField F] {i : Op (Grand.Far.Const L) →ₒ K}

variable (i) in
structure IsLarge : Prop where
  closed : Nullstellensatz.SeparablyClosed (Laurent.lin K)
  absorbs : ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (R : Realisation (absolute L) L'), (Bands.consts R.curve).Rich ∧ Absorbs R ((toOp K).comp i).toSitedFieldEmbedding

theorem toLin_comp (j : K →ₒ E) : j.toLin.comp ((toOp K).comp i).toSitedFieldEmbedding = ((toOp E).comp (j.comp i)).toSitedFieldEmbedding := by
  rw [OpHom.toLin, ← OpHom.toFEmb_comp]; exact congrArg _ (DFunLike.ext _ _ fun a => congrArg (toOp E <| j ·) (ofOp_toOp (i a)))

theorem IsLarge.comp (h : IsLarge i) (j : K →ₒ E) (c : Nullstellensatz.SeparablyClosed (Laurent.lin E)) : IsLarge (j.comp i) :=
  let ⟨_, _, _, _, R, r, a⟩ := h.absorbs; ⟨c, _, _, _, _, R, r, toLin_comp (i := i) j ▸ a.comp j.toLin⟩

theorem IsLarge.ultra (h : IsLarge i) : IsLarge ((UltraPower.diag late).comp i) := h.comp _ (closed_ultraPower late h.closed)

variable (i) in
theorem exists_isLarge : ∃ (E : Type) (_ : OpField E) (j : K →ₒ E), IsLarge (j.comp i) := by
  obtain ⟨_, _, _, _, R, rich⟩ := Bands.exists_realisation_rich (absolute L)
  obtain ⟨k, _, _, _, u, closed, a⟩ := exists_absorbs R ((toOp K).comp i).toSitedFieldEmbedding
  refine ⟨_, _, (ofFEmb u).comp (toOp K), closed_of_onto closed (.id _) Function.surjective_id, _, _, _, _, R, rich, ?_⟩
  replace a := a.comp (toOp (Op k)).toSitedFieldEmbedding
  rwa [← OpHom.toFEmb_ofFEmb u, ← OpHom.toFEmb_comp, ← OpHom.toFEmb_comp] at a

theorem hasPoints_of [Consts K E] [Consts K F] [Grand.Variety.Serves K F] [h : HasPoints K E] (ι : F →ₒ E) (e : ∀ a, ι (emb K F a) = emb K E a) : HasPoints K F :=
  let ⟨Ω, U, p, k⟩ := h.points
  ⟨Ω, U, (p · <| ι ·), fun a => by simpa only [e] using k.1 a, fun s t => by simpa using k.add (ι s) (ι t),
    fun s t => by simpa using k.mul (ι s) (ι t), fun g s => by simpa using k.smul g (ι s), (k.lies <| ι ·)⟩

theorem IsLarge.nonempty_closedConstants_of_isLarge (h : IsLarge i) : Nonempty (ClosureSquareData i) := by
  obtain ⟨L', _, _, _, R, rich, a⟩ := h.absorbs
  obtain ⟨r, inv⟩ := exists_factor (ofFEmb (CoverField.closure L).sqConst) (emb (Op (CoverField.closure L).sqConsts.lin) _).toRingHom
    (fun a => (range_graph_iff _).1 ((Grand.Volume.const_iff _).2 ⟨a, rfl⟩)) (OpHom.map_smul' _)
  obtain ⟨E, _, _, _, c, eq⟩ := Summit.exists_change (Op (CoverField.closure L).Sq) ((Bunch.incl.comp i).comp r)
  obtain ⟨U⟩ : Nonempty (ConstantCompositum c) := inferInstance
  let _ : Consts (Bunch K) (Op (Laurent.lin U.F)) := ⟨(toOp _).comp (emb _ U.F)⟩
  let V : ConstantCompositum c := ⟨Op (Laurent.lin U.F), U.ι.comp (ofOp _), (toOp _).comp U.hom, fun a => (congrArg U.ι (ofOp_toOp _)).trans (U.const a),
    fun a => (congrArg U.ι (ofOp_toOp _)).trans (U.same a), fun φ M h => toOp_surjective.forall.2 (U.generates (φ.comp (toOp _)) M (Sum.rec (h <| .inl ·) (h <| .inr ·))), _, rfl⟩
  have : Grand.Variety.Serves (Bunch K) (Op (Laurent.lin U.F)) := V.serves
  have : HasPoints (Bunch K) (Op (Laurent.lin U.F)) := hasPoints_of V.ι V.const
  have same (a) : emb (Bunch K) U.F (Bunch.incl (i a)) = U.hom (ofFEmb (CoverField.closure L).sqConst a) := by
    obtain ⟨b, e⟩ := (Grand.Volume.const_iff (CoverField.closure L).sqConsts).1 ((SitedFieldEmbedding.range_apply _).2 ⟨_, (graph_ofFEmb _ a).symm⟩)
    rw [← e, ← (ofFEmb _).injective ((inv b).trans e)]; exact ((U.change.const b).trans (congrArg _ congr($(U.j_eq.symm.trans eq) b))).symm
  obtain ⟨j, k⟩ := a.comp (Bunch.incl (K := K)).toLin
  refine ⟨⟨L', Laurent.lin U.F, R, (emb (Bunch K) U.F).toLin.range, ((toOp _).comp U.hom).toSitedFieldEmbedding, ⟨rich, .of_change U.change, sup_eq_top U.generates, (emb (Bunch K) U.F).toLin.compPartialFieldEmb j,
    fun _ => SitedFieldEmbedding.range_self .., fun C => (congrArg ((emb (Bunch K) U.F).toLin ·) (k C)).trans ?_⟩, closed_consts (closed_bunch h.closed),
    toOp_surjective.forall.2 fun x => (OpHom.range_toLin _).trans (exists_congr fun _ => (toOp _).injective.eq_iff.symm), fun a => (congrArg (toOp _) (same a)).trans (Op.graph_inj.1 ?_)⟩⟩
  · have e := congrArg (fun f => ((toOp U.F).comp f).toSitedFieldEmbedding) (DFunLike.ext ((emb (Bunch K) U.F).comp (Bunch.incl.comp i)) (U.hom.comp (ofFEmb (CoverField.closure L).sqConst)) same)
    replace e := ((congrArg _ (toLin_comp _)).trans (toLin_comp _)).trans (e.trans (OpHom.toFEmb_comp ((toOp _).comp U.hom) (ofFEmb (CoverField.closure L).sqConst)))
    rw [OpHom.toFEmb_ofFEmb] at e; exact congr($e C)
  rw [graph_ofFEmb (SitedFieldEmbedding.comp ..)]; exact (((toOp _).comp U.hom).toFEmb_graph _).symm.trans (congrArg (((toOp _).comp U.hom).toSitedFieldEmbedding ·) (graph_ofFEmb ..))

end FormsAsCovers.Summit.Prime.Yoneda
