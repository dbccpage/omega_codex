import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.RankExtensionEnvelope
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.MapsAndRelations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Rounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ComparableProducts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.BaseChange

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory Limits QuaternionForms RamanujanBound RamanujanBound.Axes Filter Robustness Robustness.Ranks Robustness.Values Robustness.Link GenericFibreTheory.Rational
open Grand.Limit (Divisors IsConvex)
open Products.Rough (dm HasLengths length_range_rowModule_map dim_range_eq_sub_dim_ker)
open Transport (IsAmple)
open Transport.Frame (rowModuleFunctor)
open Diagonal.PartialClassEmbedding (groundMap)

noncomputable section

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex}

open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety in
def eachTerm {K F K' F' : Type} [OpField K] [OpField F] [Consts K F] [OpField K'] [OpField F'] [Consts K' F'] (c : Summit.Change K F K' F') :
    Summit.Change (UltraPower K late) (UltraPower F late) (UltraPower K' late) (UltraPower F' late) where
  j := UltraPower.map late c.j
  hom := UltraPower.map late c.hom
  const := (UltraPower.mk_surjective late).forall.2 fun a => by simp only [emb_mk, UltraPower.map_mk, c.const]
  shadow := (UltraPower.mk_surjective late).forall.2 fun a s ε p => by
    classical
    choose z e using fun x : UltraPower F late => UltraPower.mk_surjective late x
    choose b large small using fun i => c.shadow (a i) (s.image (z · i)) ε p
    refine ⟨.mk late b, le_of_tendsto_of_tendsto' (UltraPower.tendsto_rank ..) ((UltraPower.tendsto_rank ..).add_const ε) large, fun x m => ?_⟩
    rw [← e x, emb_mk, emb_mk, UltraPower.map_mk, ← map_mul, ← map_mul]
    exact le_of_tendsto_of_tendsto' (UltraPower.tendsto_rank ..) ((UltraPower.tendsto_rank ..).add_const ε) fun i => small i _ (Finset.mem_image_of_mem (z · i) m)

variable (Y) in
abbrev rooted : Summit.Near.EvenSiteBaseChange X.self := letI c : Summit.Change X.self.C X.self.Fn Y.C Y.Fn := eachTerm (eachTerm Y.change)
  ⟨Y, c, fun s => (GaussianFoundations.Laurent.UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => GaussianFoundations.Laurent.UltraPower.map_mk ..)), c.j.toRingHom, Grand.Variety.map_ev c.j, c.j.lies_iff.2⟩

theorem dim_map_cut_arc (T : ShiftRepresentation Y) {V : Type} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] [Products.Rough.Finite' Y.C V] (ρ : Y.K →+* Module.End Y.Cᵐᵒᵖ V) {U : Submodule Y.Cᵐᵒᵖ V}
    (k : ∀ c, U.map (ρ c) ≤ U) (L w) : dm (U.map (ρ (T.cut (arc L w)))) = dm U * width L w := by
  have mul (a b) : U.map (ρ (a * b)) = (U.map (ρ b)).map (ρ a) := by rw [map_mul, ← Submodule.map_comp]; rfl
  have one : U.map (ρ 1) = U := by rw [map_one]; exact U.map_id
  have on (A B v) : ρ (T.cut A) (ρ (T.cut B) v) = ρ (T.cut (A ∩ B)) v := by simp [← T.cut_mul]
  refine (IsMean.arc_eq (μ := fun A => dm (U.map (ρ (T.cut A)))) ⟨fun _ => ENNReal.toReal_nonneg, fun {A B} h => ?_, fun t A => ?_⟩).trans
    (by rw [ShiftRepresentation.cut, Set.indicator_univ, map_one T.diag, one])
  · have zero : T.cut ∅ = 0 := by rw [ShiftRepresentation.cut, Set.indicator_empty', map_zero]
    have le {A B} (l : A ⊆ B) : U.map (ρ (T.cut A)) ≤ U.map (ρ (T.cut B)) := by rw [← Set.inter_eq_right.2 l, ← T.cut_mul, mul]; exact Submodule.map_mono (k _)
    have sup : U.map (ρ (T.cut (A ∪ B))) = U.map (ρ (T.cut A)) ⊔ U.map (ρ (T.cut B)) := le_antisymm (by
      rw [show T.cut (A ∪ B) = T.cut A + T.cut B from (congrArg T.diag (Set.indicator_union_of_disjoint h _)).trans (map_add T.diag ..), map_add]
      exact Submodule.map_add_le ..) (sup_le (le le_sup_left) (le le_sup_right))
    have inf : U.map (ρ (T.cut A)) ⊓ U.map (ρ (T.cut B)) = ⊥ := eq_bot_iff.2 fun v ⟨⟨a, _, x⟩, b, _, y⟩ => by simpa [on, h.inter_eq, zero, ← x] using congrArg (ρ (T.cut A)) (x.trans y.symm)
    rw [sup, ← sub_eq_iff_eq_add, ← Products.Rough.ex_of_le le_sup_right]
    exact congrArg ENNReal.toReal (by rw [Rk.sup_self, ← Rk.self_inf, inf])
  have fix : U.map (ρ (T.op t)) = U := (k _).antisymm (by nth_grw 2 [← k (T.op (-t))]; rw [← mul, ← T.op.map_add_eq_mul, add_neg_cancel, T.op.map_zero_eq_one, one])
  conv_lhs => rw [← fix, ← mul, ← T.op_cut, mul]
  exact Products.Rough.length_map_of_injective ((Module.End.isUnit_iff _).1 ((T.op.val_isUnit t).map ρ)).1 _

variable (T : PolarisedCircleProduct Y H H') {M N : Y.Mod H} {a : Deg H'}

abbrev lined : Y.Mod H ⥤ GrMod (X.line.self.all.deg H') (ModuleCat.{0} Y.line.Cᵐᵒᵖ) where
  obj M := (groundMap Y.line H').res (T.times M)
  map u := ⟨(T.map u).app, fun _ _ _ => (T.map u).comm ..⟩

instance : (lined T).Additive := {}

instance hasLengths_times [HasLengths M] : HasLengths (T.times M) := fun a =>
  ⟨(Rk_turn (U' := ⊤) (V' := ⊥) (fun _ => Iff.rfl) fun _ => Iff.rfl).trans_ne (T.finite_long (a := a) (Rk.ne_top _ _))⟩

instance hasLengths_lined [HasLengths M] : HasLengths ((lined T).obj M) := hasLengths_times T

theorem rank_lined [HasLengths M] [HasLengths N] (u : M ⟶ N) (t : tame M (T.mid a) = ⊤) :
    rank ((onSpaces ((lined T).map u)).app a) = width T.L (slopes a) * dm (u.app (T.mid a)).hom.range := by
  have comm c : onRow N (T.mid a) c ∘ₗ (u.app _).hom = (u.app _).hom ∘ₗ onRow M _ c := LinearMap.ext fun v => (Summit.Model.Over.map_mul_apply u v).symm
  let f := (u.app (T.mid a)).hom.restrict (p := T.row M a) (q := T.row N a) fun v m => ((T.map u).app a ⟨v, m⟩).2
  rw [mul_comm, ← dim_map_cut_arc T.toShiftRepresentation (onRow N _) fun c => by rw [← LinearMap.range_comp, comm]; exact LinearMap.range_comp_le_range .., ← LinearMap.range_comp, comm, LinearMap.range_comp]
  refine (Rate.Fast.rank_toSpaces ..).trans (congrArg ENNReal.toReal ((Sub.erank_eq _).trans ((Rk_turn (M := T.long N) (a := a) (U' := f.range) (V' := ⊥) (fun _ => Iff.rfl)
    fun _ => Iff.rfl).trans (.trans ?_ (congrArg (fun U => Rk (Submodule.map (u.app _).hom U) ⊥) (T.range_incl t))))))
  rw [← LinearMap.range_comp, show (u.app _).hom ∘ₗ T.incl M a = (T.row N a).subtype ∘ₗ f from rfl, LinearMap.range_comp, Rk.map_bot, Submodule.ker_subtype]

variable (Y H) in
def Tame (M : GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ)) : Prop := ∀ a b : Deg H, ∀ s ∈ Y.all.sec ↑(b - a), Y.fn s = 0 → M.act a b (Y.all.of (b - a) s) = 0

theorem isTame : IsTame (Tame Y H) where
  sub f _ h a b s m z := zero_of_comp_mono (f.app b) (by simp only [f.comm, h a b s m z, comp_zero])
  quot f _ h a b s m z := zero_of_epi_comp (f.app a) (by simp only [← f.comm, h a b s m z, zero_comp])
  sum {S M} h k a b s m z := by
    rw [← Category.comp_id ((S ⊞ M).act a b _), ← GrMod.id_app, ← biprod.total]
    change _ ≫ ((biprod.fst : S ⊞ M ⟶ S).app b ≫ _ + (biprod.snd : S ⊞ M ⟶ M).app b ≫ _) = 0
    simp only [Preadditive.comp_add, ← Category.assoc, GrMod.Hom.comm, h a b s m z, k a b s m z, comp_zero, zero_comp, add_zero]

theorem Tame.tame_obj_eq_top {M} (h : Tame Y H M) (a) : tame ((rowModuleFunctor _ _).obj M) a = ⊤ := eq_top_iff.2 fun v _ => mem_tame.2 fun b s m z =>
  congr($((congrArg ((isFinite _).ι ⋙ Transport.Frame.points _).map (h a b s m z)).trans (Functor.map_zero ..)) v)

theorem tame_spaces [HasLengths M] (h : ∀ a, tame M a = ⊤) : Tame Y H (Values.spaces M) := fun a b s m z => ObjectProperty.hom_ext _ <|
  (congrArg (toQuot _).map (ModuleCat.hom_ext (g := 0) (LinearMap.ext fun _ => mem_tame.1 ((h a).ge trivial) b s m z))).trans (Functor.map_zero ..)

def onLine : GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ) ⥤ GrMod (X.line.self.all.deg H') (Spaces Y.line.Cᵐᵒᵖ) :=
  ObjectProperty.lift _ (rowModuleFunctor _ _ ⋙ lined T) (fun M a => (hasLengths_lined T (M := (rowModuleFunctor _ _).obj M) a).1) ⋙ Rate.Fast.toSpaces

instance : (onLine T).Additive := ⟨fun {_ _ f g} => GrMod.hom_ext fun a => ObjectProperty.hom_ext _ ((rowModuleFunctor _ _ ⋙ lined T ⋙ GrMod.eval _ _ a ⋙ toQuot _).map_add (f := f) (g := g))⟩

set_option maxHeartbeats 1000000 in
theorem exists_true {𝒰 : Ultrafilter ι} {Y : ι → X.Over} {H H' : ι → _} (T : ∀ i, PolarisedCircleProduct (Y i) (H i) (H' i)) {h : ∀ i, Deg (H i)} {p : ∀ i, Deg (H' i)} (mid : ∀ i, (T i).mid (p i) = h i)
    (am : ∀ i, IsAmple ((Y i).all.rich (H i)) (h i)) {am' : ∀ i, IsAmple (X.line.self.all.rich (H' i)) (p i)} {N σ}
    (rank : IsRank 𝒰 (L := fun i => stage (rooted (Y i).line) (am' i) (kind _ _ ∅)) N σ) : ∃ τ, IsRank 𝒰 (L := fun i => own (am i) (kind _ _ ∅)) (3 * N) τ ∧
      ∀ (M : ∀ i, (Y i).Mod (H i)) [∀ i, HasLengths (M i)], (∀ i a, tame (M i) a = ⊤) → (∃ m, ∀ᶠ i in 𝒰, ∀ n ∈ Finset.Icc 1 N, Summit.Model.dim (M i) (n • h i) ≤ m) →
        τ (Values.spaces <| M ·) = σ fun i => Values.spaces ((lined (T i)).obj (M i)) := by
  obtain ⟨τ, k, same⟩ := (isRankOn_map (L := fun i => own (am i) (kind _ _ ∅)) rank (fun _ => rfl) (fun _ => isTame) (onLine <| T ·) (T · |>.mid.toAddMonoidHom)
    (w := fun i a => width (T i).L (slopes (H := H' i) a)) mid (fun _ _ => width_mem.2) fun i M S f t _ a =>
      (rank_lined (T i) ((rowModuleFunctor _ _).map f) (t.tame_obj_eq_top _)).trans (congrArg _ (length_range_rowModule_map ..))).exists_rank (fun _ => rfl) (fun _ => isTame) le_rfl
  refine ⟨τ, k, fun M _ t ⟨m, small⟩ => (same _ (fun i => tame_spaces (t i)) ⟨m, small.mono fun i k n l => ⟨(Rate.Fast.len_toSpaces ..).trans_le (k n l), nofun⟩⟩).trans (.symm ?_)⟩
  choose u null using fun i => Exact.exists_points (N := M i) (Iso.refl (Values.spaces (M i)))
  have size {i} {M : (Y i).Mod (H i)} [HasLengths M] {a} (t) : len ((Values.spaces ((lined (T i)).obj M)).obj a) = width (T i).L (slopes a) * Summit.Model.dim M ((T i).mid a) :=
    (rank_of_mono (𝟙 _)).symm.trans ((congrArg RamanujanBound.rank (ObjectProperty.hom_ext _ ((toQuot _).map_id _).symm)).trans
      ((rank_lined (T i) (𝟙 M) t).trans (congrArg (_ * dm ·) LinearMap.range_id)))
  have eq i a : len (((onLine (T i)).obj (Values.spaces (M i))).obj a) = width (T i).L (slopes a) * Summit.Model.dim (M i) ((T i).mid a) :=
    (size ((tame_spaces (t i)).tame_obj_eq_top _)).trans (congrArg _ ((Products.Rough.length_top_rowModule ..).trans (Rate.Fast.len_toSpaces ..)))
  replace small : ∀ᶠ i in 𝒰, ∀ n ∈ Finset.Icc 1 N, width (T i).L (slopes (n • p i)) * Summit.Model.dim (M i) ((T i).mid (n • p i)) ≤ m := small.mono fun i k n l => by
    rw [map_nsmul (T i).mid, mid]; exact (mul_le_of_le_one_left ENNReal.toReal_nonneg width_mem.2).trans (k n l)
  refine rank_congr rank (M' := fun i => (onLine (T i)).obj (Values.spaces (M i))) (fun i => onSpaces ((lined (T i)).map (u i)))
    ⟨m, small.mono fun i k n l => ⟨(size (t i _)).trans_le (k n l), nofun⟩⟩ ⟨m, small.mono fun i k n l => ⟨(eq i _).trans_le (k n l), nofun⟩⟩ (.of_forall fun i n _ => ?_)
  have full a : dm ((u i).app a).hom.range = Summit.Model.dim (M i) a := congrArg ENNReal.toReal (by
    simpa only [show Rk ((u i).app a).hom.ker ⊥ = 0 from (add_eq_zero.1 (null i a)).1, add_zero] using! Rk.range_add_ker ((u i).app a).hom)
  rw [isoError_eq, eq, size (t i _), rank_lined _ _ (t i _), full]; linarith

end

end FormsAsCovers.Summit.Prime.StrongRankDescent
