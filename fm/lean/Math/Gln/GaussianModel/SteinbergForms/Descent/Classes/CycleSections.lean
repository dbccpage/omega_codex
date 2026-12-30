import Gln.GaussianModel.SteinbergForms.Descent.Classes.CountableDependence
import Gln.GaussianModel.SteinbergForms.Cycles.TermBundle

noncomputable section
namespace SteinbergForms.Cyc
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology SteinbergForms.Cycle

variable {Ω K K' : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} [Tensor K] [Tensor K']
  (j : PartialFieldEmb F.const K) {j' : PartialFieldEmb F.const K'} {U V : Set Site} {M : Frame Ω G P} {α : Cell G} {v w : ℝ} {g : G}

def Agrees (σ : SitedFieldEmbedding K K') (j' : PartialFieldEmb F.const K') : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : Ω.Sub ι⦄, F.const A → σ (j A) = j' A

theorem agrees (σ : SitedFieldEmbedding K K') : Agrees j σ (σ.compPartialFieldEmb j) := fun _ _ _ _ => rfl

theorem agrees_of_eq {N : Lin} [Tensor N] {i : SitedFieldEmbedding K K'} {σ : SitedFieldEmbedding K' N} {i'} (h : σ.comp i = i') : Agrees (i.compPartialFieldEmb j) σ (i'.compPartialFieldEmb j) :=
  h ▸ agrees _ σ

variable (F K) in
@[ext] structure Term extends Cyc K F where
  source : K.Sub Unit

@[simps] def at' (y : Cyc K F) (X : K'.Sub Unit) : Cyc K' F := { y with rel := X }

def term (y : Cyc K F) : Term K F := ⟨y.at' (j y.frame.space ⊓ y.rel), ⊤⟩

structure Valid (y : Cyc K F) (U : Set Site) : Prop where
  fits : S.Fits y.frame y.cell
  sites : y.frame.sites ⊆ U
  on : On U y.rel

variable (F) in
structure Root (M : Frame Ω G P) (α : Cell G) (U : Set Site) : Prop where
  mem : M ∈ F.frames
  fits : S.Fits M α
  off : Disjoint U M.sites

theorem Root.translate (h : Root F M α U) (g) : Root F (M.translate g) α U := ⟨F.translate_mem h.mem g, ⟨S.translate_mem h.fits.mem g, h.fits.2, h.fits.3⟩, h.off⟩

namespace Term
variable (Y Z : Term K F) (M α g)

def top : K.Sub Unit := Y.source ⊓ j Y.frame.space
def null : K.Sub Unit := Y.rel ⊓ j M.space ⊔ Y.top j ⊓ j (M.D Y.frame Y.cell)
def pairing : ℝ := exc (Y.top j ⊓ j M.space ⊓ Z.top j) (Y.null j M ⊓ Z.top j ⊔ Z.null j (M.translate g⁻¹) ⊓ Y.top j)

def map {Q : Class K} (σ : PartialRankEmbedding Q K') : Term K' F := ⟨Y.at' (σ Y.rel), σ Y.source⟩
def free : Term K F := ⟨Y.at' ⊥, Y.source⟩
variable {M}
def hang (m : M ∈ F.frames) : Term K F := ⟨⟨M, α, Y.null j M, m⟩, Y.top j⟩
def next (m : M ∈ F.frames) : Term K F := ⟨⟨M, α, Y.rel ⊓ j (M.D Y.frame Y.cell), m⟩, Y.rel⟩

protected structure Valid (U : Set Site) : Prop extends Y.toCyc.Valid U where
  source : On (U \ Y.frame.sites) Y.source
  le : Y.rel ≤ Y.top j

end Term

variable {j} {y z : Cyc K F} {Y Z : Term K F}

theorem on_space (m : M ∈ F.frames) : On M.sites (j M.space) := j.on (F.const_space m) M.on_space

namespace Valid
variable (h : y.Valid U)
include h

theorem const_D (r : Root F M y.cell U) : F.const (M.D y.frame y.cell) := F.const_D r.mem y.mem (r.off.mono_left h.sites).symm r.fits h.fits

theorem on_D : On (U ∪ M.sites) (M.D y.frame y.cell) := On.mono (Frame.on_D ..) (by have := h.sites; sites)

theorem D_le (r : Root F M y.cell U) : j (M.D y.frame y.cell) ≤ j M.space ⊓ j y.frame.space :=
  j.map_inf (F.const_space r.mem) (F.const_space y.mem) ▸ j.mono (h.const_D r) (F.const.inf (F.const_space r.mem) (F.const_space y.mem)) inf_le_left

theorem term : (y.term j).Valid j U := ⟨⟨h.fits, h.sites, Class.inf _ (On.mono (on_space y.mem) h.sites) h.on⟩, Class.top _, le_inf le_top inf_le_left⟩

theorem at' {X : K'.Sub Unit} (o : On U X) : (y.at' X).Valid U := ⟨h.fits, h.sites, o⟩

theorem map (σ : SitedFieldEmbedding K K') : (y.map σ).Valid U := h.at' (σ.on h.on)

theorem mono (l : U ⊆ V) : y.Valid V := ⟨h.fits, h.sites.trans l, On.mono h.on l⟩

end Valid

variable (j j') in
structure Local (U : Set Site) extends PartialRankEmbedding (On U : Class K) K' where
  comm {A : Ω.Sub Unit} : F.const A → On U A → toFun (j A) = j' A
  on_map {W : Set Site} {X : K.Sub Unit} : On U X → On W X → On (Uᶜ ∪ W) (toFun X)

def Agrees.local {σ} (h : Agrees j σ j') (U) : Local j j' U := ⟨σ.toPartialRankEmbedding _, fun c _ => h c, fun _ o => On.inr (σ.on o)⟩

theorem Local.space (σ : Local j j' V) (m : M ∈ F.frames) (l : M.sites ⊆ V) : On V (j M.space) ∧ σ.toPartialRankEmbedding (j M.space) = j' M.space :=
  ⟨On.mono (on_space m) l, σ.comm (F.const_space m) (On.mono M.on_space l)⟩

theorem Valid.term_map (h : y.Valid V) (σ : Local j j' V) : (y.term j).map σ.toPartialRankEmbedding = (y.at' (σ.toPartialRankEmbedding y.rel)).term j' := by
  have s := σ.space y.mem h.sites
  simp [Term.map, Cyc.term, Cyc.at', σ.map_inf s.1 h.on, s.2]

namespace Term.Valid
variable (h : Y.Valid j U)
include h

theorem on_top : On U (Y.top j) := Class.inf _ (On.mono h.source Set.sdiff_subset) (On.mono (on_space Y.mem) h.sites)

theorem on_null (r : Root F M Y.cell U) : On (U ∪ M.sites) (Y.null j M) :=
  Class.sup _ (Class.inf _ (On.inl h.on) (On.inr (on_space r.mem))) (Class.inf _ (On.inl h.on_top) (j.on (h.const_D r) h.on_D))

theorem null_le (r : Root F M Y.cell U) : Y.null j M ≤ Y.top j ⊓ j M.space :=
  sup_le (inf_le_inf_right _ h.le) (inf_le_inf_left _ ((h.D_le r).trans inf_le_left))

theorem free : Y.free.Valid j U := ⟨h.at' (Class.bot _), h.source, bot_le⟩

theorem hang (r : Root F M Y.cell U) (f : S.Fits M α) : (Y.hang j α r.mem).Valid j (U ∪ M.sites) :=
  ⟨⟨f, Set.subset_union_right, h.on_null r⟩, On.mono h.on_top (Set.subset_sdiff.2 ⟨Set.subset_union_left, r.off⟩), h.null_le r⟩

theorem next (r : Root F M Y.cell U) (f : S.Fits M α) : (Y.next j α r.mem).Valid j (U ∪ M.sites) :=
  ⟨⟨f, Set.subset_union_right, Class.inf _ (On.inl h.on) (j.on (h.const_D r) h.on_D)⟩, On.mono h.on (Set.subset_sdiff.2 ⟨Set.subset_union_left, r.off⟩),
    inf_le_inf_left _ ((h.D_le r).trans inf_le_left)⟩

theorem top_map (σ : Local j j' V) (l : U ⊆ V) : (Y.map σ.toPartialRankEmbedding).top j' = σ.toPartialRankEmbedding (Y.top j) := by
  have s := σ.space Y.mem (h.sites.trans l)
  rw [top, top, σ.map_inf (On.mono h.source (Set.sdiff_subset.trans l)) s.1, s.2]; rfl

theorem null_map (σ : Local j j' V) (r : Root F M Y.cell U) (l : U ∪ M.sites ⊆ V) : (Y.map σ.toPartialRankEmbedding).null j' M = σ.toPartialRankEmbedding (Y.null j M) := by
  obtain ⟨u, m⟩ := Set.union_subset_iff.1 l
  have s := σ.space r.mem m; have o := On.mono h.on u; have t := On.mono h.on_top u; have d := On.mono (h.on_D (M := M)) l; have e := j.on (h.const_D r) d
  rw [null, null, σ.map_sup (Class.inf _ o s.1) (Class.inf _ t e), σ.map_inf o s.1, σ.map_inf t e, s.2, σ.comm (h.const_D r) d, h.top_map σ u]; rfl

theorem hang_map (σ : Local j j' V) (r : Root F M Y.cell U) (l : U ∪ M.sites ⊆ V) : (Y.map σ.toPartialRankEmbedding).hang j' α r.mem = (Y.hang j α r.mem).map σ.toPartialRankEmbedding := by
  rw [Term.hang, h.null_map σ r l, h.top_map σ (Set.subset_union_left.trans l)]; rfl

theorem pairing_eq (k : Z.Valid j V) (d : Disjoint U V) (r : Root F M Y.cell U) (s : Root F M Z.cell V) : Y.pairing j M g Z =
    rk (Y.top j) * rk M.space * rk (Z.top j) - rk (Y.null j M) * rk (Z.top j) - rk (Z.null j (M.translate g⁻¹)) * rk (Y.top j) +
      rk (Y.null j M ⊓ Z.null j (M.translate g⁻¹)) := by
  have a := h.null_le r; have b : Z.null j (M.translate g⁻¹) ≤ _ ⊓ j M.space := k.null_le (s.translate g⁻¹)
  have mul {U V} {A B : K.Sub Unit} (a : On U A) (b : On V B) (d : Disjoint U V) := (On.indep_compl a (On.mono b d.subset_compl_left)).rk_inf
  have e := rk_sup_add_inf (Y.null j M ⊓ Z.top j) (Z.null j (M.translate g⁻¹) ⊓ Y.top j)
  rw [inf_inf_inf_comm, inf_eq_left.2 (le_inf (inf_le_right.trans (b.trans inf_le_left)) (inf_le_left.trans (a.trans inf_le_left))),
    mul (h.on_null r) k.on_top (d.union_left s.off.symm), mul (k.on_null (s.translate g⁻¹)) h.on_top (d.symm.union_left r.off.symm)] at e
  rw [pairing, excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (sup_le (inf_le_inf_right _ a) ((inf_le_inf_right _ b).trans_eq (by ac_rfl))), 
    mul (Class.inf _ (On.inl h.on_top) (On.inr (on_space r.mem))) k.on_top (d.union_left s.off.symm), mul h.on_top (on_space r.mem) r.off, j.rk_eq (F.const_space r.mem)]
  linarith

theorem pairing_map {W} (k : Z.Valid j V) (σ : Local j j' W) (r : Root F M Y.cell U) (s : Root F M Z.cell V) (l : U ∪ M.sites ⊆ W) (l' : V ∪ M.sites ⊆ W) :
    (Y.map σ.toPartialRankEmbedding).pairing j' M g (Z.map σ.toPartialRankEmbedding) = Y.pairing j M g Z := by
  obtain ⟨u, m⟩ := Set.union_subset_iff.1 l; have v := Set.subset_union_left.trans l'
  have a := On.mono h.on_top u; have b := On.mono k.on_top v; have c := On.mono (h.on_null r) l; have d := On.mono (k.on_null (s.translate g⁻¹)) l'
  obtain ⟨o, e⟩ := σ.space r.mem m
  rw [pairing, h.top_map σ u, k.top_map σ v, h.null_map σ r l, k.null_map σ (s.translate _) l', ← e, ← σ.map_inf a o, ← σ.map_inf (Class.inf _ a o) b,
    ← σ.map_inf c b, ← σ.map_inf d a, ← σ.map_sup (Class.inf _ c b) (Class.inf _ d a), σ.exc_apply_apply (by in_class) (by in_class)]; rfl

theorem map (σ : Local j j' V) (l : U ⊆ V) : (Y.map σ.toPartialRankEmbedding).Valid j' (Vᶜ ∪ U) :=
  have s : On V Y.source := On.mono h.source (Set.sdiff_subset.trans l)
  ⟨⟨h.fits, h.sites.trans Set.subset_union_right, σ.on_map (On.mono h.on l) h.on⟩,
    On.mono (σ.on_map s h.source) (show Vᶜ ∪ U \ Y.frame.sites ⊆ (Vᶜ ∪ U) \ Y.frame.sites by have := h.sites; grind), h.top_map σ l ▸ σ.mono (On.mono h.on l) (On.mono h.on_top l) h.le⟩

theorem exists_offset {Z : Term K' F} (k : Z.Valid j' V) (d : Disjoint U V) (r : Root F M Y.cell U) (s : Root F M Z.cell V) (g) :
    ∃ a, ∀ {N : Lin} [Tensor N] {b : PartialFieldEmb F.const N} {W} (σ : Local j b W) {ρ}, Agrees j' ρ b → U ∪ V ∪ M.sites ⊆ W →
      (Y.map σ.toPartialRankEmbedding).pairing b M g (Z.map (ρ.toPartialRankEmbedding ⊤)) = a + rk (σ.toPartialRankEmbedding (Y.null j M) ⊓ ρ (Z.null j' (M.translate g⁻¹))) := by
  refine ⟨rk (Y.top j) * rk M.space * rk (Z.top j') - rk (Y.null j M) * rk (Z.top j') - rk (Z.null j' (M.translate g⁻¹)) * rk (Y.top j), fun {N _ b W} σ ρ a l => ?_⟩
  have u : U ⊆ W := by sites
  have m : U ∪ M.sites ⊆ W := by sites
  have z := k.map (a.local .univ) (by simp); rw [Set.compl_univ, Set.empty_union] at z
  refine ((h.map σ u).pairing_eq z (by sites) ⟨r.mem, r.fits, by have := r.off; sites⟩ s).trans ?_
  rw [h.top_map σ u, h.null_map σ r m, k.top_map _ (by simp), k.null_map _ (s.translate _) (by simp), σ.rk_eq (On.mono h.on_top u), σ.rk_eq (On.mono (h.on_null r) m)]
  simp [Agrees.local]

theorem abs_pairing_sub (r : Root F M Y.cell U) (g g' : G) : |Z.pairing j M g Y - Z.pairing j M g' Y| ≤
    dist ((M.translate g⁻¹).D Y.frame Y.cell) ((M.translate g'⁻¹).D Y.frame Y.cell) := by
  rw [pairing, pairing, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, sub_sub_sub_cancel_left, abs_sub_comm]; unfold null
  grw [abs_rk_sub_le, dist_inf_inf, dist_sup_sup, dist_inf_inf (_ ⊔ Y.top j ⊓ _), dist_sup_sup (Y.rel ⊓ _), dist_inf_inf (Y.top j),
    j.dist_eq (h.const_D (r.translate _)) (h.const_D (r.translate _))]
  simp

end Term.Valid
end Cyc

namespace Variety.Ground.Over
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Cyc

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} [Tensor K] [Complete K]
  {j : PartialFieldEmb F.const K} {U V : Set Site} {M : Frame Ω G P} {α : Cell G} (R : F.Over j) {y : Cyc K F} {Y Z : Cyc.Term K F}

@[simps] def tuple (M : Frame Ω G P) : Tuple R.N G R.Q Unit := ⟨fun _ => R.hom.frame M, fun _ _ n => (n rfl).elim⟩

def term (Y : Cyc.Term K F) : Cycle.Term R.N G R.Q Unit Unit := ⟨⟨R.tuple Y.frame, fun _ => Y.cell⟩, R.emb Y.source, R.emb Y.rel⟩

theorem tuple_space (m : M ∈ F.frames) : (R.tuple M).space = R.emb (j M.space) := by simp [Tuple.space, ← R.hom.map_space m, R.comm (F.const_space m)]
theorem tuple_sites (m : M ∈ F.frames) : (R.tuple M).sites = M.sites := by simp [Tuple.sites, R.hom.sites_eq m, Set.iUnion_const]
theorem tuple_unit (m : M ∈ F.frames) : (R.tuple M).unit = M.unit := by simpa [Tuple.unit] using R.hom.unit_eq m

theorem pow_unit {N : Lin} (X : N.Sub Unit) : X.pow Unit = X := by ext x; simpa using ⟨fun h => h (), fun h _ => h⟩

theorem sheaf_term : (R.sheaf y).term = R.term (y.term j) := by
  simp only [term, Cyc.term, at'_rel, Hom.map_inf, ← R.tuple_space y.mem]; congr 1; simp [Sheaf.term]; exact ⟨⟨rfl, rfl⟩, rfl⟩

theorem liesOn (h : y.Valid U) : (R.sheaf y).LiesOn U := ⟨fun _ => (R.hom.sites_eq y.mem).trans_subset h.sites, R.emb.on h.on⟩

theorem term_top : (R.term Y).top = R.emb (Y.top j) := by simp [Cycle.Term.top, term, Cyc.Term.top, R.tuple_space Y.mem, pow_unit]

variable (h : Y.Valid j U) (r : Root F M Y.cell U)
include h r

theorem relations_term_eq_emb_diagonal (g : G) : (R.term Y).edgeDiagonal (R.tuple M) id (fun _ => g) = R.emb (j ((M.translate g⁻¹).D Y.frame Y.cell)) := by
  have t := r.translate g⁻¹
  have e := R.hom.map_D t.mem Y.mem (t.off.mono_left h.sites).symm t.fits h.fits
  simp only [R.comm (h.const_D t), R.hom.frame_translate r.mem, Scaling.one_aut, Scaling.one_app] at e
  simpa [Cycle.Stop.edgeDiagonal, term, ← e, R.tuple_space Y.mem, R.tuple_space r.mem, and_comm] using h.D_le (j := j) t

theorem term_null (g : G) : (R.term Y).null (R.tuple M) id (fun _ => g) = R.emb (Y.null j (M.translate g⁻¹)) := by
  simp [Cycle.Term.null, R.relations_term_eq_emb_diagonal h r, term_top, pow_unit, R.tuple_space r.mem, Cyc.Term.null]; rfl

theorem term_hang : (R.term Y).hang ⟨R.tuple M, fun _ => α⟩ = R.term (Y.hang j α r.mem) := by
  rw [Cycle.Term.hang, term_top]; erw [R.term_null h r 1]; simp only [inv_one, Frame.translate_one]; rfl

theorem term_next : (R.term Y).next ⟨R.tuple M, fun _ => α⟩ = R.term (Y.next j α r.mem) := by
  rw [Cycle.Term.next]; erw [R.relations_term_eq_emb_diagonal h r 1]; simp [pow_unit, term, Cyc.Term.next]

theorem term_pairing (k : Z.Valid j V) (s : Root F M Z.cell V) (g : G) :
    (R.term Y).pairing (R.term Z) (R.tuple M) id 1 id (fun _ => g) = Y.pairing j M g Z / M.unit := by
  rw [Cycle.Term.pairing, R.term_null k s]; erw [R.term_null h r 1]
  simp only [term_top, R.tuple_space r.mem, R.tuple_unit r.mem, inv_one, Frame.translate_one, ← Hom.map_inf, ← Hom.map_sup, Emb.excess_hom_eq]; rfl

end Variety.Ground.Over
end SteinbergForms
