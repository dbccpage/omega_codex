import Gln.GaussianModel.SteinbergForms.Variety.RationalFrames.Restriction
import Gln.GaussianModel.SteinbergForms.Variety.Extension.Flat
import Gln.GaussianModel.SteinbergForms.Variety.Extension.Embeddings
import Gln.GaussianModel.SteinbergForms.Variety.Copies
import Gln.GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.Complements
noncomputable section
namespace SteinbergForms.Variety
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P}

theorem exists_map (S : Variety Ω G P) (j : SitedFieldEmbedding Ω Ω') : ∃ (S' : Variety Ω' G P) (e : S.Ext S'), e.emb = j ∧ (∀ x, e.pt x = x) ∧
    e.frame = (·.map j) ∧ S'.frames = e.frame '' S.frames ∧ S'.generic = S.generic :=
  have ⟨S', e, a, b, c, d⟩ := S.exists_map' j
  ⟨S', e, a, b, c, d, by rw [← e.comap_generic, funext b, comap_id']⟩

namespace Ground
variable {F : S.Ground}

theorem Independent.exists_flat {z} (h : F.Independent z) : ∃ N, FlatOver F.const N ∧ ∀ n, F.adjoin (z n) ≤ N := by
  let N (n : ℕ) : SubField Ω := n.rec F.const fun n N => N.adjoin (F.kernels (z n))
  have mono : Monotone N := monotone_nat_of_le_succ fun _ => SubField.le_adjoin _ _
  have gen (n r) : (F.enlarge (N n) (mono n.zero_le) r).Generic (z n) := by
    obtain ⟨F', l, g, o⟩ := h n
    have (m) (a : m ≤ n) : N m ≤ F'.const := by
      induction m with
      | zero => exact l.const
      | succ m ih => exact SubField.adjoin_le.2 ⟨ih (Nat.le_of_lt a), fun p => o m a _ (l.frames p.1.2) _⟩
    exact g.anti ⟨this n le_rfl, l.frames⟩
  have this (n) : (N n).Rich ∧ FlatOver F.const (N n) :=
    n.rec ⟨F.rich, .refl _⟩ fun n h => ⟨Var.rich_field ⟨_, _, gen n h.1⟩, h.2.trans (Var.flatOver ⟨_, _, gen n h.1⟩)⟩
  exact ⟨_, .iSup mono (this · |>.2), fun n => le_iSup_of_le (n + 1) (SubField.adjoin_mono (mono n.zero_le))⟩

variable [IsRich Ω] [IsRich Ω'] (F) (j : PartialFieldEmb F.const Ω')

theorem exists_hom_ground : ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (P' : Type) (_ : MulAction G P') (S' : Variety N G P')
    (i : SitedFieldEmbedding Ω' N) (f : F.Hom S'.ground), S'.bound = S.bound ∧ S'.nhd = S.nhd ∧ S'.frames = f.frame '' F.frames ∧ f.emb = i.compPartialFieldEmb j := by
  obtain ⟨Ω₁, _, _, _, P₁, _, S₁, e, z, -, h⟩ := S.exists_independent
  have k := h.anti (e.ground_mono F.le_ground)
  obtain ⟨L, ⟨l, flat⟩, gen⟩ := k.exists_flat
  let Q : SubMulAction G P₁ := ⟨{x | (e.ground F).Generic x ∧ (e.ground F).adjoin x ≤ L}, fun g _ h => ⟨h.1.smul g, (adjoin_smul ..).trans_le h.2⟩⟩
  have q (n) : z n ∈ Q := have ⟨_, l, g, _⟩ := k n; ⟨g.anti l, gen n⟩
  replace q : ∃ᶠ x in S₁.generic, x ∈ Q := k.frequently.mono (Set.forall_mem_range.2 q)
  obtain ⟨S₀, b, n, fr⟩ := (e.ground F).exists_restrict q
  rw [Ext.ground_frames, Set.image_image] at fr
  have (T) (m : T ∈ F.frames) := ((e.frame T).restrict Q).exists_descent (l ((e.ground F).const_space ⟨T, m, rfl⟩))
    fun x ψ => x.2.2 ((e.ground F).adjoin_K ⟨T, m, rfl⟩ x ψ)
  have _ := (F.exists_frame Width.pos_one).elim fun T m => (this T m.1).nonempty
  choose! U u using this
  obtain ⟨N, _, _, r, i, τ, comm⟩ : ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (i : SitedFieldEmbedding Ω' N) (τ : SitedFieldEmbedding L.lin N),
      ∀ {X : Ω.Sub Unit} {Y}, F.const X → L.incl Y = e.emb X → i (j X) = τ Y := by
    have m ⦃ι : Type⦄ [Finite ι] (X : (e.ground F).const.lin.Sub ι) := SubField.incl_mem _ X
    let a := e.emb.invOn.after (e.ground F).const.incl fun _ _ X => (m X).imp fun _ h => ⟨trivial, h.2⟩
    have inv {ι : Type} [Finite ι] {X} {Y : Ω.Sub ι} (r : e.emb Y = (e.ground F).const.incl X) : a X = Y := by rw [← e.emb.invOn_apply (X := Y), r]; rfl
    obtain ⟨E, τ, comm, flat⟩ := flat.amalgam (j.after a fun _ _ X => by obtain ⟨Y, y, r⟩ := m X; rwa [inv r])
    obtain ⟨E', -, r⟩ := Nullstellensatz.Correction.exists_flatExt_topHasPackingsAndExchange IsRich.out (flat IsRich.out)
    refine ⟨E'.Ω, _, inferInstance, ⟨r⟩, E'.j.comp E.j, E'.j.comp τ, fun {X Y} x y => ?_⟩
    obtain ⟨Z, z⟩ := (e.ground F).const.exists_incl ⟨X, x, rfl⟩
    obtain rfl : SubField.inclusion l Z = Y := L.incl.eq_iff.1 (by rw [SubField.incl_inclusion, z, y])
    rw [← inv z.symm]; exact congr(E'.j ($comm Z)).symm
  obtain ⟨S', b', n', fr'⟩ := S₀.exists_transfer L.incl τ (s := U '' F.frames) (by rw [fr, Set.image_image]; exact (Set.image_congr u).symm)
  rw [Set.image_image] at fr'
  refine ⟨N, _, _, r, Q, _, S', i, {
    emb := i.compPartialFieldEmb j
    frame T := (U T).map τ
    const _ := trivial
    mem m := fr'.ge ⟨_, m, rfl⟩
    width_eq m := congr($(u _ m).width).trans ((e.toHom F).width_eq m)
    sites_eq m := congr($(u _ m).sites).trans ((e.toHom F).sites_eq m)
    frame_translate {T} m g := congrArg (·.map τ) <| Frame.map_injective L.incl (a₂ := (U T).translate g) <| by
      simp only [Frame.map_translate, u _ m, u _ (F.translate_mem m g), e.frame_translate (F.subset m)]; rfl
    frame_move {T} m g := .trans (congrArg (·.map τ) <| Frame.map_injective L.incl (a₂ := (U T).move g) <| by
      simp only [Frame.map_move, u _ m, u _ (F.move_mem m g), e.frame_move (F.subset m)]; rfl) (Frame.map_move ..)
    map_space m := comm (F.const_space m) (congr($(u _ m).space).trans (e.space_eq (F.subset m)))
    map_D {T T' ψ} m m' d f f' := ?_ }, (b'.trans b).trans e.bound_eq, (n'.trans n).trans e.nhd_eq, fr', rfl⟩
  rw [Frame.D_map, Scaling.one_app]
  refine comm (F.const_D m m' d f f') ?_
  rw [← Frame.D_map, u _ m, u _ m', D_restrict q (e.fits f) (e.fits f') ((e.disjoint f.mem f'.mem).2 d), e.D_eq f.mem f'.mem d]

theorem exists_baseChange : ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (P' : Type)
    (_ : MulAction G P') (S' : Variety N G P') (i : SitedFieldEmbedding Ω' N) (v : S'.Var) (f : F.Hom v.toGround), S'.bound = S.bound ∧ S'.nhd = S.nhd ∧
      v.const = i.range ∧ v.frames = S'.frames ∧ S'.frames = f.frame '' F.frames ∧
        ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, F.const X → f.emb X = i (j X) := by
  obtain ⟨_, _, _, _, _, _, S₁, i, f, b, n, fr, emb⟩ := F.exists_hom_ground j
  obtain ⟨N, _, _, r, _, _, S', e, v, vc, vf, fr'⟩ := S₁.exists_var
  let g := (e.toHom _).comp f b.le (one_mul _).symm
  have eq {ι : Type} [Finite ι] (X : Ω.Sub ι) : g.emb X = e.emb.comp i (j X) := congr(e.emb ($emb X))
  have fr : S'.frames = g.frame '' F.frames := by rw [fr', fr, Set.image_image]; rfl
  have l : g.emb.range ≤ (e.emb.comp i).range := g.emb.range_le.2 fun _ _ X _ => ⟨_, trivial, (eq X).symm⟩
  let F' := (g.image (e.bound_eq.trans b).ge).enlarge _ l (SitedFieldEmbedding.rich_range _)
  exact ⟨N, _, _, r, _, _, S', e.emb.comp i, ⟨F', _, v.generic.anti ⟨(SitedFieldEmbedding.range_le _).2 fun _ _ _ => vc.ge (e.emb.range_self _), (vf.trans fr).ge⟩⟩,
    g.codRestrict F' l le_rfl, e.bound_eq.trans b, e.nhd_eq.trans n, rfl, fr.symm, fr, fun _ => eq _⟩

end Ground
end SteinbergForms.Variety
