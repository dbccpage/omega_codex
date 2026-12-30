import Gln.GaussianModel.SteinbergRankThree.Surface.Extension
import Gln.GaussianModel.SteinbergRankThree.Surface.RationalFrames.Descent
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety.Defs

noncomputable section

namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω Ω' Ω'' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [Tensor Ω''] [Complete Ω''] {G : HaarGroup} {P P' P'' : Type}
  [MulAction G P] [MulAction G P'] [MulAction G P''] {S : Surface Ω G P} {S' : Surface Ω' G P'} {S'' : Surface Ω'' G P''}
  {F : S.Ground} {F' : S'.Ground} {F'' : S''.Ground}

structure Ground.Hom.IsChange (f : F.Hom F') : Prop where
  bound_eq : S'.bound = S.bound
  nhd_eq : S'.nhd = S.nhd
  frames_eq : F'.frames = f.frame '' F.frames
  pointed : F.Pointed → F'.Pointed

theorem Ground.Hom.IsChange.trans {f : F.Hom F'} {g : F'.Hom F''} (a : f.IsChange) (b : g.IsChange) :
    (g.comp f a.bound_eq.le (one_mul _).symm).IsChange :=
  ⟨b.bound_eq.trans a.bound_eq, b.nhd_eq.trans a.nhd_eq, by rw [b.frames_eq, a.frames_eq, Set.image_image]; rfl, b.pointed ∘ a.pointed⟩

theorem Ext.isChange (e : S.Ext S') (F : S.Ground) : (e.toHom F).IsChange :=
  ⟨e.bound_eq, e.nhd_eq, rfl, fun h => ⟨e.tendsto_generic.frequently (h.out.mono fun _ => e.rational_iff.2)⟩⟩

theorem Under.isChange [IsRich Ω] {Q : SubMulAction G P} {j : SitedFieldEmbedding Ω' Ω} {S₀ : Surface Ω' G Q} (h : Under j S₀ F) {f : F.Hom h.ground}
    (d : ∀ T ∈ F.frames, Frame.Under j T (f.frame T)) (q : ∀ x, F.Rational x → x ∈ Q) : f.IsChange where
  bound_eq := h.bound_eq
  nhd_eq := h.nhd_eq
  frames_eq := subset_antisymm (fun _ n => have ⟨T, m, u⟩ := h.up n; ⟨T, m, (d T m).unique u⟩) (Set.image_subset_iff.2 fun _ => f.mem)
  pointed p := ⟨h.frequently <| p.out.mono fun x r => ⟨⟨x, q x r⟩, rfl, fun _ n ψ =>
    have ⟨T, m, u⟩ := h.up n; SubField.preimage_apply.2 (u.K _ ψ ▸ r T m ψ)⟩⟩

theorem exists_flat_amalgam [IsRich Ω'] {k : SubField Ω} {L : SubField Ω''} (e : SitedFieldEmbedding Ω Ω'') (l : k.image e ≤ L)
    (flat : Nullstellensatz.FlatExt (SubField.inclusion l)) (j : PartialFieldEmb k Ω') : ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N)
      (i : SitedFieldEmbedding Ω' N) (τ : SitedFieldEmbedding L.lin N), ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι} {Y}, k X → L.incl Y = e X → i (j X) = τ Y := by
  have m ⦃ι : Type⦄ [Finite ι] (X : (k.image e).lin.Sub ι) := SubField.incl_mem _ X
  let a := e.invOn.after (k.image e).incl fun _ _ X => (m X).imp fun _ h => ⟨trivial, h.2⟩
  have inv {ι : Type} [Finite ι] {X} {Y : Ω.Sub ι} (r : e Y = (k.image e).incl X) : a X = Y := by rw [← e.invOn_apply (X := Y), r]; rfl
  obtain ⟨E, τ, comm, flat⟩ := flat.amalgam (j.after a fun _ _ X => by obtain ⟨Y, y, r⟩ := m X; rwa [inv r])
  obtain ⟨E', -, r⟩ := Nullstellensatz.Correction.exists_flatExt_topHasPackingsAndExchange IsRich.out (flat IsRich.out)
  refine ⟨E'.Ω, _, inferInstance, ⟨r⟩, E'.j.comp E.j, E'.j.comp τ, fun {_ _ X Y} x y => ?_⟩
  obtain ⟨Z, z⟩ := (k.image e).exists_incl ⟨X, x, rfl⟩
  obtain rfl : SubField.inclusion l Z = Y := L.incl.eq_iff.1 (by rw [SubField.incl_inclusion, z, y])
  rw [← inv z.symm]; exact congr(E'.j ($comm Z)).symm

namespace Ground

variable (F) (c : F.Connected) [IsRich Ω] [IsRich Ω']
include c

theorem exists_isChange_frames_eq : ∃ (S₀ : Surface Ω G P) (F₀ : S₀.Ground) (f : F.Hom F₀), f.IsChange ∧ F₀.frames = S₀.frames ∧ F₀.const = F.const ∧
    f.emb = .refl _ := by
  let R : Frames Ω G P := ⟨F.frames, S.bound, S.nhd⟩
  have fits {T ψ} (f : R.Fits T ψ) : S.Fits T ψ := ⟨F.subset f.mem, f.small, f.wide⟩
  have star {ι} [Fintype ι] {T L} {α : ι → Profile G} (s : R.IsStar T L α) : S.IsStar T L α :=
    ⟨F.subset s.mem, s.wide, fun i => fits (s.fits i), s.root, s.leaves⟩
  let S₀ : Surface Ω G P := {
    toFrames := R, one_le_bound := S.one_le_bound, nhd_mem := S.nhd_mem, compact_nhd := S.compact_nhd
    exists_frame := F.exists_frame, translate_mem := F.translate_mem, move_mem := F.move_mem, connected := c
    exc_K f := S.exc_K (fits f)
    le_layer f g := S.le_layer (fits f) (fits g)
    mul_le_of_cover s f g := S.mul_le_of_cover s (fits f) (fits g)
    grids s := have ⟨δ, p, w, h⟩ := S.grids s; ⟨δ, p, w, fun t q T m => h t q T (F.subset m)⟩
    star_le s := S.star_le (star s)
    lists w₀ w α ε p := have ⟨n, β, a, b, h⟩ := S.lists w₀ w α ε p; ⟨n, β, a, b, fun t q T L s => h t q T L (star s)⟩ }
  let e : S₀.Ext S := ⟨.id Ω, .id G, fun T => T, rfl, rfl, (F.subset ·), fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  exact ⟨S₀, { F with subset := le_rfl, const_D m n d f g := F.const_D m n d (fits f) (fits g) }, { Hom.refl F with },
    ⟨rfl, rfl, (Set.image_id _).symm, fun p => ⟨p.out.filter_mono (comap_id.ge.trans e.comap_generic.le)⟩⟩, rfl, rfl, rfl⟩

omit c in
theorem exists_isChange [p : F.Pointed] (all : F.frames = S.frames) (j : PartialFieldEmb F.const Ω') : ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N)
    (P' : Type) (_ : MulAction G P') (S' : Surface N G P') (i : SitedFieldEmbedding Ω' N) (F' : S'.Ground) (f : F.Hom F'), f.IsChange ∧ F'.frames = S'.frames ∧
      (∀ {ι : Type} [Finite ι] {Y : N.Sub ι}, F'.const Y → ∃ X, F.const X ∧ i (j X) = Y) ∧
        ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, F.const X → f.emb X = i (j X) := by
  obtain ⟨Ω₁, _, _, _, P₁, _, S₁, e, z, fr, h⟩ := S.exists_independent
  rw [← all] at fr
  have k := h.anti (e.ground_mono F.le_ground)
  obtain ⟨L, ⟨l, flat⟩, gen⟩ := k.exists_flat
  let Q : SubMulAction G P₁ := ⟨{x | (e.ground F).adjoin x ≤ L}, fun g _ h => (adjoin_smul ..).trans_le h⟩
  have rat (x) (r : (e.ground F).Rational x) : x ∈ Q := r.adjoin_eq.trans_le l
  have grids : S₁.HasGrids ((↑) : Q → P₁) := fun ψ s => by
    let Q₀ : SubMulAction G P₁ := ⟨{x | (e.ground F).Generic x ∧ x ∈ Q}, fun g _ h => ⟨h.1.smul g, Q.smul_mem g h.2⟩⟩
    obtain ⟨S₀, -, n, eq⟩ := e.exists_restrict (Q := Q₀) (connected_of_eq all) h (fun n => have ⟨_, l, g, _⟩ := k n; ⟨g.anti l, gen n⟩) fun _ => And.left
    obtain ⟨δ, p, w, H⟩ := S₀.grids (s.trans_eq (e.nhd_eq.trans n.symm))
    refine ⟨δ, p, w, fun t q => fr ▸ Set.forall_mem_image.2 fun T m l => ?_⟩
    obtain ⟨n, x, H⟩ := H t q _ (eq.ge ⟨T, m, rfl⟩) l
    exact ⟨n, fun i => ⟨x i, (x i).2.2⟩, H⟩
  obtain ⟨S₀, u⟩ := (e.ground F).exists_under (N := L) (((e.isChange F).pointed p).out.mono rat) (connected_of_eq fr.symm) grids fun _ => id
  obtain ⟨d, emb, under⟩ := u.exists_down
  obtain ⟨N, _, _, r, i, τ, comm⟩ := exists_flat_amalgam e.emb l flat j
  obtain ⟨S', e', rfl, -, -, fr, -⟩ := S₀.exists_map τ
  refine ⟨N, _, _, r, Q, _, S', i, _, _, ((e.isChange F).trans (u.isChange under rat)).trans (e'.isChange _), fr.symm, ?_,
    fun x => (comm x (emb ⟨_, x, rfl⟩)).symm⟩
  rintro _ _ _ ⟨Y, ⟨X, x, y⟩, rfl⟩
  exact ⟨X, x, comm x y.symm⟩

theorem exists_pointed [p : F.Pointed] (j : PartialFieldEmb F.const Ω') : ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (P' : Type)
    (_ : MulAction G P') (S' : Surface N G P') (i : SitedFieldEmbedding Ω' N) (v : S'.Var) (f : F.Hom v.toGround), f.IsChange ∧ v.const = i.range ∧
      v.frames = S'.frames ∧ (∃ᶠ x in S'.generic, ∀ T ∈ v.frames, ∀ ψ, ∃ X, F.const X ∧ i (j X) = T.K x ψ) ∧
        ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, F.const X → f.emb X = i (j X) := by
  obtain ⟨S₀, F₀, f, a, all, const, emb⟩ := F.exists_isChange_frames_eq c
  have := a.pointed p
  obtain ⟨_, _, _, _, _, _, S₁, i, F₁, g, b, all, le, eq⟩ := F₀.exists_isChange all (j.restrict const.le)
  obtain ⟨N, _, _, r, _, _, S', e, v, vc, vf, fr⟩ := S₁.exists_var
  rw [← all] at fr
  have l := (e.ground F₁).le_enlarge (e.emb.comp i).range (by rintro _ _ _ ⟨_, x, rfl⟩; obtain ⟨X, -, rfl⟩ := le x; exact ⟨j X, trivial, rfl⟩)
    (SitedFieldEmbedding.rich_range _)
  exact ⟨N, _, _, r, _, _, S', e.emb.comp i, ⟨(e.ground F₁).enlarge _ l.const (SitedFieldEmbedding.rich_range (e.emb.comp i)), _,
    v.generic.anti ⟨(SitedFieldEmbedding.range_le _).2 fun _ _ _ => vc.ge (e.emb.range_self _), (vf.trans fr).ge⟩⟩, _,
    ((a.trans b).trans (e.isChange _)).trans (g := .ofLe l) ⟨rfl, rfl, (Set.image_id _).symm, fun _ => l.pointed⟩, rfl, fr.symm,
    (((a.trans b).trans (e.isChange _)).pointed p).out.mono fun _ r T m ψ =>
      have ⟨_, y, u⟩ := r T m ψ; (le y).imp fun _ h => ⟨const.le h.1, by rw [← u, ← h.2]; rfl⟩,
    fun {_ _ X} x => congrArg _ (congr(g.emb ($emb X)).trans (eq (const.ge x)))⟩

end Ground
end SteinbergRankThree.Surface
