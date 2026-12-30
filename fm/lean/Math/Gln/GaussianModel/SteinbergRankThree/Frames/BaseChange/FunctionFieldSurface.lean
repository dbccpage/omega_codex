import Gln.GaussianModel.SteinbergRankThree.Surface.Extension
import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField
noncomputable section
namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω Ω' Ω'' K : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [Tensor Ω''] [Complete Ω''] [Tensor K] [Complete K] {G : HaarGroup}
  {P P' P'' : Type} [MulAction G P] [MulAction G P'] [MulAction G P''] {S : Surface Ω G P} {S' : Surface Ω' G P'} {S'' : Surface Ω'' G P''}
  {F : S.Ground} {F' : S'.Ground} {F'' : S''.Ground} {τ : Scaling G}

theorem Ext.exists_lift (e : S.Ext S') (i : e.frame.Injective) (fr : F'.frames = e.frame '' F.frames) (f : F.Hom F'' τ) (ρ : PartialFieldEmb F'.const Ω'')
    (c : ρ.range ≤ F''.const) (h : ∀ X : Ω.Sub Unit, F.const X → ρ (e.emb X) = f.emb X) :
    ∃ g : F'.Hom F'' τ, g.emb = ρ ∧ ∀ T, g.frame (e.frame T) = f.frame T := by
  have : Nonempty (Frame Ω G P) := (F.exists_frame one_pos).nonempty
  obtain ⟨u, r⟩ := i.hasLeftInverse
  refine ⟨⟨ρ, fun T => f.frame (u T), fun x => c (ρ.range_self x), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, fun T => congrArg _ (r T)⟩ <;> rw [fr]
  · rintro _ ⟨T, m, rfl⟩; rw [r]; exact f.mem m
  · rintro _ ⟨T, m, rfl⟩; rw [r, f.width_eq m, e.width_eq (F.subset m)]
  · rintro _ ⟨T, m, rfl⟩; rw [r, f.sites_eq m, e.sites_eq (F.subset m)]
  · rintro _ ⟨T, m, rfl⟩ g; rw [← e.frame_translate (F.subset m), r, r, f.frame_translate m]
  · rintro _ ⟨T, m, rfl⟩ g; rw [← e.frame_move (F.subset m), r, r, f.frame_move m]
  · rintro _ ⟨T, m, rfl⟩; rw [r, e.space_eq (F.subset m), h _ (F.const_space m), f.map_space m]
  rintro _ _ ψ ⟨T, m, rfl⟩ ⟨T', m', rfl⟩ d a a'
  have n := F.subset m; have n' := F.subset m'
  rw [e.disjoint n n'] at d; rw [e.fits_iff n] at a; rw [e.fits_iff n'] at a'
  rw [r, r, e.D_eq n n' d, h _ (F.const_D m m' d a a'), f.map_D m m' d a a']

theorem Ground.Hom.generic_of_K (f : F.Hom F') (b : S'.bound = S.bound) (n : S'.nhd = S.nhd) {ρ : SitedFieldEmbedding Ω Ω'} (e : f.emb = ρ.toPartialFieldEmb _) {x x'}
    (g : F'.Generic x') (k : ∀ T ∈ F.frames, ∀ ψ, ρ (T.K x ψ) = (f.frame T).K x' ψ) : F.Generic x := Ground.generic_iff.2 fun _ T ψ X h c y => by
  obtain ⟨m, a⟩ := forall_and.1 h
  have a' (i) := f.fits_frame (m i) (ψ := ψ i) (n ▸ (a i).small) (b ▸ (a i).wide)
  have r : ρ (Frame.block T ψ x) = Frame.block (fun i => f.frame (T i)) (fun i => Scaling.app 1 (ψ i)) x' := by simp [Frame.block, k _ (m _)]
  rw [← ρ.excess_hom_eq (Frame.block T ψ x), r, show ρ X = f.emb X from congr($e X).symm, g.excess_block_eq_iSup (f.mem <| m ·) a' (f.const c), f.iSup_excess_block m a a' c]
  exact le_ciSup (f := fun y => exc (Frame.block T ψ y) X) ⟨_, Set.forall_mem_range.2 fun _ => excess_mono₃ le_top le_rfl⟩ y

theorem Var.exists_extend [IsRich Ω] [IsRich K] (v : S.Var) (fr : v.frames = S.frames) (top : v.field = ⊤) (j : PartialFieldEmb v.const K) :
    ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (S' : Surface N G P) (e : S.Ext S') (i : SitedFieldEmbedding K N) (v' : S'.Var),
      (∀ x, e.pt x = x) ∧ e.frame.Injective ∧ S'.frames = e.frame '' S.frames ∧ v'.const = i.range ∧ v'.frames = S'.frames ∧ v'.pt = e.pt v.pt ∧
        v'.field = ⊤ ∧ ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, v.const X → e.emb X = i (j X) := by
  obtain ⟨N, _, _, _, _, _, S₁, i, w, f, b, n, c, wf, fr₁, emb⟩ := v.toGround.exists_baseChange j (Ground.connected_of_eq fr)
  obtain ⟨ρ, const, k⟩ := v.exists_hom w f
  obtain ⟨a, ha⟩ : ∃ a : SitedFieldEmbedding Ω w.field.lin, ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), w.field.incl (a X) = ρ X :=
    ⟨(ρ.after (.id _) fun _ _ _ => top.ge trivial).codRestrict _ fun _ _ _ => PartialFieldEmb.mem_of_adjoin ρ (fun _ x => w.const_le (const x ▸ f.const x))
      (fun p => (k _ p.1.2 p.2).symm ▸ w.field_K (f.mem p.1.2) _) (top.ge trivial), fun _ => SitedFieldEmbedding.incl_codRestrict ..⟩
  obtain ⟨i', hi⟩ : ∃ i' : SitedFieldEmbedding K w.field.lin, ∀ {ι : Type} [Finite ι] (X : K.Sub ι), w.field.incl (i' X) = i X :=
    ⟨i.codRestrict _ (i.range_le.1 (c.ge.trans w.const_le)), fun _ => SitedFieldEmbedding.incl_codRestrict ..⟩
  obtain ⟨S', e, rfl, pt, map, fr', -⟩ := S.exists_map a
  have inj : e.frame.Injective := map ▸ Frame.map_injective _
  have comm {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : v.const X) : e.emb X = i' (j X) := w.field.incl.eq_iff.1 (by rw [ha, hi, const x, emb x])
  let F := (e.ground v.toGround).enlarge i'.range (by rintro _ _ _ ⟨X, x, rfl⟩; exact ⟨_, trivial, (comm x).symm⟩) i'.rich_range
  obtain ⟨g, ge, gf⟩ := e.exists_lift (F' := F) inj rfl f (w.field.incl.toPartialFieldEmb _)
    ((PartialFieldEmb.range_le _).2 <| by rintro _ _ _ ⟨X, -, rfl⟩; exact c.ge ⟨X, trivial, (hi X).symm⟩) fun X x => (ha X).trans (const x)
  have ker {T} (m : T ∈ v.frames) (ψ) : w.field.incl ((e.frame T).K (e.pt v.pt) ψ) = (f.frame T).K w.pt ψ := by
    rw [e.K_eq (v.subset m), ha, k T m, Scaling.one_app]
  have l : w.field ≤ (F.adjoin (e.pt v.pt)).image w.field.incl := w.field_le.2
    ⟨c.trans_le (i.range_le.2 fun _ _ X => ⟨_, F.const_le_adjoin _ (i'.range_self X), hi X⟩),
      wf.trans fr₁ ▸ Set.forall_mem_image.2 fun T m ψ => ⟨_, F.adjoin_K ⟨T, m, rfl⟩ _ ψ, ker m ψ⟩⟩
  exact ⟨_, _, _, w.rich_field.isRich_lin, S', e, i', ⟨F, e.pt v.pt, g.generic_of_K (b.trans e.bound_eq.symm) (n.trans e.nhd_eq.symm) ge w.generic
    (Set.forall_mem_image.2 fun T m => gf T ▸ ker m)⟩, pt, inj, fr', rfl, by rw [fr', ← fr]; rfl, rfl,
    top_unique fun _ _ X _ => show F.adjoin (e.pt v.pt) X by simpa using l (w.field.incl_mem X), comm⟩

end SteinbergRankThree.Surface
