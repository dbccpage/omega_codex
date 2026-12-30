import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.GroundFieldEmbeddings

namespace SteinbergRankThree.Surface.Ground.Hom
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Generation

variable {Ω Ω' Ω'' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [Tensor Ω''] [Complete Ω''] {G : HaarGroup} {P P' P'' : Type}
  [MulAction G P] [MulAction G P'] [MulAction G P''] {S : Surface Ω G P} {S' : Surface Ω' G P'} {S'' : Surface Ω'' G P''}
  {F : S.Ground} {F' : S'.Ground} {F'' : S''.Ground} (f : F.Hom F') (g : F.Hom F'')

theorem frame_injOn : F.frames.InjOn f.frame := fun T m T' m' e => by
  have a : T.space = T'.space := dist_eq_zero.1 <| by
    rw [← f.emb.dist_eq (F.const_space m) (F.const_space m'), f.map_space m, f.map_space m', e, dist_self]
  have s : T.sites = T'.sites := by rw [← f.sites_eq m, e, f.sites_eq m']
  refine Frame.ext a (funext₂ fun x ψ => ?_) (by simpa [f.width_eq, m, m'] using congr($(e).width)) (by rw [← f.unit_eq m, e, f.unit_eq m']) s
  refine profile_induction (U := ⊥) (p := fun ψ => T.K x ψ = T'.K x ψ) (nhdsSet_singleton.le S.nhd_mem)
    (fun _ _ a b => by simp only [Frame.K_sup, a, b]) (fun g ψ _ small _ => eq_of_forall_dist_le fun ε p => ?_) Level.bot_fixes
  obtain ⟨W, w, fits, -, d⟩ := F.exists_fits_off T.countable small 0
  obtain ⟨c, k, -⟩ := exists_copies (ℕ × ℕ) T.countable W.countable Set.countable_empty d.symm
  have n := F.translate_mem m g
  have n' := F.translate_mem m' g
  have d' : Disjoint T'.sites W.sites := s ▸ d.symm
  obtain ⟨α, ⟨h, h'⟩, i, i', j⟩ := (((dist_core (F.subset n) fits k (half_pos p)).and
    (dist_core (F.subset n') fits (g := c) (by rwa [s] at k) (half_pos p))).and
      ((S.thin_fits (F.subset n)).and ((S.thin_fits (F.subset n')).and (S.thin_fits fits.mem)))).exists
  obtain ⟨_, h, h'⟩ := (h.and h').exists
  have D : (T.translate g).D W α = (T'.translate g).D W α := dist_eq_zero.1 <| by
    rw [← f.emb.dist_eq (F.const_D n w d.symm i j) (F.const_D n' w d' i' j), f.map_D n w d.symm i j, f.map_D n' w d' i' j, f.frame_translate m,
      f.frame_translate m', e, dist_self]
  rw [D, Frame.translate_space, a] at h
  exact (dist_triangle_right ..).trans ((add_lt_add (h x) (h' x)).le.trans (add_halves ε).le)

theorem exists_between (b : S'.bound = S.bound) (n : S'.nhd = S.nhd) (onto : F'.frames = f.frame '' F.frames) (σ : PartialFieldEmb F'.const Ω'')
    (const : ∀ {ι : Type} [Finite ι] {X : Ω'.Sub ι}, F'.const X → F''.const (σ X)) (comm : ∀ {X : Ω.Sub Unit}, F.const X → σ (f.emb X) = g.emb X) :
    ∃ h : F'.Hom F'', h.emb = σ ∧ ∀ T ∈ F.frames, h.frame (f.frame T) = g.frame T := by
  have := (F.exists_frame one_pos).nonempty
  obtain ⟨h, e⟩ : ∃ h : Frame Ω' G P' → Frame Ω'' G P'', ∀ T ∈ F.frames, h (f.frame T) = g.frame T :=
    ⟨g.frame ∘ f.frame.invFunOn F.frames, fun _ m => congrArg g.frame (f.frame_injOn.leftInvOn_invFunOn m)⟩
  refine ⟨⟨σ, h, const, ?_, ?_, ?_, ?_, ?_, ?_, fun m m' => ?_⟩, rfl, e⟩
  iterate 6 (intro _ m; rotate_left)
  rotate_left
  all_goals obtain ⟨T, t, rfl⟩ := onto.le m
  · exact e T t ▸ g.mem t
  · simp [e T t, f.width_eq t, g.width_eq t]
  · rw [e T t, f.sites_eq t, g.sites_eq t]
  · intro u; simpa [e T t, frame_translate _ t] using e _ (F.translate_mem t u)
  · intro u; simpa [e T t, frame_move _ t] using e _ (F.move_mem t u)
  · rw [e T t, ← f.map_space t, comm (F.const_space t), g.map_space t]
  obtain ⟨T', t', rfl⟩ := onto.le m'
  have fits {T ψ} (t : T ∈ F.frames) (a : S'.Fits (f.frame T) ψ) : S.Fits T ψ := ⟨F.subset t, n ▸ a.small, by simpa [b, f.width_eq t] using a.wide⟩
  rw [f.disjoint t t', e T t, e T' t']
  intro d a a'
  simpa [map_D _ t t' d (fits t a) (fits t' a')] using comm (F.const_D t t' d (fits t a) (fits t' a'))

end SteinbergRankThree.Surface.Ground.Hom
