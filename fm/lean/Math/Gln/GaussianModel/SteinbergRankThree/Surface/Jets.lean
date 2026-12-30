import Gln.GaussianModel.SteinbergRankThree.Surface.Jets.FatThinCells
noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Jets

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] {G : HaarGroup} {P P' : Type} [MulAction G P]
  [MulAction G P'] {ι κ : Type} [Finite ι] [Finite κ] {S : Surface Ω G P} {S' : Surface Ω' G P'} (v : S.Var) {T T' : Frame Ω G P}
  {E E' α ψ : Profile G} {A B X Y Z : Ω.Sub ι} {U : Level G} {ε : ℝ}

omit [IsRich Ω] in
theorem dom_iff : v.dom T A ↔ v.field A ∧ On T.sitesᶜ A := .rfl

section
variable (m : T ∈ v.frames) (e : S.Fits T E)
include m e

theorem emb_jets {v' : S'.Var} {T' : Frame Ω' G P'} (σ : PartialRankEmbedding v.field.toClass Ω') (τ : Scaling G) (m' : T' ∈ v'.frames)
    (e' : S'.Fits T' (τ.app E)) (k : ∀ ψ, σ (T.K v.pt ψ) = T'.K v'.pt (τ.app ψ))
    (c : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, v.const X → v'.const (σ X))
    (d : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, v.dom T X → v'.dom T' (σ X)) (a : v.dom T A) : σ (v.jets T E A) = v'.jets T' (τ.app E) (σ A) := by
  have K := v.field_K m
  have N := v.const_le (v.const_space m)
  have n : σ T.space = T'.space := by simpa [Frame.K_zero] using k 0
  refine v.dom_induction m (p := fun A => σ (v.jets T E A) = v'.jets T' (τ.app E) (σ A)) a (fun Z B s => ?_) (fun _ _ b h => ?_)
    fun B b t h => tendsto_nhds_unique (.congr h ?_) (v'.tendsto_jets m' e' (d a) (fun n => d (b n)) ((σ.tendsto_iff (.of_forall (b · |>.1)) a.1).2 t))
  · have z := v.const_le s.const
    have b : v.field B := s.dom.1
    refine eq_of_le_of_rk_le ?_ ?_
    · rw [v.jets_of_spans m e s, PHom.map_sup _ z (Class.pow _ (K E)), PHom.map_pow _ (K E), k]
      refine sup_le (v'.le_jets_of_mark m' e' (d s.dom) (v'.vanishes_of_le (c s.const) (v'.const_le (c s.const)) le_rfl) ?_ fun ε p => ?_) (v'.K_le_jets ..)
      · rw [← n, ← PHom.map_pow _ N]; exact σ.mono z (Class.pow _ N) s.le
      refine τ.tendsto_app_thin.frequently ((s.thin (mul_pos p (pow_pos τ.scale_pos 2))).mono fun α h => ?_).frequently
      rw [← σ.exc_apply_apply z (by unfold Frame.mark; in_class)] at h
      simpa (disch := in_class) only [Frame.mark, PHom.map_sup, PHom.map_inf, PHom.map_pow, k, n, τ.area_app, mul_assoc] using h
    · rw [σ.rk_eq (v.field_jets m e s.dom), v.rk_jets m e s.dom, v'.rk_jets m' e' (d s.dom), ← S.rk_sub_rk_K e v.pt, ← S'.rk_sub_rk_K e' v'.pt,
        ← k, ← n, rk_pow, rk_pow, σ.rk_eq (K E), σ.rk_eq N, σ.rk_eq b]
  · rw [v.jets_comap m e b, PHom.map_comap _ _ b.1, v'.jets_comap m' e' (d b), PHom.map_inf _ (Class.comap _ (v.field_jets m e b)) (Class.pow _ N),
      PHom.map_comap _ _ (v.field_jets m e b), h, PHom.map_pow _ N, n]
  · exact (σ.tendsto_iff (.of_forall fun n => v.field_jets m e (b n)) (v.field_jets m e a)).2 (v.tendsto_jets m e a b t)

theorem jets_move (a : v.dom T A) (g) : v.jets (T.move g) E (perm g A) = perm g (v.jets T E A) := by
  simpa using (v.emb_jets m e ((perm g).toPartialRankEmbedding _) 1 (v.move_mem m g) (by simpa using e.move g) (by simp) (v.const.perm_mem g)
    (fun x => ⟨v.field.perm_mem g x.1, by simpa [Equiv.image_compl] using On.image x.2 g⟩) a).symm

theorem on_jets {R : Set Site} (a : v.dom T A) (o : On R A) : On (T.sites ∪ R) (v.jets T E A) :=
  let ⟨N, s, c, h⟩ := o
  ⟨T.sites ∪ N, by gcongr, T.countable.union c, fun g f => by
    rw [← v.jets_move m e a, T.move_eq_self fun s k => f s (.inl k), h g fun s k => f s (.inr k)]⟩

theorem jets_eq_of_le {v' : S.Var} (l : v.toGround.GroundLe v'.toGround) (p : v'.pt = v.pt) (a : v.dom T A) : v'.jets T E A = v.jets T E A := by
  simpa using (v.emb_jets m e (v' := v') (.id _) 1 (l.frames m) (by simpa) (by simp [p]) (l.const ·)
    (fun x => ⟨by rw [field, p]; exact l.adjoin_le _ x.1, x.2⟩) a).symm

theorem hom_jets {v' : S'.Var} {τ} (f : v.toGround.Hom v'.toGround τ) {σ : PartialFieldEmb v.field Ω'}
    (c : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, v.const X → σ X = f.emb X)
    (k : ∀ T ∈ v.frames, ∀ ψ, σ (T.K v.pt ψ) = (f.frame T).K v'.pt (τ.app ψ)) (e' : S'.Fits (f.frame T) (τ.app E)) (a : v.dom T A) :
    σ (v.jets T E A) = v'.jets (f.frame T) (τ.app E) (σ A) := by
  have l : v.field ≤ σ.preimage v'.field := v.field_le.2 ⟨fun _ _ _ x => ⟨v.const_le x, v'.const_le (c x ▸ f.const x)⟩,
    fun T m ψ => ⟨v.field_K m ψ, show v'.field (σ _) from k T m ψ ▸ v'.field_K (f.mem m) _⟩⟩
  exact v.emb_jets m e σ.toPartialRankEmbedding τ (f.mem m) e' (k T m) (fun x => c x ▸ f.const x) (fun x => ⟨(l x.1).2, f.sites_eq m ▸ on_emb σ x.1 x.2⟩) a

end

theorem level_dist_jets (m : T ∈ v.frames) (u : S.nhd ∈ 𝓝ˢ (U : Set G)) (a : v.fieldAt U A) (o : On T.sitesᶜ A) (p : 0 < ε) :
    ∀ᶠ α in U.thin, dist (v.jets T α A) (T.mark v.pt α A) ≤ ε * α.area :=
  v.fixed_dist_jets m u ⟨v.fieldAt_le_field U a, o⟩ (fun _ g => v.act_of_mem g a) p

theorem mem_of_fixed {F : SubField Ω} (m : T ∈ v.frames) (u : S.nhd ∈ 𝓝ˢ (U : Set G)) (l : v.const ≤ F) (h : ∃ᶠ α in U.thin, F (T.K v.pt α))
    (a : v.field A) (x : ∀ g ∈ U, v.act g A = A) : F A := by
  obtain ⟨R, -, c, o⟩ := On.exists_countable (on_univ A)
  obtain ⟨g, d⟩ := Site.exists_disjoint T.countable c
  have m' := v.move_mem m g
  have b : v.dom (T.move g) A := ⟨a, On.compl o d.symm⟩
  refine v.mem_of_near_mark l m' b.2 fun ε p => ?_
  obtain ⟨α, k, z, e, h⟩ := (h.and_eventually <| U.thin_ne_zero.and <| (S.level_fits u (v.subset m')).and (v.fixed_dist_jets m' u b x p)).exists
  exact ⟨α, _, z, e, F.perm_mem g k, v.jets_mem m' e l (F.perm_mem g k) b, h⟩

theorem fieldAt_iff (u : S.nhd ∈ 𝓝ˢ (U : Set G)) : v.fieldAt U A ↔ v.field A ∧ ∀ g ∈ U, v.act g A = A :=
  let ⟨_, m, _⟩ := v.exists_frame one_pos
  ⟨fun a => ⟨v.fieldAt_le_field U a, fun _ g => v.act_of_mem g a⟩,
    fun a => v.mem_of_fixed m u (v.const_le_fieldAt U) (U.thin_fixes.mono fun _ => v.fieldAt_K m).frequently a.1 a.2⟩

theorem fieldAt_le_of_thin {F : SubField Ω} (m : T ∈ v.frames) (u : S.nhd ∈ 𝓝ˢ (U : Set G)) (l : v.const ≤ F)
    (h : ∃ᶠ α in U.thin, F (T.K v.pt α)) : v.fieldAt U ≤ F :=
  fun _ _ _ a => v.mem_of_fixed m u l h (v.fieldAt_le_field U a) fun _ g => v.act_of_mem g a

end SteinbergRankThree.Surface.Var
