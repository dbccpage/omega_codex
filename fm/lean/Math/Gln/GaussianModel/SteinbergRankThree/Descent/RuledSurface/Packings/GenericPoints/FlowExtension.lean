import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Defs

noncomputable section
namespace SteinbergRankThree.Descent.Base.Flow
open GaussianFoundations GaussianFoundations.Galois Maass Function
variable {G : HaarGroup} {A : Base G} (Φ : A.Flow) {ι : Type} [Finite ι]

def onConst (s : ℝ) : SitedFieldEmbedding A.k A.k :=
  have m ⦃ι : Type⦄ [Finite ι] (X : A.k.Sub ι) := A.const_eq.ge (A.const.range_self X)
  A.const.invOn.after ((Φ.hom s).emb.after A.const m) fun _ _ X => A.const_eq.le ((Φ.hom s).const (m X))

theorem const_onConst (s) (X : A.k.Sub ι) : A.const (Φ.onConst s X) = (Φ.hom s).emb (A.const X) :=
  A.const.apply_invOn (A.const_eq.le ((Φ.hom s).const (A.const_eq.ge (A.const.range_self X))))

theorem exists_onConst (s) (Y : A.k.Sub ι) : ∃ X, Φ.onConst s X = Y := by
  obtain ⟨X, x, e⟩ := Φ.onto s (A.const_eq.ge (A.const.range_self Y))
  obtain ⟨X, -, rfl⟩ := A.const_eq.le x
  exact ⟨X, A.const.eq_iff.1 ((Φ.const_onConst s X).trans e)⟩

theorem exists_over (B : A.Over) (inj : A.v.frames.InjOn B.ground.frame) (σ : ℝ → SitedFieldEmbedding B.k B.k)
    (comm : ∀ {ι : Type} [Finite ι] (s) (X : A.k.Sub ι), σ s (B.base X) = B.base (Φ.onConst s X))
    (onto : ∀ {ι : Type} [Finite ι] (s) (Y : B.k.Sub ι), ∃ X, σ s X = Y) :
    ∃ Ψ : B.Flow, (∀ {ι : Type} [Finite ι] (s) (X : B.k.Sub ι), (Ψ.hom s).emb (B.const X) = B.const (σ s X)) ∧
      ∀ s, ∀ T ∈ A.v.frames, (Ψ.hom s).frame (B.ground.frame T) = B.ground.frame ((Φ.hom s).frame T) := by
  have := (A.S.exists_frame one_pos).nonempty
  obtain ⟨p, inv⟩ : ∃ p : _ → _, ∀ {T}, T ∈ A.v.frames → p (B.ground.frame T) = T := ⟨_, fun m => inj.leftInvOn_invFunOn m⟩
  have old {U} (m : U ∈ B.v.frames) := B.frames_eq.le m
  let g (s) := B.ground.comp (Φ.hom s) le_rfl (one_mul _).symm
  let j (s) := ((B.const.comp (σ s)).compPartialFieldEmb B.const.invOn).restrict B.const_eq.le
  have e {ι : Type} [Finite ι] (s) (X : B.k.Sub ι) : j s (B.const X) = B.const (σ s X) := by simp [j]
  have key {ι : Type} [Finite ι] (s) {X : A.Ω.Sub ι} (x : A.v.const X) : j s (B.ground.emb X) = (g s).emb X := by
    obtain ⟨X, -, rfl⟩ := A.const_eq.le x
    show j s (B.ground.emb (A.const X)) = B.ground.emb ((Φ.hom s).emb (A.const X))
    rw [← const_onConst, B.ground_const, B.ground_const, e, comm]
  have fits {T ψ} (m : T ∈ A.v.frames) (f : B.S.Fits (B.ground.frame T) ψ) : A.S.Fits T ψ :=
    ⟨A.v.subset m, B.nhd_eq ▸ f.small, by simpa [B.bound_eq, B.ground.width_eq m] using f.wide⟩
  refine ⟨⟨fun s => {
    emb := j s
    frame U := (g s).frame (p U)
    const _ := B.const_eq.ge (B.const.range_self _)
    mem h := by obtain ⟨T, m, rfl⟩ := old h; rw [inv m]; exact (g s).mem m
    width_eq h := by obtain ⟨T, m, rfl⟩ := old h; rw [inv m, (g s).width_eq m, B.ground.width_eq m]; simp
    sites_eq h := by obtain ⟨T, m, rfl⟩ := old h; rw [inv m, (g s).sites_eq m, B.ground.sites_eq m]
    frame_translate h u := by
      obtain ⟨T, m, rfl⟩ := old h
      rw [inv m, ← (g s).frame_translate m, ← inv (A.v.translate_mem m u), B.ground.frame_translate m]; rfl
    frame_move h u := by
      obtain ⟨T, m, rfl⟩ := old h
      rw [inv m, ← (g s).frame_move m, ← B.ground.frame_move m, inv (A.v.move_mem m u)]
    map_space h := by obtain ⟨T, m, rfl⟩ := old h; rw [inv m, ← B.ground.map_space m, key s (A.v.const_space m), (g s).map_space m]
    map_D h k d a b := by
      obtain ⟨T, m, rfl⟩ := old h; obtain ⟨U, n, rfl⟩ := old k
      rw [B.ground.disjoint m n] at d
      rw [inv m, inv n, ← (g s).map_D m n d (fits m a) (fits n b), ← key s (A.v.const_D m n d (fits m a) (fits n b)),
        B.ground.map_D m n d (fits m a) (fits n b), Scaling.one_app] }, fun s Y y => ?_, fun s h => ?_⟩, e,
    fun s T m => congrArg (g s).frame (inv m)⟩
  · obtain ⟨Y, -, rfl⟩ := B.const_eq.le y
    obtain ⟨X, rfl⟩ := onto s Y
    exact ⟨_, B.const_eq.ge (B.const.range_self X), e s X⟩
  obtain ⟨T, m, rfl⟩ := old h
  obtain ⟨U, n, w, k⟩ := Φ.onto_K s m
  refine ⟨_, B.ground.mem n, by simpa [B.ground.width_eq m, B.ground.width_eq n], fun ψ => ?_⟩
  have a := Surface.Var.Map.ofHom_K B.ground B.bound_eq.le ((Φ.hom s).mem n) ψ
  rw [k, Surface.Var.Map.ofHom_K _ _ m, Scaling.one_app] at a
  simp only [inv n]; exact a.symm

end SteinbergRankThree.Descent.Base.Flow
