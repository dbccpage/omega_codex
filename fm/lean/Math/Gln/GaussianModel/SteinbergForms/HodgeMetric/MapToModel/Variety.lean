import Gln.GaussianModel.SteinbergForms.Model.AbstractVariety
import Gln.GaussianModel.SteinbergForms.Variety.Extension
import Gln.GaussianModel.SteinbergForms.Variety.Dense
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.KernelProducts

noncomputable section

namespace SteinbergForms.Functions
open GaussianFoundations GaussianFoundations.Galois Maass Filter Variety

variable {G : DimGroup} {Φ ι : Type} [Group Φ] [TopologicalSpace Φ] [Finite ι] {E Fn K : Lin} [Tensor E] [Complete E] [Tensor Fn] [Tensor K]
  {𝓕 : Functions G Φ E Fn} {j : SitedFieldEmbedding E K}

instance small_fEmb : Small.{0} (SitedFieldEmbedding Fn K) := small_of_injective (f := fun σ n (X : Fn.Sub (Fin n)) => σ X) fun σ τ h => SitedFieldEmbedding.ext fun ι _ X => by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  simpa using congr(($h n (X.reindex e)).reindex e.symm)

variable (𝓕 j) in
structure Point : Type where
  out : Shrink.{0} {σ : SitedFieldEmbedding Fn K // σ.comp 𝓕.const = j}

namespace Point
variable (σ τ : 𝓕.Point j)

def emb : SitedFieldEmbedding Fn K := ((equivShrink _).symm σ.out).1

@[simp] theorem const (X : E.Sub ι) : σ.emb (𝓕.const X) = j X := congr($(((equivShrink _).symm σ.out).2) X)

def of (σ : SitedFieldEmbedding Fn K) (h : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), σ (𝓕.const X) = j X) : 𝓕.Point j := ⟨equivShrink _ ⟨σ, SitedFieldEmbedding.ext fun _ _ => h⟩⟩

@[simp] theorem emb_of (σ : SitedFieldEmbedding Fn K) (h : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), σ (𝓕.const X) = j X) : (of σ h).emb = σ := by simp [emb, of]

variable {σ τ} in
theorem ext (h : σ.emb = τ.emb) : σ = τ := congrArg mk ((equivShrink _).symm.injective (Subtype.ext h))

instance instSMulCarrier : SMul G (𝓕.Point j) := ⟨fun g σ => of (σ.emb.comp (𝓕.translate g)) (by simp [𝓕.translate_const])⟩

@[simp] theorem smul_emb (g : G) : (g • σ).emb = σ.emb.comp (𝓕.translate g) := emb_of _ (by simp [𝓕.translate_const])

instance instMulActionCarrier : MulAction G (𝓕.Point j) where
  one_smul σ := ext (SitedFieldEmbedding.ext (by simp [𝓕.translate.one_apply]))
  mul_smul g h σ := ext (SitedFieldEmbedding.ext (by simp [𝓕.translate.mul_apply]))

attribute [irreducible] emb

end Point

namespace Framed
variable [Complete Fn] (𝓜 : 𝓕.Framed) (σ τ : 𝓕.Point j) {T T' : Frame Fn G 𝓜.P} {ψ : Cell G}

variable (j) in
abbrev Points := 𝓜.P ⊕ 𝓕.Point j

theorem agree {X : Fn.Sub ι} (c : 𝓜.v.const X) : σ.emb X = τ.emb X := by
  obtain ⟨X, -, rfl⟩ := 𝓜.const_eq.le c
  exact (σ.const X).trans (τ.const X).symm

open Classical in
@[simps space unit sites, simps -fullyApplied width] def frame (T : Frame Fn G 𝓜.P) : Frame K G (𝓜.Points j) :=
  { T with
    space := σ.emb T.space
    K x ψ := if T ∈ 𝓜.S.frames then (x.elim (fun _ => σ) id).emb (T.K (x.elim id fun _ => 𝓜.v.pt) ψ) else σ.emb T.space
    on_space := σ.emb.on T.on_space
    on_K _ _ := by split; exacts [SitedFieldEmbedding.on _ (T.on_K ..), σ.emb.on T.on_space]
    rk_space := (T.map σ.emb).rk_space
    K_zero _ := ite_eq_right_iff.2 fun m => by rw [T.K_zero, 𝓜.agree _ σ (𝓜.v.const_space (𝓜.frames_eq.ge m))]
    K_sup _ _ _ := by split <;> simp [T.K_sup]
    K_smul g x ψ := ite_congr rfl (fun m => by cases x <;> simp [𝓜.translate_K g m, T.K_smul]) fun _ => rfl
    exc_le x ψ φ l := by split; exacts [by simpa using T.exc_le _ l, by simpa using (exc_nonneg ..).trans (T.exc_le 𝓜.v.pt l)] }

theorem frame_K (m : T ∈ 𝓜.S.frames) (x ψ) : (𝓜.frame σ T).K x ψ = (x.elim (fun _ => σ) id).emb (T.K (x.elim id fun _ => 𝓜.v.pt) ψ) := by simp [frame, m]

theorem frame_translate (m : T ∈ 𝓜.S.frames) (g) : 𝓜.frame σ (T.translate g) = (𝓜.frame σ T).translate g :=
  Frame.ext rfl (funext₂ fun _ _ => by simp [frame_K, m, 𝓜.S.translate_mem m]) rfl rfl rfl

theorem frame_move (m : T ∈ 𝓜.S.frames) (g) : 𝓜.frame σ (T.move g) = (𝓜.frame σ T).move g :=
  Frame.ext (σ.emb.map_perm ..) (funext₂ fun _ _ => by simp [frame_K, m, 𝓜.S.move_mem m]) rfl rfl rfl

abbrev frames : Frames K G (𝓜.Points j) := ⟨𝓜.frame σ '' 𝓜.S.frames, 𝓜.S.bound, 𝓜.S.nhd⟩

variable [Complete K]

theorem frame_D (w : 𝓜.S.Wide T ψ) (w' : 𝓜.S.Wide T' ψ) (d : Disjoint T.sites T'.sites) : (𝓜.frame σ T).D (𝓜.frame σ T') ψ = τ.emb (T.D T' ψ) := by
  have c := ((Ground.Hom.refl 𝓜.v.toGround).map_D_wide (𝓜.frames_eq.ge w.mem) (𝓜.frames_eq.ge w'.mem) d w w').1
  have s {T} (m : T ∈ 𝓜.S.frames) (τ) := 𝓜.agree σ τ (𝓜.v.const_space (𝓜.frames_eq.ge m))
  have box (x A B) : (𝓜.frame σ T).box (𝓜.frame σ T') x A B = (x.elim (fun _ => σ) id).emb (T.box T' (x.elim id fun _ => 𝓜.v.pt) A B) := by
    simp [Frame.box, frame_K, w.mem, w'.mem, ← s _ (x.elim (fun _ => σ) id)]
  rw [𝓜.agree τ σ c]
  refine le_antisymm ?_ (Frame.le_D.2 ⟨by simpa using T.D_le T' ψ, fun x A B i => ?_⟩)
  · rw [← Frame.D_map]
    exact Frame.le_D.2 ⟨(𝓜.frame σ T).D_le .., fun x A B i => by simpa [Frame.box, frame_K, w.mem, w'.mem] using (𝓜.frame σ T).D_le_box (𝓜.frame σ T') (.inl x) i⟩
  · rw [box, 𝓜.agree σ (x.elim (fun _ => σ) id) c]; simpa using T.D_le_box T' _ i

theorem exists_mirror {I : Type} [Fintype I] {U : I → _} (u : (𝓜.frames σ).IsFamily U) :
    ∃ M : (𝓜.frames σ).Mirror (fun _ : Unit => 𝓜.S) U, ∀ x : 𝓜.Points j, x.elim (fun _ => σ) id = τ → M.IsMirrorPoint (fun _ => x.elim id fun _ => 𝓜.v.pt) x := by
  choose T m e using u.mem
  obtain rfl := funext e
  refine (Frames.exists_mirror_of_linked (R := 𝓜.frames σ) (.refl ⊤) (τ.emb.toPartialFieldEmb ⊤) rfl rfl Width.pos_one (T := T) (U := (𝓜.frame σ <| T ·)) ⟨m, u.sites⟩ (by simp)
    (fun i => ⟨_, trivial, rfl, 𝓜.agree τ σ (𝓜.v.const_space (𝓜.frames_eq.ge (m i)))⟩) fun {i k ψ} n a b => ?_).imp fun M p x e => p _ x fun i ψ => ?_
  all_goals rw [Cell.one_scale]
  exacts [⟨_, trivial, rfl, (𝓜.frame_D σ τ ⟨m i, a⟩ ⟨m k, b⟩ (u.sites n)).symm⟩, ⟨_, trivial, rfl, by rw [𝓜.frame_K σ (m i), e]; rfl⟩]

theorem limitOf : (𝓜.frames σ).LimitOf 𝓜.S .inl :=
  ⟨fun u => have ⟨M, p⟩ := 𝓜.exists_mirror σ σ u; ⟨_, M, fun x => ⟨_, p (.inl (x ())) rfl⟩, nofun, fun x => p (.inl x) rfl⟩⟩

@[simps! toFrames] def variety : Variety K G (𝓜.Points j) := (𝓜.limitOf σ).variety
  (fun u x => have ⟨M, p⟩ := 𝓜.exists_mirror σ (x.elim (fun _ => σ) id) u; ⟨_, _, _, _, _, _, _, M, _, p x rfl⟩)
  (fun p => have ⟨T, m, w⟩ := 𝓜.S.exists_frame p; ⟨_, ⟨T, m, rfl⟩, w⟩)
  (fun ⟨_, m, e⟩ g => e ▸ ⟨_, 𝓜.S.translate_mem m g, 𝓜.frame_translate σ m g⟩) fun ⟨_, m, e⟩ g => e ▸ ⟨_, 𝓜.S.move_mem m g, 𝓜.frame_move σ m g⟩

theorem like : (𝓜.variety σ).Like 𝓜.S := Frames.LimitOf.like (S' := 𝓜.variety σ) (𝓜.limitOf σ)

instance [𝓜.S.Generating] : (𝓜.variety σ).Generating := (𝓜.like σ).generating

theorem fits_iff (m : T ∈ 𝓜.S.frames) : (𝓜.variety σ).Fits (𝓜.frame σ T) ψ ↔ 𝓜.S.Fits T ψ := ⟨fun f => ⟨m, f.2, f.3⟩, fun f => ⟨⟨T, m, rfl⟩, f.2, f.3⟩⟩

omit [Complete K] in
theorem image_const : 𝓜.v.const.image σ.emb = j.range := by ext; simp [𝓜.const_eq, σ.const]

@[simps] def ground : (𝓜.variety σ).Ground where
  const := j.range
  frames := (𝓜.variety σ).frames
  rich := 𝓜.image_const σ ▸ 𝓜.v.rich.image _
  subset := le_rfl
  exists_frame := (𝓜.variety σ).exists_frame
  translate_mem := (𝓜.variety σ).translate_mem
  move_mem := (𝓜.variety σ).move_mem
  const_space := fun ⟨_, m, e⟩ => e ▸ (𝓜.image_const σ).le ⟨_, 𝓜.v.const_space (𝓜.frames_eq.ge m), rfl⟩
  const_D := by
    rintro _ _ ψ ⟨T, m, rfl⟩ ⟨T', m', rfl⟩ d f f'
    rw [𝓜.fits_iff σ m] at f; rw [𝓜.fits_iff σ m'] at f'
    exact (𝓜.image_const σ).le ⟨_, 𝓜.v.const_D (𝓜.frames_eq.ge m) (𝓜.frames_eq.ge m') d f f', (𝓜.frame_D σ σ f.toWide f'.toWide d).symm⟩

@[simps emb frame] def hom : 𝓜.v.toGround.Hom (𝓜.ground σ) where
  emb := σ.emb.toPartialFieldEmb _
  frame := 𝓜.frame σ
  const c := (𝓜.image_const σ).le ⟨_, c, rfl⟩
  mem m := ⟨_, 𝓜.v.subset m, rfl⟩
  width_eq _ := (one_mul _).symm
  sites_eq _ := rfl
  frame_translate m := 𝓜.frame_translate σ (𝓜.v.subset m)
  frame_move m := 𝓜.frame_move σ (𝓜.v.subset m)
  map_space _ := rfl
  map_D _ _ d f f' := by rw [Scaling.one_app]; exact (𝓜.frame_D σ σ f.toWide f'.toWide d).symm

theorem generic_inr : (𝓜.ground σ).Generic (.inr τ) := Ground.generic_iff.2 fun k U ψ X h const y => by
  obtain ⟨X, c, rfl⟩ := (𝓜.image_const σ).ge const
  choose T m e using fun i => (h i).1
  obtain rfl := funext e
  have f (i) := (𝓜.fits_iff σ (m i)).1 (h i).2
  have n (i) := 𝓜.frames_eq.ge (m i)
  have sup := (𝓜.hom σ).iSup_excess_block n f (fun i => by rw [Scaling.one_app]; exact (h i).2) c
  simp only [Scaling.one_app, ← 𝓜.v.generic.excess_block_eq_iSup n f c] at sup
  refine (le_ciSup (f := fun y => exc (Frame.block (fun i => 𝓜.frame σ (T i)) ψ y) (σ.emb X)) ⟨_, Set.forall_mem_range.2 fun _ => excess_mono₃ le_top le_rfl⟩ y).trans_eq
    (sup.trans (show _ = exc _ (σ.emb X) from ?_))
  rw [𝓜.agree σ τ c, ← τ.emb.excess_hom_eq]; congr 1; simp [Frame.block, frame_K, m]

@[simps toGround pt] def var : (𝓜.variety σ).Var := ⟨𝓜.ground σ, .inr σ, 𝓜.generic_inr σ σ⟩

theorem adjoin_inr : (𝓜.ground σ).adjoin (.inr τ) = τ.emb.range := by
  refine le_antisymm ((Ground.adjoin_le _).2 ⟨j.range_le.2 fun _ _ X => τ.const X ▸ τ.emb.range_self _, ?_⟩) (τ.emb.range_le.2 fun _ _ X => ?_)
  · rintro _ ⟨T, m, rfl⟩ ψ; rw [𝓜.frame_K σ m]; exact τ.emb.range_self _
  refine (𝓜.field_eq.ge.trans (𝓜.v.field_le.2 ⟨fun _ _ X c => ?_, fun T m ψ => ?_⟩) : ⊤ ≤ ((𝓜.ground σ).adjoin (.inr τ)).preimage τ.emb) trivial
  · exact (𝓜.ground σ).const_le_adjoin _ ((𝓜.image_const τ).le ⟨X, c, rfl⟩)
  · have := (𝓜.ground σ).adjoin_K ⟨T, 𝓜.v.subset m, rfl⟩ (.inr τ) ψ
    rwa [𝓜.frame_K σ (𝓜.v.subset m)] at this

theorem field_var : (𝓜.var σ).field = σ.emb.range := 𝓜.adjoin_inr σ σ

theorem dense_inr {x} (h : ∃ᶠ y in 𝓜.S.generic, ∃ g : G, g • x = y) : ∃ᶠ y in (𝓜.variety σ).generic, ∃ g : G, g • .inr τ = y := by
  refine (𝓜.ground σ).frequently_generic (s := .range fun g : G => g • .inr τ) ?_
  rintro _ ⟨T, m, rfl⟩
  refine Cell.thin_ne_zero.frequently.mono fun α z => ?_
  have := 𝓜.S.iInf_K_generic m (s := .range fun g : G => g • 𝓜.v.pt) (𝓜.v.frequently_orbit h) z
  rw [iInf_range] at this ⊢
  simpa [frame_K, m, 𝓜.translate_K] using congr(τ.emb $this)

end SteinbergForms.Functions.Framed
