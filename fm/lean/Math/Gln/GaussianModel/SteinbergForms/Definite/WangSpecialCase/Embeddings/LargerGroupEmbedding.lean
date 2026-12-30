import Gln.GaussianModel.SteinbergForms.Minors.PairingRank.ClassCountBound
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.SmoothRestriction
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Embeddings.FrameExtension

noncomputable section
namespace SteinbergForms.Definite.Wang.FrameExtension
open GaussianFoundations GaussianFoundations.Galois Maass Filter MeasureTheory SteinbergForms.Variety Ground

variable {Ω N N' : Lin} [Tensor Ω] [Complete Ω] [Tensor N] [Complete N] [Tensor N'] [Complete N'] {H G : DimGroup} {P Q Q' I J ι κ : Type} [MulAction H P]
  [MulAction G Q] [MulAction G Q'] [Fintype ι] [Fintype κ] {S : SteinbergForms.Variety Ω H P} (f : OpenHom H G) (F : S.Ground) (V : SteinbergForms.Variety N G Q) (j : PartialFieldEmb F.const N)

structure Into where
  small : V.nhd ⊆ f.range
  bound_eq : V.bound = S.bound
  nhd_eq : f ⁻¹' V.nhd = S.nhd
  frame : SteinbergForms.Frame Ω H P → SteinbergForms.Frame N G Q
  mem {T} : T ∈ F.frames → frame T ∈ V.frames
  width_eq {T} : T ∈ F.frames → (frame T).width = T.width
  sites_eq {T} : T ∈ F.frames → (frame T).sites = T.sites
  frame_translate {T} : T ∈ F.frames → ∀ g, frame (T.translate g) = (frame T).translate (f g)
  frame_move {T} : T ∈ F.frames → ∀ g, frame (T.move g) = (frame T).move g
  map_space {T} : T ∈ F.frames → j T.space = (frame T).space
  map_D {T T' ψ} : T ∈ F.frames → T' ∈ F.frames → Disjoint T.sites T'.sites → S.Fits T ψ → S.Fits T' ψ → j (T.D T' ψ) = (frame T).D (frame T') (f.push ψ)

variable {f F V j}

namespace Into

@[simps] def ofHom {W : SteinbergForms.Variety N H (f.Points Q)} {F' : W.Ground} (g : F.Hom F') (small : V.nhd ⊆ f.range) (b : V.bound = S.bound) (n : f ⁻¹' V.nhd = S.nhd)
    {U : _ → _} (mem : ∀ T ∈ F.frames, U T ∈ V.frames) (e : ∀ T ∈ F.frames, f.frame (U T) = g.frame T) : Into f F V g.emb where
  small
  bound_eq := b
  nhd_eq := n
  frame := U
  mem := mem _
  width_eq m := by simpa [← e _ m] using g.width_eq m
  sites_eq m := by simpa [← e _ m] using g.sites_eq m
  frame_translate m x := f.frame_injective (by rw [e _ (F.translate_mem m x), g.frame_translate m, ← e _ m, f.frame_translate]; rfl)
  frame_move m x := f.frame_injective (by rw [e _ (F.move_mem m x), g.frame_move m, ← e _ m]; rfl)
  map_space m := by simpa [← e _ m] using g.map_space m
  map_D m m' d a a' := by simpa [← e _ m, ← e _ m'] using g.map_D m m' d a a'

variable (g : Into f F V j)

@[simps] def comp {W : SteinbergForms.Variety N' G Q'} (e : V.Ext W) {k : PartialFieldEmb F.const N'} (h : ∀ {X : Ω.Sub Unit}, F.const X → k X = e.emb (j X)) : Into f F W k where
  small := e.nhd_eq ▸ g.small
  bound_eq := e.bound_eq.trans g.bound_eq
  nhd_eq := e.nhd_eq ▸ g.nhd_eq
  frame T := e.frame (g.frame T)
  mem m := e.mem (g.mem m)
  width_eq m := (e.width_eq (g.mem m)).trans (g.width_eq m)
  sites_eq m := (e.sites_eq (g.mem m)).trans (g.sites_eq m)
  frame_translate m x := by rw [g.frame_translate m, e.frame_translate (g.mem m)]
  frame_move m x := by rw [g.frame_move m, e.frame_move (g.mem m)]
  map_space m := by rw [h (F.const_space m), g.map_space m, e.space_eq (g.mem m)]
  map_D m m' d a a' := by rw [h (F.const_D m m' d a a'), g.map_D m m' d a a', e.D_eq (g.mem m) (g.mem m') (by rwa [g.sites_eq m, g.sites_eq m'])]

variable [IsRich N]

def hom : F.Hom (f.variety V g.small).ground :=
  ⟨j, (f.frame <| g.frame ·), fun _ => trivial, fun m => ⟨_, g.mem m, rfl⟩, fun m => (g.width_eq m).trans (one_mul _).symm, g.sites_eq,
    fun m x => by simp only [g.frame_translate m, f.frame_translate]; rfl, fun m x => congrArg f.frame (g.frame_move m x), g.map_space,
    fun m m' d a a' => by simpa using g.map_D m m' d a a'⟩

theorem unit_eq {T} (m : T ∈ F.frames) : (g.frame T).unit = T.unit := by simpa [hom] using g.hom.unit_eq m

end Into

variable [IsRich N] (σ : J → SteinbergForms.Frame Ω H P → SteinbergForms.Frame Ω H P) (t : J → G) (e : G → ℝ) (c : (κ ⊕ κ ≃ ι) → ℝ)

variable (f j) in
def Twisted : Prop := ∃ (Q : Type) (_ : MulAction G Q) (V : SteinbergForms.Variety N G Q) (g : Into f F V j), V.Smooth ∧ V.ground.AlwaysObeys e c ∧
  ∀ i, ∀ T ∈ F.frames, σ i T ∈ F.frames ∧ g.frame (σ i T) = (g.frame T).translate (t i)

variable {σ t e c}

theorem Twisted.congr {k : PartialFieldEmb F.const N} (h : Twisted f j σ t e c) (l : ∀ {X : Ω.Sub Unit}, F.const X → j X = k X) : Twisted f k σ t e c :=
  let ⟨Q, _, V, g, h⟩ := h; ⟨Q, _, V, g.comp (.refl V) fun x => (l x).symm, h⟩

theorem Twisted.limit (h : Twisted f j σ t e c) (int : Integrable e) (𝒰 : Ultrafilter I) {τ : I → Scaling H} (φ : ∀ i, F.Hom F (τ i)) (aut : ∀ i, (τ i).aut = .refl _)
    (comm : ∀ i k, ∀ T ∈ F.frames, (φ i).frame (σ k T) = σ k ((φ i).frame T)) : Twisted f (.ulim 𝒰 fun i => j.comp (φ i).emb fun _ _ _ => (φ i).const) σ t e c := by
  obtain ⟨Q, _, V, g, _, h, turn⟩ := h
  have l (_ : I) := V.full_limitOf (all := False)
  obtain ⟨W, like, frames⟩ := exists_limit 𝒰 l (fun _ => V.isFull_full) (τ · |>.scale_pos)
  have := like.like.smooth; have := V.full_like.smooth
  have full : V.full.ground.AlwaysObeys e c := .of_le (F := (Ext.ofFull V).ground V.ground) (Ground.Hom.alwaysObeys (F' := V.ground) (τ := 1)
    ⟨.refl _, fun T => T, fun _ => trivial, by simp, by simp, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, by simp⟩ rfl rfl rfl int h)
      (Ground.le_ground _) (fun _ _ X _ => ⟨X, trivial, rfl⟩) int
  have := (W.exists_frame Width.pos_one).nonempty
  have space {T} (m : T ∈ F.frames) (i) : (g.frame ((φ i).frame T)).space = j ((φ i).emb T.space) := by rw [(φ i).map_space m, g.map_space ((φ i).mem m)]
  choose! U lim width sites using fun T (m : T ∈ F.frames) => Frame.exists_isLim 𝒰 (T := fun i => g.frame ((φ i).frame T)) T.width_pos
    (fun i => (g.width_eq ((φ i).mem m)).trans ((φ i).width_eq m)) T.countable (fun i => ((g.sites_eq ((φ i).mem m)).trans ((φ i).sites_eq m)).le) T.rk_pos
      (.of_forall fun i => by rw [space m, j.rk_eq ((φ i).const (F.const_space m)), (φ i).emb.rk_eq (F.const_space m)])
  have mem {T} (m : T ∈ F.frames) (i) := V.subset_full (g.mem ((φ i).mem m))
  refine ⟨_, _, W, ⟨like.nhd_eq ▸ g.small, like.bound_eq.trans g.bound_eq, like.nhd_eq ▸ g.nhd_eq, U, fun m => frames.ge ⟨_, mem m, lim _ m⟩, width _, sites _,
    fun m x => ?_, fun m x => ?_, fun m => by simp [(lim _ m).space, space m], fun {T T' ψ} m m' d a a' => ?_⟩, ‹_›,
    alwaysObeys_of_limits full int (τ · |>.scale_pos) like.like.smooth like.bound_eq like.nhd_eq W.ground frames.le, fun k T m => ?_⟩
  · exact (lim _ (F.translate_mem m x)).unique (by simpa [Hom.frame_translate _ m, g.frame_translate ((φ _).mem m), aut] using (lim _ m).translate (f x))
      ((sites _ (F.translate_mem m x)).trans (sites _ m).symm)
  · exact (lim _ (F.move_mem m x)).unique (by simpa [Hom.frame_move _ m, g.frame_move ((φ _).mem m)] using (lim _ m).move x)
      (by simp [sites _ m, sites _ (F.move_mem m x)])
  · have wide {T} (m : T ∈ F.frames) (a : S.Fits T ψ) : V.bound • (f.push ψ).peak ≤ (U T).width := by rw [g.bound_eq, width _ m, f.peak_push]; exact a.wide
    have fits {T} (m : T ∈ F.frames) (a : S.Fits T ψ) (i) : S.Fits ((φ i).frame T) ((τ i).app ψ) :=
      ⟨F.subset ((φ i).mem m), by simpa [Scaling.supp_app, aut] using a.small, ((φ i).wide le_rfl m a.toWide).wide⟩
    rw [(lim _ m).D_eq l (lim _ m') (mem m) (mem m') (by rwa [sites _ m, sites _ m']) (wide m a) (wide m' a')]
    refine congrArg (ulim 𝒰) (funext fun i => (congrArg (j ·) ((φ i).map_D m m' d a a')).trans ?_)
    rw [g.map_D ((φ i).mem m) ((φ i).mem m') (((φ i).disjoint m m').2 d) (fits m a i) (fits m' a' i), ← f.push_scale]
    exact congrArg _ (congrArg _ (Cell.ext fun _ _ => by simp [aut, (τ i).scale_pos]; rfl))
  obtain ⟨n, eq⟩ := turn k T m
  refine ⟨n, (lim _ n).unique (by simpa only [comm _ _ _ m, (turn k _ ((φ _).mem m)).2] using (lim _ m).translate (t k)) ?_⟩
  simpa [sites _ n, sites _ m, g.sites_eq n, g.sites_eq m] using congr(($eq).sites)

end SteinbergForms.Definite.Wang.FrameExtension
