import Gln.GaussianModel.SteinbergRankThree.Surface.Ultraproduct
import Gln.GaussianModel.SteinbergRankThree.Surface.Rescaling
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.GroundFieldEmbeddings

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology SteinbergRankThree.Frame

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [Complete K] [IsRich K] {G : HaarGroup} {P Q I : Type} [MulAction G P] [MulAction G Q]
  {𝒰 : Ultrafilter I} {t : I → ℝ} {T T' : I → Frame K G Q} {U U' : Frame (FieldUltrapower 𝒰 K) G (I → Q)}

theorem Frame.IsLim.isCopy (h : IsLim t T U) (h' : IsLim t T' U') (c : ∀ i, (T i).IsCopy (T' i)) (w : U'.width = U.width) : U.IsCopy U' :=
  .of_ultralimit (T := fun i => (T i).rescale (h.pos i)) (U := fun i => (T' i).rescale (h.pos i))
    (.of_forall fun i => (c i).relabel (by simp [(c i).width]) rfl rfl fun _ _ => ⟨_, _, rfl, rfl⟩) (U.countable.mono (Set.iUnion_subset h.sites))
    (U'.countable.mono (Set.iUnion_subset h'.sites)) w h.tendsto_unit h'.tendsto_unit h.space h'.space fun x ψ => ⟨x, fun _ => ψ, h.K .., h'.K ..⟩

theorem Frame.IsLim.exists_original [Countable I] {s : Set (Frame K G Q)} (h : IsLim t T U) (top : Tendsto t 𝒰 atTop) (m : ∀ i, ∃ R ∈ s, R.IsCopy (T i))
    (full : ∃ w, ∀ T ∈ s, w ≤ T.width → ∃ R ∈ s, R.space = ⊤ ∧ R.IsCopy T) : ∃ V, (∃ R, (∀ i, R i ∈ s) ∧ IsLim t R V) ∧ V.IsCopy U := by
  obtain ⟨w, full⟩ := full
  have (i : I) : ∃ R ∈ s, R.IsCopy (T i) ∧ (w ≤ t i * U.width → R.space = ⊤) := by
    obtain ⟨R, m, c⟩ := m i
    rw [← h.width, c.width]
    by_cases l : w ≤ R.width
    · exact (full R m l).imp fun _ k => ⟨k.1, k.2.2.trans c, fun _ => k.2.1⟩
    · exact ⟨R, m, c, (absurd · l)⟩
  choose R m c e using this
  obtain ⟨V, k, v, -⟩ := exists_isLim 𝒰 U.width_pos (fun i => (c i).width.symm.trans (h.width i)) (R := ⋃ i, (R i).sites)
    (Set.countable_iUnion fun _ => countable _) (Set.subset_iUnion fun i => (R i).sites) one_pos
    (((top.atTop_mul_const U.width_pos).eventually_ge_atTop w).mono fun i l => by simp [e i l])
  exact ⟨V, ⟨R, m, k⟩, k.isCopy h c v.symm⟩

theorem Surface.Ground.exists_limit_hom {S : Surface Ω G P} {F : S.Ground} {R : Surface K G Q} (L : Surface (FieldUltrapower 𝒰 K) G (I → Q)) {τ : I → Scaling G}
    (f : ∀ i, F.Hom R.ground (τ i)) (scale : ∀ i, (τ i).scale = t i) (aut : ∀ i g, (τ i).aut g = g) (app : ∀ i ψ, (τ i).app ψ = t i • ψ) (box : R.Boxed)
    (b : S.bound = R.bound) (n : S.nhd = R.nhd) (mem : ∀ T U, (∀ i, T i ∈ R.frames) → IsLim t T U → U ∈ L.frames) :
    ∃ g : F.Hom L.ground, g.emb = .ulim 𝒰 fun i => (f i).emb := by
  have := (L.exists_frame one_pos).nonempty
  choose! U h w s using fun T (m : T ∈ F.frames) => exists_isLim 𝒰 (t := t) T.width_pos (fun i => scale i ▸ (f i).width_eq m) T.countable
    (fun i => ((f i).sites_eq m).le) (mul_pos T.unit_pos (pow_pos T.width_pos 2))
    (.of_forall fun i => by rw [← (f i).map_space m, (f i).emb.rk_eq (F.const_space m), T.rk_space])
  have fits {T ψ} (m : T ∈ F.frames) (a : S.Fits T ψ) (i) := (h T m).fits ((f i).mem m) (n ▸ a.small) (b ▸ (w T m).symm ▸ a.wide)
  refine ⟨⟨_, U, fun _ => trivial, fun m => mem _ _ (fun i => (f i).mem m) (h _ m), fun m => by simp [w _ m], s _, fun m g => ?_, fun m g => ?_,
    fun m => ?_, fun m m' d a a' => ?_⟩, rfl⟩
  · have k := F.translate_mem m g
    exact (h _ k).unique (by simpa [Hom.frame_translate _ m, aut] using (h _ m).translate g) (by simp [s _ k, s _ m])
  · have k := F.move_mem m g
    exact (h _ k).unique (by simpa [Hom.frame_move _ m] using (h _ m).move g) (by simp [s _ k, s _ m])
  · simp [(h _ m).space, Hom.map_space _ m]
  · rw [Scaling.one_app, box.D_eq (h _ m) (h _ m') (by rwa [s _ m, s _ m']) (fits m a) (fits m' a')]
    simp [Hom.map_D _ m m' d a a', app]

end SteinbergRankThree
