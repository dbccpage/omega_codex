import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.GenericPoints

noncomputable section
namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : HaarGroup} {P P' Q : Type} [MulAction G P] [MulAction G P']
  {S : Surface Ω G P} {S' : Surface Ω' G P'}

theorem Ext.injOn_frames (e : S.Ext S') : S.frames.InjOn e.frame := fun T m U n h => by
  refine Frame.ext (e.emb.eq_iff.1 ?_) (funext₂ fun x ψ => e.emb.eq_iff.1 ?_) ?_ ?_ ?_
  · rw [← e.space_eq m, h, e.space_eq n]
  · rw [← e.K_eq m, h, e.K_eq n]
  · rw [← e.width_eq m, h, e.width_eq n]
  · rw [← e.unit_eq m, h, e.unit_eq n]
  · rw [← e.sites_eq m, h, e.sites_eq n]

theorem Ground.Independent.map_ext [IsRich Ω'] {F : S.Ground} {z} (h : F.Independent z) (e : S.Ext S') : (e.ground F).Independent (e.pt ∘ z) := fun n =>
  have ⟨_, l, g, r⟩ := h n; ⟨_, e.ground_mono l, e.generic_iff.2 g, fun m a => e.rational_iff.2 (r m a)⟩

theorem exists_independent_limits [IsRich Ω] {l : Filter Q} [l.NeBot] [Unbounded l] {π : Q → P} (h : Tendsto π l S.generic) :
    ∃ (𝒰 : Ultrafilter (ℕ → Q)) (S' : Surface (FieldUltrapower 𝒰 Ω) G ((ℕ → Q) → P)) (e : S.Ext S'), Unbounded 𝒰.toFilter ∧ e.emb = udiag 𝒰 Ω ∧
      (∀ T x ψ, (e.frame T).K x ψ = ulim 𝒰 fun i => T.K (x i) ψ) ∧ (e.ground S.ground).Independent fun n x => π (x n) := by
  obtain ⟨𝒰, u⟩ := exists_power l
  obtain ⟨S', e, emb, -, -, K⟩ := S.exists_ultrapower₄ 𝒰
  refine ⟨𝒰, S', e, .of_tendsto (l' := l) (f := (· 0)) fun s m => u 0 (fun _ => s) fun _ => m, emb, K, fun n => ?_⟩
  obtain ⟨j, hj⟩ := FieldUltraproduct.exists_reindex (𝒰 := 𝒰.map fun x (i : Fin n) => x i) (𝒱 := 𝒰) (fun _ => Ω) tendsto_map
  have l : (e.ground S.ground).const ≤ j.range := e.emb.range_le.2 fun _ _ X => ⟨udiag _ Ω X, trivial, by simpa [emb] using hj fun _ => X⟩
  have lim {I : Type} (T : Frame Ω G P) (x : I → P) (ψ) : HasLim fun i => T.K (x i) ψ := .of_on T.countable fun _ => T.on_K ..
  refine ⟨_, Ground.le_enlarge _ _ l j.rich_range, Ground.generic_iff.2 ?_, ?_⟩
  · rintro k U ψ _ f ⟨X, -, rfl⟩ y
    choose T m r using fun i => (f i).1
    obtain rfl := funext r
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    have := HasLim.comp X fun (x : ℕ → Q) (i : Fin n) => x i
    have t (y : (ℕ → Q) → P) : Tendsto (fun x => exc (Frame.block T ψ (y x)) (X (x ·))) 𝒰
        (𝓝 (exc (Frame.block (fun i => e.frame (T i)) ψ y) (j (ulim _ X)))) := by
      simpa [hj, Frame.block, K] using tendsto_exc_ultralimit 𝒰 (fun x => pi fun i => (T i).K (y x) (ψ i)) fun x => X (x ·)
    refine le_of_forall_pos_le_add fun ε p => le_of_tendsto_of_tendsto (t y) ((t _).add_const ε) ?_
    refine (u n (fun a => π ⁻¹' {x | ∀ y, exc (Frame.block T ψ y) (X a) ≤ exc (Frame.block T ψ x) (X a) + ε}) fun a => h ?_).mono fun x h => h _
    exact mem_iInf_of_mem k <| mem_iInf_of_mem T <| mem_iInf_of_mem ψ <| mem_iInf_of_mem (fun i => (e.fits_iff (m i)).1 (f i).2) <|
      mem_iInf_of_mem (X a) <| mem_iInf_of_mem ε <| mem_iInf_of_mem p (mem_principal_self _)
  · rintro m a _ ⟨T, -, rfl⟩ ψ
    exact ⟨ulim _ fun x => T.K (π (x ⟨m, a⟩)) ψ, trivial, by simp [hj, K]⟩

end SteinbergRankThree.Surface
