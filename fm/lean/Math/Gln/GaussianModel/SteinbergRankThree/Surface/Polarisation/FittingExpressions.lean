import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.Defs
noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {U : Level G}
  {T : Frame Ω G P} {ψ : Profile G}

structure Leaf (U : Level G) where
  frame : Frame Ω G P
  profile : Profile G
  mem : frame ∈ v.frames
  fits : S.Fits frame profile
  fixes : U.Fixes profile
  ne_zero : profile ≠ 0

def exprAt (U : Level G) : Class Ω := v.const.toClass.adjoin fun i : v.Leaf U => i.frame.K v.pt i.profile

theorem exprAt_of_fits (m : T ∈ v.frames) (f : U.Fixes ψ) (w : S.Fits T ψ) : v.exprAt U (T.K v.pt ψ) := by
  obtain rfl | z := eq_or_ne ψ 0
  · rw [T.K_zero]; exact Class.le_adjoin _ _ (v.const_space m)
  · exact Class.adjoin_self _ (fun i : v.Leaf U => i.frame.K v.pt i.profile) ⟨T, ψ, m, w, f, z⟩

theorem exprAt_K (u : S.nhd ∈ 𝓝ˢ (U : Set G)) (m : T ∈ v.frames) (f : U.Fixes ψ) (w : S.bound * ψ.peak ≤ T.width) : v.exprAt U (T.K v.pt ψ) := by
  obtain ⟨χ, x, sm, -, one, -⟩ := U.exists_flat u one_pos
  obtain ⟨s, -, c⟩ := ψ.hasCompactSupport.elim_nhds_subcover (fun g => {h | χ (g⁻¹ * h) = 1}) fun g _ =>
    ((continuous_const_mul g⁻¹).tendsto' g 1 (inv_mul_cancel g)).eventually (one.filter_mono (nhds_le_nhdsSet (one_mem U)))
  have e : (s.sup fun g => g • (g⁻¹ • ψ ⊓ ψ.peak • χ)) = ψ := by
    refine le_antisymm (Finset.sup_le fun g _ => Divisor.le_def.2 (by simp)) (Divisor.le_def.2 fun h => ?_)
    by_cases z : ψ h = 0
    · simp [z]
    obtain ⟨g, k, (e : _ = _)⟩ := Set.mem_iUnion₂.1 (c (subset_tsupport _ z))
    exact le_trans (by simp [e, ψ.le_peak]) (Divisor.le_def.1 (le_sup k) h)
  rw [← e, T.K_finsetSup]
  refine Class.inf _ (Class.le_adjoin _ _ (v.const_space m)) (inf_induction (Class.top _) (fun _ a _ b => Class.inf _ a b) fun g _ => ?_)
  rw [← T.translate_K]
  refine v.exprAt_of_fits (v.translate_mem m g) ((f.translate _).inf (x.smul _)) ⟨v.subset (v.translate_mem m g), ?_, ?_⟩
  · exact (Divisor.tsupport_subset inf_le_right).trans ((χ.tsupport_smul_subset _).trans sm)
  · have := S.bound_pos; grw [inf_le_left]; simpa

theorem exprAt_le (U : Level G) : v.exprAt U ≤ (v.fieldAt U).toClass :=
  Class.adjoin_le.2 ⟨fun _ _ _ => SubField.adjoin_const, fun i => (Sys.over_sys.1 (v.over_pad_at i.mem i.fits i.ne_zero i.fixes)).2.1⟩

theorem exists_near_exprAt [IsRich Ω] (u : S.nhd ∈ 𝓝ˢ (U : Set G)) {ι : Type} [Finite ι] {A : Ω.Sub ι} (a : v.fieldAt U A) {ε : ℝ} (e : 0 < ε) :
    ∃ B, v.exprAt U B ∧ dist A B < ε := by
  let K (i : v.Leaf U) := i.frame.K v.pt i.profile
  have l : v.exprAt U ≤ (v.const.adjoin K).toClass := Class.adjoin_le.2 ⟨fun _ _ _ => SubField.adjoin_const, v.const.adjoin_self K⟩
  have k : v.const.toClass.adjoin (allCopies K) ≤ v.exprAt U :=
    Class.adjoin_le.2 ⟨Class.le_adjoin _ _, fun p => v.exprAt_of_fits (v.move_mem p.2.mem p.1) p.2.fixes (p.2.fits.move _)⟩
  obtain ⟨B, b, t⟩ := Class.closure_iff_seq.1 (SubField.adjoin_iff_span.1
    (v.fieldAt_le_of_fits (v.const.le_adjoin K) u u (fun T m ψ f x _ => l (v.exprAt_of_fits m x f)) a))
  obtain ⟨n, h⟩ := (Metric.tendsto_nhds.1 t ε e).exists
  exact ⟨B n, k (b n), by rwa [dist_comm]⟩

end SteinbergRankThree.Surface.Var
