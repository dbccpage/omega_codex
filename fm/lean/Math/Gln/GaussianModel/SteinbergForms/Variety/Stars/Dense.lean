import Gln.GaussianModel.SteinbergForms.Variety.Stars.Defs
noncomputable section
namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var)
  {T : Frame Ω G P} {ψ : Cell G}

structure Leaf where
  frame : Frame Ω G P
  cell : Cell G
  mem : frame ∈ v.frames
  fits : S.Fits frame cell
  ne_zero : cell ≠ 0

def exprAt : Class Ω := v.const.toClass.adjoin fun i : v.Leaf => i.frame.K v.pt i.cell

theorem exprAt_of_fits (m : T ∈ v.frames) (w : S.Fits T ψ) : v.exprAt (T.K v.pt ψ) := by
  obtain rfl | z := eq_or_ne ψ 0
  · rw [T.K_zero]; exact Class.le_adjoin _ _ (v.const_space m)
  · exact Class.adjoin_self _ (fun i : v.Leaf => i.frame.K v.pt i.cell) ⟨T, ψ, m, w, z⟩

theorem exprAt_K (m : T ∈ v.frames) (w : S.bound • ψ.peak ≤ T.width) : v.exprAt (T.K v.pt ψ) := by
  obtain ⟨n, φ, g, s, e⟩ := ψ.exists_sup_translate S.nhd_mem
  rw [← e, T.K_finsetSup]
  refine Class.inf _ (Class.le_adjoin _ _ (v.const_space m)) (inf_induction (Class.top _) (fun _ a _ b => Class.inf _ a b) fun i _ => ?_)
  have t := v.translate_mem m (g i)
  exact v.exprAt_of_fits (T := T.translate (g i)) (ψ := φ i) t ⟨v.subset t, (s i).1, (smul_le_smul_of_nonneg_left (s i).2 S.bound_pos.le).trans w⟩

theorem exprAt_le : v.exprAt ≤ v.field.toClass :=
  Class.adjoin_le.2 ⟨fun _ _ _ => SubField.adjoin_const, fun i => v.field_K i.mem _⟩

theorem exists_near_exprAt [IsRich Ω] {ι : Type} [Finite ι] {A : Ω.Sub ι} (a : v.field A) {ε : ℝ} (e : 0 < ε) :
    ∃ B, v.exprAt B ∧ dist A B < ε := by
  let K (i : v.Leaf) := i.frame.K v.pt i.cell
  have l : v.exprAt ≤ (v.const.adjoin K).toClass := Class.adjoin_le.2 ⟨fun _ _ _ => SubField.adjoin_const, v.const.adjoin_self K⟩
  have k : v.const.toClass.adjoin (allCopies K) ≤ v.exprAt :=
    Class.adjoin_le.2 ⟨Class.le_adjoin _ _, fun p => v.exprAt_of_fits (v.move_mem p.2.mem p.1) (p.2.fits.move _)⟩
  obtain ⟨B, b, t⟩ := Class.closure_iff_seq.1 (SubField.adjoin_iff_span.1
    (v.field_le_of_fits (v.const.le_adjoin K) univ_mem (fun T m ψ f _ => l (v.exprAt_of_fits m f)) a))
  obtain ⟨n, h⟩ := (Metric.tendsto_nhds.1 t ε e).exists
  exact ⟨B n, k (b n), by rwa [dist_comm]⟩

end SteinbergForms.Variety.Var
