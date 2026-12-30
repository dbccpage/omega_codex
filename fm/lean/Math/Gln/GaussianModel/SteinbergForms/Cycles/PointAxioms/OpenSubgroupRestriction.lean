import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.OpenSubgroup
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarProperties
import Gln.GaussianModel.SteinbergForms.Model.Restriction.OpenSubgroupCells02

noncomputable section
namespace SteinbergForms.OpenHom
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Finset
variable {H G : DimGroup} (f : OpenHom H G) {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {P P' V : Type} [MulAction G P] [MulAction G P']
  {S : Variety Ω G P} {S' : Variety Ω' G P'} (n : S.nhd ⊆ f.range)

private theorem family {U : V → _} (h : (f.variety S n).IsFamily U) : ∃ T, S.IsFamily T ∧ (f.frame <| T ·) = U := by
  choose T m e using h.mem; obtain rfl := funext e; exact ⟨T, ⟨m, h.sites⟩, rfl⟩

theorem listed (h : S.Listed) : (f.variety S n).Listed := by
  have small {ψ} (s : (f.variety S n).Small ψ) : S.Small (f.push ψ) := have ⟨g, h, s⟩ := s; ⟨f g, f h, by simpa [variety] using s⟩
  refine ⟨fun {ψ w} s l ε e => ?_, fun {ψ χ w} s l i => ?_, fun {J _ ψ A w} j s p l z => ?_⟩
  · obtain ⟨χ, i, k⟩ := h.upper (w := w) (small s) (by rw [peak_push]; exact l) ε e
    refine ⟨f.pull χ, i.imp fun _ => .imp_right fun l => Cell.le_def.2 fun _ _ m => by simpa using l (f.apply_mem_push.2 m), fun t U a => ?_⟩
    obtain ⟨T, b, rfl⟩ := family f n a.toIsFamily
    simp only [frame_D, push_scale, f.vol_eq]
    have le : f.push (f.pull χ) ≤ χ := Cell.le_def.2 fun _ _ m => by obtain ⟨_, k, rfl⟩ := f.mem_push.1 m; simpa using k
    exact (excess_mono₃ le_rfl (Frame.D_anti _ _ (show t • f.push (f.pull χ) ≤ t • χ by gcongr))).trans (k t T ⟨b, a.pos, a.width⟩)
  · refine ((show Tendsto f.push _ _ from f.map_thin.le).eventually (h.mul (w := w) (small s) (by rw [peak_push]; exact l) 
      (χ := f.push χ) (i.imp fun _ => .imp_right fun l => Cell.le_def.2 fun _ _ m => by obtain ⟨_, k, rfl⟩ := f.mem_push.1 m; simpa using l k))).mono fun A k t U a x => ?_
    obtain ⟨T, b, rfl⟩ := family f n a.toIsFamily
    simpa only [frame_D, frame_K, frame_space, push_scale] using k t T ⟨b, a.pos, a.width⟩ (f.pt x)
  obtain ⟨m, y, k⟩ := h.list j (small s) p (by rw [peak_push]; exact l) (mt f.push_eq_zero.1 z)
  refine ⟨m, (f.pt.symm <| y ·), ((Filter.tendsto_pi.2 fun i => (show Tendsto f.push _ _ from f.map_thin.le).comp (tendsto_eval_pi _ i)).eventually k).mono fun α k t U a => ?_⟩
  obtain ⟨T, b, rfl⟩ := family f n a.toIsFamily
  simpa only [Frame.joint, frame_D, frame_K, frame_space, push_scale, Equiv.apply_symm_apply] using! k t T ⟨b, a.pos, a.width⟩

private theorem mirrors (n' : S'.nhd ⊆ f.range) (l : S'.Like S) : (f.variety S' n').Like (f.variety S n) := ⟨fun a => by
  obtain ⟨T, b, rfl⟩ := family f n' a; obtain ⟨J, M, -⟩ := l.exists_mirror b
  exact ⟨J, { M with
    frame j i := f.frame (M.frame j i)
    nhd_eq j := congrArg (f ⁻¹' ·) (M.nhd_eq j)
    mem j i := ⟨_, M.mem j i, rfl⟩
    D := fun {i k ψ} e x y => by simpa only [frame_D, push_scale] using M.D (ψ := f.push ψ) e (by rwa [peak_push]) (by rwa [peak_push])
    tendsto_rk_inf := by rw [f.vol_eq]; exact M.tendsto_rk_inf }, (·.elim)⟩⟩

instance smooth (S : Variety Ω G P) [s : S.Smooth] (n : S.nhd ⊆ f.range) : (f.variety S n).Smooth := by
  obtain ⟨N, _, _, _, Q, _, S₀, l, o⟩ := s.out
  have k := l.nhd_eq ▸ n
  exact (mirrors f k n l).smooth (s := .of_scalars ⟨f.scalars o.toScalars, f.listed k o.listed⟩)

end SteinbergForms.OpenHom
