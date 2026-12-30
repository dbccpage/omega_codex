import Gln.GaussianModel.SteinbergForms.Lamination.Lists.UpperBounds.RankBounds
import Gln.GaussianModel.SteinbergForms.Lamination.Forests.DiagonalsAndKernels

noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms SteinbergRankThree.Lam Filter Topology Finset SteinbergForms.Lam.Lists
open SteinbergRankThree (AdicField)

theorem Lists.exists_untranslate {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] (T T' : Frame Ω G P) (g h : G) (α : Cell G) :
    ∃ ψ, T.D T' ψ = (T.translate g).D (T'.translate h) α ∧ ψ.area = α.area ∧ ψ.peak = α.peak ∧ ∀ u ∈ ψ.supp, h⁻¹ * u * g ∈ α.supp :=
  ⟨_, (Frame.D_translate ..).symm, by simp [Cell.supp_about_eq, Cell.supp_translate_eq, mul_assoc]⟩

variable [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K]

theorem Lists.isForest_ray {ι : Type} : IsForest (ray (ι := ι)) := ⟨Option.some_injective ι, (·.elim 0 1), by rintro k _ ⟨⟩; exact one_pos⟩

theorem eventually_star_le : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, ∀ (ι : Type) [Fintype ι] (T L) (α : ι → Cell 𝔾),
    (Frames.mk (frames K) b V).IsStar T L α → exc (T.space ⊓ univ.inf fun i => (L i).space) (univ.sup fun i => T.D (L i) (α i)) ≤
      T.unit * 𝔾.vol (T.width + ∑ i, ((L i).width + b • (α i).peak)) * ∏ i, ((L i).unit * (α i).area) := by
  classical
  filter_upwards [eventually_sparse graphSpread] with V v
  filter_upwards [eventually_bound K, eventually_ge_atTop (rate * cost)] with b w c ι _ T L α s
  replace w (F : Framing K) {x j} (l : b * x ≤ rate * F.w j) := (w F l).trans (half_lt_self (F.pos j))
  obtain ⟨F, g, rfl⟩ := s.mem
  choose F' g' e using fun i => (s.fits i).mem
  obtain rfl := funext e
  let T : DisjointFramings K (Option ι) := ⟨(·.elim F F'), by
    rintro (_ | i) (_ | j) n; exacts [(n rfl).elim, s.root j, (s.root i).symm, s.leaves (by simpa using n)]⟩
  choose ψ d a peak supp using fun i => exists_untranslate F.frame (F' i).frame g (g' i) (α i)
  have fits : T.Fits ray ψ := T.fits_of_sparse isForest_ray
    (fun i => (v.translate (g' i)⁻¹ g).mono le_rfl fun u h => (s.fits i).small (supp i u h)) <| by
      rintro (_ | i) j
      exacts [w F (by simpa [ray, Edge.deg, peak] using s.wide j), w (F' i) (by simpa [ray, Edge.deg, peak] using (s.fits i).wide j)]
  refine (excess_mono₃ ?_ (fits.sub_jointKer_le.trans (iSup_le fun i => le_sup_of_le (mem_univ i) ?_))).trans ((excess_jointKer_le_prod_area T ψ).trans ?_)
  · rw [T.space_eq]; exact le_iInf (Option.rec inf_le_left fun i => inf_le_right.trans (inf_le (mem_univ i)))
  · exact (T.sub_ker_graph (Option.some_ne_none i).symm (ψ i)).trans_le (inf_le_right.trans (d i).le)
  simp only [Fintype.prod_option, Fintype.sum_option, Option.elim, T, peak, a,
    Frame.translate_unit, Frame.translate_width, Framing.frame_unit, Framing.frame_width]
  rw [mul_right_comm (cellUnit F.label.toCuts), mul_assoc (_ * _), ← prod_mul_distrib, sum_add_distrib, ← smul_sum, ← smul_sum, smul_add, smul_add, smul_smul, ← add_assoc]
  have p : 0 ≤ ∑ i, (α i).peak := sum_nonneg fun i _ => (α i).peak_nonneg
  have r := rate_pos.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (𝔾.vol_mono (add_nonneg (add_nonneg (smul_nonneg r F.pos.le)
    (smul_nonneg r (sum_nonneg fun i _ => (F' i).pos.le))) (smul_nonneg (by positivity) p)) (add_le_add_right (smul_le_smul_of_nonneg_right c p) _))
    (cellUnit_pos F.label.toCuts).le) (prod_nonneg fun i _ => mul_nonneg (cellUnit_pos (F' i).label.toCuts).le (α i).area_nonneg)

end SteinbergForms.Lam
