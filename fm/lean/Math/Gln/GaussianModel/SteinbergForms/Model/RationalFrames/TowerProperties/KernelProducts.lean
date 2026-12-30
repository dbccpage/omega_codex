import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.WideFrameTransport
import Gln.GaussianModel.SteinbergForms.Model.Restriction.Variety

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell

variable {H G : DimGroup} {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {P P' : Type} [MulAction G P] [MulAction G P']
  {S : Variety Ω G P} {S' : Variety Ω' G P'}

theorem Variety.Var.multiplies [IsRich Ω] [S.Generating] (v : S.Var) {T T' α} {t : Width} {f g : Profile G} (m : T ∈ v.frames) (m' : T' ∈ v.frames)
    (p : t.Pos) (a : S.Fits T α) (a' : S.Fits T' α) (c : S.Fits T (t • cube (f + g))) (d : Disjoint T.sites T'.sites)
    (room : ∀ u ∈ α.supp, ∀ w ∈ α.supp, (u⁻¹ * w, (7 : ℝ) • α.peak) ∈ t • cube g) :
    T.K v.pt (t • cube (f + g)) ⊓ T'.space ≤ T.D T' α ⊔ T.K v.pt (t • cube f) ⊓ T'.K v.pt α := by
  refine v.generic.generatesAt m m' c a' a a' d (scale_mono _ (cube_mono le_self_add)) fun u w x y b k => ?_
  have r := room _ x _ y
  rw [inv_mul_cancel_left, mem_scale_cube p] at r
  rw [sup_idem, mem_scale_cube p]
  have l (i) : 0 ≤ b i ∧ b i ≤ t i * f u := by
    obtain rfl | k := k
    exacts [⟨le_rfl, mul_nonneg (p i).le (f.nonneg u)⟩, ((mem_scale_cube p).1 k).imp (· i |>.le) (· i |>.le)]
  exact ⟨fun i => add_pos_of_nonneg_of_pos (l i).1 (r.1 i), fun i => (add_lt_add_of_le_of_lt (l i).2 (r.2 i)).trans_eq (mul_add ..).symm⟩

namespace OpenHom
variable (f : OpenHom H G) (n : S.nhd ⊆ f.range)

theorem variety_like (n' : S'.nhd ⊆ f.range) (h : S.Like S') : (f.variety S n).Like (f.variety S' n') := ⟨fun {_ _ U} u => by
  choose T m e using u.mem
  obtain rfl := funext e
  obtain ⟨J, M, -⟩ := h.exists_mirror ⟨m, u.sites⟩
  exact ⟨J, { M with
    frame j i := f.frame (M.frame j i)
    nhd_eq j := congrArg (f ⁻¹' ·) (M.nhd_eq j)
    mem j i := ⟨_, M.mem j i, rfl⟩
    D {_ _ ψ} d a b := by
      simpa only [frame_D, push_scale] using M.D (ψ := f.push ψ) d (by rwa [peak_push]) (by rwa [peak_push])
    tendsto_rk_inf p := f.vol_eq ▸ M.tendsto_rk_inf p }, nofun⟩⟩

instance generating [s : S.Generating] : (f.variety S n).Generating := by
  obtain ⟨_, _, _, r, _, _, S₀, l, h⟩ := s.out
  refine ⟨_, _, _, r, _, _, _, f.variety_like n (l.nhd_eq ▸ n) l, fun x U U' A B C α _ _ c b a a' d le room => ?_⟩
  obtain ⟨⟨T, m, rfl⟩, T', m', rfl⟩ := And.intro c.mem b.mem
  have fits {T ψ} (m : T ∈ S₀.frames) (a : (f.frames S₀.toFrames).Fits (f.frame T) ψ) : S₀.Fits T (f.push ψ) :=
    ⟨m, by simpa using a.small, by simpa using a.wide⟩
  rw [frame_D]
  refine h (f.pt x) trivial trivial (fits m c) (fits m' b) (fits m a) (fits m' a') d (f.push_mono le) fun u _ y z b k => ?_
  rw [supp_push] at y z
  obtain ⟨⟨v, i, rfl⟩, w, j, e⟩ := And.intro y z
  obtain rfl : f (v⁻¹ * w) = u := by simp [e]
  rw [apply_mem_push] at k
  rw [apply_mem_push, peak_push, peak_push]
  exact room _ v i (by rwa [mul_inv_cancel_left]) b k

end OpenHom

end SteinbergForms
