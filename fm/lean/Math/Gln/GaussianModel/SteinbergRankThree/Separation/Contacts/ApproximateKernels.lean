import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.VanishingDiagonals
import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.KernelGeneration

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology Contact RankTwoForms RankTwoForms.ValuedField

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {R : S.Laws} {T : Frame Ω G P} {χ A : Profile G} {θ δ η ε : ℝ}

theorem Contact.lower_inside (A : Profile G) (p : 0 ≤ δ) (l : δ < η) : (A.lower η).Inside (A.lower δ) :=
  inside_iff.2 ⟨η - δ, sub_pos.2 l, fun g => by simp only [lower_apply]; grind⟩

theorem Contact.eventually_le_right (A : Profile G) (p : 0 < η) : ∀ᶠ u : G in 𝓝 1, ∀ w, A w ≤ A (w * u) + η := by
  filter_upwards [(continuous_inv.tendsto' (1 : G) 1 inv_one).eventually (A.star.eventually_le_add p)] with u h w using by simpa using h w⁻¹

namespace Surface.Var.Pair

theorem Vanishes.excMod_lower_le {p : v.Pair} (h : p.Vanishes χ θ) (t : 0 < θ) (m : T ∈ v.frames) (f : R.Fits T A) (s : tsupport χ ⊆ R.V) (pos : 0 < η)
    (pc : χ.peak ≤ η) (pa : η ≤ A.peak) (l : ∀ u ∈ tsupport χ, ∀ w, A w ≤ A (w * u) + η) :
    excMod θ (p.x (T.K v.pt (A.lower (2 * η)))) (p.y (T.K v.pt (A.lower (5 * η)))) ≤ rk (T.K v.pt (A.lower (2 * η))) - rk (T.K v.pt A) := by
  have third : 0 < η / 3 := by positivity
  refine (eventually_const (f := v.cells)).1 ?_
  filter_upwards [eventually_curry_iff.1 h, v.isCell (9 * R.C * A.peak) T.countable, v.cells_thin (lower_inside (η := 2 * η) A pos.le (by linarith)).inGraphs,
    v.cells_thin (thin_support R.nhds), v.cells_thin (thin_support (eventually_le_right A third)), v.cells_thin (thin_le third)] with c h a i sa near thin
  obtain ⟨d, h, b, j⟩ := (h.and ((v.isCell (9 * R.C * A.peak) (c.1.countable.union T.countable)).and
    (v.cells_thin (lower_inside (δ := 4 * η) (η := 5 * η) A (by linarith) (by linarith)).inGraphs))).exists
  have o := Set.disjoint_union_left.1 b.off
  have fc : R.Fits c.1 A := ⟨f.small, a.wide⟩
  have fd : R.Fits d.1 A := ⟨f.small, b.wide⟩
  have r δ := regular_K m ((f.lower δ).fits m)
  have ca := v.const_D a.mem m a.off.symm ((fc.lower η).fits a.mem) ((f.lower η).fits m)
  have cb := v.const_D b.mem m o.2.symm ((fd.lower (4 * η)).fits b.mem) ((f.lower _).fits m)
  have cc := v.const_D a.mem b.mem o.1 ((fc.of_peak s (pc.trans pa)).fits a.mem) ((fd.of_peak s (pc.trans pa)).fits b.mem)
  have rule := R.triangle (v := v) (T₀ := c.1) (T := d.1) (T' := T) s (f.lower (4 * η)).small (f.lower η).small (pc.trans pa)
    (peak_mono (lower_le_self A _)) (peak_mono (lower_le_self A _))
    (fun u x w y => by rw [lower_eq (by linarith) y]; linarith [l u x w, χ.le_peak u, le_lower (A := A) pos.le (w * u)])
    ⟨by simp [a.mem, b.mem, m], by simp [a.wide, b.wide, f.wide], by simp [o.1, o.2.symm, a.off.symm]⟩
  have key : lat (p.x (c.1.D T (A.lower η))) ≤ sub (p.x (c.1.K v.pt c.2) ⊔ p.y (T.K v.pt (A.lower (5 * η)))) ⊔ ball θ := by
    refine lat_cancel (p.left.on (regular_space b.mem) d.1.on_space) (p.right.on b.regular (d.1.on_K ..))
      (p.left.on (.inl ca) (On.compl (Frame.on_D ..) b.off.symm))
      (On.compl ((On _).sup (On.inl (p.left.on a.regular (c.1.on_K ..))) (On.inr (p.right.on (r _) (T.on_K ..)))) b.off.symm) ?_ ?_
    · rw [p.const (v.const_space b.mem), ← excess_eq_zero₂, (p.right.point red).excess_kernel_of_isValue b.mem b.fits]
      exact (mul_pos d.1.unit_pos (area_pos.2 b.ne)).ne'
    rw [inf_comm]
    refine (p.lat_le (rule.trans le_sup_right) ca (v.const_space b.mem) cc cc cb).trans ?_
    rw [sup_left_idem]
    refine (sup_le_sup h (lat_le_sub_iff.2 (p.right.D_le cb b.regular (r _) o.2.symm j))).trans_eq ?_
    simp only [box, Hom.map_sup]; ac_rfl
  rw [Hom.map_sup, sup_assoc] at key
  have le := p.left.mono a.regular (regular_space a.mem) (by simp)
  have k := mul_excMod_le (p.left.on (regular_space a.mem) c.1.on_space) (p.left.on a.regular (c.1.on_K ..))
    (p.left.on (r (2 * η)) (On.compl (T.on_K ..) a.off.symm)) (p.right.on (r _) (On.compl (T.on_K ..) a.off.symm)) le t (by
      rw [inf_comm, ← sup_inf_assoc_of_le _ le]
      exact le_inf (p.left.D_le ca a.regular (r _) a.off.symm i) (p.left.mono (.inl ca) (regular_space a.mem) (by simp))) key
  have g := p.reduced.le_excess_diagonal_value a.mem m a.off.symm fc f sa (by linarith [peak_le.2 thin]) (lower_le_self A η)
    fun u x w y => by rw [lower_eq pos.le y]; linarith [near x w, thin u]
  rw [p.left.excess_kernel_of_isValue a.mem a.fits, p.left.rk_eq (r _)] at k
  exact le_of_mul_le_mul_left (by linarith) (mul_pos c.1.unit_pos (area_pos.2 a.ne))

variable (v R) in
theorem exists_near (n : A ≠ 0) (e : 0 < ε) : ∃ η > 0, ∃ W ∈ 𝓝 (1 : G), ∀ s > (0 : ℝ), ∀ T ∈ v.frames, R.Fits T (s • A) →
    ∀ {p : v.Pair} {χ θ}, p.Vanishes χ θ → 0 < θ → tsupport χ ⊆ W → χ.peak ≤ s * η →
      excMod θ (p.x (T.K v.pt (s • A))) (p.y (T.K v.pt (s • A))) ≤ ε * (T.unit * (s • A).area) := by
  have := ((tendsto_area_lower A).comp ((continuous_const_mul 5).tendsto' 0 0 (mul_zero _))).eventually_const_le
    (sub_lt_self _ (half_pos (mul_pos e (area_pos.2 n))))
  obtain ⟨η, pos, a, b⟩ := (this.and (eventually_le_nhds (peak_pos.2 n))).exists_gt
  refine ⟨η, pos, _, inter_mem R.nhds (eventually_le_right A pos), fun s q T m f p χ θ h t w c => ?_⟩
  have k := h.excMod_lower_le t m f (w.trans Set.inter_subset_left) (mul_pos q pos) c (by simpa [q.le, q])
    fun u k g => by simpa [q.le, q, ← mul_add] using (w k).2 g
  replace f := f.fits m
  have r δ := regular_K m (f.lower δ)
  have x := excMod_le_add (θ := θ) (p.x (T.K v.pt (s • A))) (p.y (T.K v.pt (s • A))) (p.x (T.K v.pt ((s • A).lower (2 * (s * η)))))
    (p.y (T.K v.pt ((s • A).lower (5 * (s * η)))))
  grw [k, p.right.excess_value_le_of_regular (r _) (regular_K m f), excess_eq_zero₂.2 (p.left.mono (regular_K m f) (r _) (T.K_anti _ (lower_le_self _ _))),
    S.excess_kernel_kernel f _ (lower_le_self _ _), S.rk_K f, S.rk_K (f.lower _)] at x
  have y := area_mono (lower_le_lower (le_refl (s • A)) (by nlinarith : 2 * (s * η) ≤ 5 * (s * η)))
  have z : (s • A).area - ε * (s • A).area / 2 ≤ ((s • A).lower (5 * (s * η))).area := by
    have : (s • A).lower (5 * (s * η)) = s • A.lower (5 * η) := by
      ext; simp only [lower_apply, Divisor.smul_apply, max_eq_left q.le, mul_max_of_nonneg _ _ q.le, mul_sub, mul_zero, mul_left_comm]
    rw [this, area_smul, area_smul]
    linarith [mul_le_mul_of_nonneg_left (show _ ≤ (A.lower (5 * η)).area from a) (sq_nonneg (max s 0))]
  linarith [mul_le_mul_of_nonneg_left y T.unit_pos.le, mul_le_mul_of_nonneg_left z T.unit_pos.le]

end Surface.Var.Pair
end SteinbergRankThree
