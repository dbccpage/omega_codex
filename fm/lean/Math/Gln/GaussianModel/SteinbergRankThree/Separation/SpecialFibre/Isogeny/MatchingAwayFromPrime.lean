import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Isogeny.TranslateDistance
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.CellPackings

noncomputable section
namespace SteinbergRankThree.Separation.Isogeny
open GaussianFoundations Filter Topology

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {P : Val K} {good : Val K → CMPoint → Prop} {y : CMPoint} {ε : ℝ}

variable (𝒞) in
theorem eventually_mean_gap (a R) (p : 0 < ε) : ∃ ρ > 0, ∀ P y y' w μ, size (μ - 1) < ρ → (∀ u, 𝒞.meanGap P R a y y' (w + re u) (w + re u * μ) ≤ ε) →
    ∀ᶠ S in atTop, mean S (fun t => 𝒞.gap P a y y' (w + t) (w + t * μ)) ≤ ε + ε + ε := by
  obtain ⟨r, q, h⟩ := exists_re_mem (𝒞.eventually_gap a p)
  obtain ⟨ρ, z, l⟩ := exists_pos_mul_lt q (3 * |R|)
  refine ⟨ρ, z, fun P y y' w μ s f => (eventually_mean_le 1 R p).mono fun S k => k _ (by fun_prop) (fun _ => 𝒞.abs_gap_le ..) _ fun u => ?_⟩
  refine le_trans (mean_le_add_const fun v b => ?_) (add_le_add (f u) le_rfl)
  have := h (reRight (μ - 1) v) ((norm_reRight_le ..).trans (by nlinarith [size_nonneg (μ - 1), norm_nonneg v])) P y' (w + re u * μ + re v)
  rw [re_reRight, 𝒞.gap_comm, show w + re u * μ + re v + re v * (μ - 1) = w + (re u + re v) * μ by noncomm_ring] at this
  rw [← add_assoc]; exact (𝒞.gap_triangle ..).trans (add_le_add le_rfl this)

theorem drift_le (𝒲 : 𝒞.Windows good) (g : good P y) {a w} {h : Gt}
    (f : ∀ v ∈ ({0, w} : Set Addr), ∀ᶠ S in atTop, mean S (fun t => 𝒞.gap P a y (h⁻¹ • y) (v + t) (v + t * h.1.1)) ≤ ε) :
    𝒞.drift P a y (w * (h⁻¹.1.1 - 1)) ≤ ε + ε := by
  obtain ⟨r, t⟩ := 𝒲.exists_tendsto_gap g a h 0
  have l : r ≤ ε := le_of_tendsto (t 0) (by simpa only [zero_add, add_zero] using f 0 (by simp))
  rw [mul_sub_one]
  refine (le_of_tendsto_of_tendsto (𝒲.tendsto_drift g a _ _) ((t (w * h⁻¹.1.1)).const_add ε) ((f w (by simp)).mono fun S k => ?_)).trans (by linarith)
  refine le_trans (mean_le_add fun v _ => ?_) (add_le_add k le_rfl)
  rw [𝒞.gap_comm P a y _ (w * _ + _)]; simpa [add_mul] using 𝒞.gap_triangle ..

theorem exists_multiples (𝒲 : 𝒞.Windows good) (few : 𝒞.FewPeriods good) {N : ℕ} (z : N ≠ 0) : ∃ A : Finset 𝒞.A, (∀ a ∈ A, ↑(Addr.lattice 1) ⊆ 𝒞.periods a) ∧
    ∃ ε > 0, ∀ R, ∃ ρ > 0, ∀ P y y' (h : Gt), good P y → h • y' = y → size (h.1.1 - 1) < ρ → (∀ a ∈ A, 𝒞.Fits P R ε a y y' h.1.1) →
      ∀ e ∈ Addr.lattice 1, (∀ v ∈ 𝒞.collapsed P y, v * (1 - e) = 0) → (h⁻¹.1.1 - 1) * (1 - e) ∈ Addr.multiples N := by
  classical
  obtain ⟨δ, p, m, m0, few⟩ := few
  obtain ⟨w, wf, we⟩ := exists_nsmul_eq_finite (mul_ne_zero z m0) (addrFinitePart_mem 1)
  obtain ⟨M, M0, wM⟩ := exists_nsmul_mem_lattice one_ne_zero wf
  obtain ⟨F, -, cover⟩ := exists_cosets_lattice M0 1
  choose q hq using exists_nsmul_eq M0
  choose b hb using fun v => 𝒞.affine 𝒞.ruler 1 (q v)
  simp only [Units.val_one, map_one, one_mul] at hb
  refine ⟨F.image b, Finset.forall_mem_image.2 fun f _ v m y s u => by rw [hb, hb, add_right_comm, 𝒞.ruler_add v m], δ / 6, by positivity, fun R => ?_⟩
  obtain ⟨ρ, r, k⟩ := eventually_mean_gap 𝒞 𝒞.ruler R (ε := δ / 6) (by positivity)
  refine ⟨ρ, r, fun P y y' h g x s fits e l c => ?_⟩
  obtain rfl := eq_inv_smul_iff.2 x
  let T := (Addr.lattice 1).comap (nsmulAddMonoidHom M)
  have mem {v} : v ∈ T ↔ M • v ∈ Addr.lattice 1 := AddSubgroup.mem_comap
  replace k (v) (m : v ∈ T) := k P y (h⁻¹ • y) v _ s fun u => by
    obtain ⟨f, i, l⟩ := cover _ (mem.1 m)
    have l : v - q f ∈ Addr.lattice 1 := (nsmul_mem_lattice_iff M0).1 (by rwa [smul_sub, hq, mul_one])
    have e (y u) : 𝒞.val (b f) y 0 u = 𝒞.val 𝒞.ruler y 0 (v + u) := by rw [hb, ← 𝒞.ruler_add _ l]; congr 1; abel
    simpa only [Coords.meanGap, Coords.gap, e, add_assoc] using fits _ (Finset.mem_image_of_mem b i) u
  obtain ⟨v, o, d⟩ := few P y g (T.map (.mulRight (h⁻¹.1.1 - 1)))
    (AddSubgroup.map_le_iff_le_comap.2 fun v m => AddSubgroup.mem_comap.2 <| mem_finite_mul ((nsmul_mem_finite_iff M0).1 (AddSubgroup.mem_inf.1 (mem.1 m)).1) _)
    (fun _ j => by
      obtain ⟨v, m, rfl⟩ := AddSubgroup.mem_map.1 j
      refine ⟨(drift_le 𝒲 g fun u i => k u (by rcases i with rfl | rfl; exacts [zero_mem _, m])).trans (by linarith), fun i => AddSubgroup.mem_map.2 ⟨_, ?_, mul_assoc ..⟩⟩
      rwa [mem, Units.val_zpow_eq_zpow_val, ← val_dil_zpow, dil_mul_comm, ← smul_mul_assoc, mul_dil_mem_lattice, ← mem])
    _ (AddSubgroup.mem_map_of_mem _ (mem.2 wM))
  have := (nsmul_mem_lattice_iff z).2 (sub_mem d (Addr.mul_mem_lattice d l))
  rwa [← mul_one_sub, sub_mul, c v o, sub_zero, AddMonoidHom.mulRight_apply, ← smul_mul_assoc, smul_smul, ← smul_mul_assoc, we, mul_assoc,
    ← addrFinitePart_mul_right, one_mul, mul_one, addrFinitePart_mem_lattice] at this

end SteinbergRankThree.Separation.Isogeny
