import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.RealWindows
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Isogeny.Defs

namespace SteinbergRankThree.Separation.Coords.Windows
open GaussianFoundations Filter Topology
open scoped Pointwise

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {good : Val K → CMPoint → Prop} (W : 𝒞.Windows good) (al : 𝒞.IsAlgebraic) (ch : 𝒞.Charts Unit)
include W al

theorem real : RealWindows ch good := by
  obtain ⟨δ, e, c⟩ := W.clear
  obtain ⟨R, c, h⟩ := (c.and (realWindows_of_clear al ch e)).exists
  exact h _ fun P y g _ => c P y g _

theorem tiny : ∃ δ > 0, ∃ d > 0, ∀ κ, ∃ ρ, ∃ τ > 0, ∀ᶠ R in atTop, ∀ P y, good P y → ∀ r > 0, ∀ g : Addr → ℝ, Continuous g → (∀ u, |g u| ≤ 1) →
    ch.Apart P (fun _ => y) (levelCell 1 r) κ (fun u u' => mean ρ (fun t => g (u' () + t)) + d ≤ mean ρ fun t => g (u () + t)) →
    ∀ a b, (∀ u, |g (re u) - 𝒞.meanGap P R 𝒞.ruler y y (re u * a) (re u * b)| ≤ δ) → size (b - a) < τ → realMat b = realMat a := by
  obtain ⟨δ, e, cl⟩ := W.clear
  have e' : 0 < δ / 8 := by positivity
  obtain ⟨d, d0, flat⟩ := (W.real al ch).flat one_ne_zero e'
  obtain ⟨s, s0, near⟩ := exists_re_mem (𝒞.eventually_meanGap 𝒞.ruler e')
  refine ⟨_, e', d, d0, fun κ => ?_⟩
  obtain ⟨ρ, R₀, flat⟩ := (flat κ 1).exists
  obtain ⟨τ, t0, hτ⟩ := exists_pos_mul_lt s0 (3 * |R₀|)
  refine ⟨ρ, τ, t0, cl.mono fun R cl P y gd r r0 g c bd A a b h lt => ?_⟩
  obtain ⟨m, hm⟩ := flat P y gd r r0 g c bd A
  have k u : |mean R₀ (fun t => g (re u + t)) - mean R₀ fun t => 𝒞.meanGap P R 𝒞.ruler y y ((re u + t) * a) ((re u + t) * a + re u * (b - a))| ≤ δ / 8 + δ / 8 := by
    refine abs_mean_sub_le fun t le => (abs_sub_le ..).trans (add_le_add (map_add re u t ▸ h (u + t)) ((𝒞.abs_meanGap_sub_le ..).trans ?_))
    rw [meanGap_self, zero_add]
    convert near (reRight (b - a) t) (by grw [norm_reRight_le, lt, le]; linarith) P R y _ using 2
    rw [re_reRight]; noncomm_ring
  by_contra ne
  obtain ⟨i, sh⟩ := exists_mem_shell (v := realPart₂ (b - a)) (by rwa [map_sub, sub_ne_zero, Ne, realPart₂_eq_iff])
  have eq : re (realPart₂ (dil ^ i).1.1) * (b - a) = re (dilRe i (realPart₂ (b - a))) := by rw [← re_reRight, ← realPart₂_mul_right, dil_mul_comm, realPart₂_mul_dil]
  generalize realPart₂ (dil ^ i).1.1 = u at eq
  have big : δ ≤ mean R₀ fun t => 𝒞.meanGap P R 𝒞.ruler y y ((re u + t) * a) ((re u + t) * a + re u * (b - a)) := le_mean fun _ _ => eq ▸ cl P y gd _ _ sh
  have k0 := k 0
  have m0 := hm R₀ le_rfl 0
  simp only [map_zero, zero_mul, add_zero, meanGap_self, mean_const] at k0 m0
  linarith [abs_le.1 (k u), abs_le.1 k0, abs_le.1 m0, abs_le.1 (hm R₀ le_rfl u)]

include ch in
theorem tiny_plain : ∃ δ > 0, ∃ r > 0, ∀ᶠ R in atTop, ∀ P y, good P y → ∀ (a b : Gt) (m : Addr), a • y = y → IsLevelPreservingDegreeLeDouble a → IsLevelPreservingDegreeLeDouble b →
    (∀ u, 𝒞.meanGap P R 𝒞.ruler y (b⁻¹ • y) (re u * m) (re u * b.1.1) ≤ δ) → size (m - a.1.1) < r → realMat m = realMat a.1.1 := by
  obtain ⟨δ, e, d, d0, h⟩ := W.tiny al ch
  obtain ⟨C, V, hV, test⟩ := ch.apart_spread al d0
  obtain ⟨ρ, τ, t0, h⟩ := h (C * 2)
  refine ⟨δ, e, τ, t0, ?_⟩
  filter_upwards [h, test] with R h test P y gd a b m fx ca cb fit
  have c : ∀ j, IsLevelPreservingDegreeLeDouble (![a, b] j) := Fin.forall_fin_two.2 ⟨ca, cb⟩
  obtain ⟨r, hr, r0⟩ := ((eventually_all.2 fun j => eventually_levelCell_mul hV (![a, b] j).1.1).and self_mem_nhdsWithin).exists
  have A := test P (fun _ => y) (levelCell 1 r) 2 ρ (fun j => ⟨(), 𝒞.ruler, ![a, b] j, 0, 0⟩) zero_le_two
    (fun j => ⟨rfl, hr j _ _ fun v m => 𝒞.ruler_add _ ((c j).level v m)⟩) fun i _ => by
      simpa [Letter.degree] using inv_le_of_inv_le₀ two_pos (c i).degree
  refine h P y gd r r0 (fun u => 𝒞.meanGap P R 𝒞.ruler y (b⁻¹ • y) (u * a.1.1) (u * b.1.1)) (by fun_prop) (fun _ => 𝒞.abs_meanGap_le ..)
    (by simpa [Gauge.spread, Letter.val, meanGap, gap, inv_smul_eq_iff.2 fx.symm] using A) _ _ fun u => le_trans ?_ (fit u)
  refine abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (𝒞.meanGap_triangle ..), ?_⟩
  exact (sub_le_iff_le_add'.2 (𝒞.meanGap_triangle ..)).trans_eq (𝒞.meanGap_comm ..)

end SteinbergRankThree.Separation.Coords.Windows
