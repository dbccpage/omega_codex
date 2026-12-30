import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Isogeny.TranslateDistance
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.SeparatingCharts
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.UniformRank

namespace SteinbergRankThree.Separation.Coords
open GaussianFoundations Lin.Sub Filter Topology
open scoped Pointwise

private theorem excess_single₂ {L : Lin} [Ranked L] (X Y : L.Sub Unit) :
    exc (pi fun _ : Unit => X) (pi fun _ : Unit => Y) = (dist X Y + (rk X - rk Y)) / 2 := by
  have e : ((pi fun _ : Unit => X) ⊓ pi fun _ => Y) = pi fun _ => X ⊓ Y := by ext; simp [forall_and]
  simp only [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, e, rk_pi, Fintype.sum_unique, inf_comm Y]; ring

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {P : Val K} {good : Val K → CMPoint → Prop} {y : CMPoint}
  (al : 𝒞.IsAlgebraic) (ch : 𝒞.Charts Unit) (𝒲 : 𝒞.Windows good)
include al 𝒲

theorem exists_gauge_drift (o : good P y) (a) {g : Gt} (f : g • y = y) {δ η : ℝ} (d : 0 < δ) (e : 0 < η) : ∃ Γ : 𝒞.Gauge Unit Unit,
    Γ.letter = (fun _ => { side := (), coord := a, isogeny := g }) ∧ Γ.Even (fun _ => y) η ∧ ∀ w, 4 * δ ≤ 𝒞.drift P a y w → ∀ u, ∃ Y, Continuous Y ∧
      ∀ u', 𝒞.drift P a y (w + (u () - u' ()) * g.1.1) < δ → Γ.result P (fun _ => y) Y u' + δ ≤ Γ.result P (fun _ => y) Y u := by
  have d' : 0 < δ / 4 := by positivity
  obtain ⟨R, ev, r, dr⟩ := ((al.eventually_even Unit (fun _ : Unit => a) e).and ((al.eventually_rk a d').and (𝒲.eventually_drift a d'))).exists
  let Γ : 𝒞.Gauge Unit Unit := ⟨fun _ => { side := (), coord := a, isogeny := g }, R, 0⟩
  let Y (z v : Addr) := pi fun _ : Unit => P.red (𝒞.val a y 0 (z + v))
  have k (u z) : |2 * Γ.result P (fun _ => y) (Y z) u - 𝒞.drift P a y (z - u () * g.1.1)| ≤ δ / 2 := by
    have s := abs_le.1 (dr P y o (u () * g.1.1) z)
    simp only [Gauge.result, Γ, Y, Letter.val, mean_zero, add_zero, inv_smul_eq_iff.2 f.symm, excess_single₂, P.rk_red, mean_div, meanGap, gap] at s ⊢
    rw [mean_add, mean_sub, abs_le]
    constructor <;> linarith [r y 0 z (u () * g.1.1), r y 0 (u () * g.1.1) z]
  refine ⟨Γ, rfl, ev _ _ _ fun _ => rfl, fun w l u => ⟨Y (w + u () * g.1.1), by fun_prop, fun u' s => ?_⟩⟩
  have A := abs_le.1 (k u (w + u () * g.1.1))
  have B := abs_le.1 (k u' (w + u () * g.1.1))
  rw [add_sub_cancel_right] at A
  rw [add_sub_assoc, ← sub_mul] at B
  linarith

theorem apart_drift (a) {δ : ℝ} (d : 0 < δ) : ∃ C > 0, ∃ V ∈ 𝓝 (0 : Addr), ∀ P y, good P y → ∀ g : Gt, g • y = y →
    ∀ c, (∀ v ∈ c, v * g.1.1 ∈ V + 𝒞.periods a) → ∀ w, 4 * δ ≤ 𝒞.drift P a y w →
      ch.Apart P (fun _ => y) c (C * (modulus g.1)⁻¹) fun u u' => 𝒞.drift P a y (w + (u () - u' ()) * g.1.1) < δ := by
  obtain ⟨η, e, C, p, V, n, h⟩ := ch.test (fun _ : Unit => a) d
  refine ⟨C, p, V, n, fun P y o g f c m w l => ?_⟩
  obtain ⟨Γ, e, ev, k⟩ := exists_gauge_drift al 𝒲 o a f d e
  exact .of_sep (h P _ c _ Γ ev (inv_pos.2 (modulus_pos _)).le (by rw [e]; exact fun _ => ⟨rfl, m⟩) (by simp [e, Letter.degree])) (k w l)

theorem apart_digit_drift : ∃ δ > 0, ∃ C > 0, ∃ r > 0, r ≤ 1 ∧ ∀ P y, good P y → ∀ k : ℤ, ch.Apart P (fun _ => y) (dilSet k (levelCell 1 r)) (C * dilRatio ^ k)
    fun u u' => ∃ v ∈ shell, 𝒞.drift P 𝒞.ruler y (re v + (u () - u' ()) * (dil ^ k).1.1) ≤ δ := by
  obtain ⟨δ, d, cl⟩ := 𝒲.clear
  obtain ⟨C, p, V, n, h⟩ := apart_drift al ch 𝒲 𝒞.ruler (δ := δ / 4) (by positivity)
  obtain ⟨r, q, l, s⟩ := exists_levelCell_subset_add n
  have d' : 0 < δ / 10 := by positivity
  obtain ⟨ρ, z, e⟩ := exists_re_mem (𝒞.eventually_meanGap 𝒞.ruler d')
  obtain ⟨F, m, cov⟩ := isCompact_shell.elim_nhds_subcover (Metric.closedBall · ρ) fun v _ => Metric.closedBall_mem_nhds v z
  refine ⟨_, d', (F.card + 1) * C, by positivity, r, q, l, fun P y o k => ?_⟩
  have A (v) (i : v ∈ F) := h P y o (dil ^ k) (by simp) (dilSet k (levelCell 1 r)) (fun u m => Set.add_subset_add_left 𝒞.ruler_add (s 1 m)) (re v) (by
    have := ge_of_tendsto (𝒲.tendsto_drift o 𝒞.ruler 0 (0 + re v)) (cl.mono fun R h => h P y o 0 v (m v i))
    rw [zero_add, sub_zero] at this; linarith)
  refine (Charts.Apart.sum F A).mono le_rfl ?_ fun u u' ⟨v, i, b⟩ => ?_
  · have := dilRatio_pos
    rw [modulus_dil_zpow, inv_inv, Finset.sum_const, nsmul_eq_mul, mul_assoc]; gcongr; simp
  obtain ⟨w, f, i⟩ := Set.mem_iUnion₂.1 (cov i)
  have a := le_of_tendsto' (𝒲.tendsto_drift o 𝒞.ruler (0 + re (v - w)) 0) fun R => e _ (mem_closedBall_iff_norm.1 i) P R y 0
  refine ⟨w, f, lt_of_le_of_lt (le_trans (le_of_eq ?_) ((𝒲.drift_add_le o _ _ _).trans (add_le_add a b))) (by linarith)⟩
  congr 1; rw [map_sub]; abel

variable (o : good P y)
include o

omit al in
theorem exists_level_drift {S : Set Addr} (c : IsCompact S) (h : ∀ w ∈ S, w ∈ Addr.finite ∧ w ∉ 𝒞.collapsed P y) : ∃ N ≠ 0, ∀ w ∈ S,
    ∃ (a : _) (g : Gt), g • y = y ∧ 0 < 𝒞.drift P a y (w * g.1.1) ∧ ∀ v ∈ Addr.lattice N, v * g.1.1 ∈ 𝒞.periods a := by
  obtain ⟨n, k⟩ := c.elim_directed_cover (fun n : ℕ => ⋃ (a) (g : Gt) (_ : g • y = y ∧ ∀ v ∈ Addr.lattice n.factorial, v * g.1.1 ∈ 𝒞.periods a),
      {w | 0 < 𝒞.drift P a y (w * g.1.1)})
    (fun _ => isOpen_iUnion fun a => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_lt continuous_const ((𝒲.continuous_drift o a).comp (by fun_prop)))
    (fun w m => by
      obtain ⟨a, g, f, p⟩ : ∃ (a : _) (g : Gt), g • y = y ∧ 0 < 𝒞.drift P a y (w * g.1.1) := by
        by_contra! k
        exact (h w m).2 ⟨(h w m).1, fun a g f => (k a g f).antisymm (𝒲.drift_nonneg o ..)⟩
      obtain ⟨M, z, l⟩ := 𝒞.periodic a
      obtain ⟨N, z, k⟩ := exists_lattice_mul z 1 g.1.1
      simp only [Set.mem_iUnion, one_mul] at k ⊢
      exact ⟨N, a, g, ⟨f, fun v m => l _ (k v (lattice_le (Nat.dvd_factorial z.bot_lt le_rfl) m))⟩, p⟩)
    (Monotone.directed_le fun _ _ l => Set.iUnion₂_mono fun _ _ => Set.iUnion_subset_iUnion_const <|
      And.imp_right fun k v m => k v (lattice_le (Nat.factorial_dvd_factorial l) m))
  refine ⟨_, n.factorial_ne_zero, fun w m => ?_⟩
  obtain ⟨a, g, ⟨f, l⟩, p⟩ := by simpa only [Set.mem_iUnion] using k m
  exact ⟨a, g, f, p, l⟩

theorem apart_coset {w} (f : w ∈ Addr.finite) (h : ∀ v ∈ Addr.lattice 1, w + v ∉ 𝒞.collapsed P y) (r) :
    ∃ κ, ∀ᶠ k in atBot, ch.Apart P (fun _ => y) (dilSet k (levelCell 1 r)) κ fun u u' => u' () - u () = w := by
  obtain ⟨N, z, k⟩ := exists_level_drift 𝒲 o ((Addr.isCompact_lattice (N := 1)).image (continuous_const_add w))
    (Set.forall_mem_image.2 fun v m => ⟨add_mem f m.1, h v m⟩)
  obtain ⟨F, m, t⟩ := exists_tiles z 1
  obtain ⟨κ, V, n, b⟩ := ch.tiles (P := P) (y := fun _ => y) F (Addr.lattice N) (R := fun u s => ∀ u' ∈ s, u' () - u () = w) fun v v' i => by
    obtain ⟨a, g, f, p, l⟩ := k _ (Set.mem_image_of_mem _ (sub_mem (m _ (i ()).2) (m _ (i ()).1)))
    have d := div_pos p four_pos
    refine ⟨Unit, inferInstance, fun _ => { side := (), coord := a, isogeny := g }, fun _ => l, _, d, fun η e => ?_⟩
    obtain ⟨Γ, e, ev, k⟩ := exists_gauge_drift al 𝒲 o a f d e
    refine ⟨Γ, e, ev, fun u s q => (k ((w + (v' () - v ())) * g.1.1) (by linarith) (u + v)).imp fun Y => And.imp_right fun k u' j => k _ ?_⟩
    rwa [← add_mul, show w + (v' () - v ()) + _ = 0 by simp only [← q u' j, Pi.add_apply]; abel, zero_mul, 𝒲.drift_period o (𝒞.zero_mem_periods a)]
  obtain ⟨s, p, -, l⟩ := exists_levelCell_subset_add n
  exact ⟨κ, (eventually_dilSet_subset r p).mono fun k i => Charts.Apart.mono b
    ((i 1).trans (.trans (by simpa using t 0 s) (Set.add_subset_add_left (l N)))) le_rfl fun _ _ => id⟩

end SteinbergRankThree.Separation.Coords
