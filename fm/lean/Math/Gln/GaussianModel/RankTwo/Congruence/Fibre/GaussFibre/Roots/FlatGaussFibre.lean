import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Roots.FreeCharts
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Multiplicities

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Component Heights Heights.Complete Filter Topology
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} {a b ε : ℝ}

theorem exists_flat_chart [Heights.Complete.Counted 𝓢] {𝓕 : Frames 𝓢} (r : Rules 𝓕) (a0 : 0 < a) (b0 : 0 < b) (e0 : 0 < ε) : ∀ᶠ N in 𝓕.frames a b,
    ∃ C ≤ N.lat, twist (2 * b) N.lat ≤ C ∧ ∃ (d : Chart C) (Y : _), N.toSample₂.Iso Y ∧ d.fibre N.kernel C = Y.map red ∧
      (1 - ε) * (a * b * N.κ) * N.rank ≤ (Y.map red).hull 𝓢.g (a * b * N.κ) := by
  let τ : Kind := ⟨a, b, 0, b⟩
  have v : τ.Valid := ⟨a0, b0, le_rfl, b0.le⟩
  obtain ⟨η, η0, flat⟩ := 𝓕.eventually_complete.1 <| (𝓕.eventually_holds τ (ε := ε * b / 2) (by positivity)).and <|
    𝓕.le_hull' v b0.le (mul_pos a0 b0) (by simpa [τ, density] using 𝓕.le_vol v) (ε := a * b * (ε * b / 2)) (by positivity)
  filter_upwards [flat, 𝓕.eventually_exists v (𝓕.eventually_holds τ η0), tendsto_pair.eventually (r.steady a0 b0)] with N flat ⟨Y₀, _, n, h⟩ steady
  obtain ⟨Y, low, h⟩ : ∃ Y, twist b N.lat ≤ Y ∧ N.Holds 𝓢 0 b (𝓕.colength τ) η Y := by
    have w := h.within
    refine ⟨Y₀ ⊔ twist b N.lat, le_sup_right, sup_le h.le (twist_le _ b0.le), by within, le_of_eq_of_le ?_ h.defect, (n.len_mono le_rfl le_sup_left).trans h.len⟩
    unfold Frame.defect Space.share
    rw [Weight.lenShare_sup_of_le _ fun z => le_sup_of_le_left (by simpa using twist_le N.lat b0.le), Weight.lenShare_sup_of_le _ fun z => le_sup_left]
  obtain ⟨⟨-, le, w, defect, -⟩, hull⟩ := flat Y h
  dsimp only [τ] at le w defect hull n
  have := n.κ_pos; have := n.rank_pos; have := n.hasLim
  obtain ⟨C, i, j, flat, -⟩ := 𝓢.g.exists_flat b (a * b * N.κ) Y N.kernel
  replace j : twist (2 * b) N.lat ≤ C := by grw [← j, ← low, twist_twist, two_mul]
  obtain ⟨d, Z, -, iso, e, same⟩ := exists_free_chart n (i.trans le) ⟨_, j⟩
  refine ⟨C, i.trans le, j, d, Z, iso, ?_, (Samp.Steady.iso steady iso).le_hull_fibre fun s s0 => le_trans ?_ ((flat s s0).trans (same ..).ge)⟩
  · rw [e, Chart.fibre, Chart.leads, inf_of_le_left (act_le_iff.1 d.act.le), fib_lat]
  have share := (div_le_iff₀ n.rank_pos).1 ((n.gauss_le 𝓢 0 b Y).trans defect)
  have cmp := 𝓢.g.lenHull_le_add_kernel (a * b * N.κ) Y (N.vanish fun _ => b + b) (vanish Y N.kernel fun _ => b)
  have : (𝓢.g fun z => len (Y ⊓ vanish Y N.kernel (fun _ => b) z) (N.vanish (fun _ => b + b) z)) ≤ 𝓢.g.lenShare (N.vanish fun _ => b) Y := by
    refine 𝓢.g.mono (fun z => ?_) (bdd_len_of_le (fun _ => inf_le_left) _) (bdd_len ..)
    unfold Space.vanish vanish
    rw [← len_twist b Y _, Hom.map_sup, twist_sub, twist_twist, ← len_sup (twist b Y)]
    exact len_mono (by order) le_rfl
  grw [this, share] at cmp
  rw [Frame.hull, le_div_iff₀ n.unit_pos] at hull
  rw [Weight.hullAt, le_div_iff₀ b0]; linarith

end RankTwoForms.Congruence.Fibre
