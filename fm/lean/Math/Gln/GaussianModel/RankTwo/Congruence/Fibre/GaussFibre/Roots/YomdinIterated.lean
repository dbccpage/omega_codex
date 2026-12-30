import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Defs
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Roots.YomdinNewton

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Samp Finset Filter Topology
open RankTwoForms.Congruence.Count hiding cube

instance : Roots := by
  refine ⟨fun {k e} k0 e0 => ?_⟩
  let c := yield (k ^ 2) (second k) (third k) id 0 + yield (k ^ 2) (first k) (fun j => second k (j + 1)) id 0
  have : ∀ᶠ θ in 𝓝 (0 : ℝ), 2 * ((1 + θ ^ 2 / 2) / (1 - θ)) + 2 * θ * c + (1 + θ ^ 2 / 2) < 3 + e :=
    ContinuousAt.eventually_lt (by fun_prop (disch := simp)) continuousAt_const (by norm_num [e0])
  obtain ⟨θ, small, θ0, θ1⟩ := ((this.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨Λ, Λ0, Λk, big⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (k : ℝ)).and (eventually_ge_atTop ((1 + θ ^ 2 / 2) / (θ ^ 2 / 2))))).exists
  rw [div_le_iff₀ (by positivity)] at big
  refine ⟨θ ^ 2 / 2, by positivity, Λ, Λ0, ?_⟩
  intro K _ _ _ P w _ A _ E J R V W N x v v' n κ α B ν j r rank hV hW hN x0 n0 κ0 α0 B0 ν0 wears top flat two
  have v0 := hV.pos; have v0' := hW.pos; have := sub_pos.2 θ1
  have whole : (sampledSystem₂ E A).HasRank w x := .of_forall (by simpa)
  have once := Spends.add_le (η := θ ^ 2 * (x * v)) (d := (1 + θ ^ 2 / 2) / α * x)
    (wears.2.mono (by simp [whole.mean_eq]) (by rw [(whole.mul (.of_forall hV.rank)).mean_eq, Weight.IsMean.mass_eq, one_mul]; gcongr; nlinarith)) j r
    (fun d h => h.yield_le hV.size hV.rank (k := k ^ 2) (strictMono_second k0) (by simp [second]) (fun _ l => third_nonneg' (mem_range.2 l)) θ1 θ0 x0 v0 κ0 α0)
    (fun d h => h.yield_le hV.size hV.rank (k := k ^ 2) (strictMono_second k0) (by simp [second]) (fun _ l => third_nonneg' (mem_range.2 l)) θ1 θ0 x0 v0 κ0 α0)
  rw [← mul_add, ← le_div_iff₀' (by positivity), show (1 + θ ^ 2 / 2) / α * x / ((1 - θ) * (x / α)) = (1 + θ ^ 2 / 2) / (1 - θ) by field_simp] at once
  have piece (X : Samp K P) (l : ∀ z, X.rank z ≤ x) (hi : (X * V * N).hull w (Λ * ν) ≤ (1 + θ ^ 2 / 2) * ν * (x * v * n)) :
      cube k (scaled w X κ x) ≤ yield (k ^ 2) (second k) (third k) (scaled w X κ x) (scaled w (X * V) (κ * α) (x * v)) +
        θ * yield (k ^ 2) (first k) (fun j => second k (j + 1)) id 0 + (X * V * N).hull w (Λ * ν) / (ν * (x * v * n)) / (1 - θ) +
        (X * V * W).hull w (Λ * (κ * α * B)) / (κ * α * B * (x * v * v')) := by
    have h := spends_of_flat (c := θ ^ 2 / 2) (L := Λ * ν) ((RankLE.of_forall l).mul (.of_forall fun z => (hV.rank z).le)) (by positivity) hN hW.rank hW.size flat
      (by grw [hi, big]; apply le_of_eq; ring) n0 v0' (by positivity) (by positivity)
    rw [add_halves] at h
    replace h := h.yield_le hW.size hW.rank (k := k ^ 2) (t := fun j => second k (j + 1)) (strictMono_first k0) (by simp [first])
      (fun _ _ => by unfold second; positivity) θ1 θ0 (by positivity) v0' (mul_pos κ0 α0) B0
    rw [yield_first k0, ← le_div_iff₀' (by positivity),
      show ∀ H, H / (ν * B * n) / ((1 - θ) * (x * v / B)) = H / (ν * (x * v * n)) / (1 - θ) from fun _ => by field_simp] at h
    have s : cube k _ ≤ _ := yield_second k0 (scaled w X κ x) (scaled w (X * V) (κ * α) (x * v)) (by simp [scaled])
    grw [← (X * V * W).hull_mono w (mul_le_mul_of_nonneg_right Λk (by positivity))]
    rw [scaled, scaled, zero_mul, Samp.hull_zero, zero_div] at h; linarith
  have h₁ := piece (sampledSystem₂ J A) (fun z => by rw [rank_sampledSystem, ← rank z]; gcongr) ((le_add_of_nonneg_right (Samp.hull_nonneg _ w)).trans two)
  have h₂ := piece (sampledSystem₂ R fun z => A z ⊔ J) (fun z => by rw [rank_sampledSystem, ← rank z]; exact excess_mono₃ r le_sup_left)
    ((le_add_of_nonneg_left (Samp.hull_nonneg _ w)).trans two)
  have both := hull_pieces_mul (w := w) (A := A) j r (V * W) (Λ := Λ * (κ * α * B)) (by positivity)
  simp only [← mul_assoc _ V] at both
  replace top := both.trans top
  rw [mul_assoc (1 + _), ← div_le_iff₀ (by positivity)] at top two
  have eq : cube k (twoHull w A R J κ x) ≤ cube k fun t => 1 * scaled w (sampledSystem₂ J A) κ x t + 1 * scaled w (sampledSystem₂ R fun z => A z ⊔ J) κ x t :=
    cube_mono fun t t0 => by simp (disch := positivity) [twoHull, scaled, add_div]
  rw [cube_add] at eq
  linear_combination eq + h₁ + h₂ + once + top + two / (1 - θ) + small

end RankTwoForms.Congruence.Fibre
