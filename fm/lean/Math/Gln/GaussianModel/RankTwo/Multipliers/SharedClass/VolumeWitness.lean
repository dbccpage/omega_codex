import Gln.GaussianModel.MaassForms.Variety.Limit.VolumeSemicontinuity

namespace Maass.Varieties
open GaussianFoundations Filter Topology

variable (ι : Type) [Fintype ι] [Nonempty ι]

theorem exists_witness (C v : ℝ) : ∃ W : ℕ → ∀ (Ω : Lin) [Tensor Ω], Variety Ω ι → ℝ → Sys Ω → Prop,
    ∀ (I : Type) (Ω : I → Lin) [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] (𝓕 : Varieties Ω ι) (Z), 𝓕.Rational Z →
      (v < 𝓕.vol (𝓕.cls Z) → ∃ j, ∀ᶠ n in 𝓕.𝒰, W j _ (𝓕.term n) (𝓕.unit n) (Z n)) ∧
      ∀ j, ∀ c > 0, (∀ i, 𝓕.deg Z i < C * c) → (∀ᶠ n in 𝓕.𝒰, ∃ X, W j _ (𝓕.term n) (𝓕.unit n * c) X ∧ Sys.Covers (𝓕.const n) (1 / (j + 1)) (Z n) X) →
        v * c ^ Fintype.card ι < 𝓕.vol (𝓕.cls Z) := by
  obtain ⟨P, tests⟩ := Limit.exists_conditions_imp_vol_cls_le ι C v
  refine ⟨fun j Ω _ V u X => ¬∃ Z : Sys Ω, Z.Over V.const V.field ∧ Sys.Covers V.const (1 / (j + 1)) Z X ∧
    ∀ m ≤ j, P m Ω V u Z ∧ ∀ i, (V.height i).tilt Z (m * u) ≤ C * u, fun I Ω _ _ 𝓕 X x => ⟨fun lt => ?_, fun j c c0 d w => ?_⟩⟩
  · by_contra no
    have h (j) := Ultrafilter.eventually_not.2 (not_exists.1 no j)
    simp only [not_not] at h
    obtain ⟨k, top, h⟩ := (slow_tendsto.and (slow_of_eventually (.of_forall h))).exists
    obtain ⟨Z, h⟩ := Filter.skolem.1 h
    have o : 𝓕.Over Z := h.mono fun _ h => h.1
    have all (m) := (h.and (top.eventually_ge_atTop m)).mono fun _ h => h.1.2.2 m h.2
    obtain ⟨z, d⟩ := o.rational (a := fun _ => C) fun i m => o.tilt_le m.cast_nonneg ((all m).mono fun _ h => h.2 i)
    have covers : 𝓕.Covers Z X := fun ε e => by
      filter_upwards [h, (tendsto_one_div_add_atTop_nhds_zero_nat.comp top).eventually_le_const e] with n h l using h.2.1.mono l
    exact lt.not_ge ((Nef.vol_mono (.cls X) (.cls Z) (covers.cls_le z x)).trans ((tests I Ω 𝓕 Z z).2 fun m => (all m).mono fun _ h => h.1))
  · by_contra! le
    have h (m : ℕ) := ((tests I Ω 𝓕 X x).1 c c0 (fun i => (d i).le) le m).and (eventually_all.2 fun i =>
      x.over.eventually_tilt_le (Λ := m * c) (by positivity) ((x.over.tilt_le_of_nat (x.tilt_le i) (by positivity)).trans_lt (d i)))
    obtain ⟨n, o, ⟨Y, w, covers⟩, h⟩ := (Eventually.and x.over (w.and ((eventually_all_finset (.Iic j)).2 fun m _ => h m))).exists
    exact w ⟨_, o, covers, fun m l => by simpa only [mul_assoc, mul_comm c] using h m (by simpa)⟩

end Maass.Varieties
