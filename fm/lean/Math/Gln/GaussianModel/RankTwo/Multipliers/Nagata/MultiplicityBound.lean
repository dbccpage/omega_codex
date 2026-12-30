import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Main

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {Z : ∀ n, Sys (Ω n)} {C N A : ∀ n, (Ω n).Sub Unit} {v τ Λ : ℝ}

theorem exists_tendsto_share (l : ∀ᶠ n in 𝓕.𝒰, C n ≤ N n) (A : ∀ n, (Ω n).Sub Unit) :
    ∃ σ ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ) :=
  have h : ∀ᶠ n in 𝓕.𝒰, exc (C n) (A n) / exc (N n) (A n) ∈ Set.Icc (0 : ℝ) 1 :=
    l.mono fun n l => ⟨div_nonneg (exc_nonneg ..) (exc_nonneg ..), div_le_one_of_le₀ (by gcongr) (exc_nonneg ..)⟩
  ⟨_, 𝓕.lim_mem h, 𝓕.tendsto_lim h⟩

variable [∀ n, Complete (Ω n)]

theorem Rational.hull_le_of_vol {α : Type*} {f : Filter α} [f.NeBot] {T : α → _} {κ : α → _} {a : α → _} (z : 𝓕.Rational Z) (v0 : 0 ≤ v) (t : 0 < τ) (l : 0 ≤ Λ)
    (late : ∀ p, 0 ≤ p → Tendsto (fun j => 𝓕.hullIn (T j * Z) (κ j) p) f (𝓝 (𝓕.hull Z p))) (pad : ∀ᶠ j in f, 𝓕.IsPad (T j) (κ j) (a j))
    (h : ∀ᶠ j in f, ∀ (Y : ∀ n, Sys (Ω n)) (σ), (∀ᶠ n in 𝓕.𝒰, (Y n).IsSub (𝓕.const n) (T j n * Z n)) →
      Tendsto (fun n => (Y n).rank / (T j n * Z n).rank) 𝓕.𝒰 (𝓝 σ) → τ ≤ σ → 𝓕.Rational Y ∧ 𝓕.vol (𝓕.cls Y) ≤ v) : 𝓕.hull Z Λ ≤ v + τ * Λ := by
  refine sub_le_iff_le_add.1 (le_of_forall_gt_imp_ge_of_dense fun p vp => ?_)
  have p0 := v0.trans_lt vp
  obtain lp | lp := le_total Λ p
  · linarith [price_hull_le_parameter₂ z.over l, mul_nonneg t.le l]
  have gap : √(v * p) < p := (Real.sqrt_lt' p0).2 (by nlinarith)
  obtain ⟨j, pad, h, late⟩ := (pad.and (h.and ((late p p0.le).eventually_lt_const (lt_add_of_pos_right _ (mul_pos t (sub_pos.2 gap)))))).exists
  have o := pad.box.even.over.mul z.over
  choose N A e using fun n => (T j n * Z n).exists_rep
  let Y n := minimiser (𝓕.const n) (p * κ j n) (N n) (A n)
  have min : ∀ᶠ n in 𝓕.𝒰, IsMinimiser (𝓕.const n) (p * κ j n) (N n) (A n) (Y n) ∧ 0 < exc (N n) (A n) := o.mono fun n o => by
    rw [Pi.mul_apply, ← e, Sys.over_sys] at o
    exact ⟨isMinimiser o.1 (mul_pos p0 (pad.unit_pos n)).le _, o.2.2⟩
  obtain ⟨σ, ⟨s0, -⟩, share⟩ := exists_tendsto_share (min.mono fun _ h => h.1.le) A
  have lim {p} (l : 0 ≤ p) := tendsto_hullIn o pad.unit_pos l
  simp only [Pi.mul_apply, ← e, Sys.hull_sys] at lim
  have tangent : 𝓕.hullIn (T j * Z) (κ j) Λ ≤ 𝓕.hullIn (T j * Z) (κ j) p + (Λ - p) * σ :=
    le_of_tendsto_of_tendsto (lim l) ((lim p0.le).add (share.const_mul _)) <| min.mono fun n ⟨m, r⟩ => by
      have k := pad.unit_pos n
      beta_reduce
      grw [m.tangent (mul_nonneg l k.le)]
      apply le_of_eq; field_simp
  suffices σ < τ by nlinarith [pad.hull_le z.over l, hullIn_le o pad.unit_pos p0.le]
  by_contra! big
  have sub : ∀ᶠ n in 𝓕.𝒰, (sys (Y n) (A n)).IsSub (𝓕.const n) (T j n * Z n) := min.mono fun n m => ⟨_, _, _, m.1.mem, m.1.le, rfl, e n⟩
  have share' : Tendsto (fun n => (sys (Y n) (A n)).rank / (T j n * Z n).rank) 𝓕.𝒰 (𝓝 σ) := by simpa only [← e, Sys.rank_sys]
  obtain ⟨y, vol⟩ := h _ σ sub share' big
  have bog : 𝓕.hull (fun n => sys (Y n) (A n)) p ≤ √(v * p) := Real.le_sqrt_of_sq_le (by grw [← vol]; simpa [volume_eq_vol (Nef.cls _)] using hull_pow_le y p0.le)
  obtain ⟨c, lo, hi⟩ := exists_between late
  have := pad.hull_le_sub (c := c - p * σ) z.over p0.le (by
    filter_upwards [sub, min, ((lim p0.le).sub (share.const_mul p)).eventually_le_const (sub_lt_sub_right lo _)] with n s ⟨m, r⟩ b
    have k := pad.unit_pos n
    refine ⟨s, ?_⟩
    simp only [← e, Sys.size_sys, Sys.rank_sys]
    grw [← b, m.eq, excess_of_ge₂ m.le]
    apply le_of_eq; field_simp; ring) share'
  nlinarith

end Maass.Varieties
