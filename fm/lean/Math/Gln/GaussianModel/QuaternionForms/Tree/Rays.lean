import Gln.GaussianModel.QuaternionForms.Tree.MeasuresAsFunctionals

noncomputable section
namespace QuaternionForms.Ram
open MeasureTheory Set Filter Topology Function

theorem antitoneOn_of_convexOn {f : ℝ → ℝ} {a C : ℝ} (c : ConvexOn ℝ (Ioi a) f) (b : ∃ᶠ s in atTop, f s ≤ C) : AntitoneOn f (Ioi a) := by
  intro r m t k l
  by_contra! n
  have l : r < t := l.lt_of_ne (by rintro rfl; simp at n)
  obtain ⟨s, b, u, w⟩ := (b.and_eventually ((eventually_gt_atTop t).and (eventually_gt_atTop (t + (C - f t) * (t - r) / (f t - f r))))).exists
  have := c.slope_mono_adjacent m (k.out.trans u) l u
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at this
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by linarith)] at w
  nlinarith

theorem integral_of_deriv_left {f g : ℝ → ℝ} {a b : ℝ} (l : a ≤ b) (c : ContinuousOn f (Icc a b))
    (d : ∀ s ∈ Ioo a b, HasDerivWithinAt f (g s) (Iio s) s) (i : IntervalIntegrable g volume a b) : ∫ s in a..b, g s = f b - f a := by
  have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun s => -f (-s)) (f' := fun s => g (-s)) (neg_le_neg l)
    (c.comp continuousOn_neg fun s m => by grind).neg
    (fun s m => by simpa using! ((d (-s) (by grind)).comp s (hasDerivWithinAt_neg s (Ioi s)) fun r m => by grind).neg)
    ((IntervalIntegrable.iff_comp_neg (f := g)).1 i.symm)
  simp at this; linarith

variable {I : Type} [TopologicalSpace I] [Group I] [IsTopologicalGroup I] {κ : C(I, ℝ) → ℝ} {J : Subgroup I} {μ μ' : Dual I} {φ : C(I, ℝ)}
  {r s t : ℝ} {γ τ : I}

def Agrees (κ : C(I, ℝ) → ℝ) (J : Subgroup I) (μ : Dual I) : Prop := ∀ φ, Inv J φ → (∀ᶠ σ in 𝓝 1, φ σ = 0) → μ φ = κ φ

variable [CompactSpace I]

theorem Agrees.eq (h : Agrees κ J μ) (k : Agrees κ J μ') (i : Inv J φ) : μ' φ = μ φ + (μ' 1 - μ 1) * φ 1 := by
  let ψ : C(ℝ, C(I, ℝ)) := .curry ⟨fun p => φ p.2 - φ 1 - max (min (φ p.2 - φ 1) p.1) (-p.1), by fun_prop⟩
  have : EqOn (μ ∘ ψ) (μ' ∘ ψ) (Ioi 0) := fun ε (p : 0 < ε) => by
    have a : Inv J (ψ ε) := fun τ m => by ext σ; simp [ψ, show φ (σ * τ) = φ σ from congr($(i τ m) σ)]
    have b : ∀ᶠ σ in 𝓝 1, ψ ε σ = 0 := (Metric.tendsto_nhds.1 (φ.continuous.tendsto 1) ε p).mono fun σ m => by
      rw [Real.dist_eq, abs_lt] at m; simp [ψ, m.1.le, m.2.le]
    exact (h _ a b).trans (k _ a b).symm
  have := this.closure (by fun_prop) (by fun_prop) (x := 0) (by simp)
  simp [show ψ 0 = φ - φ 1 • 1 by ext; simp [ψ]] at this
  linarith

theorem mem_stab_iff_top : τ ∈ stab μ ↔ ∀ φ, top μ (rt τ φ - φ) ≤ 0 := by
  refine ⟨fun m φ => by simp [top, m _], fun h => ?_⟩
  have k (φ) : μ (rt τ φ) ≤ μ φ := by simpa using (apply_le_top μ _ 1).trans (h φ)
  exact fun φ => (k φ).antisymm (by simpa using k (-φ))

variable (I) in
structure Rays where
  ν : ℝ → Dual I
  κ : C(I, ℝ) → ℝ
  le {s : ℝ} (φ : C(I, ℝ)) : 0 < s → top (ν s) φ ≤ s * ‖φ‖
  one {s : ℝ} : 0 < s → ν s 1 = s
  convex (φ : C(I, ℝ)) : ConvexOn ℝ (Ioi 0) fun s => top (ν s) φ
  balanced {s : ℝ} : 0 < s → Balanced (ν s)
  central (σ : I) (φ : C(I, ℝ)) : κ (rt σ⁻¹ (lt σ φ)) = κ φ
  agrees {r s : ℝ} : 1 < r → r < s → ∃ γ, Agrees κ (stab (ν r)) (ν s ∘L lt γ)

namespace Rays
variable (R : Rays I)

def L (s : ℝ) : Subgroup I := ⨅ _ : 0 < s, stab (R.ν s)

theorem L_eq (p : 0 < s) : R.L s = stab (R.ν s) := iInf_pos p
theorem mem_L : τ ∈ R.L s ↔ 0 < s → τ ∈ stab (R.ν s) := Subgroup.mem_iInf
instance : (R.L s).Normal := Subgroup.normal_iInf_normal fun p => (R.balanced p).normal

theorem top_le (p : 0 < r) (l : r ≤ t) (φ) : top (R.ν t) φ ≤ top (R.ν r) φ + (t - r) * ‖φ‖ := by
  have := antitoneOn_of_convexOn ((R.convex φ).sub ((concaveOn_id (convex_Ioi 0)).smul (norm_nonneg φ))) (C := 0)
    ((eventually_gt_atTop 0).mono fun s p => by simpa [mul_comm] using R.le φ p).frequently p (p.trans_le l) l
  simp at this; linarith

theorem top_nonpos (p : 0 < r) (l : r ≤ t) (h : top (R.ν t) φ ≤ 0) : top (R.ν r) φ ≤ 0 := by
  refine ge_of_tendsto (f := (· * ‖φ‖)) (x := 𝓝[>] 0) (.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds) ?_
  filter_upwards [Ioc_mem_nhdsGT p] with ε m
  exact ((R.convex φ).le_max_of_mem_Icc m.1 (p.trans_le l) ⟨m.2, l⟩).trans (max_le (R.le φ m.1) (h.trans (mul_nonneg m.1.le (norm_nonneg _))))

theorem descends : Descends R.L where
  compact s := by rw [L, Subgroup.coe_iInf]; exact (isClosed_iInter fun _ => isClosed_stab _).isCompact
  anti r t l τ := by
    simp only [mem_L, mem_stab_iff_top]
    exact fun h p φ => R.top_nonpos p l (h (p.trans_le l) φ)
  left {s τ} := by
    simp only [mem_L, mem_stab_iff_top]
    refine fun h p φ => le_of_tendsto (x := 𝓝[<] s)
      ((((R.convex _).continuousOn isOpen_Ioi).continuousAt (Ioi_mem_nhds p)).tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT p] with r m using h r m.2 m.1 φ

structure Centred (μ : Dual I) (s : ℝ) : Prop where
  below : Below μ (R.ν s)
  one : μ 1 = s
  agrees {r : ℝ} : 1 < r → r < s → Agrees R.κ (R.L r) μ

theorem exists_centred (p : 1 < s) (b : Below μ (R.ν s)) (o : μ 1 = s) (h : ∀ r, 1 < r → r < s → ∃ γ, Agrees R.κ (stab (R.ν r)) (μ ∘L lt γ)) :
    ∃ γ, R.Centred (μ ∘L lt γ) s := by
  have : Nonempty (Ioo 1 s) := nonempty_Ioo_subtype p
  have k (r : Ioo 1 s) : IsClosed {γ | Agrees R.κ (R.L r) (μ ∘L lt γ)} := by
    simp only [Agrees, ofPred_forall]
    exact isClosed_iInter fun φ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (continuous_apply_lt μ φ) continuous_const
  obtain ⟨γ, m⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
    (directed_of_isDirected_le fun r t l γ a φ i => by exact a φ (i.mono (R.descends.anti l)))
    (fun r => by rw [R.L_eq (one_pos.trans r.2.1)]; exact h r r.2.1 r.2.2) (fun r => (k r).isCompact) k
  exact ⟨γ, (lt_below _ _).trans b, o, fun a b => mem_iInter.1 m ⟨_, a, b⟩⟩

theorem exists_centred_self (p : 1 < s) : ∃ γ, R.Centred (R.ν s ∘L lt γ) s :=
  R.exists_centred p (fun _ => ⟨1, by simp⟩) (R.one (one_pos.trans p)) fun _ => R.agrees

variable [MeasurableSpace I] [BorelSpace I] [T2Space I] [SecondCountableTopology I]

theorem tendsto_avg (φ s) : Tendsto (fun r => avg (R.L r) φ) (𝓝[<] s) (𝓝 (avg (R.L s) φ)) :=
  (R.descends.tendsto (continuous_rightTranslate φ) s).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)

namespace Centred
variable {R} (h : R.Centred μ r) (p : 1 < r)
include h p

theorem apply_avg (φ) : μ (avg (R.L r) φ) = μ φ := Ram.apply_avg (R.descends.compact r) (R.L_eq (one_pos.trans p) ▸ h.below.stab_le)

theorem step (k : R.Centred μ' t) (l : r ≤ t) (φ) : μ' (avg (R.L r) φ) = μ φ + (t - r) * avg (R.L r) φ 1 := by
  rw [← h.apply_avg p]
  refine (isClosed_eq (f := μ') (g := fun ψ => μ ψ + (t - r) * ψ 1) μ'.continuous (by fun_prop)).mem_of_tendsto (R.tendsto_avg φ r) ?_
  filter_upwards [Ioo_mem_nhdsLT p] with s m
  simpa [h.one, k.one] using (h.agrees m.1 m.2).eq (k.agrees m.1 (m.2.trans_le l)) (inv_avg (R.descends.compact s) φ)

theorem unique (k : R.Centred μ' r) : μ' = μ := by ext φ; simpa [k.apply_avg p] using h.step p k le_rfl φ

theorem central (σ φ) : μ (rt σ φ) = μ (lt σ φ) := by
  have i (r) : (R.L r).Normal := inferInstance
  obtain ⟨τ, e⟩ := R.balanced (one_pos.trans p) σ⁻¹
  have := h.unique p (μ' := μ ∘L rt σ⁻¹ ∘L lt σ) ⟨fun φ => ?_, h.one, fun a b φ i z => ?_⟩
  · simpa using congr($this (rt σ φ)).symm
  · obtain ⟨γ, l⟩ := h.below (rt σ⁻¹ (lt σ φ))
    exact ⟨σ * γ * τ, by simpa [e] using l⟩
  · exact (h.agrees a b _ ((i.lt σ).rt σ⁻¹) ((Continuous.tendsto' (f := fun τ => σ * (τ * σ⁻¹)) (by fun_prop) 1 1 (by simp)).eventually z)).trans (R.central ..)

theorem abs_le (k : R.Centred μ' t) (l : r ≤ t) (φ) :
    |μ' φ - μ φ - (t - r) * avg (R.L r) φ 1| ≤ (t - r) * ‖avg (R.L t) φ - avg (R.L r) φ‖ := by
  have a (ψ) (z : ∀ σ, R.ν r (lt σ ψ) = 0) : μ' ψ ≤ (t - r) * ‖ψ‖ := by
    simpa [top, z] using (apply_le_top μ' ψ 1).trans ((below_iff.1 k.below ψ).trans (R.top_le (one_pos.trans p) l ψ))
  have z {s} (l : r ≤ s) (σ) : R.ν r (lt σ (avg (R.L s) φ)) = R.ν r (lt σ φ) :=
    Ram.apply_avg (μ := R.ν r ∘L lt σ) (R.descends.compact s) (by simpa [R.L_eq (one_pos.trans p)] using R.descends.anti l)
  have x := a (avg (R.L t) φ - avg (R.L r) φ) (by simp [z l, z le_rfl])
  have y := a (avg (R.L r) φ - avg (R.L t) φ) (by simp [z l, z le_rfl])
  rw [map_sub, k.apply_avg (p.trans_le l), h.step p k l] at x y
  rw [norm_sub_rev] at y
  exact _root_.abs_le.2 ⟨by linarith, by linarith⟩

theorem integral (k : R.Centred μ' t) (l : r ≤ t) (φ : C(I, ℝ)) : ∫ s in r..t, ∫ σ, φ σ ∂prob (R.L s) = μ' φ - μ φ := by
  choose! B c using fun s (p : 1 < s) => let ⟨_, c⟩ := R.exists_centred_self p; (⟨_, c⟩ : ∃ B, R.Centred B s)
  rw [(c r p).unique p h, (c t (p.trans_le l)).unique (p.trans_le l) k]
  have n (s) : ‖avg (R.L s) φ‖ ≤ ‖φ‖ := (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun σ => by
    simpa [avg_apply] using norm_integral_le_of_norm_le_const (ae_of_all (prob (R.L s)) fun τ => φ.norm_coe_le_norm (σ * τ))
  refine integral_of_deriv_left (f := (B · φ)) l (LipschitzOnWith.continuousOn (K := 3 * ‖φ‖₊) (.of_dist_le_mul fun a m b m' => ?_))
    (fun s m => ?_) (R.descends.intervalIntegrable φ.continuous ..)
  · wlog o : b ≤ a generalizing a b
    · simpa [dist_comm] using this b m' a m (le_of_not_ge o)
    have x := _root_.abs_le.1 ((c b (p.trans_le m'.1)).abs_le (p.trans_le m'.1) (c a (p.trans_le m.1)) o φ)
    have y := (norm_sub_le _ _).trans (add_le_add (n a) (n b))
    have z := _root_.abs_le.1 (((avg (R.L b) φ).norm_coe_le_norm 1).trans (n b))
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 o), _root_.abs_le]; push_cast
    constructor <;> nlinarith [x.1, x.2, z.1, z.2]
  have a : Tendsto (fun u => slope (B · φ) s u - avg (R.L u) φ 1) (𝓝[<] s) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using ((R.tendsto_avg φ s).const_sub (avg (R.L s) φ)).norm)
    filter_upwards [Ioo_mem_nhdsLT (p.trans m.1)] with u i
    have o := sub_pos.2 i.2
    rw [slope_comm, slope_def_field, div_sub' o.ne', norm_div, Real.norm_of_nonneg o.le, div_le_iff₀' o]
    exact (c u i.1).abs_le i.1 (c s (p.trans m.1)) i.2.le φ
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  simpa [avg_apply] using a.add ((R.tendsto_avg φ s).eval_const 1)

end Centred

instance : IsFiniteMeasure (spread R.L (Ioc r s)) := ⟨by simp [R.descends.spread_univ]⟩

theorem fn_spread (l : r ≤ s) (φ) : fn (spread R.L (Ioc r s)) φ = ∫ u in r..s, ∫ σ, φ σ ∂prob (R.L u) := by
  rw [fn_apply, R.descends.integral_spread integrable_cont, intervalIntegral.integral_of_le l]

theorem exists_base : ∃ γ, ∀ s > 1, R.Centred (R.ν 1 ∘L lt γ + fn (spread R.L (Ioc 1 s))) s := by
  choose! γ c using fun s (p : 1 < s) => R.exists_centred_self p
  let Λ (s) := R.ν s ∘L lt (γ s) - fn (spread R.L (Ioc 1 s))
  have e {r t} (p : 1 < r) (l : r ≤ t) : Λ r = Λ t := by
    ext φ
    have := (c r p).integral p (c t (p.trans_le l)) l φ
    rw [← intervalIntegral.integral_interval_sub_left (R.descends.intervalIntegrable φ.continuous 1 _) (R.descends.intervalIntegrable φ.continuous ..)] at this
    simp [Λ, R.fn_spread p.le, R.fn_spread (p.le.trans l)] at this ⊢; linarith
  have e {s} (p : 1 < s) : R.ν s ∘L lt (γ s) = Λ 2 + fn (spread R.L (Ioc 1 s)) :=
    eq_add_of_sub_eq ((le_total s 2).elim (e p) fun l => (e one_lt_two l).symm)
  have (φ : C(I, ℝ)) : top (R.ν 1) φ = top (Λ 2) φ := by
    refine tendsto_nhds_unique (l := 𝓝[>] 1) ((((R.convex φ).continuousOn isOpen_Ioi).continuousAt (Ioi_mem_nhds one_pos)).tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (a := fun s => ‖φ‖ * (s - 1)) ?_ (.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds)))
    filter_upwards [self_mem_nhdsWithin] with s (p : 1 < s)
    have b (σ) : |fn (spread R.L (Ioc 1 s)) (lt σ φ)| ≤ ‖φ‖ * (s - 1) := by
      simpa [fn_apply, Measure.real, R.descends.spread_univ, p.le] using
        norm_integral_le_of_norm_le_const (ae_of_all (spread R.L (Ioc 1 s)) fun τ => φ.norm_coe_le_norm (σ * τ))
    rw [← top_lt (σ := γ s), e p, Real.norm_eq_abs, abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
    refine ⟨ciSup_le fun σ => ?_, ciSup_le fun σ => ?_⟩
    · rw [add_apply]; linarith [apply_le_top (Λ 2) φ σ, (abs_le.1 (b σ)).2]
    · have := apply_le_top (Λ 2 + fn (spread R.L (Ioc 1 s))) φ σ
      rw [add_apply] at this; linarith [(abs_le.1 (b σ)).1]
  obtain ⟨σ, k⟩ := (below_iff.2 fun φ => (this φ).le).antisymm (below_iff.2 fun φ => (this φ).ge)
  exact ⟨σ, fun s p => by rw [k, ← e p]; exact c s p⟩

theorem Centred.mem {R : Rays I} (h : R.Centred μ s) (p : 1 < r) (l : r < s) (a : Agrees R.κ (R.L r) (μ ∘L lt γ)) : γ ∈ R.L r := by
  obtain ⟨σ, c⟩ := R.exists_centred_self p
  obtain ⟨τ, k⟩ := R.exists_centred_self (p.trans l)
  have key (φ) (i : Inv (R.L r) φ) : φ 1 ≤ φ γ := by
    have z (σ) : μ (rt γ (lt σ φ)) = μ (lt σ φ) := by simpa [h.central (p.trans l)] using (h.agrees p l).eq a (i.lt σ)
    have := (apply_le_top _ _ σ).trans (R.top_nonpos (φ := rt γ φ - φ) (one_pos.trans p) l.le (by rw [← top_lt (σ := τ), h.unique (p.trans l) k]; simp [top, z]))
    have e := c.step p h l.le (rt γ φ - φ)
    rw [avg, integral_congr_ae ((ae_prob (R.descends.compact r)).mono ((i.rt γ).sub i))] at e
    have z := z 1
    simp at e z this; nlinarith
  exact mem_of_inv (R.descends.compact r).isClosed key

end Rays
end QuaternionForms.Ram
