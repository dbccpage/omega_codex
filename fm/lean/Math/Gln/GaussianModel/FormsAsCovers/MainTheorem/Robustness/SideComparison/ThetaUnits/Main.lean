import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ThetaUnits.CauchyFamily

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Summit.Model.Over
open Grand.Variety (emb late iteratedPairUltrafilter ev od)
open Diagonal (Native)
open Far.Halves.Kept (centred hom_ev map_odd₂)
open scoped ENNReal NNReal Grand.Volume
variable {P I M : Type} [Divisors P] {d n : ℕ} [NeZero d] {X : Summit.Model P d} {U V : P → ℝ} {ε : ℝ}

theorem Join.eventually_units (big : X.IsBig V) (pos : 0 < ε) : ∀ᶠ a in X.self.nearby 0, IsUnit a →
    ∃ σ β : X.self.Fnˣ, σ.1 ∈ X.self.secs V ∧ β.1 ∈ X.self.secs V ∧ ‖(σ⁻¹ * β).1 - a‖ ≤ ε := by
  obtain ⟨ξ, z, small⟩ := exists_pos_mul_lt pos 4
  filter_upwards [nearby_cleared (Y := X.self) .zero big.1 big.3 z] with a h unit
  obtain ⟨s, ms, -, y, large, share, h⟩ := h.fresh (countable_singleton _) countable_empty
  obtain ⟨b, mb, _, ⟨x, rfl⟩, e⟩ := Submodule.mem_sup.1 (h a rfl)
  obtain ⟨⟨σ, mσ, den⟩, β, mβ, num⟩ := And.intro (Compare.exists_near_unit big.1 ms) (Compare.exists_near_unit big.1 (zero_add V ▸ mb))
  have near : ‖σ * a - b‖ ≤ 2 * ξ := by
    have : ‖s * a - b‖ ≤ ξ := by rw [← e, add_sub_cancel_left]; exact (rank_mul_le_left ..).trans share
    grw [norm_sub_le_norm_sub_add_norm_sub _ (s * a), ← sub_mul, rank_mul_le_left]; linarith
  refine ⟨σ, β, mσ, mβ, ?_⟩
  rw [← Far.Halves.Kept.norm_unit_mul σ.isUnit, mul_sub, ← Units.val_mul, mul_inv_cancel_left]
  linarith [norm_sub_le_norm_sub_add_norm_sub β.1 b (σ * a), norm_sub_rev b (σ * a), norm_sub_norm_le (σ * a) b, isUnit_iff_rank.1 (σ.isUnit.mul unit)]

def Join.IsOrder (e v : P → ℝ) (u : X.self.Fnˣ) : Prop := ∃ σ : X.self.Fnˣ, σ.1 ∈ X.self.secs e ∧ (σ * u).1 ∈ X.self.secs (e + v)

omit [NeZero d] in
theorem Join.isOrder_of {σ β u : X.self.Fnˣ} {x e v w} (den : σ.1 ∈ X.self.secs V) (num : β.1 ∈ X.self.secs V) (mem : x ∈ X.self.secs w) (eq : u.1 = ev (σ⁻¹ * β).1 * ev x)
    (h : X.Effective (e - V - |v - w|)) (ce : IsConvex e) (cv : IsConvex v) : IsOrder e v u := by
  obtain ⟨t, unit, broad⟩ := Far.Halves.Kept.exists_odd_unit h
  refine ⟨((σ.isUnit.map ev).mul (unit.map od)).unit, broad ce (fun p => ?_) _ (move_mem_sections_of_mem _ den),
    mem_of_eq_of_mem ?_ (broad (Divisors.add_mem ce cv) (fun p => ?_) (ev _) (move_mem_sections_of_mem _ (mul_mem_sections_add num mem)))⟩
  · change V p + (e p - V p - |v p - w p|) ≤ _; linarith [abs_nonneg (v p - w p)]
  · rw [Units.val_mul, IsUnit.unit_spec, eq, ← map_mul, ← (Variety.commute_evenEmbedding_oddEmbedding ..).right_comm, ← map_mul, ← mul_assoc, ← Units.val_mul, mul_inv_cancel_left]
  change V p + w p + (e p - V p - |v p - w p|) ≤ e p + v p; linarith [neg_abs_le (v p - w p)]

namespace Whole.Data
open Join
variable {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Polytopes.Ready L n} (D : Data X c)

theorem exists_bare (ψ) : ∃ q : ℕ × ℕ → D.slow.Fˣ, Tendsto (D.slow.self.embed <| q ·) iteratedPairUltrafilter (D.slow.self.nearby 0) ∧ ∀ j, q j * D.outline.x () ψ ∈ D.outline.shape.rest () := by
  obtain ⟨w, -, a, base, e⟩ := D.outline.weight () ψ
  obtain ⟨q, sec, mem⟩ := Compare.exists_ratio D.footed.ready.plain w
  refine ⟨q, (Diagonal.mk_mem_secs' .zero).1 sec, fun j => ?_⟩
  rw [e, ← mul_assoc, ← (Apart.of_fixed (D.footed.ready.B.T.scalar · w)).commute.eq]
  exact Subring.mul_mem _ (Diagonal.True.field_mono subset_union_left (mem j)) (Diagonal.True.subset_field _ (.inl (.inl base)))

variable {D} {𝒱 : Filter M} [𝒱.NeBot] {l : Filter I} {g : M → c.𝔾} {g₁ : Blur.Diagonal.Label n} {𝓐 : M → Finset (Op (Sht (matrices L) n))} {A : M × I → Native D.slow}
  {φ : ∀ i, X.self.Fn × X.self.Fn →+* Module.End (A i).R (A i).N} {term : I → ℕ} {e₀ κ : ℚ} {δ B : ℝ≥0} {𝓢 : Finset ℚ} {β : Type} [Finite β] {Φ : β → ℚ → Bool → ∀ i, (A i).Sub}

set_option maxHeartbeats 1600000 in
theorem exists_units (keeps : ∀ b m, D.Keeps (g m) (𝓐 m) e₀ l (A := (A ⟨m, ·⟩)) (φ ⟨m, ·⟩) term δ B 𝓢 (Φ b · · ⟨m, ·⟩)) (e0 : 0 < e₀) (δ0 : δ ≠ 0)
    (runs : Tendsto term l late) (all : Tendsto 𝓐 𝒱 atTop) (lim : Tendsto (g · |>.1) 𝒱 (𝓝 g₁.1)) (big : D.slow.IsBig U) (margin : D.HasMargin U κ) {p : M × I → P → ℝ}
    (cv : ∀ i, IsConvex (p i)) (deep : ∀ m (N : ℕ → ℝ), ∀ᶠ i in l, U + N (term i) • D.footed.size ≤ p (m, i)) (pos : 0 < ε) {θ : ℝ} (θ0 : 0 < θ) : ∃ u : ℚ → D.slow.self.Fnˣ,
    (∀ᶠ i in 𝒱.curry l, ∀ t ∈ 𝓢, letI υ := (t : ℝ) • D.tilt κ (term i.2) (g i.1); IsOrder (θ • p i) υ (u t) ∧ IsOrder (θ • p i) (-υ) (u t)⁻¹) ∧
    ∀ r ∈ 𝓢, ∀ t ∈ 𝓢, r ≤ t → ∀ b, ∀ᶠ a in (D.slow.self.nearby ((t - r : ℝ) • U)).comap D.slow.self.embed, a ∈ D.outline.shape.rest () → ∀ᶠ i in 𝒱.curry l,
      letI W t := centred (c := c.toSetup) D.hosts.fn (g i.1) φ t (Φ b t false) i
      Compare.Within (A i) ε (9 * δ) ((W r).map ((A i).y (ev (D.slow.self.embed a) * od (u t * (u r)⁻¹).1))) (W t) := by
  obtain ⟨ξ, z, rfl⟩ : ∃ ξ > 0, ε = ξ + (ξ + ξ) := ⟨ε / 3, by positivity, by ring⟩
  have half := big.smul (half_pos θ0)
  let J := {x : 𝓢 × 𝓢 × β // x.1.1 ≤ x.2.1}
  obtain ⟨m₀, within, cauchy⟩ := ((eventually_all.2 fun x : J => D.within (keeps x.1.2.2) e0 δ0 runs all lim big.1 margin x.1.1.2 x.1.2.1.2 x.2 z).and
    (𝓢.eventually_all.2 fun t _ => D.cauchy lim half κ t)).exists
  obtain ⟨k, within, cauchy⟩ := ((eventually_all.2 within).and (𝓢.eventually_all.2 cauchy)).exists
  have exp (k g) (t : ℚ) : ∃ ψ : D.outline.E, D.order ψ = (t : ℝ) • D.tilt κ k g :=
    (D.exists_tilt κ k g).elim fun ψ e => ⟨t • ψ, by rw [← e, Submodule.coe_smul, map_rat_smul, Rat.cast_smul_eq_qsmul]⟩
  choose ψ order using exp
  have up (k g t) := order k g t ▸ D.x_mem (ψ k g t)
  have down (k g t) := (show D.order (-ψ k g t : D.outline.E) = _ from (map_neg ..).trans (congrArg _ (order k g t))) ▸ D.x_mem (-ψ k g t)
  choose q narrow bare using fun t => D.exists_bare (ψ k (g m₀) t)
  let x (t) : D.slow.Fˣ := ⟨D.outline.x () (ψ k (g m₀) t), D.outline.x () (-ψ k (g m₀) t), by simp [← AddChar.map_add_eq_mul], by simp [← AddChar.map_add_eq_mul]⟩
  have const {s} {W : P → ℝ} (m : s ∈ D.slow.self.secs W) : Tendsto (fun _ : ℕ × ℕ => s) iteratedPairUltrafilter (D.slow.self.nearby W) := m.elim fun _ ⟨m, e⟩ => e ▸ nearby_sec (.of_forall fun _ => m)
  have letter (r t : ℚ) (le : r ≤ t) : Tendsto (fun y : (ℕ × ℕ) × _ => ev y.2 * od (ev (q t y.1 * x t * (q r y.1 * x r)⁻¹).1))
      ((iteratedPairUltrafilter : Filter _) ×ˢ (D.slow.self.nearby ((t - r : ℝ) • U)).comap D.slow.self.embed) ((D.slow.self.nearby (((t - r : ℚ) : ℝ) • (U + D.tilt κ k (g m₀)))).comap D.slow.self.embed) := by
    have a := Divisors.add_mem IsConvex.zero (up k (g m₀) t).1
    have b := Divisors.add_mem (down k (g m₀) r).1 IsConvex.zero
    have ratio := nearby_mul a b (nearby_mul .zero (up ..).1 (narrow t) (const (up ..).2)) (nearby_mul (down ..).1 .zero (const (down ..).2)
      (nearby_inv (b := fun j => D.slow.self.embed (q r j)⁻¹.1) (narrow r) (by simp [← map_mul])))
    refine tendsto_comap_iff.2 (((nearby_mul (Divisors.smul_mem (sub_nonneg.2 (Rat.cast_le.2 le)) big.1) (Divisors.add_mem a b)
      ((Covers.nearby_move TestsBoundedBy.even _).comp (tendsto_comap.comp tendsto_snd)) ((Covers.nearby_move TestsBoundedBy.odd _).comp
        ((Covers.nearby_move TestsBoundedBy.even _).comp (ratio.comp tendsto_fst)))).congr fun y => ?_).mono_right (nearby_mono (le_of_eq ?_)))
    · change ev (D.slow.self.embed y.2) * od (ev (_ * _ * (_ * _))) = D.slow.self.embed _
      simp only [map_mul, hom_ev, map_odd₂, mul_inv_rev, Units.val_mul]; rfl
    generalize D.tilt κ k (g m₀) = υ; ext; simp; ring
  obtain ⟨j, near, exact⟩ := ((eventually_all.2 fun y : J => ((letter _ _ y.2).eventually (within y)).curry).and
    (𝓢.eventually_all.2 fun t _ => (narrow t).eventually (eventually_units half z))).exists
  choose! σ τ den num close using fun t m => exact t m ((q t j).isUnit.map _)
  let E : D.slow.self.Fnˣ →* D.slow.self.Fnˣ := Units.map ev.toMonoidHom
  let ι : D.slow.Fˣ →* D.slow.self.Fnˣ := Units.map D.slow.self.embed.toMonoidHom
  refine ⟨fun t => E ((σ t)⁻¹ * τ t * ι (x t)), eventually_curry_iff.2 ((𝓢.eventually_all.2 cauchy).mono fun m all => 𝓢.eventually_all.2 fun t mem => ?_), fun r mr t mt le b => ?_⟩
  · choose! N small using all t mem
    filter_upwards [deep m (N · / θ), (runs.mono_right Nat.hyperfilter_le_atTop).eventually_ge_atTop k] with i deep far
    have : D.slow.Effective (θ • p (m, i) - (θ / 2) • U - _) := (small _ far).mono (sub_le_sub_right (le_of_eq_of_le (by match_scalars <;> field_simp <;> ring)
      (sub_le_sub_right (smul_le_smul_of_nonneg_left deep θ0.le) _)) _)
    have cp := Divisors.smul_mem θ0.le (cv (m, i))
    refine ⟨isOrder_of (den t mem) (num t mem) (up ..).2 (map_mul ev ..) this cp (up ..).1,
      isOrder_of (num t mem) (den t mem) (down k (g m₀) t).2 (.trans (congrArg ev ?_) (map_mul ev ..)) (by rwa [neg_sub_neg, abs_sub_comm]) cp (down ..).1⟩
    exact (Apart.of_fixed fun γ => (map_smul D.slow.self.embed ..).symm.trans (congrArg _ (D.outline.scalar () γ _))).commute
  have rest : (q t j * x t * (q r j * x r)⁻¹).1 ∈ D.outline.shape.rest () := mul_mem (bare t j) ((Diagonal.True.isSub_field _).inv (u := q r j * x r) (bare r j))
  refine (near ⟨(⟨r, mr⟩, ⟨t, mt⟩, b), le⟩).mono fun a k mem => (k (mul_mem (D.outline.shape.copy _ _ _ mem)
    (D.outline.shape.copy _ _ _ (D.outline.shape.copy _ _ _ rest)))).mono fun i => .near ?_
  have gap {t} (m : t ∈ 𝓢) : ‖((σ t)⁻¹ * τ t * ι (x t)).1 - (ι (q t j * x t)).1‖ ≤ ξ := by
    rw [map_mul, Units.val_mul, Units.val_mul (ι _), ← sub_mul]; exact (rank_mul_le_left ..).trans (close t m)
  have key (a a' b b' : D.slow.self.Fnˣ) (s) : ‖s * od (E a * (E b)⁻¹).1 - s * od (ev (a' * b'⁻¹).1)‖ ≤ ‖a.1 - a'‖ + ‖b.1 - b'‖ := by
    rw [← map_inv, ← map_mul, ← mul_sub, ← map_sub, show (E _).1 = ev (a * b⁻¹).1 from rfl, ← map_sub,
      show (a * b⁻¹).1 - (a' * b'⁻¹).1 = (a - a') * b⁻¹.1 - a' * b⁻¹.1 * ((b - b') * b'⁻¹.1) by simp [mul_sub, sub_mul, mul_assoc]]
    grw [OpField.rank_mul_le_right, Variety.norm_hom, Variety.norm_hom, norm_sub_le]
    exact add_le_add (rank_mul_le_left ..) ((OpField.rank_mul_le_right ..).trans (rank_mul_le_left ..))
  dsimp only
  rw [map_mul D.slow.self.embed, hom_ev, map_odd₂, hom_ev]
  simpa only [← map_inv ι, ← map_mul ι] using! (key _ _ _ _ (ev (D.slow.self.embed a))).trans (add_le_add (gap mt) (gap mr))

end Whole.Data
end FormsAsCovers.Summit.Robustness
