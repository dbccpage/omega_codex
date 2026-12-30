import Gln.GaussianModel.RankTwo.MainComponent.Frames.Main
import Gln.GaussianModel.RankTwo.MainComponent.Frames.PermutedGrids
import Gln.GaussianModel.RankTwo.Points.Balance.Frames.Main

noncomputable section
namespace RankTwoForms.Component.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Points Balance

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K}

section
variable {P : Type} {w : Weight P} {X Y : Samp K P} {𝒩 : Nets K w} {d : ℝ}

theorem share_congr {A B : P → K.Sub Unit} (h : (w fun z => dist (A z) (B z)) ≤ 0) (N : K.Sub Unit) : w.share A N = w.share B N :=
  eq_of_abs_sub_nonpos ((w.abs_share_sub_le_kernel A B N).trans h)

theorem Near.mean_rank (h : Near w X Y 0) : w X.rank = w Y.rank := by
  obtain ⟨N, A, B, _, _, rfl, rfl, h⟩ := h
  simp only [Samp.mean_rank_sampled, share_congr h]

theorem Near.allDeg (h : Near w X Y 0) (k : 𝒩.AllDeg Y d) : 𝒩.AllDeg X d := fun M i => by
  obtain ⟨_, i, N, A, B, _, _, rfl, rfl, h⟩ := h.exists_iso i
  refine 𝒩.deg_samp_iff.2 fun Θ t m p => ?_
  have a := 𝒩.len_sub_le (A := A) (A' := fun z => A z ⊔ B z) (Y := lat N) (Z := twist Θ (lat N)) (fun z => sup_le_sup_left (sub.mono le_sup_left) _)
    (by within) p (by within) (by within)
  have b : 𝒩.len (fun z => A z ⊔ B z) (lat N) (twist Θ (lat N)) m ≤ 𝒩.len B (lat N) (twist Θ (lat N)) m := by
    refine 𝒩.line_mono _ _ (.of_forall fun x r π => mul_le_mul_of_nonneg_left ?_ x.unit_pos.le) (Row.bdd_len' (by within)) (Row.bdd_len' (by within))
    exact len_mono_right _ (x.row_le_row (A := B) (A' := fun z => A z ⊔ B z) (fun z => by gcongr; exact le_sup_right) r _)
      ⟨Θ, Finset.le_inf fun _ _ => le_sup_of_le_left le_sup_left⟩
  have e := share_congr (w := w) (A := A) (B := fun z => A z ⊔ B z)
    (h.trans' (w.mono fun z => by simpa only [sup_idem, dist_self, zero_add] using dist_sup_sup (A z) (A z) (A z) (B z)))
  rw [mean_gap_self t, mean_gap_self t, e, sub_le_sub_iff_right] at a
  rw [share_congr h]
  exact a.trans (b.trans (𝒩.deg_samp_iff.1 (k i) Θ t m p))

end

variable {Q : Sample S f} {w : Weight Q.P} {s : Multiset Member} {O : Samp K Q.P}

theorem exists_near_piece (h : Q.IsPiece w.ae s O) : ∃ Y Z, Y.Iso O ∧ Near w Y Z 0 ∧ IsPiece Z (Q.plain s) := by
  obtain ⟨A, B, C, C', a, b, e, t, i, l⟩ := h
  exact ⟨_, _, i, ⟨_, _, _, b, inferInstance, rfl, sampled_inf_kernel .., by rw [w.eq_of_tendsto t, mul_zero]⟩, _, _, A, a, f.mono l, e, rfl⟩

theorem eventually_skewParameterFilter {ξ : ℝ} (p : 0 < ξ) (R : ℝ) : ∀ᶠ m in skewParameterFilter, m.1 ∈ Set.Ioo 0 ξ ∧ 0 < m.1 / m.2 ∧ ∀ j : ℕ, j * m.1 ≤ R → j * (m.1 / m.2) ≤ ξ := by
  filter_upwards [Grid.smallSkew_mem p, eventually_bind.2 (.of_forall fun _ => ((eventually_gt_atTop 0).and (eventually_ge_atTop (R / ξ))).prod_inr _)]
    with m h ⟨r, l⟩
  exact ⟨h, div_pos h.1 r, fun j le => by rw [← mul_div_assoc, div_le_iff₀' r]; exact le.trans ((div_le_iff₀ p).1 l)⟩

theorem slight {𝓢 : Surface K Q.P} {G : Grids K 𝓢.w} (e : 𝓢.grids = G.shuffle) (h : Q.IsGeneric 𝓢.w) (fill : Grid.BlocksFill G Q.member)
    (rows : ∀ {s t σ O M}, 𝓢.Piece s σ O → (O * Q.plain t).Iso M →
      G.RowBound M (Member.degree s 0 / σ + Member.degree t 0) ∧ 𝓢.gauss.Sees M (Member.degree s 0 / σ + Member.degree t 0))
    (columns : ∀ t, G.swap.RowBound (Q.plain t) (Member.degree t 1)) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ η > 0, ∀ σ > 0, ∀ᶠ m in skewPairFilter, ∀ t M, 𝓢.Small (m.1.turn t, m.2.turn t) σ η M → 𝓢.Slight (m.1.turn t, m.2.turn t) ε M := by
  refine ⟨ε / 9, by positivity, fun σ σ0 => ?_⟩
  have ξ0 : 0 < min σ 1 * (ε / 9) := by positivity
  obtain ⟨ζ, lζ, ζ0, ζ1⟩ := ((small ((ε⁻¹ + ε + 1) * ·) _ (by simpa using ξ0)).and (Ioo_mem_nhdsGT (lt_min one_pos ε0))).exists
  obtain ⟨ζ1, ζε⟩ := lt_min_iff.1 ζ1
  have ζ2 : ζ ^ 2 ≤ ζ := by nlinarith
  obtain ⟨U, u, both⟩ := fill.both_turn (ε⁻¹ + ε) _ (pow_pos ζ0 2)
  have late := (eventually_skewParameterFilter ξ0 (ε⁻¹ + ε)).and u
  refine eventually_map.2 ((late.prod_mk late).mono ?_)
  rintro ⟨⟨δ, r⟩, δ', r'⟩ ⟨⟨⟨⟨δ0, δ1⟩, q, x⟩, u⟩, ⟨⟨δ0', δ1'⟩, q', x'⟩, u'⟩ v M small
  replace both := both _ u' _ u v v
  dsimp only at *
  have ξ1 : min σ 1 * (ε / 9) ≤ ε / 9 := mul_le_of_le_one_left (by positivity) (min_le_right ..)
  refine ⟨by simp only [Member.turn_scale, Member.of_zero δ0]; linarith, by simp only [Member.turn_scale, Member.mirror_of, Member.of_one δ0']; linarith, fun {j k} lj lk X i => ?_⟩
  obtain ⟨τ, lτ, s, σ', O, j', k', o, share, deg, lj', lk', iso⟩ : ∃ τ ≥ min σ 1, 𝓢.Small ((skew δ r).turn v, (skew δ' r').mirror.turn v) τ (ε / 9) X := by
    obtain rfl | rfl : X = 1 ∨ X = M := by simpa using i
    exacts [⟨1, min_le_right .., 0, 1, 1, 0, 0, .plain 𝓢 0, by simp [pair]; positivity⟩, ⟨σ, min_le_left .., small⟩]
  have τ0 : 0 < τ := lτ.le.trans_lt' (by positivity)
  have ξ2 : min σ 1 * (ε / 9) ≤ τ * (ε / 9) := by gcongr
  replace iso := iso.mul_right (Q.plain (pair ((skew δ r).turn v, (skew δ' r').mirror.turn v) j k))
  rw [mul_assoc, ← Q.plain_add, ← pair_add] at iso
  have s₀ : ((skew δ r).turn v).scale 0 = δ := by simp [δ0]
  have s₁ : ((skew δ' r').mirror.turn v).scale 1 = δ' := by simp [δ0']
  simp only [s₀, s₁] at lj lk lj' lk' ⊢
  have J : (j' + j : ℕ) * δ ≤ ε⁻¹ + ε := by push_cast; linarith
  have L : (k' + k : ℕ) * δ' ≤ ε⁻¹ + ε := by push_cast; linarith
  have Z : (0 : ℕ) * δ ≤ ε⁻¹ + ε ∧ (0 : ℕ) * δ' ≤ ε⁻¹ + ε := by simp; positivity
  replace x := x _ J; replace x' := x' _ L
  have le : Member.degree s 0 / σ' + Member.degree (pair ((skew δ r).turn v, (skew δ' r').mirror.turn v) (j' + j) (k' + k)) 0 ≤ j * δ + ε := by
    grw [(div_le_iff₀' o.pos).2 ((deg 0).trans (mul_le_mul_of_nonneg_right share (by positivity)))]
    simp [pair, δ0, q'] at x' ⊢; linarith
  refine ⟨fun i => e ▸ (rowBound_mono (rows o (iso.trans i)).1 le).shuffle, fun {M} i => e ▸ Grids.columns_shuffle fun 𝒩 lim => ?_,
    e ▸ Grids.Fills.shuffle ?_, sees_mono (rows o iso).2 le⟩
  · obtain ⟨Y, Z', y, n, z⟩ := exists_near_piece (o.1.mono le_sup_left)
    have A := both 0 _ Z.2 J; have B := both _ 0 L Z.1
    rw [pow_zero, one_mul, ← Q.plain_replicate] at A; rw [pow_zero, mul_one, ← Q.plain_replicate] at B
    have d := ((hasDegrees lim (fun t M i => by simpa using (rows (t := t) (.plain 𝓢 0) (by simpa using i)).1) columns).piece h z τ0 (ξ := ε / 9) (by positivity)
      (by rw [← n.mean_rank, y.rank_eq, o.mean_rank, (Surface.Piece.plain 𝓢 s).mean_rank, one_mul]; gcongr)
      (((lim.fills A (by simp) (by positivity) (by linarith)).thick (by simp) (by positivity) ζ0 ζ1.le).mono (by grw [J, lζ, ξ2]))
      (((lim.swap.fills (fills_swap B) (by simp) (by positivity) (by linarith)).thick (by simp) (by positivity) ζ0 ζ1.le).mono (by grw [L, lζ, ξ2]))
      (by simp [δ0, q'] at x' ⊢; linarith [deg 0]) (by simp [δ0', q] at x ⊢; linarith [deg 1])).2
    have n := zero_mul (M₀ := ℝ) _ ▸ n.mul (V := Q.plain (pair ((skew δ r).turn v, (skew δ' r').mirror.turn v) (j' + j) (k' + k))) fun _ => Q.rank_plain
    have i := ((y.mul_right _).trans iso).trans i
    rw [mul_assoc Z', ← Q.plain_add] at d
    rw [← i.rank_eq, n.mean_rank]
    exact n.allDeg (d.mono (mul_le_mul_of_nonneg_right (by push_cast; linarith) mean_rank_nonneg)) i
  · have r (z) : X.rank z = σ' * (1 / 2) ^ (s.card + j' + k') := by
      have := congrFun iso.rank_eq z
      simp only [Samp.rank_mul, o.rank, Sample.rank_plain, pair, Multiset.card_add, Multiset.card_replicate] at this
      exact mul_right_cancel₀ (by positivity) (this.symm.trans (by ring))
    rw [pair, Q.plain_add, Q.plain_replicate, Q.plain_replicate, mul_comm (_ ^ j)]
    exact ((both k j (by linarith) (by linarith)).mul (.of_forall r)).mono (by linarith) (by linarith) (by linarith)

end RankTwoForms.Component.Frames
