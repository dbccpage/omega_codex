import Gln.GaussianModel.RankTwo.Points.RandomPoints.SmallNumbers.Defs
import Gln.GaussianModel.RankTwo.Points.RandomPoints.SmallNumbers.Replacement
import Gln.GaussianModel.RankTwo.Points.Line.MemberDirections
import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.FarLines

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Line Weight Filter Topology Finset Function
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α : Type} [Fintype α] {n : ℕ}

theorem ae_pow_le_successive {σ : Weight ℕ} [σ.IsMean] (h : σ.ae ≤ atTop) : ∀ n, (σ.pow n).ae ≤ successive n
  | 0, _, m => Eventually.of_forall fun z => Subsingleton.elim ![] z ▸ m
  | n + 1, s, m => (Weight.ae_iff _).2 <| (pow_succ_apply' ..).trans <| by
    have k : ∀ᶠ y in (σ.pow n).ae, σ.prob {z | Fin.snoc y z ∉ s} = 0 :=
      ae_pow_le_successive h n ((eventually_bind.1 m).mono fun _ k => σ.ae_iff.1 ((eventually_map.1 k).filter_mono h))
    exact ((σ.pow n).congr_ae k).trans (show _ = (0 : ℝ) by simp)

theorem eventually_fits (m : α → Member) : ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ l in farLegs, b * l.2 ≤ a * l.1 ∧ ∀ k, Fits l (b * l.2) (a * l.1) (m k) := by
  obtain ⟨b, q, lo⟩ := exists_pos_le fun k => (m k).pos 1
  obtain ⟨a, p, hi⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun k => eventually_ge_atTop ((m k).scale 0))).exists
  refine ⟨a, p, b, q, ?_⟩
  filter_upwards [farLegs_ordered (.of a b), eventually_all.2 fun k => farLegs_ordered (m k)] with l o h
  exact ⟨by simpa [p, q] using o, fun k => ⟨by positivity, by grw [lo k], h k, by grw [hi k]⟩⟩

theorem scattered_directions_generic (x : α → Entry (Fin n)) {t : (α → Problem) → ℝ} {t₀ : ℝ} (R : ℝ) (bdd : Bdd t)
    (lim : ∀ B, Tendsto (fun c => t (c.array x)) (genericRows B) (𝓝 t₀))
    (near : ∀ ε > 0, ∃ h > 0, ∀ P Q, (∀ a, Near h (P a) (Q a)) → |t P - t Q| ≤ ε)
    (line : ∀ δ > 0, ∃ C > 0, ∀ l w s, 0 < w → w ≤ s → (∀ a, Fits l w s (x a).2) → ∀ B, Settled (C * (s / w)) δ fun z => t fun a => entryAt l B z (x a)) :
    ∀ ε > 0, ∃ c > 0, ∀ᶠ l in farLegs, ∀ (σ : Weight Qbar) [σ.IsMean], (∀ z, σ.prob {z} ≤ c * (l.2 / l.1)) → ∀ B, (∀ i, size (B i) ≤ R) →
      (σ.pow n fun z => |(t fun a => entryAt l B z (x a)) - t₀|) ≤ ε := fun ε e => by
  have e : 0 < ε / 3 := by positivity
  have bd : Bdd fun P => |t P - t₀| := by fun_prop
  obtain ⟨M, m⟩ := id bd
  obtain ⟨δ, d, H⟩ := exists_settled Qbar n M e
  obtain ⟨C, _, line⟩ := line δ d
  obtain ⟨a, _, b, _, fits⟩ := eventually_fits fun a => (x a).2
  obtain ⟨c, p, H⟩ := H (C * a / b) (by positivity)
  obtain ⟨h, o, close⟩ := near _ e
  have move (B : Fin n → G) : ∀ᶠ A in 𝓝 B, ∀ k i, move ((x k).2.g * A i * ((x k).2.g * B i)⁻¹) ≤ h :=
    eventually_all.2 fun k => eventually_all.2 fun i => 
      ((continuous_move.comp' (((continuous_apply i).const_mul _).mul_const _)).tendsto' B 0 (by rw [mul_inv_cancel, move_one])).eventually_le_const o
  obtain ⟨S, -, cover⟩ := (isCompact_pi_infinite fun _ : Fin n => isCompact_size_le R).elim_nhds_subcover _ fun B _ => move B
  refine ⟨c, p, ?_⟩
  filter_upwards [fits, S.eventually_all.2 fun B _ => eventually_genericRows.1 (Metric.tendsto_nhds.1 (lim B) _ e)] with l fits lim σ _ thin A r
  obtain ⟨B, i, move⟩ := Set.mem_iUnion₂.1 (cover r)
  let ζ := ultrafilterLimitMean (hyperfilter ℕ)
  have far : ζ.ae ≤ atTop := by simpa [ζ] using Nat.hyperfilter_le_atTop
  have one : ((ζ.map ((↑) : ℕ → Qbar)).pow n fun z => |(t fun a => entryAt l B z (x a)) - t₀|) ≤ ε / 3 := by
    rw [Weight.map_pow]
    refine ((ζ.pow n).mono_ae (g := fun _ => ε / 3) (ae_pow_le_successive far n ((lim B i).mono fun z k => le_of_eq_of_le ?_ k.le)) (bd.comp _)).trans (by simp)
    refine congrArg (|· - t₀|) (eq_of_forall_dist_le fun ε e => ?_)
    obtain ⟨h, o, near⟩ := near ε e
    refine near _ _ fun k => .mono ?_ o.le
    have f := fits.2 k
    rw [Rows.array]
    generalize x k = y at f
    obtain ⟨g | i, m⟩ := y
    · exact .refl
    · simpa [entryAt, Member.problem, mul_assoc] using (Near.upper_nat (B := m.g * B i) (α := 0) f.legs (z i)).symm
  have two := H (div_pos l.2.pos l.1.pos) (by convert (line l _ _ (by positivity) fits.1 fits.2 B).abs_sub t₀ using 1; field) (fun z => m fun a => entryAt l B z (x a))
    σ (ζ.map (↑)) thin fun z => by
      refine le_of_eq_of_le ?_ (show 0 ≤ _ by positivity)
      have := (Nat.cast_injective (R := Qbar)).tendsto_cofinite.eventually (eventually_cofinite_ne z)
      simpa [Set.preimage] using ζ.ae_iff.1 (this.filter_mono (far.trans Nat.cofinite_eq_atTop.ge))
  have three := (σ.pow n).abs_sub_le_const (f := fun z => |(t fun a => entryAt l B z (x a)) - t₀|) (g := fun z => |(t fun a => entryAt l A z (x a)) - t₀|)
    (c := ε / 3) fun z => (abs_abs_sub_abs_le ..).trans <| by
      rw [sub_sub_sub_cancel_right]
      refine close _ _ fun k => ?_
      have f := move k
      generalize x k = y at f
      obtain ⟨g | i, m⟩ := y
      · exact .mono .refl o.le
      · simpa only [Problem.translate_mk, inv_mul_cancel_right] using!
          (Near.of_move (P := ⟨m.g * B i, _, _, z i⟩) _).mono (f i)
  linarith [(abs_le.1 three).1]

theorem Scattered.of_generic {Y : Rules W} (g : Y.HasGeneric) : Scattered Y where
  ex m R ε e := by
    have C := Y.C_pos
    refine (scattered_directions_generic (n := 1) (fun _ : Unit => (.inr 0, m)) (t := fun P => Y.ex (P ())) (t₀ := 0) R (.of_le (fun _ => Y.ex_nonneg _) fun _ => Y.ex_le _) (fun B => ?_)
      (fun ε e => ⟨ε / Y.C, by positivity, fun P Q h => (Y.ex_near (h ())).trans_eq (by field)⟩)
      (fun δ d => ⟨4 * Y.C ^ 2 / δ ^ 2, by positivity, fun l w s _ _ f B z i => ?_⟩) ε e).imp fun c h => ⟨h.1, h.2.mono fun l h σ _ t B r => ?_⟩
    · simpa [Rules.surplus, Entry.letter, g.least_moving, Rows.array] using g.tendsto_surplus B (.inr 0, m)
    · obtain ⟨T, c, h⟩ := exists_ex_le Y (f ()) (B 0) d
      refine ⟨T, c.trans_eq (by ring), limitEx Y (m.problem (direction (B 0) l 0)), fun y o => ?_⟩
      simpa [entryAt, Subsingleton.elim i 0] using! (abs_of_nonneg (sub_nonneg.2 (limitEx_le Y _))).trans_le (sub_le_iff_le_add'.2 (h y o))
    · simpa [pow_succ_apply, entryAt, abs_of_nonneg, Y.ex_nonneg] using h σ t (fun _ => B) fun _ => r
  test {α} _ n p x K R k := by
    have := Fintype.ofFinite α
    have C := Y.C_pos
    refine scattered_directions_generic x (t := fun P => rk (blockOf Y.val p P ⊓ K)) R (.of_le (fun _ => rk_nonneg _) fun _ => rk_mono inf_le_right)
      (fun B => g.tendsto_generic B p x k) (fun ε e => ?_) fun δ d => ?_
    · obtain ⟨η, o, l⟩ := exists_pos_mul_lt e (Fintype.card α)
      refine ⟨η ^ 2 / Y.C, by positivity, fun P Q h => (abs_rk_sub_le ..).trans ((dist_inf_inf ..).trans (le_trans ?_ l.le))⟩
      simpa [blockOf, dist_sigma] using sum_le_sum (s := univ) fun a _ => le_of_pow_le_pow_left₀ two_ne_zero o.le ((Y.dist_near (h a)).trans_eq (by field))
    set N : ℝ := 9 * (∑ _ : α, 4 * Y.C ^ 2) + 8
    obtain ⟨η, o, one, l⟩ : ∃ η > 0, η ≤ 1 ∧ η * N ≤ δ := ⟨min 1 (δ / N), by positivity, min_le_left .., (le_div_iff₀ (by positivity)).1 (min_le_right ..)⟩
    refine ⟨N / η ^ 4, by positivity, fun l w s q le f B z i => ?_⟩
    have r a : IsRational W w s (4 * Y.C ^ 2) fun y => Y.val (entryAt l B (update z i y) (x a)) := by
      have f := f a
      generalize x a = y at f
      have const (X : L.Sub Unit) := (IsRational.const (W := W) q le X).mono (n' := 4 * Y.C ^ 2) (by positivity)
      obtain ⟨g | j, m⟩ := y
      · exact const (Y.member (.ofPoint g.g l.1 l.2 g.sheet) m)
      obtain rfl | e := eq_or_ne j i
      · simpa [entryAt] using! isRational_member Y f (B j)
      · simpa [entryAt, e] using const _
    obtain ⟨T, c, h⟩ := ((IsRational.sigma q le fun a => (r a).perm (p a)).inf_const K).exists_regular (pow_pos o 2) (pow_le_one₀ o.le one)
    exact ⟨T, c.trans_eq (by ring), _, fun y m => (h y m).2.trans (by rw [Real.sqrt_sq o.le]; linarith)⟩

end RankTwoForms.Points
