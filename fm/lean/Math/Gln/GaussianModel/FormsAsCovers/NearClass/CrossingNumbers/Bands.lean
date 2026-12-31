import Gln.GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.DegreeFormula
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.BandFormula

namespace FormsAsCovers.Near.Cross
open Filter Tests Tests.Space Tests.Global Grand Grand.Limit FormsAsCovers.Tube NumberField IsDedekindDomain
open FormsAsCovers.Graph (graph band step)
open MvPolynomial (X)
open scoped ContDiff
variable {n m N j : ℕ} {P : Type} [Divisors P] {S : Set P} {c : P → Chain n} {d : P → Chain m} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N]
  [HasField m] [FormsAsCovers.Graph.RankOne m] [FormsAsCovers.Graph.IsGauss (Fld m)] [IsPrincipalIdealRing (𝓞 (Fld m))] {v : HeightOneSpectrum (𝓞 (Fld n))} {ψ ψ' : ℝ → ℝ} {σ : ℝ}

structure IsProfile (ψ : ℝ → ℝ) (σ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  near (t) : ψ t ≠ 0 → |t - σ| ≤ 1 / 5

theorem IsProfile.compact (h : IsProfile ψ σ) : HasCompactSupport ψ := .of_support_subset_isCompact (isCompact_closedBall σ _) h.near

theorem hasNumber (h : AtPrime N S c d v) (K : Charts S c (fun p => graph (d p)) N) (three : 3 ≤ frank n) (pos : j ≠ 0) {f g u : Lattices n N → ℝ}
    (rf : K.net.Rapid {x | |spot x - σ| ≤ 1 / 5} f) (rg : K.net.Rapid {x | |spot x - (σ - j * step v)| ≤ 1 / 5} g) (su : u ∈ K.atlas.smooth)
    (near : IsProfile ψ σ) (mem : ∀ t, ψ t ∈ Set.Icc 0 1) (far : IsProfile ψ' (σ - j * step v)) {Ω} (big : Tests.Below (fibre S c v) Ω)
    (big' : Tests.Below (fun p : S => band (d p) ψ') Ω) (cross : K.net.Crossing f g u (strict N S c d ψ) (fibre S c v) Ω (fun p => band (d p) ψ') K.xi) :
    HasNumber K.net f g (fun x => ψ (spot x) * (ψ' (spot x - j * step v) * (u x * f x))) (strict N S c d ψ) (fun p => band (d p) ψ') (fibre S c v) Ω := by
  obtain ⟨⟨H, _, bounded⟩, _, -, O⟩ := And.intro K.net_bounded h.isGood
  have two := Real.log_two_gt_d9
  have sp := FormsAsCovers.Graph.GraphBandOrders.step_pos (v := v)
  have long : Real.log 2 ≤ j * step v := O.two.trans (le_mul_of_one_le_left sp.le (Nat.one_le_cast_iff_ne_zero.2 pos))
  have fin (p m) := (h.finite p m).2
  have b := K.admits (I := {t | |t - σ| ≤ 1 / 5}) h.dets fin h.tropical near.smooth near.compact (fun t => (mem t).2) fun t m r n => by
    rw [abs_lt]; constructor <;> linarith [abs_le.1 m.out, abs_le.1 (near.near r n)]
  obtain ⟨-, a, cv, ea⟩ := strict_concave (N := N) K.units h.dets fin near.smooth near.compact
  have dz := mem_div O.flat.1
  have single {p : S} {ψ : ℝ → ℝ} {σ t} (near : IsProfile ψ σ) (ne : graph (d p) t ≠ 0) (l : |t - σ| ≤ 1 / 5) : band (d p) ψ = graph (d p) t * ψ t :=
    tsum_eq_single t fun r => not_imp_comm.1 fun n => graph_apart (h.dets.fixed p) (left_ne_zero_of_mul n) ne
      (by rw [abs_lt]; constructor <;> linarith [abs_le.1 l, abs_le.1 (near.near r (right_ne_zero_of_mul n))])
  have le {o p} (e : 0 < (K.patch o).e p) : duration (K.sees o p) ≤ graph (d p) (spot (K.point o p)) :=
    h.duration_le (x := K.basis o p) (mul_mem o.2 ((K.isChart o).linear e)) ((K.isChart o).stays e)
  have ne {o p} (e : 0 < (K.patch o).e p) : graph (d p) (spot (K.point o p)) ≠ 0 := (((K.isChart o).stays e).duration_pos.trans_le (le e)).ne'
  have main {o p} (e : 0 < (K.patch o).e p) : (K.patch o).main p = graph (d p) (spot (K.point o p)) - duration (K.sees o p) := (K.isChart o).main e
  have core {o p} (e : 0 < (K.patch o).e p) (m : K.point o p ∈ K.core o) : (K.patch o).e p = duration (K.sees o p) - (c p).zp N := by rw [(K.of_core e m).1, view_zParameter]
  have b' : K.atlas.Admits {x | |spot x - (σ - j * step v)| ≤ 1 / 5} (strict N S c d ψ ⊓ fibre S c v) 1 := by
    refine ⟨inf_div b.div dz, le_inf b.nonneg O.nonneg, one_pos, fun o p (e : 0 < (K.patch o).e p) k (m : |spot (K.point o p) - _| ≤ _) => ?_⟩
    change min _ _ ≤ 1 * ((K.patch o).e p + (K.patch o).main p)
    obtain q | q := le_or_gt (min (strict N S c d ψ p) (fibre S c v p)) 0
    · linarith [le e, main e]
    rw [lt_min_iff] at q
    have zero := O.level p q.2
    have eq : strict N S c d ψ p = band (d p) ψ := by have := q.1; simp only [strict, zero] at this ⊢; clear * - this; grind
    obtain ⟨t, n⟩ : ∃ t, graph (d p) t * ψ t ≠ 0 := not_forall.1 fun z => by simp [eq, band, z] at q
    obtain ⟨n, n'⟩ := mul_ne_zero_iff.1 n
    have e₁ : band (d p) ψ ≤ graph (d p) t := (single near n (near.near t n')).trans_le (mul_le_of_le_one_right (FormsAsCovers.Graph.graph_nonneg ..) (mem t).2)
    have e₂ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (show -t ≤ -spot (K.point o p) by linarith [abs_le.1 m, abs_le.1 (near.near t n')]))
      (mul_nonneg ((c p).fieldMirror.zFin_nonneg v) sp.le)
    have e₃ := (h.mass n).2
    rw [core e k, main e, zero, eq, sub_zero, add_sub_cancel, one_mul]
    refine le_trans ?_ (h.mass (ne e)).1
    generalize Real.exp (-t) * _ = a, Real.exp (-spot _) * _ = b at e₂ e₃
    clear * - e₁ e₂ e₃; grind
  obtain ⟨B, B', cB, cB', eB⟩ := h.dets.flatOn_finite_band far.smooth far.compact
  have dB := (band_mem_div h.dets fin far.smooth far.compact).1
  have on (p) (q : 0 < (strict N S c d ψ ⊓ fibre S c v) p) := eB p (finite_of_strict h.dets (lt_min_iff.1 q).1)
  refine IsCrossing.hasNumber K.net bounded ⟨⟨b.div, b.nonneg⟩, ⟨dz, O.nonneg⟩, big, mem_small.2 ⟨dB, big'⟩,
      ⟨_, (space S).sup_mem cv O.flat.2, fun p q => by simp [← @ea p (lt_min_iff.1 q.out).1, neg_inf]⟩,
      cls_eq_zero.1 (cls_flat ⟨⟨_, ⟨B, cB, rfl⟩, fun p q => (on p q).1⟩, _, ⟨B', cB', rfl⟩, fun p q => neg_eq_iff_eq_neg.2 (on p q).2⟩ dB),
      cls_eq_zero.1 (cls_flat ⟨⟨_, O.flat.1, fun _ _ => rfl⟩, _, O.flat.2, fun _ _ => rfl⟩ dz)⟩ three cross
    ⟨b'.div, b'.nonneg, b.pos, fun i p e c s => inf_le_left.trans (b.le i p e c s)⟩ b' rf rg su (K.smooth_profile (near.smooth.of_le (by simp)))
    (K.smooth_profile (ψ := fun t => ψ' (t - j * step v)) ((far.smooth.of_le (by simp)).comp (by fun_prop))) K.xi_null (fun o i i' => ?_)
    fun o p (e : 0 < (K.patch o).e p) k (m : |spot (K.point o p) - σ| ≤ _) => ?_
  · refine null_mono (K.link_null o (D := {p | K.point o p ∈ K.core o}.indicator (fibre S c v) ⊓ (K.patch o).piece i i') (K.patch o).isLabel.div (fun p q => ?_) i i')
      fun p _ => le_inf le_rfl inf_le_right
    obtain ⟨a, b⟩ := lt_min_iff.1 q
    rw [core (b.trans_le (Patch.piece_le _ _ _ p)) (indicator_pos.1 a).1, O.level p (indicator_pos.1 a).2, sub_zero]
  change Profiles _ _ _ ((K.patch o).e p) ((K.patch o).main p) (ψ (spot (K.point o p))) (ψ' (spot (K.point o p) - _))
  obtain ⟨⟨ψ₀, ψ₁⟩, l, z₀, g₀⟩ := And.intro (mem (spot (K.point o p))) (And.intro (le e) (And.intro ((c p).fibreWeight_nonneg N) (FormsAsCovers.Graph.graph_nonneg (d p) (spot (K.point o p)))))
  rw [strict, single near (ne e) m, main e]
  refine ⟨mem _, sub_nonneg.2 l, max_le ?_ (by positivity), fun q => le_max_of_le_left ?_, fun q deep => ?_⟩
  · rw [core e k]; clear * - ψ₀ ψ₁ l z₀; nlinarith
  · rw [core e k, O.level p q]; clear * - ψ₀ l; nlinarith
  replace deep : fibre S c v p < graph (d p) (spot (K.point o p)) := deep.trans_le (max_le ((sub_le_self _ z₀).trans (mul_le_of_le_one_right g₀ ψ₁)) g₀)
  have down (i : ℕ) : graph (d p) (spot (K.point o p) - i * step v) ≠ 0 := by
    obtain ⟨w, s, legs⟩ := h.legs
    induction i with
    | zero => simpa using ne e
    | succ i ih => simpa [s, add_mul, sub_sub] using (FormsAsCovers.Graph.GraphBandOrders.graph_down (v := w) (h.dets.fixed p) ((legs p p.2).1 ▸ pos_of_mul_pos_left q sp.le) ih).1
  have e₁ := (h.mass (ne e)).2 ((min_le_left ..).trans_lt deep)
  have e₂ := mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (show -spot (K.point o p) < -(spot (K.point o p) - j * step v) by linarith))
    (pos_of_mul_pos_right (q.trans_eq e₁.symm) (Real.exp_nonneg _))
  rw [e₁] at e₂
  have e₃ := h.mass (down j)
  rw [min_eq_left e₂.le] at e₃
  rw [single far (down j) (by simpa using m), mul_comm, e₃.1.antisymm (not_lt.1 fun l => e₂.ne' (e₃.2 l))]

end FormsAsCovers.Near.Cross
