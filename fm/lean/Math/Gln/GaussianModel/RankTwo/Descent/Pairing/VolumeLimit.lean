import Gln.GaussianModel.RankTwo.Descent.Pairing.ExtremalProduct
import Gln.GaussianModel.RankTwo.Descent.Classes.Projection
import Gln.GaussianModel.RankTwo.TameSystems.Limit.ClassConvergence

namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
variable {k : Lin} [Tensor k] [Complete k] {T : Surf k} {X A A' F W V : ℕ → Sys (Fun k)} {ν ν' : T.SystemClass₂} {c : Fin 2 → ℝ} {d m z θ Λ : ℝ}

theorem Fixed.tilt_le_fst {Y} (y : T.Fixed Y) (i) (l : 0 ≤ Λ) : (T.V.height i).tilt Y Λ ≤ (T.cls Y).1 i := by
  rw [y.cls_fst]
  refine le_trans (y.over.le_tilt l (.of_forall fun _ => ?_)) (y.over.tilt_le_of_nat (Varieties.Rational.tilt_le y i) l)
  show _ * 1 ≤ (T.V.height i).tilt Y (Λ * 1); simp

variable (T) in
structure Approaches (A : ℕ → Sys (Fun k)) (ν : T.SystemClass₂) : Prop where
  fixed (n) : T.Fixed (A n)
  tendsto : Tendsto (fun n => T.cls (A n)) (hyperfilter ℕ) (𝓝 ν)
  tails : ∀ ε > 0, ∃ Λ ≥ 0, ∀ᶠ n in hyperfilter ℕ, ∀ i, (T.cls (A n)).1 i - ε ≤ (T.V.height i).tilt (A n) Λ

theorem Approaches.converges (h : T.Approaches A ν) : T.V.family.Converges A := by
  have o : T.V.family.Over A := .of_forall fun n => (h.fixed n).isOver
  have lim (i) := tendsto_pi_nhds.1 h.tendsto.fst_nhds i
  have tilt (i) {Λ} (l : 0 ≤ Λ) : Tendsto (fun n => (T.V.height i).tilt (A n) Λ) (hyperfilter ℕ) (𝓝 (T.V.family.tilt A i Λ)) :=
    (o.tendsto_tilt i l).congr fun n => by show (T.V.height i).tilt (A n) (Λ * 1) / 1 = _; simp
  obtain ⟨r, le⟩ := o.rational fun i Λ => le_of_tendsto_of_tendsto' (tilt i Λ.cast_nonneg) (lim i) fun n => (h.fixed n).tilt_le_fst i Λ.cast_nonneg
  refine ⟨r, .of_forall h.fixed, fun i => ?_⟩
  rw [(le i).antisymm (le_of_forall_sub_le fun ε e => by
    obtain ⟨Λ, l, t⟩ := h.tails ε e
    exact (le_of_tendsto_of_tendsto ((lim i).sub_const ε) (tilt i l) (t.mono fun _ t => t i)).trans (o.tilt_le_of_nat (r.tilt_le i) l))]
  exact (lim i).congr fun n => ((h.fixed n).cls_fst i).trans (div_one _).symm

theorem Approaches.proj (h : T.Approaches A ν) : T.proj (T.V.family.cls A) = ν :=
  Prod.ext (tendsto_nhds_unique (tendsto_fst_proj h.converges) h.tendsto.fst_nhds) <| .symm <| sub_eq_zero.1 <| inner_self_eq_zero (𝕜 := ℝ) |>.1 <|
    tendsto_nhds_unique (tendsto_const_nhds.inner (h.tendsto.snd_nhds.sub_const _)) (tendsto_inner_proj h.converges _)

theorem le_dot_of_hull (x : T.V.family.Extremal X θ) (a : T.Approaches A ν) (a' : T.Approaches A' ν') (f : T.V.family.Box F c) (w : T.V.family.Rational W)
    (w0 : T.V.family.cls W = 0) (v : T.V.family.Box V fun _ => z) (sum : ∀ i, ν.1 i + ν'.1 i + 2 * c i = z)
    (e : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, Sys.Embeds T.V.const ε (A n * F n * W n * (A' n * F n)) (V n))
    (h : T.V.family.hull (X * V) ((4 + z) ^ 2) + m - (z + 1) ^ 2 ≤ T.V.family.hull (X * (A * F * W)) ((4 + z) ^ 2))
    {b : ℝ} (deg : ν.1 0 + ν.1 1 + 2 ≤ d) (low : ∀ i, b ≤ c i) (b1 : 1 ≤ b) (big : (c 0 + d) * (c 1 + d) ≤ b * (c 0 + c 1 - 1)) (z0 : 0 ≤ z) :
    letI ξ := T.proj (T.V.family.cls X) + (ν + (c, 0))
    m - (5 + 10 * z + 10 * (4 + z) ^ 2) * θ ^ 2 ≤ dot ξ ξ / 2 := by
  have r := a.converges.rational; have r' := a'.converges.rational; have rf := f.even.rational
  have cl : T.V.family.cls (A * F * W) = T.V.family.cls A + T.V.family.cls F := by rw [Varieties.cls_mul (r.mul rf) w, Varieties.cls_mul r rf, w0, add_zero]
  have total {A ν} (a : T.Approaches A ν) : T.V.family.dot T.V.family.rulings (T.V.family.cls A) = ν.1 0 + ν.1 1 := by simp [Varieties.dot_rulings, ← a.proj]
  have up := x.hull_mul_le_vol ((r.mul rf).mul w) (r'.mul rf) v e (by
      simp only [cl, Varieties.cls_mul r' rf, map_add, total a, total a', Varieties.dot_rulings_cls rf, f.even.deg_eq]; linarith [sum 0, sum 1])
    (.cls A) (fun _ => by rw [cl, f.cls_eq]) (total a ▸ deg) low b1 big (sq_nonneg (4 + z))
  have := inter_le_dot_proj (S := T) (T.V.family.cls X + T.V.family.cls A + ∑ i, c i • T.V.family.ruling i)
  rw [← Varieties.dot_apply, map_add T.proj, map_add T.proj, a.proj, add_assoc _ ν,
    show T.proj (∑ i, c i • T.V.family.ruling i) = (c, 0) from Prod.ext (funext fun i => by fin_cases i <;> simp) (by simp)] at this
  rw [Varieties.vol_eq_dot] at up
  linarith [x.le_hull_box v z0]

end RankTwoForms.Surf
