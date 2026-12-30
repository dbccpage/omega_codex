import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.NefClasses
import Gln.GaussianModel.RankTwo.Multipliers.Balls.ErrorRules
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Gauss.Main
import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.SlowGrowthUnits
import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.BoundedPower
import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.FlagClass

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology Roofs

theorem exists_gauss_precedes {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {X Ξ : Sys Ω} {q : ℕ} {v : ℝ} (x : V.family.Rational fun _ => X)
    (ξ : V.family.Rational fun _ => Ξ) (big : 0 < V.family.vol (V.family.cls fun _ => X))
    (lt : v < V.family.vol ((q : ℝ) • V.family.cls (fun _ => X) + V.family.cls fun _ => Ξ)) :
    ∃ (Y : _) (Λ : ℕ) (ρ : ℝ) (G : ℕ → _), V.field Y ∧ 1 ≤ Λ ∧ 1 ≤ ρ ∧ (∀ t, IsGauss V.const (.ind Y) ((Λ * t) ^ 2) ρ (G t)) ∧
      ∀ t : ℕ → ℕ, (∀ n, 0 < t n) → Tendsto t (hyperfilter ℕ) atTop → letI 𝓖 := V.family.scale t; letI P := (fun t => sys ⊤ (G t)) ∘ t
        𝓖.Rational P ∧ 𝓖.Precedes P (bundle t (fun _ => X) ^ (q + 1)) ∧ v < 𝓖.vol (𝓖.cls (P * bundle t fun _ => Ξ)) := by
  rw [vol_eq_dot] at big lt
  let a := V.family.deg (fun _ => X) 0 + V.family.deg (fun _ => X) 1
  let b := q * a + (V.family.deg (fun _ => Ξ) 0 + V.family.deg (fun _ => Ξ) 1)
  have a0 : 0 < a := by
    have := two_mul_dot_self_le (V.family.cls fun _ => X)
    exact ((Nef.cls _).total_nonneg.lt_of_ne' fun e => by rw [e] at this; linarith).trans_eq (dot_rulings_cls x)
  have small {c} (f : ℝ → ℝ) (h : f 0 < c) (k : Continuous f) : ∀ᶠ ε in 𝓝[>] 0, f ε < c := nhdsWithin_le_nhds (k.continuousAt.eventually_lt_const h)
  obtain ⟨ε, e0, e1, e2, e3⟩ := (eventually_mem_nhdsWithin.and ((small (√2 * ·) (c := a) (by simpa) (by fun_prop)).and
    ((small (fun ε => a * ε + ε ^ 2) (big.trans_eq' (by simp)) (by fun_prop)).and (small (fun ε => v + (b * ε + ε ^ 2)) (lt.trans_eq' (by simp)) (by fun_prop))))).exists
  obtain ⟨Y, y, h⟩ := exists_gauss_near (N := X ^ q) (x.pow q) e0
  obtain ⟨Λ, h, l1, r1⟩ := (h.and ((eventually_ge_atTop 1).and
    ((tendsto_natCast_atTop_atTop.atTop_mul_const (x.pow q).over.exists.choose_spec.pos).eventually_ge_atTop 1))).exists
  choose G g using fun t => exists_isGauss V.packings (.ind Y) ((Λ * t) ^ 2) (zero_le_one.trans r1)
  refine ⟨Y, Λ, _, G, y.1, l1, r1, g, fun t pos top => ?_⟩
  obtain ⟨-, p, near⟩ := h t (G ∘ t) (.of_forall fun n => ⟨pos n, g _⟩)
  have ⟨l, m⟩ := And.intro (x.line_bundle pos top).rational (ξ.line_bundle pos top).rational
  have la : _ = a := (dot_rulings_cls l).trans (by rw [x.deg_bundle pos top])
  have mb := ξ.deg_bundle pos top ▸ dot_rulings_cls m
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, ← x.dot_bundle pos top x, ← x.dot_bundle pos top ξ, ← ξ.dot_bundle pos top x,
    ← ξ.dot_bundle pos top ξ] at e2 e3
  change ‖_ - (V.family.scale t).cls fun n => (X ^ q) ^ t n‖ ≤ ε at near
  rw [show (fun n => (X ^ q) ^ t n) = bundle t (fun _ => X) ^ q from funext fun _ => pow_right_comm .., cls_pow l] at near
  generalize V.family.scale t = 𝓖 at *
  obtain ⟨δ, e⟩ : ∃ δ, 𝓖.cls (quot (G ∘ t)) = (q : ℝ) • 𝓖.cls (bundle t fun _ => X) + δ := ⟨_, (add_sub_cancel ..).symm⟩
  rw [e, add_sub_cancel_left] at near
  have move {α δ : 𝓖.Cl} (n : Nef α) (h : ‖δ‖ ≤ ε) : 𝓖.dot α α ≤ 𝓖.dot (α + δ) (α + δ) + 2 * (𝓖.dot 𝓖.rulings α * ε + ε ^ 2) := by
    simp only [map_add, LinearMap.add_apply, dot_comm δ α]
    linear_combination 2 * (neg_le_of_abs_le (abs_dot_le α δ) + mul_le_mul n.length_le h (norm_nonneg _) n.total_nonneg) +
      neg_le_of_abs_le (abs_dot_le δ δ) + mul_self_le_mul_self (norm_nonneg _) h + sq_nonneg ε
  refine ⟨p, precedes_of_dot (ξ := 𝓖.cls (bundle t fun _ => X) + -δ) p (l.pow _) (by erw [cls_pow l, e]; push_cast; module) ?_ ?_, ?_⟩
  · have := le_of_abs_le (abs_dot_le 𝓖.rulings δ)
    rw [length_rulings] at this
    rw [map_add, map_neg, la]; linear_combination this + √2 * near + e1
  · linear_combination move (.cls (bundle t fun _ => X)) ((norm_neg δ).trans_le near) + 2 * ε * la + 2 * e2
  · have := move (((Nef.cls (bundle t fun _ => X)).smul q.cast_nonneg).add (.cls (bundle t fun _ => Ξ))) near
    erw [cls_mul p m, e, add_right_comm, vol_eq_dot]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, la, mb] at this e3 ⊢
    linear_combination this / 2 + e3

namespace Surf
variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {X Y : Sys (Fun k)} {α α' : S.SystemClass₂} {η v : ℝ}

theorem vol_smul_add (a b : ℝ) (X Y : Sys (Fun k)) : S.V.family.vol (a • S.V.family.cls (fun _ => X) + b • S.V.family.cls fun _ => Y) =
    dot (a • S.cls X + b • S.cls Y) (a • S.cls X + b • S.cls Y) / 2 := by
  simp only [vol_eq_dot, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_cls, dot_apply]

def Ahead (α : S.SystemClass₂) : Prop := 0 < α.1 0 + α.1 1 ∧ 0 < dot α α

theorem Ahead.eventually (h : Ahead α) : ∀ᶠ β in 𝓝 α, Ahead β :=
  ((isOpen_lt continuous_const (show Continuous fun α : S.SystemClass₂ => α.1 0 + α.1 1 by fun_prop)).and (isOpen_lt continuous_const (continuous_id.dot continuous_id))).mem_nhds h

theorem Ahead.smul (h : Ahead α) (p : 0 < η) : Ahead (η • α) := ⟨by simpa [← mul_add, p] using h.1, by simpa [p] using h.2⟩

theorem Nef.ahead (n : Nef α) (h : 0 < dot α α) : Ahead α := ⟨(norm_pos_iff.2 (by rintro rfl; simp at h)).trans_le n.norm_le, h⟩

theorem Ahead.precedes (h : Ahead (S.cls Y - S.cls X)) (x : S.Fixed X) (y : S.Fixed Y) : S.V.family.Precedes (fun _ => X) fun _ => Y :=
  precedes_of_dot x y rfl (by simpa [dot_rulings, cls, degrees] using h.1.le)
    (by have := h.2; simp only [dot_sub_left, dot_sub_right, dot_cls, ← dot_apply, map_sub, LinearMap.sub_apply] at this ⊢; linarith)

theorem Nef.exists_root (n : Nef α) (n' : Nef α') (big : 0 < dot α α) (e : 0 < η) (lt : v < dot (α + α') (α + α') / 2) :
    ∃ (X Ξ : _) (q : ℕ), S.Fixed X ∧ S.Fixed Ξ ∧ ‖S.cls X‖ < η ∧ Ahead (S.cls X) ∧ Ahead (α - (q + 2 : ℝ) • S.cls X) ∧ ‖S.cls Ξ - α'‖ < η ∧
      v < dot (α + S.cls Ξ) (α + S.cls Ξ) / 2 ∧ v < dot ((q : ℝ) • S.cls X + S.cls Ξ) ((q : ℝ) • S.cls X + S.cls Ξ) / 2 := by
  have above {f : ℕ → S.SystemClass₂} {β} (t : Tendsto f atTop (𝓝 β)) (h : v < dot β β / 2) := ((t.dot t).div_const 2).eventually_const_lt h
  obtain ⟨q, small, lt'⟩ := ((((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ)))).inv_tendsto_atTop.smul_const α).norm.eventually_lt_const
    (u := η) (by simpa)).and (above (((tendsto_natCast_div_add_atTop (3 : ℝ)).smul_const α).add_const α') (by rwa [one_smul]))).exists
  have p : 0 < (q + 3 : ℝ)⁻¹ := by positivity
  obtain ⟨X, x, s⟩ := (n.smul p.le).exists_tendsto
  obtain ⟨Ξ, ξ, t⟩ := n'.exists_tendsto
  have ahead := ((n.ahead big).smul p).eventually
  have r := (s.const_smul (q + 2 : ℝ)).const_sub α
  rw [show α - (q + 2 : ℝ) • (q + 3 : ℝ)⁻¹ • α = (q + 3 : ℝ)⁻¹ • α by match_scalars; field_simp; ring] at r
  obtain ⟨j, h⟩ := ((s.norm.eventually_lt_const small).and ((s.eventually ahead).and ((r.eventually ahead).and
    (((t.sub_const α').norm.eventually_lt_const (u := η) (by simpa)).and ((above (t.const_add α) lt).and
      (above ((s.const_smul (q : ℝ)).add t) (by rwa [smul_smul]))))))).exists
  exact ⟨_, _, q, x j, ξ j, h⟩

end Surf

theorem Origin.eventually_seed {K : Ground} (O : Origin K) {X Ξ : Sys (Fun K.k)} {q : ℕ} {v c : ℝ} (x : K.S.Fixed X) (ξ : K.S.Fixed Ξ) (big : Surf.Ahead (K.S.cls X))
    (lt : v < Surf.dot ((q : ℝ) • K.S.cls X + K.S.cls Ξ) ((q : ℝ) • K.S.cls X + K.S.cls Ξ) / 2) (C : ℝ) (c0 : 0 < c) (c1 : c ≤ 1) :
    ∀ᶠ B in atTop, ∀ᶠ s : ℕ in atTop, ∃ᶠ u in often (hyperfilter ℕ : Filter ℕ), letI 𝓖 := K.S.V.family.scale u
      ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ P, 𝓖.Rational P ∧ O.variation B u P ≤ c * δ ∧
        𝓖.Seed (bundle u (fun _ => X) ^ s) (bundle u (fun _ => Ξ) ^ s) P (q + 1) (C * s) (v * s ^ 2) δ (c * δ) := by
  replace big : 0 < K.S.V.family.vol (K.S.V.family.cls fun _ => X) := by simpa [vol_eq_dot, dot_apply, Surf.dot_cls] using big.2
  obtain ⟨Y, Λ, ρ, G, y, l1, r1, g, h⟩ := exists_gauss_precedes (q := q) (v := v) x ξ big (by simpa only [one_smul] using (Surf.vol_smul_add q 1 X Ξ).ge.trans_lt' (by rwa [one_smul]))
  obtain ⟨M, seed⟩ := exists_seed x ξ big C c0 c1 h
  filter_upwards [eventually_variation_gauss O y (ε := c * (1 / (M + 1)) / (M + 1)) (by positivity)] with B small
  filter_upwards [eventually_gt_atTop M] with s lt
  refine frequently_often fun u u0 => (seed u u0 s lt.pos).mp ?_
  filter_upwards [slow_pos, slow_tendsto] with k k0 top ⟨m, m1, J, J1, t, e, seed⟩
  have pos (n) : 0 < (u * k) n := mul_pos (u0 n) (k0 n)
  replace top : Tendsto (u * k) (hyperfilter ℕ) atTop := tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (u0 n)) top
  generalize u * k = u at e pos top seed
  have low (n) : u n ≤ t n := Nat.le_of_mul_le_mul_right ((e n).ge.trans (by gcongr; omega)) lt.pos
  have high (n) : (t n : ℝ) ≤ u n * s := mod_cast Nat.le_of_dvd (mul_pos (pos n) lt.pos) (Dvd.intro _ (e n))
  have t0 (n) := (pos n).trans_le (low n)
  have p := (h t t0 (tendsto_atTop_mono low top)).1
  have o : (K.S.V.family.scale u).Over _ := p.over
  refine ⟨1 / (J + 1), ⟨by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩, _, .pow (o.rational
    (a := fun i => ((K.S.V.family.scale t).deg ((fun t => sys ⊤ (G t)) ∘ t) i + 1) * s) fun i Λ => o.tilt_le Λ.cast_nonneg ?_).1 m, (O.variation_pow_le B u o m).trans ?_, by rwa [mul_one_div]⟩
  · refine (p.over.eventually_tilt_le Λ.cast_nonneg ((p.tilt_le i Λ).trans_lt (lt_add_one _))).mono fun n h => ?_
    simp only [unit_scale _ pos, unit_scale _ t0, Variety.family_unit, one_mul] at h ⊢
    have := deg_nonneg (𝓕 := K.S.V.family.scale t) ((fun t => sys ⊤ (G t)) ∘ t) i
    exact (Height.tilt_mono _ _ (by positivity) (by gcongr; exact low n)).trans (h.trans (by grw [high n]; linarith))
  · have := small u _ (G ∘ t) ρ r1 top (.of_forall fun n => ⟨by gcongr; exact (low n).trans (Nat.le_mul_of_pos_left _ l1), g (t n)⟩)
    refine (mul_le_mul_of_nonneg_left this m.cast_nonneg).trans (le_trans ?_ ((mul_div_cancel₀ (b := (M + 1 : ℝ)) _ (by positivity)).le))
    gcongr; exact_mod_cast m1.trans M.le_succ

end RankTwoForms
