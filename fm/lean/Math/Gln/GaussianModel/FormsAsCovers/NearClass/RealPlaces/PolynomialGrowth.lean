import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.Weights

noncomputable section
namespace FormsAsCovers.Near.Copy
open Grand.Limit Filter Finset
open FormsAsCovers.Graph (IsDivisor)
open Infinity.Polar (pol domLE_max domLE_min domLE_truncation)

variable {G P T : Type} [Divisors P]

variable (G P T) in
structure Sample where
  z : P → ℝ
  R : G → ℝ
  h : T → G
  p : T → P
  two (h) : 2 ≤ R h
  nonneg (p) : 0 ≤ z p
  div : IsDivisor z
  pos (t) : 0 < z (p t)

namespace Sample
variable (S : Sample G P T) {f g : T → ℝ}

def Has (f : T → ℝ) : Prop := ∀ᶠ a : ℕ in atTop, ∀ h, ∃ u, DominatedSizeLE u (S.R h ^ a) ∧ ∀ t, S.h t = h → u (S.p t) = S.z (S.p t) * f t

def Slow (f : T → ℝ) : Prop := ∀ᶠ a : ℕ in atTop, ∀ t, |f t| ≤ S.R (S.h t) ^ a

theorem one_le (h) (a : ℕ) : 1 ≤ S.R h ^ a := one_le_pow₀ (one_le_two.trans (S.two h))

theorem late {F : ℝ → ℝ} (h : ∃ C : ℕ, ∀ R ≥ 2, F R ≤ R ^ C) : ∀ᶠ a : ℕ in atTop, ∀ h, F (S.R h) ≤ S.R h ^ a :=
  let ⟨C, l⟩ := h; (eventually_ge_atTop C).mono fun _ big h => (l _ (S.two h)).trans (pow_le_pow_right₀ (one_le_two.trans (S.two h)) big)

theorem dom : ∀ᶠ a : ℕ in atTop, ∀ h, DominatedSizeLE S.z (S.R h ^ a) :=
  let ⟨M, d⟩ := (eventually_domLE S.div).exists; (S.late (pol fun _ => M)).mono fun _ l h => d.mono (l h)

variable {S}

theorem has_of {F : ℝ → ℝ} (p : ∃ C : ℕ, ∀ R ≥ 2, F R ≤ R ^ C) (k : ∀ h, ∃ u, DominatedSizeLE u (F (S.R h)) ∧ ∀ t, S.h t = h → u (S.p t) = S.z (S.p t) * f t) : S.Has f :=
  (S.late p).mono fun _ l h => (k h).imp fun _ => .imp_left (·.mono (l h))

theorem slow_of {F : ℝ → ℝ} (p : ∃ C : ℕ, ∀ R ≥ 2, F R ≤ R ^ C) (k : ∀ t, |f t| ≤ F (S.R (S.h t))) : S.Slow f := (S.late p).mono fun _ l t => (k t).trans (l _)

theorem Slow.mono (x : S.Slow f) (l : ∀ t, |g t| ≤ |f t|) : S.Slow g := Eventually.mono x fun _ x t => (l t).trans (x t)

theorem Slow.add (x : S.Slow f) (y : S.Slow g) : S.Slow (f + g) :=
  let ⟨a, x, y⟩ := (Eventually.and x y).exists; slow_of (pol fun R => R ^ a + R ^ a) fun t => (abs_add_le ..).trans (add_le_add (x t) (y t))

theorem Slow.mul (x : S.Slow f) (y : S.Slow g) : S.Slow (f * g) :=
  let ⟨a, x, y⟩ := (Eventually.and x y).exists; slow_of (pol fun R => R ^ a * R ^ a) fun t => norm_mul_le_of_le (a₁ := f t) (x t) (y t)

theorem abs_log_le {x : ℝ} (p : 0 < x) : |x.log| ≤ x + x⁻¹ := by
  have := inv_pos.2 p
  exact abs_le.2 ⟨by linarith [Real.log_le_self this.le, x.log_inv], by linarith [Real.log_le_self p.le]⟩

theorem Slow.log (x : S.Slow f) (y : S.Slow f⁻¹) (p : ∀ t, 0 < f t) : S.Slow fun t => (f t).log := (x.add y).mono fun t => (abs_log_le (p t)).trans (le_abs_self _)

theorem Slow.has {c : G → ℝ} (x : S.Slow (c ∘ S.h)) : S.Has (c ∘ S.h) := by
  obtain ⟨a, x, d⟩ := (Eventually.and x S.dom).exists
  refine has_of (pol fun R => R ^ a * R ^ a) fun h => ?_
  have := S.one_le h a
  by_cases l : |c h| ≤ S.R h ^ a
  · exact ⟨_, ((d h).const_mul (c h)).mono (by gcongr), fun t e => by simp [e, mul_comm]⟩
  · exact ⟨_, .zero (by positivity), fun t e => (l (e ▸ x t)).elim⟩

namespace Has
variable (x : S.Has f)
include x

theorem congr (e : ∀ t, g t = f t) : S.Has g := funext e ▸ x

theorem add (y : S.Has g) : S.Has (f + g) :=
  let ⟨a, x, y⟩ := (Eventually.and x y).exists
  has_of (pol fun R => R ^ a + R ^ a) fun h => let ⟨_, d, x⟩ := x h; let ⟨_, e, y⟩ := y h; ⟨_, d.add e, fun t e => by simp [x t e, y t e, mul_add]⟩

theorem smul (c : ℝ) : S.Has fun t => c * f t :=
  let ⟨a, x⟩ := Eventually.exists x
  has_of (pol fun R => |c| * R ^ a) fun h => let ⟨_, d, x⟩ := x h; ⟨_, d.const_mul c, fun t e => by simp [x t e, mul_left_comm]⟩

theorem sup (y : S.Has g) : S.Has (f ⊔ g) :=
  let ⟨a, x, y⟩ := (Eventually.and x y).exists
  has_of (pol fun R => 5 * R ^ a) fun h => let ⟨_, d, x⟩ := x h; let ⟨_, e, y⟩ := y h
    ⟨_, domLE_max d e, fun t e => by simp [x t e, y t e, mul_max_of_nonneg _ _ (S.nonneg _)]⟩

theorem mul (y : S.Has g) (p : S.Slow f) (q : S.Slow g) : S.Has (f * g) := by
  obtain ⟨a, ⟨⟨x, y⟩, p, q⟩, dz⟩ := (((Eventually.and x y).and (Eventually.and p q)).and S.dom).exists
  refine has_of (pol fun R => 48 * (5 * (5 * (R ^ a * R ^ a))) ^ 3) fun h => ?_
  obtain ⟨⟨u, du, x⟩, v, dv, y⟩ := And.intro (x h) (y h)
  have one := S.one_le h a
  have cut {u} (d : DominatedSizeLE u (S.R h ^ a)) := domLE_truncation (((dz h).const_mul (S.R h ^ a)).mono (M' := S.R h ^ a * S.R h ^ a) (by rw [abs_of_pos (by positivity)])) (d.mono (by nlinarith))
  have le p x : |clip (S.R h ^ a * S.z p) x| ≤ 5 * (5 * (S.R h ^ a * S.R h ^ a)) * S.z p := by have := S.nonneg p; grw [abs_clip_le (by positivity)]; gcongr ?_ * _; nlinarith
  refine ⟨_, domLE_mul_div S.nonneg (by nlinarith) ((dz h).mono (by nlinarith)) (cut du) (cut dv) (le · _) (le · _), fun t e => ?_⟩
  have z := S.pos t
  have same {x} (l : |x| ≤ S.R (S.h t) ^ a) : clip (S.R h ^ a * S.z (S.p t)) (S.z (S.p t) * x) = S.z (S.p t) * x := by
    rw [e, abs_le] at l; rw [clip, min_eq_left (by nlinarith), max_eq_right (by nlinarith)]
  simp [x t e, y t e, same (p t), same (q t), z.ne', mul_assoc]

theorem log (p : S.Slow f) (q : S.Slow f⁻¹) (pos : ∀ t, 0 < f t) : S.Has fun t => (f t).log := by
  refine (Has.smul (f := fun t => -(f t).log) ?_ (-1)).congr (by simp)
  obtain ⟨a, ⟨x, p, q⟩, dz⟩ := ((Eventually.and x (Eventually.and p q)).and S.dom).exists
  refine has_of (pol fun R => 3 * (3 * R ^ a) * (2 * (5 * (5 * (R ^ a * R ^ a))))) fun h => ?_
  obtain ⟨u, du, x⟩ := x h
  have one := S.one_le h a; have dz := dz h
  generalize eM : S.R h ^ a = M at one dz du
  have inv := (inv_le_one_of_one_le₀ one).trans one
  let F p := min M (max M⁻¹ (u p / S.z p))
  have low p : M⁻¹ ≤ F p := le_min inv (le_max_left ..)
  have pF p : 0 < F p := (low p).trans_lt' (by positivity)
  have up p : (F p)⁻¹ ≤ M := inv_le_of_inv_le₀ (by positivity) (low p)
  have mul {c} (p : 0 < c) (l : c ≤ M) := (dz.const_mul c).mono (M' := M * M) (by grw [abs_of_pos p, l])
  refine ⟨fun p => S.z p * -(F p).log, (IsOperation.dominatedSizeLE_sum (M := 3 * M) (u := ![S.z, S.z * F]) (N := fun _ => 5 * (5 * (M * M)))
    (fun p => ⟨![1 - (F p).log, -(F p)⁻¹], Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_, fun q => ?_⟩) (by positivity) (Fin.forall_fin_two.2 ⟨dz.mono (by nlinarith),
      (domLE_min ((mul (by positivity) le_rfl).mono (by nlinarith)) (domLE_max (mul (by positivity) inv) (du.mono (by nlinarith)))).congr fun p => ?_⟩)).mono (by simp), ?_⟩
  · exact (abs_sub ..).trans (by rw [abs_one]; linarith [abs_log_le (pF p), up p, show F p ≤ M from min_le_left ..])
  · simp [abs_of_pos (pF p)]; linarith [up p]
  · have := pF p; simp; field_simp; ring
  · have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (pF q) (pF p))) (S.nonneg q)
    rw [Real.log_div (pF q).ne' (pF p).ne', div_eq_mul_inv] at this
    simp only [Fin.sum_univ_two, Matrix.cons_val, Pi.mul_apply]; linarith
  · by_cases z : S.z p = 0
    · simp [z]
    · simp [F, mul_min_of_nonneg _ _ (S.nonneg p), mul_max_of_nonneg _ _ (S.nonneg p), mul_div_cancel₀ _ z, mul_comm]
  rintro t rfl
  subst eM
  simp only [F]
  rw [x t rfl, mul_div_cancel_left₀ _ (S.pos t).ne', max_eq_right (inv_le_of_inv_le₀ (pos t) (le_of_abs_le (q t))), min_eq_right (le_of_abs_le (p t))]

theorem exp (le : ∀ t, f t ≤ 0) : S.Has fun t => (f t).exp := by
  obtain ⟨a, x, dz⟩ := (Eventually.and x S.dom).exists
  refine has_of (pol fun R => 3 * (2 * (5 * R ^ a))) fun h => ?_
  obtain ⟨u, du, x⟩ := x h
  have one := S.one_le h a
  refine ⟨fun p => S.z p * (min (u p) 0 / S.z p).exp, (IsOperation.dominatedSizeLE_sum (M := 1) (u := ![S.z, fun p => min (u p) 0]) (N := fun _ => 5 * S.R h ^ a) (fun p => ?_) zero_le_one
    (Fin.forall_fin_two.2 ⟨(dz h).mono (by linarith), domLE_min du (.zero (by positivity))⟩)).mono (by simp), fun t e => by
      simp [x t e, mul_nonpos_of_nonneg_of_nonpos (S.nonneg _) (le t), (S.pos t).ne']⟩
  by_cases z : S.z p = 0
  · exact ⟨0, by simp, by simp [z], fun q => by have := S.nonneg q; simp; positivity⟩
  obtain ⟨s, neg, e⟩ : ∃ s ≤ 0, min (u p) 0 = S.z p * s := ⟨_, div_nonpos_of_nonpos_of_nonneg (min_le_right ..) (S.nonneg p), (mul_div_cancel₀ _ z).symm⟩
  have tangent x : s.exp * (x - s + 1) ≤ Real.exp x := by grw [Real.add_one_le_exp, ← Real.exp_add, add_sub_cancel]
  have := s.exp_pos
  refine ⟨![s.exp * (1 - s), s.exp], Fin.forall_fin_two.2 ⟨abs_le.2 ⟨by dsimp; nlinarith, by dsimp; linarith [tangent 0, Real.exp_zero]⟩, by simpa⟩, by simp [e, z]; ring, fun q => ?_⟩
  by_cases z : S.z q = 0
  · simpa [z] using mul_nonpos_of_nonneg_of_nonpos this.le (min_le_right (u q) 0)
  · exact le_of_eq_of_le (by simp; field_simp; ring) (mul_le_mul_of_nonneg_left (tangent _) (S.nonneg q))

end Has

variable (S) in
def ring : Subalgebra ℝ (T → ℝ) where
  carrier := {f | S.Has f ∧ S.Slow f}
  add_mem' x y := ⟨x.1.add y.1, x.2.add y.2⟩
  mul_mem' x y := ⟨x.1.mul y.1 x.2 y.2, x.2.mul y.2⟩
  algebraMap_mem' c := have x : S.Slow ((fun _ => c) ∘ S.h) := slow_of (pol fun _ => |c|) fun _ => le_rfl; ⟨x.has, x⟩

theorem inv_mem (x : f ∈ S.ring) (y : S.Slow f⁻¹) (pos : ∀ t, 0 < f t) : f⁻¹ ∈ S.ring := by
  obtain ⟨a, le⟩ := Eventually.exists y
  have big : S.Slow ((S.R · ^ a) ∘ S.h) := slow_of (pol (· ^ a)) fun t => (abs_of_nonneg (zero_le_one.trans (S.one_le _ a))).le
  have one t : 1 ≤ f t * S.R (S.h t) ^ a := (inv_le_iff_one_le_mul₀' (pos t)).1 (le_of_abs_le (le t))
  have p t := one_pos.trans_le (one t)
  have small : S.Slow (f * (S.R · ^ a) ∘ S.h)⁻¹ := slow_of (pol fun _ => 1) fun t => (abs_of_pos (inv_pos.2 (p t))).trans_le (inv_le_one_of_one_le₀ (one t))
  refine ⟨(((((x.1.mul big.has x.2 big).log (x.2.mul big) small p).smul (-1)).exp fun t => by simpa using Real.log_nonneg (one t)).congr (fun t => by
    simp [Real.exp_neg, Real.exp_log (p t)]) |>.mul big.has small big).congr fun t => ?_, y⟩
  have := S.two (S.h t); simp; field_simp

variable (S) in
def complex : StarSubalgebra ℂ (T → ℂ) where
  carrier := {f | (f · |>.re) ∈ S.ring ∧ (f · |>.im) ∈ S.ring}
  add_mem' x y := ⟨add_mem x.1 y.1, add_mem x.2 y.2⟩
  mul_mem' x y := ⟨sub_mem (mul_mem x.1 y.1) (mul_mem x.2 y.2), add_mem (mul_mem x.1 y.2) (mul_mem x.2 y.1)⟩
  algebraMap_mem' c := ⟨S.ring.algebraMap_mem c.re, S.ring.algebraMap_mem c.im⟩
  star_mem' x := ⟨x.1, neg_mem x.2⟩

theorem real_mem (x : f ∈ S.ring) : (fun t => (f t : ℂ)) ∈ S.complex := ⟨x, S.ring.zero_mem⟩

end Sample
end FormsAsCovers.Near.Copy
