import Gln.GaussianModel.RankTwo.Descent.Classes.Order

noncomputable section
namespace RankTwoForms.Falls
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Descent
open scoped RealInnerProductSpace

section
open Varieties
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {Y B U R : ∀ n, Sys (Ω n)} {b δ ρ : ℝ}
  (y : 𝓕.Rational Y) (x : 𝓕.Rational B) (u : 𝓕.Rational U) (r : 𝓕.Rational R) (i : 𝓕.Incl (U * Y) R) (j : 𝓕.Incl (U * B) R)
include y x u r i j

theorem exists_chain (m : ℕ) : ∃ S, 𝓕.Rational S ∧ 𝓕.Incl (U * Y ^ m) S ∧ 𝓕.Incl (U * B ^ m) S ∧ 𝓕.cls S + (m : ℝ) • 𝓕.cls U ≤ 𝓕.cls U + (m : ℝ) • 𝓕.cls R := by
  induction m with
  | zero => exact ⟨U, u, by simpa using Incl.refl u.over⟩
  | succ m h =>
    obtain ⟨S, s, a, b, l⟩ := h
    obtain ⟨P, p, c, d, k⟩ := Roofs.exists_pushout (b.mul_right y.over) (mul_right_comm U Y _ ▸ i.mul_right (x.pow m).over) ((u.mul (x.pow m)).mul y).over
      (s.mul y) (r.mul (x.pow m))
    refine ⟨P, p, ?_, ?_, ?_⟩
    · rw [pow_succ, ← mul_assoc]; exact (a.mul_right y.over).trans c ((u.mul (y.pow m)).mul y).over (s.mul y).over p.over
    · rw [pow_succ', ← mul_assoc]; exact (j.mul_right (x.pow m).over).trans d ((u.mul x).mul (x.pow m)).over (r.mul (x.pow m)).over p.over
    rw [cls_mul (u.mul (x.pow m)) y, cls_mul u (x.pow m), cls_mul s y, cls_mul r (x.pow m)] at k
    rw [← sub_nonneg]
    convert sub_nonneg.2 (add_le_add k l) using 1
    push_cast; module

theorem dot_cls_le_mul_dot_rulings (e : 𝓕.cls B = b • 𝓕.rulings) (b0 : 0 ≤ b) (d : 𝓕.dot 𝓕.rulings (𝓕.cls R - 𝓕.cls U - 𝓕.cls B) < δ) (r0 : 0 ≤ ρ) (l : δ ^ 2 + b * δ ≤ ρ ^ 2)
    {η} (n : Nef η) : 𝓕.dot η (𝓕.cls Y) ≤ (b + ρ) * 𝓕.dot 𝓕.rulings η := by
  obtain ⟨m, m0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 d)).eventually_ge_atTop (𝓕.dot 𝓕.rulings (𝓕.cls U)))).exists
  obtain ⟨S, s, p, q, k⟩ := exists_chain y x u r i j m
  have le {X} (x : 𝓕.Rational X) (p : 𝓕.Incl (U * X ^ m) S) : (m : ℝ) • 𝓕.cls X ≤ 𝓕.cls S := by
    refine le_trans ?_ (p.cls_le (u.mul (x.pow m)).over s)
    rw [cls_mul u (x.pow m), cls_pow x]; exact le_add_of_nonneg_left (Nef.cls U).nonneg
  have o : Nef 𝓕.rulings := 𝓕.nef_rulings
  obtain ⟨ξ, eq⟩ : ∃ ξ, 𝓕.cls S = (m : ℝ) • 𝓕.cls B + ξ := ⟨_, (add_sub_cancel ..).symm⟩
  have pos {α} (a : Nef α) : 0 ≤ 𝓕.dot α ξ := by simpa [eq] using a.dot_mono (le x q)
  have deg : 𝓕.dot 𝓕.rulings ξ ≤ m * δ := by
    have := o.dot_mono k
    simp only [eq, map_add, map_sub, map_smul, smul_eq_mul] at this big; linarith
  have norm : ‖ξ‖ ≤ m * ρ := le_of_sq_le_sq (by
    have := pos (.cls S)
    simp only [eq, e, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
    rw [length_sq]
    linear_combination this + pow_le_pow_left₀ (pos o) deg 2 + (m : ℝ) * b * deg + (m : ℝ) ^ 2 * l) (by positivity)
  have a := n.dot_mono (le y p)
  have c := (le_of_abs_le (abs_dot_le η ξ)).trans (mul_le_mul n.length_le norm (norm_nonneg _) n.total_nonneg)
  simp only [eq, e, map_add, map_smul, smul_eq_mul, Varieties.dot_comm η 𝓕.rulings] at a
  exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.2 m0)

end

open Surf
variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {Y U V Z : Sys (Fun k)} {α β γ ξ ζ η : S.SystemClass₂} {b δ ρ ε : ℝ}

theorem dot_le_of_fixed (y : S.Fixed Y) (u : S.Fixed U) (v : S.Fixed V) (h : S.cls U + S.cls Y ≼ S.cls V) (h' : S.cls U + (fun _ => b, 0) ≼ S.cls V) (b0 : 0 ≤ b)
    (d : dot (1, 0) (S.cls V - S.cls U) < 2 * b + δ) (r0 : 0 ≤ ρ) (l : δ ^ 2 + b * δ ≤ ρ ^ 2) : dot (S.cls Z) (S.cls Y) ≤ (b + ρ) * dot (1, 0) (S.cls Z) := by
  obtain ⟨B, w⟩ := S.V.family.exists_box (a := fun _ => b) fun _ => b0
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (sub_pos.2 d) 4
  have x := w.even.rational
  have ub := Varieties.Rational.mul u x; have uy := Varieties.Rational.mul u y
  have total (X) : S.V.family.dot S.V.family.rulings (S.V.family.cls fun _ => X) = dot (1, 0) (S.cls X) := by
    rw [Varieties.dot_rulings, ← proj_fst, ← proj_fst, proj_cls, dot_rulings_left]; simp [add_comm]
  have two {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] (𝓕 : Varieties Ω (Fin 2)) : 𝓕.dot 𝓕.rulings 𝓕.rulings = 2 := by
    norm_num [Varieties.dot_rulings]
  have p := precedes_of_le (ε := 0) (u.mul y) v (by simpa [cls_mul u y, ← Pi.zero_def, ← Prod.zero_eq_mk]) uy v (by simp; rfl)
  have q := precedes_of_le u v h' ub v (by rw [Varieties.cls_mul u x, Roofs.cls_box w]; module)
  refine eventually_const (f := iteratedSlowFilter (S.V.family.𝒰 : Filter ℕ)) |>.1 ?_
  filter_upwards [eventually_cuts_of_precedes p uy.over v e, eventually_cuts_of_precedes q ub.over v e, iteratedSlowFilter_of_slow (Roofs.lift_rulings S.V.family),
    iteratedSlowFilter_of_slow (Varieties.Rational.slow u), iteratedSlowFilter_of_slow (Varieties.Rational.slow v), iteratedSlowFilter_of_slow (Varieties.Rational.slow y), iteratedSlowFilter_of_slow x.slow,
    iteratedSlowFilter_of_slow (Varieties.up_cls u), iteratedSlowFilter_of_slow (Varieties.up_cls v), iteratedSlowFilter_of_slow (Varieties.up_cls y), iteratedSlowFilter_of_slow (Varieties.up_cls x),
    iteratedSlowFilter_of_slow (dot_lift (S.V.family.cls fun _ => Z) (S.V.family.cls fun _ => Y)), iteratedSlowFilter_of_slow (dot_lift S.V.family.rulings (S.V.family.cls fun _ => Z)),
    iteratedSlowFilter_of_slow (dot_lift S.V.family.rulings (S.V.family.cls fun _ => U)), iteratedSlowFilter_of_slow (dot_lift S.V.family.rulings (S.V.family.cls fun _ => V)),
    iteratedSlowFilter_of_slow (Varieties.Nef.cls (𝓕 := S.V.family) fun _ => Z).up]
    with k ⟨R, _, r, i, j, c, _⟩ ⟨R', _, r', i', j', c', _⟩ o su sv sy sx eu ev ey ex d₁ d₂ d₃ d₄ n
  obtain ⟨P, p, m, m', le⟩ := Roofs.exists_pushout j j' sv.over r.rational r'.rational
  rw [o, total] at d₂ d₃ d₄
  rw [Roofs.cls_box w, map_smul, o] at ex
  rw [dot_cls, ← Varieties.dot_apply, ← d₁, ← d₂, ey]
  refine dot_cls_le_mul_dot_rulings sy.rational sx.rational su.rational p (by simpa [Roofs.bundle, mul_pow, Pi.mul_def] using i.trans m (uy.over.mono fun _ h => h.pow _) r.over p.over)
    (by simpa [Roofs.bundle, mul_pow, Pi.mul_def] using i'.trans m' (ub.over.mono fun _ h => h.pow _) r'.over p.over) ex.symm b0 ?_ r0 l n
  have := (S.V.family.scale k).nef_rulings.dot_mono (le.trans (add_le_add c c'))
  rw [show (S.V.family.scale k).cls (Roofs.bundle k fun _ => V) = _ from ev.symm] at this
  simp only [← eu, ← ex, map_add, map_sub, map_smul, smul_eq_mul, two, d₃, d₄, dot_sub_right] at this small ⊢
  linarith

theorem le_of_near (h : dist α β ≤ ε) : α ≼ β + (fun _ => 4 * ε, 0) := le_of_dot_le fun γ n => by simp; linarith [dot_le_of_near n h]

theorem le_box (n : Nef γ) (b0 : 0 ≤ b) (h : ∀ δ > 0, ∃ ξ : S.SystemClass₂, 0 ≼ ξ ∧ γ ≼ (fun _ => b, 0) + ξ ∧ dot (1, 0) ξ ≤ δ) : γ ≼ (fun _ => b, 0) := by
  refine le_of_dot_le fun η m => Degree.le_of_small (fun ρ => dot η (fun _ => b, 0) + 5 * ρ * dot (1, 0) η) fun ρ r => ?_
  obtain ⟨δ, d, l, s⟩ := ((eventually_le_nhds r).and (ContinuousAt.eventually_lt (f := fun δ : ℝ => (26 * δ) ^ 2 + b * (26 * δ)) (g := fun _ => ρ ^ 2)
    (by fun_prop) (by fun_prop) (by simp [r]))).exists_gt
  obtain ⟨ξ, p, q, deg⟩ := h δ d
  obtain ⟨Y, y, near⟩ := n.exists_near d
  obtain ⟨V, U, v, u, close⟩ := exists_near_sub ((fun _ => b + 8 * δ, 0) + ξ) d
  rw [← dist_eq_norm] at near
  have key : dot η (S.cls Y) ≤ (b + ρ) * dot (1, 0) η := m.induction (isClosed_le (by fun_prop) (by fun_prop)) fun Z _ => by
    refine dot_le_of_fixed y u v (le_of_dot_le fun η m => ?_) (le_of_dot_le fun η m => ?_) b0 ?_ r.le s.le
    · have := add_le_add (add_le_add (dot_le_of_near m near.le) (dot_le_of_near m close)) (q.dot m)
      simp at this ⊢; linarith
    · have := add_le_add (dot_le_of_near m close) (p.dot m)
      simp at this ⊢; linarith [mul_nonneg d.le (add_nonneg (m.fst_nonneg 0) (m.fst_nonneg 1))]
    · have := dot_le_of_near (S.nef_rulings zero_le_one) ((dist_comm ..).trans_le close)
      simp at this deg ⊢; linarith
  have := dot_le_of_near m ((dist_comm ..).trans_le near.le)
  simp at key ⊢; linarith [mul_le_mul_of_nonneg_right l (add_nonneg (m.fst_nonneg 0) (m.fst_nonneg 1))]

theorem exists_separate {s : Set S.SystemClass₂} (c : Convex ℝ s) (h : ζ ∉ closure s) : ∃ η u, dot η ζ < u ∧ ∀ ξ ∈ s, u < dot η ξ := by
  obtain ⟨f, u, a, b⟩ := geometric_hahn_banach_point_closed c.closure isClosed_closure h
  have e (α : S.SystemClass₂) : dot (![f (![0, 1], 0), f (![1, 0], 0)], (-2⁻¹ : ℝ) • (InnerProductSpace.toDual ℝ S.Prim).symm (f.comp (.inr ..))) α = f α := by
    have : α = α.1 0 • (![1, 0], 0) + α.1 1 • (![0, 1], 0) + (0, α.2) := Prod.ext (funext (Fin.forall_fin_two.2 (by simp))) (by simp)
    conv_rhs => rw [this, map_add, map_add, map_smul, map_smul]
    simp [dot, real_inner_smul_left]; ring
  exact ⟨_, u, (e _).trans_lt a, fun ξ m => (b ξ (subset_closure m)).trans_eq (e _).symm⟩

private theorem nonneg_of_ray {u x : ℝ} (h : ∀ t ≥ 0, u < t * x) : 0 ≤ x := not_lt.1 fun l => by
  simpa [l.ne] using h (u / x) (div_nonneg_of_nonpos (by simpa using (h 0 le_rfl).le) l.le)

theorem nef_of_effective (h : ∀ ξ : S.SystemClass₂, 0 ≼ ξ → 0 ≤ dot η ξ) : Nef η := by_contra fun n => by
  obtain ⟨ξ, u, a, b⟩ := exists_separate (ζ := η) convex_nef (by rwa [isClosed_nef.closure_eq])
  have := h ξ (le_of_dot_le fun γ n => by simpa [dot_comm γ ξ] using nonneg_of_ray fun t p => by simpa using b _ (n.smul p))
  linarith [dot_comm η ξ, (b 0 .zero).trans_eq (dot_zero_right ..)]

theorem exists_effective (h : ∀ η b, Nef η → Nef ((b, 0) - η) → 0 ≤ dot η ζ) (d : 0 < δ) : ∃ ξ : S.SystemClass₂, 0 ≼ ξ ∧ 0 ≼ ζ + ξ ∧ dot (1, 0) ξ ≤ 9 * δ := by
  suffices ζ ∈ closure {α | ∃ ξ : S.SystemClass₂, 0 ≼ ξ ∧ 0 ≼ α + ξ ∧ dot (1, 0) ξ ≤ δ} by
    obtain ⟨α, ⟨ξ, p, q, l⟩, near⟩ := Metric.mem_closure_iff.1 this δ d
    exact ⟨ξ + (fun _ => 4 * δ, 0), by simpa using p.add (S.nef_rulings fun _ => by positivity).nonneg,
      (q.add (le_of_near ((dist_comm ..).trans_le near.le))).congr (by abel), by simp at l ⊢; linarith⟩
  by_contra n
  obtain ⟨η, u, a, b⟩ := exists_separate (by exact fun _ ⟨ξ, p, q, l⟩ _ ⟨ξ', p', q', l'⟩ s t s0 t0 e => ⟨s • ξ + t • ξ', by simpa using (p.smul s0).add (p'.smul t0),
    ((q.smul s0).add (q'.smul t0)).congr (by module), by
      rw [dot_add_right, dot_smul_right, dot_smul_right]; linear_combination s * l + t * l' + δ * e⟩) n
  have ray {ξ : S.SystemClass₂} (p : 0 ≼ ξ) := b ξ ⟨0, .refl _, by simpa, by simpa using d.le⟩
  refine (a.trans (by simpa using ray (.refl 0))).not_ge (h η (fun _ => -u / δ)
    (nef_of_effective fun ξ p => nonneg_of_ray fun t l => by simpa using ray (ξ := t • ξ) (by simpa using p.smul l)) (nef_of_effective fun ξ p => ?_))
  have z : 0 ≤ dot (1, 0) ξ := by simpa using p.dot (S.nef_rulings zero_le_one)
  suffices dot η ξ ≤ -u / δ * dot (1, 0) ξ by simp at this ⊢; linarith
  refine Degree.le_of_small (fun ε => -u / δ * (dot (1, 0) ξ + ε)) fun ε e => ?_
  have q := add_pos_of_nonneg_of_pos z e
  have := b (-((δ / (dot (1, 0) ξ + ε)) • ξ)) ⟨_, by simpa only [smul_zero] using p.smul (div_pos d q).le, by simp, by
    rw [dot_smul_right, div_mul_eq_mul_div, div_le_iff₀ q]; gcongr; linarith⟩
  rw [dot_neg_right, dot_smul_right, lt_neg, div_mul_eq_mul_div, div_lt_iff₀ q] at this
  rw [div_mul_eq_mul_div, le_div_iff₀' d]; exact this.le

theorem le_of_true {a} (n : Nef γ) (o : Nef ((a, 0) - β)) (h : ∀ η b, Nef η → Nef ((b, 0) - η) → dot η γ ≤ dot η β) : γ ≼ β := by
  obtain ⟨b, b0, l⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (a i))).exists
  replace o : Nef ((fun _ => b, 0) - β) := by convert o.add (S.nef_rulings (a := (fun _ => b) - a) (sub_nonneg.2 l)) using 1; ext <;> simp
  refine (le_box (n.add o) b0 fun δ d => ?_).congr (by abel)
  obtain ⟨ξ, p, q, l⟩ := exists_effective (ζ := β - γ) (δ := δ / 9) (by simpa using h) (by positivity)
  exact ⟨ξ, p, q.congr (by abel), by linarith⟩

end RankTwoForms.Falls
