import Gln.GaussianModel.Foundations.Laurent.Series.Substitution
import Gln.GaussianModel.Foundations.Laurent.Series.Ultrapower

noncomputable section
namespace GaussianFoundations.Laurent.Ser
open Set Function Filter Topology
open UltraPower (diag)
variable {ι κ F F' : Type} [Countable ι] [Countable κ] [OpField F] [OpField F'] {U : Ultrafilter ι} {V : Ultrafilter κ} {α γ : Type*} [MulAction Sym γ]
  {z : γ} {X X' : ι → Ser F} {Y Y' : Ser (UltraPower F U)} {a r : ℝ}

variable (U) in
def Tight (X : ι → Ser F) : Prop := ∀ ε > 0, ∃ a, ∀ᶠ i in U, rk a (X i) < ε

namespace Limit
variable {P : LaurentSeries (ι → F)}

variable (ι F) in
def terms : LaurentSeries (ι → F) →+* ι → Ser F := RingHom.pi fun i => of.comp (Formal.map (Pi.evalRingHom _ i))

variable (F U) in
def value : LaurentSeries (ι → F) →+* Ser (UltraPower F U) := of.comp (Formal.map (UltraPower.mk U))

theorem coeff_terms (n i) : coeff n (terms ι F P i) = P.coeff n i := coeff_of ..
theorem coeff_value (n) : coeff n (value F U P) = UltraPower.mk U fun i => coeff n (terms ι F P i) := by simp only [coeff_terms]; exact coeff_of ..

theorem exists_terms (h : ∀ i, X i ∈ Val a) : ∃ P, terms ι F P = X :=
  ⟨.ofSuppBddBelow (fun n i => coeff n (X i)) ⟨⌈a⌉, fun n m => not_lt.1 fun l => m (funext fun i => Val.coeff_eq_zero (h i) (Int.lt_ceil.1 l))⟩,
    funext fun i => ext (of_mem_series _) (Val.series (h i)) fun _ => coeff_terms ..⟩

theorem value_mem (h : ∀ i, terms ι F P i ∈ Val a) : value F U P ∈ Val a := mem_val.2 ⟨of_mem_series _, fun n l => by simp [coeff_value, Val.coeff_eq_zero (h _) l]⟩

theorem tendsto_rk (a) (P : LaurentSeries (ι → F)) : Tendsto (fun i => rk a (terms ι F P i)) U (𝓝 (rk a (value F U P))) := by
  choose Y s using fun i => exists_smith a (terms ι F P i)
  obtain ⟨Q, rfl⟩ := exists_terms fun i => (s i).inverse
  have o : Q * P * Q = Q := by ext n i; simp only [← coeff_terms, map_mul, Pi.mul_apply, (s i).outer]
  have u : Smith a (value F U P) (value F U Q) := by
    constructor <;> (try simp only [← map_mul, ← map_sub, o]) <;> refine value_mem fun i => ?_ <;> obtain ⟨⟩ := s i <;> simpa
  convert UltraPower.tendsto_rank U fun i => coeff 0 (terms ι F (P * Q) i) using 2 with i
  · rw [← (s i).rank_image, ← rank_coeff_idem (s i).idem (s i).image, map_mul (terms ι F)]; rfl
  · rw [← coeff_value, map_mul, rank_coeff_idem u.idem u.image, u.rank_image]

variable (U) in
def SeriesConvergesTo (X : ι → Ser F) (Y : Ser (UltraPower F U)) : Prop := ∀ ε > 0, ∃ P, (∀ᶠ i in U, ‖X i - terms ι F P i‖ ≤ ε) ∧ ‖Y - value F U P‖ ≤ ε

theorem to_value (P : LaurentSeries (ι → F)) : SeriesConvergesTo U (terms ι F P) (value F U P) := fun _ p => ⟨P, by simp [p.le]⟩

theorem SeriesConvergesTo.sub (h : SeriesConvergesTo U X Y) (k : SeriesConvergesTo U X' Y') : SeriesConvergesTo U (X - X') (Y - Y') := fun ε p => by
  obtain ⟨⟨P, a, b⟩, Q, c, d⟩ := And.intro (h _ (half_pos p)) (k _ (half_pos p))
  exact ⟨P - Q, (a.and c).mono fun i l => by simpa [sub_sub_sub_comm (X i) (X' i)] using norm_sub_le_of_le l.1 l.2,
    by simpa [sub_sub_sub_comm Y Y'] using norm_sub_le_of_le b d⟩

theorem SeriesConvergesTo.mul (h : SeriesConvergesTo U X Y) (k : SeriesConvergesTo U X' Y') : SeriesConvergesTo U (X * X') (Y * Y') := fun ε p => by
  obtain ⟨⟨P, a, b⟩, Q, c, d⟩ := And.intro (h _ (half_pos p)) (k _ (half_pos p))
  refine ⟨P * Q, (a.and c).mono fun i l => ?_, ?_⟩ <;> simp only [map_mul, Pi.mul_apply] <;> grw [rank_mul_sub_le] <;> linarith

theorem SeriesConvergesTo.rk (h : SeriesConvergesTo U X Y) (a) : Tendsto (fun i => rk a (X i)) U (𝓝 (rk a Y)) := Metric.tendsto_nhds.2 fun ε p => by
  obtain ⟨P, b, c⟩ := h (ε / 3) (by positivity)
  filter_upwards [b, Metric.tendsto_nhds.1 (tendsto_rk (U := U) a P) (ε / 3) (by positivity)] with i b d
  have := abs_rk_sub_le a (X i) (terms ι F P i); have := abs_rk_sub_le a Y (value F U P)
  rw [Real.dist_eq] at *; grind

theorem SeriesConvergesTo.tight (h : SeriesConvergesTo U X Y) : Tight U X := fun _ p => ((tendsto_rk_atBot Y).eventually_lt_const p).exists.imp fun a => (h.rk a).eventually_lt_const

theorem approx (h : Tight U X) {ε} (p : 0 < ε) : ∃ (a : ℝ) (Z : ι → Ser F), (∀ i, Z i ∈ Val a) ∧ ∀ᶠ i in U, ‖X i - Z i‖ ≤ ε := (h ε p).imp fun a l => by
  choose Z m e using fun i => exists_rk_eq a (X i)
  exact ⟨Z, m, l.mono fun i l => (e i).trans_le l.le⟩

theorem exists_to (h : Tight U X) : ∃ Y, SeriesConvergesTo U X Y := by
  have k (n : ℕ) : ∃ P, ∀ᶠ i in U, ‖X i - terms ι F P i‖ ≤ 1 / 2 ^ n :=
    let ⟨_, Z, m, l⟩ := approx h (ε := 1 / 2 ^ n) (by positivity); let ⟨P, e⟩ := exists_terms m; ⟨P, by rwa [e]⟩
  choose P l using k
  have d (n) : dist (value F U (P n)) (value F U (P (n + 1))) ≤ 3 / 2 / 2 ^ n := by
    rw [dist_eq_norm, ← map_sub]
    refine le_of_tendsto' (tendsto_rk_atTop _) fun a => le_of_tendsto (tendsto_rk a _) (((l (n + 1)).and (l n)).mono fun i l => ?_)
    grw [rk_le_rank]; convert norm_sub_le_of_le l.1 l.2 using 1
    exacts [by simp, by ring]
  obtain ⟨Y, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two d)
  refine ⟨Y, fun ε p => ?_⟩
  obtain ⟨n, b, c⟩ := ((Metric.tendsto_nhds.1 t ε p).and (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop 1).eventually_le_const p)).exists
  exact ⟨P n, (l n).mono fun _ l => l.trans c, (dist_eq_norm' ..).ge.trans b.le⟩

end Limit

open Limit

open Classical in
variable (U) in
def limit (X : ι → Ser F) : Ser (UltraPower F U) := if h : Tight U X then (exists_to h).choose else 0

theorem Tight.to (h : Tight U X) : SeriesConvergesTo U X (limit U X) := by simpa [limit, h] using (exists_to h).choose_spec
theorem limit_of_not_tight (h : ¬Tight U X) : limit U X = 0 := by simp [limit, h]

attribute [irreducible] limit

theorem Limit.SeriesConvergesTo.eq (h : SeriesConvergesTo U X Y) : limit U X = Y := eq_of_val fun n => by simpa [eq_comm (a := (0 : ℝ))] using (h.tight.to.sub h).rk n

theorem Tight.tendsto_rk (h : Tight U X) (a) : Tendsto (fun i => rk a (X i)) U (𝓝 (rk a (limit U X))) := h.to.rk a

namespace Tight

theorem of_tendsto (h : Tendsto (fun i => rk a (X i)) U (𝓝 0)) : Tight U X := fun _ p => ⟨a, h.eventually_lt_const p⟩
theorem of_eventually (h : ∀ᶠ i in U, X i ∈ Val a) : Tight U X := of_tendsto (tendsto_nhds_of_eventually_eq (h.mono fun _ => Val.rk_eq_zero))
theorem of_val (h : ∀ i, X i ∈ Val a) : Tight U X := of_eventually (.of_forall h)

@[simp] protected theorem const (X : Ser F) : Tight U fun _ => X := fun _ p =>
  ((tendsto_rk_atBot X).eventually_lt_const p).exists.imp fun _ l => .of_forall fun _ => l

@[simp] protected theorem C (x : ι → F) : Tight U fun i => C (x i) := of_val fun _ => Val.C
theorem sub (h : Tight U X) (k : Tight U X') : Tight U fun i => X i - X' i := (h.to.sub k.to).tight
theorem mul (h : Tight U X) (k : Tight U X') : Tight U fun i => X i * X' i := (h.to.mul k.to).tight
theorem neg (h : Tight U X) : Tight U fun i => -X i := by simpa using (Tight.const 0).sub h
theorem add (h : Tight U X) (k : Tight U X') : Tight U fun i => X i + X' i := by simpa using h.sub k.neg
theorem smul (h : Tight U X) (s : Scalar (Ser F)) : Tight U fun i => s • X i := by simpa only [Algebra.smul_def] using (Tight.const _).mul h
theorem copy (h : Tight U X) (g : Sym) : Tight U fun i => g • X i := by simpa [Tight] using h
theorem congr (h : Tight U X) (e : ∀ᶠ i in U, X i = X' i) : Tight U X' := fun ε p => (h ε p).imp fun _ l => (e.and l).mono fun _ l => l.1 ▸ l.2

end Tight

theorem limit_sub (h : Tight U X) (k : Tight U X') : limit U (fun i => X i - X' i) = limit U X - limit U X' := (h.to.sub k.to).eq
theorem limit_mul (h : Tight U X) (k : Tight U X') : limit U (fun i => X i * X' i) = limit U X * limit U X' := (h.to.mul k.to).eq
theorem limit_add (h : Tight U X) (k : Tight U X') : limit U (fun i => X i + X' i) = limit U X + limit U X' := by
  rw [← sub_eq_iff_eq_add, ← limit_sub (h.add k) k]; simp

variable (F U) in
def tight : Subring (ι → Ser F) := ⟨⟨⟨⟨{X | Tight U X}, Tight.mul⟩, .const 1⟩, Tight.add, .const 0⟩, Tight.neg⟩

variable (U) in
def limitHom : tight F U →+* Ser (UltraPower F U) :=
  .mk' ⟨⟨fun X => limit U X.1, by simpa using (to_value (U := U) (F := F) 1).eq⟩, fun X Y => limit_mul X.2 Y.2⟩ fun X Y => limit_add X.2 Y.2

@[simp] theorem mem_tight : X ∈ tight F U ↔ Tight U X := .rfl
@[simp] theorem limitHom_apply (X : tight F U) : limitHom U X = limit U X.1 := rfl
theorem limit_neg (h : Tight U X) : limit U (fun i => -X i) = -limit U X := map_neg (limitHom U) ⟨X, h⟩
theorem Tight.pow (h : Tight U X) (n : ℕ) : Tight U fun i => X i ^ n := (tight F U).pow_mem h n
theorem limit_pow (h : Tight U X) (n : ℕ) : limit U (fun i => X i ^ n) = limit U X ^ n := map_pow (limitHom U) ⟨X, h⟩ n

theorem Tight.sum {s : Finset α} {X : α → ι → Ser F} (h : ∀ j ∈ s, Tight U (X j)) : Tight U fun i => ∑ j ∈ s, X j i := by
  simpa [Finset.sum_fn] using (tight F U).sum_mem h

theorem limit_sum {s : Finset α} {X : α → ι → Ser F} (h : ∀ j ∈ s, Tight U (X j)) : limit U (fun i => ∑ j ∈ s, X j i) = ∑ j ∈ s, limit U (X j) := by
  induction s using Finset.cons_induction with
  | empty => exact map_zero (limitHom U)
  | cons j s _ e => rw [Finset.forall_mem_cons] at h; simp only [Finset.sum_cons, limit_add h.1 (.sum h.2), e h.2]

theorem limit_mem_val_iff (h : Tight U X) : limit U X ∈ Val a ↔ Tendsto (fun i => rk a (X i)) U (𝓝 0) :=
  rk_eq_zero.symm.trans ⟨fun e => e ▸ h.tendsto_rk a, tendsto_nhds_unique (h.tendsto_rk a)⟩

theorem rk_limit_le (l : ∀ᶠ i in U, rk a (X i) ≤ r) : rk a (limit U X) ≤ r := by
  by_cases h : Tight U X
  exacts [le_of_tendsto (h.tendsto_rk a) l, let ⟨_, l⟩ := l.exists; by simpa [limit_of_not_tight h] using (rk_nonneg ..).trans l]

protected theorem Val.limit (h : ∀ᶠ i in U, X i ∈ Val a) : limit U X ∈ Val a := rk_le_zero.1 (rk_limit_le (by simpa))

theorem rank_limit_le (l : ∀ᶠ i in U, ‖X i‖ ≤ r) : ‖limit U X‖ ≤ r :=
  le_of_tendsto' (tendsto_rk_atTop _) fun _ => rk_limit_le (l.mono fun _ => (rk_le_rank ..).trans)

theorem Tight.tendsto_rank_idem (h : Tight U X) (e : ∀ i, X i * X i = X i) : Tendsto (fun i => ‖X i‖) U (𝓝 ‖limit U X‖) := by
  simpa [rk_idem, e, ← limit_mul h h] using h.tendsto_rk 1

theorem limit_eq_zero_iff (h : Tight U X) : limit U X = 0 ↔ ∀ a, Tendsto (fun i => rk a (X i)) U (𝓝 0) := by
  simp only [← limit_mem_val_iff h]; exact ⟨by simp +contextual, fun k => eq_zero_of_val fun _ => k _⟩

theorem limit_eq_limit_iff (h : Tight U X) (k : Tight U X') : limit U X = limit U X' ↔ ∀ a, Tendsto (fun i => rk a (X i - X' i)) U (𝓝 0) := by
  rw [← sub_eq_zero, ← limit_sub h k, limit_eq_zero_iff (h.sub k)]

theorem limit_congr (e : ∀ᶠ i in U, X i = X' i) : limit U X = limit U X' := by
  by_cases h : Tight U X
  · exact (limit_eq_limit_iff h (h.congr e)).2 fun _ => tendsto_nhds_of_eventually_eq (e.mono (by simp +contextual))
  · rw [limit_of_not_tight h, limit_of_not_tight fun k => h (k.congr (e.mono fun _ => .symm))]

theorem coeff_limit (h : ∀ᶠ i in U, X i ∈ Val a) (n) : coeff n (limit U X) = UltraPower.mk U fun i => coeff n (X i) := by
  classical
  obtain ⟨P, e⟩ := exists_terms (a := a) (X := fun i => if X i ∈ Val a then X i else 0) fun i => by split_ifs <;> simp [*]
  have k : ∀ᶠ i in U, X i = terms ι F P i := h.mono (by simp +contextual [e])
  rw [limit_congr k, (to_value P).eq, coeff_value]; exact UltraPower.mk_congr U (k.mono (by simp +contextual))

theorem limit_eq_of_coeff (h : ∀ᶠ i in U, X i ∈ Val a) (k : Y ∈ series _) (e : ∀ n, (UltraPower.mk U fun i => coeff n (X i)) = coeff n Y) : limit U X = Y :=
  ext (Val.series (Val.limit h)) k fun n => (coeff_limit h n).trans (e n)

theorem exists_limit_eq (h : Y ∈ Val a) : ∃ X : ι → Ser F, (∀ i, X i ∈ Val a) ∧ limit U X = Y := by
  choose x e using fun n => UltraPower.mk_surjective U (coeff n Y)
  have m (i) : mk ⌈a⌉ (x · i) ∈ Val a := val_ceil (F := F) a ▸ mk_mem_val
  refine ⟨_, m, limit_eq_of_coeff (.of_forall m) (Val.series h) fun n => ?_⟩
  by_cases l : ⌈a⌉ ≤ n
  exacts [by simp [l, e], by simp [l, Val.coeff_eq_zero h (Int.lt_ceil.1 (not_le.1 l))]]

@[simp] theorem limit_C (x : ι → F) : limit U (fun i => C (x i)) = C (UltraPower.mk U x) :=
  limit_eq_of_coeff (.of_forall fun _ => Val.C) C_mem_series fun n => by by_cases n = 0 <;> simp [*]

@[simp] theorem limit_const (X : Ser F) : limit U (fun _ => X) = map (diag U) X := by
  have c : LipschitzWith 1 fun X : Ser F => limit U fun _ => X := .mk_one fun X Y => by
    rw [dist_eq_norm, dist_eq_norm, ← limit_sub (.const X) (.const Y)]; exact rank_limit_le (by simp)
  refine denseRange_of.induction_on X (isClosed_eq c.continuous (map _).continuous) fun P => ?_
  obtain ⟨n, h⟩ := exists_val (of_mem_series P)
  exact limit_eq_of_coeff (.of_forall fun _ => h) (by simp) (by simp)

theorem limit_smul (h : Tight U X) (s : Scalar (Ser F)) : limit U (fun i => s • X i) = (map (diag U)).scalar s • limit U X := by
  simp [Algebra.smul_def, limit_mul (.const _) h]

@[simp] theorem copy_limit (g : Sym) (X : ι → Ser F) : g • limit U X = limit U fun i => g • X i := by
  by_cases h : Tight U X
  · refine (SeriesConvergesTo.eq fun ε p => ?_).symm
    obtain ⟨P, l⟩ := h.to ε p
    have a (i) : terms ι F (g • P) i = g • terms ι F P i := of_smul g (Formal.map (Pi.evalRingHom (fun _ => F) i) P)
    have b : value F U (g • P) = g • value F U P := (congrArg of (HahnSeries.ext (funext fun _ => (UltraPower.smul_mk ..).symm))).trans (of_smul g _)
    exact ⟨g • P, by simpa only [a, b, ← smul_sub, rank_smul]⟩
  · rw [limit_of_not_tight h, limit_of_not_tight fun k => h (by simpa using k.copy g⁻¹), smul_zero]

theorem limit_apart (h : X ⫫ z) : limit U X ⫫ z := h.of fun g e => (copy_limit ..).trans (congrArg _ e)
theorem lies_limit {S} (h : ∀ i, Lies S (X i)) : Lies S (limit U X) := (lies_pi.2 h).of fun g e => (copy_limit ..).trans (congrArg _ e)

theorem limit_natural {f : κ → ι} (hf : Tendsto f V U) (φ : κ → Ser F →ₒ Ser F') (ψ : Ser (UltraPower F U) →ₒ Ser (UltraPower F' V)) [q : Adic ψ]
    (p : ∀ a, ∃ b, ∀ᶠ k in V, ∀ X ∈ Val b, φ k X ∈ Val a)
    (m : ∀ (n : ℤ) (x : ι → F), Tight V (fun k => φ k (t F ^ n • C (x (f k)))) ∧
      limit V (fun k => φ k (t F ^ n • C (x (f k)))) = ψ (t (UltraPower F U) ^ n • C (UltraPower.mk U x)))
    (h : Tight U X) : Tight V (fun k => φ k (X (f k))) ∧ limit V (fun k => φ k (X (f k))) = ψ (limit U X) := by
  have le {F F' : Type} [OpField F] [OpField F'] {φ : Ser F →ₒ Ser F'} {a b} (h : ∀ X ∈ Val b, φ X ∈ Val a) (X) : rk a (φ X) ≤ rk b X :=
    le_rk_iff.2 fun Y m => (rk_le (h Y m)).trans (by rw [← map_sub, φ.rank_map])
  have key (a ε) (e : 0 < ε) : ∃ W, Tight V W ∧ (∀ᶠ k in V, rk a (φ k (X (f k)) - W k) ≤ ε) ∧ rk a (ψ (limit U X) - limit V W) ≤ ε := by
    obtain ⟨⟨b, p⟩, c, q⟩ := And.intro (p a) (q.small a)
    obtain ⟨d, Z, v, l⟩ := approx h e
    let W (i) := ∑ n ∈ .Ico ⌈d⌉ ⌈max b c⌉, t F ^ n • C (coeff n (Z i))
    have w : Tight U W := .sum fun _ _ => (Tight.C _).smul _
    replace l : ∀ᶠ i in U, rk (max b c) (X i - W i) ≤ ε := l.mono fun i l => by
      grw [← rk_ceil, rk_le (Val.sub_sum (X := Z i) (m := ⌈d⌉) (by simp [v]) _), sub_sub_sub_cancel_right, l]
    refine ⟨fun k => φ k (W (f k)), ?_, (p.and (hf.eventually l)).mono fun k l => ?_, ?_⟩
    · simp only [W, map_sum]; exact .sum fun n _ => (m n fun i => coeff n (Z i)).1
    · grw [← map_sub, le l.1, ← l.2, ← le_max_left]
    · rw [show limit V _ = ψ (limit U W) by
        simp only [W, map_sum]
        rw [limit_sum fun n _ => (m n fun i => coeff n (Z i)).1, limit_sum fun _ _ => (Tight.C _).smul _, map_sum]
        exact Finset.sum_congr rfl fun n _ => by rw [(m n fun i => coeff n (Z i)).2, limit_smul (.C _), limit_C, map_zpow₀, map_t]]
      grw [← map_sub, le q, ← limit_sub h w, ← rk_limit_le l, ← le_max_right]
  have k : Tight V fun k => φ k (X (f k)) := fun ε e => by
    obtain ⟨W, w, l, -⟩ := key 0 _ (half_pos e)
    obtain ⟨a, k⟩ := w _ (half_pos e)
    exact ⟨min a 0, (k.and l).mono fun k l => by
      linarith [rk_le_add_rk (min a 0) (φ k (X (f k))) (W k), rk_mono (W k) (min_le_left a 0), rk_mono (φ k (X (f k)) - W k) (min_le_right a 0)]⟩
  refine ⟨k, eq_of_val fun n => rk_le_zero.1 (le_of_forall_gt_imp_ge_of_dense fun ε e => ?_)⟩
  obtain ⟨W, w, l, r⟩ := key n _ (half_pos e)
  grw [← sub_sub_sub_cancel_right _ _ (limit V W), rk_sub_le, r, ← limit_sub k w, rk_limit_le l, add_halves]

theorem Tight.hom (h : Tight U X) (φ : Ser F →ₒ Ser F') [q : Adic φ] : Tight U fun i => φ (X i) := fun ε e => by
  obtain ⟨⟨a, l⟩, b, q⟩ := And.intro (h ε e) (q.small 0)
  refine ⟨0 - ord (φ.scalar (t F ^ ⌈b - a⌉)), l.mono fun i l => ?_⟩
  obtain ⟨Z, m, l⟩ := rk_lt_iff.1 l
  refine rk_lt_iff.2 ⟨φ Z, ?_, by rwa [← map_sub, φ.rank_map]⟩
  rw [← smul_mem_val_iff ((map_ne_zero _).2 (zpow_ne_zero _ t_ne_zero)), ← hom_smul]
  exact q _ (Val.mono (Val.zpow_smul m) (by linarith [Int.le_ceil (b - a)]))

theorem Tight.comp (h : Tight U X) {f : κ → ι} (hf : Tendsto f V U) : Tight V fun k => X (f k) := fun ε e => (h ε e).imp fun _ => hf.eventually

theorem limit_map (h : Tight U X) (φ : F →ₒ F') : limit U (fun i => map φ (X i)) = map (UltraPower.map U φ) (limit U X) :=
  (limit_natural tendsto_id (fun _ => map φ) _ (fun a => ⟨a, by simp⟩) (by simp [limit_smul, Tight.smul]) h).2

theorem limit_comp (h : Tight U X) {f : κ → ι} (hf : Tendsto f V U) : limit V (fun k => X (f k)) = map (UltraPower.reindex f hf) (limit U X) :=
  (limit_natural hf (fun _ => .id _) _ (fun a => ⟨a, by simp⟩) (by simp [limit_smul, Tight.smul]) h).2

theorem limit_subst_of_limit {s : ι → Scalar (Ser F)} {u : Scalar (Ser (UltraPower F U))} (p : 0 < ord u) (o : ∀ i, ord (s i) = ord u)
    (e : limit U (fun i => algebraMap _ (Ser F) (s i)) = algebraMap _ _ u) (h : Tight U X) :
    Tight U (fun i => subst (s i) (X i)) ∧ limit U (fun i => subst (s i) (X i)) = subst u (limit U X) := by
  have q (i) : 0 < ord (s i) := (o i).symm ▸ p
  have v (n : ℤ) : Tight U fun i => algebraMap _ (Ser F) (s i ^ n) := .of_val (a := n * ord u) fun i => Val.mono Val.scalar (by simp [o])
  have w (n : ℤ) : limit U (fun i => algebraMap _ (Ser F) (s i ^ n)) = algebraMap _ _ (u ^ n) := by
    have k (n : ℕ) : limit U (fun i => algebraMap _ (Ser F) (s i ^ (n : ℤ))) = algebraMap _ _ (u ^ (n : ℤ)) := by simpa [e] using limit_pow (v 1) n
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact k n
    refine left_inv_eq_right_inv (a := algebraMap _ _ (u ^ (n : ℤ))) ?_ ?_
    · rw [← k, ← limit_mul (v _) (v _)]; simp only [← map_mul, zpow_neg_mul_zpow_self _ (ne_zero_of_ord (q _))]; simp
    · rw [← map_mul, mul_comm, zpow_neg_mul_zpow_self _ (ne_zero_of_ord p), map_one]
  refine limit_natural tendsto_id (fun i => subst (s i)) _ (fun a => ⟨a / ord u, by simp [o, p]⟩) (fun n x => ?_) h
  simp only [hom_smul, map_zpow₀, subst_t, p, q, subst_C, id]
  simp only [Algebra.smul_def, limit_mul (v n) (.C x), w, limit_C, (v n).mul (.C x), and_self]

theorem limit_subst (h : Tight U X) (s) : limit U (fun i => subst s (X i)) = subst ((map (diag U)).scalar s) (limit U X) := by
  by_cases p : 0 < ord s
  exacts [(limit_subst_of_limit (by simpa) (by simp) (by simp) h).2, by rw [subst_of_not_ord_pos p, subst_of_not_ord_pos (by rwa [ord_map])]; rfl]

theorem limit_expand (h : Tight U X) (n) : limit U (fun i => expand n (X i)) = expand n (limit U X) := by simp [expand, limit_subst h]

end GaussianFoundations.Laurent.Ser
