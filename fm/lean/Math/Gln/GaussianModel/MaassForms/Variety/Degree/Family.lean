import Gln.GaussianModel.MaassForms.Variety.Degree.Block
import Gln.GaussianModel.MaassForms.Variety.SlowSequences

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

theorem Degree.exists_small (f : ℝ → ℝ) {b : ℝ} (h : f 0 < b) (c : Continuous f := by fun_prop) : ∃ δ > 0, f δ < b :=
  ((c.tendsto 0).eventually_lt_const h).exists_gt

theorem Degree.le_of_small (f : ℝ → ℝ) {a b : ℝ} (h : ∀ δ > 0, a ≤ f δ) (e : f 0 = b := by simp) (c : Continuous f := by fun_prop) : a ≤ b :=
  not_lt.1 fun l => let ⟨δ, p, l⟩ := exists_small f (e.trans_lt l) c; (h δ p).not_gt l

namespace Varieties
open Degree
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y K : ∀ n, Sys (Ω n)} {N A C : ∀ n, (Ω n).Sub Unit} {a : ι → ℝ} {i : ι} {σ Λ Λ' c d ε : ℝ}

theorem Over.tendsto_tilt (x : 𝓕.Over X) (i) (l : 0 ≤ Λ) :
    Tendsto (fun n => ((𝓕.term n).height i).tilt (X n) (Λ * 𝓕.unit n) / 𝓕.unit n) 𝓕.𝒰 (𝓝 (𝓕.tilt X i Λ)) :=
  𝓕.tendsto_lim (a := 0) (b := Λ) <| Eventually.mono x fun n x =>
    have u := 𝓕.unit_pos n
    ⟨div_nonneg (Height.tilt_nonneg _ _ (by positivity)) u.le, (div_le_iff₀ u).2 (Height.tilt_le_self _ x (by positivity))⟩

theorem Over.tilt_le (x : 𝓕.Over X) (l : 0 ≤ Λ) (h : ∀ᶠ n in 𝓕.𝒰, ((𝓕.term n).height i).tilt (X n) (Λ * 𝓕.unit n) ≤ c * 𝓕.unit n) : 𝓕.tilt X i Λ ≤ c :=
  le_of_tendsto (x.tendsto_tilt i l) (h.mono fun n => (div_le_iff₀ (𝓕.unit_pos n)).2)

theorem Over.le_tilt (x : 𝓕.Over X) (l : 0 ≤ Λ) (h : ∀ᶠ n in 𝓕.𝒰, c * 𝓕.unit n ≤ ((𝓕.term n).height i).tilt (X n) (Λ * 𝓕.unit n)) : c ≤ 𝓕.tilt X i Λ :=
  ge_of_tendsto (x.tendsto_tilt i l) (h.mono fun n => (le_div_iff₀ (𝓕.unit_pos n)).2)

theorem Over.eventually_tilt_le (x : 𝓕.Over X) (l : 0 ≤ Λ) (h : 𝓕.tilt X i Λ < c) :
    ∀ᶠ n in 𝓕.𝒰, ((𝓕.term n).height i).tilt (X n) (Λ * 𝓕.unit n) ≤ c * 𝓕.unit n :=
  ((x.tendsto_tilt i l).eventually_le_const h).mono fun n => (div_le_iff₀ (𝓕.unit_pos n)).1

theorem Over.eventually_le_tilt (x : 𝓕.Over X) (l : 0 ≤ Λ) (h : c < 𝓕.tilt X i Λ) :
    ∀ᶠ n in 𝓕.𝒰, c * 𝓕.unit n ≤ ((𝓕.term n).height i).tilt (X n) (Λ * 𝓕.unit n) :=
  ((x.tendsto_tilt i l).eventually_const_le h).mono fun n => (le_div_iff₀ (𝓕.unit_pos n)).1

theorem mul_unit_nonneg_for_price (𝓕 : Varieties Ω ι) (l : 0 ≤ Λ) (n) : 0 ≤ Λ * 𝓕.unit n := mul_nonneg l (𝓕.unit_pos n).le

@[simp] theorem tilt_zero (X i) : 𝓕.tilt X i 0 = 0 := by simp [tilt]
theorem tilt_one (i) (l : 0 ≤ Λ) : 𝓕.tilt 1 i Λ = 0 := by simp [tilt, Height.tilt_one _ (𝓕.mul_unit_nonneg_for_price l _)]

theorem tilt_congr (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.tilt X = 𝓕.tilt Y := funext₂ fun _ _ => 𝓕.lim_congr (e.mono fun _ e => by rw [e])

theorem Over.tilt_nonneg (x : 𝓕.Over X) (i) (l : 0 ≤ Λ) : 0 ≤ 𝓕.tilt X i Λ :=
  x.le_tilt l (.of_forall fun n => by simpa using Height.tilt_nonneg _ _ (𝓕.mul_unit_nonneg_for_price l n))

theorem Over.tilt_mono (x : 𝓕.Over X) (i) (l : 0 ≤ Λ) (l' : Λ ≤ Λ') : 𝓕.tilt X i Λ ≤ 𝓕.tilt X i Λ' :=
  le_of_tendsto_of_tendsto' (x.tendsto_tilt i l) (x.tendsto_tilt i (l.trans l')) fun n =>
    div_le_div_of_nonneg_right (Height.tilt_mono _ _ (𝓕.mul_unit_nonneg_for_price l n) (mul_le_mul_of_nonneg_right l' (𝓕.unit_pos n).le)) (𝓕.unit_pos n).le

theorem Over.tilt_le_of_nat (x : 𝓕.Over X) (h : ∀ Λ : ℕ, 𝓕.tilt X i Λ ≤ c) (l : 0 ≤ Λ) : 𝓕.tilt X i Λ ≤ c := (x.tilt_mono i l (Nat.le_ceil Λ)).trans (h _)

theorem nonneg_of_tilt_le (h : ∀ Λ : ℕ, 𝓕.tilt X i Λ ≤ c) : 0 ≤ c := by simpa using h 0

theorem Over.exists_block (x : 𝓕.Over X) (h : ∀ Λ : ℕ, 𝓕.tilt X i Λ ≤ c) (e : 0 < ε) :
    ∃ t ≥ ε, ∀ᶠ n in 𝓕.𝒰, ((𝓕.term n).height i).Block (X n) 0 ((c + ε) * 𝓕.unit n) (t * 𝓕.unit n) ε := by
  obtain ⟨t, l, g⟩ := ((eventually_ge_atTop ε).and (eventually_ge_atTop ((c + ε) / ε))).exists
  have p := e.trans_le l
  refine ⟨t, l, ?_⟩
  filter_upwards [x, x.eventually_tilt_le p.le (lt_add_of_le_of_pos (x.tilt_le_of_nat h p.le) e)] with n x h
  exact Height.block_of_tilt x (mul_pos p (𝓕.unit_pos n)) h (by linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ e).1 g) (𝓕.unit_pos n).le])

theorem Over.tilt_mul_le (x : 𝓕.Over X) (y : 𝓕.Over Y) (h : ∀ Λ : ℕ, 𝓕.tilt X i Λ ≤ c) (h' : ∀ Λ : ℕ, 𝓕.tilt Y i Λ ≤ d) (Λ : ℕ) :
    𝓕.tilt (X * Y) i Λ ≤ c + d := by
  refine le_of_small (fun δ => (c + d + 2 * δ) * (1 + δ) + Λ * (2 * δ + δ * δ)) fun δ p => (x.mul y).tilt_le Λ.cast_nonneg ?_
  obtain ⟨t, -, b⟩ := x.exists_block h p
  obtain ⟨t', -, b'⟩ := y.exists_block h' p
  filter_upwards [b, b'] with n b b'
  refine (((b.mono le_rfl (le_max_left _ _) le_rfl).mul (b'.mono le_rfl (le_max_right _ _) le_rfl)).tilt_le (𝓕.mul_unit_nonneg_for_price Λ.cast_nonneg n)).trans_eq ?_
  simp only [add_zero, abs_zero]; ring

theorem Over.of_share (x : 𝓕.Over X) (s : 0 < σ) (k : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (X n) ∧ σ * (X n).rank ≤ (K n).rank) : 𝓕.Over K := by
  filter_upwards [x, k] with n x ⟨⟨C, N, A, c, _, e, e'⟩, r⟩
  have := (mul_pos s x.pos).trans_le r
  rw [← e] at this ⊢
  exact Sys.over_sys.2 ⟨c, (Sys.over_sys.1 (e' ▸ x)).2.1, by simpa using this⟩

theorem Over.tilt_sub (x : 𝓕.Over X) (s : 0 < σ) (k : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (X n) ∧ σ * (X n).rank ≤ (K n).rank) (i) (l : 0 ≤ Λ) :
    𝓕.tilt K i Λ ≤ 𝓕.tilt X i Λ / σ := by
  refine le_of_tendsto_of_tendsto ((x.of_share s k).tendsto_tilt i l) ((x.tendsto_tilt i l).div_const σ) ?_
  filter_upwards [x, k] with n x k
  have p := 𝓕.mul_unit_nonneg_for_price l n
  rw [div_right_comm, div_le_div_iff_of_pos_right (𝓕.unit_pos n), le_div_iff₀ s]
  refine le_of_mul_le_mul_left ?_ x.pos
  linarith [((𝓕.term n).height i).tilt_isSub k.1 x p,
    mul_le_mul_of_nonneg_right k.2 (((𝓕.term n).height i).tilt_nonneg (K n) p)]

theorem deg_nonneg (X i) : 0 ≤ 𝓕.deg X i := Real.iSup_nonneg' ⟨0, by simp⟩
theorem deg_le_of_tilt (h : ∀ Λ : ℕ, 𝓕.tilt X i Λ ≤ c) : 𝓕.deg X i ≤ c := ciSup_le h
theorem Rational.tilt_le (x : 𝓕.Rational X) (i) (Λ : ℕ) : 𝓕.tilt X i Λ ≤ 𝓕.deg X i := le_ciSup (x.bdd i) Λ

theorem Over.rational (x : 𝓕.Over X) (h : ∀ i, ∀ Λ : ℕ, 𝓕.tilt X i Λ ≤ a i) : 𝓕.Rational X ∧ ∀ i, 𝓕.deg X i ≤ a i :=
  ⟨⟨x, fun i => ⟨a i, Set.forall_mem_range.2 (h i)⟩⟩, fun i => deg_le_of_tilt (h i)⟩

theorem Rational.tendsto_deg (x : 𝓕.Rational X) (i) : Tendsto (𝓕.tilt X i) atTop (𝓝 (𝓕.deg X i)) := by
  refine tendsto_order.2 ⟨fun c l => ?_, fun c l => (eventually_ge_atTop 0).mono fun _ p => (x.over.tilt_le_of_nat (x.tilt_le i) p).trans_lt l⟩
  obtain ⟨Λ, l⟩ := exists_lt_of_lt_ciSup l
  exact (eventually_ge_atTop (Λ : ℝ)).mono fun _ p => l.trans_le (x.over.tilt_mono i Λ.cast_nonneg p)

theorem deg_congr (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.deg X = 𝓕.deg Y := by unfold deg; rw [tilt_congr e]

theorem Rational.congr (x : 𝓕.Rational X) (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.Rational Y :=
  ⟨by filter_upwards [x.over, e] with _ x e using e ▸ x, tilt_congr e ▸ x.bdd⟩

@[simp] theorem Rational.one : 𝓕.Rational 1 := (Over.one.rational fun i Λ => (tilt_one i Λ.cast_nonneg).le).1
@[simp] theorem deg_one (i) : 𝓕.deg 1 i = 0 := by simp [deg, tilt_one]

theorem Rational.mul (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : 𝓕.Rational (X * Y) :=
  ((x.over.mul y.over).rational fun i => x.over.tilt_mul_le y.over (x.tilt_le i) (y.tilt_le i)).1

theorem Rational.pow (x : 𝓕.Rational X) (m : ℕ) : 𝓕.Rational (X ^ m) := by
  induction m with
  | zero => simp
  | succ m h => rw [pow_succ]; exact h.mul x

theorem Rational.of_share (x : 𝓕.Rational X) (s : 0 < σ) (k : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (X n) ∧ σ * (X n).rank ≤ (K n).rank) :
    𝓕.Rational K ∧ ∀ i, 𝓕.deg K i ≤ 𝓕.deg X i / σ :=
  (x.over.of_share s k).rational fun i Λ => (x.over.tilt_sub s k i Λ.cast_nonneg).trans (by gcongr; exact x.tilt_le i Λ)

theorem rational_iff_moves (o : 𝓕.Over fun n => sys (N n) (A n)) :
    (𝓕.Rational (fun n => sys (N n) (A n)) ∧ ∀ i, 𝓕.deg (fun n => sys (N n) (A n)) i ≤ a i) ↔ ∀ i, ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∃ B, Bdl B ∧
      dist B (((𝓕.term n).height i).emb (N n ⊓ A n)) ≤ ε * exc (N n) (A n) ∧ ht B ≤ (a i + ε) * 𝓕.unit n * exc (N n) (A n) := by
  refine ⟨fun ⟨x, d⟩ i ε e => ?_, fun h => o.rational fun i Λ => le_of_small (fun δ => a i + δ + Λ * δ) fun δ p => o.tilt_le Λ.cast_nonneg ?_⟩
  · obtain ⟨t, -, b⟩ := o.exists_block (fun Λ => (x.tilt_le i Λ).trans (d i)) e
    filter_upwards [b] with n ⟨μ, w, l⟩
    obtain ⟨B, m, rfl⟩ := Height.hasLaw_sys.1 w
    rw [MeasureTheory.integral_congr_ae (g := fun s => s) (w.nonneg.mono fun _ p => by simpa), integral_slopes m.subq, (Height.neutral _ m.1).2, sub_zero] at l
    exact ⟨B, m.subq.1, by rw [PHom.map_inf _ ((𝓕.term n).le m.1) m.2]; exact m.near, by simpa using l⟩
  · filter_upwards [o, h i δ p] with n o ⟨B, b, d, l⟩
    obtain ⟨k, f, r⟩ := Sys.over_sys.1 o
    have u := 𝓕.mul_unit_nonneg_for_price Λ.cast_nonneg n
    rw [Height.tilt_sys _ ((𝓕.term n).le k) f, div_le_iff₀ r, ← PHom.map_inf _ ((𝓕.term n).le k) f]
    exact (tiltHt_le u b _).trans (by linarith [mul_le_mul_of_nonneg_left d u])

theorem Rational.mix {α : Type} [Fintype α] {Y : α → ∀ n, Sys (Ω n)} {p : I → α → ℝ} {q : α → ℝ} (y : ∀ j, 𝓕.Rational (Y j))
    (h : ∀ᶠ n in 𝓕.𝒰, (X n).IsMix (𝓕.const n) (p n) (Y · n)) (t : Tendsto p 𝓕.𝒰 (𝓝 q)) :
    𝓕.Rational X ∧ ∀ i, 𝓕.deg X i = ∑ j, q j * 𝓕.deg (Y j) i := by
  have o := eventually_all.2 fun j => (y j).over
  have x : 𝓕.Over X := by filter_upwards [o, h] with n o h using over_of_isMix h (𝓕.term n).le o
  have e i : Tendsto (𝓕.tilt X i) atTop (𝓝 (∑ j, q j * 𝓕.deg (Y j) i)) := by
    refine (tendsto_finsetSum _ fun j _ => ((y j).tendsto_deg i).const_mul (q j)).congr' ((eventually_ge_atTop 0).mono fun Λ l => ?_)
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.1 t j).mul ((y j).over.tendsto_tilt i l)) (x.tendsto_tilt i l) ?_
    filter_upwards [o, h] with n o h
    simp only [Height.tilt_mix _ h o (𝓕.mul_unit_nonneg_for_price l n), Finset.sum_div, mul_div_assoc]
  have r := (x.rational fun i Λ => ge_of_tendsto (e i) ((eventually_ge_atTop (Λ : ℝ)).mono fun _ => x.tilt_mono i Λ.cast_nonneg)).1
  exact ⟨r, fun i => tendsto_nhds_unique (r.tendsto_deg i) (e i)⟩

theorem Rational.pieces (x : 𝓕.Rational fun n => sys (N n) (A n)) (c : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (C n) ∧ C n ≤ N n)
    (share : Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ)) :
    (0 < σ → 𝓕.Rational fun n => sys (C n) (A n)) ∧ (σ < 1 → 𝓕.Rational fun n => sys (N n) (A n ⊔ C n)) ∧
      ∀ i, σ * 𝓕.deg (fun n => sys (C n) (A n)) i + (1 - σ) * 𝓕.deg (fun n => sys (N n) (A n ⊔ C n)) i ≤ 𝓕.deg (fun n => sys (N n) (A n)) i := by
  have o := Eventually.mono x.over fun _ => Sys.over_sys.1
  have key {M B : ∀ n, (Ω n).Sub Unit} {s} (m : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (M n) ∧ 𝓕.field n (B n))
      (t : Tendsto (fun n => exc (M n) (B n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 s)) : let Z n := sys (M n) (B n)
      (∀ i Λ, 0 ≤ Λ → 0 ≤ s * 𝓕.tilt Z i Λ ∧ Tendsto (fun n => exc (M n) (B n) / exc (N n) (A n) *
        (((𝓕.term n).height i).tilt (Z n) (Λ * 𝓕.unit n) / 𝓕.unit n)) 𝓕.𝒰 (𝓝 (s * 𝓕.tilt Z i Λ))) ∧
      ∀ a : ι → ℝ, (∀ i Λ, 0 ≤ Λ → s * 𝓕.tilt Z i Λ ≤ a i) → (0 < s → 𝓕.Rational Z) ∧ ∀ i, Tendsto (s * 𝓕.tilt Z i ·) atTop (𝓝 (s * 𝓕.deg Z i)) := by
    have p : 0 ≤ s := ge_of_tendsto' t fun _ => div_nonneg (exc_nonneg ..) (exc_nonneg ..)
    refine ⟨fun i Λ l => ?_, fun a h => ?_⟩
    · have b : ∀ᶠ n in 𝓕.𝒰, ((𝓕.term n).height i).tilt (sys (M n) (B n)) (Λ * 𝓕.unit n) / 𝓕.unit n ∈ Set.Icc 0 Λ := m.mono fun n m => by
        have u := 𝓕.mul_unit_nonneg_for_price l n
        refine ⟨div_nonneg (Height.tilt_nonneg _ _ u) (𝓕.unit_pos n).le, (div_le_iff₀ (𝓕.unit_pos n)).2 ?_⟩
        rw [Height.tilt_sys _ ((𝓕.term n).le m.1) m.2]
        exact div_le_of_le_mul₀ (exc_nonneg ..) u (Height.tiltHt_le_mul_excess _ m.1 m.2 u)
      exact ⟨mul_nonneg p (𝓕.lim_mem b).1, t.mul (𝓕.tendsto_lim b)⟩
    obtain rfl | p := p.eq_or_lt
    · simp
    have z : 𝓕.Over fun n => sys (M n) (B n) := by
      filter_upwards [m, o, t.eventually_const_lt p] with n m o t using Sys.over_sys.2 ⟨m.1, m.2, (div_pos_iff_of_pos_right o.2.2).1 t⟩
    have r := (z.rational fun i Λ => (le_div_iff₀' p).2 (h i Λ Λ.cast_nonneg)).1
    exact ⟨fun _ => r, fun i => (r.tendsto_deg i).const_mul s⟩
  obtain ⟨u, u'⟩ := key (by filter_upwards [o, c] with _ o c using ⟨c.1, o.2.1⟩) share
  obtain ⟨v, v'⟩ := key (M := N) (B := fun n => A n ⊔ C n) (by filter_upwards [o, c] with n o c using ⟨o.1, Class.sup _ o.2.1 ((𝓕.term n).le c.1)⟩) <|
    (share.const_sub 1).congr' <| by
      filter_upwards [o, c] with n o c
      rw [one_sub_div o.2.2.ne']
      simp only [exc, sup_comm (A n), ← sup_assoc, sup_eq_left.2 c.2, sub_sub_sub_cancel_right]
  have sum i Λ (l : 0 ≤ Λ) := (le_of_tendsto_of_tendsto ((u i Λ l).2.add (v i Λ l).2) (x.over.tendsto_tilt i l) (by
    filter_upwards [o, c] with n o c
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, ← div_div, div_le_div_iff_of_pos_right (𝓕.unit_pos n), div_le_iff₀' o.2.2]
    exact Height.tilt_pieces _ o.1 o.2.1 c.1 c.2 (𝓕.mul_unit_nonneg_for_price l n))).trans (x.over.tilt_le_of_nat (x.tilt_le i) l)
  have p := u' _ fun i Λ l => (le_add_of_nonneg_right (v i Λ l).1).trans (sum i Λ l)
  have q := v' _ fun i Λ l => (le_add_of_nonneg_left (u i Λ l).1).trans (sum i Λ l)
  exact ⟨p.1, fun l => q.1 (sub_pos.2 l), fun i => le_of_tendsto ((p.2 i).add (q.2 i)) ((eventually_ge_atTop 0).mono (sum i))⟩

variable [∀ n, Complete (Ω n)]

theorem Over.tilt_incl (x : 𝓕.Over X) (y : 𝓕.Over Y) (h : ∀ᶠ n in 𝓕.𝒰, Sys.Incl (𝓕.const n) ε (X n) (Y n)) (i) (l : 0 ≤ Λ) :
    𝓕.tilt X i Λ ≤ 𝓕.tilt Y i Λ + 3 * ε * Λ := by
  refine le_of_tendsto_of_tendsto (x.tendsto_tilt i l) ((y.tendsto_tilt i l).add_const _) ?_
  filter_upwards [x, y, h] with n x y h
  rw [div_add' _ _ _ (𝓕.unit_pos n).ne', div_le_div_iff_of_pos_right (𝓕.unit_pos n), mul_assoc]
  exact Height.tilt_incl _ (𝓕.term n).rich h x y (𝓕.mul_unit_nonneg_for_price l n)

theorem Over.rational_of_incl (x : 𝓕.Over X)
    (h : ∀ ε > 0, ∃ Y, 𝓕.Rational Y ∧ (∀ i, 𝓕.deg Y i ≤ a i + ε) ∧ ∀ᶠ n in 𝓕.𝒰, Sys.Incl (𝓕.const n) ε (X n) (Y n)) :
    𝓕.Rational X ∧ ∀ i, 𝓕.deg X i ≤ a i :=
  x.rational fun i Λ => le_of_small (fun δ => a i + δ + 3 * δ * Λ) fun δ p => by
    obtain ⟨Y, y, d, h⟩ := h δ p
    linarith [x.tilt_incl y.over h i Λ.cast_nonneg, y.tilt_le i Λ, d i]

theorem Incl.tilt_le (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) (i) (l : 0 ≤ Λ) : 𝓕.tilt X i Λ ≤ 𝓕.tilt Y i Λ :=
  le_of_small (fun δ => 𝓕.tilt Y i Λ + 3 * δ * Λ) fun δ p => x.tilt_incl y (h δ p) i l

theorem Incl.rational (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Rational Y) : 𝓕.Rational X :=
  (x.rational fun i Λ => (h.tilt_le x y.over i Λ.cast_nonneg).trans (y.tilt_le i Λ)).1

theorem Incl.deg_le (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Rational Y) (i) : 𝓕.deg X i ≤ 𝓕.deg Y i :=
  deg_le_of_tilt fun Λ => (h.tilt_le x y.over i Λ.cast_nonneg).trans (y.tilt_le i Λ)

end Varieties
end
end Maass
