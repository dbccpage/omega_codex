import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Models.Chains

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Probed
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Motives.Values (surplus le_surplus_sub surplus_sub_le antitone_rk)
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {A : Stage D Z} {κ : ℝ → ℝ} (P : Probed A κ)
  {ξ F τ r e e' c a : ℝ} {X X' : L.Sub Unit} {U : Set ℝ}

structure Flat (τ r : ℝ) : Prop where
  mem : r ∈ Icc 0 1
  near (σ σ') : τ - 8 * P.x ^ 4 ≤ σ → σ ≤ σ' → σ' ≤ τ + 8 * P.x ^ 4 → |κ σ - κ σ' - (σ' - σ) * r| ≤ P.x ^ 6

theorem exists_flat (c) : ∃ τ ∈ Icc c (c + A.ε), ∃ r, P.Flat τ r := by
  have px := P.x_pos
  obtain ⟨ξ, far, -⟩ := exists_far A 0
  obtain ⟨z, h⟩ := (P.law far).exists (by rw [probReal_univ]; linarith [P.gap 0 7])
  obtain ⟨τ, m, k⟩ := Marks.exists_flat (n := ⌈32 / P.x ^ 2⌉₊) (θ := 8 * P.x ^ 4) (by simp) (A.Y z) c (by positivity) (by positivity)
  refine ⟨τ, ⟨m.1, m.2.trans (add_le_add_right ?_ _)⟩, rk (A.Y z τ), ⟨rk_nonneg _, rk_le_one _⟩, fun σ σ' a l b => ?_⟩
  · grw [Nat.ceil_le_two_mul (by rw [le_div_iff₀ (P.pos 2)]; linarith [P.gap 0 2]), ← P.x_le]; field_simp; linarith [P.x_small]
  have := P.pos 4; have n := sub_nonneg.2 l
  have : (σ' - σ) * (rk (A.Y z (τ - 8 * P.x ^ 4)) - rk (A.Y z (τ + 8 * P.x ^ 4))) ≤ P.x ^ 6 / 2 := by
    grw [k, ← Nat.le_ceil, show σ' - σ ≤ 16 * P.x ^ 4 by linarith]; field_simp; norm_num
  have le {s t} (k : s ≤ t) := mul_le_mul_of_nonneg_left (antitone_rk (A.Y z) k) n
  rw [abs_le]; constructor <;> linarith [abs_le.1 (h σ), abs_le.1 (h σ'), le_surplus_sub (A.Y z) l, surplus_sub_le (A.Y z) l, le a, le b,
    le (show τ - 8 * P.x ^ 4 ≤ τ by linarith), le (show τ ≤ τ + 8 * P.x ^ 4 by linarith), P.gap 6 7, P.pos 6]

structure Lower (A : Stage D Z) (e F τ : ℝ) (X : L.Sub Unit) : Prop where
  trimmed : Trimmed (A.R ^ 4 * exp (-A.t)) X
  on : On (A.C.sites ∪ A.S) X
  under {u ξ : ℝ} : u ≤ A.R⁻¹ → A.R ^ 6 ≤ u * exp ξ → F ≤ ξ → Nearly (onBand Z ξ) e fun z => exc X (A.K' u z ⊔ A.Y z τ) ≤ e * (1 - rk (A.K' u z))

namespace Lower

theorem bot : Lower A 0 F τ ⊥ := ⟨⟨Bdl.bot, fun _ l => by simp [bot_unique l]⟩, by simp, fun _ _ _ => .of_forall (by simp [exc]) le_rfl⟩

theorem sup (h : Lower A e F τ X) (k : Lower A e' F τ X') : Lower A (e + e') F τ (X ⊔ X') :=
  ⟨Marks.trimmed_sup h.1 k.1, (On _).sup h.2 k.2, fun a b c => ((h.3 a b c).and (k.3 a b c)).imp fun _ l => (excess_sup_le₂ ..).trans (by linarith)⟩

theorem low (h : Lower A e F τ X) (l : e ≤ P.x ^ 2) : A.Low F τ X :=
  ⟨h.1, h.2, fun a b c => (h.3 a b c).mono (l.trans (pow_le_pow_left₀ P.x_pos.le P.x_le 2)) fun _ k =>
    k.trans (mul_le_mul_of_nonneg_right (by linarith [P.le_pow 1 2, P.x_le]) (sub_nonneg.2 (rk_le_one _)))⟩

end Lower

variable {P}

theorem Piece.lower (h : P.Piece F (τ + P.x ^ 4) X) : Lower A (P.x ^ 14) F τ X := ⟨h.1, h.2, fun {u ξ} a b c =>
  (h.deep.under h.le h.1 a b c).mono (P.le_pow 14 18) fun z k => by
    rwa [A.rk_K' (pos_of_mul_pos_left (b.trans_lt' (pow_pos A.R_pos 6)) (exp_nonneg _)).le
      (a.trans ((inv_le_one_of_one_le₀ A.one_le_R).trans A.one_le_R)), sub_sub_cancel, ← add_sub_cancel_right τ (P.x ^ 4)]⟩

namespace Flat
variable (h : P.Flat τ r)
include h

theorem rk_eq (far : A.R ^ 7 ≤ exp ξ) : Nearly (onBand Z ξ) (A.ε ^ 2) fun z => |rk (A.Y z τ) - r| ≤ 2 * P.x ^ 2 := by
  refine (P.law far).mono ((P.le_pow 2 7).trans (pow_le_pow_left₀ P.x_pos.le P.x_le 2)) fun z k => ?_
  have p := P.pos 4; have := P.gap 6 7; have := P.pos 7
  have a : τ - P.x ^ 4 ≤ τ := by linarith
  have b : τ ≤ τ + P.x ^ 4 := by linarith
  refine abs_le.2 ⟨le_of_mul_le_mul_left ?_ p, le_of_mul_le_mul_left ?_ p⟩
  · linarith [surplus_sub_le (A.Y z) b, abs_le.1 (h.near _ _ (by linarith) b (by linarith)), abs_le.1 (k τ), abs_le.1 (k (τ + P.x ^ 4))]
  · linarith [le_surplus_sub (A.Y z) a, abs_le.1 (h.near _ _ (by linarith) a (by linarith)), abs_le.1 (k τ), abs_le.1 (k (τ - P.x ^ 4))]

variable (low : -P.B.top < τ + P.x ^ 4) (high : τ + 5 * P.x ^ 4 < P.B.top)
include low high

theorem chain {E : ℝ → L.Sub Unit} (anti : AntitoneOn E (Icc 0 a)) (k : ∀ x ∈ Icc 0 a, P.Cut F U x (E x)) (v : P.Avoids U c)
    (m : a ∈ Icc 0 (A.w - 4 * A.b)) : ∃ e ≤ P.x ^ 9, ∃ Ξ, Lower A e F τ Ξ ∧ r * a - A.ε ≤ A.w * exc Ξ (E a) := by
  have p := P.pos 4; have px := P.x_pos; have hw := A.w_pos
  obtain ⟨Q, mono, z, -⟩ := P.exists_zeros (P.M_pos.le.trans v.le)
  have all (n : ℕ) (l : n * P.x ^ 4 ≤ a) : ∃ Ξ, Lower A (n * P.x ^ 14) F τ Ξ ∧ n * P.x ^ 4 * (r - 2 * P.x ^ 2) ≤ A.w * exc Ξ (E (n * P.x ^ 4)) := by
    induction n with
    | zero => exact ⟨⊥, by simpa using .bot, by simp [exc]⟩
    | succ n ih =>
      rw [Nat.cast_succ, add_one_mul] at l; simp only [Nat.cast_succ, add_one_mul]
      have i : n * P.x ^ 4 ∈ Icc 0 a := ⟨by positivity, by linarith⟩
      have j : n * P.x ^ 4 + P.x ^ 4 ∈ Icc 0 a := ⟨by positivity, l⟩
      obtain ⟨Ξ, u, s⟩ := ih i.2
      have x := (k _ i).piece v ⟨i.1, i.2.trans m.2⟩ mono z ⟨low.le, by linarith⟩
      specialize z (A.w - P.B.top + (τ + P.x ^ 4) - n * P.x ^ 4) (by constructor <;> linarith [i.1, i.2, m.2, P.top_le, A.b_pos])
      have le := (trim_le (Bdl.inf P.B.isSections.bdl (Bdl.inf (k _ i).bdl z.bdl)) (A.R ^ 4 * exp (-A.t))).trans inf_le_right
      generalize trim (L := L) _ _ = X at x le
      rw [le_inf_iff] at le
      refine ⟨_, u.sup x.lower, ?_⟩
      obtain ⟨ξ, far, f⟩ := exists_far A F
      have d := ((k _ j).deep (τ := τ + 2 * P.x ^ 4) v z (by ring)).of_le (Bdl.inf x.1.1 (k _ j).bdl) (le_inf inf_le_right (inf_le_of_left_le le.2))
      obtain ⟨y, ⟨a₁, a₂⟩, law⟩ := (((x.le_rk far f).and (d.rk_le (inf_le_of_left_le x.le) (by
        nlinarith [ht_inf_le x.1.1 (k _ j).bdl, x.ht_le, (k _ j).ht_le, exp_pos (-A.t), A.pow_le 0 4]) far f)).and (P.law far)).exists
        (by rw [probReal_univ]; linarith [P.gap 0 7, P.gap 0 18])
      have b := excess_mono₃ (le_refl Ξ) (sup_le le.1 (anti i j (by linarith)))
      have c := rk_sup_add_inf X (E (n * P.x ^ 4 + P.x ^ 4))
      simp only [exc, ← sup_assoc] at *
      linarith [mul_le_mul_of_nonneg_left b hw.le, congrArg ((A.w : ℝ) * ·) c, abs_le.1 (law (τ + P.x ^ 4)), abs_le.1 (law (τ + 2 * P.x ^ 4)),
        abs_le.1 (h.near (τ + P.x ^ 4) (τ + 2 * P.x ^ 4) (by linarith) (by linarith) (by linarith)), P.gap 6 7, P.gap 6 18, P.pos 6]
  have x := (le_div_iff₀ p).1 (Nat.floor_le (div_nonneg m.1 p.le))
  have y := (div_lt_iff₀ p).1 (Nat.lt_floor_add_one (a / P.x ^ 4))
  generalize ⌊a / P.x ^ 4⌋₊ = n at x y
  have w : n * P.x ^ 4 ≤ A.w := by linarith [m.2, A.b_pos]
  obtain ⟨Ξ, u, s⟩ := all n x
  refine ⟨n * P.x ^ 14, by linarith [mul_le_mul_of_nonneg_left w (P.pos 10).le, show P.x ^ 10 * A.w ≤ P.x ^ 9 from P.mul_w 9], Ξ, u, ?_⟩
  grw [anti ⟨by positivity, x⟩ ⟨m.1, le_rfl⟩ x, ← s, ← P.x_mul]
  linarith [mul_le_mul_of_nonneg_left y.le h.mem.1, mul_le_mul_of_nonneg_left h.mem.2 p.le, mul_le_mul_of_nonneg_left w (P.pos 2).le,
    mul_le_mul_of_nonneg_left (P.gap 1 2) hw.le, mul_le_mul_of_nonneg_left A.four_le_w px.le, P.gap 1 4]

theorem base : ∃ X, P.Piece 0 (τ + P.x ^ 4) X ∧ ∀ u ∈ Icc A.R⁻¹ A.R, ∀ ξ, Nearly (onBand Z ξ) A.ε fun z => Z.pos z ∈ A.free → r - A.ε ≤ share (A.K u z) X := by
  have p := P.pos 4; have pR := A.R_pos; have hw := A.w_pos
  obtain ⟨X, x, -, k⟩ := P.exists_base ⟨low, by linarith⟩
  refine ⟨X, x, fun u hu ξ => ?_⟩
  have pu := (inv_pos.2 pR).trans_le hu.1
  refine (P.nearly_of_strips (m := (A.R ^ 2)⁻¹ / u) (by positivity) fun _ _ s ne apart bad size => ?_).le
    ((P.strips_le (by grw [← hu.1]; field_simp; rfl)).trans (by linarith [P.δ_le', P.le_pow 1 20, P.x_le]))
  simp only [Classical.not_imp, not_le] at bad
  have o : A.C.Profiles fun g : s => Z.shift g.1 (u • A.outer) := ⟨fun _ => A.isOpen_outer pu.le _,
    fun _ => (A.C.bdl_K (A.isOpen_outer pu.le _) (A.fits hu.2 _)).1 (A.ht_K pu.le hu.2 _).1,
    fun {g g' _} a b => Subtype.ext (apart _ g.2 _ g'.2 _ (pos_of_mul_pos_right a pu.le) (pos_of_mul_pos_right b pu.le))⟩
  specialize k _ (o.isOpen_sum .univ) fun z q => let ⟨g, _, q, _⟩ := o.sum_apply q; ⟨_, (bad g g.2).1.1, by
    have := A.pos_mem (pos_of_mul_pos_right q pu.le); simp at this; constructor <;> linarith⟩
  obtain ⟨μ, e⟩ : ∃ μ, s.card * (u * mass A.outer) = μ := ⟨_, rfl⟩
  have sum : ∑ g : s, mass (Z.shift g.1 (u • A.outer)) = μ := by simpa
  have ge : (A.R ^ 2)⁻¹ ≤ μ := by grw [← e, ← A.mass_inner_le, mul_left_comm, ← size.1]; field_simp; rfl
  have le : μ ≤ P.x ^ 4 := by
    have a : μ ≤ 2 * (u * (s.card * mass A.inner)) := by
      grw [← e, show mass A.outer ≤ 2 * mass A.inner by nlinarith [A.mass_le, A.small, A.mass_pos]]; linarith
    grw [size.2, mul_add, mul_div_cancel₀ _ pu.ne', A.mass_inner_le, A.mul_outer_le hu.2, ← A.le_pow 2] at a
    nlinarith [P.strips_le le_rfl, P.δ_le', P.le_pow 4 20, pow_le_pow_left₀ (by norm_num) P.big 2, inv_pos.2 pR]
  have pμ : 0 < μ := ge.trans_lt' (by positivity)
  have a := (div_le_iff₀ pμ).1 (Nat.le_ceil (P.x ^ 4 / μ))
  have b := (lt_div_iff₀ pμ).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (div_pos p pμ).le))
  generalize ⌈P.x ^ 4 / μ⌉₊ = n at a b
  rw [o.mass_sum, sum, o.K_sum (by linarith [P.gap 0 4, A.four_le_w])] at k
  specialize k n (by linarith)
  have c : A.w * exc X (Finset.univ.inf fun g : s => A.C.K A.w (Z.shift g.1 (u • A.outer))) ≤ μ * (r - A.ε) := by
    grw [Motives.Values.exc_finsetInf_le_sum₃, Finset.sum_le_card_nsmul _ _ ((r - A.ε) * (u * A.μ)) fun g _ => by
      have := (bad g g.2).1.2.le; rwa [share, A.rk_K pu.le hu.2, sub_sub_cancel, div_le_iff₀ (mul_pos pu A.μ_pos)] at this]
    apply le_of_eq; simp [← e, Stage.μ]; field_simp
  have := P.δ_pos
  grw [c, div_eq_mul_inv, ge] at k
  have d : P.x ^ 2 + P.δ < A.ε := by linarith [P.gap 1 2, P.gap 1 20, P.δ_le', P.x_le, P.x_pos]
  linarith [abs_le.1 (h.near (τ + P.x ^ 4) (τ + P.x ^ 4 + n * μ) (by linarith) (by linarith) (by linarith)),
    mul_lt_mul_of_pos_left d (p.trans_le a), mul_le_mul_of_nonneg_left a (P.pos 2).le]

end Flat

variable (P) in
include P in
theorem hasLevels : A.HasLevels := fun c => by
  obtain ⟨τ, m, r, h⟩ := P.exists_flat c
  refine ⟨τ, m, r, ?_⟩
  have p := P.pos 4; have hw := A.w_pos; have pε := A.ε_pos; have pR := A.R_pos; have pb := A.b_pos; have ⟨r0, r1⟩ := h.mem
  have small : 3 * P.x ^ 2 ≤ A.ε := by linarith [P.gap 1 2, P.x_le]
  have rk_eq {ξ} (far : A.R ^ 7 ≤ exp ξ) : Nearly (onBand Z ξ) (A.ε ^ 2) fun z => |rk (A.Y z τ) - r| ≤ A.ε := (h.rk_eq far).imp fun _ _ => by linarith
  obtain high | high := le_or_gt P.B.top (τ + 5 * P.x ^ 4)
  · have a := h.near (τ + 5 * P.x ^ 4) (τ + 6 * P.x ^ 4) (by linarith) (by linarith) (by linarith)
    rw [P.counts.high high, P.counts.high (by linarith), abs_le] at a
    replace a : r ≤ P.x ^ 2 := le_of_mul_le_mul_left (by linarith) p
    have b {c : ℝ} (l : c ≤ A.w - 4 * A.b) : r * c ≤ A.ε := by grw [show c ≤ A.w by linarith, a, P.mul_w, pow_one, P.x_le]
    exact ⟨⊥, Lower.bot.low P (P.pos 2).le, h.mem, rk_eq, fun _ _ => .of_forall (fun _ _ => le_trans (by linarith) (share_nonneg ..)) pε.le,
      by simpa [rk_bot] using b le_rfl, fun _ _ l => ⟨0, ⊥, Lower.bot.low P (P.pos 2).le, by simpa [exc] using b l.2⟩⟩
  obtain low | low := le_or_gt (τ + P.x ^ 4) (-P.B.top)
  · have a := h.near τ (τ + P.x ^ 4) (by linarith) (by linarith) (by linarith)
    rw [P.counts.low low, P.counts.low (by linarith), abs_le] at a
    replace a : 1 - P.x ^ 2 ≤ r := le_of_mul_le_mul_left (by linarith) p
    have top : A.Low 0 τ ⊤ := ⟨⟨Bdl.top, fun b l => le_trans (by simpa using ht_nonneg b) (mul_nonneg (by positivity) (sub_nonneg.2 (rk_mono l)))⟩, by simp,
      fun {u ξ} x y _ => (h.rk_eq (by grw [x, le_inv_mul_iff₀ pR] at y; linarith)).imp fun z k => by
        rw [Stage.Under, exc, top_sup_eq, (On.indep_compl (A.on_Y z τ) (A.on_K' u z)).symm.rk_sup]
        simp only [rk_top, Nat.card_unique, Nat.cast_one]; nlinarith [abs_le.1 k, rk_le_one (A.K' u z)]⟩
    refine ⟨⊤, top, h.mem, rk_eq, fun {u} _ l => .of_forall (fun z _ => ?_) pε.le, by simp; nlinarith, fun {_ T c} _ t l => ⟨0, ⊤, top, ?_⟩⟩
    · have := (inv_pos.2 pR).trans_le l.1
      simp [share, exc, A.rk_K this.le l.2, this.ne', A.μ_pos.ne']; linarith
    · simp [exc, t.2.2.1 c ⟨l.1, by linarith [l.2]⟩, mul_div_cancel₀ _ hw.ne']; nlinarith [l.1]
  obtain ⟨X, x, s⟩ := h.base low high
  obtain ⟨d, le, E, anti, k⟩ := P.exists_second_band_chain
  have sub : Icc 0 (A.w - 4 * A.b) ⊆ Ico 0 A.w := Icc_subset_Ico_right (by linarith)
  obtain ⟨e, he, Ξ, u, v⟩ := h.chain low high (anti.mono sub) (fun x m => k x (sub m)) ⟨le, fun _ m => ⟨m.2, fun n => m.1.not_ge n.2⟩⟩
    ⟨sub_nonneg.2 A.wide, le_rfl⟩
  refine ⟨_, (u.sup x.lower).low P (by linarith [P.gap 2 9, P.gap 2 14, P.pos 2]), h.mem, rk_eq,
    fun ξ m => (s _ m ξ).imp fun _ k f => (k f).trans (share_mono le_sup_right), by grw [v, excess_le_rk₂, ← le_sup_left], fun l t m => ?_⟩
  obtain ⟨e, he, Ξ, u, v⟩ := h.chain low high (t.1.antitoneOn _) (fun x k => P.cut_multiples l t ⟨k.1, by linarith [k.2, m.2]⟩)
    ⟨le_rfl, fun _ (m : _ < _) => ⟨mem_Iic.2 (by linarith [P.M_pos]), fun n => m.not_ge n.1⟩⟩ m
  exact ⟨_, Ξ, u.low P (he.trans (P.le_pow 2 9)), v⟩

end GaussianFoundations.SlidingFunctions.Cells.Probed
