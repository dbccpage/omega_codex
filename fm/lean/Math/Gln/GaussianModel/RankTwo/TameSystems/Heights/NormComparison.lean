import Gln.GaussianModel.RankTwo.TameSystems.Heights.BogomolovInequality
import Gln.GaussianModel.RankTwo.TameSystems.Heights.Lattice
import Gln.GaussianModel.RankTwo.TameSystems.Heights.RiemannSums

namespace Maass.Varieties.TwoHeights
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {Y : ∀ n, (Ω n).Sub Unit} {α : 𝓕.Cl} {b e q η : ℝ}

open Finset

variable (𝓕) in
abbrev Sheaves : Type := {X // 𝓕.Subsheaf X}

scoped instance : Lattice (Sheaves 𝓕) := Subtype.lattice (fun _ _ => .sup) fun _ _ => .inf
scoped instance : BoundedOrder (Sheaves 𝓕) := Subtype.boundedOrder .bot .top

theorem dis_neg_corank_eq_gap (X Z : Sheaves 𝓕) : dis (fun X : Sheaves 𝓕 => -𝓕.corank X.1) X Z = 𝓕.gap X.1 Z.1 := by rw [gap_eq]; exact neg_sub_neg ..

variable (𝓕) in
theorem rules (i) (e0 : 0 < e) (e1 : e ^ 2 < 1) (p : 0 < η) :
    Rules (fun X : Sheaves 𝓕 => -𝓕.corank X.1) (fun X => 𝓕.dot (slant 𝓕 i (e ^ 2)) (𝓕.chern X.1)) (fun X => (1 - e ^ 2) * 𝓕.degree (i + 1) (𝓕.chern X.1)) η
      ((1 - e ^ 2) * (η / e) ^ 2) fun Z Z' c => Link 𝓕 i e Z.1 Z'.1 (c / (1 - e ^ 2)) :=
  have nef := nef_slant (𝓕 := 𝓕) i (sq_nonneg e)
  have one := sub_pos.2 e1
  { mono _ _ l := neg_le_neg (corank_anti l)
    modular X Y := by rw [← neg_add, ← neg_add]; exact congrArg _ (corank_modular X.1 Y.1)
    pos := p
    submodular X Y := by rw [← map_add, ← map_add]; exact nef.dot_mono (X.2.submodular Y.2)
    top X := nef.dot_mono (chern_top.trans_le (nef_chern _).nonneg)
    bot X := nef.dot_mono (chern_bot.trans_le (nef_chern _).nonneg)
    min {Z Z'} u l := by
      have ample : (e ^ 2) • 𝓕.rulings ≼ slant 𝓕 i (e ^ 2) := (NumLe.of_le ((𝓕.nef_ruling (i + 1)).smul one.le).nonneg).congr (by
        fin_cases i <;> simp [slant, rulings] <;> module)
      obtain ⟨X, x, lo, hi, m⟩ := Z.2.exists_step nef (by positivity) ample (Z' := Z'.1) l u
      exact ⟨⟨X, x⟩, lo, hi, fun X a b => by linarith [m X.1 X.2 a b]⟩
    trans a b l := a.trans b (by rw [← add_div]; gcongr)
    piece {Z Z'} u l h := by
      have k : 2 * e * (u / (2 * e)) = u := by field_simp
      convert link_of_slopes (i := i) (κ := u / (2 * e)) Z.2 Z'.2 l e0 (div_pos p e0) fun X x lo hi => ?_ using 1
      · field_simp; ring
      simpa only [k, mul_div_cancel₀ _ e0.ne', neg_sub_neg] using h ⟨X, x⟩ lo hi
    total h := by simpa [le_div_iff₀ one] using Link.nonneg h }

theorem slack_antitone (a : Nef α) (Y) : AntitoneOn (𝓕.slack α Y) (.Ici 0) := fun _ t _ _ l => slack_anti a t l Y

theorem sum_slack_le {τ : ℕ → ℝ} {m : ℕ} (h : ∀ Z : ℕ → Sheaves 𝓕, ∑ j ∈ range m, (𝓕.dot α (𝓕.chern Y) - 𝓕.dot α (𝓕.chern (Z j).1) - τ j * 𝓕.gap (Z j).1 Y) ≤ b) :
    ∑ j ∈ range m, 𝓕.slack α Y (τ j) ≤ b := Degree.le_of_small (fun δ => b + m * δ) fun δ d => by
  have : Nonempty {X // 𝓕.Subsheaf X} := ⟨⊤, .top⟩
  choose Z z using fun j => exists_lt_of_ciInf_lt (lt_add_of_pos_right (𝓕.trunc α (τ j) Y) d)
  refine le_trans ?_ (add_le_add (h Z) (show ∑ _ ∈ range m, δ ≤ m * δ by simp))
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => by unfold slack; linarith [z j]

variable (y : 𝓕.Subsheaf Y) (h : SquaresLe (𝓕.slack 𝓕.rulings Y) q) (i : Fin 2)
include y h

theorem squaresLe_slant (e0 : 0 < e) (e1 : e ^ 2 < 1) : SquaresLe (𝓕.slack (slant 𝓕 i (e ^ 2)) Y) (2 * q) := by
  have nef := nef_slant (𝓕 := 𝓕) i (sq_nonneg e)
  have one := sub_pos.2 e1
  set S := 𝓕.slack 𝓕.rulings Y
  have S0 {τ} (t : 0 ≤ τ) : 0 ≤ S τ := y.slack_nonneg 𝓕.nef_rulings t
  refine squares_of_sums (fun η => 2 * (q + 2 * η * (η + 2 * S 0) + (1 - e ^ 2) * (η / e) ^ 2)) (slack_antitone nef Y) fun η p m => ?_
  have low {c} (c0 : 0 ≤ c) : Lower (fun X : Sheaves 𝓕 => -𝓕.corank X.1) (fun X => 𝓕.dot (slant 𝓕 i c) (𝓕.chern X.1)) ⟨Y, y⟩ := fun δ d =>
    (lower_slant y i c0 d).imp fun R l X => by rw [dis_neg_corank_eq_gap X]; exact l.2 X.1 X.2
  have main := (rules 𝓕 i e0 e1 p).sum_le (C' := e ^ 2 / (1 - e ^ 2)) (s := fun j => j.casesOn (η + S 0) fun j => S (j * η)) (B := η + 2 * S 0 + q / (2 * η))
    (low (sq_nonneg e)) (by convert low le_rfl using 2; simp only [dot_slant]; field_simp; ring_nf) (by positivity)
    (by rintro (_ | j); exacts [add_nonneg p.le (S0 le_rfl), S0 (by positivity)]) (fun k => ?sum) fun j Z => ?move
  case sum =>
    have := sum_le_of_squares (slack_antitone 𝓕.nef_rulings Y) h p.le k
    refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (k.le_add_right 2)) ?_).trans ?_
    · rintro (_ | j) - -; exacts [add_nonneg p.le (S0 le_rfl), S0 (by positivity)]
    simp only [sum_range_succ', Nat.cast_succ, Nat.cast_zero, zero_mul, Nat.rec_zero]
    linarith [(le_div_iff₀' (by positivity)).2 this]
  case move =>
    have le {τ} (t : 0 ≤ τ) : 𝓕.dot 𝓕.rulings (𝓕.chern Y) ≤ 𝓕.dot 𝓕.rulings (𝓕.chern Z.1) + τ * 𝓕.gap Z.1 Y + S τ := by
      simp only [S, slack]; linarith [Z.2.trunc_le 𝓕.nef_rulings t Y]
    have total (ξ) : 𝓕.dot (slant 𝓕 i (e ^ 2)) ξ + (1 - e ^ 2) * 𝓕.degree (i + 1) ξ = 𝓕.dot 𝓕.rulings ξ := by
      rw [dot_slant, dot_rulings]; fin_cases i <;> simp <;> ring
    rw [dis_neg_corank_eq_gap Z]
    simp only [total]
    obtain _ | j := j
    · simp only [Nat.cast_zero, Nat.rec_zero]; linear_combination le le_rfl + η * gap_le_one (𝓕 := 𝓕) Z.1 Y
    · simp only [Nat.cast_succ]; linarith [le (τ := j * η) (by positivity)]
  have := sum_slack_le (α := slant 𝓕 i (e ^ 2)) (Y := Y) (τ := fun j => j * η) (m := m + 1) fun Z =>
    le_trans (by simp only [dis_neg_corank_eq_gap (Z _)]; rfl) ((le_div_iff₀' p).2 (main Z (m + 1)))
  rw [le_div_iff₀' p, mul_add (2 * η), mul_div_cancel₀ _ (by positivity), sum_range_succ', show (⊤ : Sheaves 𝓕).1 = ⊤ from rfl, show (⊥ : Sheaves 𝓕).1 = ⊥ from rfl] at this
  simp only [Nat.cast_succ, Nat.cast_zero, zero_mul, corank_top, corank_bot] at this
  linear_combination 2 * (this + η * y.slack_nonneg nef le_rfl)

theorem squaresLe_ruling : SquaresLe (𝓕.slack (𝓕.ruling (i + 1)) Y) (2 * q) := by
  refine squares_of_sums (fun _ => 2 * q) (slack_antitone (by simp) Y) fun η p m => ?_
  rw [← le_div_iff₀' (by positivity)]
  refine sum_slack_le fun Z => le_of_forall_pos_le_add fun δ d => ?_
  obtain ⟨e, ⟨e0, e1⟩, -, small⟩ := ((eventually_small (· ^ 2) (c := 1) (by simp)).and
    (eventually_small (fun e => ∑ j ∈ range m, e ^ 2 * 𝓕.degree (i + 1) (𝓕.chern (Z j).1)) (c := δ) (by simpa))).exists
  have nef := nef_slant (𝓕 := 𝓕) i (sq_nonneg e)
  refine le_trans ?_ (add_le_add ((le_div_iff₀' (by positivity)).2 (sum_le_of_squares (slack_antitone nef Y) (squaresLe_slant y h i e0 e1) p.le m)) small.le)
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have := (Z j).2.trunc_le nef (τ := (j + 1) * η) (by positivity) Y
  have r (ξ) : 𝓕.dot (𝓕.ruling (i + 1)) ξ = 𝓕.degree i ξ := by simpa [slant] using dot_slant i 0 ξ
  simp only [slack, dot_slant, r] at this ⊢
  linear_combination this + e ^ 2 * (nef_chern (𝓕 := 𝓕) Y).degree_nonneg (i + 1)

end
end Maass.Varieties.TwoHeights
