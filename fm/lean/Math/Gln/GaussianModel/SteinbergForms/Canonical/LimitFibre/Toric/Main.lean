import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Toric.CornerInvertibility
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Defs

noncomputable section
namespace SteinbergForms.Canonical.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filling Filling.Frames Finset
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open Divisor (mono term)

abbrev degree (n q : ℕ) : ℕ := 8 * n * (q + 2) + 3

def grid {n : ℕ} (k : Fin n) (J d : ℕ) : Finset (Fin n → ℕ) := {m ∈ Iic fun _ => d | ∑ l, m l ≤ d ∧ d ≤ ∑ l, m l + (2 * n + 1) ∧ ∃ l ≠ k, J ≤ m l}

variable {n q J : ℕ} {ε R : ℝ}

theorem exists_grid {k : Fin n} {x y : Fin n → ℝ} {d : ℕ} {e : ℝ} (p : 0 < ε) (one : 1 ≤ (q : ℝ)) (two : 2 ≤ (J : ℝ)) (px : 0 ≤ x) (py : 0 ≤ y) (he : e ∈ Set.Icc 0 ε)
    (sx : (d * ε + e) * q - ∑ l, x l ∈ Set.Icc 0 (ε / (n + 1))) (sy : d * ε + e - ∑ l, y l ∈ Set.Icc 0 (ε / (n + 1)))
    (near : ∀ l ≠ k, |x l - q * y l| ≤ ε / (n + 1)) (far : n * (2 * (q + 2) * (J * ε)) ≤ ∑ l ∈ {k}ᶜ, (x l + y l)) :
    ∃ m ∈ grid k J d, ∀ l, m l * ε * q ≤ x l ∧ m l * ε ≤ y l := by
  obtain ⟨δ, pδ, hδ, eδ⟩ : ∃ δ > 0, ε / (n + 1) = δ ∧ n * δ + δ = ε := ⟨_, by positivity, rfl, by field_simp⟩
  rw [hδ] at sx sy near
  have lδ : δ ≤ ε := eδ ▸ le_add_of_nonneg_left (by positivity)
  have card : (#({k}ᶜ : Finset (Fin n)) : ℝ) < n := Nat.cast_lt.2 (by simpa [card_compl] using k.pos)
  have lo (l) : q * y l - ε ≤ x l := by
    obtain rfl | z := eq_or_ne l k; swap; · linarith [neg_le_of_abs_le (near l z)]
    have := sum_le_card_nsmul {l}ᶜ (fun l => x l - q * y l) _ fun i m => le_of_abs_le (near i (by simpa using m))
    rw [Fintype.sum_eq_add_sum_compl l] at sx sy; rw [sum_sub_distrib, ← mul_sum, nsmul_eq_mul] at this
    nlinarith [sx.2, sy.1]
  obtain ⟨l, ne, big⟩ := exists_lt_of_sum_lt (f := fun _ => 2 * (q + 2) * (J * ε)) (far.trans_lt' (by rw [sum_const, nsmul_eq_mul]; gcongr))
  rw [mem_compl, mem_singleton] at ne
  have Jε : 2 * ε ≤ J * ε := by gcongr
  replace big : 2 * (J * ε) ≤ y l := by nlinarith [le_of_abs_le (near l ne)]
  have H (l) : ∃ m : ℕ, y l - 2 * ε ≤ m * ε ∧ (m = 0 ∨ m * ε ≤ y l - ε) := ⟨⌊(y l - ε) / ε⌋₊, by linarith [(div_lt_iff₀ p).1 (Nat.lt_floor_add_one ((y l - ε) / ε))],
    (le_total ((y l - ε) / ε) 0).imp Nat.floor_of_nonpos fun h => (le_div_iff₀ p).1 (Nat.floor_le h)⟩
  choose m a b using H
  have le (l) : m l * ε * q ≤ x l ∧ m l * ε ≤ y l := by
    obtain z | z := b l; exacts [by simpa [z] using And.intro (px l) (py l), ⟨by nlinarith [lo l], by linarith⟩]
  have Jm : J ≤ m l := Nat.cast_le.1 (le_of_mul_le_mul_right (by linarith [a l]) p)
  have top : ∑ l, m l ≤ d := Nat.cast_le.1 <| le_of_mul_le_mul_right (by
    have := single_le_sum (fun l _ => sub_nonneg.2 (le l).2) (mem_univ l)
    rw [sum_sub_distrib] at this; rw [Nat.cast_sum, sum_mul]
    linarith [(b l).resolve_left (by norm_cast at two; omega), sy.1, he.2]) p
  refine ⟨m, mem_filter.2 ⟨mem_Iic.2 fun l => (single_le_sum (by simp) (mem_univ l)).trans top, top, Nat.cast_le.1 (le_of_mul_le_mul_right ?_ p), l, ne, Jm⟩, le⟩
  have := sum_le_sum (s := univ) fun l _ => a l
  rw [sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul, ← sum_mul] at this; push_cast; linarith [sy.2, he.1]

variable [SteinbergRankThree.Datum] [NeZero n] [n.AtLeastTwo] [NeZero q] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G) {S : Set Site}

theorem exists_relation {k : Fin n} {σ} (two : 2 ≤ J) (p : 0 < ε) (pR : 0 < R) (c : S.Countable) (le : Y.sites ⊆ S) (o : Off S σ)
    (int : Y.Integral ((2 * (J * ε)) • term q k) σ) (h : T.Peaks q R k σ) :
    ∃ a : Option (grid k J (degree n q * J)) → Y.Pt → Bop K,
      (∀ m, Y.Integral ((degree n q * (J * ε)) • term q k - m.elim ((2 * (J * ε)) • term q k) fun m => ∑ l, (m.1 l * ε) • term q l) (a m) ∧ Off S (a m)) ∧
        Y.gauss.Vanishes ((degree n q * (J * ε)) • term q k) (ε / (n + 1) * (R / q) / 4 / 2) (σ * a none + ∑ m, a (some m) - 1) := by
  have one : (1 : ℝ) ≤ q := Nat.one_le_cast.2 NeZero.one_le
  have pn : (1 : ℝ) ≤ n := Nat.one_le_cast.2 NeZero.one_le
  replace two : (2 : ℝ) ≤ J := mod_cast two
  obtain ⟨X, pX, eX⟩ : ∃ X > (0 : ℝ), X = 8 * n * (q + 2) * (J * ε) := ⟨_, by positivity, rfl⟩
  have lR : R / q ≤ R := div_le_self pR.le one
  have lε : ε / (n + 1) ≤ ε := div_le_self p.le (by linarith)
  let ρ (a : {l // l ≠ k} × ℤˣ) (j : Fin 2) (i : Fin n) : ℝ := if i = a.1 then (a.2 : ℤ) * ![R / q, -R] j else 0
  let C : Corner n _ := ⟨k, ρ, ε / (n + 1) * (R / q) / 4 / X, ε / (n + 1) * (R / q) / 4, ε / (n + 1) / (64 * q), R, fun a j => ite_eq_right a.1.2.symm,
    fun ⟨l, s⟩ j i => by
      dsimp only [ρ]; split; swap; · simpa using pR.le
      obtain rfl | rfl := Int.units_eq_one_or s <;> fin_cases j <;> simp [abs_div, abs_of_pos pR, lR],
    by positivity, by grw [lε, lR, eX, ← pn, ← one, ← two]; field_simp; norm_num,
    by positivity, le_of_eq (by ring)⟩
  have div (x : ℝ) : C.div (x • ![(q : ℝ), 1]) = x • term q k := by rw [map_smul, C.div_apply]; simp [Divisor.term, C]
  let F := (degree n q * (J * ε)) • term q k
  let D (m : Option (grid k J (degree n q * J))) := m.elim ((2 * (J * ε)) • term q k) fun m => ∑ l, (m.1 l * ε) • term q l
  have nn {x : ℝ} (p : 0 ≤ x) (l : Fin n) : 0 ≤ x • term q l := smul_nonneg p (add_nonneg (by simp) (by simp))
  suffices ∃ a : _ → Y.Pt → Bop K, (∀ m, Y.gauss.Integral (F - D m) (a m) ∧ Off Y.sites (a m)) ∧ ∀ _ : Unit, Y.gauss.Vanishes F (C.t / 2) (∑ m, m.elim σ 1 * a m - 1) by
    obtain ⟨a, i, v⟩ := this
    obtain ⟨g, e, o⟩ := Y.exists_perm_off (a := fun _ : Unit => σ) c (fun _ => ⟨_, int.mem⟩) (fun _ => o) fun m => ⟨_, (i m).1.mem⟩
    exact ⟨(g • a ·), fun m => ⟨Fibre.integral_iff.1 ((i m).1.perm g), o m⟩, by simpa [smul_sub, smul_sum, e (), F] using! (v ()).perm g⟩
  refine Y.gauss.solve_near (H := term q k) (F := fun _ => F) (fun _ => Option.rec (.of_mem int.mem (o.mono le) (sub_sub_cancel ..).symm) fun m =>
    .one (sub_le_self _ (sum_nonneg fun _ _ => nn (by positivity) _))) (fun _ => .one (nn (by positivity) k)) (by simp [Divisor.Ample, NeZero.pos]) fun _ δ pδ => ?_
  obtain ⟨e, pe, lδ, small⟩ : ∃ e > 0, e ≤ δ ∧ e ≤ ε ∧ e ≤ C.t / ((q + 1) * R) :=
    ⟨δ ⊓ (ε ⊓ C.t / ((q + 1) * R)), by have := C.t_pos; positivity, by simp⟩
  refine ⟨e, ⟨pe, lδ⟩, Y.gauss.lattice _, ?_, fun z m => ⟨m, ?_⟩⟩
  · rw [len_twist_self _ zero_le_one (Y.gauss.bounded _), Y.gauss.span_lattice]; exact mul_le_mul_of_nonneg_right (by linarith) (rk_nonneg _)
  have v₁ : ∀ j, 1 ≤ ![(q : ℝ), 1] j := by simpa using NeZero.one_le
  have v₀ : 0 ≤ ![(q : ℝ), 1] := fun j => zero_le_one.trans (v₁ j)
  have eF : F = (X + J * ε + 2 * (J * ε)) • term q k := congrArg (· • _) (by simp [eX]; ring)
  have lμ : C.μ ≤ ε / (n + 1) := div_le_self (by positivity) (by linarith)
  have key := C.solve T (σ := σ) (x := (X + J * ε + e) • ![(q : ℝ), 1]) (w := (2 * (J * ε)) • ![(q : ℝ), 1]) (y := e • ![(q : ℝ), 1]) (D := F - D none + e • term q k)
    (E := F + e • term q k) (N := (univ.sup fun m => (Y.act (F - D m + e • term q k) _ (m.elim σ 1)).act (Y.gauss.lattice _)) ⊔ twist (C.t / 2) (Y.gauss.lattice _))
    (fun j => le_trans (by rw [show C.t / C.R = X from div_div_cancel₀ C.t_pos.ne']; nlinarith only [lμ, lε, two, p, pe]) (le_mul_of_one_le_right (by positivity) (v₁ j)))
    (smul_nonneg (by positivity) v₀) (o.mono le) (by rwa [div, Fibre.integral_iff])
    (fun a => h.deep (C.le a) (C.zero a) fun l => by dsimp only [C, ρ]; split <;> simp [mul_left_comm (q : ℝ), mul_div_cancel₀, NeZero.ne q])
    ⟨h.deep (fun j i => (abs_of_nonneg (C.near_mem j i).1).trans_le ((C.near_mem j i).2.trans C.R_le)) (fun _ => ite_eq_left rfl) fun l =>
      add_nonneg (mul_nonneg q.cast_nonneg (C.near_mem 0 l).1) (C.near_mem 1 l).1, h.unit ⟨C.R_pos, C.R_le⟩⟩
    (smul_nonneg pe.le v₀) (by rw [← add_smul]; exact smul_le_smul_of_nonneg_right (by nlinarith only [pX, two, p]) v₀)
    (le_trans (by simp [mul_add, add_mul, mul_assoc, C]) ((le_div_iff₀ (by positivity)).1 small.2))
    (by rw [div, eF]; dsimp only [D, Option.elim]; module) (by rw [map_add, div, div, eF]; module) (div e)
    (le_sup_of_le_left (le_sup_of_le (mem_univ none) le_rfl)) le_sup_right fun f cell near far => by
      obtain ⟨m, mem, l⟩ := exists_grid (k := k) (x := (f 0 ·)) (y := (f 1 ·)) (d := degree n q * J) p one two (fun _ => NNReal.coe_nonneg _) (fun _ => NNReal.coe_nonneg _) ⟨pe.le, small.1⟩
        (Set.Icc_subset_Icc le_rfl lμ (by convert cell 0 using 2; simp [F]; ring)) (Set.Icc_subset_Icc le_rfl lμ (by convert cell 1 using 2; simp [F]; ring))
        (fun l z => by
          have e (s : ℤˣ) : pair f (C.ρ (⟨l, z⟩, s)) = (s : ℤ) * (f 0 l - q * f 1 l) * (R / q) := by simp [pair, C, ρ]; field_simp; ring
          have (s : ℤˣ) : -(ε / (n + 1)) ≤ (s : ℤ) * (f 0 l - q * f 1 l : ℝ) :=
            le_of_mul_le_mul_right (le_trans (le_of_eq (by simp only [C]; ring)) ((near _).trans (e s).le)) (by positivity)
          exact abs_le.2 ⟨by simpa only [Units.val_one, Int.cast_one, one_mul] using this 1, by have := this (-1); push_cast at this; linarith⟩)
        (le_of_mul_le_mul_right (by
          rw [C.pair_near, Fin.sum_univ_two, ← sum_add_distrib] at far
          exact le_trans (le_of_eq (by simp only [C, eX]; field_simp; ring)) far) C.R_pos)
      have pos : 0 ≤ D (some ⟨m, mem⟩) := sum_nonneg fun _ _ => nn (by positivity) _
      refine le_sup_of_le_left (le_sup_of_le (mem_univ (some ⟨m, mem⟩)) ((inf_le_inf_left _ (sub.mono (part_anti pos ?_))).trans ?_))
      · rw [Divisor.mono, sum_comm]
        exact sum_le_sum fun i _ => by simpa [Divisor.term] using add_le_add (Finsupp.single_le_single.2 (l i).1) (Finsupp.single_le_single.2 (l i).2)
      have z (j i x) : Y.gauss.height (.single (.coord j i) x) = 0 := by rw [← Finsupp.smul_single_one, map_smul, Y.gauss_height, smul_zero]
      rw [Y.gauss.lattice_inf_part (D' := F - D (some ⟨m, mem⟩) + e • term q k) pos (by abel), show Y.gauss.height _ = 0 by simp only [D, Option.elim, map_sum, map_smul, Divisor.term, map_add, z]; simp]
      simp
  obtain ⟨a, ha, b, hb, e⟩ := Lin.Sub.mem_sup.1 (key ((mem_act _).2 ⟨z, m, rfl⟩))
  obtain ⟨y, hy, rfl⟩ := FilledFibreForms.exists_sum_eq ha
  choose x i ex using fun j => (mem_act _).1 (hy j)
  exact ⟨x, i, fun _ _ => by simp only [app, ex, ← e, sub_add_cancel_left]; exact neg_mem hb⟩

end SteinbergForms.Canonical.Limit
