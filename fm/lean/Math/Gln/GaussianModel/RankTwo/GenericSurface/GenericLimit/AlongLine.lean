import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.ArrayCongruences
import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.ElementaryMoves
import Gln.GaussianModel.RankTwo.Planes.Directions

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Lattices Finset Filter Topology Real Function
open scoped MatrixGroups Nat
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α ι J : Type} [Fintype α] [Fintype J] {H h s w : ℝ} {f : (α → Problem) → ℝ}
  {c : Rows ι} {x : α → Entry ι} {γ : J → IntMat}

structure Different (γ : J → IntMat) : Prop where
  ne_zero (j) : γ j 1 1 ≠ 0
  pairwise : Pairwise fun j k => γ j 1 1 * γ k 0 1 ≠ γ j 0 1 * γ k 1 1

theorem tendsto_log_nat : Tendsto (fun ζ : ℕ => log ζ) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem Different.exists_moduli (d : Different γ) (W : AllFields τ L) (s : ℝ) (q : 0 < w) (k : 0 < h) :
    ∃ C, ∀ᶠ ζ : ℕ in atTop, ∃ V, Moduli W univ V ∧ (∀ j, h * w * (log ζ - C) ≤ ddeg (V j)) ∧
      ∀ (j B) (s' w' : Leg), w ≤ w' → (w' : ℝ) ≤ s' → s' ≤ s → Congruent W (V j) h ⟨B * ofInt (γ j), s', w', 0⟩ ⟨B * upper (ζ : Adele), s', w', 0⟩ :=
  (exists_generic_le W γ d.1 d.2 s q k).imp fun _ H => H.mono fun _ ⟨V, d, H⟩ =>
    ⟨V, ⟨fun j _ => (H j).1, d.set_pairwise _⟩, fun j => (H j).2.1, fun j B s w a b c => ((H j).2.2 B s w a b c).congruent⟩

variable [DecidableEq ι] {i : ι}

abbrev _root_.RankTwoForms.Rows.set (c : Rows ι) (i : ι) (B : G) : Rows ι := ⟨update c.B i B, c.s, c.w⟩

open Classical in
def inRow (x : α → Entry ι) (i : ι) : Finset α := {a | (x a).1 = .inr i}

theorem array_set {a} (m : a ∈ inRow x i) (B) : (c.set i B).array x a = ⟨(x a).2.g * B, (x a).2.leg 0 * c.s, (x a).2.leg 1 * c.w, 0⟩ := by
  simp only [inRow, mem_filter] at m
  simp [Rows.array, Rows.problem, Member.problem, Rows.row, m.2]

theorem array_set_of_notMem {a} (m : a ∉ inRow x i) (B) : (c.set i B).array x a = c.array x a := by
  simp only [inRow, mem_filter, Rows.array] at m ⊢
  generalize x a = y at m
  obtain ⟨_ | _, _⟩ := y <;> simp_all

theorem sum_inRow (S : Finset ι) : ∑ i ∈ S, #(inRow x i) ≤ Fintype.card α := by
  classical
  rw [← card_biUnion fun i _ j _ n => by simp +contextual [inRow, Finset.disjoint_left, n]]
  exact card_le_univ _

namespace IsCongruenceLipschitz
variable (score : IsCongruenceLipschitz W h H f) (k : 0 < h) (ord : ∀ a, (x a).2.scale 1 * c.w ≤ (x a).2.scale 0 * c.s)
include k ord
variable (W H)

theorem to_generic' (i B) {γ : IntMat} (n : γ 1 1 ≠ 0) :
    ∀ᶠ ζ : ℕ in atTop, ∀ ⦃f⦄, IsCongruenceLipschitz W h H f → f ((c.set i (B * upper (ζ : Adele))).array x) ≤ f ((c.set i (B * ofInt γ)).array x) + (#(inRow x i) + 1) := by
  obtain ⟨w, q, lo⟩ := exists_pos_le fun a => mul_pos ((x a).2.pos 1) c.w.pos
  obtain ⟨s, hi⟩ := Finite.exists_le fun a => (x a).2.scale 0 * c.s
  obtain ⟨C, A⟩ := Different.exists_moduli (γ := fun _ : Unit => γ) ⟨fun _ => n, Subsingleton.pairwise⟩ W s q k
  choose l z using fun a => ((c.set i (B * ofInt γ)).problem (x a)).exists_size
  filter_upwards [A, ((tendsto_atTop_add_const_right _ (-C) tendsto_log_nat).const_mul_atTop (mul_pos k q)).eventually_ge_atTop (H + ∑ a, l a / h)]
    with ζ ⟨V, m, deg, A⟩ big f score
  simpa using score.exists_le (c := 1) (P := (c.set i (B * ofInt γ)).array x) (l := fun a => l a / h) (fun _ => (c.set i (B * upper (ζ : Adele))).array x)
    (inRow x i) m univ_nonempty (fun a => (z a).mono (le_of_eq (by field))) (by simpa using big.trans (deg ()))
    (fun j _ a r => by
      simpa only [array_set r, mul_assoc] using A j ((x a).2.g * B) ((x a).2.leg 0 * c.s) ((x a).2.leg 1 * c.w)
        (by rw [Leg.coe_mul]; exact lo a) (Member.leg_le (ord a)) (by rw [Leg.coe_mul]; exact hi a)) fun _ a r => by simp only [array_set_of_notMem r]

theorem to_generic (i B γ) :
    ∀ᶠ ζ : ℕ in atTop, ∀ ⦃f⦄, IsCongruenceLipschitz W h H f → f ((c.set i (B * upper (ζ : Adele))).array x) ≤ f ((c.set i (B * ofInt γ)).array x) + 2 * (#(inRow x i) + 1) := by
  by_cases n : γ 1 1 = 0; swap
  · exact (to_generic' W H k ord i B n).mono fun _ l _ s => by linarith [l s, (#(inRow x i)).cast_nonneg (α := ℝ)]
  obtain ⟨z, l, o⟩ := ((to_generic' W H k ord i (B * ofInt γ) (γ := 1) (by simp)).and (eventually_ne_atTop 0)).exists
  filter_upwards [to_generic' W H k ord i B (γ := γ * .upper z) (by have := γ.det_eq; have := γ.det_ne_zero; simp [Matrix.mul_apply, n, o]; grind)] with ζ l' f s
  simp only [map_one, mul_one, map_mul, ofInt_upper, map_natCast, mul_assoc] at l l'
  linarith [l s, l' s]

variable {W H} (d : Different γ) (q : 0 < w) (l : w ≤ s) (lo : ∀ a, w ≤ (x a).2.scale 1 * c.w) (hi : ∀ a, (x a).2.scale 0 * c.s ≤ s)
  (many : ∀ i, 8 * #(inRow x i) * s < Fintype.card J * (h ^ 2 * w))
include score d q l lo hi many

theorem of_generic (i B) :
    ∀ᶠ ζ : ℕ in atTop, ∃ j, f ((c.set i (B * ofInt (γ j))).array x) ≤ f ((c.set i (B * upper (ζ : Adele))).array x) + (#(inRow x i) + 1) := by
  classical
  have := q.trans_le l
  specialize many i
  have : Nonempty J := Fintype.card_pos_iff.1 (Nat.cast_pos.1 <| pos_of_mul_pos_left (many.trans_le' (by positivity)) (by positivity))
  obtain ⟨C, A⟩ := d.exists_moduli W s q k
  have (a : α) : ∃ l, ∀ ζ : ℕ, 1 ≤ ζ → ((c.set i (B * upper (ζ : Adele))).array x a).Size (l + if a ∈ inRow x i then 8 * s * log ζ else 0) := by
    split_ifs with r; swap
    · exact (c.problem (x a)).exists_size.imp fun l z ζ _ => by rwa [array_set_of_notMem r, add_zero]
    refine ⟨8 * s * log (size ((x a).2.g * B) * 3), fun ζ o => array_set r _ ▸ (Problem.size_line (Member.leg_le (ord a))).mono ?_⟩
    have := size_pos ((x a).2.g * B)
    rw [← mul_add, ← log_mul (by positivity) (by positivity), ← mul_assoc _ B, mul_assoc _ 3, Leg.coe_mul]
    gcongr
    exacts [(Problem.half_le_log_size _).trans' (by simp), hi a, size_pos _, (size_mul_le ..).trans (by gcongr; simp; linarith [(Nat.one_le_cast (α := ℝ)).2 o])]
  choose l z using this
  filter_upwards [A, eventually_ge_atTop 1, (tendsto_log_nat.const_mul_atTop (sub_pos.2 many)).eventually_ge_atTop
    (h * H + ∑ a, l a + Fintype.card J * (h ^ 2 * w) * C)] with ζ ⟨V, m, deg, A⟩ o big
  simpa using score.exists_le (c := 1) (l := fun a => (l a + if a ∈ inRow x i then 8 * s * log ζ else 0) / h) (fun j => (c.set i (B * ofInt (γ j))).array x)
    (inRow x i) m univ_nonempty (fun a => (z a ζ o).mono (le_of_eq (by field)))
    (by grw [← deg]; simp only [← sum_div, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, card_univ, nsmul_eq_mul]; linear_combination (norm := (apply le_of_eq; field)) big / h)
    (fun j _ a r => by
      simpa only [array_set r, mul_assoc] using (A j ((x a).2.g * B) ((x a).2.leg 0 * c.s) ((x a).2.leg 1 * c.w)
        (by rw [Leg.coe_mul]; exact lo a) (Member.leg_le (ord a)) (by rw [Leg.coe_mul]; exact hi a)).symm) fun _ a r => by simp only [array_set_of_notMem r]

theorem directions [Fintype ι] (δ : ι → IntMat) : ∃ j : ι → J, f (Rows.array ⟨fun i => c.B i * ofInt (γ (j i)), c.s, c.w⟩ x) ≤
    f (Rows.array ⟨fun i => c.B i * ofInt (δ i), c.s, c.w⟩ x) + 3 * (Fintype.card α + Fintype.card ι) := by
  let F (δ : ι → IntMat) := f (Rows.array ⟨fun i => c.B i * ofInt (δ i), c.s, c.w⟩ x)
  have (S : Finset ι) : ∃ ε : ι → IntMat, (∀ i ∈ S, ∃ j, γ j = ε i) ∧ F ε ≤ F δ + 3 * (∑ i ∈ S, #(inRow x i) + #S) := by
    induction S using Finset.induction with
    | empty => exact ⟨δ, by simp⟩
    | insert i S n A =>
      obtain ⟨ε, m, le⟩ := A
      let e : Rows ι := ⟨fun i => c.B i * ofInt (ε i), c.s, c.w⟩
      obtain ⟨ζ, a, j, b⟩ := ((to_generic (c := e) W H k ord i (c.B i) (ε i)).and (score.of_generic (c := e) k ord d q l lo hi many i (c.B i))).exists
      refine ⟨update ε i (γ j), by grind, ?_⟩
      simp only [e, Rows.set, update_eq_self i fun i => c.B i * ofInt (ε i)] at a b
      simp only [F, apply_update fun i δ => c.B i * ofInt δ, sum_insert n, card_insert_of_notMem n] at le ⊢
      push_cast at le ⊢
      linarith [a score]
  obtain ⟨ε, m, le⟩ := this univ
  choose j e using fun i => m i (mem_univ i)
  exact ⟨j, by simp only [e]; grw [← sum_inRow (x := x) univ]; exact le⟩

end IsCongruenceLipschitz
end RankTwoForms.Planes
