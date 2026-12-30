import Gln.GaussianModel.RationalPoints.Elliptic.Algebra.Forms

noncomputable section
namespace GaussianFoundations.Points
open Variety Filter
open MvPolynomial (eval)
variable {k : Type} [Field k] [Ground k] {X : Type} [Variety k X]

private def aff (c : Fin 2) (p : M k) : Option (Fin 2) → k
  | some a => pen p a / pen p c
  | none => coord p 3 / pen p c ^ 2

private theorem exists_aff {c} {z : Option (Fin 2) → k} (h : z (some c) = 1) (e : z none ^ 2 = z (some 0) * z (some 1) ^ 3 - z (some 0) ^ 3 * z (some 1)) :
    ∃ p, pen p c ≠ 0 ∧ aff c p = z := by
  simp only [funext_iff, Option.forall, Fin.forall_fin_two, aff]
  by_cases s : z (some 0) = 0
  · exact ⟨0, by fin_cases c <;> simp_all⟩
  · exact ⟨.mk (z (some 1) / z (some 0)) (z none / z (some 0) ^ 2) (by rw [div_pow, e]; field_simp), by
      simp only [M.pencil_mk, M.coord_mk]; clear e; fin_cases c <;> simp_all⟩

theorem IsForm.nullstellensatz {I : (Idx X →₀ ℕ) → (X → k) → Prop} (add : ∀ {d f g}, I d f → I d g → I d fun p => f p + g p)
    (mul : ∀ {d e f g}, I d f → IsForm e g → I (d + e) fun p => f p * g p) (h : ∀ p, ∃ d f, IsForm d f ∧ I d f ∧ f p ≠ 0) (c : Idx X → Fin 2) :
    ∀ᶠ N in atTop, I (uniform X N) fun p => chart c p ^ N := by
  classical
  have := Fintype.ofFinite (Idx X)
  let den (d : Idx X →₀ ℕ) (p : X) : k := d.prod fun j n => Points.pen (proj p j) (c j) ^ n
  have den_add d e p : den (d + e) p = den d p * den e p := Finsupp.prod_add_index' (by simp) (by simp [pow_add])
  have den_form d : IsForm d (den d) := (IsForm.prod fun j _ => (pen j (c j)).pow (d j)).cast (by simpa [Finsupp.sum] using d.sum_single)
  let z (p : X) (v : Idx X × Option (Fin 2)) := aff (c v.1) (proj p v.1) v.2
  let Rep F d (f : X → k) := ∀ p, (∀ j, Points.pen (proj p j) (c j) ≠ 0) → f p = den d p * eval (z p) F
  have rep_mul {F G d e f g} (r : Rep F d f) (s : Rep G e g) : Rep (F * G) (d + e) fun p => f p * g p := fun p n => by
    simp only [r p n, s p n, den_add, map_mul]; ring
  have rep_add {F G d e f g} (r : Rep F d f) (s : Rep G e g) : Rep (F + G) (d + e) fun p => f p * den e p + g p * den d p := fun p n => by
    simp only [r p n, s p n, den_add, map_add]; ring
  have rep_C a : Rep (.C a) 0 fun _ => a := by simp [Rep, den]
  have rep_pen j a : Rep (.X (j, some a)) (.single j 1) fun p => Points.pen (proj p j) a := fun p n => by
    simp [-Finsupp.prod_pow, den, z, aff, mul_div_cancel₀, n]
  have rep_y j : Rep (.X (j, none)) (.single j 2) fun p => coord (proj p j) 3 := fun p n => by
    simp [-Finsupp.prod_pow, den, z, aff, mul_div_cancel₀, n]
  have form F : ∃ d f, IsForm d f ∧ Rep F d f := by
    induction F using MvPolynomial.induction_on with
    | C a => exact ⟨_, _, const a, rep_C a⟩
    | add F G hF hG =>
      obtain ⟨⟨d, f, h, r⟩, e, g, h', s⟩ := And.intro hF hG
      exact ⟨_, _, (h.mul (den_form e)).add ((h'.mul (den_form d)).cast (add_comm ..)), rep_add r s⟩
    | mul_X F v hF =>
      obtain ⟨d, f, h, r⟩ := hF
      obtain ⟨j, _ | a⟩ := v
      exacts [⟨_, _, h.mul (y j), rep_mul r (rep_y j)⟩, ⟨_, _, h.mul (pen j a), rep_mul r (rep_pen j a)⟩]
  have poly {d f} (h : IsForm d f) : ∃ F, Rep F d f := by
    induction h with
    | const a => exact ⟨_, rep_C a⟩
    | zero => exact ⟨0, by simp [Rep]⟩
    | pen j a => exact ⟨_, rep_pen j a⟩
    | y j => exact ⟨_, rep_y j⟩
    | add _ _ h h' => exact h.elim fun F r => h'.elim fun G s => ⟨F + G, fun p n => by simp [r p n, s p n, mul_add]⟩
    | mul _ _ h h' => exact ⟨_, rep_mul h.choose_spec h'.choose_spec⟩
  let J : Ideal (MvPolynomial (Idx X × Option (Fin 2)) k) := {
    carrier := {F | ∃ d f, I d f ∧ Rep F d f}
    zero_mem' := let ⟨d, f, _, i, _⟩ := h (proj.symm 0); ⟨_, _, mul i (const 0), by simp [Rep]⟩
    add_mem' := fun ⟨d, f, i, r⟩ ⟨e, g, i', s⟩ => ⟨_, _, add (mul i (den_form e)) (add_comm e d ▸ mul i' (den_form d)), rep_add r s⟩
    smul_mem' := fun G F ⟨d, f, i, r⟩ => let ⟨e, g, h, s⟩ := form G; ⟨_, _, mul i h, by rw [smul_eq_mul, mul_comm G]; exact rep_mul r s⟩ }
  have empty w (hw : ∀ F ∈ J, eval w F = 0) : False := by
    have rel F G (e : ∀ p, (∀ j, Points.pen (proj p j) (c j) ≠ 0) → eval (z p) F = eval (z p) G) : eval w F = eval w G := by
      obtain ⟨d, f, i, r⟩ := J.zero_mem
      simpa [sub_eq_zero] using hw (F - G) ⟨d, f, i, fun p n => by simp [r p n, e p n]⟩
    have (j : Idx X) : ∃ p, Points.pen p (c j) ≠ 0 ∧ aff (c j) p = fun a => w (j, a) := by
      refine exists_aff (z := fun a => w (j, a)) (by simpa using rel (.X (j, c j)) 1 fun p n => by simp [z, aff, n]) ?_
      have := rel (.X (j, none) ^ 2) (.X (j, some 0) * .X (j, some 1) ^ 3 - .X (j, some 0) ^ 3 * .X (j, some 1)) fun p n => by
        simp [z, aff, div_pow, coord_three_sq]; ring
      simpa only [map_pow, map_sub, map_mul, MvPolynomial.eval_X] using this
    choose p n e using this
    obtain ⟨d, f, h, i, ne⟩ := h (proj.symm p)
    obtain ⟨F, r⟩ := poly h
    exact ne (by simp [r (proj.symm p) (by simpa), z, e, hw F ⟨d, f, i, r⟩])
  obtain ⟨_, d, f, i, r⟩ : 1 ∈ J.radical := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k) J ▸ fun w hw => (empty w hw).elim
  filter_upwards [eventually_all.2 fun j => eventually_gt_atTop (d j), eventually_gt_atTop 0] with N l pos
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one.2 pos
  obtain ⟨e, q⟩ := exists_add_of_le (a := d) (b := uniform X N) fun j => Nat.le_of_lt_succ (l j)
  convert mul (mul i (den_form e)) (.chart c) using 2 with p
  · rw [uniform_add, q]
  by_cases n : chart c p = 0
  · simp [n]
  rw [r p (by simpa [chart_eq, Finset.prod_eq_zero_iff] using n), one_pow, map_one, mul_one, ← den_add, ← q, pow_succ]
  simp [den, chart_eq, Finset.prod_pow]

end GaussianFoundations.Points
