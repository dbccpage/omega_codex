import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Factors

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries
open scoped Classical
set_option linter.unusedSectionVars false

variable {ι σ k : Type} [Fintype ι] [Field k] {i : ι} {n : ℕ}

theorem Formal.mem_deep_iff_dvd {u : PowerSeries k} : u ∈ deep Unit k n ↔ X () ^ n ∣ u := mem_deep_unit.trans PowerSeries.X_pow_dvd_iff.symm

theorem Formal.pow_dvd_iff {m} : (X () ^ n : MvPowerSeries Unit k) ∣ X () ^ m ↔ n ≤ m := pow_dvd_pow_iff PowerSeries.X_ne_zero PowerSeries.X_irreducible.not_isUnit

namespace Germ

def line (f : MvPowerSeries σ k) (h : constantCoeff f = 0) : Germ σ Unit k := ⟨fun _ => f, fun _ => h⟩

@[simp] theorem line_apply (f : MvPowerSeries σ k) (h a) : line f h a = f := rfl

theorem axis_comp (x : Germ σ Unit k) (j) : (axis i).comp x j = if j = i then x () else 0 := by simp [axis_apply, apply_ite x.pull]

theorem keep_single (i : ι) : (keep {i} : Germ ι ι k) = (axis i).comp (proj fun _ => i) := by
  ext1 j; rw [axis_comp, keep_apply]; by_cases e : j = i <;> simp [e]

@[simp] theorem proj_axis (i : ι) : (proj fun _ => i).comp (axis i) = (.id : Germ Unit Unit k) := by ext1; simp [axis_apply]

theorem dvd_pull_sub {x y : Germ σ ι k} {a} (h : ∀ i, X a ^ n ∣ x i - y i) (f) : X a ^ n ∣ x.pull f - y.pull f := by
  have m d : X a ^ n ∣ x.mono d - y.mono d := by
    induction d using exponent_induction with
    | zero => simp
    | step d i l => simpa using dvd_mul_sub_mul l (h i)
  simp only [X_pow_dvd_iff, map_sub, sub_eq_zero] at m ⊢
  exact fun e l => by simp only [coeff_pull, m _ e l]

theorem coeff_pull_lead (x : Germ Unit Unit k) {u : PowerSeries k} (h : X () ^ n ∣ u) :
    PowerSeries.coeff n (x.pull u) = jacobian x () () ^ n * PowerSeries.coeff n u := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨w, e⟩ := PowerSeries.X_dvd_iff.2 (x.constantCoeff_curve ())
  rw [map_mul, map_pow, pull_X, show jacobian x () () = PowerSeries.coeff 1 (x ()) from rfl, e, mul_pow, mul_assoc, ← PowerSeries.X]
  simp [PowerSeries.coeff_X_pow_mul', show PowerSeries.constantCoeff (x.pull u) = PowerSeries.constantCoeff u from constantCoeff_pull ..]

theorem pow_eq_of_comp {u x y : Germ Unit Unit k} (h : Associated (X () ^ n) (u ())) (e : u.comp x = y.comp u) : jacobian x () () ^ n = jacobian y () () := by
  have z : PowerSeries.coeff n (u ()) ≠ 0 := by
    obtain ⟨w, l⟩ := h
    simpa [← l, ← PowerSeries.X.eq_1, PowerSeries.coeff_X_pow_mul'] using (w.isUnit.map PowerSeries.constantCoeff).ne_zero
  obtain _ | n := n; · simp at z
  have := mem_deep_unit.1 (y.comp_sub_mem (x := u) (y := 0) (n := n) (fun _ => by simpa using Formal.mem_deep_iff_dvd.2 h.dvd) ()) (n + 1) (by simp)
  rw [← comp_apply, ← e] at this
  simpa [coeff_pull_lead x h.dvd, sub_eq_zero, z] using this

def entry (ψ : Germ ι ι k) (j i : ι) : Germ Unit Unit k := (proj fun _ => j).comp (ψ.comp (axis i))

theorem entry_apply (ψ : Germ ι ι k) (j i a) : ψ.entry j i a = (axis i).pull (ψ j) := by simp [entry]

theorem jacobian_entry (ψ : Germ ι ι k) (j i) : jacobian (ψ.entry j i) () () = jacobian ψ j i := by
  have e l : jacobian (axis i : Germ Unit ι k) l () = if l = i then 1 else 0 := by simp [jacobian_apply, axis_apply, apply_ite (coeff _)]
  simp [entry, Matrix.mul_apply, jacobian_proj, e]

def IsDiag (ψ : Germ ι ι k) : Prop := ∀ i, ψ.comp (keep {i}) = (keep {i}).comp ψ

theorem IsDiag.proj_comp {χ : Germ ι ι k} (h : χ.IsDiag) (i) : (proj fun _ => i).comp χ = (χ.entry i i).comp (proj fun _ => i) := by
  simpa [keep_single, entry, ← comp_assoc] using congr((proj fun _ : Unit => i).comp $(h i)).symm

theorem IsDiag.comp_axis {χ : Germ ι ι k} (h : χ.IsDiag) (i) : χ.comp (axis i) = (axis i).comp (χ.entry i i) := by
  simpa [keep_single, entry, comp_assoc] using congr($(h i).comp (axis i))

theorem IsDiag.entry_comp {χ : Germ ι ι k} (h : χ.IsDiag) (ψ : Germ ι ι k) (j i) : (ψ.comp χ).entry j i = (ψ.entry j i).comp (χ.entry i i) := by
  rw [entry, comp_assoc, h.comp_axis, entry.eq_1 ψ]; simp only [comp_assoc]

theorem IsDiag.comp_entry {χ : Germ ι ι k} (h : χ.IsDiag) (ψ : Germ ι ι k) (j i) : (χ.comp ψ).entry j i = (χ.entry j j).comp (ψ.entry j i) := by
  rw [entry, entry.eq_1 ψ]; simp only [← comp_assoc, h.proj_comp]

theorem IsDiag.comp {ψ χ : Germ ι ι k} (a : ψ.IsDiag) (b : χ.IsDiag) : (ψ.comp χ).IsDiag := fun i => by rw [comp_assoc, b, ← comp_assoc, a, comp_assoc]

theorem associated_comp {u : Germ Unit Unit k} {x : Germ σ Unit k} {m a} (h : Associated (X () ^ n) (u ())) (l : Associated (X a ^ m) (x ())) :
    Associated (X a ^ (m * n)) (u.comp x ()) := .trans (by simpa [pow_mul] using l.pow_pow) (h.map x.pull)

theorem exists_associated {u : PowerSeries k} (h : u ≠ 0) : ∃ n, Associated (X () ^ n) u :=
  (IsDiscreteValuationRing.associated_pow_irreducible h PowerSeries.X_irreducible).imp fun _ => .symm

end Germ

namespace Law
open SteinbergForms.Abelian.Germ
variable {G G' : Law ι k} {ψ : Germ ι ι k}

def Splits (G : Law ι k) : Prop := ∀ i, G.IsHom G (keep {i})

theorem Splits.sum_apply (s : G.Splits) (x : ι → G.Pt σ) (h : ∀ j ≠ i, (x j).germ i = 0) : (∑ j, x j).germ i = (x i).germ i := by
  have := (map_sum (s i).pt x .univ).trans (Fintype.sum_eq_single i fun j n => Pt.ext (Germ.ext fun l => (keep_comp ..).trans (by simp +contextual [h j n])))
  simpa [keep_apply, -map_sum] using congr(($this).germ i)

theorem IsHom.isDiag (h : G.IsHom G' ψ) (s : G.Splits) (s' : G'.Splits) (z : ∀ j i, i ≠ j → ψ.entry j i () = 0) : ψ.IsDiag := by
  replace z j i (n : i ≠ j) : (keep {i}).pull (ψ j) = 0 := by rw [keep_single, comp_pull, ← entry_apply _ _ _ (), z j i n, map_zero]
  have e : ∑ i, ⟨keep {i}⟩ = (⟨.id⟩ : G.Pt ι) :=
    Pt.ext (Germ.ext fun i => (s.sum_apply _ fun j n => by simp [keep_apply, n.symm]).trans (by simp [keep_apply]))
  refine fun i => Germ.ext fun j => ?_
  rw [keep_comp]
  obtain rfl | n := eq_or_ne i j
  · have := s'.sum_apply (fun i => h.pt ⟨keep {i}⟩) (z i)
    rw [← map_sum, e] at this; simpa using this.symm
  · simp [z j i n, n.symm]

theorem IsHom.height (p : ℕ) [Fact p.Prime] [CharP k p] (h : G.IsHom G' ψ) (s : G.Splits) (d : ψ.IsDiag) (a : Associated (X () ^ n) (ψ.entry i i ())) :
    ∃ (e : ℕ) (w : Germ Unit Unit k), n = p ^ e ∧ IsUnit (jacobian w) ∧ Associated (X ()) (w ()) ∧ ψ.entry i i = w.comp (.pow (p ^ e)) := by
  let x : G.Pt (Fin 2) := ⟨(axis i).comp (proj fun _ => 0)⟩
  let z : G.Pt (Fin 2) := ⟨(axis i).comp (line (X 0 + X 1) (by simp))⟩
  have fix (y : Germ (Fin 2) Unit k) : (s i).pt ⟨(axis i).comp y⟩ = ⟨(axis i).comp y⟩ := Pt.ext (by
    rw [IsHom.pt_apply_germ, keep_single, comp_assoc, ← comp_assoc (proj _), proj_axis, id_comp])
  have e : (z - x).germ = (axis i).comp ((proj fun _ => i).comp (z - x).germ) := by
    rw [← comp_assoc, ← keep_single, ← (s i).pt_apply_germ, map_sub, fix, fix]
  have m : X 1 ^ 1 ∣ (z + -x).germ i - (x + -x).germ i := dvd_pull_sub (Sum.rec (fun j => by by_cases e : j = i <;> simp [x, z, axis_apply, e]) (by simp)) _
  have c : X 1 ^ n ∣ (h.pt (z - x) + h.pt x).germ i - (0 + h.pt x).germ i := dvd_pull_sub (Sum.rec (fun j => by
    rw [pair_inl, pair_inl, h.pt_apply_germ, e, ← comp_assoc, d.comp_axis, comp_assoc, axis_comp]
    split_ifs
    · simpa using (pow_dvd_pow_of_dvd (by simpa [sub_eq_add_neg] using m) n).trans
        ((map_pow ..).symm.dvd.trans (map_dvd ((proj fun _ => i).comp (z - x).germ).pull a.dvd))
    · simp) (by simp)) _
  rw [← _root_.map_add, sub_add_cancel, zero_add] at c
  simp only [h.pt_apply_germ, x, z, comp_apply, comp_pull, ← entry_apply _ _ _ ()] at c
  generalize ψ.entry i i = u at a c
  have q : p.Prime := Fact.out
  have b {d} (z : PowerSeries.coeff d (u ()) ≠ 0) : ∃ e, n ≤ p ^ e ∧ p ^ e ≤ d ∧ p ^ e ∣ d := by
    have d0 : d ≠ 0 := by rintro rfl; simp at z
    obtain ⟨e, r, o, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd d0 p q.ne_one
    have l := Nat.le_of_dvd d0.bot_lt (dvd_mul_right ..)
    refine ⟨e, not_lt.1 fun g => ?_, l, dvd_mul_right ..⟩
    have := X_pow_dvd_iff.1 c (.single 0 (p ^ e * r - p ^ e) + .single 1 (p ^ e)) (by simpa)
    rw [map_sub, coeff_axis, pull_eq, 
      show ∀ f h, subst (line (σ := Fin 2) (k := k) f h) (u ()) = PowerSeries.subst f (u ()) from fun _ _ => rfl, PowerSeries.coeff_subst_X_zero_add_X_one] at this
    have w := (CharP.natCast_eq_natCast k p).2 (Choose.choose_pow_mul_pow_mul_modEq_choose_nat (k := e) (a := r) (b := 1))
    rw [mul_one] at w
    simp [q.ne_zero, l, z, w, CharP.cast_eq_zero_iff k p, o] at this
  have z : PowerSeries.coeff n (u ()) ≠ 0 := by
    obtain ⟨w, l⟩ := a
    simpa [← l, ← PowerSeries.X.eq_1, PowerSeries.coeff_X_pow_mul'] using (w.isUnit.map PowerSeries.constantCoeff).ne_zero
  obtain ⟨e, rfl⟩ : ∃ e, n = p ^ e := (b z).imp fun _ l => l.1.antisymm l.2.1
  let w : Germ Unit Unit k := .ofCoeffs fun _ d => PowerSeries.coeff (p ^ e * d) (u ())
  have o : PowerSeries.coeff 1 (w ()) ≠ 0 := by simpa [w, coeff_ofCoeffs]
  refine ⟨e, w, rfl, (Matrix.isUnit_iff_isUnit_det _).2 (by simpa using! o), ?_, Germ.ext fun _ => PowerSeries.ext fun d => ?_⟩
  · obtain ⟨v, l⟩ := PowerSeries.X_dvd_iff.2 (w.constantCoeff_curve ())
    exact l ▸ associated_mul_unit_right _ _ (PowerSeries.isUnit_iff_constantCoeff.2 (by simpa [l] using o))
  · rw [comp_apply, coeff_pow_pull, coeff_ofCoeffs]
    obtain ⟨d, rfl⟩ | l := em (p ^ e ∣ d)
    · simp +contextual [q.ne_zero]
    · simpa [l] using mt (fun z => let ⟨_, g, _, t⟩ := b z; (pow_dvd_pow p ((Nat.pow_le_pow_iff_right q.one_lt).1 g)).trans t) l

end Law
end SteinbergForms.Abelian
