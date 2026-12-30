import Gln.GaussianModel.Foundations.Motives.Digit.Defs
import Gln.GaussianModel.Foundations.Motives.Readings.Fano

noncomputable section
namespace GaussianFoundations.Motives
open Set Function MeasureTheory GaussianFoundations.Flag
variable {ℓ n : ℕ} [l : Fact (1 < ℓ)] {I α β : Type} {k : (I → Fin ℓ) → α} {k' : (I → Fin ℓ) → β} {x z f : (I → Fin ℓ) → UnitAddCircle} {ε : ℝ}

namespace Digit

def lead (ℓ : ℕ) : UnitAddCircle → ZMod ℓ := Periodic.lift (f := fun t : ℝ => (⌊ℓ * t⌋ : ZMod ℓ)) fun t => by simp [mul_add]

theorem lead_coe (ℓ) (t : ℝ) : lead ℓ t = ⌊ℓ * t⌋ := rfl

theorem lead_add (t) : lead ℓ (t + ↑(ℓ : ℝ)⁻¹) = lead ℓ t + 1 := by
  induction t using QuotientAddGroup.induction_on
  rw [← AddCircle.coe_add, lead_coe, lead_coe, mul_add, mul_inv_cancel₀ (NeZero.ne _)]; simp

theorem lead_eq (ℓ : ℕ) {s t : UnitAddCircle} (h : ℓ * dist t s < ‖ℓ • s‖) : lead ℓ s = lead ℓ t := by
  obtain ⟨d, rfl, e⟩ : ∃ d : ℝ, t = s + d ∧ dist t s = |d| := by
    obtain ⟨d, e⟩ := QuotientAddGroup.mk_surjective (t - s)
    exact ⟨d - _root_.round d, by simp [e, (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := _root_.round d)).2 (by simp)], by rw [dist_eq_norm, ← e, UnitAddCircle.norm_eq]⟩
  induction s using QuotientAddGroup.induction_on with | _ s
  rw [e, ← AddCircle.coe_nsmul, UnitAddCircle.norm_eq, abs_sub_round_eq_min, lt_min_iff, nsmul_eq_mul, Int.fract] at h
  rw [← AddCircle.coe_add, lead_coe, lead_coe]; congr 1; symm; rw [Int.floor_eq_iff]
  constructor <;> nlinarith [le_abs_self d, neg_abs_le d, ℓ.cast_nonneg (α := ℝ)]

theorem exists_round (N : ℕ) [NeZero N] (t : UnitAddCircle) : ∃ j : ZMod N, dist (ZMod.toAddCircle j) t ≤ (N : ℝ)⁻¹ := by
  induction t using QuotientAddGroup.induction_on with | _ t
  have p : (0 : ℝ) < N := mod_cast NeZero.pos N
  refine ⟨_root_.round (t * N), ?_⟩
  grw [ZMod.toAddCircle_intCast, dist_comm, dist_eq_norm, ← AddCircle.coe_sub, QuotientAddGroup.norm_mk_le_norm, sub_div' p.ne', norm_div,
    Real.norm_eq_abs, abs_sub_round, one_half_lt_one]
  simp

end Digit
open Digit

theorem variesOn_iff (h : Finitary k) : VariesOn k x ↔
    Finitary x ∧ ∀ a, unif.real {ω | (k ω, x ω) = a} = unif.real {ω | (k ω, x ω + ↑(ℓ : ℝ)⁻¹) = a} := by
  refine ⟨fun ⟨f, γ, e⟩ => ⟨f, fun a => by simpa only [e] using (unif_real_comp_gate ((h.pair f).map (· = a)) γ).symm⟩, fun ⟨f, e⟩ => ⟨f, ?_⟩⟩
  obtain ⟨T, d⟩ := h.pair f
  exact (exists_gate_of_law_eq d (dependsOn_map d fun a => (a.1, a.2 + ↑(ℓ : ℝ)⁻¹)) e).imp fun _ h => by simpa using h.2

namespace VariesOn
variable (h : VariesOn k x)
include h

section
omit l

theorem of_factors (e : k'.FactorsThrough k) : VariesOn k' x := ⟨h.1, h.2.imp fun _ h ω => ⟨e (h ω).1, (h ω).2⟩⟩
theorem isVariable : IsVariable x := h.of_factors fun _ _ _ => rfl

theorem add (F : Finitary f) (e : f.FactorsThrough k) : VariesOn k (x + f) :=
  ⟨(h.1.pair F).map fun a => a.1 + a.2, h.2.imp fun _ h ω => ⟨(h ω).1, by simp [h, e (h ω).1, add_right_comm]⟩⟩

theorem comp (δ : Gate I (Fin ℓ)) : VariesOn (fun ω => k (δ.1 ω)) (x ∘ δ.1) := let ⟨γ, e⟩ := h.2; ⟨h.1.gate δ, δ⁻¹ * γ * δ, by simp [e]⟩

end

theorem apart (F : Finitary k) {S : Set I} (s : DependsOn k S) (d : DependsOn x S) (d' : DependsOn k' Sᶜ) : VariesOn (fun ω => (k' ω, k ω)) x := by
  obtain ⟨T, u, d⟩ := (F.pair h.1).exists_subset (dependsOn_pair s d)
  obtain ⟨γ, g, e⟩ := exists_gate_of_law_eq d (dependsOn_map d fun a => (a.1, a.2 + ↑(ℓ : ℝ)⁻¹)) ((variesOn_iff F).1 h).2
  exact ⟨h.1, γ, by simpa [g.fix d' (disjoint_compl_left.mono_right u)] using e⟩

theorem reads (r : Reads k n) : Reads (fun ω => (k ω, lead ℓ (x ω))) (n + 1) := by
  have F := r.finitary.pair (h.1.map (lead ℓ))
  refine ⟨F, fun o => ?_⟩
  obtain ⟨γ, e⟩ := h.2
  let P j := unif.real {ω | (k ω, lead ℓ (x ω)) = (k o, j)}
  have p : Periodic P 1 := fun j => by simpa [P, e, lead_add] using (unif_real_comp_gate (F.map (· = (k o, j + 1))) γ).symm
  have c j : P j = P 0 := by simpa using p.nat_mul_eq j.val
  have s : ∑ j, P j = unif.real {ω | k ω = k o} := by
    rw [← measureReal_iUnion_fintype (fun i j n => by simp +contextual [onFun, disjoint_left, n]) fun j => (F.map (· = (k o, j))).measurableSet]
    congr; ext; simp
  refine (c _).trans ?_
  rw [pow_succ, ← r.fibre o, ← s]; simp [c, field, NeZero.ne]

theorem reads_lead : Reads (fun ω => lead ℓ (x ω)) 1 := (h.isVariable.reads (n := 0) ⟨.const _, by simp⟩).congr (by simp)

theorem flag {L : Lin} [World L] (R : Charts L ℓ I) (r : Reads k n) :
    (R.flag fun ω => (k ω, lead ℓ (x ω))) = R.flag k + (R.flag fun ω => lead ℓ (x ω)) ∧ pair (R.flag k) (R.flag fun ω => lead ℓ (x ω)) = 0 :=
  R.flag_indep r h.reads_lead (h.reads r)

end VariesOn

namespace Control
variable (K : Control ℓ I)

omit l in
theorem exists_digits (T : Finset I) : ∃ K : Control ℓ I, K.digits = T := by
  have e : (T → Fin ℓ) ≃ Fin (ℓ ^ T.card) := Finite.equivFinOfCardEq (by simp [Nat.card_fun])
  exact ⟨⟨T, fun ω => e (T.restrict ω), by simp, by simp [Fin.val_inj, restrict_eq_iff_eqOn]⟩, rfl⟩

omit l in
theorem dependsOn_u : DependsOn K.u K.digits := fun _ _ => (K.u_eq ..).2

theorem reads_u : Reads K.u K.digits.card := .of_digits K.u_eq
theorem one_le_U : 1 ≤ K.U := one_le_pow₀ (mod_cast l.out.le)
theorem U_pos : 0 < K.U := one_pos.trans_le K.one_le_U

def offset (ω : I → Fin ℓ) : UnitAddCircle := ZMod.toAddCircle (K.u ω : ZMod (ℓ ^ K.digits.card))

omit l in
theorem cast_eq {ω ω'} : (K.u ω : ZMod (ℓ ^ K.digits.card)) = K.u ω' ↔ EqOn ω ω' K.digits := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (K.u_lt _), Nat.mod_eq_of_lt (K.u_lt _), K.u_eq]

theorem offset_eq {ω ω'} : K.offset ω = K.offset ω' ↔ EqOn ω ω' K.digits := ZMod.toAddCircle_inj.trans K.cast_eq
theorem dependsOn_offset : DependsOn K.offset K.digits := fun _ _ => K.offset_eq.2

theorem exists_add {h : (I → Fin ℓ) → ZMod (ℓ ^ K.digits.card)} {S : Finset I} (s : DependsOn h S) (d : Disjoint S K.digits) :
    ∃ δ : Gate I (Fin ℓ), GateOn (S ∪ K.digits) δ.1 ∧ (∀ ω, ∀ i ∉ K.digits, δ.1 ω i = ω i) ∧
      ∀ ω, K.offset (δ.1 ω) = K.offset ω + ZMod.toAddCircle (h ω) := by
  classical
  have (ω : I → Fin ℓ) (j : ZMod (ℓ ^ K.digits.card)) : ∃ ω', (∀ i ∉ K.digits, ω' i = ω i) ∧ K.u ω' = j := by
    have i : Injective fun z => (K.u (updateFinset ω K.digits z) : ZMod (ℓ ^ K.digits.card)) := by simp [Injective, cast_eq, ← restrict_eq_iff_eqOn]
    obtain ⟨z, e⟩ := (i.bijective_of_nat_card_le (by simp)).2 j
    exact ⟨_, fun _ m => dite_eq_right m, e⟩
  choose F w e using this
  have H ω j : h (F ω j) = h ω := s fun i m => w _ _ i (Finset.disjoint_left.1 d m)
  have I ω j : F (F ω j) (K.u ω) = ω := funext fun i => by by_cases m : i ∈ K.digits; exacts [K.cast_eq.1 (e ..) m, by simp [w, m]]
  let δ : Equiv.Perm _ := ⟨fun ω => F ω (K.u ω + h ω), fun ω => F ω (K.u ω - h ω), fun _ => by simp [H, e, I], fun _ => by simp [H, e, I]⟩
  have g : GateOn (S ∪ K.digits) δ := ⟨fun _ i m => w _ _ i (mt .inr m), fun E i m => by
    by_cases t : i ∈ K.digits
    · exact K.cast_eq.1 (by simpa [δ, e, s (eqOn_union.1 E).1, cast_eq] using (eqOn_union.1 E).2) t
    · simpa [δ, w, t] using E m⟩
  exact ⟨⟨δ, _, toFinite _, g⟩, g, fun _ => w _ _, fun ω => by simp [offset, δ, e]⟩

theorem unif_lead_ne (F : Finitary x) (d : DependsOn x (↑K.digits)ᶜ) (e : ∀ ω, dist (z ω) ((x + K.offset) ω) ≤ ε) :
    unif.real {ω | lead ℓ ((x + K.offset) ω) ≠ lead ℓ (z ω)} ≤ 2 * (ℓ * (2 * ε + K.U⁻¹)) := by
  have p : 0 ≤ ε := dist_nonneg.trans (e 0)
  have := K.U_pos
  have : (0 : ℝ) < ℓ := mod_cast NeZero.pos ℓ
  let m := ⌊2 * ε * K.U⌋₊ + 1
  let s := ℓ * (m / K.U)
  have lo : ℓ * (2 * ε) < s := by simp only [s]; gcongr; rw [lt_div_iff₀ K.U_pos]; exact Nat.lt_succ_floor _
  have hi : s ≤ ℓ * (2 * ε + K.U⁻¹) := by simp only [s, m, Nat.cast_succ]; grw [Nat.floor_le (by positivity)]; simp [field]
  have q : 0 < s := by positivity
  let E (j : ℕ) := {ω | ‖ℓ • (x ω + K.offset ω) + ↑(j * s)‖ ≤ ℓ * ε}
  have f (j : ℕ) := (F.pair ⟨_, K.dependsOn_offset⟩).map fun a => ‖ℓ • (a.1 + a.2) + ↑(j * s)‖ ≤ ℓ * ε
  have same j : unif.real (E j) = unif.real (E 0) := by
    obtain ⟨δ, -, w, e⟩ := K.exists_add (h := fun _ => (j * m : ℕ)) (S := ∅) (fun _ _ _ => rfl) (by simp)
    refine .trans ?_ (unif_real_comp_gate (f 0) δ)
    simp only [e, d (w _), ZMod.toAddCircle_natCast, E, smul_add, add_assoc, ← AddCircle.coe_nsmul, ← AddCircle.coe_add]
    congr! 8; simp [s, U]; ring
  have sum := measureReal_biUnion_finset (μ := unif) (s := .range ⌊s⁻¹⌋₊) (f := E) (fun i a j b n => disjoint_left.2 fun ω u v => by
    have h := (norm_sub_le _ _).trans (add_le_add u.out v.out)
    rw [add_sub_add_left_eq_sub, ← AddCircle.coe_sub, UnitAddCircle.norm_eq, abs_le] at h
    have B {i : ℕ} (a : i ∈ Finset.range ⌊s⁻¹⌋₊) : 0 ≤ i * s ∧ (i + 1) * s ≤ 1 :=
      ⟨by positivity, (le_div_iff₀ q).1 (by simpa using (Nat.le_floor_iff (by positivity)).1 (Finset.mem_range.1 a))⟩
    generalize _root_.round (i * s - j * s) = r at h
    obtain c | c : (i + 1 : ℝ) ≤ j ∨ (j + 1 : ℝ) ≤ i := by norm_cast; omega
    all_goals obtain o | o | o : (r : ℝ) + 1 ≤ 0 ∨ (r : ℝ) = 0 ∨ (1 : ℝ) ≤ r := by norm_cast; omega
    all_goals linarith [B a, B b, mul_le_mul_of_nonneg_right c q.le]) fun j _ => (f j).measurableSet
  replace sum := sum.ge.trans measureReal_le_one
  simp only [same, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  refine (measureReal_mono (s₂ := E 0) fun ω n => ?_).trans ?_
  · simpa [E] using (not_lt.1 (mt (lead_eq ℓ) n)).trans (mul_le_mul_of_nonneg_left (e ω) this.le)
  · grw [← hi, ← inv_mul_le_iff₀' q, Nat.lt_floor_add_one s⁻¹]; linarith [measureReal_le_one (μ := unif) (s := E 0)]

end Control
end GaussianFoundations.Motives
