import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Variables

namespace GaussianFoundations.SlidingFunctions.Projection
open GaussianFoundations.Motives Set Function MeasureTheory
variable {ℓ n : ℕ} [Fact (1 < ℓ)] {I α : Type} {k : (I → Fin ℓ) → α} {x z : (I → Fin ℓ) → UnitAddCircle} {ε : ℝ}

theorem carry_mem (q : ℕ) (s t : UnitAddCircle) : lead q (s + t) - (lead q s + lead q t) ∈ ({0, 1} : Finset (ZMod q)) := by
  induction s using QuotientAddGroup.induction_on with | _ s
  induction t using QuotientAddGroup.induction_on with | _ t
  have := Int.le_floor_add (q * s) (q * t); have := Int.le_floor_add_floor (q * s) (q * t)
  simp only [← AddCircle.coe_add, Motives.Digit.lead_coe, mul_add]
  obtain e | e : ⌊q * s + q * t⌋ = ⌊q * s⌋ + ⌊q * t⌋ ∨ ⌊q * s + q * t⌋ = ⌊q * s⌋ + ⌊q * t⌋ + 1 := by omega
  all_goals simp [e]

theorem exists_torsion {γ : Gate I (Fin ℓ)} {f : α → UnitAddCircle} (r : Reads k n) (h : Finitary x)
    (e : ∀ ω, k (γ.1 ω) = k ω ∧ x (γ.1 ω) = x ω + f (k ω)) : ∃ m, ∀ u ≥ m, ∀ ω, ∃ j : ZMod (ℓ ^ u), j.toAddCircle = f (k ω) := by
  classical
  obtain ⟨T, d, g⟩ := (r.1.pair h).exists_dependsOn_and_gateOn γ
  obtain ⟨σ, rfl⟩ := g.exists_perm
  refine ⟨T.card, fun u l o => ?_⟩
  let s : Finset (T → Fin ℓ) := {z | k (updateFinset o T z) = k o}
  replace e z := e (updateFinset o T z)
  simp only [Gate.ofPerm_apply, restrict_update, update_update] at e
  have a : ∑ z ∈ s, (x (updateFinset o T z) + f (k o)) = ∑ z ∈ s, x (updateFinset o T z) :=
    Finset.sum_equiv σ (by simp [s, e]) (by simp +contextual [s, e])
  have c := (r.fibre o).symm.trans (unif_eq_card (dependsOn_map d (·.1 = k o)) o)
  obtain ⟨b, v⟩ : s.card ∣ ℓ ^ u := .trans ⟨ℓ ^ n, by simp [Fintype.card_subtype, field, NeZero.ne] at c; rw [mul_comm]; exact_mod_cast c⟩ (pow_dvd_pow _ l)
  rw [Finset.sum_add_distrib, add_eq_left, Finset.sum_const] at a
  obtain ⟨j, -, q⟩ := (AddCircle.nsmul_eq_zero_iff (u := f (k o)) (NeZero.pos (ℓ ^ u))).1 (by rw [v, mul_nsmul, a, smul_zero])
  exact ⟨j, by rw [ZMod.toAddCircle_natCast, ← q, mul_one]⟩

theorem unif_lead_ne (K : Control ℓ I) (Q : ℕ) [NeZero Q] (F : Finitary x) (d : DependsOn x (↑K.digits)ᶜ) (e : ∀ ω, dist (z ω) (x ω + K.offset ω) ≤ ε) :
    unif.real {ω | lead Q (x ω + K.offset ω) ≠ lead Q (z ω)} ≤ 2 * (Q * (2 * ε + K.U⁻¹)) := by
  have p : 0 ≤ ε := dist_nonneg.trans (e 0)
  have := K.U_pos
  have : (0 : ℝ) < Q := mod_cast NeZero.pos Q
  let m := ⌊2 * ε * K.U⌋₊ + 1
  let s := Q * (m / K.U)
  have lo : Q * (2 * ε) < s := by simp only [s]; gcongr; rw [lt_div_iff₀ K.U_pos]; exact Nat.lt_succ_floor _
  have hi : s ≤ Q * (2 * ε + K.U⁻¹) := by simp only [s, m, Nat.cast_succ]; grw [Nat.floor_le (by positivity)]; simp [field]
  have q : 0 < s := by positivity
  let E (j : ℕ) := {ω | ‖Q • (x ω + K.offset ω) + ↑(j * s)‖ ≤ Q * ε}
  have f (j : ℕ) := (F.pair ⟨_, K.dependsOn_offset⟩).map fun a => ‖Q • (a.1 + a.2) + ↑(j * s)‖ ≤ Q * ε
  have same j : unif.real (E j) = unif.real (E 0) := by
    obtain ⟨δ, -, w, e⟩ := K.exists_add (h := fun _ => (j * m : ℕ)) (S := ∅) (fun _ _ _ => rfl) (by simp)
    refine .trans ?_ (unif_real_comp_gate (f 0) δ)
    simp only [e, d (w _), ZMod.toAddCircle_natCast, E, smul_add, add_assoc, ← AddCircle.coe_nsmul, ← AddCircle.coe_add]
    congr! 8; simp [s, Control.U]; ring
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
  · simpa [E] using (not_lt.1 (mt (Motives.Digit.lead_eq Q) n)).trans (mul_le_mul_of_nonneg_left (e ω) this.le)
  · grw [← hi, ← inv_mul_le_iff₀' q, Nat.lt_floor_add_one s⁻¹]; linarith [measureReal_le_one (μ := unif) (s := E 0)]

end GaussianFoundations.SlidingFunctions.Projection
