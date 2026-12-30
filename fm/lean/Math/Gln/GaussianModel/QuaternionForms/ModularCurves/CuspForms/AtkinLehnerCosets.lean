import Gln.GaussianModel.QuaternionForms.ModularCurves.Defs

namespace QuaternionForms.Modular.Forms
open Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

variable {N Q q : ℕ} {A B W : Mat} {i j : Option (Fin q)}

theorem mul_entry (A B : Mat) (i j : Fin 2) : (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by simp [mul_apply]

theorem mat_ext : A = B ↔ A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 := by
  simp [← Matrix.ext_iff, Fin.forall_fin_two, and_assoc]

@[simp] theorem det_hecke (i : Option (Fin q)) : (heckeMatrix q i).det = q := by cases i <;> simp [heckeMatrix]

theorem cancel_right (hW : W.det ≠ 0) (h : A * W = B * W) : A = B :=
  (isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero hW).left).right h

theorem exists_slope (hq : q.Prime) {a b c d : ℤ} (ha : ¬ (q : ℤ) ∣ a) (h : (q : ℤ) ∣ a * d - b * c) :
    ∃ k : Fin q, (q : ℤ) ∣ b - a * k.1 ∧ (q : ℤ) ∣ d - c * k.1 := by
  have := Fact.mk hq
  refine ⟨⟨((b : ZMod q) / a).val, ZMod.val_lt _⟩, ?_⟩
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at *
  grind

theorem hermite (hq : q.Prime) (h : (q : ℤ) ∣ A.det) : ∃ i B, A = B * heckeMatrix q i := by
  rw [det_fin_two] at h
  by_cases h0 : (q : ℤ) ∣ A 0 0 ∧ (q : ℤ) ∣ A 1 0
  · obtain ⟨⟨a, ha⟩, c, hc⟩ := h0
    exact ⟨none, !![a, A 0 1; c, A 1 1], by simp [mat_ext, heckeMatrix, ha, hc, mul_comm]⟩
  obtain ⟨k, ⟨b, hb⟩, d, hd⟩ : ∃ k : Fin q, (q : ℤ) ∣ A 0 1 - A 0 0 * k.1 ∧ (q : ℤ) ∣ A 1 1 - A 1 0 * k.1 := by
    rcases not_and_or.1 h0 with h0 | h0
    · exact exists_slope hq h0 h
    · exact (exists_slope hq h0 (by convert h.neg_right using 1; ring)).imp fun _ => And.symm
  exact ⟨some k, !![A 0 0, b; A 1 0, d], by simp [mat_ext, heckeMatrix]; grind⟩

theorem hecke_inj (hq : q.Prime) {d : ℤ} (hd : ¬ (q : ℤ) ∣ d) (h : d • heckeMatrix q i = A * heckeMatrix q j) : i = j := by
  have := Fact.mk hq
  have e (a b) := congrArg (fun M : Mat => (M a b : ZMod q)) h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  have e1 := e 0 0
  have e2 := e 0 1
  have e3 := e 1 0
  have e4 := e 1 1
  clear e h
  rcases i with _ | i <;> rcases j with _ | j <;> simp [heckeMatrix, mul_entry] at e1 e2 e3 e4
  · rfl
  · grind
  · grind
  · have : (i.1 : ZMod q) = j.1 := by grind
    simpa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt, Fin.ext_iff] using this

theorem hermite_unique (hq : q.Prime) (hA : ¬ (q : ℤ) ∣ A.det) (h : A * heckeMatrix q i = B * heckeMatrix q j) : i = j ∧ A = B := by
  obtain rfl : i = j := hecke_inj (A := A.adjugate * B) hq hA (by rw [mul_assoc, ← h, ← mul_assoc, adjugate_mul, smul_one_mul])
  exact ⟨rfl, cancel_right (by simp [hq.ne_zero]) h⟩

structure IsAtkinLehnerMatrix (N Q : ℕ) (W : Mat) : Prop where
  det : W.det = Q
  a : (Q : ℤ) ∣ W 0 0
  c : (N : ℤ) ∣ W 1 0
  d : (Q : ℤ) ∣ W 1 1

theorem IsAtkinLehnerMatrix.of_det (h : W.det = 1) (hc : (N : ℤ) ∣ W 1 0) : IsAtkinLehnerMatrix N 1 W := ⟨h, one_dvd _, hc, one_dvd _⟩

theorem exists_perm (hq : q.Prime) (hW : ¬ (q : ℤ) ∣ W.det) :
    ∃ e : Equiv.Perm (Option (Fin q)), ∀ i, ∃ B : Mat, B.det = W.det ∧ heckeMatrix q i * W = B * heckeMatrix q (e i) := by
  choose e B h using fun i : Option (Fin q) => hermite (A := heckeMatrix q i * W) hq (by simp)
  have hB (i) : (B i).det = W.det := by simpa [mul_comm, hq.ne_zero] using (congrArg det (h i)).symm
  refine ⟨.ofBijective e (Finite.injective_iff_bijective.1 fun i j hij => ?_), fun i => ⟨B i, hB i, h i⟩⟩
  have k (i) : (B i).adjugate * heckeMatrix q i * W = W.det • heckeMatrix q (e i) := by
    rw [mul_assoc, h, ← mul_assoc, adjugate_mul, smul_one_mul, hB]
  exact (hermite_unique (A := (B i).adjugate) (B := (B j).adjugate) hq (by simpa [det_adjugate, hB])
    (cancel_right (W := W) (fun h => hW (by simp [h])) (by rw [k, k, hij]))).1

def cosets (N q : ℕ) : Finset (Option (Fin q)) := {i | q ∣ N → i ≠ none}

theorem dvd_cancel (hq : q.Prime) (hN : ¬ q ∣ N) {x : ℤ} (h : (N : ℤ) ∣ q * x) : (N : ℤ) ∣ x :=
  (Nat.isCoprime_iff_coprime.2 (hq.coprime_iff_not_dvd.2 hN).symm).dvd_of_dvd_mul_left h

theorem smul_eq_of_hecke (h : A = B * heckeMatrix q j) : (q : ℤ) • B = A * (heckeMatrix q j).adjugate := by
  rw [h, mul_assoc, mul_adjugate, det_hecke, mul_smul_one]

theorem IsAtkinLehnerMatrix.perm (hW : IsAtkinLehnerMatrix N Q W) (hQ : Q ∣ N) (hq : q.Prime) (hqQ : ¬ q ∣ Q) : ∃ e : Equiv.Perm (Option (Fin q)),
    (∀ i, i ∈ cosets N q ↔ e i ∈ cosets N q) ∧ ∀ i ∈ cosets N q, ∃ B, IsAtkinLehnerMatrix N Q B ∧ heckeMatrix q i * W = B * heckeMatrix q (e i) := by
  have hd : ¬ (q : ℤ) ∣ W.det := by rwa [hW.det, Int.natCast_dvd_natCast]
  obtain ⟨e, he⟩ := exists_perm hq hd
  have hc (i) : i ∈ cosets N q ↔ e i ∈ cosets N q := by
    simp only [cosets, Finset.mem_filter_univ]
    refine imp_congr_right fun hN => ?_
    obtain ⟨B, hB, h⟩ := he none
    obtain ⟨c, hc⟩ := (Int.natCast_dvd_natCast.2 hN).trans hW.c
    have := (hermite_unique (j := none) (B := !![W 0 0, q * W 0 1; c, W 1 1]) hq (hB ▸ hd)
      (h.symm.trans (by simp only [mat_ext, mul_entry]; simp [heckeMatrix, hc, mul_comm]))).1
    rw [← e.injective.ne_iff, this]
  refine ⟨e, hc, fun i hi => ?_⟩
  obtain ⟨B, hB, h⟩ := he i
  rw [hc] at hi
  generalize e i = j at h hi
  have k := mat_ext.1 (smul_eq_of_hecke h)
  have z (i) : heckeMatrix q i 1 0 = 0 := by cases i <;> rfl
  simp only [mul_entry, adjugate_fin_two, z, Matrix.smul_apply, smul_eq_mul] at k
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hW.a
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hW.d
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hW.c
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ((Int.natCast_dvd_natCast.2 hQ).trans hW.c)
  refine ⟨B, ⟨hB.trans hW.det, dvd_cancel hq hqQ ?_, ?_, dvd_cancel hq hqQ ?_⟩, h⟩
  · simp [k.1, ← ZMod.intCast_zmod_eq_zero_iff_dvd, h1, h4]
  · cases j
    · exact dvd_cancel hq (by simpa [cosets] using hi) (by simp [k.2.2.1, ← ZMod.intCast_zmod_eq_zero_iff_dvd, h3])
    · have := (mat_ext.1 h).2.2.1
      simp only [mul_entry, z, zero_mul, zero_add, mul_zero, add_zero] at this
      simpa [heckeMatrix] using (hW.c.mul_left _).trans this.dvd
  · simp [k.2.2.2, ← ZMod.intCast_zmod_eq_zero_iff_dvd, h2, h4]

theorem same_coset (hQ : Q ≠ 0) (hA : A.det = Q) (hB : B.det = Q) (h : A * B.adjugate = (Q : ℤ) • W)
    (hAc : (N : ℤ) ∣ A 1 0) (hAd : (Q : ℤ) ∣ A 1 1) (hBc : (N : ℤ) ∣ B 1 0) (hBd : (Q : ℤ) ∣ B 1 1) : IsAtkinLehnerMatrix N 1 W ∧ A = W * B := by
  have e : A = W * B := cancel_right (W := B.adjugate) (by simpa [det_adjugate, hB]) (by rw [h, mul_assoc, mul_adjugate, hB, mul_smul_one])
  refine ⟨.of_det (by simpa [hA, hB, hQ] using congrArg det e) ?_, e⟩
  have := (mat_ext.1 h).2.2.1
  simp only [mul_entry, adjugate_fin_two, Matrix.smul_apply, smul_eq_mul] at this
  rw [← mul_dvd_mul_iff_left (Int.natCast_ne_zero.2 hQ), ← this]
  exact (mul_comm (N : ℤ) Q ▸ mul_dvd_mul hAc hBd).add (mul_dvd_mul hAd hBc.neg_right)

theorem IsAtkinLehnerMatrix.same_coset (hA : IsAtkinLehnerMatrix N Q A) (hB : IsAtkinLehnerMatrix N Q B) (hQ : Q ∣ N) (h0 : Q ≠ 0) : ∃ W, IsAtkinLehnerMatrix N 1 W ∧ A = W * B := by
  have hQ := Int.natCast_dvd_natCast.2 hQ
  have : ∀ i j, (Q : ℤ) ∣ (A * B.adjugate) i j := by
    simp only [Fin.forall_fin_two, mul_entry, adjugate_fin_two]
    exact ⟨⟨(hA.a.mul_right _).add ((hQ.trans hB.c).neg_right.mul_left _), (hA.a.mul_right _).add (hB.a.mul_left _)⟩,
      (hB.d.mul_left _).add (hA.d.mul_right _), ((hQ.trans hA.c).mul_right _).add (hA.d.mul_right _)⟩
  choose W hW using this
  exact ⟨of W, Forms.same_coset h0 hA.det hB.det (Matrix.ext hW) hA.c hA.d hB.c hB.d⟩

theorem exists_atkinLehner {M p : ℕ} (hp : p.Prime) (hM : ¬ p ∣ M) : ∃ W, IsAtkinLehnerMatrix (M * p) p W := by
  obtain ⟨u, v, h⟩ := Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 hM)
  refine ⟨!![u * p, -v; M * p, p], ?_, ?_, ?_, ?_⟩ <;> simp
  grind

end QuaternionForms.Modular.Forms
