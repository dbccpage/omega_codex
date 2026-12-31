import Gln.Motives.AbelianVarieties.Shtukas.Noise.Balls
import Gln.Motives.AbelianVarieties.Shtukas.Noise.Construction

noncomputable section
namespace ShtukaTheory
namespace CompatibleMorphismClassesNoise
open Filter Function Fibre Index

variable [StateTheory] [NoisesExist] {I : Index} {S : I → System} {φ : Fibre I S} {R : Type} [CommRing R] [Adic R]
  {n t t' : I → ℕ} {ν τ τ' a : ℝ} {x : I → R}

theorem abs_le_of_lt_digits {b : ℤ} {i : I} {k : ℕ} (h : |b| < (Adic.L R : ℤ) ^ min (I.digits (Adic.L R) a i) k) :
    |(b : ℝ)| ≤ Real.exp (a * I.U i) := by
  rcases le_total a 0 with le | le
  · obtain rfl : b = 0 := by simpa [digits_nonpos (Adic.one_lt_real R) le] using h
    simpa using Real.exp_nonneg _
  · exact le_trans (by exact_mod_cast h.le)
      ((pow_le_pow_right₀ (Adic.one_lt_real R).le (min_le_left _ k)).trans (pow_digits_le (Adic.one_lt_real R) le i))

theorem powSize_digits (a : ℝ) : I.PowSize R (I.digits (Adic.L R) a) (max a 0) := by
  rcases le_total a 0 with le | le
  · exact HasSize.one.cast (by simp [digits_nonpos (Adic.one_lt_real R) le]) (max_eq_right le).symm
  · exact (max_eq_left le).symm ▸ hasSize_digits (Adic.one_lt_real R) le

theorem residue (sn : I.PowSize R n ν) (a₁ : t ≤ n) (a₂ : t' ≤ n) (b₁ : I.PowSize R t τ) (b₂ : I.PowSize R t' τ')
    (pos : 0 < τ) (lt : τ' < ν) (h : φ.Mor (fun i => (S i).β R (n i) (t i)) (fun i => (S i).β R (n i) (t' i))
      fun i => Res.map (n i) (.toSpanSingleton R R (x i))) :
    ∃ d u : I → ℤ, (∀ i, 0 < d i) ∧ I.IntSize d 0 ∧ I.SizeLE (fun i => u i) (τ' - τ) ∧
      ∀ᶠ i in I.𝒰, (d i : R) * x i - u i ∈ mults R R (n i) := by
  have l := isLattice_β (φ := φ) R
  let P (ε : ℝ) (i : I) (p : {d : ℤ // 0 < d} × ℤ) := |(p.1.1 : ℝ)| ≤ Real.exp (ε * I.U i) ∧
    |(p.2 : ℝ)| ≤ Real.exp ((τ' - τ + ε) * I.U i) ∧ (p.1.1 : R) * x i - p.2 ∈ mults R R (n i)
  have mono (ε ε' i p) (le : ε ≤ ε') (h : P ε i p) : P ε' i p :=
    ⟨h.1.trans (I.exp_mono le i), h.2.1.trans (I.exp_mono (by linarith) i), h.2.2⟩
  have key (ε) (p : 0 < ε) (le : ε ≤ τ) : ∀ᶠ i in I.𝒰, ∃ p, P ε i p := by
    let s (a : ℝ) (i : I) := min (I.digits (Adic.L R) a i) (n i)
    have sl (a) : s a ≤ n := fun _ => min_le_right ..
    have := b₁.pow_le sn a₁
    have c₀ : I.PowSize R (s ε) ε := ((powSize_digits ε).pow_min sn).cast (fun _ => rfl) (by grind)
    have c₁ : I.PowSize R (s (τ' - τ + ε)) (max (τ' - τ + ε) 0) := ((powSize_digits _).pow_min sn).cast (fun _ => rfl) (by grind)
    have st := (l.box n _ sn.modulus (sl (τ' - τ + ε))).toState
    have count := st.count (R := R) (t := ![s ε, s (τ' - τ + ε)]) (f := fun _ => .id _)
      (x := ![fun i => Res.map (n i) (.toSpanSingleton R R (x i)), fun _ => .id _]) sn.modulus
      (Fin.forall_fin_two.2 ⟨sl _, sl _⟩)
      (Fin.forall_fin_two.2 ⟨slide l l sn a₁ a₂ b₁ b₂ (sl _) (sl _) c₀ c₁ pos lt (by grind) h, st.self⟩)
    have lim {k a} (h : I.PowSize R k a) : I.lim (fun i => k i * Real.log (Adic.L R) / I.U i) = a := by
      simpa using Index.lim_eq h.tendsto
    rw [Fin.sum_univ_two, ← st.dim_N, dim_N l sn.modulus (sl _) c₁] at count
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lim c₀, lim c₁, Module.finrank_self, Nat.cast_one] at count
    filter_upwards [Ultrafilter.eventually_not.2 (mt count (by linarith))] with i hi
    push Not at hi
    obtain ⟨b, small, z, ne⟩ := hi
    have z : (b 0 : R) * x i + b 1 ∈ mults R R (n i) := by
      rw [← zsmul_eq_mul, ← zsmul_one, ← one_smul R (x i)]
      rw [Fin.sum_univ_two] at z
      exact (Submodule.Quotient.mk_eq_zero _).1 z
    have e₀ := abs_le_of_lt_digits (small 0)
    have e₁ := abs_le_of_lt_digits (small 1)
    rcases lt_trichotomy (b 0) 0 with k | k | k
    · exact ⟨(⟨-b 0, by omega⟩, b 1), by simpa using e₀, e₁, by convert neg_mem z using 1; push_cast; ring⟩
    · refine (ne (funext (Fin.forall_fin_two.2 ⟨k, Int.eq_zero_of_abs_lt_dvd ?_ (small 1)⟩))).elim
      exact (pow_dvd_pow _ (sl _ i)).trans (Adic.dvd_intCast.1 (by simpa [k] using mem_mults_self.1 z))
    · exact ⟨(⟨b 0, k⟩, -b 1), e₀, by simpa using e₁, by simpa using z⟩
  have : Nonempty {d : ℤ // 0 < d} := ⟨⟨1, one_pos⟩⟩
  obtain ⟨p, hp⟩ := I.saturated_pos (P := P) (fun ε ε' i p _ => mono ε ε' i p) fun ε p =>
    I.skolem ((key (min ε τ) (lt_min p pos) (min_le_right ..)).mono fun i => .imp fun p => mono _ _ i p (min_le_left ..))
  exact ⟨fun i => (p i).1.1, fun i => (p i).2, fun i => (p i).1.2,
    Negligible.intSize (fun b h => (hp b h).mono fun _ => And.left) (.of_forall fun i => (p i).1.2.ne'),
    fun b h => (hp _ (sub_pos.2 h)).mono fun _ h => by simpa using h.2.1, (hp 1 one_pos).mono fun _ h => h.2.2⟩

theorem fraction (h : φ.Vec (fun i => (S i).β R) x a) :
    ∃ d u : I → ℤ, (∀ i, 0 < d i) ∧ I.IntSize d 0 ∧ I.SizeLE (fun i => u i) a ∧ I.Null R fun i => (d i : R) * x i - u i := by
  have l := isLattice_β (φ := φ) R
  obtain ⟨τ, ν, pos, h₁, h₂, h₃⟩ : ∃ τ ν, 0 < τ ∧ 0 ≤ τ + a ∧ τ + a < ν ∧ τ ≤ ν := ⟨|a| + 1, 2 * |a| + 2, by grind⟩
  obtain ⟨n, sn⟩ := I.exists_powSize R (pos.le.trans h₃)
  obtain ⟨t, a₁, b₁⟩ := sn.exists_pow_le pos.le h₃
  obtain ⟨t', a₂, b₂⟩ := sn.exists_pow_le h₁ h₂.le
  obtain ⟨d, u, p, sd, su, z⟩ := residue sn a₁ a₂ b₁ b₂ pos h₂ (h n t t' sn.modulus a₁ a₂ ((b₁.div b₂).sizeLE.mono (by simp)))
  rw [add_sub_cancel_left] at su
  refine ⟨d, u, p, sd, su, ((null l (f := fun i => d i • .toSpanSingleton R R (x i) - u i • .id) pos
    fun y hy => eq_zero l sn ?_ h₂.le ?_).apply fun _ => 1).of_eq (by simp)⟩
  · rw [act_sub, act_zsmul]
    exact sub_mem (smul_mem l sd.int_sizeLE ((bdd_iff l l).1 h τ y hy) (by simp)) (smul_mem l su hy le_rfl)
  · rw [proj_act]
    refine hom_eq_zero (z.mono fun i z => Res.map_eq_zero.2 fun c => ?_) _
    convert Submodule.smul_mem _ c z using 1
    simp; ring

end CompatibleMorphismClassesNoise

theorem elementFunctorNoiseTheory_holds [StateTheory] : ElementFunctorNoiseTheory :=
  have := noisesExist
  { balls := CompatibleMorphismClassesNoise.balls, eq_zero := CompatibleMorphismClassesNoise.smul_eq_zero, bdd_iff := CompatibleMorphismClassesNoise.bdd_iff, slide := fun l l' => CompatibleMorphismClassesNoise.slide l l',
    residue := CompatibleMorphismClassesNoise.residue, fraction := CompatibleMorphismClassesNoise.fraction }

end ShtukaTheory
