import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Flags.TailBounds

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Flags
open GaussianFoundations GaussianFoundations.Flag Lin.Sub Scales Function MeasureTheory
variable {L : Lin} [Ranked L] {ι P : Type} [Finite ι] [Finite P] {K U : ℝ}

theorem ex_univ (y : SubspaceFlag₂ L (P → Bool)) : ex y .univ = gap (y.map (spread (.prodComm _ (P → Bool)))) (y.map (spread (.refl _))) := by
  have a (u : P → Bool) (z : P ⊕ P → Bool) : Function.extend Embedding.inr u z = Sum.elim (z ∘ .inl) u := Scales.extend_eq (by simp) (by simp)
  have b (u : P → Bool) (z : P ⊕ P → Bool) : Function.extend Embedding.inl u z = Sum.elim u (z ∘ .inr) := Scales.extend_eq (by simp) (by simp)
  rw [← Apart.gap_eq (e := .inr) (f := .inl) (by simp [Scales.Apart]), ← gap_rename (Equiv.sumArrowEquivProdArrow ..), eq_comm]
  congr 1 <;> ext t v <;> simp only [GaussianFoundations.Flag.map_apply, mem_spread, mem_rename, mem_push, a, b] <;> refine ⟨fun h z => ?_, fun h z => h (Sum.elim z z)⟩
  exacts [h (z ∘ .inl), h (z ∘ .inr)]

def cut (K : ℝ) (y : SubspaceFlag₂ L ι) : SubspaceFlag₂ L ι := y.comp (fun x => max (min x K) (-K)) ((Score.max _).comp (.min _))

theorem rms_gap_cut_cut_le (y z : SubspaceFlag₂ L ι) : measureRootMeanSquare (gap (cut K y) (cut K z)) ≤ measureRootMeanSquare (gap y z) := by
  rw [rootMeanSquare_gap, rootMeanSquare_gap]; gcongr; refine le_of_sq_le_sq ?_ (by simp)
  rw [d2_sq_eq_integral, d2_sq_eq_integral, cut, cut, integral_joint_comp _ _ _ _ fun p => (p.1 - p.2) ^ 2]
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (memLp_sub y z).integrable_sq (.of_forall fun p => sq_le_sq.2 (by grind))

theorem lawSupportedIn_inv_smul_cut (p : 0 < K) (y : SubspaceFlag₂ L ι) : (K⁻¹ • cut K y).LawSupportedIn (.Icc (-1) 1) := by
  rw [smul_eq _ (by positivity), cut, comp_comp]
  exact lawSupportedIn_comp _ _ measurableSet_Icc fun x => by simp [le_inv_mul_iff₀ p, inv_mul_le_iff₀ p, p.le]

variable [Nonempty ι] {y : SubspaceFlag₂ L ι}

theorem fourth_le_gap (s : Condition.Semistable y) (b : Scales.Bounded y) :
    ∫ x, x ^ 4 ∂y.law ≤ Nat.card ι * ∫ x, x ^ 4 ∂gap (y.map (spread (.prodComm ι ι))) (y.map (spread (.refl _))) := by
  obtain ⟨B, lo, hi⟩ := b
  have b : y.LawSupportedIn (.Icc (-B) B) := lawSupportedIn_Icc_iff.2 ⟨lo, fun t l => bot_unique (hi ▸ y.antitone l.le)⟩
  have sc : Score fun x => max (min (x ^ 3) (B ^ 3)) ((-B) ^ 3) :=
    .of_continuous (((Odd.strictMono_pow (by decide)).monotone.min monotone_const).max monotone_const) (by fun_prop) 0 (|B ^ 3| + |(-B) ^ 3|) fun x => by
      generalize x ^ 3 = u, B ^ 3 = v, (-B) ^ 3 = w; grind
  have n := pair_nonpos s (y.comp _ sc)
  have e := (scales_spread (L := L) (.refl (ι × ι))).integral y (· ^ 4)
  have u := b.map (spread (.prodComm ι ι))
  have v := b.map (spread (.refl (ι × ι)))
  rw [GaussianFoundations.Flag.map_comp] at n
  generalize y.map (spread (.prodComm ι ι)) = z, y.map (spread (.refl (ι × ι))) = z' at *
  have m := (ae_fst z z' u).and (ae_snd z z' v)
  have i (f : ℝ × ℝ → ℝ) (c : Continuous f) : Integrable f (joint z z') := by
    have := c.continuousOn.integrableOn_compact (μ := joint z z') ((isCompact_Icc (a := -B) (b := B)).prod (isCompact_Icc (a := -B) (b := B)))
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (by exact m)] at this
  rw [pair_comm, pair_comp, integral_swap, integral_congr_ae (g := fun p => p.2 ^ 3 * p.1) (m.mono fun p m => by
    have o := (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)).monotone
    simp only [min_eq_left (o m.2.2), max_eq_left (o m.2.1)])] at n
  have := integral_mono (i (fun p => p.2 ^ 4) (by fun_prop)) (i (fun p => (p.1 - p.2) ^ 4 + 4 * (p.2 ^ 3 * p.1)) (by fun_prop)) fun p => by
    dsimp only; linarith [sq_nonneg (p.1 * (p.1 - 2 * p.2)), sq_nonneg (p.1 * p.2)]
  rw [integral_add (i _ (by fun_prop)) (i _ (by fun_prop)), integral_const_mul, integral_snd z z' (· ^ 4), e] at this
  have p := card_pos ι
  rw [integral_gap _ _ (· ^ 4), Nat.card_prod, Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ p.ne', le_div_iff₀ p]; linarith

theorem rms_gap_cut_le_of_fourth_moment (b : Scales.Bounded y) (h : ∫ x, x ^ 4 ∂y.law ≤ Nat.card ι * U ^ 4) (p : 0 < K) : measureRootMeanSquare (gap y (cut K y)) ≤ U ^ 2 / K := by
  obtain ⟨B, lo, hi⟩ := b
  have b : y.LawSupportedIn (.Icc (-B) B) := lawSupportedIn_Icc_iff.2 ⟨lo, fun t l => bot_unique (hi ▸ y.antitone l.le)⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [rootMeanSquare_gap, div_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (card_pos ι), d2_comm, cut, d2_comp_sq]
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (b.integrable (f := (· ^ 4 / K ^ 2)) (by fun_prop)) (.of_forall fun x => ?_)).trans ?_
  · dsimp only; rw [le_div_iff₀ (by positivity), ← mul_pow, pow_mul x 2 2]
    apply sq_le_sq' <;> simp only [max_def, min_def] <;> split_ifs <;> nlinarith
  · grw [integral_div, h]; exact le_of_eq (by ring)

end Maass.HardSubspace₂.SeparatingFlags₂.Flags
