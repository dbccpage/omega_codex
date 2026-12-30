import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Orbits
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Liouville

namespace GaussianFoundations.SlidingFunctions.Relations.Nearly
open GaussianFoundations.Motives Filter Matrix Function Set Polynomial
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {M : Coefs ℓ} [Systems.Densities]

theorem two_le : (2 : ℝ) ≤ ℓ ^ 6 := mod_cast hℓ.1.two_le.trans (Nat.le_self_pow (by simp) _)

theorem siegel {s : ℕ} (A : Matrix (Fin s) (Fin (s + 1)) ℤ) {H : ℝ} (one : 1 ≤ H) (le : ∀ i j, |(A i j : ℝ)| ≤ H) :
    ∃ t ≠ 0, A *ᵥ t = 0 ∧ ∀ j, |((t j : ℤ) : ℝ)| ≤ ((s + 1) * H) ^ s := by
  obtain rfl | p := s.eq_zero_or_pos
  · exact ⟨1, by simp, Subsingleton.elim .., by simp⟩
  let _ := Matrix.seminormedAddCommGroup (m := Fin s) (n := Fin (s + 1)) (α := ℤ)
  obtain ⟨t, n, z, l⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A (by simp) (by simpa)
  refine ⟨t, n, z, fun j => (norm_le_pi_norm t j).trans (l.trans ?_)⟩
  simp only [Fintype.card_fin, Nat.cast_succ, add_sub_cancel_left, div_one, Real.rpow_natCast]
  gcongr
  exact max_le one ((norm_le_iff (by linarith)).2 le)

theorem isAlgebraic {α : ℂ} (h : Nearly fun o : Orbit M => o.pow α) (b : Orbit M) : IsAlgebraic ℚ (b.pow α) := by
  obtain ⟨o, f, off⟩ := exists_free M (finite_singleton b.p) le_rfl
  have two := two_le (ℓ := ℓ)
  have near (k : Fin (M.s + 1)) := h {b with k} o (Pi.single 0 1) f (by simpa using off) fun x => by
    by_contra! e
    obtain rfl : x = 0 := f.bijective.1 (funext fun j => by simpa using e j.succ)
    simpa using e 0
  generalize (ℓ : ℝ) ^ 6 = H at two near
  have one : 1 < H := by linarith
  refine .pow (gelfond (s := M.s) (B := H ^ (2 * M.s + 1)) (two.trans (le_self_pow₀ one.le (by simp))) fun C => ?_) _
  filter_upwards [eventually_all.2 fun k => near k ((H ^ (2 * M.s + 1)) ^ (C + 1)) (by positivity),
    (tendsto_pow_atTop_atTop_of_one_lt one).eventually_ge_atTop (M.s + 1)] with N e big
  choose m le n small using e
  obtain ⟨t, t0, z, l⟩ := siegel (.of fun j k => m k j.succ) (one_le_pow₀ one.le) fun _ _ => le _ _
  replace l (k) : |(t k : ℝ)| ≤ (H ^ N * H ^ N) ^ M.s := by grw [l, big]
  refine ⟨ofFn _ fun k => t k * m k 0, ⟨fun e => t0 (funext fun k => ?_), Nat.le_of_lt_succ (ofFn_natDegree_lt (by simp) _), fun i => ?_⟩, ?_⟩
  · exact (mul_eq_zero.1 (congrFun (injective_ofFn _ (e.trans (map_zero _).symm)) k)).resolve_right (by simpa using n k)
  · obtain c | c := lt_or_ge i (M.s + 1)
    · grw [ofFn_coeff_eq_val_of_lt _ c, Int.cast_mul, abs_mul, l, le]; exact le_of_eq (by ring)
    · rw [ofFn_coeff_eq_zero_of_ge _ c, Int.cast_zero, abs_zero]; positivity
  have e : aeval (α * Real.log b.p).exp (ofFn _ fun k => t k * m k 0) = ∑ k, t k * ∑ j, m k j * (vecCons {b with k := k.1} o j).pow α := by
    have (j : Fin M.s) : ∑ k, (t k * m k j.succ : ℂ) = 0 := mod_cast (dotProduct_comm ..).trans (congrFun z j)
    conv_rhs => enter [2, k]; rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp [← mul_assoc, ← Finset.sum_mul, this, ofFn_eq_sum_monomial, Orbit.pow]
  grw [e, norm_sum_le, Finset.mul_sum]
  refine (Finset.sum_lt_sum_of_nonempty (g := fun _ => 1 / (M.s + 1 : ℝ)) Finset.univ_nonempty fun k _ => ?_).trans_eq (by simp; field_simp)
  rw [lt_div_iff₀ (by positivity)]
  grw [norm_mul, Complex.norm_intCast, l, big]
  exact lt_of_eq_of_lt (by ring) (small k)

theorem linear {𝕜 : Type} [NormedField 𝕜] [CharZero 𝕜] {w : Orbit M → 𝕜} (h : Nearly w) (v : Normalised 𝕜) (alg : ∀ o, IsAlgebraic ℚ (w o))
    (φ : 𝕜 →+ ℚ) : ∃ x, ∀ o : Orbit M, o.form ⬝ᵥ x = φ (w o) := by
  have key {o : Fin M.s → Orbit M} {x b} (f : Free o) (e : ∀ j, (o j).form ⬝ᵥ x = φ (w (o j))) (off : Orbit.p b ∉ range fun j => (o j).p) :
      b.form ⬝ᵥ x = φ (w b) := by
    by_contra n
    obtain ⟨⟨d, d0⟩, i⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun j => φ (w (vecCons b o j))
    choose a ha using i
    replace ha (j) : (a j : ℚ) = d * φ (w (vecCons b o j)) := by simpa using ha j
    have ha' (j) : (a j : ℚ_[ℓ]) = d * φ (w (vecCons b o j)) := mod_cast ha j
    obtain ⟨C, l⟩ := v.liouville fun j => alg (vecCons b o j)
    have near := h b o a f off (fun y => by
      by_contra! c
      obtain rfl : y = (d : ℚ_[ℓ]) • x := f.bijective.1 (funext fun j => by simpa [ha', e] using c j.succ)
      simpa [ha', n, nonZeroDivisors.ne_zero d0] using c 0) ((ℓ ^ 6) ^ C) (by positivity)
    obtain ⟨N, ⟨m, le, n, small⟩, l⟩ := (near.and ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two.trans_le (two_le (ℓ := ℓ)))).eventually l)).exists
    have z := congrArg φ (l m le (by rwa [pow_right_comm]))
    simp only [← zsmul_eq_mul, map_sum, map_zsmul, map_zero] at z
    refine n (Int.cast_injective (α := ℚ) ?_)
    simpa [dotProduct, ha, mul_left_comm _ (d : ℚ), ← Finset.mul_sum] using Or.inr (a := d = 0) z
  obtain ⟨o, f, -⟩ := exists_free M finite_empty le_rfl
  obtain ⟨x, e⟩ := f.bijective.2 fun j => φ (w (o j))
  refine ⟨x, fun b => ?_⟩
  obtain ⟨o', f', off⟩ := exists_free M ((finite_range fun j => (o j).p).insert b.p) le_rfl
  exact key f' (fun j => key f (congrFun e) (off j <| .inr ·)) fun ⟨j, e⟩ => off j (.inl e)

end GaussianFoundations.SlidingFunctions.Relations.Nearly
