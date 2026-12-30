import Gln.Reciprocity.FontaineMazur.GrowingRank.GroundLimits
import Gln.Reciprocity.FontaineMazur.GrowingRank.PolynomialLine.Defs

noncomputable section

open Filter Topology NumberField Matrix ParabolicBundle FontaineMazurTheory.Format

namespace FontaineMazurTheory

variable {F : Type} [Field F] [NumberField F]

namespace Format

def vanishing (N : ℕ) (c : OnePoint (𝓞 F)) (e : ℕ) : Submodule F (Fin (N + 1) → F) :=
  LinearMap.ker (mapAlgebraMap F (.of fun j i : Fin (N + 1) => if j < e then jetMatrix c (N + 1) (N + 1) j i else 0)).mulVecLin

omit [NumberField F] in
theorem mem_vanishing {N e : ℕ} {c : OnePoint (𝓞 F)} {x} : x ∈ vanishing N c e ↔
    ∀ j : Fin (N + 1), j < e → (jetMatrix (c.map (algebraMap (𝓞 F) F)) (N + 1) (N + 1) *ᵥ x) j = 0 := by
  rw [← jetMatrix_map]
  refine funext_iff.trans (forall_congr' fun j => ?_)
  by_cases h : j < e <;> simp [h, mulVec, dotProduct]

theorem exists_house_jetMatrix_le (c : OnePoint (𝓞 F)) :
    ∃ B ≥ (1 : ℝ), ∀ N j i, house (jetMatrix c N N j i : F) ≤ B ^ N := by
  induction c with
  | infty => exact ⟨1, le_rfl, fun N j i => by rw [jetMatrix_infty_apply]; split_ifs <;> simp [house]⟩
  | coe c =>
    have := house_nonneg (c : F)
    refine ⟨(house (c : F) + 1) * 2, by linarith, fun N j i => ?_⟩
    rw [jetMatrix_coe_apply, mul_pow]
    push_cast
    refine (house_mul_le ..).trans (mul_le_mul ((house_pow_le ..).trans ?_) ?_ (house_nonneg _) (by positivity))
    · exact (pow_le_pow_left₀ this (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
    · rw [← Int.cast_natCast, house_intCast]
      exact_mod_cast (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right two_pos i.2.le)

theorem moderate_vanishing {N : ℝ → ℕ} {n : ℝ} (le : ∀ᶠ h in atTop, N h ≤ n * h) (c : OnePoint (𝓞 F)) (e : ℝ → ℕ) :
    Moderate fun h => vanishing (N h) c (e h) := by
  obtain ⟨B, one, hB⟩ := exists_house_jetMatrix_le c
  refine ⟨_, (heightLE_ker_range (c := 2 * B * (|n| + 1)) 1 (by positivity) ?_).1⟩
  filter_upwards [le, eventually_ge_atTop 1] with h le large j
  calc _ ≤ ∑ _ : Fin (N h + 1), B ^ (N h + 1) := Finset.sum_le_sum fun i _ => by
        rw [of_apply]
        split_ifs
        exacts [hB .., le_of_eq_of_le (b := 0) (by simp [house]) (by positivity)]
    _ ≤ (2 * B) ^ (N h + 1) := by
        rw [Fin.sum_const, nsmul_eq_mul, mul_pow]
        gcongr
        exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ Real.exp (2 * B) ^ (N h + 1) := by gcongr; linarith [Real.add_one_le_exp (2 * B)]
    _ ≤ _ := by
        rw [← Real.exp_nat_mul, one_mul, mul_comm, mul_assoc (2 * B), Nat.cast_succ]
        gcongr Real.exp (_ * ?_)
        nlinarith [le_abs_self n]

def lineFamily (n : ℝ) (c : OnePoint (𝓞 F)) (s h : ℝ) : Submodule F (Fin (⌊n * h⌋₊ + 1) → F) := vanishing ⌊n * h⌋₊ c ⌊s * h⌋₊

theorem moderate_lineFamily (n : ℝ) (c : OnePoint (𝓞 F)) (s : ℝ) : Moderate (lineFamily n c s) :=
  moderate_vanishing (n := |n|) ((eventually_ge_atTop 0).mono fun h _ => by
    grw [← Nat.floor_le (a := |n| * h) (by positivity), ← le_abs_self]) c _

end Format

namespace Formats

def lineSub {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {V : FieldDepths P F} (Φ : Formats G V) (n : ℝ)
    (c : OnePoint (𝓞 F)) (s : ℝ) : G.Sub := Φ.sub (fun _ => default) (lineFamily n c s)

theorem subLim_lineSub {ι : Type} {c : Scales ι} {Λ : ι → DepthSpace} {Λ' : DepthSpace} {D : c.DepthLimit Λ Λ'}
    {H : ∀ i, Ground (Λ i)} {G' : Ground Λ'} {P : ∀ i, PrimeDepths (Λ i)} {P' : PrimeDepths Λ'}
    {V : ∀ i, FieldDepths (P i) F} {V' : FieldDepths P' F} (L : c.GroundLimit D H G') (Φ : ∀ i, Formats (H i) (V i))
    (lim : ∀ 𝔭, D.Lim (fun i => c.factor i • V i 𝔭) (V' 𝔭)) (n : ℝ) (z : OnePoint (𝓞 F)) (s : ℝ) :
    L.SubLim (fun i => (Φ i).lineSub (n * c.factor i) z (s * c.factor i)) ((limit L Φ lim).lineSub n z s) :=
  (subLim_rescaled L Φ _ (moderate_lineFamily n z s)).congr <| .of_forall fun i =>
    congrArg (fun f : ℝ → ℝ → ℝ => (Φ i).sub (fun _ => default) fun h => vanishing ⌊f n h⌋₊ z ⌊f s h⌋₊)
      (funext₂ fun a h => (mul_assoc a (c.factor i) h).symm)

end Formats

end FontaineMazurTheory
