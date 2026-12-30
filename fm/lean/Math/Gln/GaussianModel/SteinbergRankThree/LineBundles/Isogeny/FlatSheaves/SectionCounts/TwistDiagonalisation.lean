import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SectionCounts.ScalarSections
import Mathlib.LinearAlgebra.Matrix.IsDiag
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Counts
open Matrix Filter Topology
open scoped UpperHalfPlane ComplexOrder ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : ℍ} {f g : Bool} {A : ℕ → Twist ι} {T : Twist ι} {K : ℕ → Matrix ι ι ℂ} {L B : Matrix ι ι ℂ}

theorem conj_mem_entries {z : ℂ} (h : z ∈ entries g) : conj z ∈ entries g := by
  cases g
  · obtain ⟨n, rfl⟩ := Subring.mem_bot.1 h
    simp
  · obtain ⟨n, rfl⟩ := h
    exact ⟨star n, by simp⟩

theorem inv_sub_inv_posSemidef (h : B.PosDef) (k : L.PosSemidef) : (B⁻¹ - (B + L)⁻¹).PosSemidef := by
  have p := h.add_posSemidef k
  have := h.isUnit.invertible
  have := p.isUnit.invertible
  simpa using (PosDef.fromBlocks₂₂ B⁻¹ 1 p).1 ((PosDef.fromBlocks₁₁ 1 _ h.inv).2 (by simpa))

structure IsMove (τ : ℍ) (g : Bool) (K : ℕ → Matrix ι ι ℂ) (L : Matrix ι ι ℂ) : Prop where
  nonneg (b) : (K b).PosSemidef
  mem (b i j) : K b i j ∈ entries g
  tendsto : Tendsto (fun b : ℕ => (b : ℂ)⁻¹ • K b) atTop (𝓝 L)
  posSemidef : L.PosSemidef
  rank : ∃ u v, L = vecMulVec u v
  pencil (b) : ∃ a a' x x', IsScalar τ (K b) a x ∧ IsScalar τ (K b) a' x' ∧ ∀ y, x y ≠ 0 ∨ x' y ≠ 0

theorem isMove {v : ι → ℂ} (h : ∀ i, v i ∈ turns τ) (k : ∀ i, v i ∈ entries g) {d : ℕ → ℕ} {δ : ℝ}
    (t : Tendsto (fun b : ℕ => (d b / b : ℝ)) atTop (𝓝 δ)) : IsMove τ g (fun b => (d b : ℂ) • form v) ((δ : ℂ) • form v) where
  nonneg b := (posSemidef_vecMulVec_star_self v).smul (by simp)
  mem b i j := mul_mem (natCast_mem _ _) (mul_mem (conj_mem_entries (k i)) (k j))
  tendsto := by simpa [smul_smul, inv_mul_eq_div] using t.ofReal.smul_const (form v)
  posSemidef := (posSemidef_vecMulVec_star_self v).smul (Complex.zero_le_real.2 (ge_of_tendsto' t fun _ => by positivity))
  rank := ⟨(δ : ℂ) • star v, v, (smul_vecMulVec ..).symm⟩
  pencil b := by
    obtain ⟨z, n⟩ := exists_notMem_of_countable (countable_periods τ)
    have p z := isScalar_dot h (Sec.cast (Sec.pow (sigma_sub_mem τ z) (d b)) (mul_one _) rfl)
    refine ⟨_, _, _, _, p 0, p z, fun y => ?_⟩
    by_contra! e
    exact n (by simpa using sub_mem (sigma_eq_zero.1 (eq_zero_of_pow_eq_zero e.1)) (sigma_eq_zero.1 (eq_zero_of_pow_eq_zero e.2)))

theorem Tends.add (h : Tends g A T) (k : IsMove τ (g && f) K L) : Tends g (fun b => A b + Pi.single f (K b)) (T + Pi.single f L) where
  hermitian b e := (h.hermitian b e).add (by by_cases q : e = f <;> simp [q, (k.nonneg b).1])
  mem b e i j := add_mem (h.mem b e i j) (by by_cases q : e = f <;> simp [q, k.mem])
  tendsto e := by
    by_cases q : e = f
    · simpa [q] using (h.tendsto f).add k.tendsto
    · simpa [q] using h.tendsto e
  posDef := h.posDef.add_posSemidef (by cases f <;> simp [k.posSemidef, PosSemidef.zero])
  schur := by
    cases f
    · simpa [Counts.schur] using h.schur.add_posSemidef (inv_sub_inv_posSemidef h.posDef k.posSemidef)
    · simpa [Counts.schur, sub_add_eq_add_sub] using h.schur.add_posSemidef k.posSemidef

def moves (τ : ℍ) (g : Bool) : AddSubmonoid (ℕ → Matrix ι ι ℂ) := .closure {K | ∃ L, IsMove τ g K L}

theorem Tends.descent {P : (ℕ → Twist ι) → Twist ι → Prop} (h : Tends g A T) (m : K ∈ moves τ (g && f))
    (step : ∀ {A T K L}, Tends g A T → IsMove τ (g && f) K L → P (fun b => A b + Pi.single f (K b)) (T + Pi.single f L) → P A T)
    (base : ∀ U, Tends g (fun b => A b + Pi.single f (K b)) U → P (fun b => A b + Pi.single f (K b)) U) : P A T := by
  induction m using AddSubmonoid.closure_induction generalizing A T with
  | mem K m => exact m.elim fun L k => step h k (base _ (h.add k))
  | zero => simpa using base T (by simpa)
  | add K K' _ _ p q => exact p h fun U h => q h (by simpa only [Pi.add_apply, Pi.single_add, add_assoc] using base)

theorem exists_moves {ε : ℂ} (h : ε ∈ turns τ) (k : ε ∈ entries g) (z : ℕ → ι → ι → ℤ)
    (t : ∀ i j, ∃ δ, Tendsto (fun b : ℕ => (z b i j / b : ℝ)) atTop (𝓝 δ)) :
    ∃ K ∈ moves τ g, ∀ b i j, i ≠ j → K b i j = (z b i j).toNat * ε + (z b j i).toNat * conj ε := by
  let v (p : ι × ι) (i : ι) : ℂ := if i = p.1 then 1 else if i = p.2 then ε else 0
  refine ⟨∑ p : ι × ι, fun b => ((z b p.1 p.2).toNat : ℂ) • form (v p), sum_mem fun p _ => ?_, fun b i j n => ?_⟩
  · obtain ⟨δ, t⟩ := t p.1 p.2
    have : (0 : ℂ) ∈ turns τ := by simpa using int_mem_turns 0
    refine AddSubmonoid.subset_closure ⟨_, isMove (fun i => by aesop) (fun i => by aesop) ((t.max (tendsto_const_nhds (x := 0))).congr fun b => ?_)⟩
    rw [← Int.cast_natCast (Int.toNat _), Int.toNat_eq_max, Int.cast_max, ← max_div_div_right b.cast_nonneg]
    simp
  · rw [Finset.sum_apply, Matrix.sum_apply, Fintype.sum_eq_add (i, j) (j, i) (by simp [n])]
    · simp [form, vecMulVec_apply, v, n, n.symm]
    · rintro ⟨p, q⟩ e
      simp only [form, Matrix.smul_apply, vecMulVec_apply, v, Pi.star_apply]
      split_ifs <;> simp_all

theorem Tends.entry (h : Tends g A T) (f i j) : Tendsto (fun b : ℕ => A b f i j / b) atTop (𝓝 (T f i j)) := by
  simpa [inv_mul_eq_div] using ((h.tendsto f).apply_nhds i).apply_nhds j

theorem toNat_cast (n : ℤ) : (n.toNat : ℂ) = n + (-n).toNat := by norm_cast; omega

theorem Tends.exists_diag (h : Tends false A T) (τ : ℍ) (f : Bool) : ∃ K ∈ moves τ false, ∀ b, (A b f + K b).IsDiag := by
  choose z e using fun b i j => Subring.mem_bot.1 (h.mem b f i j)
  obtain ⟨o, inj⟩ := exists_injective_nat ι
  let w b i j := if o i < o j then z b i j else 0
  have t i j : ∃ δ, Tendsto (fun b : ℕ => (w b i j / b : ℝ)) atTop (𝓝 δ) := by
    by_cases l : o i < o j
    · exact ⟨(T f i j).re, by simpa [w, l, ← e, Function.comp_def] using (Complex.continuous_re.tendsto _).comp (h.entry f i j)⟩
    · exact ⟨0, by simp [w, l]⟩
  obtain ⟨K, m, p⟩ := exists_moves (τ := τ) (g := false) (int_mem_turns (-1)) (intCast_mem _ _) w t
  obtain ⟨K', m', q⟩ := exists_moves (τ := τ) (g := false) (one_mem _) (one_mem _) (-w) fun i j =>
    (t i j).elim fun δ t => ⟨-δ, by simpa [neg_div] using t.neg⟩
  refine ⟨K + K', add_mem m m', fun b i j n => ?_⟩
  have s : z b j i = z b i j := by simpa [← e] using (h.hermitian b f).apply i j
  have k : z b i j = w b i j + w b j i := by have := inj.ne n; grind
  simp [p b i j n, q b i j n, ← e, k, toNat_cast (w b _ _)]
  ring

theorem Tends.exists_real (h : Tends true A T) (e : τ = .I) : ∃ K ∈ moves τ true, ∀ b i j, A b true i j + K b i j ∈ entries false := by
  have mem {K : ℕ → Matrix ι ι ℂ} (m : K ∈ moves τ true) b i : K b i i ∈ entries false := by
    induction m using AddSubmonoid.closure_induction with
    | mem K m =>
      obtain ⟨_, _, _, _, s, -⟩ := m.choose_spec.pencil b
      exact (s.int i).elim fun d e => e ▸ intCast_mem _ d
    | zero => exact zero_mem _
    | add _ _ _ _ p q => exact add_mem p q
  choose z k using fun b i j => RingHom.mem_range.1 (h.mem b true i j)
  obtain ⟨K, m, p⟩ := exists_moves (g := true) (I_mem_turns e) ⟨⟨0, 1⟩, by simp [GaussianInt.toComplex_def]⟩ (fun b i j => (z b j i).im) fun i j =>
    ⟨(T true j i).im, by simpa [← k, Function.comp_def] using (Complex.continuous_im.tendsto _).comp (h.entry true j i)⟩
  refine ⟨K, m, fun b i j => ?_⟩
  have s : star (z b i j) = z b j i := GaussianInt.toComplex_injective (by simpa [← k] using (h.hermitian b true).apply j i)
  replace s : -(z b i j).im = (z b j i).im := congrArg Zsqrtd.im s
  obtain rfl | n := eq_or_ne i j
  · exact add_mem (by simp [← k, GaussianInt.toComplex_def, show (z b i i).im = 0 by omega]) (mem m b i)
  · refine Subring.mem_bot.2 ⟨(z b i j).re, ?_⟩
    rw [p b i j n, ← k, GaussianInt.toComplex_def, ← s, toNat_cast (z b i j).im, Complex.conj_I]
    ring
