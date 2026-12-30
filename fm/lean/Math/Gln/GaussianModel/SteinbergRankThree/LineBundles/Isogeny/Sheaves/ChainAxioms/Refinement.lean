import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.ChainAxioms.JointLaw
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.ChainAxioms.PieceWindows
namespace SteinbergRankThree.Isogeny.Sheaf.Chain
open GaussianFoundations Lin.Sub Finset
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {ν ι : Type} [Fintype ν] [Fintype ι] {τ : Bool → ℍ} {V : ι → Twist τ ν} (C : Chain K V)

theorem exists_cut {m : ℕ} (p : 0 < m) (S : Fin C.n → ℕ → Subsheaf K ν ι) (o : ∀ i, Monotone (S i)) (a : ∀ i k, Algebraic V (S i k))
    (b : ∀ i, S i 0 = C.bot i) (t : ∀ i, S i m = C.top i) : ∃ C' : Chain K V, C ≤ C' ∧ ∀ {G : Type} [AddCommMonoid G]
      (φ : Subsheaf K ν ι → Subsheaf K ν ι → G), ∑ j, φ (C'.bot j) (C'.top j) = ∑ i, ∑ k ∈ Finset.range m, φ (S i k) (S i (k + 1)) := by
  let U (j : ℕ) := if h : j / m < C.n then S ⟨_, h⟩ (j % m) else ⊤
  have u (i : Fin (C.n + 1)) : U (m * i) = C.U i := by
    cases i using Fin.lastCases <;> simp [U, Nat.mul_div_cancel_left _ p, C.last, b, bot]
  have v (i : Fin C.n) {k} (l : k ≤ m) : U (k + m * i) = S i k := by
    rcases l.eq_or_lt with rfl | l
    · rw [t, top, ← u]; simp [mul_add, add_comm]
    · simp [U, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt l, Nat.mod_eq_of_lt l]
  have w (i : Fin C.n) (k : Fin m) : U (finProdFinEquiv (i, k)) = S i k ∧ U (finProdFinEquiv (i, k) + 1) = S i (k + 1) :=
    ⟨v i k.2.le, (congrArg U (add_right_comm ..)).trans (v i k.2)⟩
  refine ⟨⟨C.n * m, fun j => U j, Fin.monotone_iff_le_succ.2 <| finProdFinEquiv.surjective.forall.2 fun (i, k) => ?_, (u 0).trans C.zero,
    by simpa [mul_comm, C.last] using u (.last _), fun j => ?_⟩, ?_, fun φ => ?_⟩
  · exact (w i k).1.trans_le ((o i k.1.le_succ).trans (w i k).2.ge)
  · simp only [U]; split; exacts [a _ _, C.last ▸ C.algebraic _]
  · rintro _ ⟨i, rfl⟩; exact ⟨⟨m * i, by have := i.is_le; dsimp; nlinarith⟩, u i⟩
  · refine (finProdFinEquiv.sum_comp _).symm.trans ((Fintype.sum_prod_type _).trans (sum_congr rfl fun i _ => ?_))
    rw [Finset.sum_range]; exact sum_congr rfl fun k _ => congrArg₂ φ (w i k).1 (w i k).2

theorem exists_refine [Complete K] [Nonempty ι] {Z : Cls ν} (z : Z.Pos) (n : C.spread Z ≠ ⊤) {ε : ℝ} (p : 0 < ε) :
    ∃ C' : Chain K V, C ≤ C' ∧ (C'.spread Z ≠ ⊤ ∧ C'.σ Z ≤ C.σ Z) ∧ C'.σ₀ Z ^ 2 ≤ ε ∧
      ∀ Z' : Cls ν, Z'.Nonneg → C.spread Z' ≠ ⊤ → C'.g.form Z Z' ≤ C.g.form Z Z' + C.σ₀ Z * C.σ₀ Z' := by
  have f {Z} (n : C.spread Z ≠ ⊤) := ENNReal.sum_ne_top.1 n
  obtain ⟨N, h⟩ := (Filter.eventually_all.2 fun i => Windows.eventually_cuts (C.alg_bot i) (C.alg_top i) (C.bot_le_top i) z (f n i (mem_univ i))
    (ε := .ofReal (ε * Fintype.card ι) / C.n) (ENNReal.div_pos (by positivity) (by simp))).exists
  choose S c s using h
  obtain ⟨C', l, e⟩ := C.exists_cut (Nat.succ_pos _) S (c · |>.mono) (fun i k => ((c i).mem k).1) (c · |>.zero) (c · |>.last)
  refine ⟨C', l, spread_ne_top_and_sigma_le_sigma z.nonneg n ((e (energy V · · Z 0)).trans_le (sum_le_sum fun i _ => (c i).energy 0)), ?_, fun Z' z' n' => ?_⟩
  · rw [σ₀_sq, div_le_iff₀ (by positivity)]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((e (Sheaf.spread V · · Z)).trans_le ((sum_le_sum fun i _ => s i).trans ?_))
    simpa using ENNReal.mul_div_le
  refine sub_le_iff_le_add'.1 (le_mul_of_forall (p := C.σ₀ Z') (q := C.σ₀ Z) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (fun t q => ?_) |>.trans_eq (mul_comm ..))
  simp only [form_g, σ₀_sq, size]; rw [e fun A B => (cls V B - cls V A).deg Z * (cls V B - cls V A).deg Z' / (rk B - rk A)]
  simp only [← sub_div, ← mul_div_assoc, ← add_div]; gcongr ?_ / _
  rw [spread, spread, ENNReal.toReal_sum (f n), ENNReal.toReal_sum (f n'), ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i m => (c i).cross z.nonneg z' (f n i m) (f n' i m) q
