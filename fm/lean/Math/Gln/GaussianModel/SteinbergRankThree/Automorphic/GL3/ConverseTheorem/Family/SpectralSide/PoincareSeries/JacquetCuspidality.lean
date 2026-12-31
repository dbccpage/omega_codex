import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.PoincareSeries.LeadingPositions
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar

noncomputable section
namespace AutomorphicGLn.Family.Spectral.Poincare
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n p₀ p₁ : ℕ} {ψ : AddChar (Adele k) Circle}
  {q r : ℕ} {v : Place k}

omit [IsImaginaryQuadratic k] in
def singleHom (v : Place k) : v.adicCompletion k →+ Adele k :=
  .mk' (singleAt v) fun a b => adele_ext (by simp) fun w => by
    rcases eq_or_ne w v with rfl | h <;> simp [*]

omit [IsImaginaryQuadratic k] in
theorem mul_singleHom (x : Adele k) (a) : x * singleHom v a = singleHom v (x.2 v * a) :=
  adele_ext (by simp [singleHom]) fun w => by rcases eq_or_ne w v with rfl | h <;> simp [singleHom, *]

omit [IsImaginaryQuadratic k] in
theorem isMul_singleHom {a} (h : Valued.v a ≤ Valued.v ((q : Adele k).2 v)) : IsMul q (singleHom v a) := fun w => by
  rcases eq_or_ne w v with rfl | ne
  · simpa [singleHom] using h
  · simp [singleHom, ne]

omit [IsImaginaryQuadratic k] in
theorem mul_map_singleHom (g h : G k n) (Y : Matrix (Fin n) (Fin n) (v.adicCompletion k)) :
    g.1 * Y.map (singleHom v) * h.1 = ((locPart v g).1 * Y * (locPart v h).1).map (singleHom v) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, mul_singleHom, ← map_sum, mul_comm (singleHom v _), locPart_apply]
  simp only [mul_comm]

omit [IsImaginaryQuadratic k] in
theorem exists_mem_Rad {M : Matrix (Fin n) (Fin n) (Adele k)} (h : ∀ i j : Fin n, ¬(i < r ∧ r ≤ j) → M i j = 0) :
    ∃ u ∈ Rad k n r, u.1 = 1 + M := by
  have sq : M * M = 0 := Matrix.ext fun i j => show ∑ l, M i l * M l j = 0 from Finset.sum_eq_zero fun l _ => by
    by_cases hl : l < r
    · simp only [h i l (by omega), zero_mul]
    · simp only [h l j (by omega), mul_zero]
  refine ⟨⟨1 + M, 1 - M, by simp [mul_sub, add_mul, sq], by simp [sub_mul, mul_add, sq]⟩, fun i j hij => ?_, rfl⟩
  simp [h i j hij]

omit [IsImaginaryQuadratic k] in
theorem affine_eq (hn : 0 < n) {κ : G k (n + 1)} {X : Matrix _ _ (v.adicCompletion k)} (h : κ.1 = 1 + X.map (singleHom v)) :
    affine ψ p₀ κ = ψ (singleHom v (trace ((p₀ : Adele k).2 v)⁻¹ X)) := by
  have off (i j) (ne : i ≠ j) : κ i j = singleHom v (X i j) := by simp [h, ne]
  have s₁ (i : Fin n) : ({j | i.castSucc.1 + 1 = j.1} : Finset (Fin (n + 1))) = {i.succ} := by
    ext j; simp [Fin.ext_iff, eq_comm]
  have s₂ : ({j | (Fin.last n).1 + 1 = j.1} : Finset (Fin (n + 1))) = ∅ := by
    ext j; simpa using j.2.ne'
  have s₃ : ({i | i.1 + 1 = n + 1} : Finset (Fin (n + 1))) = {Fin.last n} := by ext j; simp [Fin.ext_iff]
  have s₄ : ({j | j.1 = 0} : Finset (Fin (n + 1))) = {0} := by ext j; simp
  have inv : (principal k (p₀ : k)⁻¹).2 v = ((p₀ : Adele k).2 v)⁻¹ := by simp [principal_snd]
  rw [affine, generic, Fin.sum_univ_castSucc]
  simp only [s₁, s₂, s₃, s₄, Finset.sum_singleton, Finset.sum_empty, add_zero]
  rw [trace, map_add, map_sum (singleHom v), AddChar.map_add_eq_mul, Circle.coe_mul, off _ 0 (by simp [hn.ne']), mul_singleHom, inv]
  simp only [off _ _ Fin.castSucc_lt_succ.ne]

theorem exists_conj_mem_iwahori (hψ : IsChar p₀ ψ) (h₀ : Splits k p₀) (hq : ¬p₀ ∣ q) (h0 : 0 < r) (hr : r < n) (g : G k n) :
    ∃ u ∈ Rad k n r, g * u * g⁻¹ ∈ iwahori k n p₀ q ∧ affine ψ p₀ (g * u * g⁻¹) ≠ 1 := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨v, hv, split⟩ := h₀
  have vp : Valued.v ((p₀ : Adele k).2 v) = WithZero.exp (-1 : ℤ) :=
    hv ▸ val_below_of_unramified (not_dvd_discr_of_split split)
  have vq : Valued.v ((q : Adele k).2 v) = 1 := val_natCast_eq_one_iff.2 (hv ▸ hq)
  have hp (x : v.adicCompletion k) : Valued.v x < 1 ↔ Valued.v x ≤ Valued.v ((p₀ : Adele k).2 v) := by
    rw [vp, ← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]; simp
  obtain ⟨b, hb, ne⟩ : ∃ b, Valued.v b ≤ 1 ∧ ψ (singleHom v b) ≠ 1 := by
    by_contra! h
    have := (hp 1).2 ((hψ.local 1).2 fun b hb => by rw [one_mul]; exact h b hb)
    simp at this
  obtain ⟨X, rad, le, lt, tr⟩ := exists_conj_radical Valued.v
    (Valued.v.ne_zero_iff.1 (val_natCast_ne_zero hψ.prime.ne_zero v)) hp h0 hr (locPart v g)
  obtain ⟨u, hu, eq⟩ := exists_mem_Rad (r := r) (M := g⁻¹.1 * (b • X).map (singleHom v) * g.1) fun i j h => by
    rw [mul_map_singleHom, Matrix.map_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, map_inv, rad i j h,
      smul_zero, map_zero]
  have eq : (g * u * g⁻¹).1 = 1 + (b • X).map (singleHom v) := by
    simp only [Units.val_mul, eq, mul_add, add_mul, one_mul, mul_one, mul_assoc, Units.mul_inv, Units.mul_inv_cancel_left]
  have mul {m : ℕ} (i j) (h : Valued.v (X i j) ≤ Valued.v ((m : Adele k).2 v)) : IsMul m (((g * u * g⁻¹).1 - 1) i j) := by
    rw [eq, add_sub_cancel_left]
    exact isMul_singleHom ((Valued.v.map_mul b _).trans_le ((mul_le_of_le_one_left' hb).trans h))
  have int (i j) := mul (m := 1) i j (by simpa using le i j)
  refine ⟨u, hu, ⟨⟨?_, fun w => ⟨fun i j => ?_, ?_⟩, int⟩, fun i j h => mul i j ((hp _).1 (lt i j h)),
    fun i j _ => mul i j (vq ▸ le i j)⟩, ?_⟩
  · refine Units.ext (Matrix.ext fun i j => ?_)
    rw [infPart_apply, eq]
    by_cases h : i = j <;> simp [singleHom, h]
  · refine isInt_iff_divides.1 ?_ w
    have one : IsInt ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (Adele k)) i j) := by
      rw [Matrix.one_apply]; split_ifs
      exacts [isInt_one, isInt_zero]
    simpa only [Matrix.sub_apply, sub_add_cancel] using (int i j).isInt.add one
  · rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj, det_of_mem_Uni (Rad_le_Uni hu)]; simp
  · have : trace ((p₀ : Adele k).2 v)⁻¹ (b • X) = (trace ((p₀ : Adele k).2 v)⁻¹ X - 1) * b + b := by
      simp only [trace, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
    rw [affine_eq (by omega) eq, this, map_add, AddChar.map_add_eq_mul,
      show ψ (singleHom v _) = 1 from (hψ.local _).1 ((hp _).1 tr) b hb, one_mul]
    exact mt Circle.coe_eq_one.1 ne

theorem integral_radical_eq_zero (hψ : IsChar p₀ ψ) (h₀ : Splits k p₀) (hq : ¬p₀ ∣ q) {φ : G k n → ℂ} (cont : Continuous φ)
    (aut : ∀ γ ∈ global k n, ∀ g, φ (γ * g) = φ g) (h : ∀ a ∈ iwahori k n p₀ q, right a φ = affine ψ p₀ a • φ)
    (hr : r ∈ Set.Ioo 0 n) (g : G k n) : ∫ u, φ (u * g) ∂quot (global k n ∩ radical k n r) (radical k n r) = 0 := by
  obtain ⟨u, hu, mem, ne⟩ := exists_conj_mem_iwahori hψ h₀ hq hr.1 hr.2 g⁻¹
  have uni := unimodular_radical k n r
  have := uni.toIsClosedSub.isQuot_global.integral_mul_right uni hu (F := fun x => φ (x * g))
    (cont.comp (continuous_id.mul continuous_const)).measurable fun γ hγ x => by simp only [mul_assoc, aut γ hγ.1]
  have e (x) : φ (x * u * g) = affine ψ p₀ (g⁻¹ * u * g⁻¹⁻¹) * φ (x * g) := by
    refine Eq.trans ?_ (congrFun (h _ mem) (x * g))
    simp [right, mul_assoc]
  simp only [e, integral_const_mul] at this
  exact eq_zero_of_mul_eq_self_left ne this

end AutomorphicGLn.Family.Spectral.Poincare
