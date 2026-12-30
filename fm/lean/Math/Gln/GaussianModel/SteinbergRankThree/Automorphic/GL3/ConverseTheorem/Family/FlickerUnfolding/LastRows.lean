import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FlickerUnfolding.Defs

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory
open scoped ENNReal NNReal

variable {k : Type} [Field k] [NumberField k] {n p₀ : ℕ} {ψ : AddChar (Adele k) Circle}
open Matrix

theorem FlickerUnfolding.lastBasis_vecMul {R : Type} [Semiring R] (A : Matrix (Fin n) (Fin n) R) {i : Fin n} (hi : i.1 + 1 = n) :
    lastBasis ᵥ* A = A i := by
  have : (lastBasis : Fin n → R) = Pi.single i 1 := funext fun j => by
    simp only [lastBasis, Pi.single_apply]
    exact if_congr (by omega) rfl rfl
  rw [this, single_one_vecMul]
  rfl

theorem FlickerUnfolding.exists_lastBasis_vecMul {K : Type} [Field K] {v : Fin n → K} (hv : v ≠ 0) :
    ∃ γ : GL (Fin n) K, lastBasis ᵥ* γ.1 = v := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  obtain ⟨i, hi⟩ : ∃ i : Fin n, i.1 + 1 = n := ⟨⟨n - 1, by have := j.2; omega⟩, by have := j.2; simp; omega⟩
  have det : ((1 : Matrix (Fin n) (Fin n) K).updateRow j v).det = v j := by
    rw [← cramer_transpose_apply]; simp
  refine ⟨.mkOfDetNeZero (((1 : Matrix (Fin n) (Fin n) K).updateRow j v).submatrix (Equiv.swap i j) id) ?_, ?_⟩
  · rw [det_permute, det]
    exact mul_ne_zero ((Units.isUnit _).map (Int.castRingHom K)).ne_zero hj
  · rw [lastBasis_vecMul _ hi]
    ext l
    simp

theorem HasRow.mul {a : G k n} {v : Fin n → k} (h : HasRow a v) (γ : GL (Fin n) k) : HasRow (a * ofGlobal γ) (v ᵥ* γ.1) :=
  fun i j hi => by simp [mul_apply, h i _ hi, vecMul, dotProduct]

theorem hasRow_lastBasis_iff {a : G k n} : HasRow a lastBasis ↔ a ∈ MirabolicSubgroup₄ k n := forall₃_congr fun i j hi => by
  simp [lastBasis, one_apply, apply_ite (principal k), show j.1 + 1 = n ↔ i = j by omega]

theorem hasRow_mirabolic_mul_iff {u a : G k n} {v : Fin n → k} (h : u ∈ MirabolicSubgroup₄ k n) : HasRow (u * a) v ↔ HasRow a v :=
  forall₃_congr fun i j hi => by rw [mul_apply_of_mem_Mir h a hi]

theorem hasRow_out {H : Subgroup (G k n)} (a : ↥(global k n ⊓ H)) {v : Fin n → k} :
    HasRow (⟦a⟧ : Cosets H).out.1 v ↔ HasRow a.1 v := by
  rw [← hasRow_mirabolic_mul_iff (Uni_le_Mir (cosets_eq.1 (⟦a⟧ : Cosets H).out_eq)), inv_mul_cancel_right]

theorem HasRow.mul_inv_mem {a b : G k n} {v : Fin n → k} (ha : HasRow a v) (hb : HasRow b v) : a * b⁻¹ ∈ MirabolicSubgroup₄ k n :=
  fun i j hi => by simp only [← mul_inv_cancel b, Units.val_mul, mul_apply, ha i _ hi, hb i _ hi]

theorem exists_hasRow {v : Fin n → k} (hv : v ≠ 0) : ∃ γ ∈ global k n, HasRow γ v := by
  obtain ⟨γ, rfl⟩ := FlickerUnfolding.exists_lastBasis_vecMul hv
  exact ⟨_, ofGlobal_mem γ, by simpa using (hasRow_lastBasis_iff.2 (one_mem _)).mul γ⟩

theorem rowSum_zero (hn : 0 < n) (F : G k n → ℂ) (g : G k n) : rowSum F 0 g = 0 := by
  have (a : G k n) : ¬HasRow a 0 := fun h => (isUnits_det_units a).ne_zero
    (det_eq_zero_of_row_eq_zero ⟨n - 1, by omega⟩ fun j => (h _ j (by simp; omega)).trans (map_zero _))
  have : IsEmpty {c : Cosets (⊤ : Subgroup (G k n)) // HasRow c.out.1 0} := ⟨fun c => this _ c.2⟩
  simp [rowSum]

theorem rowSum_eq {F : G k n → ℂ} (hF : IsPeriodic F) {γ : G k n} (hγ : γ ∈ global k n) {v : Fin n → k} (hv : HasRow γ v)
    (g : G k n) : rowSum F v g = orbitSum (MirabolicSubgroup₄ k n) F (γ * g) := by
  rw [orbitSum_eq_tsum hF (fun c : {c : Cosets (⊤ : Subgroup (G k n)) // HasRow c.out.1 v} => c.1.out.1 * γ⁻¹)
    (fun c => ⟨(global k n).mul_mem c.1.out.2.1 (inv_mem hγ), c.2.mul_inv_mem hv⟩)]
  · simp [rowSum, mul_assoc]
  · exact fun c c' h => Subtype.ext (by rw [← c.1.out_eq, ← c'.1.out_eq, cosets_eq]; simpa [mul_assoc] using h)
  · intro a ha _
    let b : ↥(global k n ⊓ ⊤) := ⟨a * γ, mul_mem ha.1 hγ, trivial⟩
    exact ⟨⟨⟦b⟧, (hasRow_out b).2 ((hasRow_mirabolic_mul_iff ha.2).2 hv)⟩, by
      simpa [b, mul_assoc] using cosets_eq.1 (⟦b⟧ : Cosets ⊤).out_eq⟩

theorem rowSum_mul {F : G k n → ℂ} (hF : IsPeriodic F) (γ : GL (Fin n) k) (v : Fin n → k) (g : G k n) :
    rowSum F v (Matrix.GeneralLinearGroup.map (principal k) γ * g) = rowSum F (Matrix.vecMul v γ.1) g := by
  change rowSum F v (ofGlobal γ * g) = _
  obtain rfl | hn := n.eq_zero_or_pos
  · congr 1 <;> exact Subsingleton.elim ..
  obtain rfl | hv := eq_or_ne v 0
  · simp [rowSum_zero hn]
  obtain ⟨a, ha, h⟩ := exists_hasRow hv
  rw [rowSum_eq hF ha h, rowSum_eq hF (mul_mem ha (ofGlobal_mem γ)) (h.mul γ), mul_assoc]

theorem IsPeriodic.cut_rows {F : G k n → ℂ} (hF : IsPeriodic F) (q : ℕ) : IsPeriodic (cut q F) := fun u hu g => by
  have : IsRealMod q (u * g) ↔ IsRealMod q g := forall₃_congr fun i j hi => by
    rw [mul_apply_of_mem_Mir (Uni_le_Mir hu.2) g hi]
  classical
  simp [cut, Set.indicator_apply, this, hF u hu g]

end AutomorphicGLn.Family
