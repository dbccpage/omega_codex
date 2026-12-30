import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Prime
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.ClassicalStatements

noncomputable section
namespace ShtukaTheory.Abelian.Reference
open Matrix Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] {g p : ℕ}

namespace Split

section Lift
variable {P : ℤ[X]} {j : ℝ[X]} {Y : Family ℓ g} {D : DeligneModule g p P j} {v : AbsoluteValue Qbar ℝ}
  {e : Qbar →+* ℂ} {x : Fin Y.m → Qbar} {f : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} {σ : GalQ}

theorem isHomAt (h : Y.IsLift D v e x f) (hσ : IsFrob v p σ) : ∃ c, Y.IsHomAt Y x x e c (Y.gal σ x) := by
  obtain ⟨k, fk, kf⟩ := isUnit_iff_exists.1 h.unit
  let π := Y.period (e ∘ x)
  let L := π.conj (toLin' (intMat ℝ (f * D.F * k)))
  have hL (a) : L (π a) = π (intMat ℝ (f * D.F * k) *ᵥ a) := by
    rw [LinearEquiv.conj_apply_apply, π.symm_apply_apply]; rfl
  have key (a) : L (π (intMat ℝ f *ᵥ a)) = π (intMat ℝ f *ᵥ intMat ℝ D.F *ᵥ a) := by
    rw [hL, mulVec_mulVec, mulVec_mulVec, ← intMat_mul, ← intMat_mul, mul_assoc, kf, mul_one]
  have hI (z) : L (Complex.I • z) = Complex.I • L z := by
    obtain ⟨a, rfl⟩ : ∃ a, π (intMat ℝ f *ᵥ a) = z :=
      ⟨intMat ℝ k *ᵥ π.symm z, by rw [mulVec_mulVec, ← intMat_mul, fk]; simp [intMat]⟩
    have c : Commute (intMat ℝ D.F) (aeval (intMat ℝ D.F) j) := by
      simpa using (Commute.all X j).map (aeval (intMat ℝ D.F))
    rw [← h.similar.complex, key, key, ← h.similar.complex, mulVec_mulVec a, c.eq, ← mulVec_mulVec]
  let L' : _ →ₗ[ℂ] _ := ⟨L.toAddHom, fun c z => by
    change L (c • z) = c • L z
    rw [← c.re_add_im]
    simp only [add_smul, mul_smul, Complex.coe_smul, map_add, map_smul, hI]⟩
  refine ⟨_, f * D.F * k, L'.toContinuousLinearMap, le_rfl, hL, ?_⟩
  rw [intMat_mul _ _ k, ← mul_assoc, ← h.frobenius hσ, mul_assoc _ (intMat _ f), ← intMat_mul, fk]
  simp [intMat]

theorem exists_conj (B : Y.Basic) (h : Y.IsLift D v e x f) (hσ : IsFrob v p σ) {R : Type} [CommRing R]
    (φ : ℤ_[ℓ] →+* R) : ∃ u : (Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) R)ˣ, (Y.gal σ x).map φ = u.1 * intMat R D.F * u⁻¹.1 := by
  obtain ⟨u, hu⟩ := ((B.isUnit_betti h.on e).mul (h.unit.map (Int.castRingHom ℤ_[ℓ]).mapMatrix)).map φ.mapMatrix
  have k := h.frobenius hσ
  rw [intMat_mul, mul_assoc, ← mul_assoc (Y.betti x e)] at k
  have c : intMat R D.F = (intMat ℤ_[ℓ] D.F).map φ := by ext; simp
  refine ⟨u, (Units.eq_mul_inv_iff_mul_eq _).2 ?_⟩
  rw [hu, c, RingHom.mapMatrix_apply, ← Matrix.map_mul, ← Matrix.map_mul]
  exact congrArg (Matrix.map · φ) k

theorem charpoly_gal (B : Y.Basic) (h : Y.IsLift D v e x f) (hσ : IsFrob v p σ) :
    (Y.gal σ x).charpoly = D.F.charpoly.map (Int.castRingHom _) := by
  obtain ⟨u, hu⟩ := exists_conj B h hσ (.id _)
  rw [RingHom.coe_id, Matrix.map_id] at hu
  rw [hu, charpoly_mul_comm, u.inv_mul_cancel_left, ← charpoly_map, Int.coe_castRingHom]

theorem slopes (hp : p.Prime) (O : Ordinary p P) (D : DeligneModule g p P j) : Slopes p 1 D.F.charpoly := by
  rintro v rfl a ha
  rw [pow_one]
  refine O.slopes a (v.isPrimeOver hp) ?_
  have m : a ∈ spectrum Qbar ((Algebra.ofId ℤ Qbar).mapMatrix D.F) :=
    mem_spectrum_iff_isRoot_charpoly.2 (by
      change (D.F.map (algebraMap ℤ Qbar)).charpoly.IsRoot a
      rwa [charpoly_map, IsRoot, eval_map_algebraMap])
  have := spectrum.subset_polynomial_aeval _ (P.map (algebraMap ℤ Qbar)) ⟨a, m, rfl⟩
  rw [aeval_map_algebraMap, aeval_algHom_apply, D.root, map_zero, spectrum.mem_iff, sub_zero] at this
  exact not_not.1 fun n => this ((Ne.isUnit (by simpa only [eval_map_algebraMap] using n)).map _)

end Lift

def quad (p : ℕ) (t : ℤ) : ℤ[X] := X ^ 2 - C t * X + C (p : ℤ)

theorem aeval_quad {R : Type} [Ring R] [Algebra ℤ R] (t : ℤ) (z : R) : aeval z (quad p t) = z ^ 2 - t * z + p := by simp [quad]

theorem weil {t : ℝ} (ht : t ^ 2 < 4 * p) {z : ℂ} (h : z ^ 2 - t * z + p = 0) : ‖z‖ ^ 2 = p := by
  have a : z.re * z.re - z.im * z.im - t * z.re + p = 0 := by simpa [sq] using congrArg Complex.re h
  have b : z.re * z.im + z.im * z.re - t * z.im = 0 := by simpa [sq] using congrArg Complex.im h
  have n : z.im ≠ 0 := fun e => by rw [e] at a; nlinarith [sq_nonneg (2 * z.re - t)]
  obtain rfl : t = 2 * z.re := mul_right_cancel₀ n (by linarith)
  rw [Complex.sq_norm, Complex.normSq_apply]; linarith

theorem abs_root {v : AbsoluteValue Qbar ℝ} (hv : IsPrimeOver p v) {t a : Qbar} (ht : v t = 1)
    (h : a ^ 2 - t * a + p = 0) : v a = 1 ∨ v a = (p : ℝ)⁻¹ := by
  refine or_iff_not_imp_left.2 fun n => ?_
  have e : v a * v (t + -a) = (p : ℝ)⁻¹ := by rw [← hv.apply_eq, ← map_mul]; congr 1; linear_combination -h
  have l : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast hv.prime.one_lt)
  rw [hv.ultra.add_eq_max_of_ne (by simp) (by simpa [ht] using Ne.symm n), ht, v.map_neg] at e
  rcases le_total (v a) 1 with k | k
  · rwa [max_eq_left k, mul_one] at e
  · rw [max_eq_right k] at e; nlinarith

theorem ordinary (h5 : 5 ≤ p) : Ordinary p (quad p 2 * quad p 1) where
  monic := by unfold quad; monicity!
  separable := by
    rw [Separable, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
    intro z
    have a : (p : ℂ) ≠ 0 := mod_cast (by omega : p ≠ 0)
    have b : (p : ℂ) ≠ 1 := mod_cast (by omega : p ≠ 1)
    have c : 4 * (p : ℂ) ≠ 1 := mod_cast (by omega : 4 * p ≠ 1)
    simp [quad, map_ofNat]
    grind
  weil z h := by
    have : (5 : ℝ) ≤ p := mod_cast h5
    rw [map_mul, mul_eq_zero, aeval_quad, aeval_quad] at h
    exact h.elim (fun h => weil (t := 2) (by linarith) (mod_cast h)) fun h => weil (t := 1) (by linarith) (mod_cast h)
  slopes {v} a hv h := by
    obtain ⟨w, rfl, rfl⟩ := hv.exists_algebraicPrime
    rw [map_mul, mul_eq_zero, aeval_quad, aeval_quad] at h
    exact h.elim (abs_root hv (AlgebraicPrime.abs_intCast_eq_one hv.prime fun d => by have := Int.le_of_dvd two_pos d; omega))
      (abs_root hv (by simp))

def index (g : ℕ) : Fin 2 × Fin g ≃ HomologyBasisIndex g := Fintype.equivOfCardEq (by simp [two_mul])

section Blocks
variable {R : Type} [CommRing R] (A : Fin g → Matrix (Fin 2) (Fin 2) R)

def blocks : (Fin g → Matrix (Fin 2) (Fin 2) R) →ₐ[R] Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) R :=
  (reindexAlgEquiv R R (index g)).toAlgHom.comp (.mk' (blockDiagonalRingHom _ _ _) blockDiagonal_smul)

theorem blocks_eq : blocks A = (blockDiagonal A).submatrix (index g).symm (index g).symm := rfl

theorem blocks_injective : Function.Injective (blocks (g := g) (R := R)) :=
  (reindex _ _).injective.comp blockDiagonal_injective

theorem transpose_blocks : (blocks A)ᵀ = blocks fun i => (A i)ᵀ := by simp [blocks_eq]

theorem det_blocks : (blocks A).det = ∏ i, (A i).det := by simp [blocks_eq]

theorem trace_blocks : (blocks A).trace = ∑ i, (A i).trace :=
  ((index g).symm.sum_comp fun i => blockDiagonal A i i).trans (trace_blockDiagonal A)

theorem intMat_blocks (A : Fin g → Matrix (Fin 2) (Fin 2) ℤ) : intMat R (blocks A) = blocks fun i => intMat R (A i) := by
  ext; simp [blocks_eq, blockDiagonal_apply]

theorem blocks_mulVec (a : HomologyBasisIndex g → R) (k i) : (blocks A *ᵥ a) (index g (k, i)) = (A i *ᵥ fun l => a (index g (l, i))) k := by
  simp [mulVec, dotProduct, ← (index g).sum_comp, blocks_eq, Fintype.sum_prod_type, blockDiagonal_apply, -Fintype.sum_sum_type]

theorem aeval_blocks (q : R[X]) : aeval (blocks A) q = blocks fun i => aeval (A i) q := by
  rw [aeval_algHom_apply, aeval_pi_apply]

end Blocks

theorem exists_sign {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A ^ 2 + 1 = 0) :
    ∃ s : ℤ, s * s = 1 ∧ ∀ a ≠ 0, 0 < (A *ᵥ a) ⬝ᵥ intMat ℝ !![0, s; -s, 0] *ᵥ a := by
  have a : A 0 0 * A 0 0 + A 0 1 * A 1 0 + 1 = 0 := by simpa [sq, mul_apply] using congrFun₂ h 0 0
  have b : A 1 0 * A 0 0 + A 1 1 * A 1 0 = 0 := by simpa [sq, mul_apply] using congrFun₂ h 1 0
  have n : A 1 0 ≠ 0 := fun e => by rw [e] at a; nlinarith
  have d : A 1 1 = -A 0 0 := mul_right_cancel₀ n (by linarith)
  obtain ⟨s, hs, pos⟩ : ∃ s : ℤ, s * s = 1 ∧ 0 < -s / A 1 0 :=
    n.lt_or_gt.elim (fun h => ⟨1, rfl, div_pos_of_neg_of_neg (by simp) h⟩) fun h => ⟨-1, rfl, by simpa⟩
  refine ⟨s, hs, fun x hx => ?_⟩
  have : 0 < (A 1 0 * x 0 - A 0 0 * x 1) ^ 2 + x 1 ^ 2 := by
    by_cases e : x 1 = 0
    · have : x 0 ≠ 0 := fun z => hx (funext (Fin.forall_fin_two.2 ⟨z, e⟩))
      rw [e, mul_zero, sub_zero]; positivity
    · positivity
  refine (mul_pos pos this).trans_eq ?_
  rw [div_mul_eq_mul_div, div_eq_iff n]
  simp [mulVec, dotProduct, d]
  linear_combination (-s * x 1 ^ 2) * a

def frob (p : ℕ) (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, -p; 1, t]

theorem aeval_frob (t : ℤ) : aeval (frob p t) (quad p t) = 0 := by
  convert (frob p t).aeval_self_charpoly
  simp [charpoly_fin_two, frob, quad]

theorem exists_module {P : ℤ[X]} {j : ℝ[X]} (hj : P.map (Int.castRingHom ℝ) ∣ j ^ 2 + 1) {t : Fin g → ℤ}
    (ht : ∀ i, quad p (t i) ∣ P) : ∃ D : DeligneModule g p P j, D.F = blocks fun i => frob p (t i) := by
  have root (i) : aeval (frob p (t i)) P = 0 := by
    obtain ⟨q, e⟩ := ht i
    rw [e, map_mul, aeval_frob, zero_mul]
  choose s hs pos using fun i => exists_sign (A := aeval (intMat ℝ (frob p (t i))) j) <| by
    obtain ⟨q, e⟩ := hj
    have : aeval (intMat ℝ (frob p (t i))) (P.map (Int.castRingHom ℝ)) = 0 :=
      (aeval_map_algebraMap ℝ _ P).trans
        ((aeval_algHom_apply (Algebra.ofId ℤ ℝ).mapMatrix (frob p (t i)) P).trans (by rw [root, map_zero]))
    simpa [this] using congrArg (aeval (intMat ℝ (frob p (t i)))) e
  refine ⟨⟨_, blocks fun i => !![0, s i; -s i, 0], ?_, ?_, ?_, ?_, fun a ha => ?_⟩, rfl⟩
  · simp only [aeval_blocks, root]; exact map_zero _
  · rw [transpose_blocks, ← map_neg]
    congr 1; ext i k l; fin_cases k <;> fin_cases l <;> simp
  · simp [det_blocks, hs]
  · rw [transpose_blocks, ← map_mul, ← map_mul, ← map_nsmul]
    congr 1; ext i k l
    rw [Pi.smul_apply, Matrix.smul_apply]
    fin_cases k <;> fin_cases l <;> simp [frob, mul_apply] <;> ring
  · rw [intMat_blocks, intMat_blocks, aeval_blocks, dotProduct, ← (index g).sum_comp, Fintype.sum_prod_type_right]
    simp only [blocks_mulVec]
    obtain ⟨⟨k, i⟩, hk⟩ := (index g).surjective.exists.1 (Function.ne_iff.1 ha)
    refine Finset.sum_pos' (fun i _ => ?_) ⟨i, Finset.mem_univ _, pos i _ (Function.ne_iff.2 ⟨k, hk⟩)⟩
    by_cases e : (fun l => a (index g (l, i))) = 0
    · simp only [e, mulVec_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, le_rfl]
    · exact (pos i _ e).le

end Split

open Split in
theorem exists_split (M : Moduli ℓ) (hg : 2 ≤ g) {v : AlgebraicPrime} (hp : v.p.Prime) (h5 : 5 ≤ v.p) (h0 : (M.family g).p₀ ≤ v.p) :
    ∃ y : Fin (M.family g).m → Qbar, (M.family g).IsPointOfBase y ∧ (∀ k, v.abs (y k) ≤ 1) ∧ ∀ σ, v.IsFrob σ → σ ∘ y = y ∧
      (∃ c, ∀ e, (M.family g).IsHomAt (M.family g) y y e c ((M.family g).gal σ y)) ∧
      letI F := ((M.family g).gal σ y).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])
      F.trace ≠ 0 ∧ (∀ a b : ℚ_[ℓ], F * F ≠ a • F + b • 1) ∧
      ∃ P : ℤ[X], ((M.family g).gal σ y).charpoly = P.map (Int.castRingHom _) ∧ Slopes v.p 1 P := by
  have g0 : 0 < g := by omega
  let e : Qbar →+* ℂ := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ)
  let t (i : Fin g) : ℤ := if i.1 = 0 then 2 else 1
  obtain ⟨j, hj, lift⟩ := M.deligne e (v.isPrimeOver hp) (ordinary h5)
  obtain ⟨D, hD⟩ := exists_module (p := v.p) (t := t) hj fun i => by unfold t; split <;> simp
  obtain ⟨y, f, h, -⟩ := lift g g0 h0 D
  refine ⟨y, h.on, h.integral, fun σ hσ => ?_⟩
  obtain ⟨u, hu⟩ := exists_conj (M.basic g0) h hσ.toAbs PadicInt.Coe.ringHom
  rw [hD, intMat_blocks] at hu
  refine ⟨h.fixed hσ.toAbs, (isHomAt h hσ.toAbs).imp fun c k e' => M.rigid e e' g0 g0 h.on h.on k, ?_, fun a b k => ?_,
    _, charpoly_gal (M.basic g0) h hσ.toAbs, slopes hp (ordinary h5) D⟩
  · have : 0 < ∑ i, t i := Finset.sum_pos (fun i _ => by unfold t; omega) ⟨⟨0, g0⟩, Finset.mem_univ _⟩
    rw [coe_eq, hu, trace_units_conj, trace_blocks]
    simpa [trace_fin_two, frob] using (Int.cast_ne_zero (α := ℚ_[ℓ])).2 this.ne'
  · let A (i) := intMat ℚ_[ℓ] (frob v.p (t i))
    have : A * A = a • A + b • 1 := blocks_injective <| by
      rw [coe_eq, hu] at k
      simpa [mul_assoc, mul_add, add_mul, -coe_units_inv] using congrArg (u⁻¹.1 * · * u.1) k
    have eq (i : Fin g) : (t i : ℚ_[ℓ]) = a := by simpa [A, frob, mul_apply] using congrFun₃ this i 1 0
    simpa [t] using (eq ⟨0, g0⟩).trans (eq ⟨1, hg⟩).symm

end ShtukaTheory.Abelian.Reference
