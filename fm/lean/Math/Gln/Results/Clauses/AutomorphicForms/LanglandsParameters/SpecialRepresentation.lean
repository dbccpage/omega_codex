import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
import Gln.Reciprocity.LocalLanglands.GodementJacquet.TensorCharacter
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.SemisimpleMatrices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Polynomial
open scoped Classical Kronecker ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Param.Deligne
open WeilDeligneTheory
open ReciprocityAllWeights.FrobeniusSemisimplicity₂ (IsSemisimple)

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem semisimple_diagonal (d : ι → ℂ) : IsSemisimple (diagonal d) := by
  refine ReciprocityAllWeights.FrobeniusSemisimplicity₂.isSemisimple_iff_separable.2 ⟨∏ a ∈ Finset.univ.image d, (X - C (id a)), separable_prod_X_sub_C_iff'.2 fun _ _ _ _ h => h, ?_⟩
  refine (aeval_algHom_apply (diagonalAlgHom ℂ : (ι → ℂ) →ₐ[ℂ] Matrix ι ι ℂ) d _).trans ((congrArg _ (funext fun i => ?_)).trans (map_zero _))
  rw [map_prod, Finset.prod_apply]
  exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (by simp)

theorem semisimple_of {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} {X : Matrix ι κ ℂ} {Y : Matrix κ ι ℂ} (h : IsSemisimple A) (b : Y * X = 1) (c : A * X = X * B) : IsSemisimple B :=
  h.of_injective c fun u v e => by rw [← one_mulVec u, ← one_mulVec v, ← b, ← mulVec_mulVec, ← mulVec_mulVec, e]

theorem swap {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} {X : Matrix ι κ ℂ} {Y : Matrix κ ι ℂ} (a : X * Y = 1) (b : Y * X = 1) (c : A * X = X * B) : B * Y = Y * A := by
  rw [← Matrix.one_mul (B * Y), ← b, Matrix.mul_assoc, ← Matrix.mul_assoc X, ← c, Matrix.mul_assoc, a, Matrix.mul_one]

omit [DecidableEq ι] in
theorem commute_lin {A B : Matrix ι ι ℂ} (c : A * B = B * A) : Commute (A.mulVecLin : Module.End ℂ (ι → ℂ)) B.mulVecLin :=
  (mulVecLin_mul A B).symm.trans ((congrArg _ c).trans (mulVecLin_mul B A))

theorem semisimple_hermitian {A : Matrix ι ι ℂ} (h : A.IsHermitian) : IsSemisimple A := by
  refine semisimple_of (semisimple_diagonal (RCLike.ofReal ∘ h.eigenvalues)) h.eigenvectorUnitary.2.2 ?_
  refine .trans ?_ (congrArg (_ * ·) h.spectral_theorem.symm)
  rw [Unitary.conjStarAlgAut_apply, ← mul_assoc, ← mul_assoc, h.eigenvectorUnitary.2.1, one_mul]

theorem semisimple_normal {A : Matrix ι ι ℂ} (h : A * Aᴴ = Aᴴ * A) : IsSemisimple A := by
  have a := semisimple_hermitian (isHermitian_add_transpose_self A)
  have b : IsSemisimple (A - Aᴴ) := ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsSemisimple.of_smul Complex.I_ne_zero (semisimple_hermitian (by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]))
  have c := Module.End.IsSemisimple.add_of_commute (commute_lin (by simp only [mul_sub, sub_mul, add_mul, mul_add, h]; abel)) a b
  rw [← mulVecLin_add, add_add_sub_cancel, ← two_smul ℂ] at c
  exact ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsSemisimple.of_smul two_ne_zero c

theorem card_eq {X : Matrix ι κ ℂ} {Y : Matrix κ ι ℂ} (a : X * Y = 1) (b : Y * X = 1) : Fintype.card κ = Fintype.card ι := by
  have := trace_mul_comm Y X
  rw [a, b, trace_one, trace_one] at this
  exact_mod_cast this
end

theorem sym_diagonal (j : ℕ) (t u : ℂ) : TotallyRealAndCMFunctoriality.symPowerMatrix j !![t, 0; 0, u] = diagonal fun i : Fin (j + 1) => t ^ (j - i) * u ^ (i : ℕ) := by
  ext i l
  show ((C t + C 0 * X) ^ (j - l) * (C 0 + C u * X) ^ (l : ℕ)).coeff i = _
  rw [C_0, zero_mul, add_zero, zero_add, mul_pow, ← mul_assoc, ← C_pow, ← C_pow, ← C_mul, coeff_C_mul_X_pow, diagonal_apply]
  by_cases e : i = l
  · rw [e, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right e, ite_eq_right (Fin.val_ne_of_ne e)]

theorem torus {r r' : ℕ} {j : Fin r → ℕ} {j' : Fin r' → ℕ} {a : Fin r → ℂ} {a' : Fin r' → ℂ}
    (h : ∀ c : LocalLanglandsTheory.SU2, ∑ i, a i * (TotallyRealAndCMFunctoriality.symPowerMatrix (j i) c.val).trace = ∑ i, a' i * (TotallyRealAndCMFunctoriality.symPowerMatrix (j' i) c.val).trace) (t : ℂˣ) : ∑ i, a i * sg (j i) t = ∑ i, a' i * sg (j' i) t := by
  have e := congrFun (LocalLanglandsTheory.Root.eq_of_axis (f := fun z => ∑ i, a i * ∑ l ∈ Finset.range (j i + 1), Complex.exp z ^ (j i - l) * Complex.exp (-z) ^ l)
    (g := fun z => ∑ i, a' i * ∑ l ∈ Finset.range (j' i + 1), Complex.exp z ^ (j' i - l) * Complex.exp (-z) ^ l) (by fun_prop) (by fun_prop) fun s => by
      obtain ⟨c, hc⟩ := LocalLanglandsTheory.exists_diag (Complex.norm_exp_ofReal_mul_I s)
      simpa only [LocalLanglandsTheory.GlobalCorrespondence₂.tr_sym _ hc, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg] using h c) (Complex.log t)
  simpa only [Complex.exp_neg, Complex.exp_log t.ne_zero, sg, Units.val_inv_eq_inv_val] using e

variable {x : Pt}

abbrev half (w : x.W) : Mat 2 ℂ := !![nrm x.k x.P (1 / 2) w, 0; 0, nrm x.k x.P (-(1 / 2)) w]

theorem half_inertia {w : x.W} (h : (w : CharactersWithLocalConditions.G) ∈ LocalInertiaGroup x.k x.P) : half w = 1 := by
  rw [half, nrm_I weil x _ h, nrm_I weil x _ h, one_fin_two]

variable (x) in
def special : WeilDeligneRep₂ x.k x.P ℂ 2 where
  ρ := ⟨⟨half, half_inertia (one_mem _)⟩, fun a b => by
    have e (z) : nrm x.k x.P z (a * b : x.W) = nrm x.k x.P z a * nrm x.k x.P z b := (weilNormHom weil x z).map_mul a b
    show half (a * b) = half a * half b
    rw [half, e, e, mul_fin_two]
    simp⟩
  N := TotallyRealAndCMFunctoriality.E2
  smooth := ⟨⊥, inferInstance, fun _ a _ => half_inertia a⟩
  nil := ⟨2, by rw [pow_two, TotallyRealAndCMFunctoriality.E2, mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  rel w := by
    have e : nrm x.k x.P (1 / 2) w = (GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P w * nrm x.k x.P (-(1 / 2)) w := by
      rw [← Complex.cpow_intCast, ← mul_one (deg x.k x.P w : ℂ)]
      exact (congrArg (nrm x.k x.P · w) (by norm_num)).trans (congrFun (nrm_add weil x 1 (-(1 / 2))) w)
    show half w * _ = _ • (_ * half w)
    rw [half, e, TotallyRealAndCMFunctoriality.E2, mul_fin_two, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

abbrev sp (x : Pt) (j : ℕ) : WeilDeligneRep₂ x.k x.P ℂ (j + 1) := TotallyRealAndCMFunctoriality.symPowerWeilDeligne (special x) (.inr rfl) j

theorem Z_sp_par (j : ℕ) (t) (w : x.W) : Z x (sp x j).par t w = sg j t := by
  have e : nrm x.k x.P (1 / 2) w * nrm x.k x.P (-(1 / 2)) w = 1 := (congrFun (nrm_add weil x _ _) _).symm.trans (by simp [nrm])
  refine (TotallyRealAndCMFunctoriality.Z_E _ _ rfl j t w).trans ?_
  rw [show (special x).ρ w 0 0 = nrm x.k x.P (1 / 2) w from rfl, e, one_pow, one_mul]

abbrev block {d : ℕ} (τ : x.W →* Mat d ℂ) (j : ℕ) (g : Option x.W) : Matrix (Fin d × Fin (j + 1)) (Fin d × Fin (j + 1)) ℂ :=
  g.elim ((1 : Mat d ℂ) ⊗ₖ TotallyRealAndCMFunctoriality.symPowerDerivation j !![0, 1; 0, 0]) fun w => τ w ⊗ₖ TotallyRealAndCMFunctoriality.symPowerMatrix j (half w)

structure Laws {κ : Type} [Fintype κ] [DecidableEq κ] (K : CharactersWithLocalConditions.Fld) (m : ℕ) (F : Option x.W → Matrix κ κ ℂ) : Prop where
  mul (a b) : F (some (a * b)) = F (some a) * F (some b)
  smooth (w : x.W) : (w : CharactersWithLocalConditions.G) ∈ LocalInertiaGroup x.k x.P → (w : CharactersWithLocalConditions.G) ∈ CharactersWithLocalConditions.Gal K → F (some w) = 1
  nil : F none ^ m = 0
  rel (w : x.W) : F (some w) * F none = (GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P w • (F none * F (some w))

variable {K : CharactersWithLocalConditions.Fld} {m n : ℕ}

theorem Laws.exists {κ : Type} [Fintype κ] [DecidableEq κ] {F : Option x.W → Matrix κ κ ℂ} (h : Laws K m F) (f : FiniteDimensional ℚ K) (e : κ ≃ Fin n) :
    ∃ V : WeilDeligneRep₂ x.k x.P ℂ n, ∀ g : Option x.W, g.elim V.N V.ρ = reindex e e (F g) :=
  let φ := reindexAlgEquiv ℂ ℂ e
  ⟨⟨⟨⟨fun w => φ (F (some w)), (congrArg φ (h.smooth 1 (one_mem _) (one_mem _))).trans (map_one φ)⟩, fun a b => (congrArg φ (h.mul a b)).trans (map_mul φ _ _)⟩,
    φ (F none), ⟨K, f, fun w a b => (congrArg φ (h.smooth w a b)).trans (map_one φ)⟩, IsNilpotent.map ⟨m, h.nil⟩ φ,
    fun w => (map_mul φ _ _).symm.trans ((congrArg φ (h.rel w)).trans ((map_smul φ _ _).trans (congrArg _ (map_mul φ _ _))))⟩, fun g => g.rec rfl fun _ => rfl⟩

theorem laws_block {d j : ℕ} {τ : x.W →* Mat d ℂ} (s : ∀ w : x.W, (w : CharactersWithLocalConditions.G) ∈ LocalInertiaGroup x.k x.P → (w : CharactersWithLocalConditions.G) ∈ CharactersWithLocalConditions.Gal K → τ w = 1) (h : j < m) : Laws K m (block τ j) where
  mul a b := by
    show τ (a * b) ⊗ₖ (sp x j).ρ (a * b) = τ a ⊗ₖ (sp x j).ρ a * τ b ⊗ₖ (sp x j).ρ b
    rw [map_mul, map_mul, mul_kronecker_mul]
  smooth w a b := by
    show τ w ⊗ₖ TotallyRealAndCMFunctoriality.symPowerMatrix j (half w) = 1
    rw [s w a b, half_inertia a, TotallyRealAndCMFunctoriality.symPowerMatrix_one, one_kronecker_one]
  nil := by
    have p (l : ℕ) : ((1 : Mat d ℂ) ⊗ₖ TotallyRealAndCMFunctoriality.symPowerDerivation j TotallyRealAndCMFunctoriality.E2) ^ l = (1 : Mat d ℂ) ⊗ₖ (TotallyRealAndCMFunctoriality.symPowerDerivation j TotallyRealAndCMFunctoriality.E2 ^ l) := by
      induction l with
      | zero => rw [pow_zero, pow_zero, one_kronecker_one]
      | succ l ih => rw [pow_succ, pow_succ, ih, ← mul_kronecker_mul, mul_one]
    refine (p m).trans ?_
    rw [pow_eq_zero_of_le h (TotallyRealAndCMFunctoriality.symPowerDerivation_pow_succ_eq_zero j), kronecker_zero]
  rel w := by
    show τ w ⊗ₖ (sp x j).ρ w * (1 : Mat d ℂ) ⊗ₖ (sp x j).N = _ • ((1 : Mat d ℂ) ⊗ₖ (sp x j).N * τ w ⊗ₖ (sp x j).ρ w)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, (sp x j).rel, kronecker_smul, mul_one, one_mul]

variable {r : ℕ}

section
variable {κ : Fin r → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {F : ∀ i, Option x.W → Matrix (κ i) (κ i) ℂ}

theorem laws_blocks (h : ∀ i, Laws K m (F i)) : Laws K m fun g => blockDiagonal' fun i => F i g where
  mul a b := by rw [← blockDiagonal'_mul]; exact congrArg _ (funext fun i => (h i).mul a b)
  smooth w a b := by rw [← blockDiagonal'_one]; exact congrArg _ (funext fun i => (h i).smooth w a b)
  nil := by rw [← blockDiagonal'_pow, ← blockDiagonal'_zero]; exact congrArg _ (funext fun i => (h i).nil)
  rel w := by rw [← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_smul]; exact congrArg _ (funext fun i => (h i).rel w)

def ParameterDirectSumAdditive : Prop := ∀ (x : Pt) (m : ℕ) (d : Fin m → ℕ) (U : WeilDeligneRep₂ x.k x.P ℂ (∑ i, d i)) (V : ∀ i, WeilDeligneRep₂ x.k x.P ℂ (d i)) (j : ∀ i, Matrix (Fin (∑ i, d i)) (Fin (d i)) ℂ),
  ⨆ i, LinearMap.range (j i).mulVecLin = ⊤ → (∀ i, U.N * j i = j i * (V i).N) → (∀ i w, U.ρ w * j i = j i * (V i).ρ w) → U.par = ∑ i, (V i).par

theorem par_blocks (S : ParameterDirectSumAdditive) {d : Fin r → ℕ} (e : ∀ i, κ i ≃ Fin (d i)) {V : WeilDeligneRep₂ x.k x.P ℂ n} {U : ∀ i, WeilDeligneRep₂ x.k x.P ℂ (d i)}
    (u : ∀ i (g : Option x.W), g.elim (U i).N (U i).ρ = reindex (e i) (e i) (F i g)) {X : Matrix (Fin n) (Σ i, κ i) ℂ} {Y : Matrix (Σ i, κ i) (Fin n) ℂ}
    (a : X * Y = 1) (b : Y * X = 1) (c : ∀ g : Option x.W, g.elim V.N V.ρ * X = X * blockDiagonal' fun i => F i g) : V.par = ∑ i, (U i).par := by
  obtain rfl : ∑ i, d i = n := by
    have := card_eq a b
    rw [Fintype.card_sigma, Fintype.card_fin] at this
    exact (Finset.sum_congr rfl fun i _ => ((Fintype.card_congr (e i)).trans (Fintype.card_fin _)).symm).trans this
  let J (i) : Matrix (Fin (∑ i, d i)) (Fin (d i)) ℂ := of fun s t => X s ⟨i, (e i).symm t⟩
  have h (i) (g : Option x.W) : g.elim V.N V.ρ * J i = J i * g.elim (U i).N (U i).ρ := by
    ext s t
    refine (congrFun (congrFun (c g) s) ⟨i, (e i).symm t⟩).trans ?_
    rw [u, mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i (fun l _ ne => Finset.sum_eq_zero fun y _ => by rw [blockDiagonal'_apply_ne _ _ _ ne, mul_zero]) (by simp),
      ← (e i).symm.sum_comp]
    exact Finset.sum_congr rfl fun y _ => by rw [blockDiagonal'_apply_eq]; rfl
  refine S x r d V U J (eq_top_iff.2 fun v _ => ?_) (fun i => h i none) fun i w => h i (some w)
  have : v = ∑ i, J i *ᵥ fun t => (Y *ᵥ v) ⟨i, (e i).symm t⟩ := by
    conv_lhs => rw [← one_mulVec v, ← a, ← mulVec_mulVec]
    funext s
    rw [Finset.sum_apply]
    exact (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun i _ => ((e i).symm.sum_comp _).symm)
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨_, rfl⟩
end

variable {j d : Fin r → ℕ} {τ : ∀ i, x.W →* Mat (d i) ℂ}

theorem exists_model (s : ∀ i, Smooth (τ i)) (e : (Σ i, Fin (d i) × Fin (j i + 1)) ≃ Fin n) :
    ∃ V : WeilDeligneRep₂ x.k x.P ℂ n, ∀ g : Option x.W, g.elim V.N V.ρ = reindex e e (blockDiagonal' fun i => block (τ i) (j i) g) := by
  choose N f h using s
  obtain ⟨K, a, -, c⟩ := exists_big N f
  exact (laws_blocks fun i => laws_block (fun w p q => h i w p (c i q)) (Nat.lt_succ_of_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))).exists a e

variable {V : WeilDeligneRep₂ x.k x.P ℂ n} {X : Matrix (Fin n) (Σ i, Fin (d i) × Fin (j i + 1)) ℂ} {Y : Matrix (Σ i, Fin (d i) × Fin (j i + 1)) (Fin n) ℂ}
  (a : X * Y = 1) (b : Y * X = 1) (c : ∀ g : Option x.W, g.elim V.N V.ρ * X = X * blockDiagonal' fun i => block (τ i) (j i) g)
include a b c

theorem Z_model (S : ParameterDirectSumAdditive) (T : WeilDeligneTheory.T.ClebschGordanParameter) (t) (w : x.W) : Z x V.par t w = ∑ i, (τ i w).trace * sg (j i) t := by
  obtain ⟨K, f, s⟩ := V.smooth
  have s' (i) (w : x.W) (p : (w : CharactersWithLocalConditions.G) ∈ LocalInertiaGroup x.k x.P) (q : (w : CharactersWithLocalConditions.G) ∈ CharactersWithLocalConditions.Gal K) : τ i w = 1 := by
    have e : (blockDiagonal' fun i => τ i w ⊗ₖ TotallyRealAndCMFunctoriality.symPowerMatrix (j i) (half w)) = blockDiagonal' 1 := by
      have : V.ρ w * X = X * _ := c (some w)
      rw [s w p q, Matrix.one_mul] at this
      have := congrArg (Y * ·) this
      beta_reduce at this
      rw [← Matrix.mul_assoc, b, Matrix.one_mul] at this
      exact this.symm.trans blockDiagonal'_one.symm
    ext y z
    simpa [half_inertia p, TotallyRealAndCMFunctoriality.symPowerMatrix_one, one_apply] using congrFun (congrFun (congrFun (blockDiagonal'_injective e) i) (y, 0)) (z, 0)
  choose U u using fun i => (laws_block (s' i) (j i).lt_succ_self).exists f finProdFinEquiv
  rw [par_blocks S _ u a b c, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  let R : WeilDeligneRep₂ x.k x.P ℂ (d i) := ⟨τ i, 0, ⟨K, f, s' i⟩, IsNilpotent.zero, fun _ => by simp⟩
  rw [T x _ _ R (sp x (j i)) (U i) (fun w => u i (some w)) ((u i none).trans (congrArg _ ((zero_add _).symm.trans (congrArg (· + _) (zero_kronecker _).symm)))),
    z_tenP weil, TotallyRealAndCMFunctoriality.Z_N0 R rfl, Z_sp_par]

theorem frobeniusSemisimple_of_blockDiagonal (h : ∀ w, IsSemisimple (blockDiagonal' fun i => τ i w ⊗ₖ TotallyRealAndCMFunctoriality.symPowerMatrix (j i) 1)) : V.IsFrobeniusSemisimple := fun w _ => by
  refine semisimple_of ?_ a (swap a b (c (some w)))
  let D := blockDiagonal' fun i => (1 : Mat (d i) ℂ) ⊗ₖ TotallyRealAndCMFunctoriality.symPowerMatrix (j i) (half w)
  have s : IsSemisimple D := by
    simp only [D, sym_diagonal, ← diagonal_one, diagonal_kronecker_diagonal, blockDiagonal'_diagonal]
    exact semisimple_diagonal _
  have e : (blockDiagonal' fun i => τ i w ⊗ₖ TotallyRealAndCMFunctoriality.symPowerMatrix (j i) 1) * D = blockDiagonal' fun i => block (τ i) (j i) (some w) := by
    rw [← blockDiagonal'_mul]
    exact congrArg _ (funext fun i => by rw [← mul_kronecker_mul, TotallyRealAndCMFunctoriality.symPowerMatrix_one, mul_one, one_mul]; rfl)
  have e' : (D * blockDiagonal' fun i => τ i w ⊗ₖ TotallyRealAndCMFunctoriality.symPowerMatrix (j i) 1) = blockDiagonal' fun i => block (τ i) (j i) (some w) := by
    rw [← blockDiagonal'_mul]
    exact congrArg _ (funext fun i => by rw [← mul_kronecker_mul, TotallyRealAndCMFunctoriality.symPowerMatrix_one, mul_one, one_mul]; rfl)
  rw [← e, IsSemisimple, mulVecLin_mul]
  exact Module.End.IsSemisimple.mul_of_commute (commute_lin (e.trans e'.symm)) (h w) s

end MainClauses.ArithmeticGeometry.Param.Deligne
