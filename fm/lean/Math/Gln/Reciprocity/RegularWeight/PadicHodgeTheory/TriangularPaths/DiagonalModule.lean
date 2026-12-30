import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.SmoothElements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.UnramifiedWeilDeligne
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.Triangularisation
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.IdempotentComponents
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.MonodromyDefs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Defs
import Gln.Reciprocity.RegularWeight.NumberFields.CyclicTowers.ResidueBoundSplitField
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Transfer
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate SemistableCompatibility.ScalarMultipleMonodromyRecursion

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace SemistableCompatibility.DiagonalModuleMonodromy
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m F : ℕ} [NeZero F]

theorem conj_sh {K : Type} [Field K] [CharZero K] (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (J : Matrix (Fin m) (Fin m) ℤ)
    (hr : ∀ i, rkJ J i = μ.r i) (c : K) (hc : c ≠ 0) :
    ∃ u : GL (Fin m) K, (c • μ.J K 1) * u.val = u.val * J.map (Int.castRingHom K) := by
  obtain ⟨g, hg, h1⟩ := TameTaylorWilesSystems.TameRingJordanTypes.conj_jordan_of_rank_pow_eq μ (c • μ.J K 1) fun i => by
    have e : (c • μ.J K 1) ^ i = μ.J K 1 ^ i * Matrix.diagonal (fun _ => c ^ i) := by
      rw [smul_pow]; ext a b; simp [mul_comm]
    rw [e, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (by simp [hc]), μ.J_pow, μ.rank_J]
  obtain ⟨g', hg', h2⟩ := TameTaylorWilesSystems.TameRingJordanTypes.conj_jordan_of_rank_pow_eq μ (J.map (Int.castRingHom K)) fun i => by
    rw [NilpotentIntegralJordanForm.rank_int, hr]
  obtain ⟨g, rfl⟩ := hg
  obtain ⟨g', rfl⟩ := hg'
  refine ⟨g * g'⁻¹, ?_⟩
  have h3 : μ.J K 1 * (g'⁻¹).val = (g'⁻¹).val * J.map (Int.castRingHom K) := by
    rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, h2, Units.inv_mul_cancel_left]
  rw [Units.val_mul, ← mul_assoc, h1, mul_assoc, h3, mul_assoc]

theorem val_pred (ψ : ZMod F) : (ψ = 0 ∧ (ψ - 1).val + 1 = F) ∨ (ψ ≠ 0 ∧ (ψ - 1).val + 1 = ψ.val) := by
  have hF : 0 < F := Nat.pos_of_ne_zero (NeZero.ne F)
  by_cases h : ψ = 0
  · subst h
    have e0 : ((0 : ZMod F) - 1) = ((F - 1 : ℕ) : ZMod F) := by
      rw [Nat.cast_sub hF, ZMod.natCast_self]; simp
    exact Or.inl ⟨rfl, by rw [e0, ZMod.val_natCast_of_lt (by omega)]; omega⟩
  · have h0 : ψ.val ≠ 0 := fun e => h ((ZMod.val_eq_zero ψ).1 e)
    obtain ⟨k, hk⟩ : ∃ k, ψ.val = k + 1 := ⟨ψ.val - 1, by omega⟩
    have : ψ - 1 = (k : ZMod F) := by
      rw [sub_eq_iff_eq_add, ← ZMod.natCast_zmod_val ψ, hk]; push_cast; ring
    exact Or.inr ⟨h, by rw [this, ZMod.val_natCast_of_lt (by have := ZMod.val_lt ψ; omega), hk]⟩

theorem pa_eq_of_eq_one {M : Type} [Ring M] (a : ZMod F → M) (h : ∀ ψ, ψ ≠ 0 → a ψ = 1) : pa a F = a 0 := by
  have hF : 0 < F := Nat.pos_of_ne_zero (NeZero.ne F)
  have k : ∀ t, t < F → pa a t = 1 := fun t => by
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [pa, ih (by omega), h, one_mul]
      intro e
      have := congrArg ZMod.val e
      rw [ZMod.val_natCast_of_lt ht, ZMod.val_zero] at this
      omega
  have e : pa a (F - 1 + 1) = a ((F - 1 + 1 : ℕ) : ZMod F) * pa a (F - 1) := rfl
  rw [k (F - 1) (by omega), Nat.sub_add_cancel hF, ZMod.natCast_self, mul_one] at e
  exact e

variable {L : PadicCoeffField p}
def alH (D : Fin m → OE L) (ψ : ZMod F) (l : Fin m) : OE L := if ψ = 0 then D l else 1
def nuH (L : PadicCoeffField p) (N₀ : Matrix (Fin m) (Fin m) ℤ) (ψ : ZMod F) : Matrix (Fin m) (Fin m) (OE L) :=
  (p : OE L) ^ ψ.val • N₀.map (Int.castRingHom _)

theorem prod_alH (D : Fin m → OE L) (l : Fin m) : ∏ ψ : ZMod F, alH D ψ l = D l := by
  simp [alH]

theorem jL_alH_ne_zero {D : Fin m → OE L} (hD : ∀ l, D l ≠ 0) (ψ : ZMod F) (l : Fin m) : integersToField₃ L (alH D ψ l) ≠ 0 := by
  unfold alH
  split_ifs
  · exact fun h => hD l (jL_injective L (h.trans (map_zero _).symm))
  · simp

def diagonalModuleComponent {D : Fin m → OE L} (hD : ∀ l, D l ≠ 0) (ψ : ZMod F) : GL (Fin m) L :=
  ⟨Matrix.diagonal fun l => integersToField₃ L (alH D ψ l), Matrix.diagonal fun l => (integersToField₃ L (alH D ψ l))⁻¹,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext l; exact mul_inv_cancel₀ (jL_alH_ne_zero hD ψ l),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext l; exact inv_mul_cancel₀ (jL_alH_ne_zero hD ψ l)⟩
def monodromyComponent (L : PadicCoeffField p) (N₀ : Matrix (Fin m) (Fin m) ℤ) (ψ : ZMod F) : Matrix (Fin m) (Fin m) L :=
  (p : L) ^ ψ.val • N₀.map (Int.castRingHom _)

theorem monodromyComponent_zero (N₀ : Matrix (Fin m) (Fin m) ℤ) : monodromyComponent L N₀ (0 : ZMod F) = N₀.map (Int.castRingHom _) := by
  simp [monodromyComponent]

theorem pa_diagonalModuleComponent_eq_diagonal {D : Fin m → OE L} (hD : ∀ l, D l ≠ 0) :
    pa (fun ψ : ZMod F => (diagonalModuleComponent hD ψ).val) F = Matrix.diagonal fun l => integersToField₃ L (D l) := by
  rw [pa_eq_of_eq_one _ fun ψ h => by simp [diagonalModuleComponent, alH, h]]
  simp [diagonalModuleComponent, alH]

theorem relH {D : Fin m → OE L} (hD : ∀ l, D l ≠ 0) (N₀ : Matrix (Fin m) (Fin m) ℤ)
    (st : ∀ i j, N₀ i j ≠ 0 → D j = (p : OE L) ^ F * D i) (ψ : ZMod F) :
    monodromyComponent L N₀ ψ * (diagonalModuleComponent hD ψ).val = (p : L) • ((diagonalModuleComponent hD ψ).val * monodromyComponent L N₀ (ψ - 1)) := by
  ext i j
  simp only [monodromyComponent, diagonalModuleComponent, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    eq_intCast]
  congr 1
  by_cases hN : N₀ i j = 0
  · simp [hN]
  rcases val_pred ψ with ⟨h, e⟩ | ⟨h, e⟩
  · have e2 : (p : L) ^ F = p * p ^ (ψ - 1).val := by rw [← pow_succ', e]
    simp only [alH, if_pos h, st i j hN, map_mul, map_pow, map_natCast, e2]
    rw [h, ZMod.val_zero]; ring
  · simp only [alH, if_neg h, map_one]
    rw [← e]; ring

variable [FiniteDimensional ℚ_[p] L] (ε : ZMod F → AinfWithCoefficients p (OE L))
def ahM {D : Fin m → OE L} (hD : ∀ l, D l ≠ 0) : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE L)) :=
  cs (eB ε (AlgHom.id ℤ_[p] (OE L))) (fun ψ => (diagonalModuleComponent hD ψ).val.map (ιo (AlgHom.id ℤ_[p] (OE L))))
def diagonalModuleMonodromy₂ (N₀ : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE L)) :=
  cs (eB ε (AlgHom.id ℤ_[p] (OE L))) (fun ψ => (monodromyComponent L N₀ ψ).map (ιo (AlgHom.id ℤ_[p] (OE L))))

theorem ahM_eq_sum_diagonal {D : Fin m → OE L} (hD : ∀ l, D l ≠ 0) :
    ahM ε hD = ∑ ψ, rB p _ (ε ψ) • Matrix.diagonal (fun l => aB _ (alH D ψ l)) := by
  unfold ahM cs
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [eB_id_eq_rB]
  congr 1
  simp only [diagonalModuleComponent]
  rw [Matrix.diagonal_map (map_zero _)]
  congr 1; funext l
  exact fieldEmbedding_integer_eq_coeff _ _

theorem diagonalModuleMonodromy_eq_sum (N₀ : Matrix (Fin m) (Fin m) ℤ) : diagonalModuleMonodromy₂ ε N₀ = ∑ ψ, rB p _ (ε ψ) • (nuH L N₀ ψ).map (aB _) := by
  unfold diagonalModuleMonodromy₂ cs
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [eB_id_eq_rB]
  congr 1
  ext i j
  simp [monodromyComponent, nuH]

variable {ε} (hε : Eps L F ε)
include hε
theorem tyN_diagonalModuleMonodromy (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (J : Matrix (Fin m) (Fin m) ℤ) (hr : ∀ i, rkJ J i = μ.r i) :
    TyN J (diagonalModuleMonodromy₂ ε (μ.J ℤ 1)) := by
  have he := completeOrthogonalIdempotents_eB hε (AlgHom.id ℤ_[p] (OE L))
  let ι := ιo (p := p) (AlgHom.id ℤ_[p] (OE L))
  have p0 : (p : L) ≠ 0 := fun h => natCast_prime_ne_zero_in_subfield L (by rw [h]; rfl)
  choose u hu using fun ψ : ZMod F => conj_sh (K := L) μ J hr ((p : L) ^ ψ.val) (pow_ne_zero _ p0)
  refine ⟨⟨cs _ (fun ψ => (u ψ).val.map ι), cs _ (fun ψ => ((u ψ)⁻¹).val.map ι),
    cs_inv he _ _ (fun ψ => by rw [← Matrix.map_mul]; simp),
    cs_inv he _ _ (fun ψ => by rw [← Matrix.map_mul]; simp)⟩, ?_⟩
  change cs _ _ * cs _ _ = cs _ _ * _
  rw [← cs_const he (J.map _), cs_mul he, cs_mul he]
  congr 1; funext ψ
  have hJ : J.map (Int.castRingHom (BmaxPlusWithCoefficients p (OE L))) = (J.map (Int.castRingHom L)).map ι := by ext; simp
  rw [hJ, ← Matrix.map_mul, ← Matrix.map_mul, ← hu ψ, monodromyComponent, TameTaylorWilesSystems.TameRingJordanTypes.Sh.J_map]

theorem isMon_diagonalModuleMonodromy {D : Fin m → OE L} (hD : ∀ l, D l ≠ 0) (N₀ J : Matrix (Fin m) (Fin m) ℤ) (hJ : IsNilpotent J)
    (st : ∀ i j, N₀ i j ≠ 0 → D j = (p : OE L) ^ F * D i) (hty : TyN J (diagonalModuleMonodromy₂ ε N₀))
    {lam : Sg L → Fin m → ℕ} {o : OE L →ₐ[ℤ_[p]] OE L} (δ : Dat lam o) (hA : δ.A0.val = ahM ε hD) :
    IsMon δ (diagonalModuleMonodromy₂ ε N₀) := by
  have he := completeOrthogonalIdempotents_eB hε (AlgHom.id ℤ_[p] (OE L))
  refine ⟨?_, isSmoothMatrix_idempotentSum hε _ _, ?_⟩
  · obtain ⟨u, hu⟩ := hty
    obtain ⟨k, hk⟩ := hJ
    refine ⟨k, ?_⟩
    have e1 : diagonalModuleMonodromy₂ ε N₀ = u.val * J.map (Int.castRingHom _) * (u⁻¹).val := by
      rw [← hu, mul_assoc]; simp
    rw [e1, Units.conj_pow, ← Matrix.map_pow, hk]; simp
  · rw [hA]
    unfold diagonalModuleMonodromy₂ ahM
    rw [frobenius_idempotentSum_eq_shift hε, cs_mul he, cs_mul he, cs_smul]
    congr 1
    funext ψ
    rw [← Matrix.map_mul, ← Matrix.map_mul, relH hD N₀ st ψ, Matrix.map_smul' _ _ _ (map_mul _), map_natCast]
end
end SemistableCompatibility.DiagonalModuleMonodromy
end
section

open Matrix Finset

namespace SemistableCompatibility
namespace ShapePrimeIndependence

def reSh {m : ℕ} (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (σ : Equiv.Perm (Fin m)) : TameTaylorWilesSystems.TameRingJordanTypes.Sh m where
  κ := μ.κ
  ν := μ.ν
  pos := μ.pos
  blk := fun x => μ.blk (σ x)
  lev := fun x => μ.lev (σ x)
  lt := fun x => μ.lt _
  inj := fun x y h h' => σ.injective (μ.inj _ _ h h')
  ex := fun i j hj => by
    obtain ⟨x, h1, h2⟩ := μ.ex i j hj
    exact ⟨σ.symm x, by simpa using h1, by simpa using h2⟩

theorem reSh_r {m : ℕ} (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (σ : Equiv.Perm (Fin m)) (i : ℕ) : (reSh μ σ).r i = μ.r i := by
  unfold TameTaylorWilesSystems.TameRingJordanTypes.Sh.r
  exact Finset.card_equiv σ (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl)

theorem sortSh {m : ℕ} (J : Matrix (Fin m) (Fin m) ℤ) (hJ : IsNilpotent J) :
    ∃ (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (b : μ.κ → ℕ), Function.Injective b ∧ (∀ i, rkJ J i = μ.r i) ∧
      Monotone (fun x => b (μ.blk x)) ∧ ∀ j j', μ.blk j = μ.blk j' → j < j' → μ.lev j < μ.lev j' := by
  obtain ⟨e, he⟩ := hJ
  have hq : (J.map (Int.castRingHom ℚ)) ^ e = 0 := by
    rw [← Matrix.map_pow, he, Matrix.map_zero _ (map_zero _)]
  obtain ⟨μ, hμ⟩ := TameTaylorWilesSystems.TameRingJordanTypes.jordan _ hq
  let b : μ.κ → ℕ := fun k => (Fintype.equivFin μ.κ k).val
  let f : Fin m → Lex (ℕ × ℕ) := fun x => toLex (b (μ.blk x), μ.lev x)
  have hm := Tuple.monotone_sort f
  refine ⟨reSh μ (Tuple.sort f), b, fun x y h => (Fintype.equivFin μ.κ).injective (Fin.ext h),
    fun i => by rw [reSh_r]; exact hμ.rank i, fun x y h => ?_, fun j j' h hj => ?_⟩
  · have := Prod.Lex.toLex_le_toLex.1 (hm h)
    rcases this with h1 | h1
    · exact h1.le
    · exact h1.1.le
  · have := Prod.Lex.toLex_le_toLex.1 (hm hj.le)
    change μ.blk _ = μ.blk _ at h
    rcases this with h1 | h1
    · simp only [h] at h1; exact absurd h1 (lt_irrefl _)
    · refine lt_of_le_of_ne h1.2 fun e => hj.ne ((reSh μ (Tuple.sort f)).inj _ _ h e)

theorem val_prod (l : ℕ) [Fact l.Prime] (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ a, f a ≠ 0) (n : ℕ → ℤ) :
    padicValRat l (∏ a ∈ s, f a ^ n a) = ∑ a ∈ s, n a * padicValRat l (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValRat.mul (zpow_ne_zero _ (hf a))
      (Finset.prod_ne_zero_iff.2 fun b _ => zpow_ne_zero _ (hf b)), ih, padicValRat.zpow]

theorem val_ne {l q : ℕ} [Fact l.Prime] (hq : q.Prime) (h : l ≠ q) : padicValRat l (q : ℚ) = 0 := by
  have := Fact.mk hq
  rw [padicValRat.of_nat, padicValNat_primes h]; rfl

theorem primes (p : ℕ) (hp : p.Prime) : ∃ (u : ℕ) (w : ℕ → ℕ), u.Prime ∧ u ≠ p ∧ (p : ℤ) ∣ (u : ℤ) - 1 ∧
    Function.Injective w ∧ ∀ a, (w a).Prime ∧ w a ≠ p ∧ w a ≠ u := by
  obtain ⟨u, hu, h1, h2⟩ := Nat.exists_prime_gt_modEq_one p hp.ne_zero
  have hs := Nat.nth_strictMono Nat.infinite_setOf_prime
  refine ⟨u, fun a => Nat.nth Nat.Prime (a + u + 1), hu, by omega, ?_, fun a b h => ?_, fun a => ?_⟩
  · simpa using h2.symm.dvd
  · have := hs.injective h; omega
  · have : a + u + 1 ≤ Nat.nth Nat.Prime (a + u + 1) := hs.le_apply
    exact ⟨Nat.prime_nth_prime _, by dsimp only; omega, by dsimp only; omega⟩

theorem indep {p u m : ℕ} {w : ℕ → ℕ} (hp : p.Prime) (hu : u.Prime) (hup : u ≠ p) (hw : Function.Injective w)
    (hw' : ∀ a, (w a).Prime ∧ w a ≠ p ∧ w a ≠ u) (hm : 0 < m) (C : ℚ) (hC : C ≠ 0) (hv : padicValRat u C = 1)
    (e : ℕ →₀ ℤ) (k : ℕ) (j : ℤ) (hk : 0 < k)
    (h : ∏ a ∈ e.support, (C * (w a : ℚ) ^ m) ^ (e a * k) = (p : ℚ) ^ j) : e = 0 := by
  have w0 : ∀ a, (w a : ℚ) ≠ 0 := fun a => by exact_mod_cast (hw' a).1.ne_zero
  have p0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have key : ∀ l, l.Prime → l ≠ p →
      ∑ a ∈ e.support, (e a * k) * (padicValRat l C + m * padicValRat l (w a : ℚ)) = 0 := fun l hl hlp => by
    have := Fact.mk hl
    have := congrArg (padicValRat l) h
    rw [val_prod l _ _ (fun a => mul_ne_zero hC (pow_ne_zero _ (w0 a))), padicValRat.zpow, val_ne hp hlp,
      mul_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [padicValRat.mul hC (pow_ne_zero _ (w0 a)), padicValRat.pow]
  have k1 := key u hu hup
  have := Fact.mk hu
  simp only [hv, fun a => val_ne (l := u) (hw' a).1 (hw' a).2.2.symm, mul_zero, add_zero, mul_one] at k1
  ext a
  by_contra ha
  have k2 := key (w a) (hw' a).1 (hw' a).2.1
  have := Fact.mk (hw' a).1
  simp only [mul_add, Finset.sum_add_distrib] at k2
  rw [← Finset.sum_mul, k1, zero_mul, zero_add, Finset.sum_eq_single a
    (fun b _ hb => by rw [val_ne (hw' b).1 (fun h => hb (hw h).symm)]; simp)
    (fun h => absurd (Finsupp.mem_support_iff.2 ha) h), padicValRat.self (hw' a).1.one_lt] at k2
  simp only [mul_one, mul_eq_zero, Nat.cast_eq_zero] at k2
  rcases k2 with (h1 | h1) | h1
  · exact ha h1
  · omega
  · omega
end ShapePrimeIndependence
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.CyclicConjugationIterate SemistableCompatibility.RootsScalingFieldAdjunction

namespace SemistableCompatibility.FrobeniusEndNormalForm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem p_ne : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem pow_inj : Function.Injective fun j : ℕ => (p : Qp p) ^ j := fun a b h => by
  have hp : ‖(p : Qp p)‖ < 1 := BlockCommutantTriangularisation.norm_p_lt
  have hp0 : 0 < ‖(p : Qp p)‖ := norm_pos_iff.2 p_ne
  have := congrArg norm h
  simp only [norm_pow] at this
  exact (pow_right_strictAnti₀ hp0 hp).injective this

theorem ex_t {ι : Type} [Finite ι] (z : ι → Qp p) : ∃ j : ℕ, ∀ k, (p : Qp p) ^ j ≠ z k := by
  have hf : {j : ℕ | ∃ k, (p : Qp p) ^ j = z k}.Finite := by
    have : {j : ℕ | ∃ k, (p : Qp p) ^ j = z k} = ⋃ k, {j | (p : Qp p) ^ j = z k} := by ext; simp
    rw [this]
    exact Set.finite_iUnion fun k => Set.Subsingleton.finite fun a ha b hb => pow_inj (ha.trans hb.symm)
  obtain ⟨j, hj⟩ := hf.infinite_compl.nonempty
  exact ⟨j, fun k e => hj ⟨k, e⟩⟩

theorem ex_v (hm : 0 < m) (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (c : Qp p) (hc : c ≠ 0) :
    ∃ v : Qp p, v ≠ 0 ∧ v ≠ 1 ∧ c • (μ.J (Qp p) 1) = v ^ m • μ.J (Qp p) 1 := by
  by_cases h2 : 2 ≤ m
  · obtain ⟨v, hv, hv1⟩ := root_ne_one c h2
    refine ⟨v, fun h => hc (by rw [← hv, h, zero_pow (by omega)]), hv1, by rw [hv]⟩
  · have hJ : μ.J (Qp p) 1 = 0 := by
      ext i j
      have : i = j := Fin.ext (by omega)
      subst this
      simp [TameTaylorWilesSystems.TameRingJordanTypes.Sh.J]
    refine ⟨2, two_ne_zero, by norm_num, by rw [hJ, smul_zero, smul_zero]⟩

variable {L : PadicCoeffField p} {F : ℕ} [NeZero F]

def endpointFrobeniusGL (ax : ZMod F → GL (Fin m) L) : GL (Fin m) (Qp p) :=
  ⟨(pa (fun ψ => (ax ψ).val) F).map (algebraMap L (Qp p)), (pb (fun ψ => ((ax ψ)⁻¹).val) F).map (algebraMap L (Qp p)),
    by rw [← Matrix.map_mul, (pa_mul_pb_and_pb_mul_pa_units ax F).1, Matrix.map_one _ (map_zero _) (map_one _)],
    by rw [← Matrix.map_mul, (pa_mul_pb_and_pb_mul_pa_units ax F).2, Matrix.map_one _ (map_zero _) (map_one _)]⟩

theorem exists_endpoint_normal_form (hm : 0 < m) (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (J : Matrix (Fin m) (Fin m) ℤ) (hr : ∀ i, rkJ J i = μ.r i)
    (ax : ZMod F → GL (Fin m) L) (nx : ZMod F → Matrix (Fin m) (Fin m) L)
    (hrx : ∀ ψ, nx ψ * (ax ψ).val = (p : L) • ((ax ψ).val * nx (ψ - 1)))
    (hrank : ∀ χ i, (nx χ ^ i).rank = rkJ J i) (wm : μ.κ → Qp p) (hw : ∀ k, wm k ≠ 0) :
    ∃ (Y : GL (Fin m) (Qp p)) (η : Matrix (Fin m) (Fin m) (Qp p)) (β : μ.κ → Qp p) (t v : Qp p) (y : μ.κ → Qp p),
      (∀ i j, ‖η i j‖ ≤ ‖(p : Qp p)‖) ∧ η * μ.J (Qp p) 1 = μ.J (Qp p) 1 * η ∧
      (pa (fun ψ => (ax ψ).val) F).map (algebraMap L (Qp p)) * Y.val =
        Y.val * (Matrix.diagonal (fun i => β (μ.blk i) * ((p : Qp p) ^ F) ^ μ.lev i) * (1 + η)) ∧
      (nx 0).map (algebraMap L (Qp p)) * Y.val = Y.val * (v ^ m • μ.J (Qp p) 1) ∧ v ≠ 0 ∧ v ≠ 1 ∧ t ≠ 0 ∧
      (∀ k, β k ≠ 0) ∧ (∀ k, y k ^ m = t * β k / wm k) ∧ ∀ k, y k ≠ 0 ∧ y k ≠ 1 := by
  have hN : ∀ i, (((nx 0).map (algebraMap L (Qp p))) ^ i).rank = μ.r i := fun i => by
    rw [← Matrix.map_pow, AutomorphyLifting.MonodromyCompatibility.JordanTypePartSums.rank_map_eq, hrank, hr]
  have hΦ : (nx 0).map (algebraMap L (Qp p)) * (endpointFrobeniusGL ax).val =
      (p : Qp p) ^ F • ((endpointFrobeniusGL ax).val * (nx 0).map (algebraMap L (Qp p))) := by
    have := congrArg (fun M => M.map (algebraMap L (Qp p))) (phi_rel ax nx (p : L) hrx)
    simp only [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul _), map_pow, map_natCast] at this
    exact this
  obtain ⟨Y, β, c, η, hβ, h1, h2, h3, h4⟩ := BlockCommutantTriangularisation.main_step μ F (endpointFrobeniusGL ax) _ hN hΦ
  obtain ⟨v, v0, v1, hv⟩ := ex_v hm μ (c : Qp p) c.ne_zero
  obtain ⟨j, hj⟩ := ex_t (fun k : μ.κ => wm k / β k)
  have t0 : (p : Qp p) ^ j ≠ 0 := pow_ne_zero _ p_ne
  choose y hy using fun k : μ.κ => IsAlgClosed.exists_pow_nat_eq ((p : Qp p) ^ j * β k / wm k) hm
  refine ⟨Y, η, β, (p : Qp p) ^ j, v, y, h1, h2, h3, by rw [h4, ← hv], v0, v1, t0, hβ, hy, fun k => ⟨?_, ?_⟩⟩
  · intro e
    have := hy k
    rw [e, zero_pow hm.ne'] at this
    exact div_ne_zero (mul_ne_zero t0 (hβ k)) (hw k) this.symm
  · intro e
    have := hy k
    rw [e, one_pow, eq_div_iff (hw k)] at this
    exact hj k (by rw [eq_div_iff (hβ k)]; linear_combination -this)
end
end SemistableCompatibility.FrobeniusEndNormalForm
end
section

open scoped Matrix
open PadicHodge SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.CyclicConjugationIterate SemistableCompatibility.RootsScalingFieldAdjunction SemistableCompatibility.ParameterCommutingUnits SemistableCompatibility.ComponentDataExistence SemistableCompatibility.FrobeniusEndNormalForm

namespace SemistableCompatibility.UnitPowerParameters
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def xF (F : ℕ) (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (wv : μ.κ → ℕ) (i : Fin m) : Qp p :=
  (wv (μ.blk i) : Qp p) ^ m * ((p : Qp p) ^ F) ^ μ.lev i
def uF (F : ℕ) (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (wv : μ.κ → ℕ) : Qp p :=
  (∏ i, (wv (μ.blk i) : Qp p)) * (p : Qp p) ^ (F / m * ∑ i, μ.lev i)

theorem nat_mem (L : PadicCoeffField p) (n : ℕ) : (n : Qp p) ∈ L := natCast_mem L n

theorem xF_mem_coeffField (L : PadicCoeffField p) (F : ℕ) (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (wv : μ.κ → ℕ) (i : Fin m) : xF F μ wv i ∈ L :=
  mul_mem (pow_mem (nat_mem L _) _) (pow_mem (pow_mem (nat_mem L _) _) _)
theorem diagonalModuleScalar_mem (L : PadicCoeffField p) (F : ℕ) (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (wv : μ.κ → ℕ) : uF F μ wv ∈ L :=
  mul_mem (prod_mem fun i _ => nat_mem L _) (pow_mem (nat_mem L _) _)

theorem uF_pow_eq_prod_xF (F : ℕ) (hmF : m ∣ F) (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (wv : μ.κ → ℕ) :
    ∏ i, xF (p := p) F μ wv i = uF F μ wv ^ m := by
  obtain ⟨r, rfl⟩ := hmF
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp [uF]
  unfold xF uF
  rw [Finset.prod_mul_distrib, Finset.prod_pow, mul_pow, ← pow_mul]
  congr 1
  rw [Nat.mul_div_cancel_left r h]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  congr 1; ring

variable {L : PadicCoeffField p} [FiniteDimensional ℚ_[p] L] {F : ℕ} [NeZero F]

set_option maxHeartbeats 800000 in
theorem endPar (hm : 0 < m) (hmF : m ∣ F) (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (J : Matrix (Fin m) (Fin m) ℤ) (hr : ∀ i, rkJ J i = μ.r i)
    (wv : μ.κ → ℕ) (hw : ∀ k, wv k ≠ 0) (u₀ : OE L) (hu₀ : ‖(u₀ : Qp p) - 1‖ ≤ ‖(p : Qp p)‖)
    (ax : ZMod F → GL (Fin m) L) (nx : ZMod F → Matrix (Fin m) (Fin m) L)
    (hrx : ∀ ψ, nx ψ * (ax ψ).val = (p : L) • ((ax ψ).val * nx (ψ - 1)))
    (hrank : ∀ χ i, (nx χ ^ i).rank = rkJ J i) :
    ∃ (E₂ : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E₂) (h₁₂ : L ≤ E₂) (d : Par E₂ m F (μ.J ℤ 1)) (A : Type) (_ : CommRing A)
      (_ : Algebra ℤ_[p] A) (S₂ : Dom E₂ A) (Nc : ℕ) (_ : SwissCheeseData d S₂ Nc) (Y : GL (Fin m) (Qp p))
      (Dm : Matrix (Fin m) (Fin m) (Qp p)) (w' σ : Qp p),
      d.x = xF F μ wv ∧ d.u = uF F μ wv ∧ d.c = 1 ∧ d.η = ((u₀ : Qp p) - 1) • 1 ∧ (∀ i j, Y.val i j ∈ E₂) ∧
      (∀ i j, (Y⁻¹).val i j ∈ E₂) ∧ w' ∈ E₂ ∧ w' ≠ 0 ∧ w' ^ F = σ ∧
      (pa (fun ψ => (ax ψ).val) F).map (algebraMap L (Qp p)) * Y.val =
        Y.val * (Dm * (1 + ((1 : Qp p) - 1) • d.η + (1 : Qp p) • d.η')) ∧
      Matrix.diagonal (fun i => d.x i * (1 + 1 * (d.y i - 1)) ^ m / (d.u * ∏ j, (1 + 1 * (d.y j - 1)))) = σ • Dm ∧
      (nx 0).map (algebraMap L (Qp p)) * Y.val =
        Y.val * ((d.c * (1 + 1 * (d.v - 1)) ^ m) • (μ.J ℤ 1).map (Int.castRingHom (Qp p))) := by
  classical
  have wm0 : ∀ k, ((wv k : Qp p)) ^ m ≠ 0 := fun k => pow_ne_zero _ (by exact_mod_cast hw k)
  obtain ⟨Y, η, β, t, v, y, hη, cη, hΦ, hN, v0, v1, t0, hβ, hy, hy0⟩ :=
    exists_endpoint_normal_form hm μ J hr ax nx hrx hrank (fun k => (wv k : Qp p) ^ m) wm0
  let yy : Fin m → Qp p := fun i => y (μ.blk i)
  let u := uF (p := p) F μ wv
  have u0 : u ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast hw _) (pow_ne_zero _ FrobeniusEndNormalForm.p_ne)
  let σ := t / (u * ∏ j, yy j)
  have σ0 : σ ≠ 0 := div_ne_zero t0 (mul_ne_zero u0 (Finset.prod_ne_zero_iff.2 fun j _ => (hy0 _).1))
  obtain ⟨w', hw'⟩ := IsAlgClosed.exists_pow_nat_eq σ (Nat.pos_of_ne_zero (NeZero.ne F))
  have w0 : w' ≠ 0 := fun e => σ0 (by rw [← hw', e, zero_pow (NeZero.ne F)])
  let T : Finset (Qp p) := insert v (insert w' (Finset.univ.image yy ∪ Finset.univ.image (fun ij : Fin m × Fin m => η ij.1 ij.2) ∪
    Finset.univ.image (fun ij : Fin m × Fin m => Y.val ij.1 ij.2) ∪
    Finset.univ.image (fun ij : Fin m × Fin m => (Y⁻¹).val ij.1 ij.2)))
  let E₂ := adjF L T
  have fd : FiniteDimensional ℚ_[p] E₂ := finiteDimensional_adjoinFinset L T
  have mT : ∀ z ∈ T, z ∈ E₂ := fun z hz => mem_adjoinFinset L hz
  have iv : v ∈ E₂ := mT _ (by simp [T])
  have iw : w' ∈ E₂ := mT _ (by simp [T])
  have iy : ∀ i, yy i ∈ E₂ := fun i => mT _ (by simp [T])
  have iη : ∀ i j, η i j ∈ E₂ := fun i j => mT _ (by simp only [T, Finset.mem_insert, Finset.mem_union, Finset.mem_image]; right; right; left; left; right; exact ⟨(i, j), by simp⟩)
  have iY : ∀ i j, Y.val i j ∈ E₂ := fun i j => mT _ (by simp only [T, Finset.mem_insert, Finset.mem_union, Finset.mem_image]; right; right; left; right; exact ⟨(i, j), by simp⟩)
  have iYi : ∀ i j, (Y⁻¹).val i j ∈ E₂ := fun i j => mT _ (by simp only [T, Finset.mem_insert, Finset.mem_union, Finset.mem_image]; right; right; right; exact ⟨(i, j), by simp⟩)
  have le2 : L ≤ E₂ := le_adjoinFinset L T
  have iu₀ : (u₀ : Qp p) ∈ E₂ := le2 u₀.2.1
  let d : Par E₂ m F (μ.J ℤ 1) :=
    { x := xF F μ wv, y := yy, v := v, c := 1, u := u, η := ((u₀ : Qp p) - 1) • 1, η' := η
      ix := fun i => xF_mem_coeffField E₂ F μ wv i, iy := iy, iv := iv, ic := one_mem _, iu := diagonalModuleScalar_mem E₂ F μ wv
      iη := fun i j => by
        by_cases e : i = j
        · subst e; simpa using sub_mem iu₀ (one_mem _)
        · simp [e, zero_mem]
      iη' := iη, y1 := fun i => (hy0 _).2, y0 := fun i => (hy0 _).1, v1 := v1, v0 := v0
      x0 := fun i => mul_ne_zero (wm0 _) (pow_ne_zero _ (pow_ne_zero _ FrobeniusEndNormalForm.p_ne)), c0 := one_ne_zero, u0 := u0
      hu := uF_pow_eq_prod_xF F hmF μ wv
      step := fun i j hij => by
        have e : μ.blk i = μ.blk j ∧ μ.lev i + 1 = μ.lev j := by
          by_contra e; exact hij (if_neg e)
        refine ⟨?_, by simp only [yy, e.1]⟩
        simp only [xF, e.1, ← e.2, pow_succ]; ring
      nη := fun i j => by
        by_cases e : i = j
        · subst e; simpa using hu₀
        · simp [e, norm_nonneg]
      nη' := hη
      cη := by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      cη' := by rw [TameTaylorWilesSystems.TameRingJordanTypes.Sh.J_map]; exact cη }
  let Z : Finset (Qp p) := insert (1 / (1 - v)) (Finset.univ.image fun i => 1 / (1 - yy i))
  have hZ : ∀ z ∈ Z, z ≠ 0 ∧ 1 - z ≠ 0 := by
    have k : ∀ a : Qp p, a ≠ 0 → a ≠ 1 → 1 / (1 - a) ≠ 0 ∧ 1 - 1 / (1 - a) ≠ 0 := fun a a0 a1 => by
      have : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm a1)
      refine ⟨one_div_ne_zero this, ?_⟩
      rw [sub_div' this]
      exact div_ne_zero (by rw [one_mul, sub_sub_cancel_left]; exact neg_ne_zero.2 a0) this
    intro z hz
    simp only [Z, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with rfl | ⟨i, rfl⟩
    · exact k v v0 v1
    · exact k _ (hy0 _).1 (hy0 _).2
  obtain ⟨Nc, hNc⟩ := ex_low_fin Z hZ
  have hZE : ∀ z ∈ Z, z ∈ E₂ := by
    intro z hz
    simp only [Z, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with rfl | ⟨i, rfl⟩
    · exact div_mem (one_mem _) (sub_mem (one_mem _) iv)
    · exact div_mem (one_mem _) (sub_mem (one_mem _) (iy i))
  obtain ⟨A, _, _, S₂, hS⟩ := exists_swissCheese_domain E₂ Z Nc fun z hz => ⟨hZE z hz, (hNc z hz).1, (hNc z hz).2⟩
  obtain ⟨q⟩ := nonempty_Cd d S₂ Nc fun z hz M z' hz' => hS z (by
    simp only [Z, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    rcases hz with h | ⟨i, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, h.symm⟩) M z' hz'
  refine ⟨E₂, fd, le2, d, A, inferInstance, inferInstance, S₂, Nc, q, Y,
    Matrix.diagonal (fun i => β (μ.blk i) * ((p : Qp p) ^ F) ^ μ.lev i), w', σ,
    rfl, rfl, rfl, rfl, iY, iYi, iw, w0, hw', ?_, ?_, ?_⟩
  · simp only [d, sub_self, zero_smul, add_zero, one_smul]; exact hΦ
  · ext i j
    by_cases e : i = j
    · subst e
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, d, σ, one_mul, add_sub_cancel, yy, hy,
        xF, u]
      have := wm0 (μ.blk i)
      field_simp
    · simp [Matrix.diagonal_apply_ne _ e]
  · simp only [d, one_mul, add_sub_cancel, TameTaylorWilesSystems.TameRingJordanTypes.Sh.J_map]; exact hN
end
end SemistableCompatibility.UnitPowerParameters
end
section

open scoped Matrix
open PadicHodge SemistableCompatibility.DiagonalModuleMonodromy SemistableCompatibility.UnitPowerParameters

namespace SemistableCompatibility.RationalEigenvalueIndependence
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem J_ne {μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m} {a b : Fin m} (h : μ.J ℤ 1 a b ≠ 0) : μ.blk a = μ.blk b ∧ μ.lev a + 1 = μ.lev b := by
  by_contra e; exact h (if_neg e)

theorem nu_le (L : PadicCoeffField p) (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (hlev : ∀ j j', μ.blk j = μ.blk j' → j < j' → μ.lev j < μ.lev j') {F : ℕ}
    (ψ : ZMod F) (a b : Fin m) (hba : b ≤ a) : nuH L (μ.J ℤ 1) ψ a b = 0 := by
  by_contra hne
  have : μ.J ℤ 1 a b ≠ 0 := fun h0 => hne (by simp [nuH, h0])
  obtain ⟨e1, e2⟩ := J_ne this
  rcases hba.lt_or_eq with h | h
  · have := hlev b a e1.symm h; omega
  · subst h; omega

theorem nuH_zero_ne_zero_iff (L : PadicCoeffField p) (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (bk : μ.κ → ℕ) (hbk : Function.Injective bk) {F : ℕ} [NeZero F] (a b : Fin m) :
    nuH L (μ.J ℤ 1) (0 : ZMod F) a b ≠ 0 ↔ bk (μ.blk a) = bk (μ.blk b) ∧ μ.lev a + 1 = μ.lev b := by
  simp only [nuH, ZMod.val_zero, pow_zero, one_smul, Matrix.map_apply, TameTaylorWilesSystems.TameRingJordanTypes.Sh.J, hbk.eq_iff]
  split_ifs with h <;> simp [h]

def rationalFrobeniusEigenvalue (m F g u₀ : ℕ) (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (wv : μ.κ → ℕ) (w : ℕ → ℕ) (a : ℕ) : ℚ :=
  (p : ℚ) ^ ((m - 1) * g * F) * u₀ * (w a : ℚ) ^ m /
    ((∏ i, (wv (μ.blk i) : ℚ)) * (p : ℚ) ^ (F / m * ∑ i, μ.lev i))

theorem cast_betQ_eq (m F g u₀ : ℕ) (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (wv : μ.κ → ℕ) (w : ℕ → ℕ) (a : ℕ) :
    ((rationalFrobeniusEigenvalue (p := p) m F g u₀ μ wv w a : ℚ) : Qp p) =
      (p : Qp p) ^ ((m - 1) * g * F) * (u₀ : Qp p) * (w a : Qp p) ^ m / uF F μ wv := by
  simp [rationalFrobeniusEigenvalue, uF]

theorem indep (m F g u₀ : ℕ) (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (bk : μ.κ → ℕ) (w : ℕ → ℕ) (hm : 0 < m)
    (hu : u₀.Prime) (hup : u₀ ≠ p) (hw : Function.Injective w) (hw' : ∀ a, (w a).Prime ∧ w a ≠ p ∧ w a ≠ u₀)
    (e : ℕ →₀ ℤ) (k : ℕ) (j : ℤ) (hk : 0 < k)
    (h : ∏ a ∈ e.support, ((rationalFrobeniusEigenvalue (p := p) m F g u₀ μ (w ∘ bk) w a : ℚ) : Qp p) ^ (e a * k) = (p : Qp p) ^ j) :
    e = 0 := by
  have hp := (Fact.out : p.Prime)
  set C : ℚ := (p : ℚ) ^ ((m - 1) * g * F) * u₀ / ((∏ i, ((w ∘ bk) (μ.blk i) : ℚ)) * (p : ℚ) ^ (F / m * ∑ i, μ.lev i))
  have hb : ∀ a, rationalFrobeniusEigenvalue (p := p) m F g u₀ μ (w ∘ bk) w a = C * (w a : ℚ) ^ m := fun a => by
    simp only [rationalFrobeniusEigenvalue, C]; ring
  have w0 : ∀ a, (w a : ℚ) ≠ 0 := fun a => by exact_mod_cast (hw' a).1.ne_zero
  have p0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have u0 : (u₀ : ℚ) ≠ 0 := by exact_mod_cast hu.ne_zero
  have P0 : (∏ i, ((w ∘ bk) (μ.blk i) : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => w0 _
  have C0 : C ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ p0) u0) (mul_ne_zero P0 (pow_ne_zero _ p0))
  have hv : padicValRat u₀ C = 1 := by
    have : Fact u₀.Prime := ⟨hu⟩
    simp only [C]
    rw [padicValRat.div (mul_ne_zero (pow_ne_zero _ p0) u0) (mul_ne_zero P0 (pow_ne_zero _ p0)),
      padicValRat.mul (pow_ne_zero _ p0) u0, padicValRat.mul P0 (pow_ne_zero _ p0), padicValRat.pow, padicValRat.pow, ShapePrimeIndependence.val_ne hp hup, padicValRat.self hu.one_lt]
    have : padicValRat u₀ (∏ i, ((w ∘ bk) (μ.blk i) : ℚ)) = 0 := by
      have := ShapePrimeIndependence.val_prod u₀ (Finset.univ.image fun i => bk (μ.blk i)) (fun a => (w a : ℚ)) w0
        (fun a => ((Finset.univ.filter fun i => bk (μ.blk i) = a).card : ℤ))
      rw [Finset.sum_eq_zero fun a _ => by rw [ShapePrimeIndependence.val_ne (hw' a).1 (Ne.symm (hw' a).2.2), mul_zero]] at this
      rw [← this]
      congr 1
      rw [Finset.prod_image' (fun i => (w (bk (μ.blk i)) : ℚ))]
      · rfl
      · intro i _
        rw [zpow_natCast, Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.prod_const]
    rw [this]; ring
  refine ShapePrimeIndependence.indep hp hu hup hw hw' hm C C0 hv e k j hk ?_
  have e1 := h
  simp only [hb] at e1
  have : (((∏ a ∈ e.support, (C * (w a : ℚ) ^ m) ^ (e a * k) : ℚ)) : Qp p) = (((p : ℚ) ^ j : ℚ) : Qp p) := by
    push_cast at e1 ⊢; exact e1
  exact_mod_cast this
end
end SemistableCompatibility.RationalEigenvalueIndependence
end
section
open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
noncomputable section
namespace SemistableCompatibility.P
def ExistsDisjointFieldTower : Prop := ∀ (p n d : ℕ) (F K N Y : Fld) (P : Ideal Zb), p.Prime → F ≤ K → Fd K → FiniteDimensional ℚ N → DeRhamReciprocity.IsAvoidField K Y →
  ∃ K', FieldTower₃ K K' ∧ AutomorphyLifting.IsDefiniteUnitaryBaseField p n K' ∧ LinearlyDisjointFromGalois K K' Y ∧ ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → Spl K' Q ∧
    ((∃ g ∈ RegularReciprocity.GalP F, Q = g • P) → loc K Q ≤ Gal K') ∧
    ((¬ ∃ g ∈ RegularReciprocity.GalP F, Q = g • P) → loc K' Q ≤ Gal N ∧
      ∀ K'' : Fld, K' ≤ K'' → FiniteDimensional ℚ K'' → d ≤ GaloisComparison.qq K'' Q)
end SemistableCompatibility.P
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.P
open PolarisedDeformation

theorem existsDisjointFieldTower_holds : ExistsDisjointFieldTower := by
  intro l n d F K N Y P₀ lp hFK hK fN hY
  have hFl := PolarisedDeformation.flMain
  have fY : FiniteDimensional ℚ Y := hY.fin
  obtain ⟨K₁, hT1, hF1, hD1, hBf, hB1⟩ := DeRhamReciprocity.W.CyclotomicResidueBound.exists_field_split_completely_over hFl n lp hK fY hY.gal {l}
  have le1 := hu.le_of_fieldTower₂ hT1
  have f₁ : FiniteDimensional ℚ K₁ := hF1.1.fd
  obtain ⟨r, hr, rp⟩ := Nat.exists_infinite_primes (d + l + 1)
  have : NeZero r := ⟨rp.ne_zero⟩
  have fC : FiniteDimensional ℚ (cyc r) := fd_cyc rp.pos
  obtain ⟨N₀, fN₀, leN, nN⟩ := CharactersWithLocalConditions.exists_normal (N ⊔ cyc r)
  have gN : GalOver ⊥ N₀ := ⟨bot_le, fun g _ h hh => nN g h hh⟩
  have kle : kp K ≤ kp K₁ := hu.totally_real_subfield_mono le1
  have gX : GalOver (kp K₁) (Y ⊔ kp K₁) := AutomorphicTensorProduct.galOver_sup kle hY.gal
  have fK1 : FiniteDimensional ℚ (kp K₁) := by unfold kp; infer_instance
  have fX : FiniteDimensional ℚ (Y ⊔ kp K₁ : Fld) := inferInstance
  have sub : Gal (kp K₁) ≤ RegularReciprocity.GalP F := by
    rw [← DeRhamReciprocity.F.GaloisBridgeStatements.GaloisGroupComparison.galPlus_eq_gal_maxReal K₁ hF1]
    exact sup_le_sup_right (Gal_anti (hFK.trans le1)) _
  have noff : ∀ {Q : Ideal Zb}, (l : Zb) ∈ Q → ¬ Off {l} Q := fun h o => o l (Finset.mem_singleton_self l) lp h
  obtain ⟨K', hT, hF, hD, hS, hZ⟩ := AutomorphyLifting.PrescribedCompletionTower.exists_tower_enlarge_split hFl hF1 fX gX fN₀ gN
    (S := {Q | Q.IsMaximal ∧ (l : Zb) ∈ Q ∧ ∃ g ∈ RegularReciprocity.GalP F, Q = g • P₀})
    (Z := {Q | Q.IsMaximal ∧ (l : Zb) ∈ Q ∧ ¬ ∃ g ∈ RegularReciprocity.GalP F, Q = g • P₀}) (B := {l})
    (fun P hP => ⟨hP.1, noff hP.2.1⟩) (fun P hP => ⟨hP.1, noff hP.2.1⟩)
    (fun P hP g hg => ⟨LocalLiftingRing.smul_max g hP.1, mh1.nat_mem_smul.2 hP.2.1, by
      obtain ⟨h, hh, e⟩ := hP.2.2
      exact ⟨g * h, mul_mem (sub hg) hh, by rw [e, mul_smul]⟩⟩)
    (fun P hP g hg => ⟨LocalLiftingRing.smul_max g hP.1, mh1.nat_mem_smul.2 hP.2.1, fun ⟨h, hh, e⟩ =>
      hP.2.2 ⟨g⁻¹ * h, mul_mem (inv_mem (sub hg)) hh, by rw [mul_smul, ← e, inv_smul_smul]⟩⟩)
    (fun P hP hP' => hP.2.2 hP'.2.2)
  have f' : FiniteDimensional ℚ K' := hF.1.fd
  refine ⟨K', Relation.ReflTransGen.trans hT1 hT, AutomorphyLifting.PrescribedCompletionTower.field_condition_of_tower hBf hT,
    mt1.disj_tr hD1 hD le_sup_left, fun P hP hl => ⟨?_, fun o => ?_, fun o => ?_⟩⟩
  · by_cases o : ∃ g ∈ RegularReciprocity.GalP F, P = g • P₀
    · exact (hS P ⟨hP, hl, o⟩).1
    · exact (hZ P ⟨hP, hl, o⟩).1
  · intro g hg
    have h1 : g ∈ loc K₁ P := Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, hB1 P hP (noff hl) hg⟩
    rw [← (hS P ⟨hP, hl, o⟩).2] at h1
    exact (Subgroup.mem_inf.1 h1).2
  · obtain ⟨a, b⟩ := hZ P ⟨hP, hl, o⟩
    refine ⟨b.trans (Gal_anti (le_sup_left.trans leN)), fun K'' h2 f2 => ?_⟩
    have out : (r : Zb) ∉ P := fun h => by
      have e := AutomorphyLifting.PrescribedCompletionTower.prime_uniq hP rp lp h hl
      omega
    have h1 := DeRhamReciprocity.W.CyclotomicResidueBound.succ_le_residue_card_of_loc_le_gal_cyc f' hP out (b.trans (Gal_anti (le_sup_right.trans leN)))
    have h2 := AutomorphyLifting.PrescribedCompletionTower.qq_le_qq_of_field_le f2 h2 hP
    omega

end SemistableCompatibility.P
end
end
