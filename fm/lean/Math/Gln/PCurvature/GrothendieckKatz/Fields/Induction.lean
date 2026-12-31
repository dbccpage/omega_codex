import Gln.PCurvature.GrothendieckKatz.Fields.Curves
import Gln.PCurvature.GrothendieckKatz.Fields.Induction.Constants
import Gln.PCurvature.GrothendieckKatz.Fields.Induction.Covariant
import Gln.PCurvature.GrothendieckKatz.Fields.Induction.Descent

noncomputable section

namespace GrothendieckKatz

namespace Induction

variable {k K Ω ι : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω] [Fintype ι]
  [DecidableEq ι] {d : ℕ}

theorem exists_eq_mul_constants {D : Derivation k Ω Ω} {A Y W : Matrix ι ι Ω} (hu : IsUnit Y)
    (hY : covariant D A Y = 0) (hW : covariant D A W = 0) :
    ∃ B : Matrix ι ι (constants D), W = Y * B.map (algebraMap (constants D) Ω) := by
  obtain ⟨B, rfl⟩ : Y ∣ W := hu.dvd
  rw [covariant_mul, hY, zero_mul, zero_add, hu.mul_right_eq_zero] at hW
  exact ⟨Matrix.of fun a b => ⟨B a b, mem_constants.2 (congrFun₂ hW a b)⟩, rfl⟩

theorem PowersVanish.of_semiconj [IsAlgClosed K] [Algebra K Ω] {D : Derivation k Ω Ω}
    {E : Derivation k K K} {A Y : Matrix ι ι Ω} {B : Matrix ι ι K} (h : PowersVanish D A)
    (hu : IsUnit Y) (hs : Function.Semiconj (fun M : Matrix ι ι K => Y * M.map (algebraMap K Ω))
      (covariant E B) (covariant D A)) : PowersVanish E B := by
  intro M a b
  obtain ⟨Z, hZ⟩ := hu.exists_left_inv
  have e : ∀ p, Z * (⇑(covariant D A))^[p] (Y * M.map (algebraMap K Ω)) =
      ((⇑(covariant E B))^[p] M).map (algebraMap K Ω) := fun p => by
    rw [← hs.iterate_right p M, ← mul_assoc, hZ, one_mul]
  exact zeroModP_of_algebraMap (Ω := Ω) (zeroModP_congr
    (zeroModP_sum fun c => zeroModP_mul (h (Y * M.map (algebraMap K Ω)) c b) (Z a c))
    fun p => congrFun₂ (e p) a b)

variable [CharZero k]

theorem exists_horizontal_first [IsAlgClosed Ω] {x : Fin (d + 1) → Ω}
    {D : Fin (d + 1) → Derivation k Ω Ω} {A : Matrix ι ι Ω} (h : SeriesForm (constants (D 0)))
    (hx : IsTranscendenceBasis k x) (hD : IsDual x D) (hp : PowersVanish (D 0) A) :
    ∃ Y : Matrix ι ι Ω, IsUnit Y ∧ covariant (D 0) A Y = 0 := by
  have hp' : ∀ a b, ZeroModP fun p => iterMatrix (D 0) A p a b := by
    simpa only [iterMatrix_eq_iterate_covariant] using hp 1
  obtain ⟨Z, hu, hZ⟩ := SeriesForm.exists_fundamental_curve h (isAlgebraic_adjoin_constants hx hD)
    (D := overConstants (D 0)) ((hD 0 0).trans (if_pos rfl)) A hp'
  exact ⟨Z⁻¹, (Matrix.isUnit_iff_isUnit_det _).2 (Z.isUnit_nonsing_inv_det hu),
    (covariant_eq_zero_iff (Z.nonsing_inv_mul hu)).2 hZ⟩

theorem exists_horizontal [IsAlgClosed Ω]
    (h : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], SeriesForm k) {x : Fin d → Ω}
    {D : Fin d → Derivation k Ω Ω} {A : Fin d → Matrix ι ι Ω} (hx : IsTranscendenceBasis k x)
    (hD : IsDual x D) (hc : ∀ i j, Function.Commute (covariant (D i) (A i)) (covariant (D j) (A j)))
    (hp : ∀ i, PowersVanish (D i) (A i)) :
    ∃ Y : Matrix ι ι Ω, IsUnit Y ∧ ∀ i, covariant (D i) (A i) Y = 0 := by
  induction d generalizing Ω with
  | zero => exact ⟨1, isUnit_one, fun i => i.elim0⟩
  | succ d ih =>
    obtain ⟨Y, hu, hY⟩ := exists_horizontal_first (h (constants (D 0))) hx hD (hp 0)
    choose B hB using fun i : Fin d => exists_eq_mul_constants hu hY
      ((hc 0 i.succ Y).trans (by rw [hY, map_zero]))
    let σ := algebraMap (constants (D 0)) Ω
    let E (i : Fin d) := restrictConstants (commute_dual hx hD 0 i.succ)
    let Φ (M : Matrix ι ι (constants (D 0))) : Matrix ι ι Ω := Y * M.map σ
    have hΦ : Function.Injective Φ := hu.mul_right_injective.comp (Matrix.map_injective σ.injective)
    have hs : ∀ i M, Φ (covariant (E i) (B i) M) = covariant (D i.succ) (A i.succ) (Φ M) := fun i =>
      (semiconj_covariant_map σ (D := E i) (D' := D i.succ) (fun _ => rfl) (B i)).trans
        (semiconj_covariant_mul (hB i))
    obtain ⟨W, hv, hW⟩ := ih (D := E) (A := B) (isTranscendenceBasis_otherVariables hx hD)
      (isDual_otherVariables hx hD) (fun i j M => hΦ (by rw [hs, hs, hs, hs, hc i.succ j.succ]))
      fun i => PowersVanish.of_semiconj (hp i.succ) hu (hs i)
    refine ⟨Φ W, hu.mul (hv.map σ.mapMatrix), Fin.cases ?_ fun i => ?_⟩
    · have hconst : (W.map σ).map (D 0) = 0 := Matrix.ext fun a b => apply_constants _ (W a b)
      simp only [Φ, covariant_mul, hY, hconst, zero_mul, mul_zero, add_zero]
    · rw [← hs, hW]
      simp [Φ]

variable {x : Fin d → K} {D : Fin d → Derivation k K K} {A : Derivation k K K → Matrix ι ι K}

theorem covariant_dual_symm (hx : IsTranscendenceBasis k x) (hD : IsDual x D) (hA : IsConnection A)
    (i j : Fin d) : covariant (D i) (A (D i)) (A (D j)) = covariant (D j) (A (D j)) (A (D i)) := by
  rw [covariant_apply, covariant_apply, ← sub_eq_zero, add_sub_add_comm, ← hA.lie, lie_dual hx hD]
  exact map_zero (AddMonoidHom.mk' A hA.add)

theorem matrix_eq_sum_dual (hx : IsTranscendenceBasis k x) (hD : IsDual x D) (hA : IsConnection A)
    (E : Derivation k K K) : A E = ∑ i, E (x i) • A (D i) := by
  have hE : ∑ i, E (x i) • D i = E := derivation_ext hx fun j =>
    (map_sum (AddMonoidHom.mk' (fun δ : Derivation k K K => δ (x j)) fun _ _ => rfl) _ _).trans
      (by simp [hD _ j])
  simp only [← hA.smul]
  exact (congrArg A hE.symm).trans (map_sum (AddMonoidHom.mk' A hA.add) _ _)

theorem isFundamental_of_partials [Algebra K Ω] [IsScalarTower k K Ω] [Algebra.IsAlgebraic K Ω]
    (hx : IsTranscendenceBasis k x) (hD : IsDual x D) (hA : IsConnection A)
    {D' : Fin d → Derivation k Ω Ω} (hD' : ∀ i, Extends (D i) (D' i)) {Z : Matrix ι ι Ω}
    (hu : IsUnit Z.det) (hZ : ∀ i, Z.map (D' i) = Z * (A (D i)).map (algebraMap K Ω)) :
    IsFundamental A Z := by
  refine ⟨hu, fun E E' hE => ?_⟩
  have hx' : IsTranscendenceBasis k fun i => algebraMap K Ω (x i) := hx.algebraMap_comp
  have hleft : Z.map E' = ∑ i, algebraMap K Ω (E (x i)) • Z.map (D' i) := by
    ext a b
    rw [Matrix.map_apply, chain_rule hx' (IsDual.map hD (algebraMap K Ω) hD') E', Matrix.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (congrArg (· * _) (hE (x i)))
  have hright : (A E).map (algebraMap K Ω) =
      ∑ i, algebraMap K Ω (E (x i)) • (A (D i)).map (algebraMap K Ω) := by
    rw [matrix_eq_sum_dual hx hD hA E]
    ext a b
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]
  simp only [hleft, hright, hZ, Finset.mul_sum, Matrix.mul_smul]

end Induction

theorem coordinateForm_of_seriesForm
    (h : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], SeriesForm k) : CoordinateForm := by
  intro k L ι _ _ _ _ _ _ _ d x D A hx hD hA hp
  let σ := algebraMap L (AlgebraicClosure L)
  choose D' hD' using fun i => exists_extension_field (AlgebraicClosure L) (D i)
  have hx' : IsTranscendenceBasis k fun i => σ (x i) := hx.algebraMap_comp
  have hdual := IsDual.map hD σ hD'
  have hs := fun i => Induction.semiconj_covariant_map σ (hD' i) (A (D i))
  obtain ⟨Y, hu, hY⟩ := Induction.exists_horizontal (A := fun i => (A (D i)).map σ) h hx' hdual
    (fun i j => Induction.commute_covariant (Induction.commute_dual hx' hdual i j)
      (by rw [← hs i, ← hs j, Induction.covariant_dual_symm hx hD hA]))
    fun i => Induction.powersVanish_of_iterMatrix hx' hdual fun a b =>
      zeroModP_congr (Induction.zeroModP_ringHom σ (hp i a b)) fun p =>
        congrFun₂ (Induction.map_iterMatrix_ringHom σ (hD' i) (A (D i)) p) a b
  obtain ⟨Z, hZ⟩ := hu.exists_right_inv
  exact ⟨Z, Induction.isFundamental_of_partials hx hD hA hD' (Matrix.isUnit_det_of_left_inverse hZ)
    fun i => (Induction.covariant_eq_zero_iff hZ).1 (hY i)⟩

end GrothendieckKatz
