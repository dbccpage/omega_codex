import Gln.Results.AllFields.NonSemisimple.JordanHolderBlocks
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.FontaineSemisimplification

set_option autoImplicit false

open PeriodRingTheory NumberField Matrix Filter Topology FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.CMFields.Above ReciprocityAllWeights.EtaleCohomologyOfVarieties

noncomputable section
namespace SectionsAndComplements.Close.Gs.Exact

variable {ℓ r c : ℕ} [Fact ℓ.Prime] {m : Type} [Fintype m] {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

def Free {n : Type} (Z : Matrix n m (PeriodRing ℓ)) : Prop :=
  ∀ η ∈ constants ℓ, value ℓ η = 1 → ∀ y : m → PadicAlgCl ℓ, η • (Z * up (replicateCol Unit y)) = 0 → y = 0

theorem card_le_of_frame {n : Type} [Fintype n] [DecidableEq n] {M : GalK ℚ_[ℓ] → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)}
    {R : GalK ℚ_[ℓ] →* Matrix n n (PadicAlgCl ℓ)} (F : Frame R) {p : Matrix (Fin r) n (PadicAlgCl ℓ)} {s : Matrix n (Fin r) (PadicAlgCl ℓ)} (one : p * s = 1)
    {Z : Matrix (Fin r) m (PeriodRing ℓ)} (h : ∀ᶠ g in 𝓝 1, (p * R g = M g * p ∧ s * M g = R g * s) ∧ Fixes M g Z) (free : Free Z) : Fintype.card m ≤ r := by
  obtain ⟨B⟩ := F.nonempty_basis
  have smooth : IsSmooth R (up s * Z) := h.mono fun g k => k.2.mul_left k.1.2
  have zero (y) (k : B.coords (up s * Z) *ᵥ y = 0) : y = 0 := by
    obtain ⟨η, const, val, kills⟩ := (smooth.mul_up (replicateCol Unit y)).exists_smul_eq_zero B
      (by rw [coords_mul_up, ← replicateCol_mulVec, k]; rfl)
    refine free η const val y ?_
    simpa only [Matrix.mul_smul, ← Matrix.mul_assoc, ← up_mul, one, up_one, Matrix.one_mul, Matrix.mul_zero] using congrArg (up p * ·) kills
  have near : ∀ᶠ g in 𝓝 1, s * p * R g = R g * (s * p) := h.mono fun g k => by
    rw [Matrix.mul_assoc, k.1.1, ← Matrix.mul_assoc, k.1.2, Matrix.mul_assoc]
  have fix : s * p * s = s := by rw [Matrix.mul_assoc, one, Matrix.mul_one]
  have idem : s * p * (s * p) = s * p := by rw [← Matrix.mul_assoc, fix]
  have rank : (s * p).trace = Fintype.card (Fin r) := by rw [trace_mul_comm, one, trace_one]
  generalize s * p = P at near fix idem rank
  have basis : IsSmooth R B.A := B.eventually_left
  have trace : (up P).trace = algebraMap (PadicAlgCl ℓ) (PeriodRing ℓ) P.trace :=
    (AddMonoidHom.map_trace (algebraMap (PadicAlgCl ℓ) (PeriodRing ℓ)) P).symm
  obtain ⟨U, W, factor, -⟩ := exists_factor (n := Fin r) (e := B.coords (up P * B.A))
    (by rw [← (basis.up_mul near).coords_up_mul B near, ← Matrix.mul_assoc, ← up_mul, idem])
    (by rw [trace_coords B (trace ▸ Subalgebra.algebraMap_mem ..), trace, value_algebraMap, rank])
  have keeps : U * W * B.coords (up s * Z) = B.coords (up s * Z) := by
    rw [factor, ← smooth.coords_up_mul B near, ← Matrix.mul_assoc, ← up_mul, fix]
  simpa using LinearMap.finrank_le_finrank_of_injective (f := (W * B.coords (up s * Z)).mulVecLin) ((injective_iff_map_eq_zero _).2 fun y k => zero y (by
    rw [← keeps, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVecLin_apply (W * _), k, mulVec_zero]))

set_option synthInstance.maxHeartbeats 200000 in
theorem card_le {k : CharactersWithLocalConditions.Fld} [NumberField k] {ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)} (cont : Continuous ρ)
    (ι : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (deRham : FontaineMazurTheory.IsDeRham (ρ.comp ι.autCongr.symm.toMonoidHom)) {Z : Matrix (Fin r) m (PeriodRing ℓ)}
    (h : ∀ᶠ g in 𝓝 1, Periods.restrict e g ∈ CharactersWithLocalConditions.Gal k ∧ Fixes (fun g => matrixOf ρ (Periods.restrict e g)) g Z) (free : Free Z) : Fintype.card m ≤ r := by
  have coefficients : FontaineMazurTheory.DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ ρ := fun e φ v => by
    obtain ⟨f, mem, eq⟩ := deRham.coefficientsIn (e.comp ι.symm.toRingEquiv.toRingHom) φ v
    refine ⟨f, mem, fun g s k => ?_⟩
    have := eq g (ι.autCongr s) fun x => by simpa using k (ι.symm x)
    rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at this
  have hM := ReciprocityAllWeights.EtaleCohomologyOfVarieties.isExtended_matrixOf ρ
  have : Finite (CharactersWithLocalConditions.G ⧸ CharactersWithLocalConditions.Gal k) := Subgroup.quotient_finite_of_isOpen _ k.fixingSubgroup_isOpen
  have := Fintype.ofFinite (CharactersWithLocalConditions.G ⧸ CharactersWithLocalConditions.Gal k)
  have := Classical.decEq (CharactersWithLocalConditions.G ⧸ CharactersWithLocalConditions.Gal k)
  have a : FontaineMazurTheory.Local.Parameters.AtEll.IsAdmissible hM.induced := fun y z => entry_mem (f := (matrixOf ρ · y.2 z.2)) cont coefficients
    (fun g => congrFun₂ (ReciprocityAllWeights.EtaleCohomologyOfVarieties.matrixOf_apply ρ g) _ _) (fun g no => congrFun₂ (hM.zero g (ReciprocityAllWeights.EtaleCohomologyOfVarieties.range_inclusion k ▸ no)) _ _)
    y.1.out⁻¹ z.1.out
  obtain ⟨F⟩ := a.nonempty_frame e
  exact card_le_of_frame F (hM.onto_mul_into 1) (h.mono fun g k => ⟨⟨hM.onto_mul_induced k.1, Exists.into_one_mul hM k.1⟩, k.2⟩) free

section
variable {x : WeilDeligneTheory.Pt} {M : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r} {A : Matrix (Fin r) (Fin r) (PeriodRing ℓ)}
  {lam μ : Fin r → ℕ} {j : ℕ} {f : Fin c → Fin r} (F : Lists lam j f)
include F

theorem free_block {g : m → Fin r} (G : Lists μ j g) (free : Free (grade lam μ A)) : Free (A.submatrix f g) := fun η a b y z => by
  refine inc_inj G ((free η a b _ ?_).trans (mulVec_zero _).symm)
  have : up (inc (PadicAlgCl ℓ) g) = inc (PeriodRing ℓ) g := congrArg (submatrix · id g) up_one
  rw [replicateCol_mulVec, up_mul, this, ← Matrix.mul_assoc, grade_inc F G, Matrix.mul_assoc, ← Matrix.mul_smul, z, Matrix.mul_zero]

omit [Fintype m] in
theorem left_block {g : m → Fin r} (G : Lists μ j g) {X} (hX : IsTri lam lam X) (hA : IsTri lam μ A) (φ : PeriodRing ℓ →ₐ[PadicAlgCl ℓ] PeriodRing ℓ) :
    up (X.submatrix f f) * (A.submatrix f g).map φ = (up X * A.map φ).submatrix f g :=
  (block_mul F F G (Change.isTri_up hX) (hA.map (_root_.map_zero φ))).symm

def block_diagonal_weil_deligne (hρ : ∀ φ, IsTri lam lam (V.ρ φ)) (hN : IsTri lam lam V.N) : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) c where
  ρ := blockHom F V.ρ hρ
  N := V.N.submatrix f f
  smooth := V.smooth.imp fun _ h => ⟨h.1, fun φ a b => (congrArg (submatrix · f f) (h.2 φ a b)).trans (submatrix_one f F.inj)⟩
  nil := block_nil F hN V.nil
  rel φ := block_rel F (hρ φ) hN (V.rel φ)

theorem periods_block {g : Fin c → Fin r} (G : Lists μ j g) (tri : ∀ g, IsTri lam lam (M g)) (h : IsPeriodsOf M V e A) (hA : IsTri lam μ A)
    (hρ : ∀ φ, IsTri μ μ (V.ρ φ)) (hN : IsTri μ μ V.N) (free : Free (grade lam μ A)) :
    IsPeriodsOf (fun g => (M g).submatrix f f) (block_diagonal_weil_deligne G hρ hN) e (A.submatrix f g) :=
  ⟨h.mem_iff, h.smooth.mono fun s k => ⟨k.1, (left_block F G (tri _) hA (act s)).trans (congrArg (submatrix · f g) k.2)⟩,
    (congrArg (submatrix · f g) h.der_eq).trans (block_mul F G G hA (Change.isTri_up hN)),
    fun φ s i lifts degree => (left_block F G (tri _) hA (weil i s)).trans
      ((congrArg (submatrix · f g) (h.weil_eq φ s i lifts degree)).trans (block_mul F G G hA (Change.isTri_up (hρ φ)))), free_block F G free⟩
end

theorem above {k : CharactersWithLocalConditions.Fld} [NumberField k] (ι : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) {ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)} {s : ℕ} {d : Fin s → ℕ}
    {n : (Σ i, Fin (d i)) ≃ Fin r} {τ : ∀ i, _ →* GL (Fin (d i)) _} (pieces : HasPieces n ρ τ) (cont : ∀ i, Continuous (τ i))
    (deRham : ∀ i, FontaineMazurTheory.IsDeRham ((τ i).comp ι.autCongr.symm.toMonoidHom)) {v V} (hV : IsFontaine (WeilDeligneTheory.ptV k v) (matrixOf ρ) V) :
    ∃ (U : ∀ i, WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P (PadicAlgCl ℓ) (d i)) (X : GL (Fin r) (PadicAlgCl ℓ)), (∀ i, IsFontaine (WeilDeligneTheory.ptV k v) (matrixOf (τ i)) (U i)) ∧
      Blocks n (X.val * V.N * X⁻¹.val) (fun i => (U i).N) ∧ ∀ w, Blocks n (X.val * V.ρ w * X⁻¹.val) fun i => (U i).ρ w := by
  obtain ⟨T, hT⟩ := pieces
  obtain ⟨e, A, periods⟩ := exists_isPeriodsOf hV
  have both (g : CharactersWithLocalConditions.G) : Blocks n (T.val * matrixOf ρ g * (T⁻¹).val) fun i => matrixOf (τ i) g := by
    by_cases m : g ∈ CharactersWithLocalConditions.Gal k
    · obtain ⟨σ, rfl⟩ := (ReciprocityAllWeights.EtaleCohomologyOfVarieties.range_inclusion k).ge m
      simp only [ReciprocityAllWeights.EtaleCohomologyOfVarieties.matrixOf_apply]
      exact hT σ
    · rw [(ReciprocityAllWeights.EtaleCohomologyOfVarieties.isExtended_matrixOf ρ).zero g m, mul_zero, zero_mul]
      exact ⟨fun _ _ _ => rfl, fun i a b => (congrFun₂ ((ReciprocityAllWeights.EtaleCohomologyOfVarieties.isExtended_matrixOf (τ i)).zero g m) a b).symm⟩
  replace both (g) := (blocks_iff n).1 (both g)
  obtain ⟨Q, μ, V₁, A₁, ρ₁, N₁, periods₁, triA, triρ, triN, free⟩ := exists_triangular (fun _ => Nat.succ_pos _) (fun g => (both g).1) (periods_left periods T)
  have level (b) : ∃ i : Fin s, μ b = i + 1 := by
    by_contra no
    have F : Lists (lev n) (μ b) (Fin.elim0 : Fin 0 → Fin r) := ⟨fun a => a.elim0, fun a => iff_of_false (fun ⟨c, _⟩ => c.elim0) fun k => no ⟨_, k.symm⟩⟩
    have G : Lists μ (μ b) (Subtype.val : {a // μ a = μ b} → Fin r) := ⟨Subtype.val_injective, by simp⟩
    exact one_ne_zero (congrFun (free_block F G free 1 (one_mem _) value_one 1 (Matrix.ext fun a => a.elim0)) ⟨b, rfl⟩)
  choose ν hν using level
  have le (i) : Fintype.card {b // ν b = i} ≤ d i := by
    have G : Lists μ (i + 1) (Subtype.val : {b // ν b = i} → Fin r) := ⟨Subtype.val_injective, by simp [hν, Fin.ext_iff]⟩
    refine card_le (cont i) ι (deRham i) (periods₁.smooth.mono fun g h => ⟨h.1, ?_⟩) (free_block (lists_row n i) G free)
    rw [Fixes, ← (both _).2 i]
    exact (left_block (lists_row n i) G (both _).1 triA (act g)).trans (congrArg (submatrix · _ _) h.2)
  have sum : ∑ i, Fintype.card {b // ν b = i} = ∑ i, d i := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr ((Equiv.sigmaFiberEquiv ν).trans n.symm)
  obtain ⟨n', hn⟩ := exists_numbering ν fun i => (Finset.sum_eq_sum_iff_of_le fun i _ => le i).1 sum i (Finset.mem_univ i)
  obtain rfl : μ = lev n' := funext fun b => by rw [hν, lev, hn]
  obtain ⟨P, hP⟩ := renumber (E := PadicAlgCl ℓ) n n'
  have conj (Y : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)) : (P * Q⁻¹).val * Y * (P * Q⁻¹)⁻¹.val = P.val * (Q⁻¹.val * Y * Q.val) * P⁻¹.val := by
    simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
  refine ⟨fun i => block_diagonal_weil_deligne (lists_row n' i) triρ triN, P * Q⁻¹, fun i => ?_, ?_, fun w => ?_⟩
  · have := periods_block (lists_row n i) (lists_row n' i) (fun g => (both g).1) periods₁ triA triρ triN free
    rw [funext fun g => (both g).2 i] at this
    exact MainClauses.ArithmeticGeometry.PureGeometricRepresentations.isFontaine_of_isPeriodsOf (cont i) ι (deRham i) this
  · rw [conj, ← N₁]
    exact hP _ _ ((blocks_iff n').2 ⟨triN, fun _ => rfl⟩)
  · rw [conj, ← ρ₁]
    exact hP _ _ ((blocks_iff n').2 ⟨triρ w, fun _ => rfl⟩)

end SectionsAndComplements.Close.Gs.Exact
