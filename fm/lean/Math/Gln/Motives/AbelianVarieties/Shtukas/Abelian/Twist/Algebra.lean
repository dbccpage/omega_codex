import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Twist.Defs

noncomputable section
namespace ShtukaTheory.Abelian.Twist
open Matrix Polynomial TensorProduct

set_option linter.unusedSectionVars false

variable {ι κ δ K L Λ : Type} [Fintype ι] [Fintype κ] [Fintype δ] [DecidableEq ι] [DecidableEq κ] [DecidableEq δ]
  [Field K] [Field L] [Field Λ]

theorem exists_summand [Algebra L Λ] (Ψ : Matrix κ κ L →ₗ[L] Matrix ι ι Λ) (mul : ∀ x z, Ψ x * Ψ z = Ψ (x * z))
    {y : ι → Λ} (h : Ψ 1 *ᵥ y ≠ 0) : ∃ i q, q *ᵥ y ≠ 0 ∧ ∀ X B, (∀ z, X * Ψ z = Ψ (B * z)) →
      (∀ z, Ψ z * X = Ψ (z * B)) → Summand X (B.map (algebraMap L Λ)) i q := by
  rw [← sum_single_one, map_sum, sum_mulVec] at h
  obtain ⟨a, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨r, h⟩ := Function.ne_iff.1 h
  obtain ⟨s, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  replace n : Ψ (single a a 1) r s ≠ 0 := left_ne_zero_of_mul n
  refine ⟨(Ψ (single a a 1) r s)⁻¹ • of fun x b => Ψ (single b a 1) x s, of fun b x => Ψ (single a b 1) r x,
    fun e => h (congrFun e a), fun X B l k => ⟨?_, ?_, ?_⟩⟩
  · rw [Matrix.mul_smul, inv_smul_eq_iff₀ n]
    ext b c
    refine (congrFun₂ (mul (single a b 1) (single c a 1)) r s).trans ?_
    by_cases e : b = c <;> simp [e]
  · rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext x b
    have e : B * single b a 1 = ∑ c, B c b • single c a 1 := by
      ext; simp [mul_apply, Matrix.sum_apply, single, ite_and]
    refine (congrFun₂ (l (single b a 1)) x s).trans ?_
    simp only [e, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, mul_apply]
    simp [Algebra.smul_def, mul_comm]
  · ext b x
    have e : single a b 1 * B = ∑ c, B b c • single a c 1 := by
      ext; simp [mul_apply, Matrix.sum_apply, single, ite_and]
    refine (congrFun₂ (k (single a b 1)) r x).trans ?_
    simp only [e, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, mul_apply]
    simp [Algebra.smul_def]

theorem conj_of_trace [Nonempty κ] {G : Type} [Monoid G] (α β : G →* Matrix κ κ L)
    (span : Submodule.span L (Set.range α) = ⊤) (h : ∀ g, (α g).trace = (β g).trace) :
    ∃ i q, ∀ g, Summand (α g) (β g) i q := by
  let A := Algebra.adjoin L (MonoidHom.mrange (α.prod β) : Set (Matrix κ κ L × Matrix κ κ L))
  have mem (g) : (α g, β g) ∈ A := Algebra.subset_adjoin ⟨g, rfl⟩
  have tr {x} (m : x ∈ A) : x.1.trace = x.2.trace := by
    refine (?_ : A.toSubmodule ≤ LinearMap.eqLocus (traceLinearMap κ L L ∘ₗ .fst _ _ _)
      (traceLinearMap κ L L ∘ₗ .snd _ _ _)) m
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact h g
  obtain ⟨φ, hφ⟩ : ∃ φ : Matrix κ κ L →ₗ[L] Matrix κ κ L, ∀ x, (x, φ x) ∈ A := by
    obtain ⟨s, e⟩ := (LinearMap.fst L _ _ ∘ₗ A.toSubmodule.subtype).exists_rightInverse_of_surjective <| by
      rw [eq_top_iff, ← span, Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      exact ⟨⟨_, mem g⟩, rfl⟩
    refine ⟨.snd _ _ _ ∘ₗ A.toSubmodule.subtype ∘ₗ s, fun x => ?_⟩
    have : (s x).1 = (x, (s x).1.2) := Prod.ext (LinearMap.congr_fun e x) rfl
    exact (congrArg (· ∈ A) this).mp (s x).2
  have inj : Function.Injective φ := fun x z e => ext_iff_trace_mul_right.2 fun y =>
    (tr (mul_mem (hφ x) (hφ y))).trans (e ▸ (tr (mul_mem (hφ z) (hφ y))).symm)
  have eq {x z} (m : (x, z) ∈ A) : φ x = z := ext_iff_trace_mul_right.2 fun y => by
    obtain ⟨y, rfl⟩ := LinearMap.injective_iff_surjective.1 inj y
    exact (tr (mul_mem (hφ x) (hφ y))).symm.trans (tr (mul_mem m (hφ y)))
  have mul (x z) : φ x * φ z = φ (x * z) := (eq (mul_mem (hφ x) (hφ z))).symm
  obtain ⟨i, q, -, k⟩ := exists_summand φ mul (y := 1) (by simp [eq (x := 1) (z := 1) A.one_mem])
  refine ⟨q, i, fun g => ?_⟩
  have s : Summand (β g) (α g) i q := eq (mem g) ▸ k (φ (α g)) (α g) (mul _) fun _ => mul _ _
  exact ⟨mul_eq_one_comm.1 s.one, s.proj.symm, s.incl.symm⟩

section
variable {E : Type} [Ring E] [Algebra K E] [Algebra K L]

def extend {A : Type} [Ring A] [Algebra K A] [Algebra L A] [IsScalarTower K L A] (φ : E →ₐ[K] A) : L ⊗[K] E →ₐ[L] A :=
  Algebra.TensorProduct.lift (Algebra.ofId L A) φ fun _ _ => Algebra.commutes _ _

@[simp] theorem extend_tmul {A : Type} [Ring A] [Algebra K A] [Algebra L A] [IsScalarTower K L A] (φ : E →ₐ[K] A) (c : L)
    (x : E) : extend φ (c ⊗ₜ x) = c • φ x := (Algebra.smul_def _ _).symm

variable [FiniteDimensional K E] [IsSemisimpleRing E] [CharZero K] (val : E →ₐ[K] Matrix δ δ K)
  (inj : Function.Injective val)
include inj

theorem semisimple_baseChange : IsSemisimpleRing (L ⊗[K] E) := by
  let t : LinearMap.BilinForm K E := (LinearMap.mul K E).compr₂ (traceLinearMap δ K K ∘ₗ val.toLinearMap)
  have right (x) (h : ∀ y, t y x = 0) : x = 0 := by
    obtain ⟨e, i, k⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {x})
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (k ▸ Ideal.mem_span_singleton_self e)
    have z : toLinAlgEquiv' (val e) = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero
      ((i.map val).map toLinAlgEquiv') ((trace_toLin'_eq _).trans (hy ▸ h y))
    obtain rfl : e = 0 := inj (by simpa using z)
    simpa using k
  have nd : t.Nondegenerate := ⟨fun x h => right x fun y => by simpa [t, trace_mul_comm (val y)] using h y, right⟩
  let b := Module.finBasis K E
  let Φ := extend (L := L) ((Algebra.ofId K L).mapMatrix.comp val)
  have coord (k) : traceLinearMap δ L L ∘ₗ Φ.toLinearMap ∘ₗ .mulLeft L (1 ⊗ₜ t.dualBasis nd b k) =
      (b.baseChange L).coord k := (b.baseChange L).ext fun l => by
    have := congrArg (algebraMap K L) (t.apply_dualBasis_left nd b k l)
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simpa [t, Φ, trace, -map_mul] using this
  have := IsArtinianRing.of_finite L (L ⊗[K] E)
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  intro x hx
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := L ⊗[K] E)
  refine (b.baseChange L).forall_coord_eq_zero_iff.1 fun k => ?_
  have : IsNilpotent (1 ⊗ₜ t.dualBasis nd b k * x) :=
    ⟨n, by simpa [hn] using Ideal.pow_mem_pow (Ideal.mul_mem_left _ (1 ⊗ₜ t.dualBasis nd b k) hx) n⟩
  exact (LinearMap.congr_fun (coord k) x).symm.trans (isNilpotent_trace_of_isNilpotent (this.map Φ)).eq_zero

theorem exists_constituent [IsAlgClosed L] {y : δ → L} (hy : y ≠ 0) :
    ∃ (n : ℕ) (_ : NeZero n) (α : E →ₐ[K] Matrix (Fin n) (Fin n) L), Submodule.span L (Set.range α) = ⊤ ∧
      (∃ i q, q *ᵥ y ≠ 0 ∧ ∀ x, Summand ((val x).map (algebraMap K L)) (α x) i q) ∧
      ∀ (Λ ι : Type) [Field Λ] [Algebra K Λ] [Algebra L Λ] [IsScalarTower K L Λ] [Fintype ι] [DecidableEq ι]
        (φ : E →ₐ[K] Matrix ι ι Λ), LinearIndependent Λ (fun k => φ (Module.finBasis K E k)) →
        ∃ i q, ∀ x, Summand (φ x) ((α x).map (algebraMap L Λ)) i q := by
  have := semisimple_baseChange (L := L) val inj
  obtain ⟨m, n, pos, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed L (L ⊗[K] E)
  let α (k) : E →ₐ[K] Matrix (Fin (n k)) (Fin (n k)) L :=
    (((Pi.evalAlgHom L _ k).comp e.toAlgHom).restrictScalars K).comp Algebra.TensorProduct.includeRight
  have key (k) (Λ ι : Type) [Field Λ] [Algebra K Λ] [Algebra L Λ] [IsScalarTower K L Λ] [Fintype ι] [DecidableEq ι]
      (φ : E →ₐ[K] Matrix ι ι Λ) {y} (h : extend φ (e.symm (Pi.single k 1)) *ᵥ y ≠ 0) :
      ∃ i q, q *ᵥ y ≠ 0 ∧ ∀ x, Summand (φ x) ((α k x).map (algebraMap L Λ)) i q := by
    let Φ := (extend (L := L) φ).comp e.symm.toAlgHom
    obtain ⟨i, q, a, b⟩ := exists_summand (Φ.toLinearMap ∘ₗ .single L (fun k => Matrix (Fin (n k)) (Fin (n k)) L) k)
      (fun x z => (map_mul Φ _ _).symm.trans (congrArg Φ (Pi.single_mul _ _ _).symm)) h
    refine ⟨i, q, a, fun x => ?_⟩
    rw [show φ x = Φ (e (1 ⊗ₜ x)) by simp [Φ]]
    exact b _ _ (fun z => (map_mul Φ _ _).symm.trans (congrArg Φ (Pi.single_mul_right _).symm))
      fun z => (map_mul Φ _ _).symm.trans (congrArg Φ (Pi.single_mul_left _).symm)
  obtain ⟨k, -, h⟩ : ∃ k ∈ Finset.univ,
      extend ((Algebra.ofId K L).mapMatrix.comp val) (e.symm (Pi.single k 1)) *ᵥ y ≠ 0 := by
    refine Finset.exists_ne_zero_of_sum_ne_zero ?_
    rwa [← sum_mulVec, ← map_sum, ← map_sum, show ∑ k, Pi.single k 1 = (1 : ∀ k, Matrix (Fin (n k)) (Fin (n k)) L) from
      Finset.univ_sum_single _, map_one, map_one, one_mulVec]
  refine ⟨n k, pos k, α k, eq_top_iff.2 fun z _ => ?_, key k L δ _ h, fun Λ ι _ _ _ _ _ _ φ ind => ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, e x k = z := ⟨e.symm (Pi.single k z), by simp⟩
    induction x with
    | tmul c x =>
      rw [tmul_eq_smul_one_tmul, map_smul]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨x, rfl⟩)
    | add x z a b => rw [map_add]; exact add_mem (a trivial) (b trivial)
  · have i : Function.Injective (extend (L := L) φ) :=
      (extend (L := L) φ).toLinearMap.injective_of_linearIndependent ((Module.finBasis K E).baseChange L).span_eq
        (by simpa [Function.comp_def] using ind.restrict_scalars' L)
    obtain ⟨y, h⟩ : ∃ y, extend φ (e.symm (Pi.single k 1)) *ᵥ y ≠ 0 := by
      by_contra! z
      have : e.symm (Pi.single k 1) = 0 := i (by rw [map_zero]; exact ext_iff_mulVec.2 (by simpa using z))
      simp at this
    obtain ⟨i, q, -, s⟩ := key k Λ ι φ h
    exact ⟨i, q, s⟩

end

theorem aeval_idempotent {A : Type} [Ring A] [Algebra Λ A] {e : A} (h : e * e = e) (P : Λ[X]) :
    aeval e P = P.eval 0 • (1 - e) + P.eval 1 • e := by
  induction P using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one, smul_sub]
  | add P Q a b => simp only [map_add, a, b, eval_add, add_smul]; abel
  | monomial n a k => rw [pow_succ, ← mul_assoc, map_mul, k]; simp [add_mul, sub_mul, h]

open IsLocalRing in
theorem exists_lift {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] (split : ∀ P : O[X], P.Monic → P.Splits)
    {u : Matrix ι ι O} {i₀ : Matrix ι κ (ResidueField O)} {q₀ : Matrix κ ι (ResidueField O)} (one : q₀ * i₀ = 1)
    (hu : u.map (residue O) = i₀ * q₀) : ∃ (i : Matrix ι κ O) (q : Matrix κ ι O), i.map (residue O) = i₀ ∧
      q.map (residue O) = q₀ ∧ q * i = 1 ∧ ∃ P : O[X], i * q = aeval u P := by
  classical
  have id : i₀ * q₀ * (i₀ * q₀) = i₀ * q₀ := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc q₀, one, Matrix.one_mul]
  obtain ⟨P, ie, re⟩ : ∃ P : O[X], aeval u P * aeval u P = aeval u P ∧ (aeval u P).map (residue O) = i₀ * q₀ := by
    let s := 0 ::ₘ 1 ::ₘ u.charpoly.roots
    let P := ((s.filter (residue O · = 0)).map (X - C ·)).prod
    let Q := ((s.filter (¬ residue O · = 0)).map (X - C ·)).prod
    have z : aeval u (P * Q) = 0 := by
      rw [← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
      simp [s, ← (split _ u.charpoly_monic).eq_prod_roots_of_monic u.charpoly_monic, aeval_self_charpoly]
    obtain ⟨a, b, e⟩ : IsCoprime P Q := by
      refine Multiset.prod_induction (IsCoprime · Q) _ (fun _ _ => .mul_left) isCoprime_one_left
        (Multiset.forall_mem_map_iff.2 fun x hx => Multiset.prod_induction _ _ (fun _ _ => .mul_right) isCoprime_one_right
        (Multiset.forall_mem_map_iff.2 fun y hy => isCoprime_X_sub_C_of_isUnit_sub ?_))
      rw [← residue_ne_zero_iff_isUnit, map_sub, (Multiset.mem_filter.1 hx).2, zero_sub, neg_ne_zero]
      exact (Multiset.mem_filter.1 hy).2
    have e0 : (a * P).eval 0 = 0 := by simp [P, s]
    have e1 : (a * P).eval 1 = 1 := by rw [eq_sub_of_add_eq e]; simp [Q, s]
    refine ⟨a * P, ?_, ?_⟩
    · rw [← map_mul, show a * P * (a * P) = a * P - a * b * (P * Q) by linear_combination a * P * e, map_sub,
        map_mul _ (a * b), z, mul_zero, sub_zero]
    · refine (map_aeval_eq_aeval_map (φ := residue O) (ψ := (residue O).mapMatrix) ?_ (a * P) u).trans ?_
      · ext c x y; by_cases k : x = y <;> simp [algebraMap_matrix_apply, k]
      · rw [RingHom.mapMatrix_apply, hu, aeval_idempotent id, eval_zero_map, eval_one_map, e0, e1]; simp
  generalize he : aeval u P = e at ie re
  have unit {α : Type} [Fintype α] [DecidableEq α] {w : Matrix α α O} (h : w.map (residue O) = 1) : IsUnit w := by
    rw [isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply, h]; simp
  have sur {α β : Type} (w : Matrix α β (ResidueField O)) : ∃ z : Matrix α β O, z.map (residue O) = w :=
    ⟨w.map (Function.surjInv residue_surjective), by ext; exact Function.surjInv_eq _ _⟩
  obtain ⟨i, hi, ei⟩ : ∃ i : Matrix ι κ O, i.map (residue O) = i₀ ∧ e * i = i := by
    obtain ⟨i, h⟩ := sur i₀
    exact ⟨e * i, by rw [Matrix.map_mul, re, h, Matrix.mul_assoc, one, Matrix.mul_one], by rw [← Matrix.mul_assoc, ie]⟩
  obtain ⟨q, hq, eq, o⟩ : ∃ q : Matrix κ ι O, q.map (residue O) = q₀ ∧ q * e = q ∧ q * i = 1 := by
    obtain ⟨q, h⟩ := sur q₀
    have k : (q * i).map (residue O) = 1 := by rw [Matrix.map_mul, h, hi, one]
    obtain ⟨w, hw⟩ := (unit k).exists_left_inv
    have l := congrArg (·.map (residue O)) hw
    simp only [Matrix.map_mul (L := w), k, Matrix.mul_one, Matrix.map_one _ (map_zero _) (map_one _)] at l
    refine ⟨w * q * e, ?_, by rw [Matrix.mul_assoc, ie], by rw [Matrix.mul_assoc, ei, Matrix.mul_assoc, hw]⟩
    rw [Matrix.map_mul, Matrix.map_mul, l, h, re, Matrix.one_mul, ← Matrix.mul_assoc, one, Matrix.one_mul]
  refine ⟨i, q, hi, hq, o, P, he ▸ (unit (w := 1 - e + i * q) ?_).mul_left_cancel ?_⟩
  · rw [Matrix.map_add _ (map_add _), Matrix.map_sub _ (map_sub _), Matrix.map_mul, re, hi, hq]; simp
  · simp only [add_mul, sub_mul, one_mul, ie, ← Matrix.mul_assoc e, ei, Matrix.mul_assoc i, eq, ← Matrix.mul_assoc q, o,
      Matrix.one_mul, sub_self]

def defect {R : Type} [CommRing R] (A B : Matrix κ κ R) : R :=
  A.trace ^ Fintype.card κ * B.det - B.trace ^ Fintype.card κ * A.det

theorem map_defect {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (A B : Matrix κ κ R) :
    f (defect A B) = defect (A.map f) (B.map f) := by
  simp [defect, RingHom.map_det, AddMonoidHom.map_trace]

theorem defect_eq_zero {A B : Matrix κ κ Λ} (h : ∀ a b, B * single a b 1 * A = A * single a b 1 * B) : defect A B = 0 := by
  have : A.trace • B = B.trace • A := by
    ext x a
    simp only [Matrix.smul_apply, trace, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by simpa [mul_apply, single, ite_and, mul_comm] using congrFun₂ (h a b) x b
  rw [defect, ← det_smul, this, det_smul, sub_self]

end ShtukaTheory.Abelian.Twist
