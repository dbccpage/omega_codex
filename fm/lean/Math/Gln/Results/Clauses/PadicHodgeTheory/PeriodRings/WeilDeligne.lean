import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.SemistableInvariantsWeil

set_option autoImplicit false

noncomputable section

open TensorProduct Matrix PadicHodge

namespace MainClauses.ArithmeticGeometry.Ring

open WeilMatrix WeilConstants

variable {p : ℕ} [Fact p.Prime] {K L : PadicCoeffField p} {n : ℕ} {ρ : Γ p → GL (Fin n) (Qp p)}

namespace FontaineWeilDeligne

variable {B B' : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bst p)} {V : GL (Fin n) (Qp p ⊗[ℤ_[p]] Bst p)}
  {r r' : Γ p → Matrix (Fin n) (Fin n) (Qp p)} {N N' : Matrix (Fin n) (Fin n) (Qp p)} {τ : Γ p}

def lin (B : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bst p)) : (Fin n → Qp p) →ₗ[Qp p] Fin n → Qp p ⊗[ℤ_[p]] Bst p :=
  B.mulVecLin.restrictScalars (Qp p) ∘ₗ (Algebra.linearMap (Qp p) _).compLeft (Fin n)

theorem lin_eq (y) : lin B y = fun i => (B * up (Qp p ⊗[ℤ_[p]] Bst p) (replicateCol Unit y) :) i () := rfl

theorem lin_single (j) : lin B (Pi.single j 1) = fun i => B i j := by
  ext i
  change ∑ k, B i k * algebraMap (Qp p) _ (Pi.single (M := fun _ => Qp p) j 1 k) = _
  rw [Finset.sum_eq_single j (fun k _ h => by rw [Pi.single_eq_of_ne h, map_zero, mul_zero]) (by simp), Pi.single_eq_same, map_one, mul_one]

theorem lin_ext : (∀ y, lin B y = lin B' y) ↔ B = B' :=
  ⟨fun h => Matrix.ext fun i j => congrFun ((lin_single j).symm.trans ((h _).trans (lin_single j))) i, fun h _ => h ▸ rfl⟩

theorem lin_surj (f : (Fin n → Qp p) →ₗ[Qp p] Fin n → Qp p ⊗[ℤ_[p]] Bst p) : ∃ B, lin B = f :=
  ⟨.of fun i j => f (Pi.single j 1) i, (Pi.basisFun _ _).ext fun j => by rw [Pi.basisFun_apply, lin_single]; rfl⟩

theorem lin_mul (M : Matrix (Fin n) (Fin n) (Qp p)) (y) : lin B (M *ᵥ y) = lin (B * up _ M) y := by
  rw [lin_eq, lin_eq, replicateCol_mulVec, up_mul, Matrix.mul_assoc]

theorem lin_mono (y) : mono p _ n (lin B y) = lin (B.map tensorMonodromy) y := by
  rw [lin_eq (B := B.map tensorMonodromy), ← mul_up_D]; rfl

theorem phi_pow (k : ℕ) (d) : (semistableFrobenius p (Qp p) n ^ k) d = fun i => (tensorFrobenius (p := p) ^ k :) (d i) := by
  induction k generalizing d with
  | zero => rfl
  | succ k h => rw [pow_succ, pow_succ, Module.End.mul_apply, h]; rfl

theorem lin_phi (k : ℕ) (y) : (semistableFrobenius p (Qp p) n ^ k) (lin B y) = lin (B.map (tensorFrobenius (p := p) ^ k :)) y := by
  rw [phi_pow, lin_eq (B := B.map _), ← mul_up_map]; rfl

theorem lin_act (g y) : diagonalAction σS ρ g (lin B y) = lin (ac gal ρ g B) y := by
  rw [lin_eq (B := ac gal ρ g B), ← up_map (gal g), ← ac_mul]; rfl

theorem inv_iff {m : Type} {C : Matrix (Fin n) m (Qp p ⊗[ℤ_[p]] Bst p)} : IsInvariantMatrix gal ρ L C ↔ ∀ j, (fun i => C i j) ∈ FontaineDst L ρ := by
  simp only [D, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_apply]
  exact ⟨fun h j g hg => funext fun l => congrFun₂ (h g hg) l j, fun h g hg => Matrix.ext fun l j => congrFun (h j g hg) l⟩

theorem with_iff : IsFontaineWeilDeligneWith K ρ r N L τ (lin B) ↔
    Function.Injective (lin B) ∧ LinearMap.range (lin B) = stPart L ρ τ ∧ IsWeilDeligneMatrix gal tensorFrobenius tensorMonodromy ρ K B r N := by
  have a : (∀ y, mono p _ n (lin B y) = lin B (N *ᵥ y)) ↔ B.map tensorMonodromy = B * up _ N := by simp only [lin_mono, lin_mul]; exact lin_ext
  have c (g) (i j : ℕ) : (∀ y, (semistableFrobenius p _ n ^ j) (diagonalAction σS ρ g (lin B y)) = (semistableFrobenius p _ n ^ i) (lin B (r g *ᵥ y))) ↔
      (ac gal ρ g B).map (tensorFrobenius (p := p) ^ j :) = B.map (tensorFrobenius (p := p) ^ i :) * up _ (r g) := by
    simp only [lin_act, lin_mul, lin_phi, mul_up_map]; exact lin_ext
  exact ⟨fun h => ⟨h.1, h.2, a.1 h.3, fun g hg i j d => (c g i j).1 (h.4 g hg i j d)⟩,
    fun h => ⟨h.1, h.2.1, a.2 h.2.2.1, fun g hg i j d => (c g i j).2 (h.2.2.2 g hg i j d)⟩⟩

theorem basis_iff : IsWeilDeligneBasis K ρ r N ↔ ∃ (L : PadicCoeffField p) (V : GL (Fin n) _), K ≤ L ∧ FiniteDimensional ℚ_[p] L ∧ IsInvariantMatrix gal ρ L V.val ∧
    IsWeilDeligneMatrix gal tensorFrobenius tensorMonodromy ρ K V.val r N := by
  simp only [IsWeilDeligneBasis, ← AlgHom.coe_pow]
  exact exists₂_congr fun L V => and_congr_right' (and_congr_right' (and_congr_right' ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩))

theorem res (h : IsRep K ρ) (le : K ≤ L) (fin : FiniteDimensional ℚ_[p] L) : IsRep L ρ :=
  have k := IntermediateField.fixingSubgroup_antitone le
  ⟨fin, fun a ha c hc => h.mul a (k ha) c (k hc), h.continuous.mono k⟩

theorem exists_mul {T : Type} [CommRing T] [Algebra (Qp p) T] (V : GL (Fin n) T) (X : GL (Fin n) (Qp p)) :
    ∃ U : GL (Fin n) T, V.val * up T X.val = U.val := ⟨V * constantBasisChange X, rfl⟩

variable (b : Base p)
include b

theorem with_of (fin : FiniteDimensional ℚ_[p] L) (inv : IsInvariantMatrix gal ρ L V.val) (h : IsWeilDeligneMatrix gal tensorFrobenius tensorMonodromy ρ K V.val r N) (τ : Γ p) :
    ∃ f, IsFontaineWeilDeligneWith K ρ r N L τ f := by
  obtain ⟨e, he, id, part⟩ := exists_prim b fin τ
  refine ⟨lin (e • V.val), with_iff.2 ⟨fun y z k => ?_, Submodule.ext fun d => ?_, (setup b).smul fin he.fixed h⟩⟩
  · exact replicateCol_injective (ι := Unit) (cancel (W := V) ((setup b).ne he) (Matrix.ext fun i _ => congrFun k i))
  · rw [part]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨inv_iff.1 ((inv.smul he.fixed).mul_up (replicateCol Unit y)) (), ?_⟩
      rw [lin_eq, Matrix.smul_mul]
      exact funext fun i => (mul_assoc _ _ _).symm.trans (congrArg (· * _) id.eq)
    · rintro ⟨mem, fix⟩
      obtain ⟨M, hM⟩ := he.quot inv (B := replicateCol Unit d) (inv_iff.2 fun _ => mem)
      exact ⟨fun j => M j (), funext fun i => (congrFun₂ hM i ()).symm.trans (congrFun fix i)⟩

theorem unique (h : IsWeilDeligneBasis K ρ r N) (h' : IsWeilDeligneBasis K ρ r' N') : ∃ X : GL (Fin n) (Qp p), N' * X.val = X.val * N ∧
    ∀ g ∈ K.fixingSubgroup, ∀ i j, HasDegree g i j → r' g * X.val = X.val * r g := by
  obtain ⟨L, V, -, _, inv, h⟩ := basis_iff.1 h
  obtain ⟨L', V', -, _, inv', h'⟩ := basis_iff.1 h'
  obtain ⟨e, he, -⟩ := exists_prim b (L := L ⊔ L') inferInstance 1
  exact (setup b).unique he (inv.mono le_sup_left) (inv'.mono le_sup_right) h h'

variable (s : St_basis p) (rep : IsRep K ρ)
include s rep

theorem to_basis (h : IsFontaineWeilDeligne K ρ r N) : IsWeilDeligneBasis K ρ r N := by
  obtain ⟨L, τ, f, split, h⟩ := h
  obtain ⟨B, rfl⟩ := lin_surj f
  obtain ⟨inj, range, h⟩ := with_iff.1 h
  obtain ⟨e, he, -, part⟩ := exists_prim b split.finite τ
  obtain ⟨V, inv⟩ := (s n L ρ (res rep split.le split.finite)).2.1.1 split.semistable
  have col (j) := (part n ρ _).1 (range.le ⟨_, lin_single j⟩)
  obtain ⟨M, hM⟩ := he.quot (W := V) inv (inv_iff.2 fun j => (col j).1)
  rw [show e • B = B from Matrix.ext fun i j => congrFun (col j).2 i] at hM
  obtain ⟨M, rfl⟩ : IsUnit M := mulVec_injective_iff_isUnit.1 fun y z k => inj (by rw [hM, ← lin_mul, ← lin_mul, k])
  obtain ⟨V', eq⟩ := exists_mul V M
  have inv' := IsInvariantMatrix.mul_up (σ := gal) inv M.val
  rw [hM, Matrix.smul_mul, eq] at h
  rw [eq] at inv'
  obtain ⟨U, k⟩ := (setup b).spread he inv' h
  exact basis_iff.2 ⟨L, U, split.le, split.finite, k⟩

theorem exists_basis (split : IsSplitting K ρ L) :
    ∃ r N, ∃ V : GL (Fin n) _, IsInvariantMatrix gal ρ L V.val ∧ IsWeilDeligneMatrix gal tensorFrobenius tensorMonodromy ρ K V.val r N := by
  obtain ⟨e, he, -⟩ := exists_prim b split.finite 1
  obtain ⟨V, inv⟩ := (s n L ρ (res rep split.le split.finite)).2.1.1 split.semistable
  obtain ⟨r, N, h⟩ := (setup b).exists (V := V) he rep split.le split.normal inv
  exact ⟨r, N, (setup b).spread (V := V) he inv h⟩

theorem of_basis (h : IsWeilDeligneBasis K ρ r N) (τ : Γ p) (split : IsSplitting K ρ L) : ∃ f, IsFontaineWeilDeligneWith K ρ r N L τ f := by
  obtain ⟨r', N', V, inv, h'⟩ := exists_basis b s rep split
  obtain ⟨X, a, c⟩ := unique b h (basis_iff.2 ⟨L, V, split.le, split.finite, inv, h'⟩)
  obtain ⟨V', eq⟩ := exists_mul V X
  have inv' := inv.mul_up X.val
  have k := h'.conj a c
  rw [eq] at inv' k
  exact with_of b split.finite inv' k τ

omit b in
theorem exists_splitting (h : IsWeilDeligneBasis K ρ r N) : ∃ L, IsSplitting K ρ L := by
  obtain ⟨L, V, le, fin, inv, -⟩ := basis_iff.1 h
  have le' := IntermediateField.le_normalClosure L
  have fin' : FiniteDimensional ℚ_[p] (IntermediateField.normalClosure ℚ_[p] L (Qp p)) := inferInstance
  exact ⟨_, le.trans le', fin', fun g _ a ha => IntermediateField.normal_iff_forall_map_le'.1 inferInstance g ⟨a, ha, rfl⟩,
    (s n _ ρ (res rep (le.trans le') fin')).2.1.2 ⟨V, inv.mono le'⟩⟩

end FontaineWeilDeligne

open FontaineWeilDeligne in
theorem weilDeligne (b : Base p) (s : St_basis p)
    (A : ∀ (n : ℕ) (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p)), IsRep K ρ → Admissibility K ρ)
    (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p)) (h : IsRep K ρ) : WeilDeligne K ρ where
  exists_iff := (A n K ρ h).monodromy.1.trans ⟨fun ⟨L, split⟩ =>
    let ⟨r, N, _, inv, k⟩ := exists_basis b s h split
    ⟨r, N, L, 1, (with_of b split.finite inv k 1).imp fun _ k => ⟨split, k⟩⟩, fun ⟨_, _, L, _, _, split, _⟩ => ⟨L, split⟩⟩
  choices r N k L τ := of_basis b s h (to_basis b s h k) τ
  agrees r N := Iff.trans ⟨fun k => ⟨h, to_basis b s h k⟩, fun k =>
    let ⟨L, split⟩ := exists_splitting s h k.2
    ⟨L, 1, (of_basis b s h k.2 1 split).imp fun _ k => ⟨split, k⟩⟩⟩ (b.words.wd n K ρ r N).symm
  unique r N r' N' k k' := (unique b (to_basis b s h k) (to_basis b s h k')).imp fun _ e => ⟨e.1.symm, fun g hg i j d => (e.2 g hg i j d).symm⟩
  laws r N k := by
    obtain ⟨L, V, le, fin, inv, w⟩ := basis_iff.1 (to_basis b s h k)
    refine ⟨?_, Filter.Eventually.mono (L.fixingSubgroup_isOpen.mem_nhds L.fixingSubgroup.one_mem) fun g hg d =>
      ((setup b).inertia w (IntermediateField.fixingSubgroup_antitone le hg) d).2 (inv g hg), (setup b).laws h w⟩
    obtain ⟨L, τ, f, split, k⟩ := k
    obtain ⟨m, hm⟩ := (A n L ρ (res h split.le split.finite)).isocrystal.2.2.2.2
    have pw (m : ℕ) (y) : (mono p _ n ^ m) (f y) = f ((N ^ m) *ᵥ y) := by
      induction m with
      | zero => rw [pow_zero, pow_zero, one_mulVec]; rfl
      | succ m ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih, k.mono_eq, mulVec_mulVec]
    refine ⟨m, mulVec_injective (funext fun y => k.injective ?_)⟩
    rw [← pw, zero_mulVec, map_zero]
    exact hm (k.range_eq.le ⟨y, rfl⟩).1
  semistable r N k := by
    obtain ⟨L, V, le, fin, inv, w⟩ := basis_iff.1 (to_basis b s h k)
    refine ⟨(s n K ρ h).2.1.trans ⟨fun ⟨U, hU⟩ g hg d => ((setup b).inertia w hg d).2 ?_,
      fun k => descent b h fin le inv fun g hg d => ((setup b).inertia w hg d).1 (k g hg d)⟩,
      (A n K ρ h).crystalline.2.2.trans (and_congr_right fun st => ⟨fun k => ?_, fun k d hd => ?_⟩)⟩
    · obtain ⟨C, e, fix⟩ := (IsInvariantMatrix.mono (σ := gal) hU le).quot inv
      rw [e, ac_mul, show ac gal ρ g U.val = U.val from hU g hg]
      exact congrArg _ (Matrix.ext fun i j => (setup b).frob L fin _ (fix i j) g 0 0 d)
    · obtain ⟨U, hU⟩ := (s n K ρ h).2.1.1 st
      obtain ⟨C, e, fix⟩ := (IsInvariantMatrix.mono (σ := gal) hU le).quot inv
      refine (setup b).cancel' (W := V) 0 ?_
      have z : U.val.map tensorMonodromy = 0 := Matrix.ext fun i j => congrFun (k (inv_iff.1 hU j)) i
      rw [map_zero_pow, ← w.mono, up, Matrix.map_zero _ (map_zero _), mul_zero, e, (setup b).mul_D fin _ fix, z, zero_mul]
    · obtain ⟨C, e, fix⟩ := inv.quot ((inv_iff (C := replicateCol Unit d)).2 (fun _ => hd) |>.mono le)
      have := congrArg (Matrix.map · tensorMonodromy) e
      beta_reduce at this
      rw [(setup b).mul_D fin _ fix, w.mono, k, up, Matrix.map_zero _ (map_zero _), mul_zero, Matrix.zero_mul] at this
      exact funext fun i => congrFun₂ this i ()

end MainClauses.ArithmeticGeometry.Ring
