import Gln.Results.Clauses.GaloisRepresentations.LGroup.Statement
import Gln.Results.Clauses.GaloisRepresentations.LGroup.SquaresLinearAlgebra
import Gln.Results.Clauses.AutomorphicForms.Functoriality.FormalProperties
import Gln.Results.Clauses.AutomorphicForms.Functoriality.PowerEigenvalues
import Gln.Results.Clauses.AutomorphicForms.Functoriality.SymmetricExteriorAdjoint
import Gln.Results.Clauses.AutomorphicForms.Functoriality.AlgebraicSemisimplicity
import Gln.Results.Clauses.AutomorphicForms.Functoriality.CentralWeights
import Gln.Results.Clauses.AutomorphicForms.Functoriality.CompactForm
import Gln.Results.Clauses.AutomorphicForms.Transfer.GlobalParameter
import Gln.Reciprocity.FontaineMazur.Character.Pole.PoleOrderImplication

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob dualI satI)
namespace SymmetricExteriorSquares

variable {k : Fld} [NumberField k] {n m : ℕ} {r : GL (Fin n) ℂ →* GL (Fin m) ℂ} {A Y : Isob k} {ε : ℤˣ}

theorem roots_frobenius {D : Datum} (W : WeilFacts D) {ρ : D.Z → LocalLanglandsTheory.Mat n} (r : D.IsRep (inc k) ρ) {v : AutomorphicTensorProduct.Pl k} {a : Multiset ℂ} (h : D.Unr (inc k) ρ v a)
    {p : Nat.Primes} {x : D.Z} {σ : GQ} (w : D.Weil (inc k) v p x σ (-1)) : (ρ (D.loc p x σ 1)).charpoly.roots = a := by
  have pw (m : ℕ) : D.Weil (inc k) v p x (σ ^ m) (-m) ∧ ρ (D.loc p x (σ ^ m) 1) = ρ (D.loc p x σ 1) ^ m := by
    induction m with
    | zero => exact ⟨⟨w.1, fun _ => rfl, by simpa using WeilAux.deg_one⟩, by rw [pow_zero, pow_zero, W.one, r.one]⟩
    | succ m ih =>
      have i := W.inW k _ _ _ _ _ _ ih.1
      have j := W.inW k _ _ _ _ _ _ w
      have d := WeilAux.deg_mul ih.1.2.2 w.2.2
      have e := W.mul p x _ _ 1 1 i.1 j.1
      rw [mul_one] at e
      rw [pow_succ, pow_succ, e, r.mul _ _ (i.2 1) (j.2 1), ih.2, Nat.cast_succ, neg_add]
      exact ⟨⟨w.1, fun b => (congrArg (σ ^ m) (w.2.1 b)).trans (ih.1.2.1 b), d⟩, rfl⟩
  refine AutomorphicRepresentationsGL.psum_inj fun m => ?_
  rw [← h p x _ m 1 (pw m).1, (pw m).2, Matrix.trace_eq_sum_roots_charpoly, Projector.Image.roots_pow]

theorem square (h : IsSquare ε r) : IsAlgebraic r ∧ IsModel ((ε : ℤ) : ℂ) r := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have s : IsSymmetricPower 2 r := (if_pos rfl).mp h
    exact ⟨((examples n 2).1.2 m r s).2.1, by simpa using symmetric s⟩
  · have s : IsExteriorPower 2 r := (if_neg (by decide)).mp h
    exact ⟨((examples n 2).2.1.2 m r s).2.1, by simpa using exterior s⟩

theorem factors {B Y' : Isob k} (h : IsProduct A B (Y + Y')) :
    (∀ v, ParameterLFactorInv (tensorParameterFinite A B v) = localLFactorInv Y v * localLFactorInv Y' v ∧ epsPsi (ptV k v) (psi (ptV k v)) (tensorParameterFinite A B v) = localEpsilonFactor Y v * localEpsilonFactor Y' v) ∧
    pairArchimedeanLFactorInv A B = inverseArchimedeanLFactor Y * inverseArchimedeanLFactor Y' ∧ pairEpsInf A B = epsInf Y * epsInf Y' := by
  refine ⟨fun v => ⟨funext fun s => ?_, funext fun s => ?_⟩, funext fun s => .trans (b := inverseArchimedeanLFactor (Y + Y') s) ?_ ?_, .trans (b := epsInf (Y + Y')) ?_ ?_⟩
  · rw [← h.fin]
    show localLFactorInv (Y + Y') v s = localLFactorInv Y v s * localLFactorInv Y' v s
    rw [(Loc.prods _ v s).1, Multiset.map_add, Multiset.prod_add, ← (Loc.prods _ v s).1, ← (Loc.prods _ v s).1]
  · rw [← h.fin]
    show localEpsilonFactor (Y + Y') v s = localEpsilonFactor Y v s * localEpsilonFactor Y' v s
    rw [(Loc.prods _ v s).2.2, Multiset.map_add, Multiset.prod_add, ← (Loc.prods _ v s).2.2, ← (Loc.prods _ v s).2.2]
  · simp only [pairArchimedeanLFactorInv, ← h.real, ← h.complex]
    rfl
  · rw [Pi.mul_apply, ← LocalLanglandsTheory.Arch.prod_inv_gammaReal_shifts_eq_linvInf, LocalLanglandsTheory.Arch.shifts_bind, Multiset.add_bind, ← LocalLanglandsTheory.Arch.shifts_bind, ← LocalLanglandsTheory.Arch.shifts_bind, Multiset.map_add, Multiset.prod_add,
      LocalLanglandsTheory.Arch.prod_inv_gammaReal_shifts_eq_linvInf, LocalLanglandsTheory.Arch.prod_inv_gammaReal_shifts_eq_linvInf]
  · simp only [pairEpsInf, ← h.real, ← h.complex]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ => congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => ?_)) rfl
    rcases a with ⟨a | a, x⟩ <;> rfl
  · rw [LocalLanglandsTheory.Arch.eps_prod, Multiset.map_add, Multiset.prod_add, ← LocalLanglandsTheory.Arch.eps_prod, ← LocalLanglandsTheory.Arch.eps_prod]

variable (lifts : AlgebraicLifts) (prods : Products) (po : Poles)

include prods po in
theorem count {B : Isob k} (h : IsProduct A B Y) (u : AutomorphicTensorProduct.Unit A) (u' : AutomorphicTensorProduct.Unit B) (τ : ℝ) :
    (poles Y).count τ = (A.map fun π => B.count (normTwist (-(τ * I)) (MainClauses.ArithmeticGeometry.contragredient π))).sum :=
  have p := ((prods k A).1 B).2 Y
  (po.2.2.2.1 k A B u u').2 Y ((p.2 h).2 u u') (p.1.1 h) τ

include lifts prods po in
theorem adjoint (rk : AutomorphicTensorProduct.rank A = n) (pos : 0 < n) (ad : IsAdjoint r) (y : IsLift r A Y) :
    IsProduct A (dualI A) (normPower k 0 ::ₘ Y) ∧ (AutomorphicTensorProduct.Unit A → (A.card = 1 ↔ 0 ∉ poles Y)) := by
  have p : IsProduct A (dualI A) (normPower k 0 ::ₘ Y) := by
    obtain ⟨G, h⟩ := Formal.exists_has rk
    refine (((prods k A).1 _).2 _).1.2 ?_
    filter_upwards [h, h.inv, (Formal.lift_iff h st_alg lifts ((examples n 0).2.2.2 m r ad).2.1 rk Y).1 y] with v a b c
    obtain ⟨α, e⟩ := System.exists_diagonal (G v).val
    have e := (congrArg Polynomial.roots e).trans (System.roots_diagonal α)
    have one : satI (normPower k 0 ::ₘ Y) v = 1 ::ₘ satI Y v :=
      (Multiset.cons_bind ..).trans ((congrArg (· + satI Y v) (LFunctionPoles.sat_normPower compatibilityPrerequisites_holds.inn.glob 0 v).2).trans (by rw [neg_zero, cpow_zero, Multiset.singleton_add]))
    show satI _ v = AutomorphicTensorProduct.tens (satI A v) (satI (dualI A) v)
    rw [one, ← a, ← b, ← c, (eigenvalues st_alg examples n m 0 r _ α e).2.2 ad pos, DualFunctionalEquation.roots_inv (G v).inv_mul, e]
    change ((Finset.univ.val : Multiset (Fin n)).bind fun i => (Finset.univ.val : Multiset (Fin n)).map (Prod.mk i)).map _ = _
    simp only [AutomorphicTensorProduct.tens, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, div_eq_mul_inv]
  refine ⟨p, fun u => ?_⟩
  have c := count prods po p u (BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual u) 0
  have d (π) : (dualI A).count (MainClauses.ArithmeticGeometry.contragredient π) = A.count π := Multiset.count_map_eq_count' MainClauses.ArithmeticGeometry.contragredient A (Function.Involutive.injective LFunctionPoles.dual_dual) π
  rw [← Multiset.count_eq_zero, LFunctionPoles.count_poles]
  rw [LFunctionPoles.count_poles] at c
  simp only [ofReal_zero, zero_mul, neg_zero, LFunctionPoles.twist_zero, Multiset.count_cons_self, d] at c ⊢
  constructor
  · intro one
    obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 one
    simpa using c
  · intro z
    have le := Multiset.card_nsmul_le_sum (s := A.map fun π => A.count π) (a := 1) fun x m => by
      obtain ⟨π, m', rfl⟩ := Multiset.mem_map.1 m
      exact Multiset.one_le_count_iff_mem.2 m'
    have ne := Multiset.card_pos.2 (GlobalCorrespondence₂.rank_pos.1 (rk ▸ pos))
    rw [Multiset.card_map, smul_eq_mul, mul_one, ← c] at le
    omega

include lifts in
theorem pole_iff {D : Datum} (B : Base D) {ρ : D.Z → LocalLanglandsTheory.Mat n} (a : IsAttachedParameter A D ρ) (alg : IsAlgebraic r) (y : IsLift r A Y) {u : Transfer.Grp D k →* Lift.U n}
    (cu : Continuous u) (e : ∀ z : Transfer.Grp D k, ρ z = (u z).val) : 0 ∈ poles Y ↔ ∃ x ≠ 0, ∀ z, (r (Unitary.toUnits (u z))).val *ᵥ x = (1 : ℂ) • x := by
  have := compact_unitary n
  obtain ⟨r₀, T, c, t⟩ := (st_blocks (Lift.U n) m (r.comp Unitary.toUnits)
    ((Std.continuous_of_val (continuous_matrix fun p q => SatoTateMaximalCompact.ZariskiClosure.continuous _ (alg p q))).comp (Std.continuous_of_val continuous_subtype_val))).1
  have t (g) : (r (Unitary.toUnits g)).val = T.val * (r₀ g).val * T⁻¹.val := congrArg Units.val (t g)
  obtain ⟨R, i, e'⟩ := FunctorialityConsequences.isRep B k (r₀.comp u) (c.comp cu)
  obtain ⟨X, b⟩ := (B.lawsA k).aut m R i
  have L := lifts k n m r A alg ((B.lawsA k).dim _ _ _ a).symm
  obtain rfl : X = Y := by
    refine L.2.2.2.1.unique ((L.2.2.2.2 X).1.2 ((a.2.2.and b.2.2).mono fun v c g h => ?_)) y
    obtain ⟨p, x, σ, w⟩ := B.weil.ex k (inc k) v (-1)
    have z := (Transfer.Global.mem B _).1 ((B.weil.inW k _ _ _ _ _ _ w).2 1)
    rw [← roots_frobenius B.weil a.2.1 c.1 w, e ⟨_, z⟩] at h
    rw [← roots_frobenius B.weil i c.2 w, e' ⟨_, z⟩, st_alg.charpoly n m r g (Unitary.toUnits (u ⟨_, z⟩)) alg (Eigen.charpoly_ext h), t, charpoly_mul_comm,
      Units.inv_mul_cancel_left]
    rfl
  have nu : Transfer.IsNorm D k (-((0 : ℝ) * I)) 1 := ⟨continuous_const, fun _ => norm_one, fun p x s z σ _ _ => by simp [nrm]⟩
  rw [← Multiset.one_le_count_iff_mem, Transfer.Global.count_eq B b e' nu, Transfer.multiplicity, Submodule.one_le_finrank_iff, Submodule.ne_bot_iff]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, MonoidHom.one_apply, one_smul, one_mulVec, sub_eq_zero, t, MonoidHom.comp_apply]
  constructor
  · rintro ⟨x, h, ne⟩
    refine ⟨T.val *ᵥ x, fun z => ne ?_, fun z => by rw [mulVec_mulVec, Units.inv_mul_cancel_right, ← mulVec_mulVec, h]⟩
    rw [← one_mulVec x, ← T.inv_mul, ← mulVec_mulVec, z, mulVec_zero]
  · rintro ⟨x, ne, h⟩
    refine ⟨T⁻¹.val *ᵥ x, fun z => ?_, fun z => ne ?_⟩
    · conv_rhs => rw [← h z]
      rw [mulVec_mulVec, mulVec_mulVec, mul_assoc, Units.inv_mul_cancel_left]
    · rw [← one_mulVec x, ← T.mul_inv, ← mulVec_mulVec, z, mulVec_zero]

include lifts in
theorem sign_iff {D : Datum} (B : Base D) {ρ : D.Z → LocalLanglandsTheory.Mat n} (a : IsAttachedParameter A D ρ) (one : A.card = 1) (h : IsSquare ε r) (y : IsLift r A Y) :
    0 ∈ poles Y ↔ HasSign D k ρ 1 ε := by
  obtain ⟨u, cu, e⟩ := Transfer.Global.exists_hom B a.2.1
  have irr := (Transfer.Global.irred B e).1 ((GlobalCorrespondence₂.irr B a).1 one)
  rw [pole_iff lifts B a (square h).1 y cu e, (square h).2.eigen (fun z => Unitary.toUnits (u z)) fun _ => 1]
  simp only [Int.cast_smul_eq_zsmul]
  refine (form_iff (fun z => Unitary.toUnits (u z)) irr.1 irr.2 _ ε).trans (exists_congr fun J => and_congr_right fun _ => and_comm.trans ?_)
  simp only [one_smul, inv_one, mul_one, one_mul, a.2.1.one]
  refine and_congr_left fun _ => ⟨fun c g hg => ?_, fun c z => ?_⟩
  · rw [e ⟨g, (Transfer.Global.mem B g).1 hg⟩]
    exact c _
  · have := c z ((Transfer.Global.mem B _).2 z.2)
    rwa [e] at this

include po in
theorem tate_iff (co : ForPairs Composite) (rec : IsobaricReciprocity) {c : Qb ≃ₐ[k] AlgebraicClosure k} {ℓ : ℕ} [Fact ℓ.Prime] {σ} {ρ : Rep k ℓ n} (a : ℤ) (p : Corresponds c σ ρ A) (one : A.card = 1) (h : IsSquare ε r)
    (y : IsLift r A Y) : normPower k (-a) ∈ Y ↔ ∃ J, IsUnit J ∧ Jᵀ = (ε : ℤ) • J ∧ ∀ g, (ρ g).valᵀ * J * (ρ g).val = tateCharacter k ℓ a g • J := by
  obtain ⟨τ, e, q, -⟩ := co k c ℓ n σ ρ A p m r (square h).1
  have q := (q Y).2 y
  have irr := ((rec.2 k c ℓ σ).compatible n ρ A p.geometric p.semisimple p.weak).2.1.2 one
  obtain ⟨l, W, bot, top, min⟩ := FontaineMazurTheory.exists_series_minimal (stable := fun U : Submodule (PadicAlgCl ℓ) (Fin m → PadicAlgCl ℓ) => ∀ g, ∀ v ∈ U, (τ g).val *ᵥ v ∈ U) (fun _ _ _ => trivial) ⊥
  have fin : {i | i < l ∧ ∀ g, ∀ v ∈ W (i + 1), (τ g).val *ᵥ v - tateCharacter k ℓ a g • v ∈ W i}.Finite := (Set.finite_lt_nat l).subset fun _ => And.left
  rw [← Multiset.count_pos, (po.2.2.2.2 k ℓ σ m τ Y q.geometric.continuous q.algebraic q.weak).1 a l W bot top min, Set.ncard_pos fin, ← form_iff ρ irr.1 irr.2,
    map_tensor σ]
  refine (series_iff (fun g => (τ g).val) _ q.semisimple bot top min).trans ((map_vector σ _ _).trans ?_)
  have := (square h).2.eigen (fun g => GeneralLinearGroup.map σ.toRingHom (ρ g)) fun g => σ (tateCharacter k ℓ a g)
  simp only [← e, Int.cast_smul_eq_zsmul] at this
  exact this

end SymmetricExteriorSquares
open SymmetricExteriorSquares

theorem squares (ex : OperationsAndLiftsProperties) (tr : Transfers) (po : Poles) (rec : IsobaricReciprocity) : Squares := fun k _ n A rk => by
  have lifts := ex.2.1.2.2.2.2.1
  have prods := ex.1.2.2.1
  refine ⟨fun m r X => adjoint lifts prods po rk, fun m r Y h => ?_⟩
  have p : IsProduct A A (Y 1 + Y (-1)) := by
    have F := ex.2.2.2.2.1 k n
    have f := F _ _ A _ (square (h 1).1).1 rk (h 1).2
    obtain ⟨⟨t, e⟩, -, g, -⟩ := (F n (.id _) A A SatoTateMaximalCompact.ZariskiClosure.entry_mem rk f.1).2.2.2.2.2.1 n (.id _) A SatoTateMaximalCompact.ZariskiClosure.entry_mem f.1
    refine ((g t e).2 _).1 ((f.2.2.2.2.2.1 _ _ _ (square (h (-1)).1).1 (h (-1)).2).2.2.2 _ t (g t e).1 fun x => ?_)
    rw [e, charpoly_reindex]
    exact charpoly_square (by simpa using (square (h 1).1).2) (by simpa using (square (h (-1)).1).2) x
  obtain ⟨f1, f2, f3⟩ := factors p
  refine ⟨p, f1, f2, f3, ?_⟩
  rintro π rfl
  refine ⟨fun u => ?_, fun c ℓ _ σ ρ a ε q => tate_iff po ex.2.1.2.2.2.2.2.2.2 rec a q rfl (h ε).1 (h ε).2⟩
  have u : AutomorphicTensorProduct.Unit {π} := fun _ m => Multiset.mem_singleton.1 m ▸ u
  refine ⟨fun τ => ?_, fun z => ?_, fun D hD ρ ε i c => sign_iff lifts (Pairs.base hD) (GlobalCorrespondence₂.attached_of_compatible (Pairs.base hD) (localGlobal.2 D hD).1 u i c) rfl (h ε).1 (h ε).2⟩
  · have := count prods po p u u τ
    rw [Multiset.map_singleton, Multiset.sum_singleton, Multiset.count_singleton, LFunctionPoles.count_poles, Multiset.count_add] at this
    rw [LFunctionPoles.count_poles, LFunctionPoles.count_poles, this]
    exact if_congr eq_comm rfl rfl
  · subst rk
    obtain ⟨D, hD⟩ := tr.2.2.2.2.2.2.2.2.2.2.2.2.1
    have B := Pairs.base hD
    obtain ⟨ρ, a⟩ := (B.lawsA k).par _ u
    obtain ⟨J, j, -, t⟩ := (sign_iff lifts B a rfl (h (-1)).1 (h (-1)).2).1 z
    exact even_of_alternating j (by simpa [a.2.1.one] using t)

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
