import Gln.Results.AllFields.Covers.Steps
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.Main
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.SpecialRepresentation
import Gln.Results.Clauses.AutomorphicForms.Functoriality.AlgebraicLifts
import Gln.Results.Clauses.LFunctions.Growth.ExponentsAndPoles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Kronecker

noncomputable section
namespace MainClauses.ArithmeticGeometry.AllSums
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI dualI)
open Transfer (Grp IsBaseChange IsInduction)
open MainClauses.ArithmeticGeometry.Param (Iso)
namespace Core

variable {D : Datum} {k : Fld} [NumberField k] {n m : ℕ} {pos : D.Z → ℝ}

omit [NumberField k] in
theorem mat_coe (ρ : Rep D k n) (z : Grp D k) : mat ρ z = (ρ z).val := dite_eq_left z.2
omit [NumberField k] in
theorem mat_off (ρ : Rep D k n) {z} (h : z ∉ (Gal k).comap D.gal) : mat ρ z = 0 := dite_eq_right h
omit [NumberField k] in
theorem iso_coe {κ : Type} [Fintype κ] [DecidableEq κ] {ρ : Rep D k n} {F : D.Z → Matrix κ κ ℂ} (j : Iso (mat ρ) F) : Iso (fun g : Grp D k => (ρ g).val) fun g => F g := by
  simpa only [mat_coe] using j.comp fun g : Grp D k => g.1
omit [NumberField k] in
theorem conj_iff (ρ ρ' : Rep D k n) : (∃ a, ∀ z, ρ' z = a * ρ z * a⁻¹) ↔ Iso (mat ρ) (mat ρ') := by
  refine ⟨fun ⟨a, h⟩ => ⟨a⁻¹.val, a.val, a.inv_mul, a.mul_inv, fun z => ?_⟩, fun ⟨X, Y, a, b, c⟩ => ⟨⟨Y, X, b, a⟩, fun z => Units.ext ?_⟩⟩
  · by_cases j : z ∈ (Gal k).comap D.gal
    · rw [mat_coe ρ ⟨z, j⟩, mat_coe ρ' ⟨z, j⟩, h, ← Units.val_mul, ← Units.val_mul, mul_assoc, inv_mul_cancel_left]
    · rw [mat_off ρ j, mat_off ρ' j, Matrix.zero_mul, Matrix.mul_zero]
  · show (ρ' z).val = Y * (ρ z).val * X
    rw [← mat_coe, ← mat_coe, Matrix.mul_assoc, c, ← Matrix.mul_assoc, b, Matrix.one_mul]

theorem induct (P : Isob k → Prop) (add : ∀ A B, P A → P B → P (A + B)) (tw : ∀ A (x : ℝ), P A → P (A.map (normTwist x))) (un : ∀ A, AutomorphicTensorProduct.Unit A → P A) (A) : P A := by
  obtain ⟨s, f, x, u, rfl⟩ := FunctorialOperations.Std.decompose A
  exact Finset.sum_induction _ P add (un 0 fun _ m => (Multiset.notMem_zero _ m).elim) fun i _ => tw _ _ (un _ (u i))

theorem unitary_polar (r : Param.Rep D k n) : Polar ((Gal k).comap D.gal) pos (Param.mat r) :=
  ⟨0, _, Param.on_mat r, fun _ _ _ h => (h rfl).elim, 1, 1, one_mul _, one_mul _, fun g => by ext a b; simp⟩

theorem eventually_satake_normTwist_real (A : Isob k) (x : ℝ) : ∀ᶠ v in cofinite, satI (A.map (normTwist x)) v = (satI A v).map fun a => (SymplecticTransfer.qv v : ℂ) ^ (-(x : ℂ)) * a := by
  filter_upwards [Loc.sph_ae compatibilityPrerequisites_holds A, Loc.sph_ae compatibilityPrerequisites_holds (A.map (normTwist x))] with v s s'
  exact (Multiset.bind_map ..).trans (.trans (Multiset.bind_congr fun π j => AutomorphicTensorProduct.sat_twAbs compatibilityPrerequisites_holds.inn π.2 _ (s π j) (s' _ (Multiset.mem_map_of_mem _ j))) (Multiset.map_bind ..).symm)

variable (O : Param.OverField D k)
include O

theorem exists_unitary {A : Isob k} (u : AutomorphicTensorProduct.Unit A) (e : AutomorphicTensorProduct.rank A = n) : ∃ r : Param.Rep D k n, Param.IsParameter A r := by
  obtain ⟨f, h⟩ := (O.bijection n).sums
  obtain ⟨r, hr⟩ := Quot.exists_rep (f ⟨A, u, e⟩)
  exact ⟨r, (h ⟨A, u, e⟩ r).1 hr.symm⟩

theorem exists_sum (r : Param.Rep D k n) : ∃ A, Param.IsParameter A r := by
  obtain ⟨f, h⟩ := (O.bijection n).sums
  exact ⟨_, (h _ _).1 (f.apply_symm_apply _)⟩

theorem character_add {l : ℕ} {A B : Isob k} {a : Param.Rep D k n} {b : Param.Rep D k m} {c : Param.Rep D k l} (p : Param.IsParameter A a) (q : Param.IsParameter B b)
    (s : Param.IsParameter (A + B) c) (z) : (Param.mat c z).trace = (Param.mat a z).trace + (Param.mat b z).trace :=
  (((O.operations _ _ _ _ _ _ _ _ _ p q s).1.1 rfl).character z).trans (Param.character_sum ..)

theorem exists_character : ∃ χ : Isob k →+ (D.Z → ℂ), (∀ A z, z ∉ (Gal k).comap D.gal → χ A z = 0) ∧ (∀ A (x : ℝ) z, χ (A.map (normTwist x)) z = exp (x * pos z : ℝ) * χ A z) ∧
    ∀ n A (r : Param.Rep D k n), Param.IsParameter A r → ∀ z, χ A z = (Param.mat r z).trace := by
  choose r hr using fun (π : CF k) (u : π.f.Unitary) => exists_unitary O (Pairs.unit u) rfl
  choose τ y u e using fun π : CF k => Growth.exists_twist π
  let c (π : CF k) (z : D.Z) : ℂ := exp (y π * pos z : ℝ) * (Param.mat (r _ (u π)) z).trace
  have key {π : CF k} (h : π.f.Unitary) (x : ℝ) (z) : c (normTwist x π) z = exp (x * pos z : ℝ) * (Param.mat (r π h) z).trace := by
    have aux (π' : CF k) (h' : π'.f.Unitary) (x' : ℝ) (j : normTwist x π = normTwist x' π') :
        exp (x' * pos z : ℝ) * (Param.mat (r π' h') z).trace = exp (x * pos z : ℝ) * (Param.mat (r π h) z).trace := by
      obtain rfl := Growth.exponent_unique h h' j
      obtain rfl := Growth.twist_inj _ j
      rfl
    exact aux _ _ _ (e _)
  let χ : Isob k →+ (D.Z → ℂ) := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom c)
  have one (π) : χ {π} = c π := by simp [χ]
  refine ⟨χ, fun A z j => ?_, fun A x z => ?_, fun n A => ?_⟩
  · induction A using Multiset.induction_on with
    | empty => rfl
    | cons π A ih =>
      rw [← Multiset.singleton_add, map_add, Pi.add_apply, ih, one, add_zero]
      show _ * (Param.mat _ z).trace = 0
      rw [(Param.on_mat _).off z j, trace_zero, mul_zero]
  · induction A using Multiset.induction_on with
    | empty => exact (mul_zero _).symm
    | cons π A ih =>
      obtain ⟨π, t, h, rfl⟩ := Growth.exists_twist π
      rw [← Multiset.singleton_add, Multiset.map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, ih, Multiset.map_singleton, one, one, LFunctionPoles.twist_twist, ← ofReal_add, key h, key h,
        add_mul, ofReal_add, exp_add]
      ring
  · induction A using Multiset.induction_on generalizing n with
    | empty =>
      intro a p z
      obtain rfl : 0 = n := (O.bijection n).rank _ _ p
      rfl
    | cons π A ih =>
      intro a p z
      have h := p.1 π (Multiset.mem_cons_self ..)
      obtain ⟨b, q⟩ := exists_unitary O (A := A) (fun x j => p.1 x (Multiset.mem_cons_of_mem j)) rfl
      have := key h 0 z
      rw [ofReal_zero, LFunctionPoles.twist_zero, zero_mul, ofReal_zero, exp_zero, one_mul] at this
      rw [← Multiset.singleton_add] at p ⊢
      rw [map_add, Pi.add_apply, ih _ b q, one, this, character_add O (hr π h) q p]

end Core
open MainClauses.ArithmeticGeometry.AllSums.Core

theorem s_core : St_core := fun PL LO CH WD D pos h P k _ => by
  have O := globalCorrespondence.2.2 D h k
  have B := Pairs.base h
  obtain ⟨χ, off, tw, un⟩ := exists_character (pos := pos) O
  have blk {s} {d : Fin s → ℕ} {x : Fin s → ℝ} {r : ∀ i, Param.Rep D k (d i)} {f : Fin s → Isob k} (p : ∀ i, Param.IsParameter (f i) (r i)) {n} {ρ : Rep D k n}
      (j : Iso (mat ρ) (blocks pos x r)) : IsParameter (∑ i, (f i).map (normTwist (x i))) ρ ∧ ∀ z, χ (∑ i, (f i).map (normTwist (x i))) z = (mat ρ z).trace := by
    refine ⟨LO D pos P k n s d x r f ρ p ((PL.1 _ _ Unit _ _ _ P.add (PL.2 D k s d pos x r)).semisimple n _ ?_) j, fun z => ?_⟩
    · exact iso_coe j
    · rw [j.character, blocks, trace_blockDiagonal', map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [tw, un _ _ _ (p i), trace_smul, smul_eq_mul]
  have ex (A : Isob k) (n) (e : AutomorphicTensorProduct.rank A = n) : ∃ ρ : Rep D k n, IsParameter A ρ ∧ ∀ z, χ A z = (mat ρ z).trace := by
    obtain ⟨s, f, x, u, rfl⟩ := FunctorialOperations.Std.decompose A
    choose r p using fun i => exists_unitary O (u i) rfl
    obtain ⟨ρ, j⟩ := P.assemble k n s _ x r (by simpa only [FunctorialOperations.rank_sum, FunctorialOperations.rank_twist] using e)
    exact ⟨ρ, blk p j⟩
  have dec {n} {ρ : Rep D k n} (ss : IsSemisimple ρ.toMonoidHom) : Polar ((Gal k).comap D.gal) pos (mat ρ) ∧
      ∃ A, IsParameter A ρ ∧ (∀ z, χ A z = (mat ρ z).trace) ∧ AutomorphicTensorProduct.rank A = n ∧ (IsIrreducible ρ.toMonoidHom ↔ A.card = 1) := by
    obtain ⟨s, d, x, r, irr, one, j⟩ := P.decompose k n ρ ss
    choose f p using fun i => exists_sum O (r i)
    refine ⟨(PL.1 _ _ _ _ _ _ P.add (PL.2 D k s d pos x r)).congr _ j, _, (blk p j).1, (blk p j).2, ?_, one.trans (Eq.congr_left ?_)⟩
    · obtain ⟨X, Y, a, b, -⟩ := j
      have := Param.Deligne.card_eq a b
      simp only [Fintype.card_sigma, Fintype.card_fin] at this
      simp only [FunctorialOperations.rank_sum, FunctorialOperations.rank_twist, fun i => (O.bijection _).rank _ _ (p i), this]
    · have c (i) : (f i).card = 1 := ((GlobalCorrespondence₂.irr B (((O.bijection _).characters _ _).2.1 (p i))).trans
        (Transfer.Global.irred B (r := (r i).toMonoidHom) (Param.mat_coe (r i)))).2 (irr i)
      simp [Multiset.card_sum, c]
  have same {n n' A A'} {ρ : Rep D k n} {ρ' : Rep D k n'} (p : IsParameter A ρ) (p' : IsParameter A' ρ') (t : ∀ z, (mat ρ z).trace = (mat ρ' z).trace) : A = A' := by
    have aux (Q : Ideal (𝓞 Qb)) (j : Q.IsMaximal) : ∀ σ ∈ WW k Q, ∀ c, FunctorialOperations.characterAt A Q σ c = FunctorialOperations.characterAt A' Q σ c := by
      obtain ⟨q, y, rfl⟩ := B.weil.onto Q j
      exact fun σ w c => (CH D k _ _ _ p q y c j σ w).symm.trans ((t _).trans (CH D k _ _ _ p' q y c j σ w))
    exact FunctorialOperations.eq_of_characterAt fun v => aux _ (ptV k v).max
  have inj : Function.Injective χ := fun A A' e => by
    obtain ⟨ρ, p, t⟩ := ex A _ rfl
    obtain ⟨ρ', p', t'⟩ := ex A' _ rfl
    exact same p p' fun z => by rw [← t, ← t', e]
  have iff (n A) (ρ : Rep D k n) : IsParameter A ρ ↔ IsSemisimple ρ.toMonoidHom ∧ ∀ z, χ A z = (mat ρ z).trace := by
    refine ⟨fun p => ⟨p.1, ?_⟩, fun ⟨ss, t⟩ => ?_⟩
    · obtain ⟨A', p', t, -⟩ := (dec p.1).2
      rwa [same p p' fun _ => rfl]
    · obtain ⟨A', p', t', -⟩ := (dec ss).2
      rwa [inj (funext fun z => (t z).trans (t' z).symm)]
  have unr : ∀ A : Isob k, ∀ᶠ v in cofinite, ∀ p x σ (m : ℕ) c, D.Weil (inc k) v p x σ (-m) → χ A (D.loc p x σ c) = ((satI A v).map (· ^ m)).sum := by
    refine induct _ (fun A A' a a' => ?_) (fun A y a => ?_) fun A u => ?_
    · filter_upwards [a, a'] with v a a' p x σ m c w
      rw [map_add, Pi.add_apply, a p x σ m c w, a' p x σ m c w, satI, satI, satI, Multiset.add_bind, Multiset.map_add, Multiset.sum_add]
    · filter_upwards [a, eventually_satake_normTwist_real A y] with v a e p x σ m c w
      rw [tw, a p x σ m c w, e, P.frobenius k v p x σ c _ w, Multiset.map_map, ← Multiset.sum_map_mul_left]
      refine congrArg _ (Multiset.map_congr rfl fun b _ => ?_)
      rw [Function.comp_apply, mul_pow, cpow_def_of_ne_zero (ofReal_ne_zero.2 (SymplecticTransfer.residueCard_pos₃ v).ne'), ← exp_nat_mul, ← ofReal_log (SymplecticTransfer.residueCard_pos₃ v).le]
      refine congrArg (exp · * _) ?_
      rw [show RamanujanSelberg.q v = SymplecticTransfer.qv v from rfl]
      push_cast
      ring
    · obtain ⟨r, p⟩ := exists_unitary O u rfl
      exact (((O.bijection _).characters _ _).2.1 p).2.2.mono fun v a q x σ m c w => (un _ _ _ p _).trans (a q x σ m c w)
  have frob {n A} {ρ : Rep D k n} (p : IsParameter A ρ) : ∀ᶠ v in cofinite, D.Unr (inc k) (mat ρ) v (satI A v) :=
    (unr A).mono fun v a q x σ m c w => (((iff _ _ _).1 p).2 _).symm.trans (a q x σ m c w)
  refine ⟨⟨χ, inj, off, tw, un, iff, fun n ρ ss => (dec ss).1⟩, fun n => ?_⟩
  have iso {ρ ρ' : Rep D k n} (s : IsSemisimple ρ.toMonoidHom) (s' : IsSemisimple ρ'.toMonoidHom) (t : ∀ z, (mat ρ z).trace = (mat ρ' z).trace) : Iso (mat ρ) (mat ρ') :=
    ((PL.1 _ _ _ _ _ _ P.add (dec s).1).iso _ (dec s').1).2 fun z _ => t z
  have cls (ρ ρ' : {ρ : Rep D k n // IsSemisimple ρ.toMonoidHom}) : (Quot.mk _ ρ : Classes D k n) = Quot.mk _ ρ' ↔ Iso (mat ρ.1) (mat ρ'.1) :=
    ⟨fun e => iso ρ.2 ρ'.2 (congrFun (congrArg (Quot.lift (fun (r : {ρ : Rep D k n // IsSemisimple ρ.toMonoidHom}) z => (mat r.1 z).trace)
      fun a b j => funext ((conj_iff a.1 b.1).1 j).character) e)), fun j => Quot.sound ((conj_iff _ _).2 j)⟩
  have rk (A) (ρ : Rep D k n) (p : IsParameter A ρ) : AutomorphicTensorProduct.rank A = n ∧ (IsIrreducible ρ.toMonoidHom ↔ A.card = 1) := by
    obtain ⟨A', p', -, t⟩ := (dec p.1).2
    rwa [same p p' fun _ => rfl]
  have uni (A) (ρ : Rep D k n) (r : Param.Rep D k n) (j : Iso (mat ρ) (Param.mat r)) : IsParameter A ρ ↔ Param.IsParameter A r := by
    have back {A} (p : Param.IsParameter A r) : IsParameter A ρ := (iff _ _ _).2 ⟨(PL.1 _ _ Unit _ _ _ P.add (unitary_polar r)).semisimple n _
      (iso_coe j), fun z => (un _ _ _ p z).trans (j.character z).symm⟩
    obtain ⟨A', p'⟩ := exists_sum O r
    exact ⟨fun p => same (back p') p (fun _ => rfl) ▸ p', back⟩
  refine ⟨?_, fun A ρ p => (rk A ρ p).1, fun ρ => ⟨fun i => ?_, fun ⟨π, p⟩ => (rk _ ρ p).2.2 rfl⟩, fun ρ ρ' => ⟨(cls ρ ρ').trans (conj_iff _ _).symm, cls ρ ρ'⟩,
    fun A ρ => ⟨fun p => ⟨p.1, frob p⟩, fun ⟨ss, a⟩ => ?_⟩, fun A ρ => ⟨uni A ρ, fun p => ⟨fun u => ?_, fun ⟨r, j⟩ => ((uni A ρ r j).1 p).1⟩⟩,
    fun A ρ q x j p => WD D k n A ρ q x j p (PL.1 _ _ Unit _ _ _ P.add (dec p.1).1).matrix⟩
  · choose f p t using fun A : {A : Isob k // AutomorphicTensorProduct.rank A = n} => ex A.1 n A.2
    have e (A) (ρ : {ρ : Rep D k n // IsSemisimple ρ.toMonoidHom}) : (Quot.mk _ ⟨f A, (p A).1⟩ : Classes D k n) = Quot.mk _ ρ ↔ IsParameter A.1 ρ.1 := (cls _ _).trans
      ⟨fun j => (iff _ _ _).2 ⟨ρ.2, fun z => (t A z).trans (j.character z)⟩, fun q => iso (p A).1 ρ.2 fun z => (t A z).symm.trans (((iff _ _ _).1 q).2 z)⟩
    refine ⟨.ofBijective (fun A => Quot.mk _ ⟨f A, (p A).1⟩) ⟨fun A A' j => Subtype.ext (same ((e _ _).1 j) (p A') fun _ => rfl), ?_⟩, e⟩
    rintro ⟨ρ⟩
    obtain ⟨A, q, -, a, -⟩ := (dec ρ.2).2
    exact ⟨⟨A, a⟩, (e _ ρ).2 q⟩
  · have ss : IsSemisimple ρ.toMonoidHom := fun W st => by
      obtain rfl | rfl := i.2 W st
      · exact ⟨⊤, fun _ _ _ => trivial, isCompl_bot_top⟩
      · exact ⟨⊥, fun g v j => by rw [(Submodule.mem_bot ℂ).1 j, mulVec_zero]; exact zero_mem _, isCompl_top_bot⟩
    obtain ⟨A, q, -, -, a⟩ := (dec ss).2
    obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 (a.1 i)
    exact ⟨π, q⟩
  · obtain ⟨A', q, -⟩ := (dec ss).2
    rwa [AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k A A' ((a.and (frob q)).mono fun v j => LocalLanglandsTheory.Dict.unr_inj B.weil j.1 j.2)]
  · obtain ⟨r, q⟩ := exists_unitary O u (rk A ρ p).1
    exact ⟨r, ((PL.1 _ _ _ _ _ _ P.add (dec p.1).1).iso _ (unitary_polar r)).2 fun z _ => (((iff _ _ _).1 p).2 z).symm.trans (un _ _ _ q z)⟩

end MainClauses.ArithmeticGeometry.AllSums
