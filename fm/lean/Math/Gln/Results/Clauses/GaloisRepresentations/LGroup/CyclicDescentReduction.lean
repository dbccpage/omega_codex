import Gln.Results.Clauses.AutomorphicForms.Transfer.CyclicDescent
import Gln.Results.Clauses.AutomorphicForms.Transfer.GaloisExtensions
import Gln.Results.Clauses.LFunctions.Poles.NormCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations.Cyc
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory Transfer Transfer.Desc
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (CF Isob twI cf)
open BaseChangeAndInduction (cjI)
open MainClauses.ArithmeticGeometry.Lift.UnitaryBrauerNesbitt

section
variable {α : Type} {f : α → α}
theorem fixed_of_le {X : Multiset α} (h : X.map f ≤ X) : X.map f = X := Multiset.eq_of_le_of_card_le h (Multiset.card_map f X).ge

theorem of_minimal (P : Multiset α → Prop) (z : P 0) (add : ∀ X Y, P X → P Y → P (X + Y))
    (h : ∀ A : Multiset α, A ≠ 0 → A.map f = A → (∀ X ≤ A, X ≠ 0 → X.map f = X → X = A) → P A) (A : Multiset α) : A.map f = A → P A := by
  induction A using Multiset.strongInductionOn with
  | _ A ih =>
    intro e
    by_cases a : A = 0
    · exact a ▸ z
    by_cases m : ∀ X ≤ A, X ≠ 0 → X.map f = X → X = A
    · exact h A a e m
    push Not at m
    obtain ⟨X, l, x, e', n⟩ := m
    obtain ⟨Y, rfl⟩ := Multiset.le_iff_exists_add.1 l
    refine add X Y (ih X (lt_of_le_of_ne l n) e') (ih Y (lt_add_of_pos_left _ (pos_iff_ne_zero.2 x)) ?_)
    rwa [Multiset.map_add, e', add_right_inj] at e
end

variable {k K : Fld} [NumberField k] [NumberField K]

theorem of_unitary {f : CF k → CF k} (P : Isob k → Prop) (z : P 0) (add : ∀ X Y, P X → P Y → P (X + Y)) (tw : ∀ X (x : ℝ), P X → P (X.map (normTwist x)))
    (fu : ∀ π, π.f.Unitary → (f π).f.Unitary) (ft : ∀ c π, f (normTwist c π) = normTwist c (f π))
    (h : ∀ A : Isob k, AutomorphicTensorProduct.Unit A → A ≠ 0 → A.map f = A → (∀ Y : Isob k, Y.map f = Y → ∀ π ∈ Y, π ∈ A → A ≤ Y) → ∃ Y, P Y ∧ A ≤ Y ∧ AutomorphicTensorProduct.rank Y ≤ AutomorphicTensorProduct.rank A) :
    ∀ A : Isob k, A.map f = A → P A := by
  refine of_minimal P z add fun A a e m => ?_
  have cm (c) (X : Isob k) (x : X.map f = X) : (X.map (normTwist c)).map f = X.map (normTwist c) := by
    nth_rw 2 [← x]
    simp only [Multiset.map_map, Function.comp_def, ft]
  obtain ⟨π, hπ⟩ := Multiset.exists_mem_of_ne_zero a
  obtain ⟨π₀, x, u, e₀⟩ := ReciprocityAllWeights.GaloisAwayFromEll.exists_unitary π.2 π.f
  have e' : normTwist (-x) π = cf π₀ π.2 := (LFunctionPoles.twist_eq_iff _ _ _).1 (congrArg (cf · π.2) e₀)
  have all := m (A.filter fun τ => (normTwist (-x) τ).f.Unitary) (Multiset.filter_le _ _)
    (fun c => Multiset.notMem_zero π (c ▸ Multiset.mem_filter.2 ⟨hπ, by rw [e']; exact u⟩))
    (fixed_of_le (Multiset.le_filter.2 ⟨(Multiset.map_le_map (Multiset.filter_le _ _)).trans e.le, fun τ hτ => by
      obtain ⟨ξ, hξ, rfl⟩ := Multiset.mem_map.1 hτ
      rw [← ft]
      exact fu _ (Multiset.mem_filter.1 hξ).2⟩))
  have back : (A.map (normTwist (-x))).map (normTwist x) = A :=
    (Multiset.map_map ..).trans ((Multiset.map_congr rfl fun τ _ => ((LFunctionPoles.twist_eq_iff _ _ _).2 rfl).symm).trans (Multiset.map_id' A))
  have e₁ := cm (-x) A e
  obtain ⟨Y, p, l, r⟩ := h _ (fun τ hτ => by
      obtain ⟨ξ, hξ, rfl⟩ := Multiset.mem_map.1 hτ
      exact Multiset.filter_eq_self.1 all ξ hξ) (fun c => a (Multiset.map_eq_zero.1 c)) e₁ fun Y y τ t t' => by
    have := m ((Y ∩ A.map (normTwist (-x))).map (normTwist x)) ((Multiset.map_le_map Multiset.inter_le_right).trans back.le)
      (fun c => Multiset.notMem_zero τ (Multiset.map_eq_zero.1 c ▸ Multiset.mem_inter.2 ⟨t, t'⟩))
      (cm _ _ (fixed_of_le (Multiset.le_inter ((Multiset.map_le_map Multiset.inter_le_left).trans y.le) ((Multiset.map_le_map Multiset.inter_le_right).trans e₁.le))))
    have c := congrArg Multiset.card this
    rw [Multiset.card_map] at c
    exact (Multiset.eq_of_le_of_card_le Multiset.inter_le_right (by rw [c, Multiset.card_map])).ge.trans Multiset.inter_le_left
  obtain ⟨W, rfl⟩ := Multiset.le_iff_exists_add.1 l
  obtain rfl : W = 0 := by
    by_contra n
    have := GlobalCorrespondence₂.rank_pos.2 n
    simp only [AutomorphicTensorProduct.rank, Multiset.map_add, Multiset.sum_add] at r this
    omega
  rw [add_zero] at p
  exact back ▸ tw _ x p

theorem dim_le {G N : Type} [Group G] [Group N] {n n' m : ℕ} (i : N →* G) (z : G) (c : N →* N) (hc : ∀ h, i (c h) = z⁻¹ * i h * z) (gen : ∀ g, ∃ (j : ℕ) (h : N), g = z ^ j * i h)
    {R : G →* WeilDeligneTheory.Mat m ℂ} {ρ : N →* WeilDeligneTheory.Mat n ℂ} {ρ' : N →* WeilDeligneTheory.Mat n' ℂ} (u : IsUnitaryMatrixRep R) (u' : IsUnitaryMatrixRep ρ) (u'' : IsUnitaryMatrixRep ρ') (ir : Irred R) (n0 : 0 < n)
    (e : ∀ h, trc R (i h) = trc ρ h + trc ρ' h) (e' : ∀ h, trc ρ (c h) = trc ρ h) : m ≤ n := by
  have ui : IsUnitaryMatrixRep (R.comp i) := fun g => by simpa only [MonoidHom.comp_apply, map_inv i] using u (i g)
  have uc : IsUnitaryMatrixRep (ρ.comp c) := fun g => by simpa only [MonoidHom.comp_apply, map_inv c] using u' (c g)
  obtain ⟨M, m1, m2⟩ := dec m _ ui
  obtain ⟨L, l1, l2⟩ := dec n _ u'
  obtain ⟨L', l1', -⟩ := dec n' _ u''
  obtain rfl : M = L + L' := WeilDeligneTheory.multiset_map_sum_injective (WeilDeligneTheory.linearIndependent_irreducibleCharacters (E := ℂ) (H := N)) (m1.trans (by
    beta_reduce
    rw [Multiset.map_add, Multiset.sum_add, l1, l1']
    exact funext e))
  obtain ⟨θ, hθ⟩ := Multiset.exists_mem_of_ne_zero (s := L) (by
    rintro rfl
    have := (congrFun l1 1).trans (tr_one ρ)
    simp only [Multiset.map_zero, Multiset.sum_zero, Pi.zero_apply] at this
    exact n0.ne' (Nat.cast_eq_zero.1 this.symm))
  obtain ⟨a, σ, X₀, i₀, u₀, e₀, x₀, j₀⟩ := m2 θ (Multiset.mem_add.2 (.inl hθ))
  obtain ⟨a', σ', X₁, i₁, u₁, e₁, x₁, j₁⟩ := l2 θ hθ
  obtain ⟨B, b1, b2⟩ := irr i₀ i₁ u₀ u₁ (e₀.symm.trans e₁)
  obtain ⟨A, a1, a2⟩ := Lift.UnitaryBrauerNesbitt.main n _ _ uc u' (funext e')
  let S : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ) :=
    { carrier := {X | ∀ h, R (i h) * X = X * ρ h}
      zero_mem' := fun h => by simp
      add_mem' := fun {X Y} x y h => by rw [Matrix.mul_add, Matrix.add_mul, x h, y h]
      smul_mem' := fun r X x h => by rw [Matrix.mul_smul, Matrix.smul_mul, x h] }
  let T : Module.End ℂ S :=
    { toFun := fun X => ⟨R z * X.1 * A, fun h => by
        have k : R (i h) * R z = R z * R (i (c h)) := by rw [hc, ← map_mul, ← map_mul, ← mul_assoc, mul_inv_cancel_left]
        have a3 : ρ (c h) * A = A * ρ h := a2 h
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, k, Matrix.mul_assoc (R z), X.2 (c h), Matrix.mul_assoc, Matrix.mul_assoc, a3]
        simp only [Matrix.mul_assoc]⟩
      map_add' := fun X Y => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun r X => Subtype.ext (by simp) }
  have : Nontrivial S := ⟨⟨X₀ * (B * X₁ᴴ), fun h => by
      have j₂ : R (i h) * X₀ = X₀ * σ h := j₀ h
      rw [← Matrix.mul_assoc, j₂, Matrix.mul_assoc, ← Matrix.mul_assoc (σ h), b2, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, adj u' u₁ j₁]⟩, 0, fun k => by
    have k' : X₀ * (B * X₁ᴴ) = 0 := congrArg Subtype.val k
    have : Bᴴ * (X₀ᴴ * (X₀ * (B * X₁ᴴ))) * X₁ = 1 := by rw [← Matrix.mul_assoc X₀ᴴ, x₀, Matrix.one_mul, ← Matrix.mul_assoc, b1, Matrix.one_mul, x₁]
    rw [k', Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_mul] at this
    simpa using congrFun (congrFun this ⟨0, i₁.1⟩) ⟨0, i₁.1⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
  obtain ⟨X, hX⟩ := hμ.exists_hasEigenvector
  have ev : R z * X.1 * A = μ • X.1 := congrArg Subtype.val hX.apply_eq_smul
  have hz : R z * X.1 = X.1 * μ • Aᴴ := by rw [Matrix.mul_smul, ← Matrix.smul_mul, ← ev, Matrix.mul_assoc _ A, a1, Matrix.mul_one]
  have st (j : ℕ) (h : N) : ∃ Y : WeilDeligneTheory.Mat n ℂ, R (z ^ j * i h) * X.1 = X.1 * Y := by
    induction j with
    | zero => exact ⟨_, by rw [pow_zero, one_mul, X.2 h]⟩
    | succ j ih =>
      obtain ⟨Y, y⟩ := ih
      exact ⟨_, by rw [pow_succ', mul_assoc, map_mul, Matrix.mul_assoc, y, ← Matrix.mul_assoc, hz, Matrix.mul_assoc]⟩
  rcases ir.2 (LinearMap.range X.1.mulVecLin) (by
    rintro g _ ⟨v, rfl⟩
    obtain ⟨j, h, rfl⟩ := gen g
    obtain ⟨Y, y⟩ := st j h
    exact ⟨Y *ᵥ v, by simp only [mulVecLin_apply, mulVec_mulVec, y]⟩) with o | o
  · refine (hX.2 (Subtype.ext (Matrix.toLin'.injective ?_))).elim
    rw [Submodule.coe_zero, map_zero]
    exact LinearMap.range_eq_bot.1 o
  · have := rank_le_width X.1
    rwa [Matrix.rank, o, finrank_top, Module.finrank_fin_fun] at this

variable {d : ℕ} {s : GQ} {σ : K ≃+* K} {η : Hecke k} (C : CycExt k K d s σ η)
include C
theorem gen_nat {g : GQ} (hg : g ∈ Gal k) : ∃ j : ℕ, (s ^ j)⁻¹ * g ∈ Gal K := by
  obtain ⟨ξ, h, e⟩ := C.hom
  have : NeZero d := ⟨Transfer.ne_zero h e⟩
  refine ⟨(ξ ⟨g, hg⟩).toAdd.val, ?_⟩
  have := (h (((⟨s, C.mem⟩ : Gal k) ^ (ξ ⟨g, hg⟩).toAdd.val)⁻¹ * (⟨g, hg⟩ : Gal k))).1 (by
    rw [map_mul, map_inv, map_pow, e, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd, inv_mul_cancel])
  rwa [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow] at this

theorem fixed_all {B : Isob K} (e : cjI σ B = B) {t : K ≃ₐ[ℚ] K} (ht : t ∈ aut C.le) : cjI t.toRingEquiv B = B := by
  let P : Submonoid ((K ≃+* K) × GQ) :=
    { carrier := {p | (∀ a, (p.1 a : Qb) = p.2 a) ∧ cjI p.1 B = B}
      one_mem' := ⟨fun _ => rfl, AutomorphicTensorProduct.galoisConj_one B⟩
      mul_mem' := fun {p q} x y => ⟨fun a => (x.1 (q.1 a)).trans (congrArg p.2 (y.1 a)), by
        show cjI (p.1 * q.1) B = B
        rw [← AutomorphicTensorProduct.galoisConj_galoisConj₂, x.2, y.2]⟩ }
  have l (a : K) : t.liftNormal Qb (a : Qb) = t a := t.liftNormal_commutes Qb a
  obtain ⟨j, hj⟩ := gen_nat C (g := t.liftNormal Qb) ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha =>
    (l (incl C.le ⟨a, ha⟩)).trans (congrArg Subtype.val ((Finset.mem_filter.1 ht).2 ⟨a, ha⟩)))
  have p := pow_mem (show (σ, s) ∈ P from ⟨C.res, e⟩) j
  have : t.toRingEquiv = σ ^ j := RingEquiv.ext fun a => Subtype.ext (by
    refine .trans ?_ (p.1 a).symm
    have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hj a a.2
    show (t a : Qb) = (s ^ j) a
    rw [← l]
    nth_rw 2 [← this]
    exact ((s ^ j).apply_symm_apply _).symm)
  rw [this]
  exact p.2

theorem conjugate_eq_of_isBaseChange (g : Galois) {A : Isob k} {B : Isob K} (h : IsBaseChange C.le A B) : cjI σ B = B :=
  (g k K C.le).2.1 _ _ h (AlgEquiv.ofRingEquiv (f := σ) fun x => by simp) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a => Subtype.ext
    ((C.res _).trans ((IntermediateField.mem_fixingSubgroup_iff _ _).1 C.mem a a.2))⟩)

theorem twist_eq_of_isInduction {A : Isob k} {B : Isob K} (h : IsInduction C.le B A) : twI η A = A := by
  obtain ⟨ξ, hξ, hs⟩ := C.hom
  obtain ⟨χ, hχ, art⟩ := C.eta
  have : NeZero d := ⟨Transfer.ne_zero hξ hs⟩
  have c : Continuous χ := cont_fin (N := K) inferInstance fun g => (hχ g).2
  have cj (g r : Gal k) : χ (r⁻¹ * g * r) = χ g := by rw [map_mul, map_mul, mul_right_comm, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have cK (g r : Gal k) : (r : GQ)⁻¹ * g * r ∈ Gal K ↔ χ g = 1 := by rw [← cj g r]; exact (hχ (r⁻¹ * g * r)).symm
  have pw (z : ZMod d) : ξ (⟨s, C.mem⟩ ^ z.val) = Multiplicative.ofAdd z := by rw [map_pow, hs, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
  have R : Reps (Gal k) (Gal K) fun z : ZMod d => ((⟨s, C.mem⟩ ^ z.val : Gal k) : GQ) := by
    refine ⟨fun z => Subtype.property _, fun g hg => ⟨(ξ ⟨g, hg⟩).toAdd, (hξ (_⁻¹ * ⟨g, hg⟩)).1 ?_⟩, fun z z' e => ?_⟩
    · rw [map_mul, map_inv, pw, ofAdd_toAdd, inv_mul_cancel]
    · have := (hξ (_⁻¹ * _)).2 e
      rwa [map_mul, map_inv, pw, pw, inv_mul_eq_one] at this
  rw [show twI η A = twI (η.pow (1 : ℕ)) A from congrArg (twI · A) (Hecke.ext' fun x => by simp [Hecke.pow])]
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k _ _ ?_
  filter_upwards [Finite.unr_ae (twI (η.pow (1 : ℕ)) A), Finite.unr_ae A] with v x y
  rw [← x.2, ← y.2]
  refine congrArg _ (GaloisRepresentationBasics.Z_ext fun t g hg => ?_)
  lift g to Gal k using ((weil.le _).2 hg).2
  refine (Z_tw c art 1 v t g hg).trans ?_
  by_cases m : χ g = 1
  · rw [m, Units.val_one, one_pow, mul_one]
  · have : WeilDeligneTheory.Z (ptV k v) (finiteParameter (ptV k v) A) t g = 0 := by
      rw [h.fin, CM.Z_indFin C.le _ t v R]
      exact Finset.sum_eq_zero fun (z : ZMod d) _ => CM.Tg_eq_zero_of_not_mem_gal _ t (WeilDeligneTheory.max_smul _ (ptV k v).max) fun j => m ((cK g _).1 j)
    exact (congrArg (· * _) this).trans ((zero_mul _).trans this.symm)

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations.Cyc
