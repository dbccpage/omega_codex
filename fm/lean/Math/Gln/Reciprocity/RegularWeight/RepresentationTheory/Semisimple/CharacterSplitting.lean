import Gln.Reciprocity.RegularWeight.GroupTheory.Characters.Division
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.ParahoricOrders
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.ShuffledRefinement
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.FinitePlaces
section
noncomputable section
open scoped Classical Matrix
namespace WeightedShifting
namespace SemisimpleCharacterSplit
open AutomorphicRepresentationsGL.GaloisRepresentationBasics (IsSemisimpleMatrixRep)

variable {K Γ : Type} [Field K] [Group Γ] {n : ℕ} {ι : Type} [Fintype ι] {m : ι → ℕ}
  {I : ∀ i, Matrix (Fin n) (Fin (m i)) K} {R : ∀ i, Matrix (Fin (m i)) (Fin n) K}

def prj (I : ∀ i, Matrix (Fin n) (Fin (m i)) K) (R : ∀ i, Matrix (Fin (m i)) (Fin n) K) (J : Finset ι) :
    Matrix (Fin n) (Fin n) K := ∑ j ∈ J, I j * R j

omit [Fintype ι] in
lemma prj_mul_I (hRI : ∀ i, R i * I i = 1) (h0 : ∀ i j, i ≠ j → R i * I j = 0) (J : Finset ι) (k : ι) :
    prj I R J * I k = if k ∈ J then I k else 0 := by
  unfold prj; rw [Matrix.sum_mul]
  split_ifs with hk
  · rw [Finset.sum_eq_single_of_mem k hk (fun j _ hj => by rw [Matrix.mul_assoc, h0 j k hj, Matrix.mul_zero])]
    rw [Matrix.mul_assoc, hRI, Matrix.mul_one]
  · exact Finset.sum_eq_zero fun j hj => by
      rw [Matrix.mul_assoc, h0 j k (fun e => hk (e ▸ hj)), Matrix.mul_zero]

omit [Fintype ι] in
lemma prj_mul (hRI : ∀ i, R i * I i = 1) (h0 : ∀ i j, i ≠ j → R i * I j = 0) (J J' : Finset ι) :
    prj I R J * prj I R J' = prj I R (J' ∩ J) := by
  conv_lhs => rw [show prj I R J' = ∑ k ∈ J', I k * R k from rfl]
  rw [Matrix.mul_sum]
  rw [show prj I R (J' ∩ J) = ∑ k ∈ J', if k ∈ J then I k * R k else 0 by rw [Finset.sum_ite_mem]; rfl]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Matrix.mul_assoc, prj_mul_I hRI h0]
  split_ifs <;> simp

lemma prj_add (h1 : ∑ i, I i * R i = 1) (J : Finset ι) : prj I R J + prj I R Jᶜ = 1 := by
  rw [prj, prj, Finset.sum_add_sum_compl, h1]

omit [Fintype ι] in
lemma prj_empty : prj I R (∅ : Finset ι) = 0 := by simp [prj]

lemma compl (hRI : ∀ i, R i * I i = 1) (h0 : ∀ i j, i ≠ j → R i * I j = 0) (h1 : ∑ i, I i * R i = 1)
    (J : Finset ι) : IsCompl (LinearMap.range (prj I R J).mulVecLin) (LinearMap.range (prj I R Jᶜ).mulVecLin) := by
  have hPP : prj I R J * prj I R J = prj I R J := by rw [prj_mul hRI h0, Finset.inter_self]
  have hPQ : prj I R J * prj I R Jᶜ = 0 := by
    rw [prj_mul hRI h0, Finset.inter_comm, Finset.inter_compl, prj_empty]
  refine ⟨Submodule.disjoint_def.2 fun x ⟨v, hv⟩ ⟨w, hw⟩ => ?_, ?_⟩
  · simp only [Matrix.mulVecLin_apply] at hv hw
    have e1 : prj I R J *ᵥ x = x := by rw [← hv, Matrix.mulVec_mulVec, hPP]
    rw [← e1, ← hw, Matrix.mulVec_mulVec, hPQ, Matrix.zero_mulVec]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    refine Submodule.mem_sup.2 ⟨_, LinearMap.mem_range_self _ v, _, LinearMap.mem_range_self _ v, ?_⟩
    simp only [Matrix.mulVecLin_apply]
    rw [← Matrix.add_mulVec, prj_add h1, Matrix.one_mulVec]

omit [Fintype ι] in
lemma trace_mul_prj_eq_sum_trace (ρ : Γ →* Matrix (Fin n) (Fin n) K) (σ : ∀ i, Γ →* Matrix (Fin (m i)) (Fin (m i)) K)
    (h2 : ∀ i g, ρ g * I i = I i * σ i g) (hRI : ∀ i, R i * I i = 1) (J : Finset ι) (g : Γ) :
    (ρ g * prj I R J).trace = ∑ j ∈ J, WeilDeligneTheory.trc (σ j) g := by
  rw [prj, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_assoc, h2, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hRI, Matrix.mul_one]
  rfl

lemma sub (ρ : Γ →* Matrix (Fin n) (Fin n) K) (σ : ∀ i, Γ →* Matrix (Fin (m i)) (Fin (m i)) K)
    (h2 : ∀ i g, ρ g * I i = I i * σ i g) (hRI : ∀ i, R i * I i = 1) (h0 : ∀ i j, i ≠ j → R i * I j = 0)
    (h1 : ∑ i, I i * R i = 1) (J : Finset ι) :
    ∃ (a : ℕ) (τ : Γ →* Matrix (Fin a) (Fin a) K) (P : Matrix (Fin a) (Fin n) K) (I' : Matrix (Fin n) (Fin a) K),
      a = Module.finrank K (LinearMap.range (prj I R J).mulVecLin) ∧ P * I' = 1 ∧ (∀ g, ρ g * I' = I' * τ g) ∧
      WeilDeligneTheory.trc τ = ∑ j ∈ J, WeilDeligneTheory.trc (σ j) := by
  have rc : ∀ j g, R j * ρ g = σ j g * R j := fun j g => by
    rw [← Matrix.mul_one (R j * ρ g), ← h1, Matrix.mul_sum, Finset.sum_eq_single j]
    · rw [← Matrix.mul_assoc, Matrix.mul_assoc (R j), h2, ← Matrix.mul_assoc, hRI, Matrix.one_mul]
    · intro k _ hk
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (R j), h2, ← Matrix.mul_assoc, h0 _ _ hk.symm]; simp
    · simp
  have comm : ∀ g, ρ g * prj I R J = prj I R J * ρ g := fun g => by
    rw [prj, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.mul_assoc, h2, Matrix.mul_assoc, ← rc, Matrix.mul_assoc]
  have c := compl hRI h0 h1 J
  have hU : ∀ g, WeilDeligneTheory.Stab (ρ g) (LinearMap.range (prj I R J).mulVecLin) := fun g v ⟨w, hw⟩ =>
    ⟨ρ g *ᵥ w, by
      simp only [Matrix.mulVecLin_apply] at hw ⊢
      rw [← hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, comm]⟩
  obtain ⟨a, τ, P, I', ha, k1, k2, -, -, k5⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.piece ρ hU c
  have IR : I' * P = prj I R J := WeilDeligneTheory.ext_mv fun v => by
    rw [k5]
    conv_lhs => rw [← Matrix.one_mulVec v, ← prj_add h1 J, Matrix.add_mulVec]
    rw [map_add, Submodule.projection_apply_of_mem_left c
      (show prj I R J *ᵥ v ∈ LinearMap.range (prj I R J).mulVecLin from LinearMap.mem_range_self _ v),
      (Submodule.projection_apply_eq_zero_iff c).2
      (show prj I R Jᶜ *ᵥ v ∈ LinearMap.range (prj I R Jᶜ).mulVecLin from LinearMap.mem_range_self _ v), add_zero]
  refine ⟨a, τ, P, I', ha, k1, k2, funext fun g => ?_⟩
  rw [Finset.sum_apply, ← trace_mul_prj_eq_sum_trace ρ σ h2 hRI J g, ← IR, ← Matrix.mul_assoc, k2, Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.mul_assoc, k1, Matrix.mul_one]
  rfl

lemma multiset_split_of_map_eq_add {α β : Type} (f : α → β) : ∀ (s : Multiset α) (A B : Multiset β), s.map f = A + B →
    ∃ s1 s2, s = s1 + s2 ∧ s1.map f = A ∧ s2.map f = B := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro A B h
    obtain ⟨rfl, rfl⟩ : A = 0 ∧ B = 0 := by simpa using h.symm
    exact ⟨0, 0, by simp, by simp, by simp⟩
  | cons x s ih =>
    intro A B h
    rw [Multiset.map_cons] at h
    have hx : f x ∈ A + B := h ▸ Multiset.mem_cons_self _ _
    rcases Multiset.mem_add.1 hx with hA | hB
    · have e : s.map f = A.erase (f x) + B := by
        have := h.trans (congrArg (· + B) (Multiset.cons_erase hA).symm)
        rw [Multiset.cons_add] at this
        exact (Multiset.cons_inj_right _).1 this
      obtain ⟨s1, s2, e0, e1, e2⟩ := ih _ _ e
      exact ⟨x ::ₘ s1, s2, by rw [e0, Multiset.cons_add], by rw [Multiset.map_cons, e1, Multiset.cons_erase hA], e2⟩
    · have e : s.map f = A + B.erase (f x) := by
        have := h.trans (congrArg (A + ·) (Multiset.cons_erase hB).symm)
        rw [Multiset.add_cons] at this
        exact (Multiset.cons_inj_right _).1 this
      obtain ⟨s1, s2, e0, e1, e2⟩ := ih _ _ e
      exact ⟨s1, x ::ₘ s2, by rw [e0, Multiset.add_cons], e1, by rw [Multiset.map_cons, e2, Multiset.cons_erase hB]⟩

theorem split : CharacterDivision.Split := by
  intro K Γ _ _ _ _ n ρ h
  obtain ⟨ι, _, m, σ, R, I, c1, c2, c3, c4, c5⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep.dc n ρ h
  have hsum : ∀ J : Finset ι, (J.val.map fun j => WeilDeligneTheory.trc (σ j)).sum = ∑ j ∈ J, WeilDeligneTheory.trc (σ j) :=
    fun J => (Finset.sum_eq_multiset_sum J _).symm
  refine ⟨Finset.univ.val.map fun j => WeilDeligneTheory.trc (σ j), ?_, ?_, ?_⟩
  · intro θ hθ
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hθ
    exact ⟨_, _, c1 j, rfl⟩
  · rw [hsum]
    funext g
    rw [Finset.sum_apply, ← trace_mul_prj_eq_sum_trace ρ σ c2 c3 Finset.univ g]
    rw [show prj I R Finset.univ = 1 from c5, Matrix.mul_one]; rfl
  · intro A B hAB
    obtain ⟨s1, s2, e, e1, e2⟩ := multiset_split_of_map_eq_add _ _ A B hAB
    have nd : (s1 + s2).Nodup := e ▸ Finset.univ.nodup
    have n1 : s1.Nodup := Multiset.nodup_of_le (Multiset.le_add_right _ _) nd
    have n2 : s2.Nodup := Multiset.nodup_of_le (Multiset.le_add_left _ _) nd
    set J := s1.toFinset
    have hJ : J.val = s1 := by rw [Multiset.toFinset_val, Multiset.dedup_eq_self.2 n1]
    have hJc : Jᶜ.val = s2 := (Multiset.Nodup.ext (Jᶜ).nodup n2).2 fun k => by
      rw [Finset.mem_val, Finset.mem_compl, Multiset.mem_toFinset]
      have hk : k ∈ s1 + s2 := e ▸ Finset.mem_univ_val k
      constructor
      · intro h1; exact (Multiset.mem_add.1 hk).resolve_left h1
      · intro h2 h1
        exact Multiset.disjoint_left.1 (Multiset.nodup_add.1 nd).2.2 h1 h2
    obtain ⟨a, τ1, P1, I1, ha, k1, k2, k3⟩ := sub ρ σ c2 c3 c4 c5 J
    obtain ⟨b, τ2, P2, I2, hb, l1, l2, l3⟩ := sub ρ σ c2 c3 c4 c5 Jᶜ
    refine ⟨a, b, τ1, τ2, ?_, h.sub k1 k2, h.sub l1 l2, ?_, ?_, ⟨I1, P1, k1, k2⟩, ⟨I2, P2, l1, l2⟩⟩
    · have := Submodule.finrank_add_eq_of_isCompl (compl c3 c4 c5 J)
      rw [ha, hb, this]; simp
    · rw [k3, ← hsum, hJ, e1]
    · rw [l3, ← hsum, hJc, e2]

end SemisimpleCharacterSplit
end WeightedShifting
end
end
section
open Matrix
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace WeightedShifting
namespace BruhatIwahoriDecomposition
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}

theorem exists_parabolic_perm_iwahori_decomposition (g : GLv (Fin n) v) : ∃ p ∈ LocalHarmonicAnalysis.Jac.weightParabolicGL v (SimpleTraceFormula.Iw.mu n), ∃ σ : Equiv.Perm (Fin n),
    ∃ k ∈ AutomorphicRepresentationsGL.Iw v n, g = p * TameTaylorWilesSystems.ParahoricHeckeTheory.pw σ * k := by
  obtain ⟨u, μ, k, hk, hu, rfl⟩ := SymplecticTransfer.iwasawa_GL g
  obtain ⟨a, ha, b, hb, hy⟩ := SimpleTraceFormula.Iw.mono k
  obtain ⟨j, hj, hja⟩ := (SimpleTraceFormula.Iw.mem_I.1 ha).fac
  have hyK : a * k * b ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := mul_mem (mul_mem (SimpleTraceFormula.Iw.I_le ha) hk) (SimpleTraceFormula.Iw.I_le hb)
  have hpiv : ∀ c, TameTaylorWilesSystems.ParahoricHeckeTheory.isPivotColumn₂ (a * k * b).val c := fun c => by
    obtain ⟨i, h1, h2⟩ := hy c (Finset.mem_univ c)
    obtain ⟨i', hi'⟩ := SimpleTraceFormula.Iw.col_ne (a * k * b) c
    have e : i' = i := by_contra fun e => hi' (h1 i' e)
    subst e
    exact ⟨i', hi', h1, h2⟩
  obtain ⟨π, hπ⟩ := TameTaylorWilesSystems.ParahoricHeckeTheory.mn_of_forall_piv (a * k * b) hpiv
  have hDup : a * k * b * (TameTaylorWilesSystems.ParahoricHeckeTheory.pw π⁻¹)⁻¹ ∈ LocalHarmonicAnalysis.Jac.weightParabolicGL v (SimpleTraceFormula.Iw.mu n) := SimpleTraceFormula.Iw.ut.2 fun r c hrc => by
    rw [← TameTaylorWilesSystems.ParahoricHeckeTheory.permGL_inv, inv_inv, Units.val_mul, mul_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [TameTaylorWilesSystems.ParahoricHeckeTheory.permGL_apply]
    split_ifs with he
    · rw [hπ r e (by rw [he]; exact hrc.ne'), zero_mul]
    · rw [mul_zero]
  have hj' : (a * k * b)⁻¹ * j * (a * k * b) ∈ AutomorphicRepresentationsGL.Iw v n :=
    SimpleTraceFormula.Iw.c_le (by simpa using SymplecticTransfer.principalCongruenceSubgroupGL_conj (inv_mem hyK) hj)
  refine ⟨u * SymplecticTransfer.tμ n v μ * (j * a)⁻¹ * (a * k * b * (TameTaylorWilesSystems.ParahoricHeckeTheory.pw π⁻¹)⁻¹), ?_, π⁻¹,
    (a * k * b)⁻¹ * j * (a * k * b) * b⁻¹, mul_mem hj' (inv_mem hb), ?_⟩
  · refine mul_mem (mul_mem (mul_mem ?_ ?_) (inv_mem hja)) hDup
    · exact SimpleTraceFormula.Iw.ut.2 fun r c h => by rw [hu r c h.le, one_apply_ne h.ne']
    · exact SimpleTraceFormula.Iw.ut.2 fun r c h => by
        show (Matrix.diagonal _ : Matrix (Fin n) (Fin n) (Fv F v)) r c = 0
        exact diagonal_apply_ne _ h.ne'
  · group

end BruhatIwahoriDecomposition
end WeightedShifting
end
end
section
open Matrix SymplecticTransfer
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open scoped TensorProduct
noncomputable section
namespace WeightedShifting
namespace InducedFixedVectors
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

theorem smooth_span {H X : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup X]
    [Module ℂ X] (S : Set (H → X)) (hS : ∀ f ∈ S, FSmooth f) : ∀ f ∈ Submodule.span ℂ S, FSmooth f := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f h => exact hS f h
  | zero =>
    have e : {h : H | rt h (0 : H → X) = 0} = Set.univ := Set.eq_univ_of_forall fun h => rfl
    rw [FSmooth, e]
    exact isOpen_univ
  | add f g _ _ hf hg =>
    refine Subgroup.isOpen_mono (H₁ := AveragingFixedVectors.stab f ⊓ AveragingFixedVectors.stab g) (H₂ := AveragingFixedVectors.stab (f + g))
      (fun h ⟨h1, h2⟩ => ?_) (IsOpen.inter hf hg)
    change rt h f = f at h1
    change rt h g = g at h2
    change rt h f + rt h g = f + g
    rw [h1, h2]
  | smul c f _ hf =>
    refine Subgroup.isOpen_mono (H₁ := AveragingFixedVectors.stab f) (H₂ := AveragingFixedVectors.stab (c • f)) (fun h h1 => ?_) hf
    change rt h f = f at h1
    change c • rt h f = c • f
    rw [h1]

theorem eqv_span {G Y L : Type} [Mul G] [AddCommGroup Y] [Module ℂ Y] (Q : L → G → Prop) (c : L → ℂ)
    (R : L → Module.End ℂ Y) (S : Set (G → Y)) (hS : ∀ φ ∈ S, ∀ l p g, Q l p → φ (p * g) = c l • R l (φ g)) :
    ∀ φ ∈ Submodule.span ℂ S, ∀ l p g, Q l p → φ (p * g) = c l • R l (φ g) := by
  intro φ hφ
  induction hφ using Submodule.span_induction with
  | mem f h => exact hS f h
  | zero => intro l p g _; simp
  | add f g _ _ hf hg =>
    intro l p x hq
    simp only [Pi.add_apply, hf l p x hq, hg l p x hq, map_add, smul_add]
  | smul a f _ hf =>
    intro l p x hq
    simp only [Pi.smul_apply, hf l p x hq, map_smul, smul_comm a (c l)]

theorem exists_inQ_borel_of_mem_parGL {n : ℕ} {p : GLv (Fin n) v} (hp : p ∈ LocalHarmonicAnalysis.Jac.weightParabolicGL v (SimpleTraceFormula.Iw.mu n)) :
    ∃ l, (AutomorphicRepresentationsGL.borel n).HasLeviComponent l p := by
  have hne := AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂.ne (SimpleTraceFormula.Iw.ut.1 hp)
  refine ⟨fun i => Units.map (Matrix.scalar ((AutomorphicRepresentationsGL.borel n).B i) : Fv F v →+* _).toMonoidHom
    (Units.mk0 (p.val i i) (hne i)), fun a b h => SimpleTraceFormula.Iw.ut.1 hp a b h, fun i a b => ?_⟩
  have ha : a.1 = i := a.2
  have hab : a = b := Subtype.ext (ha.trans b.2.symm)
  subst hab
  simp [Matrix.scalar_apply, ha]

theorem tens_finrank (n : ℕ) :
    Module.finrank ℂ (⨂[ℂ] i : Fin (AutomorphicRepresentationsGL.borel n).r, (AutomorphicRepresentationsGL.triv (GLv ((AutomorphicRepresentationsGL.borel n).B i) v)).Y) = 1 :=
  (PiTensorProduct.constantBaseRingEquiv (Fin (AutomorphicRepresentationsGL.borel n).r) ℂ).toLinearEquiv.finrank_eq.trans
    (Module.finrank_self ℂ)

theorem tens_fin (n : ℕ) :
    FiniteDimensional ℂ (⨂[ℂ] i : Fin (AutomorphicRepresentationsGL.borel n).r, (AutomorphicRepresentationsGL.triv (GLv ((AutomorphicRepresentationsGL.borel n).B i) v)).Y) :=
  LinearEquiv.finiteDimensional (PiTensorProduct.constantBaseRingEquiv (Fin (AutomorphicRepresentationsGL.borel n).r) ℂ).toLinearEquiv.symm

theorem fix_zero {n : ℕ} (z : Fin (AutomorphicRepresentationsGL.borel n).r → ℂ) (φ : GLv (Fin n) v → ⨂[ℂ] i : Fin (AutomorphicRepresentationsGL.borel n).r,
    (AutomorphicRepresentationsGL.triv (GLv ((AutomorphicRepresentationsGL.borel n).B i) v)).Y) (hφ : φ ∈ AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (fun _ => AutomorphicRepresentationsGL.triv _) z)
    (hfix : ∀ k ∈ AutomorphicRepresentationsGL.Iw v n, rt k φ = φ) (h0 : ∀ σ : Equiv.Perm (Fin n), φ (TameTaylorWilesSystems.ParahoricHeckeTheory.pw σ) = 0) : φ = 0 := by
  funext g
  obtain ⟨p, hp, σ, k, hk, rfl⟩ := BruhatIwahoriDecomposition.exists_parabolic_perm_iwahori_decomposition g
  obtain ⟨l, hl⟩ := exists_inQ_borel_of_mem_parGL hp
  have e := eqv_span _ _ _ _ (fun ψ hψ => hψ.2) φ hφ l p (TameTaylorWilesSystems.ParahoricHeckeTheory.pw σ * k) hl
  have e0 : φ (TameTaylorWilesSystems.ParahoricHeckeTheory.pw σ * k) = 0 := by rw [← h0 σ]; exact congrFun (hfix k hk) (TameTaylorWilesSystems.ParahoricHeckeTheory.pw σ)
  rw [mul_assoc, e, e0, map_zero, smul_zero]
  rfl

end InducedFixedVectors
end WeightedShifting
end
end
