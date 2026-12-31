import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Steps
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.DeRhamLinearAlgebra
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.InvariantBasis

set_option autoImplicit false

noncomputable section

open TensorProduct Matrix PadicHodge PadicHodge.W Module

namespace MainClauses.ArithmeticGeometry.Ring

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {K : PadicCoeffField p}

namespace DeRham

section

variable {E B : Type} [Field E] [Algebra ℤ_[p] E] [CommRing B] [Algebra ℤ_[p] B] {σ : Γ p → B →ₐ[ℤ_[p]] B}

theorem mem_D {ρ : Γ p → GL (Fin n) E} {d} :
    d ∈ D σ K ρ ↔ ∀ g ∈ K.fixingSubgroup, (ρ g).val.map (algebraMap _ _) *ᵥ (fun i => coeffTensorMap E (σ g) (d i)) = d := by
  simp only [D, Submodule.mem_iInf, LinearMap.mem_eqLocus]
  exact Iff.rfl

theorem cols_mem {ρ : Γ p → GL (Fin n) E} {W : Matrix (Fin n) (Fin n) (E ⊗[ℤ_[p]] B)} :
    (∀ g ∈ K.fixingSubgroup, (ρ g).val.map (algebraMap _ _) * W.map (coeffTensorMap E (σ g)) = W) ↔ ∀ j, W.col j ∈ D σ K ρ :=
  ⟨fun h j => mem_D.2 fun g hg => funext fun i => congrFun₂ (h g hg) i j, fun h g hg => Matrix.ext fun i j => congrFun (mem_D.1 (h j) g hg) i⟩

theorem smul_mem {ρ : Γ p → GL (Fin n) E} {c : E ⊗[ℤ_[p]] B} (hc : ∀ g ∈ K.fixingSubgroup, coeffTensorMap E (σ g) c = c) {d} (h : d ∈ D σ K ρ) :
    c • d ∈ D σ K ρ := mem_D.2 fun g hg => by
  conv_rhs => rw [← mem_D.1 h g hg, ← mulVec_smul]
  exact congrArg _ (funext fun i => (map_mul _ c (d i)).trans (congrArg (· * _) (hc g hg)))

theorem mulVec_mem {ρ : Γ p → GL (Fin n) E} {W : GL (Fin n) (E ⊗[ℤ_[p]] B)}
    (hW : ∀ g ∈ K.fixingSubgroup, (ρ g).val.map (algebraMap _ _) * W.val.map (coeffTensorMap E (σ g)) = W.val) {c} :
    W.val *ᵥ c ∈ D σ K ρ ↔ ∀ i, ∀ g ∈ K.fixingSubgroup, coeffTensorMap E (σ g) (c i) = c i := by
  rw [mem_D, forall_comm]
  refine forall_congr' fun g => ?_
  rw [forall_comm]
  refine forall_congr' fun hg => ?_
  have e : (fun i => coeffTensorMap E (σ g) ((W.val *ᵥ c) i)) = W.val.map (coeffTensorMap E (σ g)) *ᵥ fun i => coeffTensorMap E (σ g) (c i) := by
    ext i; simp [mulVec, dotProduct]
  rw [e, mulVec_mulVec, hW g hg, (mulVec_injective_of_isUnit W.isUnit).eq_iff, funext_iff]

theorem finrank_eq {L : Type} [Field L] [Algebra ℤ_[p] L] (i : E →ₐ[ℤ_[p]] L) {ρ₀ : Γ p → GL (Fin n) E} {ρ : Γ p → GL (Fin n) L}
    (h : ∀ g ∈ K.fixingSubgroup, (ρ g).val = (ρ₀ g).val.map i) : finrank E (D σ K ρ₀) = finrank L (D σ K ρ) := by
  let _ := i.toRingHom.toAlgebra
  have : IsScalarTower ℤ_[p] E L := .of_algebraMap_eq fun a => (i.commutes a).symm
  let j := Algebra.TensorProduct.map (Algebra.ofId E L) (AlgHom.id ℤ_[p] B)
  let c (l : Dual E L) := AlgebraTensorModule.map l (LinearMap.id (R := ℤ_[p]) (M := B))
  have cj (l) (a : L) (x) : c l (a • j x) = l a • x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul x y =>
      change l (a * algebraMap E L x) ⊗ₜ y = (l a * x) ⊗ₜ y
      rw [mul_comm, ← Algebra.smul_def, map_smul, mul_comm, smul_eq_mul]
  have js (g x) : j (coeffTensorMap E (σ g) x) = coeffTensorMap L (σ g) (j x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rfl
  have cs (l g x) : c l (coeffTensorMap L (σ g) x) = coeffTensorMap E (σ g) (c l x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rfl
  have sm (a : E) (x : L ⊗[ℤ_[p]] B) : algebraMap L _ (i a) * x = a • x := by rw [← Algebra.smul_def]; exact algebraMap_smul L a x
  refine DeRhamPeriodLinearAlgebra.finrank_eq (j.toLinearMap.compLeft (Fin n)).toAddMonoidHom (fun a x => ?_) (fun l => ((c l).compLeft (Fin n)).toAddMonoidHom)
    (fun l a x => funext fun k => cj l a (x k)) (fun x => ?_) _ _ (fun x hx => mem_D.2 fun g hg => funext fun k => ?_)
    fun l x hx => mem_D.2 fun g hg => funext fun k => ?_
  · rw [algebraMap_smul]; exact map_smul (j.toLinearMap.compLeft (Fin n)) a x
  · rw [← Finset.univ_sum_single x]
    refine sum_mem fun k _ => ?_
    induction x k using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [Pi.single_add]; exact add_mem hx hy
    | tmul a b =>
      rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', Pi.single_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single k (1 ⊗ₜ b), funext fun m => ?_⟩)
      change j _ = _
      by_cases e : m = k <;> simp [e, j]
  · refine Eq.trans ?_ (congrArg j (congrFun (mem_D.1 hx g hg) k))
    simp only [h g hg, mulVec, dotProduct, map_apply, sm, ← Algebra.smul_def, map_sum, map_smul, js]
    rfl
  · refine Eq.trans ?_ (congrArg (c l) (congrFun (mem_D.1 hx g hg) k))
    simp only [h g hg, mulVec, dotProduct, map_apply, sm, ← Algebra.smul_def, map_sum, map_smul, cs]
    rfl

end

variable {B : Type} [Field B] [Algebra ℤ_[p] B] {σ : Γ p → B →ₐ[ℤ_[p]] B} {f : Qp p →ₐ[ℤ_[p]] B} {ρ : Γ p → GL (Fin n) (Qp p)}

variable (σ f) in
structure IsPeriodField : Prop where
  one : ∀ x, σ 1 x = x
  mul : ∀ g h x, σ (g * h) x = σ g (σ h x)
  act : ∀ g a, σ g (f a) = f (g a)
  fixed : ∀ K : PadicCoeffField p, FiniteDimensional ℚ_[p] K → ∀ y, (∀ g ∈ K.fixingSubgroup, σ g y = y) ↔ ∃ a ∈ K, y = f a

theorem isUnit_of_nz {x : Qp p ⊗[ℤ_[p]] B} (h : ∀ δ, nz f δ x ≠ 0) : IsUnit x := by
  obtain ⟨U, op, hU⟩ := (nz_spec f).2.1 x
  obtain ⟨y, hy⟩ := (nz_spec f).2.2 (fun δ => (nz f δ x)⁻¹) U op fun u hu δ => by rw [hU u hu]
  exact .of_mul_eq_one y ((nz_spec f).1 _ _ fun δ => by rw [map_mul, hy, mul_inv_cancel₀ (h δ), map_one])

theorem nz_smul (δ : Γ p) (a : Qp p) (x : Qp p ⊗[ℤ_[p]] B) : nz f δ (a • x) = f (δ a) * nz f δ x := by
  rw [Algebra.smul_def, map_mul, nz_alg]

theorem nz_one (δ : Γ p) (b : B) : nz f δ (1 ⊗ₜ b) = b := by rw [nz_tmul, map_one, map_one, one_mul]

variable (f) in
def scalars : Z.PadicAlgebraStructure p B := ⟨f.toRingHom.comp (algebraMap _ _), f.commutes⟩

theorem card_eq [Fintype (Γ p ⧸ K.fixingSubgroup)] : Fintype.card ((Γ p ⧸ K.fixingSubgroup) × Fin n) = n * finrank ℚ_[p] K := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm, IntermediateField.finrank_eq_fixingSubgroup_index, Subgroup.index, Nat.card_eq_fintype_card]

theorem isOpen_conj {U : Subgroup (Γ p)} (op : IsOpen (U : Set (Γ p))) (δ : Γ p) : IsOpen (U.comap (MulAut.conj δ).toMonoidHom : Set (Γ p)) :=
  op.preimage (f := fun g => δ * g * δ⁻¹) (by fun_prop)

theorem card_mul_le {k T : Type} [Field k] [CommRing T] [Algebra k T] {m : ℕ} (S : Submodule k (Fin n → T)) (_ : FiniteDimensional k S)
    {c : Fin m → T} (ind : LinearIndependent k c) (W : GL (Fin n) T) (mem : ∀ i j, c i • W.val.col j ∈ S) : n * m ≤ finrank k S := by
  have cols : LinearIndependent T W.val.col := linearIndependent_cols_of_isUnit (A := W.val) ⟨W, rfl⟩
  generalize W.val.col = v at cols mem
  have all : LinearIndependent k fun x : Fin m × Fin n => c x.1 • v x.2 := linearIndependent_smul ind cols
  rw [mul_comm, ← Fintype.card_fin (m * n), ← Fintype.card_congr finProdFinEquiv, ← finrank_span_eq_card all]
  exact Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun x => mem x.1 x.2))

theorem finite_of_rank_le {k V : Type} [Field k] [AddCommGroup V] [Module k V] (S : Submodule k V) {m : ℕ} (e : Module.rank k S ≤ m) :
    FiniteDimensional k S := rank_lt_aleph0_iff.1 (e.trans_lt Cardinal.natCast_lt_aleph0)

theorem nonempty_basis {k V ι : Type} [Field k] [AddCommGroup V] [Module k V] [Fintype ι] (S : Submodule k V) (_ : FiniteDimensional k S)
    (e : finrank k S = Fintype.card ι) : Nonempty (Basis ι k S) := ⟨(finBasisOfFinrankEq _ _ e).reindex (Fintype.equivFin _).symm⟩

theorem independent_tmul {ι : Type} [Fintype ι] {a : ι → K} (ind : LinearIndependent ℚ_[p] a) :
    LinearIndependent (Qp p) fun j => (1 : Qp p) ⊗ₜ[ℤ_[p]] f (a j) := by
  refine Fintype.linearIndependent_iff.2 fun c zero j => (forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun l =>
    Fintype.linearIndependent_iff.1 ind (fun j => l (c j)) ((f.toRingHom.comp K.val.toRingHom).injective ?_) j
  have := congrArg (Z.co (scalars f) l) zero
  rw [map_sum, map_zero] at this ⊢
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  rw [smul_tmul', smul_eq_mul, mul_one, Z.co_tmul, Algebra.smul_def, map_mul]
  rfl

include f in
theorem hasBasis_of_span (h : Submodule.span (Qp p ⊗[ℤ_[p]] B) (D σ K ρ).carrier = ⊤) : HasBasis σ K ρ := by
  let _ : Algebra B (Qp p ⊗[ℤ_[p]] B) := (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p)).toRingHom.toAlgebra
  have : CharZero B := charZero_of_injective_ringHom f.toRingHom.injective
  have split (a : Qp p) (b : B) : a ⊗ₜ[ℤ_[p]] b = algebraMap B _ b * algebraMap (Qp p) _ a := by
    change _ = 1 ⊗ₜ b * a ⊗ₜ 1
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have : Algebra.IsIntegral B (Qp p ⊗[ℤ_[p]] B) := ⟨fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact isIntegral_zero
    | add x y hx hy => exact hx.add hy
    | tmul a b =>
      rw [split]
      refine isIntegral_algebraMap.mul (IsIntegral.map_of_comp_eq (scalars f).q (algebraMap (Qp p) _) (RingHom.ext fun r => ?_)
        (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) a))
      have := Z.q_tmul (scalars f) r 1 1
      rw [mul_one, ← Algebra.algebraMap_eq_smul_one] at this
      exact this.symm⟩
  let S : Submodule (Qp p) (Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] B)) := .pi Set.univ fun _ => D σ K ρ
  have one : 1 ∈ Submodule.span (Qp p ⊗[ℤ_[p]] B) S.carrier := by
    rw [← Finset.univ_sum_single (1 : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] B))]
    refine sum_mem fun j _ => Submodule.span_mono ?_
      (Submodule.apply_mem_span_image_of_mem_span (LinearMap.single (Qp p ⊗[ℤ_[p]] B) _ j) (h.ge Submodule.mem_top))
    rintro _ ⟨y, hy, rfl⟩ k -
    by_cases e : k = j
    · simpa [e] using hy
    · simp [e]
  have key (x) (hx : x ∈ Submodule.span (Qp p ⊗[ℤ_[p]] B) S.carrier) : x ∈ Submodule.span B S.carrier := by
    induction hx using Submodule.closure_induction with
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul_mem c x hx =>
      induction c using TensorProduct.induction_on with
      | zero => rw [zero_smul]; exact zero_mem _
      | add a b ha hb => rw [add_smul]; exact add_mem ha hb
      | tmul a b =>
        rw [split, mul_smul, algebraMap_smul, algebraMap_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (S.smul_mem a hx))
  obtain ⟨W, mem, unit⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.DeRham.exists_isUnit (B := B) S.toAddSubmonoid (key 1 one)
  obtain ⟨V, e⟩ := (isUnit_transpose W).2 unit
  exact ⟨V, cols_mem.2 fun j => e ▸ mem j trivial⟩

namespace IsPeriodField

variable (h : IsPeriodField σ f)
include h

theorem nz_act (δ g : Γ p) (x) : nz f δ (coeffTensorMap _ (σ g) x) = σ g (nz f (g⁻¹ * δ) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [coeffTensorMap, nz_tmul, h.act]

theorem independent {ι : Type} [Fintype ι] {d : ι → Fin n → Qp p ⊗[ℤ_[p]] B} (ind : LinearIndependent (Qp p) d) (δ : Γ p) :
    LinearIndependent B fun i (γ : Γ p) k => nz f δ (coeffTensorMap _ (σ γ) (d i k)) := by
  choose U op hU using fun x : ι × Fin n => (nz_spec f).2.1 (d x.1 x.2)
  obtain ⟨L, fin, e⟩ := (PadicHodge.trans p).fixed (⨅ x, (U x).comap (MulAut.conj δ⁻¹).toMonoidHom)
    (by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun x => isOpen_conj (op x) _)
  refine DeRhamPeriodLinearAlgebra.artin (G := L.fixingSubgroup) (f.toRingHom.comp δ.toRingEquiv.toRingHom) (fun g => σ g)
    (fun g => .mk' (fun F γ k => σ g (F (g.val⁻¹ * γ) k)) fun _ _ => funext₂ fun _ _ => map_add ..) (fun g _ _ => funext₂ fun _ _ => map_mul (σ g) _ _)
    (fun b k => ?_) _ (fun g i => funext₂ fun γ k => ?_) fun c zero => funext (Fintype.linearIndependent_iff.1 ind c (funext fun k => ?_))
  · obtain ⟨a, -, rfl⟩ := (h.fixed L fin b).1 fun g hg => k ⟨g, hg⟩
    exact ⟨δ⁻¹ a, by simp⟩
  · change σ g (nz f δ _) = _
    rw [h.nz_act, h.nz_act, ← h.mul, mul_inv_cancel_left, ← hU (i, k) _ (Subgroup.mem_iInf.1 (e.le g.2) (i, k)) (γ⁻¹ * δ)]
    simp [mul_assoc]
  · refine (nz_spec f).1 _ _ fun γ => (σ (δ * γ⁻¹)).toRingHom.injective ?_
    have := h.nz_act δ (δ * γ⁻¹) (∑ i, c i • d i k)
    rw [_root_.mul_inv_rev, inv_inv, inv_mul_cancel_right] at this
    rw [Finset.sum_apply, Pi.zero_apply, map_zero, map_zero]
    refine this.symm.trans (Eq.trans ?_ (congrFun₂ zero (δ * γ⁻¹) k))
    simp only [map_sum, map_smul, nz_smul, Finset.sum_apply]
    rfl

theorem move {ι : Type} [Fintype ι] {d : ι → Fin n → Qp p ⊗[ℤ_[p]] B} (mem : ∀ i, d i ∈ D σ K ρ) {δ γ u : Γ p} (hu : u ∈ K.fixingSubgroup) {c : ι → B}
    (zero : ∀ k, ∑ i, c i * nz f δ (coeffTensorMap _ (σ (γ * u)) (d i k)) = 0) (k) : ∑ i, c i * nz f δ (coeffTensorMap _ (σ γ) (d i k)) = 0 := by
  have e (i) : nz f δ (coeffTensorMap _ (σ γ) (d i k)) = ∑ l, f (δ ((ρ u).val k l)) * nz f δ (coeffTensorMap _ (σ (γ * u)) (d i l)) := by
    conv_lhs => rw [← mem_D.1 (mem i) u hu]
    simp only [mulVec, dotProduct, map_apply, ← Algebra.smul_def, map_sum, map_smul, nz_smul]
    simp only [h.nz_act, h.mul, _root_.mul_inv_rev, mul_assoc]
  simp only [e, Finset.mul_sum, mul_left_comm (c _)]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, zero, mul_zero, Finset.sum_const_zero]

theorem independent_cosets {ι : Type} [Fintype ι] {d : ι → D σ K ρ} (ind : LinearIndependent (Qp p) d) (δ : Γ p) :
    LinearIndependent B fun i (x : (Γ p ⧸ K.fixingSubgroup) × Fin n) => nz f δ (coeffTensorMap _ (σ x.1.out) ((d i).val x.2)) := by
  refine Fintype.linearIndependent_iff.2 fun c zero => Fintype.linearIndependent_iff.1
    (h.independent (ind.map' (D σ K ρ).subtype (Submodule.ker_subtype _)) δ) c (funext₂ fun γ k => ?_)
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K.fixingSubgroup γ
  simp only [Finset.sum_apply]
  refine h.move (fun i => (d i).2) u.2 (fun l => ?_) k
  rw [← hu]
  exact (Finset.sum_apply ..).symm.trans (congrFun zero (γ, l))

theorem independent_part {ι : Type} [Fintype ι] {d : ι → Fin n → Qp p ⊗[ℤ_[p]] B} (ind : LinearIndependent (Qp p) d) (mem : ∀ i, d i ∈ D σ K ρ)
    {τ : Γ p} (part : ∀ i, ∀ a ∈ K, ((1 : Qp p) ⊗ₜ[ℤ_[p]] f a) • d i = τ a • d i) : LinearIndependent B fun i k => nz f τ⁻¹ (d i k) := by
  refine Fintype.linearIndependent_iff.2 fun c zero => Fintype.linearIndependent_iff.1 (h.independent ind τ⁻¹) c (funext₂ fun γ k => ?_)
  simp only [Finset.sum_apply]
  by_cases hγ : γ ∈ K.fixingSubgroup
  · refine h.move mem (inv_mem hγ) (fun l => ?_) k
    simp only [mul_inv_cancel, h.nz_act, h.one, inv_one, one_mul]
    exact (Finset.sum_apply ..).symm.trans (congrFun zero l)
  rw [IntermediateField.mem_fixingSubgroup_iff] at hγ
  push Not at hγ
  obtain ⟨a, ha, ne⟩ := hγ
  refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (by_contra fun no => ne (f.toRingHom.injective (mul_right_cancel₀ no ?_)))
  have := congrArg (fun x => nz f τ⁻¹ (coeffTensorMap _ (σ γ) x)) (congrFun (part i a ha) k)
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_smul, nz_smul] at this
  rw [h.nz_act, nz_one, h.act] at this
  simpa using this

variable [fin : FiniteDimensional ℚ_[p] K]

theorem rank_le : Module.rank (Qp p) (D σ K ρ) ≤ (n * finrank ℚ_[p] K : ℕ) := by
  have := K.fixingSubgroup.quotient_finite_of_isOpen K.fixingSubgroup_isOpen
  have := Fintype.ofFinite (Γ p ⧸ K.fixingSubgroup)
  refine _root_.rank_le fun s ind => ?_
  have := (h.independent_cosets ind 1).fintype_card_le_finrank
  rwa [finrank_fintype_fun_eq_card, card_eq, Fintype.card_coe] at this

theorem finite : FiniteDimensional (Qp p) (D σ K ρ) := finite_of_rank_le _ h.rank_le

theorem span_eq_top (e : finrank (Qp p) (D σ K ρ) = n * finrank ℚ_[p] K) : Submodule.span (Qp p ⊗[ℤ_[p]] B) (D σ K ρ).carrier = ⊤ := by
  classical
  have := K.fixingSubgroup.quotient_finite_of_isOpen K.fixingSubgroup_isOpen
  have := Fintype.ofFinite (Γ p ⧸ K.fixingSubgroup)
  obtain ⟨b⟩ := nonempty_basis (D σ K ρ) h.finite (e.trans card_eq.symm)
  let M := Matrix.of fun x y : (Γ p ⧸ K.fixingSubgroup) × Fin n => coeffTensorMap _ (σ x.1.out) ((b y).val x.2)
  have unit : IsUnit M := (isUnit_iff_isUnit_det M).2 (isUnit_of_nz (f := f) fun δ => by
    rw [RingHom.map_det]
    exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (h.independent_cosets b.linearIndependent δ))).ne_zero)
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K.fixingSubgroup 1
  rw [one_mul] at hu
  refine Submodule.eq_top_iff'.2 fun v => ?_
  obtain ⟨c, hc⟩ := mulVec_surjective_iff_isUnit.2 unit fun x => ((ρ u)⁻¹.val.map (algebraMap _ _) *ᵥ v) x.2
  have eq : v = ∑ y, c y • (b y).val := by
    have : (ρ u)⁻¹.val.map (algebraMap _ _) *ᵥ v = ∑ y, c y • fun i => coeffTensorMap _ (σ u) ((b y).val i) := funext fun i => by
      rw [← congrFun hc ((1 : Γ p), i), Finset.sum_apply, ← hu]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [← one_mulVec v, ← map_inv_mul (algebraMap (Qp p) _) (ρ u), ← mulVec_mulVec, this, mulVec_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [mulVec_smul, mem_D.1 (b y).2 u u.2]
  rw [eq]
  exact sum_mem fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span (b y).2)

theorem fixed_iff {x : Qp p ⊗[ℤ_[p]] B} : (∀ g ∈ K.fixingSubgroup, coeffTensorMap _ (σ g) x = x) ↔
    x ∈ Submodule.span (Qp p) {y | ∃ a ∈ K, y = (1 : Qp p) ⊗ₜ[ℤ_[p]] f a} := by
  refine ⟨fun k => ?_, fun k g hg => (Submodule.span_le (p := LinearMap.eqLocus (coeffTensorMap (Qp p) (σ g)).toLinearMap .id)).2 ?_ k⟩
  · obtain ⟨ι, s, b, l, e⟩ := Z.co_rep (scalars f) x
    rw [e]
    refine sum_mem fun i _ => ?_
    obtain ⟨a, ha, ea⟩ := (h.fixed K fin (Z.co (scalars f) (l i) x)).1 fun g hg => by rw [← Z.co_cmap_eq_map_co _ (scalars f), k g hg]
    rw [ea, ← mul_one (b i), ← smul_eq_mul, ← smul_tmul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · rintro _ ⟨a, ha, rfl⟩
    exact congrArg ((1 : Qp p) ⊗ₜ[ℤ_[p]] ·) ((h.fixed K fin _).2 ⟨a, ha, rfl⟩ g hg)

theorem finrank_of_hasBasis (b : HasBasis σ K ρ) : finrank (Qp p) (D σ K ρ) = n * finrank ℚ_[p] K := by
  obtain ⟨W, hW⟩ := b
  let a := finBasis ℚ_[p] K
  have := card_mul_le (D σ K ρ) h.finite (independent_tmul (f := f) a.linearIndependent) W fun i j =>
    smul_mem (h.fixed_iff.2 (Submodule.subset_span ⟨a i, (a i).2, rfl⟩)) (cols_mem.1 hW j)
  exact (finrank_le_of_rank_le h.rank_le).antisymm this

theorem exists_idempotents : ∃ (s : Finset (Γ p)) (e : Γ p → Qp p ⊗[ℤ_[p]] B), ∑ τ ∈ s, e τ = 1 ∧
    ∀ τ, (∀ g ∈ K.fixingSubgroup, coeffTensorMap _ (σ g) (e τ) = e τ) ∧ ∀ a ∈ K, (1 : Qp p) ⊗ₜ[ℤ_[p]] f a * e τ = τ a • e τ := by
  classical
  have := K.fixingSubgroup.quotient_finite_of_isOpen K.fixingSubgroup_isOpen
  have := Fintype.ofFinite (Γ p ⧸ K.fixingSubgroup)
  choose e he using fun τ : Γ p => (nz_spec f).2.2 (fun δ => if δ * τ ∈ K.fixingSubgroup then 1 else 0) _
    (isOpen_conj K.fixingSubgroup_isOpen τ⁻¹) fun u hu δ => if_congr
      (by rw [← mul_mem_cancel_right (y := δ * τ) (Subgroup.mem_comap.1 hu)]; simp [mul_assoc]) rfl rfl
  refine ⟨Finset.univ.image (Quotient.out : Γ p ⧸ K.fixingSubgroup → Γ p), e, (nz_spec f).1 _ _ fun δ => ?_,
    fun τ => ⟨fun g hg => (nz_spec f).1 _ _ fun δ => ?_, fun a ha => (nz_spec f).1 _ _ fun δ => ?_⟩⟩
  · have iff (c : Γ p ⧸ K.fixingSubgroup) : δ * c.out ∈ K.fixingSubgroup ↔ (δ⁻¹ : Γ p) = c := by
      conv_rhs => rw [← c.out_eq, QuotientGroup.eq, inv_inv]
    rw [Finset.sum_image Quotient.out_injective.injOn]
    simp [he, iff]
  · rw [h.nz_act, he, he, mul_assoc, apply_ite (σ g), map_one, map_zero]
    exact if_congr (mul_mem_cancel_left (inv_mem hg)) rfl rfl
  · rw [map_mul, nz_one, nz_smul, he]
    split_ifs with k
    · exact congrArg (f · * 1) ((IntermediateField.mem_fixingSubgroup_iff ..).1 k a ha).symm
    · rw [mul_zero, mul_zero]

end IsPeriodField

abbrev field (l : Laws p) : Field (BdR p) := have := l.deRham.2.2.1; IsFractionRing.toField (BdRPlus p)

theorem isPeriodField (l : Laws p) (c : Constants p) : letI := field l; IsPeriodField σD (fZ p) :=
  letI := field l; ⟨l.action_deRham.1, l.action_deRham.2.1, l.action_deRham.2.2, c.deRham⟩

theorem mem_dRPart {τ : Γ p} {d} : d ∈ deRhamEmbeddingPart K ρ τ ↔ d ∈ FontaineDdR K ρ ∧ ∀ a ∈ K, ((1 : Qp p) ⊗ₜ[ℤ_[p]] fZ p a) • d = τ a • d := by
  refine and_congr_right' ⟨fun k a ha => ?_, fun k => Submodule.subset_span k⟩
  induction k using Submodule.span_induction with
  | mem x hx => exact hx a ha
  | zero => rw [smul_zero, smul_zero]
  | add x y _ _ hx hy => rw [smul_add, smul_add, hx, hy]
  | smul c x _ hx => rw [smul_comm, hx, smul_comm]

variable (l : Laws p) (c : Constants p)
include l c

theorem finrank_dRPart_le (τ : Γ p) : finrank (Qp p) (deRhamEmbeddingPart K ρ τ) ≤ n := by
  let _ := field l
  refine finrank_le_of_rank_le (rank_le fun s ind => ?_)
  simpa using ((isPeriodField l c).independent_part (ind.map' (deRhamEmbeddingPart K ρ τ).subtype (Submodule.ker_subtype _))
    (fun i => (mem_dRPart.1 i.val.2).1) fun i => (mem_dRPart.1 i.val.2).2).fintype_card_le_finrank

variable [FiniteDimensional ℚ_[p] K]

theorem iSup_dRPart : ⨆ τ, deRhamEmbeddingPart K ρ τ = FontaineDdR K ρ := by
  let _ := field l
  obtain ⟨s, e, one, he⟩ := (isPeriodField l c).exists_idempotents (K := K)
  refine le_antisymm (iSup_le fun _ => inf_le_left) fun d hd => ?_
  rw [← one_smul (Qp p ⊗[ℤ_[p]] BdR p) d, ← one, Finset.sum_smul]
  exact sum_mem fun τ _ => Submodule.mem_iSup_of_mem τ (mem_dRPart.2 ⟨smul_mem (he τ).1 hd, fun a ha =>
    (smul_smul ..).trans ((congrArg (· • d) ((he τ).2 a ha)).trans (smul_assoc ..))⟩)

theorem mulVec_mem_deRhamModule {W : GL (Fin n) (Qp p ⊗[ℤ_[p]] BdR p)}
    (hW : ∀ g ∈ K.fixingSubgroup, (ρ g).val.map (algebraMap _ _) * W.val.map (coeffTensorMap _ (σD g)) = W.val) {x} :
    W.val *ᵥ x ∈ FontaineDdR K ρ ↔ ∀ i, x i ∈ Submodule.span (Qp p) {y | ∃ a ∈ K, y = (1 : Qp p) ⊗ₜ[ℤ_[p]] fZ p a} :=
  letI := field l; (mulVec_mem hW).trans (forall_congr' fun _ => (isPeriodField l c).fixed_iff)

end DeRham

open DeRham

theorem coefficients (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p)) : Coefficients K ρ := fun _ _ _ i _ h =>
  ⟨Eq.congr_left (finrank_eq i h), Eq.congr_left (finrank_eq i h), Eq.congr_left (finrank_eq i h)⟩

theorem deRham (p : ℕ) [Fact p.Prime] (_ : St_words p) (l : Laws p) (c : Constants p) : DeRhamAdmissibility p := fun n K ρ r => by
  let _ := field l
  have := r.finite
  have h := isPeriodField l c
  exact ⟨h.finite, finrank_le_of_rank_le h.rank_le, ⟨fun e => hasBasis_of_span (f := fZ p) (h.span_eq_top e), h.finrank_of_hasBasis⟩,
    h.span_eq_top, fun e => h.finrank_of_hasBasis (hasBasis_of_span (f := fZ p) e)⟩

end MainClauses.ArithmeticGeometry.Ring
