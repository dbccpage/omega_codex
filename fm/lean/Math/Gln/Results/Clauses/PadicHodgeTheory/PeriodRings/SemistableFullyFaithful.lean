import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.DeRhamFiltration

set_option autoImplicit false

noncomputable section

open TensorProduct Matrix PadicHodge PadicHodge.G

namespace MainClauses.ArithmeticGeometry.Ring

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

open FiltrationComponents DeRhamFiltrationJumps

namespace Faithful

theorem mono_mul (x y : Bst p) : BstMonodromy (x * y) = BstMonodromy x * y + x * BstMonodromy y := by
  change -Polynomial.derivative (x * y) = -Polynomial.derivative x * y + x * -Polynomial.derivative y
  rw [Polynomial.derivative_mul]
  ring

theorem baseChange_NS_mul_leibniz (x y : Qp p ⊗[ℤ_[p]] Bst p) :
    BstMonodromy.baseChange (Qp p) (x * y) = BstMonodromy.baseChange (Qp p) x * y + x * BstMonodromy.baseChange (Qp p) y := by
  induction x with
  | tmul a x =>
    induction y with
    | tmul b y => simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul, mono_mul, tmul_add]
    | add y z hy hz => simp only [mul_add, map_add, hy, hz]; ring
  | add x z hx hz => simp only [add_mul, map_add, hx, hz]; ring

theorem exists_coords (l : Laws p) : ∃ q : Z.PadicAlgebraStructure p (Bst p), ∀ r, BstMonodromy (q.q r) = 0 := by
  have u : ∀ y : nonZeroDivisors ℤ_[p], IsUnit (algebraMap ℤ_[p] (Bcris p) y) := fun y => by
    rw [PadicInt.unitCoeff_spec (nonZeroDivisors.ne_zero y.2), map_mul, map_pow, map_natCast]
    exact ((Units.isUnit _).map _).mul (l.away.2.pow _)
  exact ⟨⟨(crisToSt p).toRingHom.comp (IsLocalization.lift (S := ℚ_[p]) u), fun a =>
    (congrArg (crisToSt p) (IsLocalization.lift_eq (S := ℚ_[p]) u a)).trans (AlgHom.commutes _ a)⟩,
    fun r => (l.mono_exact.2.1 _).2 ⟨_, rfl⟩⟩

theorem constant (b : Base p) {x : Qp p ⊗[ℤ_[p]] Bst p} (h1 : coeffTensorMap _ φS x = x) (h2 : BstMonodromy.baseChange _ x = 0)
    (h3 : coeffTensorMap _ (semistableRingToDeRhamRing p) x ∈ (deRhamFiltration p 0).baseChange (Qp p)) : ∃ c : Qp p, algebraMap _ _ c = x := by
  obtain ⟨q, hq⟩ := exists_coords b.laws
  obtain ⟨ι, s, v, l, e⟩ := Z.co_rep q x
  rw [e]
  refine sum_mem (S := (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)).range) fun i _ => ?_
  have k : ∀ x, Z.co q (l i) (BstMonodromy.baseChange _ x) = BstMonodromy (Z.co q (l i) x) := fun x => by
    induction x with
    | tmul a x => rw [LinearMap.baseChange_tmul, Z.co_tmul, Z.co_tmul, mono_mul, hq, zero_mul, zero_add]
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨w, hw⟩ := (b.laws.mono_exact.2.1 (Z.co q (l i) x)).1 (by rw [← k, h2, map_zero])
  change crisToSt p w = _ at hw
  obtain ⟨a, ha⟩ := (b.cris.fundamental.1 (semistableRingToDeRhamRing p (Z.co q (l i) x))).1
    ⟨⟨w, b.laws.mono_exact.1 ((W.φS_C w).symm.trans (by
        change φS (crisToSt p w) = _
        rw [hw, ← Z.co_cmap_eq_map_co q q, h1])), by rw [← hw, b.laws.toDeRham_cris.2]⟩, by
      rw [← Z.co_cmap_eq_map_co q Z.q2]
      exact mem_baseChange_induction (P := fun x => Z.co Z.q2 (l i) x ∈ deRhamFiltration p 0) (fun a c hc => zero_mul_mem (d_mem _) hc)
        (fun x y hx hy => by rw [map_add]; exact add_mem hx hy) h3⟩
  refine ⟨v i * algebraMap _ _ a, W.coeffTensorMap_injective b.inj ((W.nz_spec (W.fZ p)).1 _ _ fun δ => ?_)⟩
  rw [AlgHom.commutes, W.nz_alg, baseChangeMap_apply_tmul, W.nz_tmul, ha, map_mul, map_mul, AlgEquiv.commutes]

theorem ext_of_basis {R : Type} [CommRing R] {m : ℕ} {X Y : Matrix (Fin m) (Fin n) R} {V : Matrix (Fin n) (Fin n) R}
    (u : IsUnit V) (h : ∀ l, X *ᵥ V.col l = Y *ᵥ V.col l) : X = Y := by
  obtain ⟨V, rfl⟩ := u
  have : X * V.val = Y * V.val := by
    ext k l
    exact congrFun (h l) k
  simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using congrArg (· * V⁻¹.val) this

theorem map_alg {B B' : Type} [CommRing B] [Algebra ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B'] (f : B →ₐ[ℤ_[p]] B') {m : ℕ}
    (X : Matrix (Fin m) (Fin n) (Qp p)) : (X.map (algebraMap _ _)).map (coeffTensorMap (Qp p) f) = X.map (algebraMap _ _) := by
  ext k l
  exact (coeffTensorMap (Qp p) f).commutes (X k l)

theorem cmap_semistableToDeRham_equivariant (l : Laws p) (g : Γ p) (x) :
    coeffTensorMap (Qp p) (σD g) (coeffTensorMap _ (semistableRingToDeRhamRing p) x) = coeffTensorMap _ (semistableRingToDeRhamRing p) (coeffTensorMap _ (σS g) x) := by
  induction x with
  | tmul a x => simp only [baseChangeMap_apply_tmul, l.toDeRham_act]
  | add x y hx hy => simp only [map_add, hx, hy]

end Faithful

open Faithful

theorem fullyFaithful (b : Base p) (s : St_basis p)
    (A : ∀ (n : ℕ) (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p)), IsRep K ρ → Admissibility K ρ)
    (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p)) (h : IsRep K ρ) (hs : IsSemistable K ρ) : FullyFaithful K ρ := by
  intro n' ρ' _ _ f F hφ hN hF hfil
  have a := A n K ρ h
  obtain ⟨V, hV⟩ := (s n K ρ h).2.1.1 hs
  let ι := coeffTensorMap (Qp p) (semistableRingToDeRhamRing p)
  have ιi : Function.Injective ι := W.coeffTensorMap_injective b.inj
  have st : ∀ m d, semistableToDeRham p (Qp p) m d = ι ∘ d := fun m d => onPeriods_alg _ d
  have hc : ∀ l, V.val.col l ∈ FontaineDst K ρ := fun l => mem_D.2 fun g hg => funext fun k => congrFun (congrFun (hV g hg) k) l
  let Y : Matrix (Fin n') (Fin n) (Qp p ⊗[ℤ_[p]] Bst p) := .of fun k l => (f ⟨_, hc l⟩).val k
  let V' := GeneralLinearGroup.map ι.toRingHom V
  have hV' : ∀ g ∈ K.fixingSubgroup, (ρ g).val.map (algebraMap _ _) * V'.val.map (coeffTensorMap (Qp p) (σD g)) = V'.val := fun g hg => by
    have := congrArg (·.map ι) (hV g hg)
    simp only [Matrix.map_mul] at this
    rw [map_alg] at this
    refine Eq.trans (congrArg _ ?_) this
    ext k l
    exact cmap_semistableToDeRham_equivariant b.laws g (V.val k l)
  have mem : ∀ d ∈ FontaineDst K ρ, ∀ c ∈ K, ((1 : Qp p) ⊗ₜ[ℤ_[p]] W.fZ p c) • semistableToDeRham p _ n d ∈ FontaineDdR K ρ := fun d hd c hc =>
    a.overK_le.2.1 (Submodule.subset_span ⟨c, hc, d, hd, rfl⟩)
  obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin n') (Fin n) (Qp p ⊗[ℤ_[p]] Bst p), ∀ e : FontaineDdR K ρ, (F e).val = X.map ι *ᵥ e.val := by
    refine ⟨Y * V⁻¹.val, fun e => ?_⟩
    have h1 := e.2
    rw [← mulVec_inv V' e.val, mulVec_mem_D hV'] at h1
    have : ∀ l, ∃ x : FontaineDdR K ρ, x.val = (V'⁻¹.val *ᵥ e.val) l • ι ∘ V.val.col l ∧
        (F x).val = (V'⁻¹.val *ᵥ e.val) l • ι ∘ Y.col l := fun l =>
      inv_induction b.const h.finite (P := fun z => ∃ x : FontaineDdR K ρ, x.val = z • ι ∘ V.val.col l ∧ (F x).val = z • ι ∘ Y.col l)
        ⟨0, by simp, by simp⟩
        (fun r c hc' => by
          rw [← mul_one r, ← smul_eq_mul, ← smul_tmul', smul_assoc, smul_assoc, ← st, ← st]
          exact ⟨r • ⟨_, mem _ (hc l) c hc'⟩, rfl, by rw [map_smul, Submodule.coe_smul, hF c hc' ⟨_, hc l⟩ _ rfl]; rfl⟩)
        (fun _ _ ⟨x, x1, x2⟩ ⟨y, y1, y2⟩ => ⟨x + y, by rw [add_smul, ← x1, ← y1]; rfl, by rw [add_smul, ← x2, ← y2, map_add]; rfl⟩)
        fun g hg => h1 g hg l
    choose x x1 x2 using this
    have : e = ∑ l, x l := Subtype.ext ((mulVec_inv V' e.val).symm.trans (by
      rw [Submodule.coe_sum]
      ext k
      rw [Finset.sum_apply, eq_comm]
      exact Finset.sum_congr rfl fun l _ => by rw [x1, mul_comm]; rfl))
    rw [Matrix.map_mul, ← mulVec_mulVec]
    conv_lhs => rw [this, map_sum, Submodule.coe_sum]
    ext k
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [x2, mul_comm]; rfl
  have hf : ∀ d : FontaineDst K ρ, (f d).val = X *ᵥ d.val := fun d => ιi.comp_left (by
    have := (hF 1 (one_mem K) d ⟨_, mem _ d.2 1 (one_mem K)⟩ rfl).symm.trans (hX _)
    simp only [map_one, ← Algebra.TensorProduct.one_def, one_smul, st, ← comp_mulVec] at this
    exact this)
  have unit : ∀ j : Bst p →ₐ[ℤ_[p]] Bst p, IsUnit (V.val.map (coeffTensorMap (Qp p) j)) := fun j =>
    (GeneralLinearGroup.map (coeffTensorMap (Qp p) j).toRingHom V).isUnit
  have h1 : X.map (coeffTensorMap _ φS) = X := ext_of_basis (unit φS) fun l => by
    have := hφ ⟨_, hc l⟩ ⟨_, a.isocrystal.1.phi _ (hc l)⟩ rfl
    simp only [hf, semistableFrobenius, onPeriods_alg, comp_mulVec] at this
    exact this.symm
  have h2 : X.map (BstMonodromy.baseChange (Qp p)) = 0 := ext_of_basis V.isUnit fun l => funext fun k => by
    have := congrFun (hN ⟨_, hc l⟩ ⟨_, a.isocrystal.1.mono _ (hc l)⟩ rfl) k
    rw [hf, hf] at this
    change ∑ j, X k j * BstMonodromy.baseChange (Qp p) (V.val j l) = BstMonodromy.baseChange (Qp p) (∑ j, X k j * V.val j l) at this
    simp only [map_sum, baseChange_NS_mul_leibniz, Finset.sum_add_distrib, right_eq_add] at this
    rw [zero_mulVec]
    exact this
  have h3 : ∀ x ∈ DeRhamFiltrationTensor p (Qp p) n 0, X.map ι *ᵥ x ∈ DeRhamFiltrationTensor p (Qp p) n' 0 := by
    change DeRhamFiltrationTensor p (Qp p) n 0 ≤ (DeRhamFiltrationTensor p (Qp p) n' 0).comap ((X.map ι).mulVecLin.restrictScalars (Qp p))
    rw [(filtration_of b h ⟨V', hV'⟩).strict 0, Submodule.span_le]
    rintro _ ⟨j, c, hc, d, hd, rfl⟩
    change X.map ι *ᵥ _ ∈ DeRhamFiltrationTensor p (Qp p) n' 0
    rw [mulVec_smul]
    exact smul_mem_Fil hc (hX ⟨d, hd.1⟩ ▸ hfil j ⟨d, hd.1⟩ hd.2)
  have : ∀ k l, ∃ c : Qp p, algebraMap _ _ c = X k l := fun k l =>
    constant b (congrFun (congrFun h1 k) l) (congrFun (congrFun h2 k) l) (by
      have := h3 (Pi.single l 1) (mem_Fil_iff.2 fun δ j => by
        rw [Pi.apply_single (fun _ => W.nz (W.fZ p) δ) fun _ => map_zero _, map_one, Pi.single_apply]
        split_ifs
        · exact map_one (W.fZ p) ▸ f_mem 1
        · exact zero_mem _) k trivial
      rwa [mulVec_single_one] at this)
  choose c hc' using this
  obtain rfl : (Matrix.of c).map (algebraMap _ _) = X := Matrix.ext hc'
  have : Nontrivial (Qp p ⊗[ℤ_[p]] Bst p) := ((W.nz (W.fZ p) 1).comp ι.toRingHom).domain_nontrivial
  have inj := Matrix.map_injective (m := Fin n') (n := Fin n) (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)).injective
  refine ⟨.of c, ⟨fun g hg => inj (ext_of_basis (unit (σS g)) fun l => ?_), hf⟩, fun X' hX' =>
    inj (ext_of_basis V.isUnit fun l => (hX'.2 ⟨_, hc l⟩).symm.trans (hf _))⟩
  have := mem_D.1 (f ⟨_, hc l⟩).2 g hg
  rw [hf, comp_mulVec, map_alg] at this
  simp only [Matrix.map_mul, ← mulVec_mulVec]
  exact (congrArg _ (mem_D.1 (hc l) g hg)).trans this.symm

end MainClauses.ArithmeticGeometry.Ring
