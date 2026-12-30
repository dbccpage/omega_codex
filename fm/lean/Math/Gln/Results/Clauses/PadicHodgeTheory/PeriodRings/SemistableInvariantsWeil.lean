import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.WeilDeligneMatrices

set_option autoImplicit false

noncomputable section

open TensorProduct Matrix PadicHodge

namespace MainClauses.ArithmeticGeometry.Ring.WeilConstants

open WeilMatrix

variable {p : ℕ} [Fact p.Prime] {K L : PadicCoeffField p} {n : ℕ} {ρ : Γ p → GL (Fin n) (Qp p)}

abbrev gal (g : Γ p) : Qp p ⊗[ℤ_[p]] Bst p →ₐ[Qp p] Qp p ⊗[ℤ_[p]] Bst p := coeffTensorMap (Qp p) (σS g)
abbrev tensorFrobenius : Qp p ⊗[ℤ_[p]] Bst p →ₐ[Qp p] Qp p ⊗[ℤ_[p]] Bst p := coeffTensorMap (Qp p) φS
abbrev tensorMonodromy : Qp p ⊗[ℤ_[p]] Bst p →ₗ[Qp p] Qp p ⊗[ℤ_[p]] Bst p := BstMonodromy.baseChange (Qp p)

theorem baseChangeMap_tmul_apply {B B' : Type} [CommRing B] [Algebra ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B'] (f : B →ₐ[ℤ_[p]] B') (a : Qp p) (x) :
    coeffTensorMap (Qp p) f (a ⊗ₜ x) = a ⊗ₜ f x := rfl

theorem mem_unr {a : Qp p} : a ∈ unramifiedPart K ↔ a ∈ K ∧ ∀ g : Γ p, HasDegree g 0 0 → g a = a := by
  rw [unramifiedPart, IntermediateField.mem_inf, IntermediateField.mem_fixedField_iff]
  exact and_congr_right fun _ => ⟨fun h g hg => h g (Subgroup.subset_closure hg),
    fun h g hg => (Subgroup.closure_le (MulAction.stabilizer (Γ p) a)).2 h hg⟩

def ev (δ : Γ p) : Qp p ⊗[ℤ_[p]] Bst p →+* BdR p := (W.nz (W.fZ p) δ).comp (coeffTensorMap (Qp p) (semistableRingToDeRhamRing p)).toRingHom

theorem ev_tmul (δ : Γ p) (a x) : ev δ (a ⊗ₜ x) = W.fZ p (δ a) * semistableRingToDeRhamRing p x := rfl

variable (b : Base p)
include b

theorem ev_gal (δ g : Γ p) (x) : ev (g * δ) (gal g x) = σD g (ev δ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x => rw [baseChangeMap_tmul_apply, ev_tmul, ev_tmul, map_mul, b.laws.toDeRham_act, W.fZ_σ]; rfl
  | add x y a c => simp only [map_add, a, c]

theorem ev_ext {x y : Qp p ⊗[ℤ_[p]] Bst p} (h : ∀ δ, ev δ x = ev δ y) : x = y := W.coeffTensorMap_injective b.inj ((W.nz_spec (W.fZ p)).1 _ _ h)

theorem field : IsField (BdR p) :=
  have := b.laws.deRham.1
  have := b.laws.deRham.2.2.1
  (IsFractionRing.toField (BdRPlus p) (K := BdR p)).toIsField

theorem fZ_inj : Function.Injective (W.fZ p) :=
  have := (field b).nontrivial
  (W.fZ p).toRingHom.injective

theorem fixed_ind (fin : FiniteDimensional ℚ_[p] L) (M : Submodule (Qp p) (Qp p ⊗[ℤ_[p]] Bst p))
    (h : ∀ a ∈ unramifiedPart L, ∀ c, semistableRingToDeRhamRing p c = W.fZ p a → (1 : Qp p) ⊗ₜ c ∈ M) {x} (hx : Fixed gal L x) : x ∈ M := by
  have unit (a : nonZeroDivisors ℤ_[p]) : IsUnit (algebraMap ℤ_[p] (Bst p) a) := by
    have := b.laws.away.2.map (crisToSt p)
    rw [map_natCast] at this
    rw [PadicInt.unitCoeff_spec (nonZeroDivisors.ne_zero a.2), map_mul, map_pow, map_natCast]
    exact ((Units.isUnit _).map _).mul (this.pow _)
  let q : Z.PadicAlgebraStructure p (Bst p) := ⟨IsLocalization.lift unit, fun a => IsLocalization.lift_eq unit a⟩
  obtain ⟨ι, s, u, l, e⟩ := Z.co_rep q x
  rw [e]
  refine sum_mem fun i _ => ?_
  obtain ⟨a, ha, k⟩ := ((b.const.semistable L fin).1 (Z.co q (l i) x)).1 fun g hg => by rw [← Z.co_cmap_eq_map_co q q, hx g hg]
  simpa only [smul_tmul', smul_eq_mul, mul_one] using M.smul_mem (u i) (h a ha _ k)

theorem toDR_galois_equivariant {c a} (h : semistableRingToDeRhamRing p c = W.fZ p a) (g : Γ p) : semistableRingToDeRhamRing p (σS g c) = W.fZ p (g a) := by rw [b.laws.toDeRham_act, h, W.fZ_σ]

theorem tensorFrobenius_pow {F : Γ p} (hF : HasDegree F 1 0) {c a} (h : semistableRingToDeRhamRing p c = W.fZ p a) (k : ℕ) :
    (tensorFrobenius (p := p) ^ k :) ((1 : Qp p) ⊗ₜ c) = (1 : Qp p) ⊗ₜ σS (F ^ k) c := by
  induction k with
  | zero => rw [pow_zero, pow_zero, b.laws.act_one]; rfl
  | succ k ih =>
    rw [pow_succ', AlgHom.mul_apply, ih, baseChangeMap_tmul_apply]
    exact congrArg _ (b.inj (by rw [b.const.frobenius.2 F hF _ _ (toDR_galois_equivariant b h _), toDR_galois_equivariant b h, pow_succ']; rfl))

theorem setup : Setup (gal (p := p)) tensorFrobenius tensorMonodromy where
  nontrivial := have := (field b).nontrivial; (ev 1).domain_nontrivial
  mul g h x := by simpa only [b.words.inducedMapEq] using W.algClosureTensorMap_mul b.laws.act_mul g h x
  σφ g x := by simpa only [b.words.inducedMapEq] using W.tmap_tmap_eq_of_comm_sq (b.laws.act_phi g) x
  σD g x := by simpa only [b.words.inducedMapEq] using (W.baseChange_NS_tmap_comm g x).symm
  Dφ x := by
    rw [← nsmul_eq_mul]
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | tmul a x => rw [baseChangeMap_tmul_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, baseChangeMap_tmul_apply, b.laws.mono_phi, ← nsmul_eq_mul, tmul_smul]
    | add x y a c => simp only [map_add, a, c, smul_add]
  inj := W.coeffTensorMap_injective b.cris.phi_injective
  lin L fin c hc x := by
    refine fixed_ind b fin (LinearMap.eqLocus (tensorMonodromy ∘ₗ LinearMap.mulLeft _ x) (LinearMap.mulLeft _ (tensorMonodromy x))) (fun a ha c e => ?_) hc
    obtain ⟨y, hy⟩ := (b.const.semistable L fin).2 a ha
    obtain rfl : Polynomial.C y = c := b.inj ((b.laws.toDeRham_cris.2 y).trans (hy.trans e.symm))
    change tensorMonodromy (x * _) = tensorMonodromy x * _
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_mul]
    | tmul a x =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      exact congrArg _ ((congrArg Neg.neg (show Polynomial.derivative (x * .C y) = Polynomial.derivative x * .C y by simp)).trans (neg_mul _ _).symm)
    | add x y a c => simp only [add_mul, map_add, a, c]
  frob L fin c hc g i j d := by
    refine fixed_ind b fin (LinearMap.eqLocus (tensorFrobenius (p := p) ^ j * gal g :).toLinearMap (tensorFrobenius (p := p) ^ i :).toLinearMap) (fun a ha c e => ?_) hc
    obtain ⟨F, hF⟩ := b.const.frobenius.1
    change (tensorFrobenius (p := p) ^ j :) (1 ⊗ₜ σS g c) = (tensorFrobenius (p := p) ^ i :) (1 ⊗ₜ c)
    rw [tensorFrobenius_pow b hF e, tensorFrobenius_pow b hF (toDR_galois_equivariant b e g)]
    refine congrArg _ (b.inj ?_)
    rw [toDR_galois_equivariant b (toDR_galois_equivariant b e g), toDR_galois_equivariant b e]
    have := (mem_unr.1 ha).2 _ (deg_div (h := F ^ j * g) (deg_add (deg_pow hF i) j) (by rw [add_comm i]; exact deg_mul (deg_pow hF j) d))
    conv_rhs => rw [← this, ← AlgEquiv.mul_apply, mul_inv_cancel_left]
    rfl

theorem dense {F : Γ p} (hF : HasDegree F 1 0) {H : Subgroup (Γ p)} (op : IsOpen (H : Set (Γ p))) (le : Z.InertiaSubgroup₂ p ≤ H) (mem : F ∈ H) : H = ⊤ := by
  have e : (IntermediateField.fixedField H).fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen op⟩
  have fin := (InfiniteGalois.isOpen_iff_finite (IntermediateField.fixedField H)).1 (by rwa [e])
  rw [← e, show IntermediateField.fixedField H = ⊥ from eq_bot_iff.2 fun a ha => ?_, IntermediateField.fixingSubgroup_bot]
  have fix := (IntermediateField.mem_fixedField_iff _ _).1 ha
  obtain ⟨x, hx⟩ := (b.const.semistable _ fin).2 a (mem_unr.2 ⟨ha, fun g hg => fix g (le ((b.words.deg g 0 0).2 hg))⟩)
  have := b.const.frobenius.2 F hF _ _ ((b.laws.toDeRham_cris.2 x).trans hx)
  rw [fix F mem, show φS (crisToSt p x) = crisToSt p (φB x) from W.φS_C x, b.laws.toDeRham_cris.2, ← hx] at this
  obtain ⟨r, hr⟩ := (b.cris.fundamental.1 (W.fZ p a)).1 ⟨⟨x, b.cris.injective.2 this, hx⟩, G.fD p a, by rw [zpow_zero, Units.val_one, one_mul]; rfl⟩
  exact ⟨r, (fZ_inj b hr).symm⟩

theorem cyclic {F : Γ p} (hF : HasDegree F 1 0) {H : Subgroup (Γ p)} [H.Normal] (op : IsOpen (H : Set (Γ p))) (le : Z.InertiaSubgroup₂ p ≤ H)
    (q : Γ p ⧸ H) : ∃ k : ℕ, (F : Γ p ⧸ H) ^ k = q := by
  have := H.quotient_finite_of_isOpen op
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have sub : H ≤ (Subgroup.zpowers (F : Γ p ⧸ H)).comap (QuotientGroup.mk' H) := (QuotientGroup.ker_mk' H).ge.trans (Subgroup.ker_le_comap _ _)
  exact mem_powers_iff_mem_zpowers.2
    ((dense b hF (Subgroup.isOpen_mono sub op) (le.trans sub) (Subgroup.mem_zpowers _)).ge (Subgroup.mem_top g))

theorem normal {H : Subgroup (Γ p)} (op : IsOpen (H : Set (Γ p))) (le : Z.InertiaSubgroup₂ p ≤ H) : H.Normal := by
  obtain ⟨F, hF⟩ := b.const.frobenius.1
  have := H.quotient_finite_of_isOpen op
  have := H.finiteIndex_of_finite_quotient
  have cyc := cyclic b hF (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (H.isClosed_of_isOpen op)))
    (Subgroup.normal_le_normalCore.2 le)
  refine ⟨fun u hu g => (mul_mem_cancel_left (inv_mem hu)).1 (H.normalCore_le (QuotientGroup.eq.1 ?_))⟩
  obtain ⟨i, hi⟩ := cyc u
  obtain ⟨j, hj⟩ := cyc g
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← hi, ← hj, pow_mul_comm, mul_inv_cancel_right]

theorem idem (H : Subgroup (Γ p)) [H.Normal] [Fintype (Γ p ⧸ H)] (op : IsOpen (H : Set (Γ p))) (le : Z.InertiaSubgroup₂ p ≤ H) :
    ∃ e : Γ p ⧸ H → Qp p ⊗[ℤ_[p]] Bst p, CompleteOrthogonalIdempotents e ∧ ∀ g q, gal g (e q) = e (g * q) := by
  obtain ⟨e, he, act⟩ := Z.idem_B H op le
  refine ⟨_, he.map (coeffTensorMap (Qp p) (crisToSt p)).toRingHom, fun g q => ?_⟩
  have := W.cmap_tmap_eq_tmap_cmap (f := crisToSt p) (fun x => (W.galois_bst_C g x).symm) (e q)
  rw [act, b.words.inducedMapEq] at this
  exact this.symm

theorem eigen (fin : FiniteDimensional ℚ_[p] L) {V : Type} [AddCommGroup V] [Module (Qp p) V] [Module (Qp p ⊗[ℤ_[p]] Bst p) V]
    [IsScalarTower (Qp p) (Qp p ⊗[ℤ_[p]] Bst p) V] {v : V} {τ : Γ p}
    (h : ∀ a ∈ L, ∀ c, semistableRingToDeRhamRing p c = W.fZ p a → ((1 : Qp p) ⊗ₜ[ℤ_[p]] c) • v = τ a • v) {x} (hx : Fixed gal L x) : ∃ s : Qp p, s • v = x • v :=
  Submodule.mem_span_singleton.1 (fixed_ind b fin ((Submodule.span (Qp p) {v}).comap ((LinearMap.toSpanSingleton _ _ v).restrictScalars _))
    (fun a ha c e => Submodule.mem_span_singleton.2 ⟨_, (h a (mem_unr.1 ha).1 c e).symm⟩) hx)

theorem exists_prim (fin : FiniteDimensional ℚ_[p] L) (τ : Γ p) : ∃ e, IsPrimitiveInvariantIdempotent gal tensorFrobenius L e ∧ IsIdempotentElem e ∧
    ∀ (n : ℕ) (ρ : Γ p → GL (Fin n) (Qp p)) d, d ∈ stPart L ρ τ ↔ d ∈ FontaineDst L ρ ∧ e • d = d := by
  classical
  obtain ⟨F, hF⟩ := b.const.frobenius.1
  let H := (unramifiedPart L).fixingSubgroup
  have sub : L.fixingSubgroup ≤ H := IntermediateField.fixingSubgroup_antitone inf_le_left
  have op := Subgroup.isOpen_mono sub L.fixingSubgroup_isOpen
  have le : Z.InertiaSubgroup₂ p ≤ H := fun g hg => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha => (mem_unr.1 ha).2 g ((b.words.deg g 0 0).1 hg)
  have := normal b op le
  have := H.quotient_finite_of_isOpen op
  have := Fintype.ofFinite (Γ p ⧸ H)
  have := (field b).isDomain
  obtain ⟨e, he, act⟩ := idem b H op le
  obtain ⟨q, hq⟩ : ∃ q, ev τ⁻¹ (e q) ≠ 0 := by
    by_contra! h
    simpa [h] using (he.map (ev τ⁻¹)).complete
  have fix : Fixed gal L (e q) := fun g hg => by rw [act, (QuotientGroup.eq_one_iff g).2 (sub hg), one_mul]
  have eig : ∀ a ∈ L, ∀ c, semistableRingToDeRhamRing p c = W.fZ p a → ((1 : Qp p) ⊗ₜ[ℤ_[p]] c) • e q = τ a • e q := fun a ha c hc => ev_ext b fun δ => by
    obtain ⟨a', ha', k⟩ := ((b.const.semistable L fin).1 c).1 fun g hg =>
      b.inj (by rw [toDR_galois_equivariant b hc, (L.mem_fixingSubgroup_iff _).1 hg a ha, hc])
    obtain rfl := fZ_inj b (hc.symm.trans k)
    rw [smul_eq_mul, Algebra.smul_def, map_mul, map_mul, Algebra.TensorProduct.algebraMap_apply, ev_tmul, ev_tmul, map_one, map_one, map_one,
      one_mul, mul_one, hc]
    by_cases h : δ * τ ∈ H
    · exact congrArg (W.fZ p · * _) ((IntermediateField.mem_fixingSubgroup_iff _ _).1 h a ha').symm
    · have one := ev_gal b τ⁻¹ (δ * τ) (e q)
      rw [act, mul_inv_cancel_right, (IsIdempotentElem.iff_eq_zero_or_one.1 ((he.idem q).map (ev τ⁻¹))).resolve_left hq, map_one] at one
      have two := congrArg (ev δ) (he.ortho (i := ↑(δ * τ) * q) (j := q) fun k => h ((QuotientGroup.eq_one_iff _).1 (mul_eq_right.1 k)))
      beta_reduce at two
      rw [map_mul, one, one_mul, map_zero] at two
      rw [two, mul_zero, mul_zero]
  have pw (k : ℕ) : (tensorFrobenius (p := p) ^ k :) (e q) = e (F ^ k * q) := by
    rw [← (setup b).frob L fin _ fix _ _ _ (deg_pow hF k), act]; rfl
  choose k hk using fun q' => cyclic b hF op le (q' * q⁻¹)
  refine ⟨e q, ⟨fin, fix, fun x hx => (eigen b fin eig hx).imp fun s hs => ?_, ⟨_, inferInstance, k, ?_⟩, Fintype.card (Γ p ⧸ H) - 1, ?_⟩,
    he.idem q, fun n ρ d => and_congr_right fun _ => ⟨fun h => ?_, fun h => Submodule.subset_span fun a ha c hc => ?_⟩⟩
  · rw [mul_comm, mul_comm (e q), ← Algebra.smul_def, hs, smul_eq_mul]
  · simpa only [pw, hk, inv_mul_cancel_right] using he
  · rw [pw, Nat.sub_add_cancel Fintype.card_pos, pow_card_eq_one, one_mul]
  · refine (Submodule.span_le (p := LinearMap.eqLocus (e q • LinearMap.id) LinearMap.id)).2 (fun d h => ?_) h
    obtain ⟨s, hs⟩ := eigen b fin (v := (d, e q)) (fun a ha c hc => Prod.ext (h a ha c hc) (eig a ha c hc)) fix
    obtain rfl : s = 1 := smul_left_injective (Qp p) (fun k : e q = 0 => hq (by rw [k, map_zero]))
      ((congrArg Prod.snd hs).trans ((he.idem q).eq.trans (one_smul _ _).symm))
    exact (congrArg Prod.fst hs).symm.trans (one_smul _ _)
  · rw [← h, ← smul_assoc, eig a ha c hc, smul_assoc]

theorem descent (rep : IsRep K ρ) (fin : FiniteDimensional ℚ_[p] L) (le : K ≤ L) {V : GL (Fin n) (Qp p ⊗[ℤ_[p]] Bst p)} (inv : IsInvariantMatrix gal ρ L V.val)
    (h : ∀ g ∈ K.fixingSubgroup, HasDegree g 0 0 → ac gal ρ g V.val = V.val) : HasBasis σS K ρ := by
  let H := Z.InertiaSubgroup₂ p ⊔ L.fixingSubgroup
  have op : IsOpen (H : Set (Γ p)) := Subgroup.isOpen_mono le_sup_right L.fixingSubgroup_isOpen
  have := normal b op le_sup_left
  have := H.quotient_finite_of_isOpen op
  have := Fintype.ofFinite (Γ p ⧸ H)
  obtain ⟨e, he, act⟩ := idem b H op le_sup_left
  refine W.IsAdmissibleOver.desc (σ := gal) (setup b).mul H e he act ((b.words.rep n K ρ).2 rep) ⟨V, fun g hg => ?_⟩
  obtain ⟨i, hi, u, hu, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hg.2
  have hu' := IntermediateField.fixingSubgroup_antitone le hu
  have hi' := (mul_mem_cancel_right hu').1 hg.1
  change ac gal ρ (i * u) V.val = V.val
  rw [(setup b).ac_ac (rep.mul _ hi' _ hu'), inv u hu, h i hi' ((b.words.deg i 0 0).1 hi)]

end MainClauses.ArithmeticGeometry.Ring.WeilConstants
