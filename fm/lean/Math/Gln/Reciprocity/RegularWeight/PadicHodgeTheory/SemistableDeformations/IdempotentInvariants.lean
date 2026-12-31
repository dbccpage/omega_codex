import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.MinorsFiltrationOrder
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Minors.OrthogonalIdempotentBasis
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Points
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Freeness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
section

open scoped TensorProduct
open PadicHodge PadicHodge.G PadicHodge.Z PadicHodge.W

namespace SemistableCompatibility.InvariantsIdempotentSpan
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem galoisActionTensor_mul (g h : Γ p) (x : TT p) : galoisActionTensor g (galoisActionTensor h x) = galoisActionTensor (g * h) x := (algClosureTensorMap_mul σT_mul g h x).symm

theorem inv_base {y : B1 p} (h : ∀ g, σT _ g y = y) : ∃ a, y = bT p _ (padicToBmaxPlus a) := by
  obtain ⟨j, w, e⟩ := inv_plus (U := ⊤) isOpen_univ (y := y) fun g _ => ⟨0, by simp [h g]⟩
  have hw : ∀ g, (mσ _ g).B w = w := fun g => bT_injective coef_padicInt₂ (by rw [← σT_b, ← e, σT_φm, h g])
  obtain ⟨a, ha⟩ := B_inv 0 (x := w) (by simpa using hw)
  rw [pow_zero, mul_one] at ha
  refine ⟨a, by_contra fun hne => ?_⟩
  have hu := T_unit (U := ⊤) isOpen_univ (sub_ne_zero.2 hne) fun g _ => by rw [map_sub, h g, σT_b, mor_q]
  refine (hu.map (φT ^ j)).ne_zero ?_
  rw [AlgHom.coe_pow, iterate_map_sub, e, ha, φm_b, Function.iterate_fixed (mor_q _ a), sub_self]

theorem inv_tens {w : TT p} (h : ∀ g, galoisActionTensor g w = w) : ∃ c, w = algebraMap (Qp p) _ c := by
  obtain ⟨ι, s, b, l, e1⟩ := co_rep q1 w
  choose a ha using fun l => inv_base (y := co q1 l w) fun g => by rw [← co_tmap_eq_map_co, h g]
  refine ⟨∑ i ∈ s, a (l i) • b i, e1.trans ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ha]; exact ((q_tmul q1 _ _ 1).trans (by rw [mul_one]; rfl)).symm

theorem idem_T (Z : Subgroup (Γ p)) [Z.Normal] [Fintype (Γ p ⧸ Z)] (ho : IsOpen (Z : Set (Γ p)))
    (hI : InertiaSubgroup₂ p ≤ Z) : ∃ e : Γ p ⧸ Z → TT p, CompleteOrthogonalIdempotents e ∧
      ∀ (g : Γ p) q, galoisActionTensor g (e q) = e (g * q) := by
  obtain ⟨e, e1, e2⟩ := idem_B Z ho hI
  refine ⟨coeffTensorMap (Qp p) (βT ℤ_[p]) ∘ e, e1.map (coeffTensorMap (Qp p) (βT ℤ_[p])).toRingHom, fun g q => ?_⟩
  simp only [Function.comp_apply]
  rw [← e2 g q]
  exact (cmap_tmap_eq_tmap_cmap (βT_σ g) (e q)).symm

theorem avg_idem (Z : Subgroup (Γ p)) [Z.Normal] [Fintype (Γ p ⧸ Z)] (e : Γ p ⧸ Z → TT p)
    (he : CompleteOrthogonalIdempotents e) (hσ : ∀ (g : Γ p) q, galoisActionTensor g (e q) = e (g * q))
    {y : TT p} (hy : ∀ g ∈ Z, galoisActionTensor g y = y) (q : Γ p ⧸ Z) : ∃ c, e q * y = algebraMap (Qp p) _ c * e q := by
  have hx : ∀ z ∈ Z, galoisActionTensor z (e q * y) = e q * y := fun z hz => by
    rw [map_mul, hy z hz, hσ, (QuotientGroup.eq_one_iff z).2 hz, one_mul]
  have hout : ∀ (h : Γ p) (r : Γ p ⧸ Z), galoisActionTensor (h * r.out) (e q * y) = galoisActionTensor ((h : Γ p ⧸ Z) * r).out (e q * y) :=
    fun h r => by
      have : (h * r.out)⁻¹ * ((h : Γ p ⧸ Z) * r).out ∈ Z := QuotientGroup.eq.1 (by
        rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq'])
      conv_lhs => rw [← hx _ this]
      rw [galoisActionTensor_mul, mul_inv_cancel_left]
  have hw : ∀ g, galoisActionTensor g (∑ r : Γ p ⧸ Z, galoisActionTensor r.out (e q * y)) = ∑ r : Γ p ⧸ Z, galoisActionTensor r.out (e q * y) := fun g => by
    simp only [map_sum, galoisActionTensor_mul, hout]
    exact Equiv.sum_comp (Equiv.mulLeft (g : Γ p ⧸ Z)) (fun r => galoisActionTensor r.out (e q * y))
  obtain ⟨c, hc⟩ := inv_tens hw
  refine ⟨c, ?_⟩
  have : e q * ∑ r : Γ p ⧸ Z, galoisActionTensor r.out (e q * y) = e q * y := by
    rw [Finset.mul_sum, Finset.sum_eq_single (1 : Γ p ⧸ Z)]
    · rw [hx _ ((QuotientGroup.eq_one_iff _).1 (QuotientGroup.out_eq' 1)), ← mul_assoc, (he.idem q).eq]
    · intro r _ hr
      rw [map_mul, hσ, QuotientGroup.out_eq', ← mul_assoc, he.ortho (fun h => hr ?_), zero_mul]
      exact mul_right_cancel (h.symm.trans (one_mul q).symm)
    · simp
  rw [← this, hc, mul_comm]

theorem inv_span {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) : ∃ (ι : Type) (_ : Fintype ι)
    (e : ι → TT p), CompleteOrthogonalIdempotents e ∧ ∀ y : TT p, (∀ g ∈ U, galoisActionTensor g y = y) →
      ∃ c : ι → Qp p, y = ∑ q, algebraMap (Qp p) _ (c q) * e q := by
  have hN : IsOpen (U.normalCore : Set (Γ p)) := by
    have := U.quotient_finite_of_isOpen hU
    have := U.finiteIndex_of_finite_quotient
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ hU))
  have ho : IsOpen ((U.normalCore ⊔ InertiaSubgroup₂ p : Subgroup (Γ p)) : Set (Γ p)) := Subgroup.isOpen_mono le_sup_left hN
  have := Subgroup.quotient_finite_of_isOpen _ ho
  have := Fintype.ofFinite (Γ p ⧸ (U.normalCore ⊔ InertiaSubgroup₂ p))
  obtain ⟨e, e1, e2⟩ := idem_T _ ho le_sup_right
  refine ⟨_, inferInstance, e, e1, fun y hy => ?_⟩
  have hZ : ∀ g ∈ U.normalCore ⊔ InertiaSubgroup₂ p, galoisActionTensor g y = y := fun g hg => by
    obtain ⟨v, hv, i, hi, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hg
    rw [← galoisActionTensor_mul, inertia_fixes_tensor_of_subgroup_fixes hU hy hi, hy v (Subgroup.normalCore_le _ hv)]
  choose c hc using avg_idem _ e e1 e2 hZ
  refine ⟨c, ?_⟩
  rw [← one_mul y, ← e1.complete, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => hc q

end
end SemistableCompatibility.InvariantsIdempotentSpan
end
section

open scoped TensorProduct
open PadicHodge PadicHodge.G PadicHodge.Z PadicHodge.W

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem filB_holds : SemistableCompatibility.T.InvariantMinorsFiltrationBound p := InvariantBasisMinorOrder.invariantMinorsFiltrationBound_holds

theorem fStr_holds : SemistableCompatibility.T.OpenSubgroupInvariantsStructure p := by
  intro U hU
  obtain ⟨ι, _, e, he, hsp⟩ := InvariantsIdempotentSpan.inv_span hU
  let V : Subalgebra (_root_.PadicHodge.Qp p) (_root_.PadicHodge.Z.TT p) :=
    { carrier := {y | ∀ g ∈ U, galoisActionTensor g y = y}
      mul_mem' := fun {a b} ha hb g hg => by rw [map_mul, ha g hg, hb g hg]
      add_mem' := fun {a b} ha hb g hg => by rw [map_add, ha g hg, hb g hg]
      algebraMap_mem' := fun c g _ => AlgHom.commutes _ c }
  obtain ⟨κ, _, ε, hε, hεV, h0, hV⟩ := _root_.SemistableCompatibility.IdempotentSpannedSubalgebra.decomp V e he fun y hy => hsp y hy
  have hψ : ∀ y ∈ V, frobeniusTensor y ∈ V := fun y hy g hg => by
    rw [tmap_tmap_eq_of_comm_sq (σT_φ g)]
    exact congrArg (_root_.PadicHodge.algClosureTensorMap φT) (hy g hg)
  have inj : ∀ y ∈ V, frobeniusTensor y = 0 → y = 0 := fun y hy h => co_ext q1 fun l => by
    rw [map_zero]
    by_contra hne
    have hu := T_unit hU hne fun g hg => by rw [← co_tmap_eq_map_co, hy g hg]
    refine (hu.map φT).ne_zero ?_
    rw [← co_tmap_eq_map_co]
    exact (congrArg (co q1 l) h).trans (map_zero _)
  have fix : ∀ y ∈ V, frobeniusTensor y = y → ∃ c, y = algebraMap (_root_.PadicHodge.Qp p) (_root_.PadicHodge.Z.TT p) c := fun y hy h =>
    F0_fs y (F0_inv hU hy) h
  obtain ⟨p1, p2⟩ := OrthogonalIdempotentPermutation.perm_of V hε h0 hεV hV frobeniusTensor hψ inj fix
  have : Nonempty κ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hε.complete
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨f, hf⟩ : ∃ f, Fintype.card κ = f + 1 := ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  let σ : Fin (f + 1) ≃ κ := (finCongr hf.symm).trans (Fintype.equivFin κ).symm
  refine ⟨f, ε ∘ σ, (CompleteOrthogonalIdempotents.equiv σ).2 hε, fun j g hg => hεV _ g hg, fun j => ?_,
    fun j j' => ?_, fun y hy => ?_⟩
  · obtain ⟨j', hj'⟩ := p1 (σ j)
    exact ⟨σ.symm j', by simp [hj']⟩
  · obtain ⟨k, hk⟩ := p2 (σ j) (σ j')
    exact ⟨k, by simpa using hk⟩
  · obtain ⟨c, hc⟩ := hV y hy
    exact ⟨c ∘ σ, hc.trans (Equiv.sum_comp σ (fun m => algebraMap _ _ (c m) * ε m)).symm⟩

end
end SemistableCompatibility
end
section

open scoped Classical TensorProduct
open Polynomial PadicHodge PadicHodge.Z PadicHodge.W

namespace SemistableCompatibility.OrbitIdempotents
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def rep (η : Qp p) : Qp p := Classical.epsilon fun c => ∃ k : ℕ, c = η ^ p ^ k

theorem rep_spec (η : Qp p) : ∃ k : ℕ, rep η = η ^ p ^ k :=
  Classical.epsilon_spec (p := fun c => ∃ k : ℕ, c = η ^ p ^ k) ⟨η, 0, by simp⟩

theorem pow_fix {f : ℕ} {η : Qp p} (h : η ^ p ^ f = η) (q s : ℕ) : η ^ p ^ (f * q + s) = η ^ p ^ s := by
  induction q with
  | zero => simp
  | succ q ih => rw [show f * (q + 1) + s = f + (f * q + s) by ring, pow_add, pow_mul, h, ih]

theorem rep_p {f : ℕ} (hf : 0 < f) {η : Qp p} (h : η ^ p ^ f = η) : rep (η ^ p) = rep η := by
  unfold rep
  congr 1
  funext c
  apply propext
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, by rw [← pow_mul, pow_succ' p k]⟩
  · rintro ⟨k, rfl⟩
    refine ⟨f - 1 + k, ?_⟩
    rw [← pow_mul, ← pow_succ', show f - 1 + k + 1 = f * 1 + k by omega, pow_fix h]

omit [Fact p.Prime] in
theorem cop {f Q : ℕ} (hf : 0 < f) (hQ : p ^ f = Q + 1) : Nat.Coprime p Q := by
  have : Nat.Coprime Q (p ^ f) := by rw [hQ]; simp
  exact (Nat.Coprime.coprime_dvd_right (dvd_pow_self p hf.ne') this).symm

theorem orb_ne {f Q : ℕ} (hf : 0 < f) (hQ : p ^ f = Q + 1) {η : Qp p} (h : IsPrimitiveRoot η Q)
    {j k : ℕ} (hj : j < k) (hk : k < f) : η ^ p ^ j ≠ η ^ p ^ k := by
  intro e
  have hp := (Fact.out : p.Prime)
  have hμ : IsPrimitiveRoot (η ^ p ^ j) Q := h.pow_of_coprime _ (Nat.Coprime.pow_left _ (cop hf hQ))
  have h0 : 0 < Q := by have := Nat.one_lt_pow hf.ne' hp.one_lt; omega
  have hne : η ^ p ^ j ≠ 0 := hμ.ne_zero h0.ne'
  have e2 : (η ^ p ^ j) ^ (p ^ (k - j)) = η ^ p ^ j := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hj.le]; exact e.symm
  have hm : 1 ≤ p ^ (k - j) := Nat.one_le_pow _ _ hp.pos
  have e3 : (η ^ p ^ j) ^ (p ^ (k - j) - 1) = 1 := by
    refine mul_left_cancel₀ hne ?_
    rw [← pow_succ', Nat.sub_add_cancel hm, e2, mul_one]
  have hd := hμ.dvd_of_pow_eq_one _ e3
  have l1 : 2 ≤ p ^ (k - j) := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have l2 : p ^ (k - j) < p ^ f := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have := Nat.le_of_dvd (by omega) hd
  omega

theorem idem {H : Subgroup (Γ p)} {f : ℕ} (hH : ExD H f) :
    ∃ e : ℕ → EichlerShimuraIwahori.BQ p, (∀ k, coeffTensorMap (Qp p) φB (e k) = e (k + 1)) ∧ (∀ k, e (k + f) = e k) ∧
      (∀ k, e k * e k = e k) ∧ (∀ j k, j < f → k < f → j ≠ k → e j * e k = 0) ∧
      ∑ k ∈ Finset.range f, e k = 1 ∧ ∀ k, ∀ g ∈ H, algClosureTensorMap (σB g) (e k) = e k := by
  have hp := (Fact.out : p.Prime)
  have hf := hH.1.1
  obtain ⟨Q, hQ⟩ : ∃ Q, p ^ f = Q + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (pow_pos hp.pos _)).symm⟩
  have h0 : 0 < Q := by have := Nat.one_lt_pow hf.ne' hp.one_lt; omega
  have : NeZero (Q : Fl p) := ⟨fun e => by
    have := congrArg (Nat.cast (R := Fl p)) hQ
    simp [e, hf.ne'] at this⟩
  obtain ⟨ζ, hζ⟩ := fl1.root (cyclotomic Q (Fl p)) (cyclotomic.monic _ _)
    (by rw [natDegree_cyclotomic]; exact Nat.totient_pos.2 h0)
  rw [isRoot_cyclotomic_iff] at hζ
  have hb : IsFrobeniusPeriodic ζ := ⟨f, hf, by rw [hQ, pow_succ, hζ.pow_eq_one, one_mul]⟩
  have : NeZero Q := ⟨h0.ne'⟩
  obtain ⟨ω, hω⟩ := exists_padicAlgClosure_coe_eq_of_isIntegral (a := (ζ.untilt : ℂ_[p])) (IsIntegral.of_pow h0 (by
    rw [← SubmonoidClass.coe_pow, ← map_pow, hζ.pow_eq_one, map_one]; exact isIntegral_one))
  have ωp : ∀ i, ((ω ^ i : Qp p) : ℂ_[p]) = (ζ ^ i).untilt := fun i => by
    rw [PadicComplex.coe_eq, map_pow, ← PadicComplex.coe_eq, hω, map_pow]; rfl
  have fb : ∀ i, IsFrobeniusPeriodic (ζ ^ i) := fun i => by
    obtain ⟨n, h1, h2⟩ := hb; exact ⟨n, h1, by rw [← pow_mul, mul_comm, pow_mul, h2]⟩
  have inj : ∀ i j, ω ^ i = ω ^ j ↔ ζ ^ i = ζ ^ j := fun i j =>
    ⟨fun h => IsFrobeniusPeriodic.eq (fb i) (fb j) ((tiltNorm_sub_lt_one_iff_untilt _ _).2 (by rw [← ωp, ← ωp, h]; simp)),
      fun h => coe_inj (by rw [ωp, ωp, h])⟩
  have pω : IsPrimitiveRoot ω Q := ⟨by simpa [hζ.pow_eq_one] using (inj Q 0).2,
    fun l hl => hζ.dvd_of_pow_eq_one l (by simpa [hl] using (inj l 0).1)⟩
  have gfix : ∀ g ∈ H, σF g ζ = ζ := fun g hg => by
    obtain ⟨a, -, ha⟩ := hζ.eq_pow_of_pow_eq_one (ξ := σF g ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
    have gω : g ω = ω ^ a := coe_inj (by rw [ωp, ha, untilt_σF, ← σC_coe, hω]; rfl)
    have e1 : g ω = ω := hH.2 g hg ω (by rw [hQ, pow_succ, pω.pow_eq_one, one_mul])
    rw [← ha]
    simpa using (inj a 1).1 (by rw [← gω, e1, pow_one])
  let j : Ainf p →+* EichlerShimuraIwahori.BQ p :=
    (Algebra.TensorProduct.includeRight.comp (cB.comp aC)).toRingHom
  have zc : ∀ P P' : (Qp p)[X], (∀ η, IsPrimitiveRoot η Q → P.eval η = P'.eval η) →
      aeval (j (tm ζ)) P = aeval (j (tm ζ)) P' := fun P P' h => by
    obtain ⟨c, hc⟩ : cyclotomic Q (Qp p) ∣ P - P' := by
      rw [cyclotomic_eq_prod_X_sub_primitiveRoots pω]
      exact Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C Function.injective_id).set_pairwise _)
        fun η hη => dvd_iff_isRoot.2 (by simp [h η ((mem_primitiveRoots h0).1 hη)])
    have := congrArg j ((hζ.map_of_injective (f := WittVector.teichmuller p) fun a b e => by
      simpa [coeffZero_teichmuller] using congrArg c0 e).isRoot_cyclotomic h0)
    rw [← eval_map_apply, map_cyclotomic, map_zero] at this
    rw [← sub_eq_zero, ← map_sub, hc, map_mul, aeval_def, eval₂_eq_eval_map, map_cyclotomic, this, zero_mul]
  have φz : coeffTensorMap (Qp p) φB (j (tm ζ)) = j (tm ζ) ^ p := by
    simp [j, coeffTensorMap, φB, extendBcris_acrisToBcris, eA_aC_eq_aC_map, frobenius_teichmuller_ainf, tiltTeichmuller_pow]
  have σz : ∀ g ∈ H, algClosureTensorMap (σB g) (j (tm ζ)) = j (tm ζ) := fun g hg => by
    simp [j, algClosureTensorMap, σB, extendBcris_acrisToBcris, eA_aC_eq_aC_map, galois_teichmuller_ainf, gfix g hg]
  have fix : ∀ η : Qp p, IsPrimitiveRoot η Q → η ^ p ^ f = η := fun η h => by
    rw [hQ, pow_succ, h.pow_eq_one, one_mul]
  have cp := cop hf hQ
  choose P hP using fun k : ℕ => show ∃ P : (Qp p)[X], ∀ η, IsPrimitiveRoot η Q →
      P.eval η = if η ^ p ^ k = rep η then 1 else 0 from
    ⟨Lagrange.interpolate (primitiveRoots Q _) id fun η => if η ^ p ^ k = rep η then 1 else 0, fun η h =>
      Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn ((mem_primitiveRoots h0).2 h)⟩
  have uniq : ∀ η : Qp p, IsPrimitiveRoot η Q → ∀ a b, a < f → b < f → η ^ p ^ a = η ^ p ^ b → a = b :=
    fun η h a b ha hb e => by
      rcases lt_trichotomy a b with hab | hab | hab
      · exact absurd e (orb_ne hf hQ h hab hb)
      · exact hab
      · exact absurd e.symm (orb_ne hf hQ h hab ha)
  refine ⟨fun k => aeval (j (tm ζ)) (P k), fun k => ?_, fun k => ?_, fun k => ?_, fun a b ha hb hab => ?_, ?_,
    fun k g hg => ?_⟩
  · rw [← aeval_algHom_apply, φz, show j (tm ζ) ^ p = aeval (j (tm ζ)) (X ^ p : (Qp p)[X]) by simp, ← aeval_comp]
    refine zc _ _ fun η h => ?_
    rw [eval_comp, eval_pow, eval_X, hP _ _ (h.pow_of_coprime p cp), hP _ _ h, rep_p hf (fix η h), ← pow_mul,
      ← pow_succ']
  · refine zc _ _ fun η h => ?_
    rw [hP _ _ h, hP _ _ h, show k + f = f * 1 + k by ring, pow_fix (fix η h)]
  · refine (map_mul _ _ _).symm.trans (zc _ _ fun η h => ?_)
    rw [eval_mul, hP _ _ h]
    split_ifs <;> simp
  · refine (map_mul _ _ _).symm.trans ((zc _ 0 fun η h => ?_).trans (map_zero _))
    rw [eval_mul, hP _ _ h, hP _ _ h, eval_zero]
    split_ifs with x y
    · exact absurd (uniq η h a b ha hb (x.trans y.symm)) hab
    all_goals simp
  · refine (map_sum _ _ _).symm.trans ((zc _ 1 fun η h => ?_).trans (map_one _))
    rw [eval_finsetSum, eval_one]
    obtain ⟨K, hK⟩ := rep_spec η
    have h1 : η ^ p ^ (K % f) = rep η := by
      rw [hK, ← pow_fix (fix η h) (K / f) (K % f), Nat.div_add_mod]
    rw [Finset.sum_eq_single (K % f)]
    · rw [hP _ _ h, if_pos h1]
    · intro b hb hne
      rw [hP _ _ h, if_neg]
      intro e
      exact hne (uniq η h b (K % f) (Finset.mem_range.1 hb) (Nat.mod_lt _ hf) (e.trans h1.symm))
    · intro hn
      exact absurd (Finset.mem_range.2 (Nat.mod_lt _ hf)) hn
  · rw [← aeval_algHom_apply, σz g hg]

end
end SemistableCompatibility.OrbitIdempotents
end
section

open scoped TensorProduct Matrix
open Polynomial PadicHodge PadicHodge.Z PadicHodge.W Matrix

namespace SemistableCompatibility.FrobeniusDiagonalBase
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def frobeniusTensorBcris : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p := coeffTensorMap (Qp p) (φB (p := p))

theorem map_finset_sum_smul_matrix {R S : Type} [CommRing R] [CommRing S] (F : R →+* S) (s : Finset ℕ) (e : ℕ → R)
    (M : ℕ → Matrix (Fin n) (Fin n) R) :
    (∑ k ∈ s, e k • M k).map F = ∑ k ∈ s, F (e k) • (M k).map F := by
  ext i j
  simp [Matrix.sum_apply, map_sum]

theorem sum_smul_mul_sum_smul_of_orthogonal {R : Type} [CommRing R] (s : Finset ℕ) (e : ℕ → R) (M N : ℕ → Matrix (Fin n) (Fin n) R)
    (he1 : ∀ k ∈ s, e k * e k = e k) (he0 : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → e a * e b = 0) :
    (∑ k ∈ s, e k • M k) * (∑ k ∈ s, e k • N k) = ∑ k ∈ s, e k • (M k * N k) := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_eq_single a]
  · rw [smul_mul_smul_comm, he1 a ha]
  · intro b hb hne
    rw [smul_mul_smul_comm, he0 a ha b hb hne.symm, zero_smul]
  · intro h
    exact absurd ha h

theorem cm_comm {B B' : Type} [CommRing B] [Algebra ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B']
    (u : B →ₐ[ℤ_[p]] B) (u' : B' →ₐ[ℤ_[p]] B') (F : B →ₐ[ℤ_[p]] B') (h : ∀ y, F (u y) = u' (F y))
    (x : Qp p ⊗[ℤ_[p]] B) : coeffTensorMap (Qp p) F (coeffTensorMap (Qp p) u x) = coeffTensorMap (Qp p) u' (coeffTensorMap (Qp p) F x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [coeffTensorMap, h]
  | add a b h1 h2 => simp only [map_add, h1, h2]

theorem tensor_map_aux_identity {B : Type} [CommRing B] [Algebra ℤ_[p] B] (f : B →ₐ[ℤ_[p]] B) :
    algClosureTensorMap (R := ℤ_[p]) f = coeffTensorMap (Qp p) f := rfl

theorem frobeniusTensorBcris_pow_apply (k : ℕ) (x : EichlerShimuraIwahori.BQ p) : (frobeniusTensorBcris ^ k) x = (frobeniusTensorBcris (p := p))^[k] x := by
  rw [AlgHom.coe_pow]

theorem frobeniusTensorBcris_pow_algebraMap (k : ℕ) (c : Qp p) : (frobeniusTensorBcris ^ k) (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) c) = algebraMap _ _ c :=
  AlgHom.commutes _ c

theorem galois_frobeniusTensorBcris_pow (g : Γ p) (k : ℕ) (x : EichlerShimuraIwahori.BQ p) :
    algClosureTensorMap (σB g) ((frobeniusTensorBcris ^ k) x) = (frobeniusTensorBcris ^ k) (algClosureTensorMap (σB g) x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgHom.mul_apply, AlgHom.mul_apply, ← ih]
    exact cm_comm _ _ _ (galois_frobenius_comm_bcris g) _

theorem matrix_map_mul_algHom₄ {R S : Type} [CommRing R] [CommRing S] [Algebra (Qp p) R] [Algebra (Qp p) S] (F : R →ₐ[Qp p] S)
    (M N : Matrix (Fin n) (Fin n) R) : (M * N).map F = M.map F * N.map F :=
  Matrix.map_mul (f := F.toRingHom)

theorem map_alg {R S : Type} [CommRing R] [CommRing S] [Algebra (Qp p) R] [Algebra (Qp p) S]
    (F : R →ₐ[Qp p] S) (M : Matrix (Fin n) (Fin n) (Qp p)) :
    (M.map (algebraMap (Qp p) R)).map F = M.map (algebraMap (Qp p) S) := by
  ext i j
  exact F.commutes _

theorem map_diagonal_algebraMap {R S : Type} [CommRing R] [CommRing S] [Algebra (Qp p) R] [Algebra (Qp p) S]
    (F : R →ₐ[Qp p] S) (c : Fin n → Qp p) :
    (diagonal fun l => algebraMap (Qp p) R (c l)).map F = diagonal fun l => algebraMap (Qp p) S (c l) := by
  rw [diagonal_map (map_zero F)]
  simp

theorem base {f : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {A : Matrix (Fin n) (Fin n) (Qp p)}
    {α : Fin n → Qp p} (hF : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) (hc : A.charpoly = ∏ l, (X - C (α l)))
    (hα : Function.Injective α) : ∃ V : GL (Fin n) (EichlerShimuraIwahori.BQ p), (∀ g ∈ H, act σB ρ g V.val = V.val) ∧
      V.val.map (frobeniusTensorBcris ^ f) = V.val * diagonal (fun l => algebraMap _ (EichlerShimuraIwahori.BQ p) (α l)) ∧ ∀ l, α l ≠ 0 := by
  obtain ⟨W, hW, hφ⟩ := hF
  obtain ⟨S, hS⟩ := DiagonalisationCriterion.diag_of A α hc hα
  have nt : Nontrivial (EichlerShimuraIwahori.BQ p) := (coeffTensorMap (Qp p) (βT ℤ_[p])).toRingHom.domain_nontrivial
  have hφ' : W.val.map (frobeniusTensorBcris ^ f) = W.val * A.map (algebraMap _ _) := by
    rw [← hφ]
    ext i j
    simp only [Matrix.map_apply]
    rw [frobeniusTensorBcris_pow_apply]
    rfl
  have hA : A.det ≠ 0 := by
    intro h0
    have h1 := congrArg det hφ'
    have e1 : ((W.val).map (frobeniusTensorBcris ^ f)).det = (frobeniusTensorBcris ^ f) W.val.det := ((frobeniusTensorBcris ^ f).toRingHom.map_det W.val).symm
    have e2 : (A.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p))).det = algebraMap _ _ A.det :=
      ((algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)).map_det A).symm
    rw [det_mul, e1, e2, h0, map_zero, mul_zero] at h1
    have h2 : IsUnit ((frobeniusTensorBcris ^ f) W.val.det) := ((Matrix.isUnit_iff_isUnit_det _).1 W.isUnit).map _
    exact not_isUnit_zero (h1 ▸ h2)
  have hSd : S.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 S.isUnit).ne_zero
  have h3 := congrArg det hS
  simp only [det_mul, det_diagonal] at h3
  have h4 : A.det = ∏ l, α l := mul_right_cancel₀ hSd (h3.trans (mul_comm _ _))
  refine ⟨W * Matrix.GeneralLinearGroup.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) S, fun g hg => ?_, ?_,
    fun l => Finset.prod_ne_zero_iff.1 (h4 ▸ hA) l (Finset.mem_univ l)⟩
  · have := hW g hg
    simp only [act, Units.val_mul] at this ⊢
    rw [matrix_map_mul_algHom₄ (algClosureTensorMap (σB g)), ← Matrix.mul_assoc, this]
    congr 1
    exact map_alg (algClosureTensorMap (σB g)) _
  · have eS : (Matrix.GeneralLinearGroup.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) S).val =
        S.val.map (algebraMap _ _) := rfl
    rw [Units.val_mul, eS, matrix_map_mul_algHom₄, hφ', map_alg, Matrix.mul_assoc, ← Matrix.map_mul, hS, Matrix.map_mul,
      diagonal_map (map_zero _), Matrix.mul_assoc]

end
end SemistableCompatibility.FrobeniusDiagonalBase
end
section

open scoped TensorProduct Matrix
open Polynomial PadicHodge PadicHodge.Z PadicHodge.W Matrix
open SemistableCompatibility.FrobeniusDiagonalBase

namespace SemistableCompatibility.FrobeniusEigenvalueBasis
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem exists_invariant_frobenius_eigenbasis {f : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {A : Matrix (Fin n) (Fin n) (Qp p)}
    {α β : Fin n → Qp p} (hH : ExD H f) (hF : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) (hc : A.charpoly = ∏ l, (X - C (α l)))
    (hα : Function.Injective α) (hβ : ∀ l, β l ^ f = α l) :
    ∃ D : GL (Fin n) (EichlerShimuraIwahori.BQ p), (∀ g ∈ H, act σB ρ g D.val = D.val) ∧
      D.val.map frobeniusTensorBcris = D.val * diagonal (fun l => algebraMap _ (EichlerShimuraIwahori.BQ p) (β l)) := by
  obtain ⟨V, hV, hVφ, hα0⟩ := base hF hc hα
  obtain ⟨e, e1, e2, e3, e4, e5, e6⟩ := OrbitIdempotents.idem hH
  have hf := hH.1.1
  have hβ0 : ∀ l, β l ≠ 0 := fun l h => hα0 l (by rw [← hβ l, h, zero_pow hf.ne'])
  let al := algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)
  let M : ℕ → Matrix (Fin n) (Fin n) (EichlerShimuraIwahori.BQ p) := fun k =>
    V.val.map (frobeniusTensorBcris ^ k) * diagonal (fun l => al ((β l)⁻¹ ^ k))
  let N : ℕ → Matrix (Fin n) (Fin n) (EichlerShimuraIwahori.BQ p) := fun k =>
    diagonal (fun l => al (β l ^ k)) * (V⁻¹).val.map (frobeniusTensorBcris ^ k)
  have hMN : ∀ k, M k * N k = 1 := fun k => by
    simp only [M, N]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal,
      show (fun l => al ((β l)⁻¹ ^ k) * al (β l ^ k)) = fun _ => 1 from funext fun l => by
        rw [← map_mul, ← mul_pow, inv_mul_cancel₀ (hβ0 l), one_pow, map_one],
      diagonal_one, Matrix.one_mul, ← matrix_map_mul_algHom₄, V.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have he1 : ∀ k ∈ Finset.range f, e k * e k = e k := fun k _ => e3 k
  have he0 : ∀ a ∈ Finset.range f, ∀ b ∈ Finset.range f, a ≠ b → e a * e b = 0 := fun a ha b hb h =>
    e4 a b (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) h
  have hD : (∑ k ∈ Finset.range f, e k • M k) * (∑ k ∈ Finset.range f, e k • N k) = 1 := by
    rw [sum_smul_mul_sum_smul_of_orthogonal _ _ _ _ he1 he0]
    simp only [hMN, ← Finset.sum_smul, e5, one_smul]
  refine ⟨⟨_, _, hD, mul_eq_one_comm.1 hD⟩, fun g hg => ?_, ?_⟩
  · have key : ∀ k, (ρ g).val.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * (M k).map (algClosureTensorMap (σB g)) = M k := by
      intro k
      simp only [M, al]
      rw [matrix_map_mul_algHom₄, map_diagonal_algebraMap, ← Matrix.mul_assoc]
      congr 1
      have : (V.val.map (frobeniusTensorBcris ^ k)).map (algClosureTensorMap (σB g)) = (V.val.map (algClosureTensorMap (σB g))).map (frobeniusTensorBcris ^ k) := by
        ext i j
        exact galois_frobeniusTensorBcris_pow g k _
      rw [this, ← map_alg (frobeniusTensorBcris ^ k) (ρ g).val, ← matrix_map_mul_algHom₄]
      exact congrArg (·.map (frobeniusTensorBcris ^ k)) (hV g hg)
    simp only [act]
    rw [show (∑ k ∈ Finset.range f, e k • M k).map (algClosureTensorMap (σB g)) =
        ∑ k ∈ Finset.range f, (algClosureTensorMap (σB g)) (e k) • (M k).map (algClosureTensorMap (σB g)) from
      map_finset_sum_smul_matrix (algClosureTensorMap (σB g)).toRingHom _ _ _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [e6 k g hg, mul_smul_comm, key]
  · let G : ℕ → Matrix (Fin n) (Fin n) (EichlerShimuraIwahori.BQ p) := fun k =>
      e k • (V.val.map (frobeniusTensorBcris ^ k) * diagonal (fun l => al ((β l)⁻¹ ^ k * β l)))
    have s1 : (∑ k ∈ Finset.range f, e k • M k).map frobeniusTensorBcris = ∑ k ∈ Finset.range f, G (k + 1) := by
      rw [show (∑ k ∈ Finset.range f, e k • M k).map frobeniusTensorBcris = ∑ k ∈ Finset.range f, frobeniusTensorBcris (e k) • (M k).map frobeniusTensorBcris from
        map_finset_sum_smul_matrix frobeniusTensorBcris.toRingHom _ _ _]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [G, M, al]
      rw [show frobeniusTensorBcris (e k) = e (k + 1) from e1 k, matrix_map_mul_algHom₄, map_diagonal_algebraMap]
      refine congrArg _ (congrArg₂ (· * ·) ?_ (congrArg diagonal (funext fun l => ?_)))
      · ext i j
        simp [pow_succ']
      · try simp only [al]
        rw [pow_succ, mul_assoc, inv_mul_cancel₀ (hβ0 l), mul_one]
    have s2 : (∑ k ∈ Finset.range f, e k • M k) * diagonal (fun l => al (β l)) = ∑ k ∈ Finset.range f, G k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [G, M]
      rw [smul_mul_assoc, Matrix.mul_assoc, diagonal_mul_diagonal]
      simp only [map_mul]
    have ef : e f = e 0 := by simpa using e2 0
    have s3 : G f = G 0 := by
      simp only [G]
      rw [ef, hVφ, Matrix.mul_assoc, diagonal_mul_diagonal, pow_zero]
      refine congrArg _ (congrArg₂ (· * ·) ?_ (congrArg diagonal (funext fun l => ?_)))
      · ext i j
        simp
      · try simp only [al]
        rw [pow_zero, one_mul, ← map_mul, ← hβ l, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (hβ0 l), one_pow, one_mul]
    change (∑ k ∈ Finset.range f, e k • M k).map frobeniusTensorBcris = (∑ k ∈ Finset.range f, e k • M k) * _
    rw [s1, s2]
    have h5 := Finset.sum_range_succ' G f
    rw [Finset.sum_range_succ, s3] at h5
    exact (add_right_cancel h5).symm

end
end SemistableCompatibility.FrobeniusEigenvalueBasis
end
section

open scoped TensorProduct
open PadicHodge PadicHodge.Z PadicHodge.W

namespace SemistableCompatibility.CoefficientTensorMap
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Type) [CommRing A] [Algebra ℤ_[p] A]

abbrev zAlg : Algebra ℤ_[p] (BmaxPlusWithCoefficients p A) := (W.zB p A).toAlgebra
attribute [local instance] zAlg

def fa : A →ₐ[ℤ_[p]] BmaxPlusWithCoefficients p A where
  toRingHom := BreuilKisin.aB A
  commutes' z := by
    change rB p A (aR p A _) = rB p A (iR p A _)
    rw [aR_alg]

def fb : B0 p →ₐ[ℤ_[p]] BmaxPlusWithCoefficients p A where
  toRingHom := (mx (Algebra.ofId ℤ_[p] A)).B
  commutes' z := by
    change (mx (Algebra.ofId ℤ_[p] A)).B (rB p ℤ_[p] (iR p ℤ_[p] _)) = rB p A (iR p A _)
    rw [Mor.morphism_map_toBmax, Mor.morphism_map_ainf]
    rfl

def psi : A ⊗[ℤ_[p]] B0 p →ₐ[ℤ_[p]] BmaxPlusWithCoefficients p A :=
  Algebra.TensorProduct.lift (fa A) (fb A) fun _ _ => Commute.all _ _

theorem psi_tmul (a : A) (b : B0 p) : psi A (a ⊗ₜ b) = BreuilKisin.aB A a * (mx (Algebra.ofId ℤ_[p] A)).B b := rfl

variable {A}
theorem rep_t {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A) (t : A ⊗[ℤ_[p]] B0 p) :
    ∃ c : Fin d → B0 p, t = ∑ i, e i ⊗ₜ c i := by
  refine ⟨TensorProduct.equivFinsuppOfBasisLeft e t, ?_⟩
  conv_lhs => rw [← (TensorProduct.equivFinsuppOfBasisLeft e).symm_apply_apply t,
    TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum_fintype _ _ (by simp)]

theorem psi_bij (hA : BreuilKisin.FF p A) : Function.Bijective (psi (p := p) A) := by
  obtain ⟨d, ⟨e⟩⟩ := BreuilKisin.LimitsOfData.exists_basis_of_isFiniteFlatAlgebra (p := p) hA
  have hF := ((BreuilKisin.fn p) A hA).2 d e
  have key : ∀ c : Fin d → B0 p, psi A (∑ i, e i ⊗ₜ c i) =
      ∑ i, BreuilKisin.aB A (e i) * (mx (Algebra.ofId ℤ_[p] A)).B (c i) := fun c => by
    rw [map_sum]
    rfl
  refine ⟨(injective_iff_map_eq_zero (psi (p := p) A)).2 fun t ht => ?_, fun y => ?_⟩
  · obtain ⟨c, rfl⟩ := rep_t e t
    rw [key] at ht
    have : c = 0 := hF.B.1 (ht.trans (by simp))
    simp [this]
  · obtain ⟨c, hc⟩ := hF.B.2 y
    exact ⟨_, (key c).trans hc⟩

variable (E : PadicCoeffField p)
def bmaxPlusToBmaxAlgHom : B0 p →ₐ[ℤ_[p]] B1 p := ⟨bT p ℤ_[p], fun _ => rfl⟩

def jq : OE E ⊗[ℤ_[p]] B0 p →ₐ[ℤ_[p]] TT p := Algebra.TensorProduct.map (OE E).val bmaxPlusToBmaxAlgHom

def jJ (fd : FiniteDimensional ℚ_[p] E) : BmaxPlusWithCoefficients p (OE E) →+* TT p :=
  (jq E).toRingHom.comp (RingEquiv.ofBijective (psi (p := p) (OE E)) (psi_bij (BreuilKisin.PointClosedness.ffO fd))).symm.toRingHom

variable {E} (fd : FiniteDimensional ℚ_[p] E)
theorem jJ_psi_eq_jq (t) : jJ E fd (psi (OE E) t) = jq E t :=
  congrArg (jq E) ((RingEquiv.ofBijective (psi (p := p) (OE E)) (psi_bij (BreuilKisin.PointClosedness.ffO fd))).symm_apply_apply t)

theorem jJ_aB_mul_eq_tmul (a : OE E) (w : B0 p) :
    jJ E fd (BreuilKisin.aB (OE E) a * (mx (Algebra.ofId ℤ_[p] (OE E))).B w) = (a : Qp p) ⊗ₜ bT p ℤ_[p] w :=
  jJ_psi_eq_jq fd (a ⊗ₜ w)

theorem jJ_aB_eq_algebraMap (a : OE E) : jJ E fd (BreuilKisin.aB (OE E) a) = algebraMap (Qp p) (TT p) a := by
  have := jJ_aB_mul_eq_tmul fd a 1
  rw [map_one, mul_one] at this
  rw [this, map_one]
  rfl

theorem jJ_mx_eq_one_tmul (w : B0 p) : jJ E fd ((mx (Algebra.ofId ℤ_[p] (OE E))).B w) = 1 ⊗ₜ bT p ℤ_[p] w := by
  have := jJ_aB_mul_eq_tmul fd 1 w
  rw [map_one, one_mul] at this
  rw [this]
  rfl

end
end SemistableCompatibility.CoefficientTensorMap
end
section

open scoped TensorProduct
open PadicHodge PadicHodge.Z PadicHodge.W SemistableCompatibility.CoefficientTensorMap

namespace SemistableCompatibility.CoefficientTensorInjective
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} (fd : FiniteDimensional ℚ_[p] E)

theorem galois_coeffInclusion₂ (g : Γ p) (a : OE E) : BreuilKisin.gB (OE E) g (BreuilKisin.aB (OE E) a) = BreuilKisin.aB (OE E) a := W.σ_a g a

theorem frobenius_coeffInclusion (a : OE E) : BreuilKisin.fB (p := p) (OE E) (BreuilKisin.aB (OE E) a) = BreuilKisin.aB (OE E) a := by
  change (mφ p (OE E)).B (rB p _ (aR p _ a)) = rB p _ (aR p _ a)
  rw [Mor.morphism_map_toBmax, Mor.morphism_map_coeff]
  rfl

theorem jJ_gB (g : Γ p) (x : BmaxPlusWithCoefficients p (OE E)) : jJ E fd (BreuilKisin.gB (OE E) g x) = galoisActionTensor g (jJ E fd x) := by
  obtain ⟨t, rfl⟩ := (psi_bij (BreuilKisin.PointClosedness.ffO fd)).2 x
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a w =>
    rw [psi_tmul, map_mul, galois_coeffInclusion₂, show BreuilKisin.gB (OE E) g ((mx (Algebra.ofId ℤ_[p] (OE E))).B w) =
      (mx (Algebra.ofId ℤ_[p] (OE E))).B ((mσ ℤ_[p] g).B w) from (coeffMap_galois_comm _ g w).symm, jJ_aB_mul_eq_tmul, jJ_aB_mul_eq_tmul,
      ← σT_b]
    rfl
  | add a b h1 h2 => simp only [map_add, h1, h2]

theorem jJ_fB (x : BmaxPlusWithCoefficients p (OE E)) : jJ E fd (BreuilKisin.fB (OE E) x) = frobeniusTensor (jJ E fd x) := by
  obtain ⟨t, rfl⟩ := (psi_bij (BreuilKisin.PointClosedness.ffO fd)).2 x
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a w =>
    rw [psi_tmul, map_mul, frobenius_coeffInclusion, show BreuilKisin.fB (OE E) ((mx (Algebra.ofId ℤ_[p] (OE E))).B w) =
      (mx (Algebra.ofId ℤ_[p] (OE E))).B ((mφ p ℤ_[p]).B w) from (coeffMap_frobenius_comm _ w).symm, jJ_aB_mul_eq_tmul, jJ_aB_mul_eq_tmul,
      ← φT_b]
    rfl
  | add a b h1 h2 => simp only [map_add, h1, h2]

theorem one_F0 (w : B0 p) : (1 : Qp p) ⊗ₜ[ℤ_[p]] bT p ℤ_[p] w ∈ F0 p :=
  F0_iff.2 fun l => ⟨0, padicToBmaxPlus (l 1) * w, by simp [co_tmul, q1], by simp⟩

theorem jJ_mem_F0 (x : BmaxPlusWithCoefficients p (OE E)) : jJ E fd x ∈ F0 p := by
  obtain ⟨t, rfl⟩ := (psi_bij (BreuilKisin.PointClosedness.ffO fd)).2 x
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a w =>
    rw [psi_tmul, jJ_aB_mul_eq_tmul, show ((a : Qp p) ⊗ₜ[ℤ_[p]] bT p ℤ_[p] w) =
      algebraMap (Qp p) (TT p) a * (1 ⊗ₜ bT p ℤ_[p] w) by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]; simp]
    exact mul_mem (F0_alg _) (one_F0 w)
  | add a b h1 h2 => simpa only [map_add] using add_mem h1 h2

include fd in
theorem auxiliary_map_injective : Function.Injective (jq (p := p) E) := by
  have ff := BreuilKisin.PointClosedness.ffO fd
  have := ff.1
  have := ff.2
  let e := Module.finBasis ℤ_[p] (OE E)
  let v : Fin (Module.finrank ℤ_[p] (OE E)) → Qp p := fun i => ((e i : OE E) : Qp p)
  have li1 : LinearIndependent ℤ_[p] v :=
    e.linearIndependent.map' ((OE E).val.toLinearMap) (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have li2 : LinearIndependent ℚ_[p] v := (LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).1 li1
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℚ_[p] v)
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 li2))
  have hl : ∀ i j, r (v i) j = if i = j then 1 else 0 := fun i j => by
    have := congrArg (fun f => f (Pi.single i 1) j) hr
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, LinearMap.id_apply] at this
    rw [this, Pi.single_apply]
    rcases eq_or_ne i j with h | h
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]
  refine (injective_iff_map_eq_zero (jq E)).2 fun t ht => ?_
  obtain ⟨c, rfl⟩ := rep_t e t
  have hc : ∀ j, c j = 0 := fun j => by
    have := congrArg (co q1 ((LinearMap.proj j).comp r)) ht
    rw [map_sum, map_sum, map_zero] at this
    simp only [jq, Algebra.TensorProduct.map_tmul, co_tmul] at this
    change ∑ i, q1.q (r (v i) j) * bT p ℤ_[p] (c i) = 0 at this
    simp only [hl, apply_ite, map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at this
    exact bT_injective G.coef_padicInt₂ (this.trans (map_zero _).symm)
  simp [hc]

theorem jJ_injective : Function.Injective (jJ E fd) :=
  (auxiliary_map_injective fd).comp (RingEquiv.ofBijective _ (psi_bij (BreuilKisin.PointClosedness.ffO fd))).symm.injective

end
end SemistableCompatibility.CoefficientTensorInjective
end
section

open scoped TensorProduct
open PadicHodge PadicHodge.Z PadicHodge.W

namespace SemistableCompatibility.FrobeniusOnTensor
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem f_tmul (m : ℕ) (a : Qp p) (y : B1 p) : (frobeniusTensor (p := p) ^ m) (a ⊗ₜ y) = a ⊗ₜ (φT^[m] y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgHom.mul_apply, ih, Function.iterate_succ_apply']
    rfl

theorem alg_tmul (c a : Qp p) (y : B1 p) : algebraMap (Qp p) (TT p) c * (a ⊗ₜ y) = (c * a) ⊗ₜ y := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rfl

theorem rep_B0 {z : TT p} {c : Qp p} (hc : c ≠ 0) (hz : z ∈ F0 p) (hφ : frobeniusTensor z = algebraMap _ _ c * z) :
    ∃ (ι : Type) (s : Finset ι) (u : ι → Qp p) (w : ι → B0 p), z = ∑ i ∈ s, u i ⊗ₜ bT p ℤ_[p] (w i) := by
  have hm : ∀ m, (frobeniusTensor ^ m) z = algebraMap _ _ (c ^ m) * z := fun m => by
    induction m with
    | zero => rw [pow_zero, pow_zero, map_one, one_mul]; rfl
    | succ m ih =>
      rw [pow_succ', AlgHom.mul_apply, ih, map_mul, AlgHom.commutes, hφ, pow_succ', map_mul]
      ring
  have hF : ∀ m, (algClosureTensorMap φT)^[m] z ∈ F0 p := fun m => by
    rw [← AlgHom.coe_pow]
    change (frobeniusTensor ^ m) z ∈ F0 p
    rw [hm]
    exact mul_mem (F0_alg _) hz
  obtain ⟨ι, s, b, l, e⟩ := co_rep q1 z
  have hfil : ∀ i m, Fil (φT^[m] (co q1 (l i) z)) := fun i m => by
    rw [← φm_co]
    exact F0_iff.1 (hF m) (l i)
  choose j w hw using fun i => to_plus (hfil i)
  let J := ∑ i ∈ s, j i
  have hJ : ∀ i ∈ s, φT^[J] (co q1 (l i) z) = bT p ℤ_[p] ((mφ p ℤ_[p]).B^[J - j i] (w i)) := fun i hi => by
    have : J = (J - j i) + j i := (Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)).symm
    rw [this, Function.iterate_add_apply, hw, φm_b, Nat.add_sub_cancel]
  refine ⟨ι, s, fun i => c⁻¹ ^ J * b i, fun i => (mφ p ℤ_[p]).B^[J - j i] (w i), ?_⟩
  have h1 : z = algebraMap _ _ (c⁻¹ ^ J) * (frobeniusTensor ^ J) z := by
    rw [hm, ← mul_assoc, ← map_mul, ← mul_pow, inv_mul_cancel₀ hc, one_pow, map_one, one_mul]
  rw [h1]
  conv_lhs => rw [e]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [f_tmul, hJ i hi, alg_tmul]

end
end SemistableCompatibility.FrobeniusOnTensor
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink PadicHodge

namespace SemistableCompatibility.SemistableBoxLocal
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Fld} {P : Ideal Zb} {j : Qb →+* Ql p}

theorem sst_of_forall_SSt_locH (a : LocalLiftingRing.At p k P) {ρ : Rep n (Ol p)}
    (h : ∀ j, Ind j P → SSt (localGaloisComap j k P) (localPullbackRep j ρ)) : sst n p k P ρ :=
  ⟨loc_of a fun j hj => (h j hj).1, h⟩

theorem semistable_of_one_embedding (hL : T.HodgeTateDeRhamProperties p) (h : Ind j P) (fd : FiniteDimensional ℚ k) {ρ : Rep n (Ol p)}
    (c : SSt (localGaloisComap j k P) (localPullbackRep j ρ)) : sst n p k P ρ :=
  sst_of_forall_SSt_locH ⟨fd, h.max, Ind.mem h⟩ fun _ h' => (local_properties_change_embedding hL h h' ρ).2.1 c

theorem monodromyBound_independent_of_embedding (hL : T.HodgeTateDeRhamProperties p) (h : Ind j P) {j' : Qb →+* Ql p} (h' : Ind j' P) [FiniteDimensional ℚ k]
    (J : Matrix (Fin n) (Fin n) ℤ) (ρ : Rep n (Ol p)) :
    LeL J (localGaloisComap j k P) (localPullbackRep j ρ) → LeL J (localGaloisComap j' k P) (localPullbackRep j' ρ) := by
  rintro ⟨r, N, w, hN⟩
  obtain ⟨γ, e⟩ := exists_gal h.max h h'
  obtain ⟨-, -, -, -, d⟩ := hL.res n (localGaloisComap j k P) (localGaloisComap j' k P) (localPullbackRep j ρ) (localPullbackRep j' ρ) 1 γ
    (isOpen_localGaloisSubgroup h' k) (fun g => (mem_localSubgroup_iff_conj_mem h h' e g).1) fun g _ => by
      rw [localPullbackRep, localPullbackRep, res_conj e]; simp
  exact ⟨_, N, d r N w, hN⟩

theorem semistableBox_iff_weights_mem_Icc (hL : T.HodgeTateDeRhamProperties p) (hN : SemistableCompatibility.T.SemistableRepLaws p) (a : LocalLiftingRing.At p k P) (hj : Ind j P) {lo hi : ℤ}
    (r : Rep n (Ol p)) : IsSemistableWeightsInRange n lo hi k P r ↔ SWt (localGaloisComap j k P) (localPullbackRep j r) (Set.Icc lo hi) := by
  have := a.1
  constructor
  · rintro ⟨c, M, m, hM⟩
    refine ⟨c.2 j hj, fun γ i hi' => ?_⟩
    have e := m.ht hj γ i
    have : i ∈ M ((γ : Qp p →+* Qp p).comp j) := by
      rw [← Multiset.count_ne_zero, e]; exact hi'
    exact hM _ (Ind.gal hj γ) i this
  · intro h
    have c : ∀ j', Ind j' P → SSt (localGaloisComap j' k P) (localPullbackRep j' r) := fun j' h' => (local_properties_change_embedding hL hj h' r).2.1 h.1
    have : ∀ j', ∃ M, Ind j' P → HasHT (localGaloisComap j' k P) (localPullbackRep j' r) 1 M := fun j' => by
      by_cases h' : Ind j' P
      · exact ((hL.hodgeTateOfDeRham _ _ _ (hN.dR _ _ _ (c j' h'))).2 1).imp fun _ a _ => a.2
      · exact ⟨0, fun a => (h' a).elim⟩
    choose M hM using this
    refine ⟨sst_of_forall_SSt_locH a c, M, dR_of_forall_deR_hasHT a fun j' h' => ⟨hN.dR _ _ _ (c j' h'), hM j' h'⟩, fun j' h' x hx => ?_⟩
    obtain ⟨γ, e⟩ := exists_gal hj.max hj h'
    have t := (hasHodgeTateWeights_pullback_conj_iff hj h' e r (M j')).2 (hM j' h') x
    exact h.2 γ x (by rw [← t]; exact Multiset.count_ne_zero.2 hx)

theorem leAt_iff (hL : T.HodgeTateDeRhamProperties p) (a : LocalLiftingRing.At p k P) (hj : Ind j P) (J : Matrix (Fin n) (Fin n) ℤ)
    (r : Rep n (Ol p)) : LeAt J k P r ↔ LeL J (localGaloisComap j k P) (localPullbackRep j r) := by
  have := a.1
  exact ⟨fun h => h j hj, fun h j' h' => monodromyBound_independent_of_embedding hL hj h' J r h⟩

theorem monodromyBox_iff_weights_and_monodromyBound (hL : T.HodgeTateDeRhamProperties p) (hN : SemistableCompatibility.T.SemistableRepLaws p) (a : LocalLiftingRing.At p k P) (hj : Ind j P) {lo hi : ℤ}
    (J : Matrix (Fin n) (Fin n) ℤ) (r : Rep n (Ol p)) : IsSemistableInRangeMonodromyLe J lo hi k P r ↔
      SWt (localGaloisComap j k P) (localPullbackRep j r) (Set.Icc lo hi) ∧ LeL J (localGaloisComap j k P) (localPullbackRep j r) := by
  rw [IsSemistableInRangeMonodromyLe, semistableBox_iff_weights_mem_Icc hL hN a hj, leAt_iff hL a hj]
end SemistableCompatibility.SemistableBoxLocal
end
