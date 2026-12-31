import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisCrystallinePeriods
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
section

open scoped Classical TensorProduct
open Polynomial

namespace EichlerShimuraIwahori.IdempotentDegree
open PadicHodge PadicHodge.Z PadicHodge.W
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem idemDeg (Z : Subgroup (Γ p)) [Z.Normal] [Fintype (Γ p ⧸ Z)] (ho : IsOpen (Z : Set (Γ p)))
    (hI : InertiaSubgroup₂ p ≤ Z) : ∃ e : Γ p ⧸ Z → Qp p ⊗[ℤ_[p]] Bcris p, CompleteOrthogonalIdempotents e ∧
      (∀ g q, algClosureTensorMap (σB g) (e q) = e (g * q)) ∧
      ∀ g a b q, Deg g a b → (algClosureTensorMap φB)^[b] (algClosureTensorMap (σB g) (e q)) = (algClosureTensorMap φB)^[a] (e q) := by
  obtain ⟨Q, ζ, h0, hb, hζ, hZ⟩ := ex_zeta ho hI
  have : NeZero Q := ⟨h0.ne'⟩
  choose a _ ha using fun g : Γ p => hζ.eq_pow_of_pow_eq_one (ξ := σF g ζ) (by
    rw [← map_pow, hζ.pow_eq_one, map_one])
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
  have gω : ∀ g : Γ p, g ω = ω ^ a g := fun g => coe_inj (by rw [ωp, ha, untilt_σF, ← σC_coe, hω]; rfl)
  have ga : ∀ (g : Γ p) η, IsPrimitiveRoot η Q → g η = η ^ a g := fun g η h => by
    obtain ⟨i, -, rfl⟩ := pω.eq_pow_of_pow_eq_one h.pow_eq_one
    rw [map_pow, gω, ← pow_mul, ← pow_mul, mul_comm]
  have st : ∀ (g : Γ p) η, IsPrimitiveRoot η Q → g η = η → g ∈ Z := fun g η h e => hZ g (by
    obtain ⟨i, -, hi⟩ := h.eq_pow_of_pow_eq_one pω.pow_eq_one
    rw [← ha, ← pow_one ζ, ← pow_mul, ← inj, one_mul, ← gω, pow_one, ← hi, map_pow, e])
  choose s hs using fun η : Qp p => show ∃ s : Γ p, s (Quotient.mk (MulAction.orbitRel (Γ p) _) η).out = η from
    (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel (Γ p) _) η)).symm :)
  have hκ : ∀ (g : Γ p) η, IsPrimitiveRoot η Q → ((s (g η))⁻¹ : Γ p ⧸ Z) = (g : Γ p ⧸ Z)⁻¹ * (s η : Γ p ⧸ Z)⁻¹ :=
    fun g η h => by
      have e : Quotient.mk (MulAction.orbitRel (Γ p) _) (g η) = Quotient.mk _ η := Quotient.sound ⟨g, rfl⟩
      have h1 := hs (g η)
      have h2 := hs η
      rw [e] at h1
      generalize (Quotient.mk (MulAction.orbitRel (Γ p) _) η).out = y at h1 h2
      have py : IsPrimitiveRoot y Q := (h2 ▸ h :).of_map_of_injective (s η).injective
      rw [← mul_inv_rev, inv_inj, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      refine st _ y py ?_
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, h1]
      generalize s η = r at h2 ⊢
      rw [← h2, AlgEquiv.mul_apply, ga r y py, map_pow, ga r _ (py.map_of_injective g.injective)]
  let j : Ainf p →+* Qp p ⊗[ℤ_[p]] Bcris p :=
    (Algebra.TensorProduct.includeRight.comp (cB.comp aC)).toRingHom
  have z : ∀ f f' : (Qp p)[X], (∀ η, IsPrimitiveRoot η Q → f.eval η = f'.eval η) →
      aeval (j (tm ζ)) f = aeval (j (tm ζ)) f' := fun f f' h => by
    obtain ⟨c, hc⟩ : cyclotomic Q (Qp p) ∣ f - f' := by
      rw [cyclotomic_eq_prod_X_sub_primitiveRoots pω]
      exact Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C Function.injective_id).set_pairwise _)
        fun η hη => dvd_iff_isRoot.2 (by simp [h η ((mem_primitiveRoots h0).1 hη)])
    have := congrArg j ((hζ.map_of_injective (f := WittVector.teichmuller p) fun a b e => by
      simpa [coeffZero_teichmuller] using congrArg c0 e).isRoot_cyclotomic h0)
    rw [← eval_map_apply, map_cyclotomic, map_zero] at this
    rw [← sub_eq_zero, ← map_sub, hc, map_mul, aeval_def, eval₂_eq_eval_map, map_cyclotomic, this, zero_mul]
  choose P hP using fun q : Γ p ⧸ Z => show ∃ P : (Qp p)[X], ∀ η, IsPrimitiveRoot η Q →
      P.eval η = if (s η : Γ p ⧸ Z)⁻¹ = q then 1 else 0 from
    ⟨Lagrange.interpolate (primitiveRoots Q _) id fun η => if (s η : Γ p ⧸ Z)⁻¹ = q then 1 else 0, fun η h =>
      Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn ((mem_primitiveRoots h0).2 h)⟩
  refine ⟨fun q => aeval (j (tm ζ)) (P q), ⟨⟨fun q => ?_, fun q q' h => ?_⟩, ?_⟩, fun g q => ?_, fun g a' b' q hg => ?_⟩
  · exact (map_mul _ _ _).symm.trans (z _ _ fun η h => by simp [hP _ η h])
  · refine (map_mul _ _ _).symm.trans ((z _ 0 fun η h' => ?_).trans (map_zero _))
    simp only [eval_mul, hP _ η h', eval_zero]
    split_ifs with a b
    · exact absurd (a.symm.trans b) h
    all_goals simp
  · exact (map_sum _ _ _).symm.trans ((z _ 1 fun η h => by simp [eval_finsetSum, hP _ η h]).trans (map_one _))
  · have : algClosureTensorMap (σB g) (j (tm ζ)) = aeval (j (tm ζ)) (X ^ a g : (Qp p)[X]) := by
      rw [map_pow, aeval_X, ← map_pow, ← tiltTeichmuller_pow, ha, ← galois_teichmuller_ainf]
      simp [j, algClosureTensorMap, σB, extendBcris_acrisToBcris, eA_aC_eq_aC_map]
    rw [← aeval_algHom_apply, this, ← aeval_comp]
    refine z _ _ fun η h => ?_
    rw [eval_comp, eval_pow, eval_X, ← ga g η h, hP _ _ h, hP _ _ (h.map_of_injective g.injective), hκ g η h]
    simp only [inv_mul_eq_iff_eq_mul]
  · have k : LocalCoefficients.Gal.fr b' (LocalCoefficients.Gal.sg g (j (tm ζ))) = LocalCoefficients.Gal.fr a' (j (tm ζ)) := by
      change LocalCoefficients.Gal.fr b' (algClosureTensorMap (extB (good_σ g)) (LocalCoefficients.Gal.iT (1 ⊗ₜ tm ζ))) = LocalCoefficients.Gal.fr a' (LocalCoefficients.Gal.iT (1 ⊗ₜ tm ζ))
      rw [LocalCoefficients.Gal.tmap_extB_iT, LocalCoefficients.Gal.fr_iT_apply, LocalCoefficients.Gal.fr_iT_apply]
      refine congrArg LocalCoefficients.Gal.iT (congrArg ((1 : Qp p) ⊗ₜ ·) (WittVector.ext fun i => ?_))
      change ((φA ^ b') (σA g (tm ζ))).coeff i = ((φA ^ a') (tm ζ)).coeff i
      rw [LocalCoefficients.Gal.frobenius_pow_coeff, LocalCoefficients.Gal.frobenius_pow_coeff, galois_teichmuller_ainf]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp only [tm, WittVector.teichmuller_coeff_zero]
        exact LocalCoefficients.Gal.galois_pow_eq_pow_of_deg hg hb
      · simp only [tm, WittVector.teichmuller_coeff_pos _ _ i hi]
        rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    rw [← LocalCoefficients.Gal.fr_eq, ← LocalCoefficients.Gal.fr_eq]
    change ((LocalCoefficients.Gal.fr b').comp (LocalCoefficients.Gal.sg g)) (aeval (j (tm ζ)) (P q)) = LocalCoefficients.Gal.fr a' (aeval (j (tm ζ)) (P q))
    rw [← aeval_algHom_apply, ← aeval_algHom_apply]
    exact congrArg (fun y => aeval y (P q)) k

end
end EichlerShimuraIwahori.IdempotentDegree
end
section

open scoped Classical TensorProduct
open Polynomial

namespace EichlerShimuraIwahori.CrystallineIdempotentCycle
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem inv_B1 (y : B1 p) (h : ∀ g, σT _ g y = y) : ∃ a, y = bT p _ (padicToBmaxPlus a) := by
  obtain ⟨d, b, hb⟩ := T_rep y
  obtain ⟨a, rfl⟩ := B_inv d (x := b) fun g => bT_injective coef_padicInt₂ (by
    rw [σ_rep hb, h g, map_mul, map_pow, hb, mul_assoc])
  refine ⟨a, ((tT_unit (p := p) (A := ℤ_[p])).pow d).mul_left_cancel ?_⟩
  rw [← hb, map_mul, map_pow, mul_comm]

theorem inv_TT (x : TT p) (h : ∀ g, algClosureTensorMap (σT _ g) x = x) : ∃ a, x = algebraMap (Qp p) _ a := by
  obtain ⟨ι, s, b, l, e1⟩ := co_rep q1 x
  choose a ha using fun l => inv_B1 (co q1 l x) fun g => by rw [← co_tmap_eq_map_co, h g]
  refine ⟨∑ i ∈ s, a (l i) • b i, e1.trans ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [ha]; exact ((q_tmul q1 _ _ 1).trans (by rw [mul_one]; rfl)).symm

theorem phi_zero {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {x : TT p}
    (h : ∀ g ∈ U, algClosureTensorMap (σT _ g) x = x) (h0 : algClosureTensorMap φT x = 0) : x = 0 := by
  refine co_ext q1 fun l => ?_
  rw [map_zero]
  by_contra hne
  have u := T_unit hU hne fun g hg => by rw [← co_tmap_eq_map_co, h g hg]
  have := (u.map φT).ne_zero
  rw [← co_tmap_eq_map_co, h0, map_zero] at this
  exact this rfl

theorem idem_P (Z : Subgroup (Γ p)) [Z.Normal] [Fintype (Γ p ⧸ Z)] (e : Γ p ⧸ Z → TT p)
    (he : CompleteOrthogonalIdempotents e) (hs : ∀ g q, algClosureTensorMap (σT _ g) (e q) = e (g * q))
    (x : TT p) (hx : ∀ g ∈ Z, algClosureTensorMap (σT _ g) x = x) (q : Γ p ⧸ Z) :
    ∃ a, x * e q = algebraMap (Qp p) _ a * e q := by
  have zq : ∀ z ∈ Z, ((z : Γ p) : Γ p ⧸ Z) = 1 := fun z hz => (QuotientGroup.eq_one_iff z).2 hz
  have inv : ∀ z ∈ Z, algClosureTensorMap (σT _ z) (x * e q) = x * e q := fun z hz => by
    rw [map_mul, hx z hz, hs, zq z hz, one_mul]
  let f : Γ p ⧸ Z → TT p := fun r => algClosureTensorMap (σT _ r.out) (x * e q)
  obtain ⟨a, ha⟩ := inv_TT (∑ r, f r) fun g => by
    rw [map_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft (g : Γ p ⧸ Z)) f)
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [f, Equiv.coe_mulLeft]
    have hz : ((↑g * r).out)⁻¹ * (g * r.out) ∈ Z := QuotientGroup.eq.1 (by
      rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq'])
    rw [← algClosureTensorMap_mul σT_mul, show g * r.out = (↑g * r).out * (((↑g * r).out)⁻¹ * (g * r.out)) by group,
      algClosureTensorMap_mul σT_mul, inv _ hz]
  refine ⟨a, ?_⟩
  rw [← ha, Finset.sum_mul, Finset.sum_eq_single 1]
  · have h1 : (1 : Γ p ⧸ Z).out ∈ Z := (QuotientGroup.eq_one_iff _).1 (QuotientGroup.out_eq' 1)
    simp only [f, inv _ h1, mul_assoc, (he.idem q).eq]
  · intro r _ hr
    simp only [f, map_mul, hs, QuotientGroup.out_eq', mul_assoc]
    rw [he.ortho (fun h => hr (by simpa using congrArg (· * q⁻¹) h)), mul_zero]
  · simp

theorem cycle {R Q : Type} [CommRing R] [Fintype Q] (e : Q → R) (he : CompleteOrthogonalIdempotents e)
    (hne : ∀ q, e q ≠ 0) (φ : R →+* R) (hP : ∀ q r, φ (e q) * e r = 0 ∨ φ (e q) * e r = e r)
    (hφ : ∀ q, φ (e q) ≠ 0) : ∃ π : Q → Q, Function.Injective π ∧ ∀ q, φ (e q) = e (π q) := by
  have dec : ∀ q, φ (e q) = ∑ r, φ (e q) * e r := fun q => by rw [← Finset.mul_sum, he.complete, mul_one]
  have ex : ∀ q, ∃ r, φ (e q) * e r = e r := fun q => by
    by_contra! h
    exact hφ q (by rw [dec]; exact Finset.sum_eq_zero fun r _ => (hP q r).resolve_right (h r))
  have dis : ∀ q q' r, φ (e q) * e r = e r → φ (e q') * e r = e r → q = q' := fun q q' r h h' => by
    by_contra hq
    refine hne r ?_
    rw [← h, ← h', ← mul_assoc, ← map_mul, he.ortho hq, map_zero, zero_mul]
  choose π hπ using ex
  have inj : Function.Injective π := fun q q' h => dis q q' (π q) (hπ q) (h ▸ hπ q')
  refine ⟨π, inj, fun q => ?_⟩
  rw [dec, Finset.sum_eq_single (π q), hπ q]
  · intro r _ hr
    refine (hP q r).resolve_right fun h => hr ?_
    obtain ⟨q', rfl⟩ := (Finite.injective_iff_surjective.1 inj) r
    rw [dis q q' _ h (hπ q')]
  · simp

end
end EichlerShimuraIwahori.CrystallineIdempotentCycle
end
section

open scoped Classical TensorProduct
open Polynomial

namespace EichlerShimuraIwahori.CyclicIdempotentExistence
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G EichlerShimuraIwahori.CrystallineIdempotentCycle
noncomputable section
variable {p : ℕ} [Fact p.Prime]

structure EpsCyc (U : Subgroup (Γ p)) (m : ℕ) (ε : ℕ → TT p) : Prop where
  pos : 0 < m
  succ : ∀ i, ε (i + 1) = algClosureTensorMap φT (ε i)
  per : ε m = ε 0
  ortho : ∀ i j, i < m → j < m → i ≠ j → ε i * ε j = 0
  idem : ∀ i, ε i * ε i = ε i
  sum : ∑ i ∈ Finset.range m, ε i = 1
  ne : ∀ i, ε i ≠ 0
  inv : ∀ i, ∀ g ∈ U, algClosureTensorMap (σT _ g) (ε i) = ε i
  P : ∀ x : TT p, (∀ g ∈ U, algClosureTensorMap (σT _ g) x = x) → ∀ i, ∃ a, x * ε i = algebraMap (Qp p) _ a * ε i
  deg : ∀ g a b, Deg g a b → (algClosureTensorMap φT)^[b] (algClosureTensorMap (σT _ g) (ε 0)) = ε a

theorem invariant_sup_inertia {U : Subgroup (Γ p)} [U.Normal] (hU : IsOpen (U : Set (Γ p))) {x : TT p}
    (h : ∀ g ∈ U, algClosureTensorMap (σT _ g) x = x) : ∀ g ∈ U ⊔ InertiaSubgroup₂ p, algClosureTensorMap (σT _ g) x = x := fun g hg => by
  obtain ⟨u, hu, i, hi, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hg
  rw [algClosureTensorMap_mul σT_mul, inertia_fixes_tensor_of_subgroup_fixes hU h hi, h u hu]

theorem tmap_frobenius_iterate_eq (ε : ℕ → TT p) (h : ∀ i, ε (i + 1) = algClosureTensorMap φT (ε i)) (a : ℕ) : (algClosureTensorMap φT)^[a] (ε 0) = ε a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', ih, h]

theorem ex_eps {U : Subgroup (Γ p)} [U.Normal] (hU : IsOpen (U : Set (Γ p))) : ∃ m ε, EpsCyc U m ε := by
  let Z := U ⊔ InertiaSubgroup₂ p
  have ho : IsOpen (Z : Set (Γ p)) := Subgroup.isOpen_mono le_sup_left hU
  have := Subgroup.quotient_finite_of_isOpen _ ho
  have := Fintype.ofFinite (Γ p ⧸ Z)
  obtain ⟨e0, e1, e2, e3⟩ := IdempotentDegree.idemDeg Z ho le_sup_right
  let β : Qp p ⊗[ℤ_[p]] Bcris p →ₐ[Qp p] TT p := coeffTensorMap (Qp p) (βT ℤ_[p])
  let e : Γ p ⧸ Z → TT p := fun q => β (e0 q)
  have he : CompleteOrthogonalIdempotents e := e1.map β.toRingHom
  have hs : ∀ g q, algClosureTensorMap (σT _ g) (e q) = e (g * q) := fun g q => by
    simp only [e, ← e2]; exact (cmap_tmap_eq_tmap_cmap (fun x => βT_σ g x) _).symm
  have hφ : ∀ x, β (algClosureTensorMap φB x) = algClosureTensorMap φT (β x) := fun x => cmap_tmap_eq_tmap_cmap (fun y => βT_φ y) x
  have hφk : ∀ k x, β ((algClosureTensorMap φB)^[k] x) = (algClosureTensorMap φT)^[k] (β x) := fun k =>
    Function.Semiconj.iterate_right (f := β) hφ k
  have zq : ∀ z ∈ Z, ∀ q, (z : Γ p ⧸ Z) * q = q := fun z hz q => by
    rw [(QuotientGroup.eq_one_iff z).2 hz, one_mul]
  have einv : ∀ q, ∀ g ∈ Z, algClosureTensorMap (σT _ g) (e q) = e q := fun q g hg => by rw [hs, zq g hg]
  have hne : ∀ q, e q ≠ 0 := fun q h0 => by
    have : ∀ r, e r = 0 := fun r => by
      have := hs (r.out * q.out⁻¹) q
      rw [h0, map_zero, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq',
        QuotientGroup.out_eq', inv_mul_cancel_right] at this
      exact this.symm
    have hc := he.complete
    rw [Finset.sum_eq_zero fun r _ => this r] at hc
    exact zero_ne_one hc
  have φinv : ∀ q, ∀ g ∈ Z, algClosureTensorMap (σT _ g) (algClosureTensorMap φT (e q)) = algClosureTensorMap φT (e q) := fun q g hg => by
    rw [tmap_tmap_eq_of_comm_sq (σT_φ g), einv q g hg]
  obtain ⟨π, inj, hπ⟩ := cycle e he hne (algClosureTensorMap φT).toRingHom (fun q r => by
    obtain ⟨a, ha⟩ := idem_P Z e he hs _ (φinv q) r
    change algClosureTensorMap φT (e q) * e r = 0 ∨ algClosureTensorMap φT (e q) * e r = e r
    have i2 : (algebraMap (Qp p) (TT p) a * e r) * (algebraMap (Qp p) (TT p) a * e r) =
        algebraMap (Qp p) (TT p) a * e r := by
      rw [← ha, mul_mul_mul_comm, ← map_mul, (he.idem q).eq, (he.idem r).eq]
    by_cases a0 : a = 0
    · left; rw [ha, a0, map_zero, zero_mul]
    by_cases a1 : a = 1
    · right; rw [ha, a1, map_one, one_mul]
    exfalso
    refine hne r ?_
    have k : algebraMap (Qp p) (TT p) (a * a - a) * e r = 0 := by
      rw [map_sub, map_mul]
      linear_combination i2 - (algebraMap (Qp p) (TT p) a * algebraMap (Qp p) (TT p) a) * (he.idem r).eq
    have u : a * a - a ≠ 0 := by
      rw [show a * a - a = a * (a - 1) by ring]; exact mul_ne_zero a0 (sub_ne_zero.2 a1)
    exact ((IsUnit.mk0 _ u).map (algebraMap (Qp p) (TT p))).mul_right_eq_zero.1 k)
    (fun q h0 => hne q (phi_zero ho (einv q) h0))
  let m := Function.minimalPeriod π 1
  have hm : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts (inj.mem_periodicPts 1)
  let ε : ℕ → TT p := fun i => e (π^[i] 1)
  have succ : ∀ i, ε (i + 1) = algClosureTensorMap φT (ε i) := fun i => by
    simp only [ε, Function.iterate_succ_apply']; exact (hπ _).symm
  have per : ε m = ε 0 := by simp only [ε, m, Function.iterate_minimalPeriod, Function.iterate_zero_apply]
  have ortho : ∀ i j, i < m → j < m → i ≠ j → ε i * ε j = 0 := fun i j hi hj hij =>
    he.ortho fun h => hij (Function.iterate_injOn_Iio_minimalPeriod hi hj h)
  have idem : ∀ i, ε i * ε i = ε i := fun i => (he.idem _).eq
  have inv : ∀ i, ∀ g ∈ U, algClosureTensorMap (σT _ g) (ε i) = ε i := fun i g hg =>
    einv _ g (le_sup_left (a := U) hg)
  have sum : ∑ i ∈ Finset.range m, ε i = 1 := by
    have hfix : algClosureTensorMap φT (∑ i ∈ Finset.range m, ε i) = ∑ i ∈ Finset.range m, ε i := by
      rw [map_sum]
      simp only [← succ]
      have h1 := Finset.sum_range_succ ε m
      rw [Finset.sum_range_succ', per] at h1
      linear_combination h1
    obtain ⟨a, ha⟩ := F0_fs _ (F0_inv hU (x := ∑ i ∈ Finset.range m, ε i) fun g hg => by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => inv i g hg) hfix
    have h2 : (∑ i ∈ Finset.range m, ε i) * ε 0 = ε 0 := by
      rw [Finset.sum_mul, Finset.sum_eq_single 0 (fun i hi h0 => ortho i 0 (Finset.mem_range.1 hi) hm h0)
        (fun h => absurd (Finset.mem_range.2 hm) h), idem]
    rw [ha] at h2 ⊢
    by_contra a1
    have u : a - 1 ≠ 0 := sub_ne_zero.2 fun h => a1 (by rw [h, map_one])
    refine hne (π^[0] 1) (((IsUnit.mk0 _ u).map (algebraMap (Qp p) (TT p))).mul_right_eq_zero.1 ?_)
    rw [map_sub, map_one, sub_mul, one_mul]; exact sub_eq_zero.2 h2
  refine ⟨m, ε, hm, succ, per, ortho, idem, sum, fun i => hne _, inv, fun x hx i => ?_, fun g a b hg => ?_⟩
  · exact idem_P Z e he hs x (invariant_sup_inertia hU hx) _
  · rw [← tmap_frobenius_iterate_eq ε succ a]
    have := congrArg β (e3 g a b 1 hg)
    rw [hφk, hφk, cmap_tmap_eq_tmap_cmap (fun x => βT_σ g x)] at this
    exact this

end
end EichlerShimuraIwahori.CyclicIdempotentExistence
end
section

open scoped TensorProduct Matrix
open Polynomial

namespace EichlerShimuraIwahori.WeilGroupPeriodAction
open PadicHodge PadicHodge.Z PadicHodge.W
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n}

theorem phi_pow_C (k : ℕ) (a : TT p) : (φX ^ k) (C a) = C ((algClosureTensorMap φT)^[k] a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', AlgHom.mul_apply, ih, φX_C, Function.iterate_succ_apply']

theorem psiX_iterate_tmap_phiS (k : ℕ) (x : Qp p ⊗[ℤ_[p]] Bst p) : ΨX ((algClosureTensorMap φS)^[k] x) = (φX ^ k) (ΨX x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, ΨX_φ, pow_succ, AlgHom.mul_apply]

theorem wd_full {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)} {N : Matrix (Fin n) (Fin n) (Qp p)}
    (h : IsWeilDeligneRepOf H ρ r N) : ∃ (H' : Subgroup (Γ p)) (V : GL (Fin n) (TT p)[X]), IsOpen (H' : Set (Γ p)) ∧ H' ≤ H ∧
      (∀ g ∈ H', acT σX ρ g V.val = V.val) ∧
      V.val.map (fun f => -derivative f) = V.val * N.map (algebraMap _ _) ∧
      ∀ g ∈ H, ∀ a b, Deg g a b →
        (acT σX ρ g V.val).map (φX ^ b) = V.val.map (φX ^ a) * (r g).map (algebraMap _ _) := by
  obtain ⟨-, H', W, h1, h2, h3, h4, h5⟩ := h
  refine ⟨H', Matrix.GeneralLinearGroup.map ΨX.toRingHom W, h1, h2, fun g hg => ?_, ?_, fun g hg a b hd => ?_⟩
  · exact (ac_Ψ g _).trans (congrArg (·.map ΨX) (h3 g hg))
  · have := congrArg (·.map ΨX) h4
    simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes, ΨX_N] at this
    exact this
  · have := congrArg (·.map ΨX) (h5 g hg a b hd)
    simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes, psiX_iterate_tmap_phiS] at this
    change (acT σX ρ g (W.val.map ΨX)).map (φX ^ b) = (W.val.map ΨX).map (φX ^ a) * _
    rw [ac_Ψ]
    simpa only [Matrix.map_map, Function.comp_def] using this

theorem ex_core {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) :
    ∃ U' : Subgroup (Γ p), U'.Normal ∧ IsOpen (U' : Set (Γ p)) ∧ U' ≤ U := by
  refine ⟨U.normalCore, inferInstance, ?_, U.normalCore_le⟩
  have := U.quotient_finite_of_isOpen hU
  have := U.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ hU))

end
end EichlerShimuraIwahori.WeilGroupPeriodAction
end
