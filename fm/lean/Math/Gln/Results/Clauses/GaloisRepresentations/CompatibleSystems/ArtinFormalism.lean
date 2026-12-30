import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.InductionStatement
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.Restriction
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.EulerPolynomials
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.SphericalWhittaker
import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Induced

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped Pointwise

namespace MainClauses.ArithmeticGeometry.System

namespace Artin

theorem orbit_field {k L Ω T : Type} [Field k] [Field L] [Finite L] [Fintype k] [CommRing Ω] [IsDomain Ω] [Algebra k L] [Algebra k Ω]
    (u : T → T) (φ : T → (L →ₐ[k] Ω)) (inj : Function.Injective φ) (hu : ∀ t a, φ (u t) a = φ t a ^ Fintype.card k) (t : T) :
    Nat.card T = Module.finrank k L ∧ ∀ m, u^[m] t = t ↔ Module.finrank k L ∣ m := by
  have it (m : ℕ) (a : L) : φ (u^[m] t) a = φ t ((FiniteField.frobeniusAlgHom k L ^ m) a) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', hu, ih, pow_succ', AlgHom.mul_apply]
      exact (map_pow (φ t) _ _).symm
  have iff (m m' : ℕ) : u^[m] t = u^[m'] t ↔ FiniteField.frobeniusAlgHom k L ^ m = FiniteField.frobeniusAlgHom k L ^ m' :=
    ⟨fun e => AlgHom.ext fun a => (φ t).toRingHom.injective ((it m a).symm.trans ((congrArg (φ · a) e).trans (it m' a))),
      fun e => inj (AlgHom.ext fun a => by rw [it, it, e])⟩
  have := Finite.of_injective φ inj
  refine ⟨le_antisymm ((Nat.card_le_card_of_injective φ inj).trans (card_algHom_le_finrank k L Ω))
    ((Nat.card_fin _).ge.trans (Nat.card_le_card_of_injective (fun n : Fin (Module.finrank k L) => u^[n] t) fun a b e =>
      (FiniteField.bijective_frobeniusAlgHom_pow k L).1 ((iff _ _).1 e))), fun m => (iff m 0).trans ?_⟩
  rw [pow_zero, ← orderOf_dvd_iff_pow_eq_one, FiniteField.orderOf_frobeniusAlgHom]

theorem orbit_ideal {R S B X : Type} [CommRing R] [CommRing S] [CommRing B] (i : R →+* S) (b : R →+* B) (p : Ideal R) [p.IsMaximal]
    (P : Ideal S) [P.IsMaximal] [Finite (S ⧸ P)] (Q : Ideal B) [hQ : Q.IsPrime] (le : p ≤ P.comap i) (le' : p ≤ Q.comap b) (ψ : X → S →+* B)
    (hψ : ∀ x r, ψ x (i r) = b r) (sep : ∀ x y, (∀ a, ψ x a - ψ y a ∈ Q) → x = y) (u : X → X) {f : ℕ}
    (hf : Nat.card (S ⧸ P) = Nat.card (R ⧸ p) ^ f) (hu : ∀ x a, ψ (u x) a - ψ x a ^ Nat.card (R ⧸ p) ∈ Q) (x : X) (hx : Q.comap (ψ x) = P) :
    Nat.card {y // Q.comap (ψ y) = P} = f ∧ ∀ m, u^[m] x = x ↔ f ∣ m := by
  let _ := Ideal.Quotient.field P
  let _ := Ideal.Quotient.field p
  let _ : Algebra (R ⧸ p) (S ⧸ P) := (Ideal.quotientMap P i le).toAlgebra
  let _ : Algebra (R ⧸ p) (B ⧸ Q) := (Ideal.quotientMap Q b le').toAlgebra
  have : Finite (R ⧸ p) := Finite.of_injective _ (algebraMap (R ⧸ p) (S ⧸ P)).injective
  let _ := Fintype.ofFinite (R ⧸ p)
  have rk : Module.finrank (R ⧸ p) (S ⧸ P) = f :=
    Nat.pow_right_injective (Finite.one_lt_card (α := R ⧸ p)) ((Module.natCard_eq_pow_finrank (K := R ⧸ p)).symm.trans hf)
  have stab (y : X) : Q.comap (ψ (u y)) = Q.comap (ψ y) := by
    ext a
    rw [Ideal.mem_comap, Ideal.mem_comap, ← hQ.pow_mem_iff_mem (r := ψ y a) _ (Nat.card_pos (α := R ⧸ p))]
    exact ⟨fun k => by simpa only [sub_sub_cancel] using Q.sub_mem k (hu y a), fun k => by simpa only [sub_add_cancel] using Q.add_mem (hu y a) k⟩
  let u' (y : {y // Q.comap (ψ y) = P}) : {y // Q.comap (ψ y) = P} := ⟨u y.1, (stab y.1).trans y.2⟩
  let φ (y : {y // Q.comap (ψ y) = P}) : (S ⧸ P) →ₐ[R ⧸ p] (B ⧸ Q) :=
    { Ideal.quotientMap Q (ψ y.1) y.2.ge with
      commutes' := fun r => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
        exact congrArg (Ideal.Quotient.mk Q) (hψ y.1 r) }
  obtain ⟨c, d⟩ := orbit_field u' φ
    (fun y z e => Subtype.ext (sep _ _ fun a => Ideal.Quotient.eq.1 (congrArg (· (Ideal.Quotient.mk P a)) e)))
    (fun y a => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← Nat.card_eq_fintype_card]
      exact (Ideal.Quotient.eq.2 (hu y.1 a)).trans (map_pow (Ideal.Quotient.mk Q) _ _)) ⟨x, hx⟩
  refine ⟨c.trans rk, fun m => ?_⟩
  have semi : Function.Semiconj Subtype.val u' u := fun _ => rfl
  rw [← rk, ← d m, Subtype.ext_iff, semi.iterate_right m]

theorem character {H G E : Type} [Group H] [Group G] [Field E] {r n : ℕ} {res : H →* G} {ρ : H →* GL (Fin r) E} {τ : G →* GL (Fin n) E}
    [Fintype (G ⧸ res.range)] (inj : Function.Injective res) (ind : IsInduced res ρ τ) (g : G) :
    (τ g).val.trace = ∑ x : G ⧸ res.range, Function.extend res (fun s => (ρ s).val.trace) 0 (x.out⁻¹ * g * x.out) := by
  obtain ⟨e, he⟩ := ind
  rw [Matrix.trace, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [diag_apply, he]
  by_cases k : ∃ s, res s = x.out⁻¹ * g * x.out
  · obtain ⟨s, k⟩ := k
    simp only [← k, inj.extend_apply]
    rfl
  · simp only [Function.extend_apply' _ _ _ k, Pi.zero_apply, Finset.sum_const_zero]

theorem sum_roots {E : Type} [Field E] {n : ℕ} (σ : E →+* ℂ) (M : GL (Fin n) E) (m : ℕ) :
    σ (M ^ m).val.trace = ((M.val.charpoly.map σ).roots.map (· ^ m)).sum := by
  rw [← Matrix.charpoly_map, ← ReciprocityAllWeights.EtaleCohomologyOfVarieties.ComplexEigenvalues.roots_pow, ← Matrix.trace_eq_sum_roots_charpoly, ← RingHom.mapMatrix_apply, ← map_pow,
    RingHom.mapMatrix_apply, Units.val_pow_eq_pow_val]
  exact AddMonoidHom.map_trace σ _

theorem sum_bind {f : ℕ} (hf : 0 < f) (M : Multiset ℂ) (m : ℕ) :
    ((M.bind (nthRoots f)).map (· ^ m)).sum = f * if f ∣ m then (M.map (· ^ (m / f))).sum else 0 := by
  rw [Multiset.map_bind, Multiset.sum_bind]
  simp only [FontaineMazurTheory.Automorphy.Poles.sum_nthRoots hf]
  split_ifs
  · exact Multiset.sum_map_mul_left
  · simp

theorem eventually_notMem {F : Type} [Field F] [NumberField F] {d : 𝓞 (AlgebraicClosure F)} (hd : d ≠ 0) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔔 : Ideal (𝓞 (AlgebraicClosure F)), 𝔔.LiesOver v.asIdeal → d ∉ 𝔔 := by
  refine (Ideal.finite_factors (Ideal.under_ne_bot_of_integral_mem (R := 𝓞 F) hd (Ideal.mem_span_singleton_self d)
    (Algebra.IsIntegral.isIntegral d))).subset fun v hv => ?_
  by_contra k
  refine hv fun 𝔔 lies mem => k (Ideal.dvd_iff_le.2 ?_)
  rw [lies.over]
  exact Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 mem)

theorem ne_zero_of_mem_satI {K : CharactersWithLocalConditions.Fld} [NumberField K] {B : AutomorphicTensorProduct.Isob K} {w : HeightOneSpectrum (𝓞 K)} (h : ∀ π ∈ B, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc w) α) :
    ∀ a ∈ AutomorphicTensorProduct.satI B w, a ≠ 0 := fun a m => by
  obtain ⟨π, hπ, m⟩ := Multiset.mem_bind.1 m
  obtain ⟨α, k⟩ := h π hπ
  obtain ⟨β, b, e⟩ := Classical.epsilon_spec (p := fun t => ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc w) α ∧ t = AutomorphicRepresentationsGL.ms α) ⟨_, α, k, rfl⟩
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (e ▸ m : a ∈ AutomorphicRepresentationsGL.ms β)
  exact RankinSelbergTheory.hecke_ne b i

variable {F K : CharactersWithLocalConditions.Fld} [NumberField F] [NumberField K] {h : F ≤ K} {res : Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure F/F)}

theorem setup (hres : IsRestriction h res) : ∃ J : 𝓞 (AlgebraicClosure K) ≃+* 𝓞 (AlgebraicClosure F),
    (∀ x, J (algebraMap (𝓞 K) _ (RingOfIntegers.mapRingHom (AutomorphicRepresentationsGL.incl h) x)) = algebraMap (𝓞 F) _ x) ∧ (∀ g x, J (g • x) = res g • J x) ∧
      Function.Injective res ∧ Finite (Gal(AlgebraicClosure F/F) ⧸ res.range) ∧
      ∀ γ : Gal(AlgebraicClosure F/F), (∀ a : 𝓞 K, γ • J (algebraMap (𝓞 K) _ a) = J (algebraMap (𝓞 K) _ a)) → γ ∈ res.range := by
  obtain ⟨j, base, comm⟩ := hres
  let φ (γ : Gal(AlgebraicClosure F/F)) : K →+* AlgebraicClosure F := γ.toRingEquiv.toRingHom.comp (j.symm.toRingHom.comp (algebraMap K _))
  have mem (γ : Gal(AlgebraicClosure F/F)) (all : ∀ x : K, γ (j.symm (algebraMap K _ x)) = j.symm (algebraMap K _ x)) : γ ∈ res.range := by
    refine ⟨{ j.symm.trans (γ.toRingEquiv.trans j) with commutes' x := (congrArg j (all x)).trans (j.apply_symm_apply _) },
      AlgEquiv.ext fun x => j.injective ((comm _ x).trans ?_)⟩
    exact congrArg (fun y => j (γ y)) (j.symm_apply_apply x)
  refine ⟨RingOfIntegers.mapRingEquiv j.symm, fun x => RingOfIntegers.ext (j.symm_apply_eq.2 (base x).symm),
    fun g x => RingOfIntegers.ext (j.symm_apply_eq.2 ((comm g (j.symm x)).trans (congrArg g (j.apply_symm_apply _))).symm),
    fun a b e => AlgEquiv.ext fun x => ?_, Finite.of_injective (fun x => φ x.out) fun x y e => ?_, fun γ fix => mem γ fun x => ?_⟩
  · rw [← j.apply_symm_apply x, ← comm, ← comm, e]
  · rw [← x.out_eq, ← y.out_eq]
    exact QuotientGroup.eq.2 (mem _ fun a => x.out.symm_apply_eq.2 (RingHom.congr_fun e a).symm)
  · exact RingHom.congr_fun (IsFractionRing.ringHom_ext (A := 𝓞 K) (f1 := φ γ) (f2 := φ 1) fun a => congrArg Subtype.val (fix a)) x

end Artin

variable {F K : CharactersWithLocalConditions.Fld} [NumberField F] [NumberField K] {h : F ≤ K} {res : Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure F/F)}
  {ℓ r n : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ)}
  {τ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)} {B : AutomorphicTensorProduct.Isob K}

theorem roots_induced (t : IsRestriction h res) (ind : IsInduced res ρ τ) (m : Matches σ ρ B) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔔 : Ideal (𝓞 (AlgebraicClosure F)), 𝔔.IsMaximal → 𝔔.LiesOver v.asIdeal →
      ∀ g : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔔) →
        ((τ g⁻¹).val.charpoly.map σ.toRingHom).roots = ∑ w ∈ BaseChangeAndInduction.ov h v, (AutomorphicTensorProduct.satI B w).bind (nthRoots (AutomorphicTensorProduct.fd h w)) := by
  classical
  obtain ⟨J, base, comm, inj, fin, mem⟩ := Artin.setup t
  let _ := Fintype.ofFinite (Gal(AlgebraicClosure F/F) ⧸ res.range)
  let Ψ (γ : Gal(AlgebraicClosure F/F)) : 𝓞 (AlgebraicClosure K) →+* 𝓞 (AlgebraicClosure F) := (MulSemiringAction.toRingHom _ _ γ).comp J.toRingHom
  let ψ (x : Gal(AlgebraicClosure F/F) ⧸ res.range) : 𝓞 K →+* 𝓞 (AlgebraicClosure F) := (Ψ x.out).comp (algebraMap _ _)
  have val (γ : Gal(AlgebraicClosure F/F)) (a : 𝓞 K) : ψ γ a = γ • J (algebraMap (𝓞 K) _ a) := by
    obtain ⟨⟨_, s, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul res.range γ
    have fix : s • algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K)) a = algebraMap (𝓞 K) _ a := RingOfIntegers.ext (s.commutes a)
    refine (congrArg (· • J (algebraMap (𝓞 K) _ a)) e).trans ?_
    rw [mul_smul, ← comm, fix]
  have hψ (x) (a : 𝓞 F) : ψ x (RingOfIntegers.mapRingHom (AutomorphicRepresentationsGL.incl h) a) = algebraMap (𝓞 F) _ a :=
    (congrArg (x.out • ·) (base a)).trans (RingOfIntegers.ext (x.out.commutes a))
  have sep : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ x y, ∀ 𝔔 : Ideal (𝓞 (AlgebraicClosure F)), 𝔔.LiesOver v.asIdeal →
      (∀ a, ψ x a - ψ y a ∈ 𝔔) → x = y := by
    refine eventually_all.2 fun x => eventually_all.2 fun y => ?_
    by_cases k : ∀ a, ψ x a = ψ y a
    · refine .of_forall fun _ _ _ _ => ?_
      rw [← x.out_eq, ← y.out_eq]
      refine QuotientGroup.eq.2 (mem _ fun a => ?_)
      rw [mul_smul, inv_smul_eq_iff]
      exact (k a).symm
    · obtain ⟨a, k⟩ := not_forall.1 k
      exact (Artin.eventually_notMem (sub_ne_zero.2 k)).mono fun v hv 𝔔 lies all => absurd (all a) (hv 𝔔 lies)
  filter_upwards [sep, (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).1 m] with v sep m 𝔔 max lies g frob
  have maxP (γ) : (𝔔.comap (Ψ γ)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ ((MulAction.surjective γ).comp J.surjective)
  let W (x : Gal(AlgebraicClosure F/F) ⧸ res.range) : HeightOneSpectrum (𝓞 K) :=
    ⟨𝔔.comap (ψ x), inferInstance, Ring.ne_bot_of_isMaximal_of_not_isField
      (Ideal.IsMaximal.under (𝓞 K) (𝔔.comap (Ψ x.out))) (RingOfIntegers.not_isField K)⟩
  have under (x) : AutomorphicTensorProduct.und h (W x) = v := BaseChangeAndInduction.placeUnder_eq_iff_comap₂.2 (lies.over.trans (Ideal.ext fun a => by
    rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, hψ]))
  have norm (x) : Ideal.absNorm (W x).asIdeal = Ideal.absNorm v.asIdeal ^ AutomorphicTensorProduct.fd h (W x) := by rw [BaseChangeAndInduction.absNorm_eq_absNorm_placeUnder_pow₂ h, under]
  have orbit (x) : Nat.card {y // 𝔔.comap (ψ y) = (W x).asIdeal} = AutomorphicTensorProduct.fd h (W x) ∧ ∀ k, (g • ·)^[k] x = x ↔ AutomorphicTensorProduct.fd h (W x) ∣ k := by
    have := v.isMaximal
    have := (W x).isMaximal
    have := Ideal.finiteQuotientOfFreeOfNeBot _ (W x).ne_bot
    refine Artin.orbit_ideal _ _ v.asIdeal _ 𝔔 (BaseChangeAndInduction.placeUnder_eq_iff_comap₂.1 (under x)).le lies.over.le ψ hψ (fun x y => sep x y 𝔔 lies) _ (norm x)
      (fun y a => ?_) x rfl
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    have e := val (g * y) a
    rw [mul_smul, ← val] at e
    exact (congrArg (· - _ ∈ 𝔔) e).mpr (frob _)
  have fixed (x : Gal(AlgebraicClosure F/F) ⧸ res.range) (k : ℕ) : x.out⁻¹ * g⁻¹ ^ k * x.out ∈ res.range ↔ AutomorphicTensorProduct.fd h (W x) ∣ k := by
    rw [← (orbit x).2, smul_iterate_apply, inv_pow, ← _root_.mul_inv_rev, ← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul,
      MulAction.Quotient.mk_smul_out]
  have onto (w) (hw : w ∈ BaseChangeAndInduction.ov h v) : ∃ x, W x = w := by
    have := w.isMaximal
    obtain ⟨𝔓, max', lies'⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (AlgebraicClosure K)) w.asIdeal
    have : (𝔓.comap J.symm).IsMaximal := Ideal.comap_isMaximal_of_surjective _ J.symm.surjective
    have l : (𝔓.comap J.symm).LiesOver v.asIdeal := ⟨(BaseChangeAndInduction.placeUnder_eq_iff_comap₂.1 (BaseChangeAndInduction.mem_placesOver₆.1 hw)).trans (Ideal.ext fun a => by
      rw [lies'.over, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, ← base, J.symm_apply_apply])⟩
    obtain ⟨γ, e⟩ := FontaineMazurTheory.DeRham.Purity.exists_smul_eq_of_liesOver lies l
    refine ⟨(γ⁻¹ :), HeightOneSpectrum.ext (Ideal.ext fun a => ?_)⟩
    rw [lies'.over, Ideal.mem_comap, Ideal.mem_comap, val, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    first | rw [e] | rw [← e]
    rw [Ideal.mem_comap, J.symm_apply_apply]
  have each (k : ℕ) (x : Gal(AlgebraicClosure F/F) ⧸ res.range) :
      σ.toRingHom (Function.extend res (fun s => (ρ s).val.trace) 0 (x.out⁻¹ * g⁻¹ ^ k * x.out)) =
        if AutomorphicTensorProduct.fd h (W x) ∣ k then ((AutomorphicTensorProduct.satI B (W x)).map (· ^ (k / AutomorphicTensorProduct.fd h (W x)))).sum else 0 := by
    split_ifs with d
    · obtain ⟨s, hs⟩ := (fixed x _).2 dvd_rfl
      have e := (m _ (BaseChangeAndInduction.mem_placesOver₆.2 (under x))).2 _ (maxP x.out) ⟨rfl⟩ s⁻¹ fun y => by
        have a : Ψ x.out (s⁻¹ • y) = g ^ AutomorphicTensorProduct.fd h (W x) • Ψ x.out y := by
          refine (congrArg (x.out • ·) (comm _ y)).trans ?_
          rw [map_inv, hs, ← mul_smul]
          refine Eq.trans ?_ (mul_smul _ _ _)
          congr 1
          group
        rw [Ideal.mem_comap, map_sub, map_pow, a, norm]
        exact pow_smul_sub_mem frob _ _
      have c := conj_pow (a := x.out⁻¹) (b := g⁻¹ ^ AutomorphicTensorProduct.fd h (W x)) (i := k / AutomorphicTensorProduct.fd h (W x))
      rw [inv_inv, ← hs, ← pow_mul, Nat.mul_div_cancel' d, ← map_pow] at c
      rw [← c, inj.extend_apply, map_pow, Artin.sum_roots, ← e, inv_inv]
    · rw [Function.extend_apply' _ _ _ fun k => d ((fixed x _).1 k), Pi.zero_apply, map_zero]
  refine FontaineMazurTheory.Automorphy.Poles.multiset_eq_of_sums fun k => ?_
  rw [← Artin.sum_roots, ← map_pow, Artin.character inj ind, map_sum, Finset.sum_congr rfl fun x _ => each k x,
    ← Finset.sum_fiberwise_of_maps_to' (g := W) (fun x _ => BaseChangeAndInduction.mem_placesOver₆.2 (under x))
      fun w => if AutomorphicTensorProduct.fd h w ∣ k then ((AutomorphicTensorProduct.satI B w).map (· ^ (k / AutomorphicTensorProduct.fd h w))).sum else 0]
  refine Eq.trans (Finset.sum_congr rfl fun w hw => ?_)
    (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun a : ℂ => a ^ k)) _ _).symm
  refine Eq.trans ?_ (Artin.sum_bind (BaseChangeAndInduction.fd_pos h w) _ k).symm
  obtain ⟨x, rfl⟩ := onto w hw
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 2
  rw [← (orbit x).1]
  exact (Nat.subtype_card _ fun y => by rw [Finset.mem_filter_univ, HeightOneSpectrum.ext_iff]).symm

theorem matches_induced (t : IsRestriction h res) : IsGeometric ρ → IsInduced res ρ τ → Matches σ ρ B → ∀ A, Matches σ τ A ↔ AutomorphicTensorProduct.IsWeakAutomorphicInduction h B A := by
  intro _ ind m A
  have key := (roots_induced t ind m).and (((BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).1 m).and (eventually_heckeM A))
  constructor
  · intro mA
    refine (key.and (mA.and (ReciprocityAllWeights.GaloisAwayFromEll.eventually_exists_frobenius (F := F) (AlgebraicClosure F)))).mono ?_
    rintro v ⟨⟨a, b, u⟩, ⟨-, c⟩, g, 𝔔, max, lies, acts⟩
    exact (BaseChangeAndInduction.eulerPolynomial_eq_finprod_iff_satake_eq_nthRoots (Artin.ne_zero_of_mem_satI u) fun w hw => Artin.ne_zero_of_mem_satI (b w hw).1).2 ((c 𝔔 max lies g acts).symm.trans (a 𝔔 max lies g acts))
  · intro ai
    refine (key.and ai).mono ?_
    rintro v ⟨⟨a, b, u⟩, c⟩
    exact ⟨u, fun 𝔔 max lies g acts =>
      (a 𝔔 max lies g acts).trans ((BaseChangeAndInduction.eulerPolynomial_eq_finprod_iff_satake_eq_nthRoots (Artin.ne_zero_of_mem_satI u) fun w hw => Artin.ne_zero_of_mem_satI (b w hw).1).1 c).symm⟩

end MainClauses.ArithmeticGeometry.System
