import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.Steps
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.ArtinFormalism
import Gln.Results.Clauses.LFunctions.RankinSelberg.RiemannHypothesis
import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.SatakeFromPointCounts
import Gln.Reciprocity.AllWeights.AutomorphicForms.Transfers.InducedEulerPolynomial
import Gln.GaussianModel.RankTwo.CombinedTheorems

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise

namespace MainClauses.ArithmeticGeometry.Dict
open WeilDeligneTheory LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob satI)

namespace Induced

theorem mem_gal {k : Fld} {g : GQ} : g ∈ Gal k ↔ ∀ a : k, g a = a :=
  (IntermediateField.mem_fixingSubgroup_iff k g).trans ⟨fun h a => h a a.2, fun h a m => h ⟨a, m⟩⟩

variable {k K : Fld} [NumberField k] [NumberField K]

theorem mem_gal' {g : GQ} : g ∈ Gal k ↔ ∀ a : 𝓞 k, g • algebraMap (𝓞 k) (𝓞 Qb) a = algebraMap (𝓞 k) (𝓞 Qb) a :=
  mem_gal.trans ⟨fun h a => RingOfIntegers.ext (h a), fun h => RingHom.congr_fun
    (IsFractionRing.ringHom_ext (A := 𝓞 k) (f1 := (g : Qb →+* Qb).comp (inc k)) (f2 := inc k) fun a => congrArg Subtype.val (h a))⟩

theorem eventually_notMem {d : 𝓞 Qb} (hd : d ≠ 0) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∀ 𝔔 : Ideal (𝓞 Qb), 𝔔.LiesOver v.asIdeal → d ∉ 𝔔 := by
  refine (Ideal.finite_factors (Ideal.under_ne_bot_of_integral_mem (R := 𝓞 k) hd (Ideal.mem_span_singleton_self d)
    (Algebra.IsIntegral.isIntegral d))).subset fun v hv => ?_
  by_contra c
  refine hv fun 𝔔 lies mem => c (Ideal.dvd_iff_le.2 ?_)
  rw [lies.over]
  exact Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 mem)

theorem exists_frobenius : ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∃ (g : Gal k) (𝔔 : Ideal (𝓞 Qb)), 𝔔.IsMaximal ∧
    𝔔.LiesOver v.asIdeal ∧ ∀ x : 𝓞 Qb, (g : GQ) • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔔 := by
  have : IsAlgClosure k Qb := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  filter_upwards [ReciprocityAllWeights.GaloisAwayFromEll.eventually_exists_frobenius (F := k) Qb] with v ⟨g, 𝔔, h⟩
  exact ⟨⟨g.restrictScalars ℚ, mem_gal.2 g.commutes⟩, 𝔔, h⟩

theorem transitive {I : Ideal (𝓞 k)} {𝔓 𝔔 : Ideal (𝓞 Qb)} [𝔓.IsPrime] [𝔔.IsPrime] (h : 𝔓.LiesOver I) (h' : 𝔔.LiesOver I) :
    ∃ γ : Gal k, ∀ x, x ∈ 𝔓 ↔ (γ : GQ) • x ∈ 𝔔 := by
  have : IsAlgClosure k Qb := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  obtain ⟨γ, rfl⟩ := FontaineMazurTheory.DeRham.Purity.exists_smul_eq_of_liesOver (K := k) h h'
  exact ⟨⟨γ.restrictScalars ℚ, mem_gal.2 γ.commutes⟩, fun x => (Ideal.smul_mem_pointwise_smul_iff (a := γ)).symm⟩

theorem power_sums {D : Datum} (B : Base D) (cA : Compatibility D) {A : Isob k} (u : AutomorphicTensorProduct.Unit A) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∀ 𝔔 : Ideal (𝓞 Qb), 𝔔.IsMaximal → 𝔔.LiesOver v.asIdeal → ∀ g ∈ Gal k,
      (∀ x : 𝓞 Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔔) → ∀ m : ℕ, g⁻¹ ^ m ∈ WW k 𝔔 ∧ finiteParameterCharacter A 𝔔 (g⁻¹ ^ m) 1 = ((satI A v).map (· ^ m)).sum := by
  obtain ⟨ρ, a⟩ := (B.lawsA k).par A u
  filter_upwards [a.2.2] with v un 𝔔 max lies g mem frob m
  obtain ⟨p, x, rfl⟩ := B.weil.onto 𝔔 max
  have w : D.Weil (inc k) v p x (g⁻¹ ^ m) (-m) := by
    refine ⟨fun b => by rw [lies.over]; exact Iff.rfl, mem_gal.1 (pow_mem (inv_mem mem) m), 0, m, by simp, fun y => ?_⟩
    have e := System.pow_smul_sub_mem frob m (g⁻¹ ^ m • y)
    rw [← mul_smul, inv_pow, mul_inv_cancel, one_smul, ← inv_pow] at e
    rw [pow_zero, pow_one, ← neg_sub]
    exact neg_mem e
  have hm := ((((B.bridge k).2 D).2 p x max _ _ _).1 w).2.1
  exact ⟨hm, ((cA k A _ ρ a).fin p x 1 _ hm).symm.trans (un p x _ m 1 w)⟩

variable [Algebra k K]

theorem orbits (i : RamanujanSelberg.Inc k K) : ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∀ 𝔔 : Ideal (𝓞 Qb), 𝔔.IsMaximal → 𝔔.LiesOver v.asIdeal → ∀ g : Gal k,
    (∀ x : 𝓞 Qb, (g : GQ) • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔔) → ∃ W : Emb k K → HeightOneSpectrum (𝓞 K),
      (∀ w, w.under (𝓞 k) = v ↔ ∃ t, W t = w) ∧ ∀ t, ((t.out : GQ)⁻¹ • 𝔔).LiesOver (W t).asIdeal ∧
        Nat.card {y // W y = W t} = (W t).asIdeal.inertiaDeg (𝓞 k) ∧
        ∀ m : ℕ, (t.out : GQ)⁻¹ * (g : GQ)⁻¹ ^ m * t.out ∈ Gal K ↔ (W t).asIdeal.inertiaDeg (𝓞 k) ∣ m := by
  have : Finite (Emb k K) := Ind.finite_emb
  have base (a : 𝓞 k) : algebraMap (𝓞 K) (𝓞 Qb) (algebraMap (𝓞 k) (𝓞 K) a) = algebraMap (𝓞 k) (𝓞 Qb) a := RingOfIntegers.ext (i a)
  let Ψ (γ : GQ) : 𝓞 Qb →+* 𝓞 Qb := MulSemiringAction.toRingHom _ _ γ
  let ψ (x : Emb k K) : 𝓞 K →+* 𝓞 Qb := (Ψ x.out).comp (algebraMap _ _)
  have val (γ : Gal k) (a : 𝓞 K) : ψ γ a = (γ : GQ) • algebraMap (𝓞 K) (𝓞 Qb) a := by
    obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul ((Gal K).subgroupOf (Gal k)) γ
    refine (congrArg (fun z : Gal k => (z : GQ) • algebraMap (𝓞 K) (𝓞 Qb) a) e).trans ?_
    rw [Subgroup.coe_mul, mul_smul, mem_gal'.1 (Subgroup.mem_subgroupOf.1 s.2)]
  have hψ (x) (a : 𝓞 k) : ψ x (algebraMap (𝓞 k) (𝓞 K) a) = algebraMap (𝓞 k) _ a :=
    (congrArg ((x.out : GQ) • ·) (base a)).trans (mem_gal'.1 x.out.2 a)
  have sep : ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∀ x y, ∀ 𝔔 : Ideal (𝓞 Qb), 𝔔.LiesOver v.asIdeal →
      (∀ a, ψ x a - ψ y a ∈ 𝔔) → x = y := by
    refine eventually_all.2 fun x => eventually_all.2 fun y => ?_
    by_cases c : ∀ a, ψ x a = ψ y a
    · refine .of_forall fun _ _ _ _ => ?_
      rw [← x.out_eq, ← y.out_eq]
      refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (mem_gal'.2 fun a => ?_))
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_eq_iff]
      exact (c a).symm
    · obtain ⟨a, c⟩ := not_forall.1 c
      exact (eventually_notMem (sub_ne_zero.2 c)).mono fun v hv 𝔔 lies all => absurd (all a) (hv 𝔔 lies)
  filter_upwards [sep] with v sep 𝔔 max lies g frob
  have maxP (γ) : (𝔔.comap (Ψ γ)).IsMaximal := Ideal.comap_isMaximal_of_surjective _ (MulAction.surjective γ)
  let W (x : Emb k K) : HeightOneSpectrum (𝓞 K) :=
    ⟨𝔔.comap (ψ x), inferInstance, Ring.ne_bot_of_isMaximal_of_not_isField
      (Ideal.IsMaximal.under (𝓞 K) (𝔔.comap (Ψ x.out))) (RingOfIntegers.not_isField K)⟩
  have lo (x) : (W x).asIdeal.LiesOver v.asIdeal := ⟨lies.over.trans (Ideal.ext fun a => by
    rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, hψ])⟩
  have orbit (x) : Nat.card {y // 𝔔.comap (ψ y) = (W x).asIdeal} = (W x).asIdeal.inertiaDeg (𝓞 k) ∧
      ∀ m, (g • ·)^[m] x = x ↔ (W x).asIdeal.inertiaDeg (𝓞 k) ∣ m := by
    have := v.isMaximal
    have := (W x).isMaximal
    have := Ideal.finiteQuotientOfFreeOfNeBot _ (W x).ne_bot
    refine System.Artin.orbit_ideal _ _ v.asIdeal _ 𝔔 (lo x).over.le lies.over.le ψ hψ (fun x y => sep x y 𝔔 lies) _
      (Ideal.absNorm_pow_inertiaDeg v.asIdeal (W x).asIdeal).symm (fun y a => ?_) x rfl
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    have e := val (g * y) a
    rw [Subgroup.coe_mul, mul_smul, ← val] at e
    exact (congrArg (· - _ ∈ 𝔔) e).mpr (frob _)
  refine ⟨W, fun w => ⟨fun hw => ?_, ?_⟩, fun t => ⟨⟨Ideal.ext fun a => ?_⟩, ?_, fun m => ?_⟩⟩
  · have := w.isMaximal
    obtain ⟨𝔓, max', lies'⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Qb) w.asIdeal
    have l : 𝔓.LiesOver v.asIdeal := ⟨Ideal.ext fun a => by
      rw [← hw, Ideal.mem_comap (K := 𝔓), ← base, ← Ideal.mem_comap (K := 𝔓)]
      exact (congrArg (algebraMap (𝓞 k) (𝓞 K) a ∈ ·) lies'.over).to_iff⟩
    obtain ⟨γ, e⟩ := transitive l lies
    refine ⟨γ, HeightOneSpectrum.ext (Ideal.ext fun a => ?_)⟩
    rw [lies'.over, Ideal.mem_comap, Ideal.mem_comap, val, e]
  · rintro ⟨t, rfl⟩
    exact HeightOneSpectrum.ext (lo t).over.symm
  · exact (Ideal.mem_inv_pointwise_smul_iff (a := (t.out : GQ)) (S := 𝔔) (x := algebraMap (𝓞 K) (𝓞 Qb) a)).symm
  · rw [← (orbit t).1]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun y => HeightOneSpectrum.ext_iff)
  · have q (s : Gal k) : s • t = t ↔ (t.out : GQ)⁻¹ * (s : GQ)⁻¹ * t.out ∈ Gal K := by
      have e : ((s * t.out : Gal k) : Emb k K) = s • t := MulAction.Quotient.mk_smul_out _ s t
      have e' : ((t.out : Gal k) : Emb k K) = t := t.out_eq
      have c : ((s * t.out : Gal k) : Emb k K) = (t.out : Gal k) ↔ ((s : GQ) * t.out)⁻¹ * t.out ∈ Gal K := QuotientGroup.eq
      rw [← _root_.mul_inv_rev]
      exact ⟨fun a => c.1 (e.trans (a.trans e'.symm)), fun a => e.symm.trans ((c.2 a).trans e')⟩
    rw [← (orbit t).2, smul_iterate_apply, inv_pow]
    exact (q (g ^ m)).symm

theorem roots {D : Datum} (b : Base D) (cA : Compatibility D) (i : RamanujanSelberg.Inc k K) {B : Isob K} {A : Isob k} (uB : AutomorphicTensorProduct.Unit B) (uA : AutomorphicTensorProduct.Unit A)
    (h : ∀ (𝔓 : Ideal (𝓞 Qb)) c, ∀ σ ∈ WW k 𝔓, finiteParameterCharacter A 𝔓 σ c = ∑ᶠ t : Emb k K, finiteParameterCharacter B ((t.out : GQ)⁻¹ • 𝔓) ((t.out : GQ)⁻¹ * σ * t.out) c) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite,
      satI A v = ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 K) | w.under (𝓞 k) = v}, (satI B w).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 k))) := by
  have : Finite (Emb k K) := Ind.finite_emb
  let _ := Fintype.ofFinite (Emb k K)
  filter_upwards [exists_frobenius, orbits i, power_sums b cA uA, ReciprocityAllWeights.Euler.eventually_above (F := k) (power_sums b cA uB)]
    with v ⟨g, 𝔔, max, lies, frob⟩ o pA pB
  obtain ⟨W, onto, o⟩ := o 𝔔 max lies g frob
  have each (m : ℕ) (t : Emb k K) : finiteParameterCharacter B ((t.out : GQ)⁻¹ • 𝔔) ((t.out : GQ)⁻¹ * (g : GQ)⁻¹ ^ m * t.out) 1 =
      if (W t).asIdeal.inertiaDeg (𝓞 k) ∣ m then ((satI B (W t)).map (· ^ (m / (W t).asIdeal.inertiaDeg (𝓞 k)))).sum else 0 := by
    have max' := Ind.max_smul b.weil (t.out : GQ)⁻¹ max
    have un := (onto _).2 ⟨t, rfl⟩
    split_ifs with d
    · have := (W t).isPrime
      have : (W t).asIdeal.LiesOver v.asIdeal := ⟨by rw [← un]; rfl⟩
      have e := ((pB _ un).2 _ max' (o t).1 _ (inv_mem (((o t).2.2 _).2 dvd_rfl)) (fun y => by
        have a : (t.out : GQ) * ((t.out : GQ)⁻¹ * (g : GQ)⁻¹ ^ (W t).asIdeal.inertiaDeg (𝓞 k) * t.out)⁻¹ =
            (g : GQ) ^ (W t).asIdeal.inertiaDeg (𝓞 k) * t.out := by group
        rw [Ideal.mem_inv_pointwise_smul_iff, smul_sub, smul_pow', ← mul_smul, a, mul_smul,
          ← Ideal.absNorm_pow_inertiaDeg v.asIdeal (W t).asIdeal]
        exact System.pow_smul_sub_mem frob _ _) (m / (W t).asIdeal.inertiaDeg (𝓞 k))).2
      have c := conj_pow (a := (t.out : GQ)⁻¹) (b := (g : GQ)⁻¹ ^ (W t).asIdeal.inertiaDeg (𝓞 k)) (i := m / (W t).asIdeal.inertiaDeg (𝓞 k))
      rw [inv_inv, ← pow_mul, Nat.mul_div_cancel' d] at c
      rw [← c, ← e, inv_inv]
    · exact Tr.finiteParameterCharacter_eq_zero_of_notMem _ (fun c => d (((o t).2.2 _).1 ((Ind.mem_sub le_rfl max' _).1 c).2)) _
  have set : {w : HeightOneSpectrum (𝓞 K) | w.under (𝓞 k) = v} = (Finset.univ.image W : Finset _) := Set.ext fun w => by
    simpa using onto w
  show _ = ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 K) | w.under (𝓞 k) = v}, (satI B w).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 k)))
  rw [set, finsum_mem_coe_finset]
  refine FontaineMazurTheory.Automorphy.Poles.multiset_eq_of_sums fun m => ?_
  obtain ⟨mem, e⟩ := pA 𝔔 max lies g g.2 frob m
  rw [← e, h _ _ _ mem, finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun x _ => each m x,
    ← Finset.sum_fiberwise_of_maps_to' (g := W) (fun x hx => Finset.mem_image_of_mem W hx)
      fun w => if w.asIdeal.inertiaDeg (𝓞 k) ∣ m then ((satI B w).map (· ^ (m / w.asIdeal.inertiaDeg (𝓞 k)))).sum else 0]
  refine Eq.trans (Finset.sum_congr rfl fun w hw => ?_)
    (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun a : ℂ => a ^ m)) _ _).symm
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hw
  have : Nonempty {y // W y = W x} := ⟨⟨x, rfl⟩⟩
  refine Eq.trans ?_ (System.Artin.sum_bind (Nat.card_pos.trans_eq (o x).2.1) _ m).symm
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 2
  rw [← (o x).2.1]
  exact (Nat.subtype_card _ fun y => by rw [Finset.mem_filter_univ]).symm

end Induced

theorem s_induction : St_induction := by
  intro E k _ K _ _ i Q B A sB sA
  obtain ⟨D, h, -⟩ := Collection.Top.langlandsGroup.2.1
  have r := localGlobal.2 D h
  obtain ⟨A', u, c⟩ := r.2.2.induction k K (fun x m => (i ⟨x, m⟩ ▸ (algebraMap k K ⟨x, m⟩).2 : ((⟨x, m⟩ : k) : Qb) ∈ K)) B sB.1
  obtain rfl : A = A' := by
    refine compatibilityPrerequisites_holds.inn.smo k A A' sA.1 u ?_
    filter_upwards [Induced.roots (Pairs.base h) r.1 i sB.1 u c.1, sA.2, ReciprocityAllWeights.Euler.eventually_above (F := k)
      (sB.2.and (Hodge.eventually_members Q fun π => ((E K).foundations.invariants π).unramified))] with v e a b
    refine a.trans (((((E k).extension.1 K).of_induce Q v fun w hw => ⟨(b w hw).1, Multiset.sum_eq_zero fun n hn => ?_⟩).2.trans ?_).trans e.symm)
    · obtain ⟨π, m, rfl⟩ := Multiset.mem_map.1 hn
      exact ((b w hw).2.2 π m).1
    · exact finsum_mem_congr rfl fun w hw => by rw [(b w hw).2.1]
  exact c

end MainClauses.ArithmeticGeometry.Dict
