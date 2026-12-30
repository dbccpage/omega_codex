import Gln.Results.Clauses.AutomorphicForms.Transfer.Existence
import Gln.Results.Clauses.AutomorphicForms.Transfer.FinitePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.PrincipalSeriesQuadraticStep
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Transfer
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (CF Isob dualI twI cf)
open BaseChangeAndInduction (pE ipI cjI twistOrbitSum ov)

variable {k K : Fld} [NumberField k] [NumberField K] {h : k ≤ K} {A : Isob k} {B : Isob K}

theorem Z_sum {ι : Type} (S : Finset ι) (X : ι → Isob k) (v t g) : WeilDeligneTheory.Z (ptV k v) (finiteParameter (ptV k v) (∑ i ∈ S, X i)) t g = ∑ i ∈ S, WeilDeligneTheory.Z (ptV k v) (finiteParameter (ptV k v) (X i)) t g := by
  refine (Z_bind _ _ _ _ _).trans (.trans ?_ (Finset.sum_congr rfl fun i _ => (Z_bind _ _ _ _ _).symm))
  exact (congrArg Multiset.sum (multiset_map_finset_sum₃ S X _)).trans (map_sum (Multiset.sumAddMonoidHom) _ S)

theorem Z_cjI (σ : K ≃+* K) {a : GQ} (ha : ∀ x, (σ x : Qb) = a x) (w t) {g} (hg : g ∈ (ptV K w).W) :
    WeilDeligneTheory.Z (ptV K w) (finiteParameter (ptV K w) (cjI σ B)) t g = CM.TransportedLocalInvariant (fun w => finiteParameter (ptV K w) B) t (a • (ptV K w).P) (a * g * a⁻¹) := by
  have m := WeilDeligneTheory.max_smul a (ptV K w).max
  have c : a⁻¹ * (a * g * a⁻¹) * a = g := by group
  refine (Z_bind _ _ _ _ _).trans (.trans ?_ ((Finite.Tg_recF_eq_Z B t m _).trans (Z_bind _ _ _ _ _)).symm)
  refine congrArg Multiset.sum ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun π _ => ?_))
  have p := (LocalCoefficients.Det.parOps compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ _ (ptV K w) (π.f.cj σ)).2.2.2.2.2.2 (ptk K _ m) a σ π.f rfl ha (BaseChangeAndInduction.CuspFormLocalComponents₂.isConj_galoisConj π.f σ)
  have z := GaloisRepresentationBasics.Z_tr (x := ptV K w) (y := ptk K _ m) rfl (GaloisRepresentationBasics.Tr.of σ ha) ((π.f.cj σ).par (ptV K w)) t (g := a * g * a⁻¹)
    ((GaloisRepresentationBasics.trW (x := ptV K w) (y := ptk K _ m) rfl (GaloisRepresentationBasics.Tr.of σ ha)).2 (c.symm ▸ hg))
  rw [c, ← p] at z
  exact z.symm

omit [NumberField k] in
theorem mem_gal {g : GQ} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x := IntermediateField.mem_fixingSubgroup_iff k g

omit [NumberField k] [NumberField K] in
theorem tr_of (N : GalOver k K) {g : GQ} (hg : g ∈ Gal k) : GaloisRepresentationBasics.Tr g K K := fun x =>
  ⟨N.2 g hg x, fun m => by simpa [mul_assoc] using N.2 _ (inv_mem hg) _ m⟩

theorem count_one {ι : Type} (S : Finset ι) (f : ι → CF k) {π : CF k} {i : ι} (m : i ∈ S) (e : f i = π) :
    (∑ j ∈ S, ({f j} : Isob k)).count π = 1 ↔ ∀ j ∈ S, f j = π → j = i := by
  simp only [Multiset.count_sum', Multiset.count_singleton, ← Finset.card_filter, Finset.card_eq_one]
  refine ⟨fun ⟨a, u⟩ j mj ej => ?_, fun u => ⟨i, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨m, e.symm⟩, fun j mj =>
    u j (Finset.mem_filter.1 mj).1 (Finset.mem_filter.1 mj).2.symm⟩⟩⟩
  exact (Finset.mem_singleton.1 (u ▸ Finset.mem_filter.2 ⟨mj, ej.symm⟩)).trans (Finset.mem_singleton.1 (u ▸ Finset.mem_filter.2 ⟨m, e.symm⟩)).symm

theorem galois (bc : BaseChange) (cu : CuspidalityCriterion) : Galois := fun k K _ _ h => by
  refine ⟨fun π σ => BaseChangeAndInduction.CuspFormLocalComponents₂.isConj_galoisConj π.f σ, fun A A' a σ m => ?_, fun N B B' u b => ?_⟩
  · have := ((compatibilityPrerequisites_holds.inn.wops k K h A A A' A').2 (((bc k K h A).2 A').1.1 a)).2.2.2.2.1 1 σ.toRingEquiv (Finset.mem_filter.1 m).2
    rw [AutomorphicTensorProduct.galoisConj_one] at this
    exact (bc k K h A).1.unique (((bc k K h A).2 _).1.2 this) a
  have main : IsBaseChange h B' (∑ σ ∈ aut h, cjI σ.toRingEquiv B) := by
    have lift (σ : K ≃ₐ[ℚ] K) : ∃ a : GQ, ∀ x, (σ x : Qb) = a x := ⟨σ.liftNormal Qb, fun x => (σ.liftNormal_commutes Qb x).symm⟩
    choose a ha using lift
    have R : Reps (Gal k) (Gal K) fun σ : aut h => (a σ)⁻¹ := by
      refine ⟨fun σ => inv_mem (mem_gal.2 fun x m => (ha σ (incl h ⟨x, m⟩)).symm.trans (congrArg Subtype.val ((Finset.mem_filter.1 σ.2).2 ⟨x, m⟩))), fun g hg => ?_, fun σ τ e => ?_⟩
      · refine ⟨⟨AlgEquiv.ofRingEquiv (f := (tr_of N (inv_mem hg)).e) fun q => by simp, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x =>
          Subtype.ext (mem_gal.1 (inv_mem hg) x x.2)⟩⟩, mem_gal.2 fun x m => ?_⟩
        rw [inv_inv]
        exact (ha _ ⟨g x, (tr_of N hg).mem m⟩).symm.trans (g.symm_apply_apply x)
      · refine Subtype.ext (AlgEquiv.ext fun x => Subtype.ext ?_)
        have := mem_gal.1 e _ (τ.1 x).2
        rw [inv_inv, AlgEquiv.mul_apply] at this
        rw [← this, ha, ha]
        exact congrArg _ ((a τ).symm_apply_apply _).symm
    refine ((bc k K h B').2 _).1.2 ((s_fin k K h B' _).2.2.1 fun v w o => GaloisRepresentationBasics.Z_ext fun t g hg => ?_)
    have O := CM.liesOver_point_of_placeLiesOver o
    refine .trans ?_ ((Z_res weil O _ t g).trans (restrictConjCharacter_of_mem hg)).symm
    rw [Z_sum, b.fin, CM.Z_indFin h _ t v (R.mul_left (inv_mem O.mem)), ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun σ _ => (Z_cjI _ (ha σ) w t hg).trans (congrArg₂ _ ?_ (by group))
    rw [O.eq, _root_.mul_inv_rev, inv_inv, inv_inv, mul_smul]
  refine ⟨main, ((cu k K h).2 B _ B' u b main).trans ?_⟩
  have c (π : CF K) := count_one (aut h) (fun σ => cf (π.f.cj σ.toRingEquiv) π.2) (π := π) (i := 1) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => rfl⟩)
    (Multiset.singleton_inj.1 (AutomorphicTensorProduct.galoisConj_one {π}))
  refine ⟨?_, fun ⟨e, j⟩ => ?_⟩
  · rintro ⟨π, rfl, e⟩
    exact ⟨rfl, fun σ m j => (c π).1 e σ m (Multiset.singleton_inj.1 j)⟩
  · obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 e
    exact ⟨π, rfl, (c π).2 fun σ m i => j σ m (congrArg singleton i)⟩

theorem Z_tw {χ : Gal k →* ℂˣ} {η : Hecke k} (c : Continuous χ) (a : IsArt χ η) (j : ℕ) (v t) (g : Gal k) (hg : (g : GQ) ∈ (ptV k v).W) :
    WeilDeligneTheory.Z (ptV k v) (finiteParameter (ptV k v) (twI (η.pow j) A)) t g = WeilDeligneTheory.Z (ptV k v) (finiteParameter (ptV k v) A) t g * (χ g : ℂ) ^ j := by
  refine (Z_bind _ _ _ _ _).trans (.trans ?_ (congrArg (· * _) (Z_bind _ _ _ _ _)).symm)
  rw [← Multiset.sum_map_mul_right]
  refine congrArg Multiset.sum ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun π _ => ?_))
  have p := (LocalCoefficients.Det.parOps compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ _ (ptV k v) π.f).2.1 (η.pow j)
  refine (congrArg (WeilDeligneTheory.Z (ptV k v) · t g) p).trans ((z_tenP weil _ _ _ t g).trans (congrArg (_ * ·) ?_))
  refine (Z_parQ LocalCoefficients.wlf (ptV k v) (BaseChangeAndInduction.CuspFormLocalComponents₂.continuous_localChar (η.pow j) v) t ⟨g, hg⟩).trans ?_
  have e := ((WeilDeligneTheory.localFacts_localShape_weilDeligne _root_.ClassFieldsTheory.reciprocity_main_statements).2.2.2.2.2.2.1.spec k ℂˣ χ c).2.2.2 v _ (ptV k v).max (ptV k v).ov ⟨g, hg⟩ g _ rfl (isConcentratedAt_localIdeleInclusion v _)
  rw [← e, ← a, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
  exact congrArg Units.val ((η.pow j).loc_apply v _)

theorem Tg_recF_restrict_eq (a : IsBaseChange h A B) (t) {Q : Ideal (𝓞 Qb)} (hQ : Q.IsMaximal) {g} (hg : g ∈ Gal K) :
    CM.TransportedLocalInvariant (fun w => finiteParameter (ptV K w) B) t Q g = CM.TransportedLocalInvariant (fun v => finiteParameter (ptV k v) A) t Q g := by
  obtain ⟨w, u, hu, rfl⟩ := CM.exists_pt K hQ
  have o : PlaceLiesOver₆ h (AutomorphicTensorProduct.und h w) w := (BaseChangeAndInduction.placeUnder_eq_iff_comap₂.1 rfl).symm
  have O := CM.liesOver_point_of_placeLiesOver o
  rw [CM.Tg_eq_Z_conj _ t hu rfl, CM.Tg_eq_Z_conj _ t (mul_mem (CharactersWithLocalConditions.Gal_anti h hu) O.mem) ((congrArg (u • ·) O.eq).trans (mul_smul ..).symm), a.fin _ w o]
  refine (Z_res weil O _ t _).trans ?_
  have e : ∀ s : GQ, (u * s)⁻¹ * g * (u * s) = s⁻¹ * (u⁻¹ * g * u) * s := fun s => by group
  rw [e]
  by_cases m : u⁻¹ * g * u ∈ (ptV K w).W
  · exact restrictConjCharacter_of_mem m
  · refine (restrictConjCharacter_of_not_mem m).trans (Z_not _ _ _ fun j => m ?_).symm
    rw [O.eqW weil]
    exact ⟨(O.memW weil).2 j, (Gal K).mul_mem ((Gal K).mul_mem ((Gal K).inv_mem hu) hg) hu⟩

omit [NumberField k] in
theorem ne_zero {d : ℕ} {ξ : Gal k →* Multiplicative (ZMod d)} (hξ : ∀ g, ξ g = 1 ↔ (g : GQ) ∈ Gal K) {s} (e : ξ s = Multiplicative.ofAdd 1) : d ≠ 0 := by
  rintro rfl
  have := gal_fi (N := K) inferInstance
  obtain ⟨n, n0, -, m⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := Gal K) Subgroup.FiniteIndex.index_ne_zero (s : GQ)
  have := (hξ (s ^ n)).2 m
  rw [map_pow, e, ← ofAdd_nsmul, ofAdd_eq_one, nsmul_one] at this
  exact n0.ne' (Int.natCast_eq_zero.1 this)

theorem cyclic (bc : BaseChange) (ai : Induction) (cu : CuspidalityCriterion) : Cyclic := fun k K _ _ d s σ η C => by
  obtain ⟨ξ, hξ, hs⟩ := C.hom
  obtain ⟨χ, hχ, art⟩ := C.eta
  have : NeZero d := ⟨ne_zero hξ hs⟩
  have c : Continuous χ := cont_fin (N := K) inferInstance fun g => (hχ g).2
  have cj (g r : Gal k) : χ (r⁻¹ * g * r) = χ g := by rw [map_mul, map_mul, mul_right_comm, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have cK (g r : Gal k) : (r : GQ)⁻¹ * g * r ∈ Gal K ↔ χ g = 1 := by rw [← cj g r]; exact (hχ (r⁻¹ * g * r)).symm
  have pw (z : ZMod d) : ξ (⟨s, C.mem⟩ ^ z.val) = Multiplicative.ofAdd z := by rw [map_pow, hs, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
  have R : Reps (Gal k) (Gal K) fun z : ZMod d => ((⟨s, C.mem⟩ ^ z.val : Gal k) : GQ) := by
    refine ⟨fun z => Subtype.property _, fun g hg => ⟨(ξ ⟨g, hg⟩).toAdd, (hξ (_⁻¹ * ⟨g, hg⟩)).1 ?_⟩, fun z z' e => ?_⟩
    · rw [map_mul, map_inv, pw, ofAdd_toAdd, inv_mul_cancel]
    · have := (hξ (_⁻¹ * _)).2 e
      rwa [map_mul, map_inv, pw, pw, inv_mul_eq_one] at this
  have main (A : Isob k) (A' : Isob K) (a : IsBaseChange C.le A A') : IsInduction C.le A' (twistOrbitSum η d A) := by
    refine ((ai k K _ A').2 _).1.2 ((s_fin k K _ _ A').2.2.2.1 fun v => GaloisRepresentationBasics.Z_ext fun t g hg => ?_)
    lift g to Gal k using ((weil.le _).2 hg).2
    rw [twistOrbitSum, Z_sum, CM.Z_indFin C.le _ t v R, Finset.sum_congr rfl fun j _ => Z_tw c art j v t g hg, ← Finset.mul_sum]
    by_cases m : χ g = 1
    · rw [Finset.sum_congr rfl fun z _ => (Tg_recF_restrict_eq a t (WeilDeligneTheory.max_smul _ (ptV k v).max) ((cK g _).2 m)).trans
        ((CM.transportedLocalInvariant_conj _ t (ptV k v).max (R.mem z) g).trans (CM.Z_eq_Tg_at_base_prime (fun v => finiteParameter (ptV k v) A) t v g).symm), m]
      simp [mul_comm]
    · refine .trans ?_ (Finset.sum_eq_zero fun (z : ZMod d) _ => CM.Tg_eq_zero_of_not_mem_gal _ t (WeilDeligneTheory.max_smul _ (ptV k v).max) fun j => m ((cK g _).1 j)).symm
      have e : χ g ^ d = 1 := (map_pow χ g d).symm.trans ((hχ _).2 ((hξ _).1 (by rw [map_pow, ← ofAdd_toAdd (ξ g), ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero])))
      have := geom_sum_mul (χ g : ℂ) d
      rw [← Units.val_pow_eq_pow_val, e, Units.val_one, sub_self] at this
      rw [(mul_eq_zero.1 this).resolve_right fun j => m (Units.ext (sub_eq_zero.1 j)), mul_zero]
  have zero (π : CF k) : cf (π.f.tw (η.pow (0 : ℕ))) π.2 = π := by
    refine Multiset.singleton_inj.1 (AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k (twI (η.pow (0 : ℕ)) {π}) {π} ?_)
    filter_upwards [Finite.unr_ae (twI (η.pow (0 : ℕ)) {π}), Finite.unr_ae {π}] with v x y
    rw [← x.2, ← y.2]
    refine congrArg _ (GaloisRepresentationBasics.Z_ext fun t g hg => ?_)
    exact (Z_tw c art 0 v t ⟨g, ((weil.le _).2 hg).2⟩ hg).trans (by rw [pow_zero, mul_one])
  have m0 : 0 ∈ Finset.range d := Finset.mem_range.2 (NeZero.pos d)
  have n (π : CF k) := count_one (Finset.range d) (fun j : ℕ => cf (π.f.tw (η.pow j)) π.2) m0 (zero π)
  intro A A' u a
  refine ⟨main A A' a, ((cu k K _).1 A _ A' u a (main A A' a)).trans ⟨?_, fun ⟨e, j⟩ => ?_⟩, fun X _ e e' => ⟨fun x => ?_, ?_⟩⟩
  · rintro ⟨π, rfl, e⟩
    exact ⟨rfl, fun j m i => (n π).1 e j (Finset.mem_range.2 m) (Multiset.singleton_inj.1 i)⟩
  · obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 e
    exact ⟨π, rfl, (n π).2 fun i m y => j i (Finset.mem_range.1 m) (congrArg singleton y)⟩
  · obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 e
    obtain ⟨τ, rfl⟩ := Multiset.card_eq_one.1 e'
    have m : τ ∈ twistOrbitSum η d {τ} := Multiset.mem_sum.2 ⟨0, m0, Multiset.mem_singleton.2 (zero τ).symm⟩
    rw [(ai k K _ A').1.unique (main _ _ x) (main _ _ a)] at m
    obtain ⟨j, m, y⟩ := Multiset.mem_sum.1 m
    exact ⟨j, Finset.mem_range.1 m, congrArg singleton (Multiset.mem_singleton.1 y)⟩
  · rintro ⟨j, -, rfl⟩
    refine ((bc k K _ _).2 _).1.2 ((s_fin k K _ _ A').2.2.1 fun v w o => (a.fin v w o).trans (GaloisRepresentationBasics.Z_ext fun t g hg => ?_))
    have O := CM.liesOver_point_of_placeLiesOver o
    have gK : g ∈ Gal K := ((weil.le _).2 hg).2
    refine ((Z_res weil O _ t g).trans (restrictConjCharacter_of_mem hg)).trans (.trans ?_ ((Z_res weil O _ t g).trans (restrictConjCharacter_of_mem hg)).symm)
    have mW := (O.memW weil).1 (O.leW weil hg)
    have sm : mv (ptV k v) (ptV K w) ∈ Gal k := O.mem
    generalize mv (ptV k v) (ptV K w) = r at mW sm
    lift r to Gal k using sm
    lift g to Gal k using CharactersWithLocalConditions.Gal_anti C.le gK
    have z := Z_tw (A := A) c art j v t (r⁻¹ * g * r) mW
    rw [cj, (hχ g).2 gK, Units.val_one, one_pow, mul_one] at z
    exact z.symm

theorem existence (Q : PolesOfProducts) : Existence := fun k K _ _ h => by
  refine ⟨fun A A' u u' => (Q k A A' u u').1.imp fun _ y => y.2, fun d ξ onto hξ => ?_⟩
  obtain ⟨s, hs⟩ := onto (Multiplicative.ofAdd 1)
  have : NeZero d := ⟨ne_zero hξ hs⟩
  have N : GalOver k K := ⟨h, fun g hg x hx => by
    lift g to Gal k using hg
    lift x to Gal k using CharactersWithLocalConditions.Gal_anti h hx
    refine (hξ (g * x * g⁻¹)).1 ?_
    rw [map_mul, map_mul, (hξ x).2 hx, mul_one, map_inv, mul_inv_cancel]⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Multiplicative (ZMod d) →* ℂˣ, Function.Injective ψ :=
    ⟨(ZMod.stdAddChar (N := d)).toMonoidHom.toHomUnits, fun a b e => ZMod.injective_stdAddChar (N := d) (congrArg Units.val e)⟩
  have hχ (g) : ψ.comp ξ g = 1 ↔ (g : GQ) ∈ Gal K := (map_eq_one_iff ψ hψ).trans (hξ g)
  obtain ⟨η, a⟩ := exists_artin_heckeCharacter _root_.ClassFieldsTheory.classFieldTheory_of_reciprocity (cont_fin (N := K) inferInstance fun g => (hχ g).2)
  exact ⟨s, (tr_of N s.2).e, η, h, s.2, fun _ => rfl, ⟨ξ, hξ, hs⟩, _, hχ, a⟩

end MainClauses.ArithmeticGeometry.Transfer
