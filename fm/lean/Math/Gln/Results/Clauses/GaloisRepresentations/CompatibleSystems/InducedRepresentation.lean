import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.InductionStatement
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.CliffordRestriction

set_option autoImplicit false

open NumberField Matrix Filter Topology
open scoped Pointwise

namespace MainClauses.ArithmeticGeometry.System

namespace Induce

section Linear

variable {H G E : Type} [Group H] [Group G] [Field E] {r n : ℕ} {res : H →* G} {ρ : H →* GL (Fin r) E} {τ : G →* GL (Fin n) E}

variable (res ρ) in
noncomputable def ext (u : G) : Matrix (Fin r) (Fin r) E := Matrix.of fun a b => Function.extend res (fun s => (ρ s).val a b) 0 u

theorem ext_res (inj : Function.Injective res) (s : H) : ext res ρ (res s) = (ρ s).val :=
  Matrix.ext fun a b => inj.extend_apply (fun s => (ρ s).val a b) 0 s

theorem ext_of_notMem {u : G} (h : u ∉ res.range) : ext res ρ u = 0 :=
  Matrix.ext fun a b => Function.extend_apply' (fun s => (ρ s).val a b) (0 : G → E) u h

theorem ext_mul (inj : Function.Injective res) (u : G) (s : H) : ext res ρ (u * res s) = ext res ρ u * (ρ s).val := by
  by_cases h : u ∈ res.range
  · obtain ⟨t, rfl⟩ := h
    rw [← map_mul, ext_res inj, ext_res inj, map_mul, Units.val_mul]
  · rw [ext_of_notMem h, ext_of_notMem fun k => h ((mul_mem_cancel_right (⟨s, rfl⟩ : res s ∈ res.range)).1 k), Matrix.zero_mul]

theorem exists_induced (inj : Function.Injective res) [res.range.FiniteIndex] : ∃ (n : ℕ) (τ : G →* GL (Fin n) E), IsInduced res ρ τ := by
  classical
  have := Fintype.ofFinite (G ⧸ res.range)
  let M : G →* Matrix ((G ⧸ res.range) × Fin r) ((G ⧸ res.range) × Fin r) E :=
    { toFun g := Matrix.of fun p q => ext res ρ (p.1.out⁻¹ * g * q.1.out) p.2 q.2
      map_one' := by
        ext ⟨x, a⟩ ⟨y, b⟩
        rw [of_apply, mul_one]
        by_cases k : x = y
        · subst k
          rw [inv_mul_cancel, ← map_one res, ext_res inj, map_one, Units.val_one]
          simp [one_apply]
        · rw [ext_of_notMem fun m => k (by simpa using QuotientGroup.eq.2 m), Matrix.zero_apply, one_apply_ne fun m => k (congrArg Prod.fst m)]
      map_mul' g h := by
        ext ⟨x, a⟩ ⟨y, b⟩
        rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ((h * y.out : G) : G ⧸ res.range)]
        · obtain ⟨s, hs⟩ := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((h * y.out : G) : G ⧸ res.range))
          simp only [of_apply]
          rw [← mul_apply, mul_assoc _ h, ← hs, ext_res inj, ← ext_mul inj, hs]
          congr 1
          group
        · intro z _ k
          simp only [of_apply]
          rw [ext_of_notMem (u := z.out⁻¹ * h * y.out) fun m => k ((QuotientGroup.out_eq' z).symm.trans (QuotientGroup.eq.2 (mul_assoc _ h _ ▸ m)))]
          simp
        · simp }
  let e := Fintype.equivFin ((G ⧸ res.range) × Fin r)
  refine ⟨_, ((reindexAlgEquiv E E e).toMulEquiv.toMonoidHom.comp M).toHomUnits, e, fun g x y a b => ?_⟩
  change M g (e.symm (e (x, a))) (e.symm (e (y, b))) = _
  rw [e.symm_apply_apply, e.symm_apply_apply]
  rfl

theorem eq_one (inj : Function.Injective res) (h : IsInduced res ρ τ) {g : G} (hg : ∀ u : G, ∃ s, res s = u⁻¹ * g * u ∧ ρ s = 1) : τ g = 1 := by
  obtain ⟨e, he⟩ := h
  rw [← map_one τ]
  refine Units.ext (Matrix.ext fun i k => ?_)
  obtain ⟨⟨x, a⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨y, b⟩, rfl⟩ := e.surjective k
  obtain ⟨s, hs, one⟩ := hg y.out
  have := ext_mul (ρ := ρ) inj (x.out⁻¹ * 1 * y.out) s
  rw [one, Units.val_one, Matrix.mul_one, hs, show x.out⁻¹ * 1 * y.out * (y.out⁻¹ * g * y.out) = x.out⁻¹ * g * y.out by group] at this
  rw [he, he]
  exact congrFun (congrFun this a) b

def act (ρ : H →* GL (Fin r) E) : H →* Module.End E (Fin r → E) where
  toFun g := (ρ g).val.mulVecLin
  map_one' := by rw [map_one, Units.val_one, mulVecLin_one]; rfl
  map_mul' a b := by rw [map_mul, Units.val_mul, mulVecLin_mul]; rfl

theorem isSemisimple [CharZero E] (inj : Function.Injective res) [res.range.FiniteIndex] (ss : IsSemisimple ρ) (h : IsInduced res ρ τ) :
    IsSemisimple τ := fun W hW => by
  obtain ⟨e, he⟩ := h
  let N := res.range.normalCore
  have hN : N.Normal := inferInstance
  let Q (T : Submodule E (Fin n → E)) : Prop := ∀ g ∈ N, ∀ v ∈ T, act τ g v ∈ T
  have sup (S T : Submodule E (Fin n → E)) (hS : Q S) (hT : Q T) : Q (S ⊔ T) := fun g m v hv => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact Submodule.add_mem_sup (hS g m a ha) (hT g m b hb)
  obtain ⟨W', -, max⟩ := exists_maximal_ge_of_wellFoundedGT (fun T => Q T ∧ Disjoint W T) ⊥
    ⟨fun g _ v hv => by rw [(Submodule.mem_bot E).1 hv, map_zero]; exact zero_mem _, disjoint_bot_right⟩
  refine Clifford.maschke (act τ) N hW max.1.1 ⟨max.1.2, codisjoint_iff_le_sup.2 ?_⟩
  rw [← (Pi.basisFun E (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨⟨x, b⟩, rfl⟩ := e.surjective i
  let P : Matrix (Fin n) (Fin r) E := Matrix.of fun i c => (τ 1).val i (e (x, c))
  have comm (g : G) (s : H) (hs : res s = x.out⁻¹ * g * x.out) (u : Fin r → E) : act τ g (P.mulVecLin u) = P.mulVecLin (act ρ s u) := by
    change (τ g).val *ᵥ (P *ᵥ u) = P *ᵥ ((ρ s).val *ᵥ u)
    rw [mulVec_mulVec, mulVec_mulVec]
    congr 1
    ext i c
    obtain ⟨⟨y, a⟩, rfl⟩ := e.surjective i
    have := ext_mul (ρ := ρ) inj (y.out⁻¹ * 1 * x.out) s
    rw [hs, show y.out⁻¹ * 1 * x.out * (x.out⁻¹ * g * x.out) = y.out⁻¹ * g * x.out by group] at this
    have l : ((τ g).val * P) (e (y, a)) c = ((τ g).val * (τ 1).val) (e (y, a)) (e (x, c)) := rfl
    rw [l, ← Units.val_mul, ← map_mul, mul_one, he]
    refine (congrFun (congrFun this a) c).trans ?_
    rw [mul_apply, mul_apply]
    exact Finset.sum_congr rfl fun d _ => congrArg (· * _) (he 1 y x a d).symm
  have st := sup _ _ (fun g _ => hW g) max.1.1
  obtain ⟨C, hC, c⟩ := Clifford.clifford (act ρ) (N.comap res) ss ((W ⊔ W').comap P.mulVecLin) fun s m u hu => by
    rw [Submodule.mem_comap, ← comm (x.out * res s * x.out⁻¹) s (by group)]
    exact st _ (hN.conj_mem _ m _) _ hu
  have q : Q (C.map P.mulVecLin) := by
    rintro g m _ ⟨u, hu, rfl⟩
    obtain ⟨s, hs⟩ := res.range.normalCore_le (hN.conj_mem' g m x.out)
    exact ⟨_, hC s (Subgroup.mem_comap.2 (hs ▸ hN.conj_mem' g m x.out)) u hu, (comm g s hs u).symm⟩
  have d : Disjoint (W ⊔ W') (C.map P.mulVecLin) := Submodule.disjoint_def.2 <| by
    rintro _ a ⟨u, hu, rfl⟩
    rw [Submodule.disjoint_def.1 c.disjoint u a hu, map_zero]
  have le := le_sup_right.trans (max.2 (y := W' ⊔ C.map P.mulVecLin)
    ⟨sup _ _ max.1.1 q, max.1.2.disjoint_sup_right_of_disjoint_sup_left d⟩ le_sup_left)
  have top : ⊤ ≤ (W ⊔ W').comap P.mulVecLin :=
    c.codisjoint.top_le.trans (sup_le le_rfl (Submodule.map_le_iff_le_comap.1 (le.trans le_sup_right)))
  have : P.mulVecLin (Pi.single b 1) = Pi.basisFun E (Fin n) (e (x, b)) := by
    ext i
    simp [P, one_apply, Pi.single_apply]
  rw [← this]
  exact top (Submodule.mem_top (x := Pi.single b 1))

theorem continuous [TopologicalSpace H] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E] (emb : IsOpenEmbedding res)
    (c : Continuous ρ) (h : IsInduced res ρ τ) : Continuous τ := by
  obtain ⟨e, he⟩ := h
  have cl : IsClosed (res.range : Set G) := res.range.isClosed_of_isOpen emb.isOpen_range
  have cont : Continuous (ext res ρ) := continuous_iff_continuousAt.2 fun u => by
    by_cases k : u ∈ res.range
    · obtain ⟨s, rfl⟩ := k
      rw [← emb.continuousAt_iff, show ext res ρ ∘ res = fun s => (ρ s).val from funext (ext_res emb.injective)]
      exact (Units.continuous_val.comp c).continuousAt
    · refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [cl.isOpen_compl.mem_nhds k] with v hv
      exact (ext_of_notMem hv).symm
  have val : Continuous fun g => (τ g).val := continuous_matrix fun i k => by
    obtain ⟨⟨x, a⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨y, b⟩, rfl⟩ := e.surjective k
    exact ((cont.comp (f := fun g => x.out⁻¹ * g * y.out) (by fun_prop)).matrix_elem a b).congr fun g => (he g x y a b).symm
  exact Units.continuous_iff.2 ⟨val, (val.comp continuous_inv).congr fun g => congrArg Units.val (map_inv τ g)⟩

end Linear

section Fields

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K] {ι : F →+* K}
  {res : Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure F/F)} {j : AlgebraicClosure F ≃+* AlgebraicClosure K}

omit [NumberField F] [NumberField K] in
theorem injective (hr : ∀ g x, j (res g x) = g (j x)) : Function.Injective res := fun a b e => AlgEquiv.ext fun x => by
  obtain ⟨y, rfl⟩ := j.surjective x
  rw [← hr, ← hr, e]

theorem isOpenEmbedding (hr : ∀ g x, j (res g x) = g (j x)) : IsOpenEmbedding res := by
  have := Clifford.finiteIndex hr
  have : T2Space Gal(AlgebraicClosure F/F) := krullTopology_t2
  have c := (Clifford.continuous hr).isClosedEmbedding (injective hr)
  exact ⟨c.isEmbedding, res.range.isOpen_of_isClosed_of_finiteIndex c.isClosed_range⟩

theorem finite_moved (α : 𝓞 (AlgebraicClosure F)) : {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.LiesOver 𝔭 ∧
    ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), g • α ≠ α}.Finite := by
  have int : IsIntegral F (α : AlgebraicClosure F) := Algebra.IsIntegral.isIntegral _
  have fin : {β : 𝓞 (AlgebraicClosure F) | (β : AlgebraicClosure F) ∈ (minpoly F (α : AlgebraicClosure F)).rootSet (AlgebraicClosure F) ∧ β ≠ α}.Finite :=
    ((Polynomial.rootSet_finite _ _).preimage (f := fun β : 𝓞 (AlgebraicClosure F) => (β : AlgebraicClosure F))
      fun _ _ _ _ => RingOfIntegers.ext).subset fun _ k => k.1
  refine (fin.biUnion (t := fun β => {𝔭 | 𝔭 ∣ (Ideal.span {β - α}).under (𝓞 F)}) ?_).subset ?_
  · rintro β ⟨-, ne⟩
    have := UniqueFactorizationMonoid.fintypeSubtypeDvd ((Ideal.span {β - α}).under (𝓞 F))
      (Ideal.under_ne_bot_of_integral_mem (sub_ne_zero.2 ne) (Ideal.mem_span_singleton_self _) (Algebra.IsIntegral.isIntegral _))
    exact Finite.of_fintype {x // x ∣ (Ideal.span {β - α}).under (𝓞 F)}
  · rintro 𝔭 ⟨𝔓, lies, g, mem, ne⟩
    refine Set.mem_biUnion (x := g • α) ⟨(Polynomial.mem_rootSet_of_ne (minpoly.ne_zero int)).2 ?_, ne⟩ (Ideal.dvd_iff_le.2 ?_)
    · change Polynomial.aeval (g (α : AlgebraicClosure F)) _ = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    · rw [lies.over]
      exact Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_inertia.1 mem α))

theorem finite_notMem_range (hr : ∀ g x, j (res g x) = g (j x)) : {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.LiesOver 𝔭 ∧
    ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), g ∉ res.range}.Finite := by
  refine (Set.finite_iUnion fun i => finite_moved (RingOfIntegers.mapRingHom (j.symm.toRingHom.comp (algebraMap K _))
    (RingOfIntegers.basis K i))).subset ?_
  rintro 𝔭 ⟨𝔓, lies, g, mem, ne⟩
  by_contra k
  have fix (i) : g (j.symm (algebraMap K _ (integralBasis K i))) = j.symm (algebraMap K _ (integralBasis K i)) := by
    rw [integralBasis_apply]
    by_contra ne
    exact k (Set.mem_iUnion.2 ⟨i, 𝔓, lies, g, mem, fun e => ne (congrArg Subtype.val e)⟩)
  have all (x : K) : g (j.symm (algebraMap K _ x)) = j.symm (algebraMap K _ x) :=
    LinearMap.congr_fun ((integralBasis K).ext
      (f₁ := (g.toRingEquiv.toRingHom.comp (j.symm.toRingHom.comp (algebraMap K _))).toAddMonoidHom.toRatLinearMap)
      (f₂ := (j.symm.toRingHom.comp (algebraMap K _)).toAddMonoidHom.toRatLinearMap) fix) x
  refine ne ⟨{ j.symm.trans (g.toRingEquiv.trans j) with commutes' x := (congrArg j (all x)).trans (j.apply_symm_apply _) },
    AlgEquiv.ext fun x => j.injective ((hr _ x).trans ?_)⟩
  exact congrArg (fun y => j (g y)) (j.symm_apply_apply x)

theorem ramified {E : Type} [Field E] {r n : ℕ} {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) E} {τ : Gal(AlgebraicClosure F/F) →* GL (Fin n) E}
    (hj : ∀ x : F, j (algebraMap F _ x) = algebraMap K _ (ι x)) (hr : ∀ g x, j (res g x) = g (j x))
    (h : {𝔭 : Ideal (𝓞 K) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure K/K), ρ g ≠ 1}.Finite) (ind : IsInduced res ρ τ) :
    {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), τ g ≠ 1}.Finite := by
  refine ((finite_notMem_range hr).union (h.image (Ideal.comap (RingOfIntegers.mapRingHom ι)))).subset ?_
  rintro 𝔭 ⟨𝔓, max, lies, g, mem, ne⟩
  by_contra k
  refine ne (eq_one (injective hr) ind fun u => ?_)
  obtain ⟨𝔔, max', lies', mem'⟩ : ∃ 𝔔 : Ideal (𝓞 (AlgebraicClosure F)), 𝔔.IsMaximal ∧ 𝔔.LiesOver 𝔭 ∧
      u⁻¹ * g * u ∈ 𝔔.inertia Gal(AlgebraicClosure F/F) := by
    let U := RingOfIntegers.mapRingEquiv u.toRingEquiv
    refine ⟨𝔓.comap U, Ideal.comap_isMaximal_of_surjective U U.surjective, ⟨?_⟩, Ideal.mem_inertia.2 fun x => ?_⟩
    · rw [lies.over]
      ext x
      have : U (algebraMap (𝓞 F) _ x) = algebraMap (𝓞 F) _ x := RingOfIntegers.ext (u.commutes x)
      rw [Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, this]
    · have e : U ((u⁻¹ * g * u) • x) = g • U x := RingOfIntegers.ext (u.apply_symm_apply (g (u x)))
      rw [Ideal.mem_comap, map_sub, e]
      exact Ideal.mem_inertia.1 mem _
  obtain ⟨s, hs⟩ : u⁻¹ * g * u ∈ res.range := not_not.1 fun m => k (.inl ⟨𝔔, lies', _, mem', m⟩)
  refine ⟨s, hs, not_not.1 fun m => k (.inr ?_)⟩
  let J := RingOfIntegers.mapRingEquiv j
  refine ⟨(𝔔.comap J.symm).under (𝓞 K), ⟨𝔔.comap J.symm, Ideal.comap_isMaximal_of_surjective J.symm J.symm.surjective, ⟨rfl⟩, s,
    Ideal.mem_inertia.2 fun x => ?_, m⟩, ?_⟩
  · obtain ⟨y, rfl⟩ := J.surjective x
    have e : J (res s • y) = s • J y := RingOfIntegers.ext (hr s y)
    rw [Ideal.mem_comap, ← e, ← map_sub, J.symm_apply_apply, hs]
    exact Ideal.mem_inertia.1 mem' _
  · rw [lies'.over]
    ext x
    have e : J (algebraMap (𝓞 F) _ x) = algebraMap (𝓞 K) _ (RingOfIntegers.mapRingHom ι x) := RingOfIntegers.ext (hj x)
    rw [Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, ← e, J.symm_apply_apply]

end Fields

end Induce

variable {F K : CharactersWithLocalConditions.Fld} [NumberField F] [NumberField K] {h : F ≤ K} {res : Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure F/F)}
  {ℓ r n : ℕ} [Fact ℓ.Prime] {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ)}
  {τ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)}

theorem exists_induced (t : IsRestriction h res) (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ)) :
    ∃ (n : ℕ) (τ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), IsInduced res ρ τ := by
  obtain ⟨_, _, hr⟩ := t
  have := Clifford.finiteIndex hr
  exact Induce.exists_induced (Induce.injective hr)

theorem isSemisimple_induced (t : IsRestriction h res) : IsSemisimple ρ → IsInduced res ρ τ → IsSemisimple τ := by
  obtain ⟨_, _, hr⟩ := t
  have := Clifford.finiteIndex hr
  exact Induce.isSemisimple (Induce.injective hr)

theorem continuous_induced (t : IsRestriction h res) (g : IsGeometric ρ) (i : IsInduced res ρ τ) : Continuous τ := by
  obtain ⟨_, _, hr⟩ := t
  exact Induce.continuous (Induce.isOpenEmbedding hr) g.continuous i

theorem ramified_induced (t : IsRestriction h res) (g : IsGeometric ρ) (i : IsInduced res ρ τ) :
    {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), τ g ≠ 1}.Finite := by
  obtain ⟨_, hj, hr⟩ := t
  exact Induce.ramified (ι := (IntermediateField.inclusion h).toRingHom) hj hr g.ramified i

end MainClauses.ArithmeticGeometry.System
