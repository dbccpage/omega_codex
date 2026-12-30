import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.OperationsStatement

set_option autoImplicit false

open NumberField Matrix Filter Topology

namespace MainClauses.ArithmeticGeometry.System

namespace Clifford

section Linear

variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V] (τ : G →* Module.End E V)

theorem apply_apply (g h : G) (v : V) : τ g (τ h v) = τ (g * h) v := by rw [map_mul, Module.End.mul_apply]

theorem map_map_inv (g : G) (S : Submodule E V) : (S.map (τ g⁻¹)).map (τ g) = S := by
  rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one, Module.End.one_eq_id, Submodule.map_id]

theorem clifford [FiniteDimensional E V] (N : Subgroup G) [hN : N.Normal]
    (ss : ∀ W : Submodule E V, (∀ g, ∀ v ∈ W, τ g v ∈ W) → ∃ W' : Submodule E V, (∀ g, ∀ v ∈ W', τ g v ∈ W') ∧ IsCompl W W')
    (W : Submodule E V) (hW : ∀ g ∈ N, ∀ v ∈ W, τ g v ∈ W) :
    ∃ W' : Submodule E V, (∀ g ∈ N, ∀ v ∈ W', τ g v ∈ W') ∧ IsCompl W W' := by
  let Q (T : Submodule E V) : Prop := ∀ g ∈ N, ∀ v ∈ T, τ g v ∈ T
  let P (T : Submodule E V) : Prop := Q T ∧ T ≠ ⊥
  have sup (S T : Submodule E V) (hS : Q S) (hT : Q T) : Q (S ⊔ T) := fun g m v hv => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact Submodule.add_mem_sup (hS g m a ha) (hT g m b hb)
  have move (g : G) (T : Submodule E V) (h : P T) : P (T.map (τ g)) := by
    refine ⟨?_, fun k => h.2 ?_⟩
    · rintro n m _ ⟨v, hv, rfl⟩
      refine ⟨τ (g⁻¹ * n * g) v, h.1 _ (hN.conj_mem' n m g) v hv, ?_⟩
      rw [apply_apply, apply_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    · have := map_map_inv τ g⁻¹ T
      rw [inv_inv, k, Submodule.map_bot] at this
      exact this.symm
  have moveMin (g : G) (S : Submodule E V) (h : Minimal P S) : Minimal P (S.map (τ g)) := by
    refine ⟨move g S h.1, fun T hT le => ?_⟩
    have a : T.map (τ g⁻¹) ≤ S := by
      have := map_map_inv τ g⁻¹ S
      rw [inv_inv] at this
      exact (Submodule.map_mono le).trans this.le
    exact (Submodule.map_mono (h.2 (move g⁻¹ T hT) a)).trans (map_map_inv τ g T).le
  have top : sSup {S | Minimal P S} = ⊤ := by
    obtain ⟨C, hC, compl⟩ := ss (sSup {S | Minimal P S}) fun g => by
      have : sSup {S | Minimal P S} ≤ (sSup {S | Minimal P S}).comap (τ g) :=
        sSup_le fun S h => Submodule.map_le_iff_le_comap.1 (le_sSup (moveMin g S h))
      exact fun v hv => this hv
    by_cases k : C = ⊥
    · rw [k] at compl
      exact eq_top_of_isCompl_bot compl
    · obtain ⟨S, le, hS⟩ := exists_minimal_le_of_wellFoundedLT P C ⟨fun g _ => hC g, k⟩
      exact absurd (le_bot_iff.1 (compl.disjoint (le_sSup hS) le)) hS.1.2
  obtain ⟨W', -, max⟩ := exists_maximal_ge_of_wellFoundedGT (fun T => Q T ∧ Disjoint W T) ⊥
    ⟨fun g _ v hv => by rw [(Submodule.mem_bot E).1 hv, map_zero]; exact zero_mem _, disjoint_bot_right⟩
  refine ⟨W', max.1.1, max.1.2, codisjoint_iff_le_sup.2 (top ▸ sSup_le fun S hS => ?_)⟩
  by_cases k : (W ⊔ W') ⊓ S = ⊥
  · have := max.2 (y := W' ⊔ S) ⟨sup _ _ max.1.1 hS.1.1, max.1.2.disjoint_sup_right_of_disjoint_sup_left (disjoint_iff.2 k)⟩ le_sup_left
    exact (le_sup_right.trans this).trans le_sup_right
  · exact (hS.2 (y := (W ⊔ W') ⊓ S) ⟨fun g m v hv => ⟨sup _ _ hW max.1.1 g m v hv.1, hS.1.1 g m v hv.2⟩, k⟩ inf_le_right).trans inf_le_left

theorem maschke [CharZero E] (M : Subgroup G) [M.FiniteIndex] {W W' : Submodule E V} (hW : ∀ g, ∀ v ∈ W, τ g v ∈ W)
    (hW' : ∀ g ∈ M, ∀ v ∈ W', τ g v ∈ W') (c : IsCompl W W') :
    ∃ W'' : Submodule E V, (∀ g, ∀ v ∈ W'', τ g v ∈ W'') ∧ IsCompl W W'' := by
  have := Fintype.ofFinite (G ⧸ M)
  obtain ⟨p, mem, fix, comm⟩ : ∃ p : Module.End E V, (∀ v, p v ∈ W) ∧ (∀ v ∈ W, p v = v) ∧ ∀ g ∈ M, ∀ v, p (τ g v) = τ g (p v) := by
    refine ⟨W.projection W' c, Submodule.projection_apply_mem c, fun v => Submodule.projection_apply_of_mem_left c, fun g m v => ?_⟩
    conv_lhs => rw [← Submodule.projection_add_projection_eq_self c v]
    rw [map_add, map_add, Submodule.projection_apply_of_mem_left c (hW g _ (Submodule.projection_apply_mem c v)),
      (Submodule.projection_apply_eq_zero_iff c).2 (hW' g m _ (Submodule.projection_apply_mem c.symm v)), add_zero]
  obtain ⟨f, hf⟩ : ∃ f : G ⧸ M → Module.End E V, ∀ (g : G) v, f g v = τ g (p (τ g⁻¹ v)) := by
    refine ⟨fun x => τ x.out * p * τ x.out⁻¹, fun g v => ?_⟩
    obtain ⟨m, e⟩ := QuotientGroup.mk_out_eq_mul M g
    beta_reduce
    rw [e, Module.End.mul_apply, Module.End.mul_apply, _root_.mul_inv_rev, ← apply_apply τ (m : G)⁻¹, comm _ (inv_mem m.2), apply_apply,
      mul_inv_cancel_right]
  have n : (Fintype.card (G ⧸ M) : E) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨q, mem, fix, comm⟩ : ∃ q : Module.End E V, (∀ v, q v ∈ W) ∧ (∀ v ∈ W, q v = v) ∧ ∀ g v, q (τ g v) = τ g (q v) := by
    refine ⟨(Fintype.card (G ⧸ M) : E)⁻¹ • ∑ x, f x, fun v => ?_, fun v hv => ?_, fun g v => ?_⟩
    · rw [LinearMap.smul_apply, LinearMap.sum_apply]
      refine W.smul_mem _ (W.sum_mem fun x _ => ?_)
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      rw [hf]
      exact hW _ _ (mem _)
    · have (x : G ⧸ M) : f x v = v := by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        rw [hf, fix _ (hW _ _ hv), apply_apply, mul_inv_cancel, map_one, Module.End.one_apply]
      rw [LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_congr rfl fun x _ => this x, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul E, inv_smul_smul₀ n]
    · rw [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
        ← Equiv.sum_comp (MulAction.toPerm g)]
      refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
      refine (hf (g * h) _).trans ?_
      rw [hf, apply_apply, apply_apply, _root_.mul_inv_rev, inv_mul_cancel_right]
  refine ⟨LinearMap.ker q, fun g v hv => ?_, Submodule.disjoint_def.2 fun v a b => (fix v a).symm.trans b,
    codisjoint_iff_le_sup.2 fun v _ => Submodule.mem_sup.2 ⟨q v, mem v, v - q v, ?_, add_sub_cancel _ _⟩⟩
  · rw [LinearMap.mem_ker, comm, LinearMap.mem_ker.1 hv, map_zero]
  · rw [LinearMap.mem_ker, map_sub, fix _ (mem v), sub_self]

end Linear

theorem isSemisimple_comp {Γ G E : Type} [Group Γ] [Group G] [Field E] [CharZero E] {n : ℕ} (f : Γ →* G) [f.range.FiniteIndex]
    {ρ : G →* GL (Fin n) E} (h : IsSemisimple ρ) : IsSemisimple (ρ.comp f) := fun W hW => by
  let τ : G →* Module.End E (Fin n → E) :=
    { toFun g := (ρ g).val.mulVecLin
      map_one' := by rw [map_one, Units.val_one, mulVecLin_one]; rfl
      map_mul' a b := by rw [map_mul, Units.val_mul, mulVecLin_mul]; rfl }
  obtain ⟨W', hW', c⟩ := clifford τ f.range.normalCore h W fun g m => by
    obtain ⟨a, rfl⟩ := f.range.normalCore_le m
    exact hW a
  exact maschke (τ.comp f) (f.range.normalCore.comap f) hW (fun g m => hW' _ m) c

section Fields

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K] (ι : F →+* K)

theorem exists_res : ∃ (res : Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure F/F)) (j : AlgebraicClosure F ≃+* AlgebraicClosure K),
    (∀ x : F, j (algebraMap F _ x) = algebraMap K _ (ι x)) ∧ ∀ g x, j (res g x) = g (j x) := by
  let _ := ι.toAlgebra
  have : Algebra.IsAlgebraic F K := .tower_top (K := ℚ) F
  let j : AlgebraicClosure K ≃ₐ[F] AlgebraicClosure F := IsAlgClosure.equivOfAlgebraic F K _ _
  refine ⟨{ toFun g := j.symm.trans ((g.restrictScalars F).trans j), map_one' := ?_, map_mul' a b := ?_ }, j.symm.toRingEquiv,
    fun x => j.symm.commutes x, fun g x => j.symm_apply_apply _⟩
  · ext x
    simp
  · ext x
    simp

variable {ι} {res : Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure F/F)} {j : AlgebraicClosure F ≃+* AlgebraicClosure K}

theorem finiteIndex (hr : ∀ g x, j (res g x) = g (j x)) : res.range.FiniteIndex := by
  let b := Module.finBasis ℚ K
  have near : ∀ᶠ g : Gal(AlgebraicClosure F/F) in 𝓝 1, ∀ i, g (j.symm (algebraMap K _ (b i))) = j.symm (algebraMap K _ (b i)) :=
    eventually_all.2 fun i => (stabilizer_isOpen_of_isIntegral (K := F) (j.symm (algebraMap K _ (b i)))).mem_nhds (one_mem _)
  have mem : (res.range : Set Gal(AlgebraicClosure F/F)) ∈ 𝓝 1 := by
    filter_upwards [near] with g fix
    have all (x : K) : g (j.symm (algebraMap K _ x)) = j.symm (algebraMap K _ x) :=
      LinearMap.congr_fun (b.ext (f₁ := (g.toRingEquiv.toRingHom.comp (j.symm.toRingHom.comp (algebraMap K _))).toAddMonoidHom.toRatLinearMap)
        (f₂ := (j.symm.toRingHom.comp (algebraMap K _)).toAddMonoidHom.toRatLinearMap) fix) x
    refine ⟨{ j.symm.trans (g.toRingEquiv.trans j) with commutes' x := (congrArg j (all x)).trans (j.apply_symm_apply _) },
      AlgEquiv.ext fun x => j.injective ((hr _ x).trans ?_)⟩
    exact congrArg (fun y => j (g y)) (j.symm_apply_apply x)
  have := Subgroup.quotient_finite_of_isOpen _ (Subgroup.isOpen_of_mem_nhds _ mem)
  exact Subgroup.finiteIndex_of_finite_quotient

omit [NumberField F] [NumberField K] in
theorem continuous (hr : ∀ g x, j (res g x) = g (j x)) : Continuous res := by
  refine continuous_of_continuousAt_one res fun s hs => ?_
  rw [map_one] at hs
  obtain ⟨L, fin, sub⟩ := (krullTopology_mem_nhds_one_iff _ _ s).1 hs
  let b := Module.finBasis F L
  have near : ∀ᶠ g : Gal(AlgebraicClosure K/K) in 𝓝 1, ∀ i, g (j (b i)) = j (b i) :=
    eventually_all.2 fun i => (stabilizer_isOpen_of_isIntegral (K := K) (j (b i))).mem_nhds (one_mem _)
  rw [mem_map]
  filter_upwards [near] with g fix
  refine sub ((IntermediateField.mem_fixingSubgroup_iff L _).2 fun x hx => ?_)
  exact LinearMap.congr_fun (b.ext (f₁ := (res g).toLinearMap.comp L.val.toLinearMap) (f₂ := L.val.toLinearMap)
    fun i => j.injective ((hr g _).trans (fix i))) ⟨x, hx⟩

theorem ramified {H : Type} [Group H] {ρ : Gal(AlgebraicClosure F/F) →* H} (hj : ∀ x : F, j (algebraMap F _ x) = algebraMap K _ (ι x))
    (hr : ∀ g x, j (res g x) = g (j x))
    (h : {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g ≠ 1}.Finite) :
    {𝔭 : Ideal (𝓞 K) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure K/K), ρ.comp res g ≠ 1}.Finite := by
  refine (h.biUnion (t := fun 𝔮 => {𝔭 | 𝔭 ∣ 𝔮.map (RingOfIntegers.mapRingHom ι)}) ?_).subset ?_
  · rintro 𝔮 ⟨𝔓, max, lies, -⟩
    have m : 𝔮.IsMaximal := lies.over ▸ Ideal.IsMaximal.under (𝓞 F) 𝔓
    have inj : Function.Injective (RingOfIntegers.mapRingHom ι) := fun a b e =>
      RingOfIntegers.ext (ι.injective (congrArg Subtype.val e))
    have := UniqueFactorizationMonoid.fintypeSubtypeDvd (𝔮.map (RingOfIntegers.mapRingHom ι)) fun k =>
      Ring.ne_bot_of_isMaximal_of_not_isField m (RingOfIntegers.not_isField F) ((Ideal.map_eq_bot_iff_of_injective inj).1 k)
    exact Finite.of_fintype {x // x ∣ 𝔮.map (RingOfIntegers.mapRingHom ι)}
  · rintro 𝔭 ⟨𝔓, max, lies, g, mem, ne⟩
    let J := RingOfIntegers.mapRingEquiv j
    refine Set.mem_biUnion (x := (𝔓.comap J).under (𝓞 F))
      ⟨𝔓.comap J, Ideal.comap_isMaximal_of_surjective J J.surjective, ⟨rfl⟩, res g, Ideal.mem_inertia.2 fun x => ?_, ne⟩ ?_
    · have e : J (res g • x) = g • J x := RingOfIntegers.ext (hr g x)
      rw [Ideal.mem_comap, map_sub, e]
      exact Ideal.mem_inertia.1 mem _
    · refine Ideal.dvd_iff_le.2 (Ideal.map_le_iff_le_comap.2 fun x hx => ?_)
      have e : J (algebraMap (𝓞 F) _ x) = algebraMap (𝓞 K) _ (RingOfIntegers.mapRingHom ι x) := RingOfIntegers.ext (hj x)
      rw [Ideal.mem_comap, lies.over, Ideal.under, Ideal.mem_comap, ← e]
      exact hx

end Fields

end Clifford

variable {F K : CharactersWithLocalConditions.Fld} [NumberField F] [NumberField K] {h : F ≤ K} {res : Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure F/F)}
  {ℓ r : ℕ} [Fact ℓ.Prime] {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}

variable (h) in
theorem exists_restriction : ∃ res, IsRestriction h res :=
  Clifford.exists_res (IntermediateField.inclusion h).toRingHom

theorem isSemisimple_restrict : IsRestriction h res → IsSemisimple ρ → IsSemisimple (ρ.comp res) := fun ⟨_, _, hr⟩ s =>
  have := Clifford.finiteIndex hr
  Clifford.isSemisimple_comp res s

theorem isGeometric_restrict : IsRestriction h res → IsGeometric ρ → IsGeometric (ρ.comp res) := fun ⟨j, hj, hr⟩ g =>
  ⟨g.continuous.comp (Clifford.continuous hr), Clifford.ramified (ι := (IntermediateField.inclusion h).toRingHom) hj hr g.ramified, fun e =>
    top_le_iff.1 ((g.deRham (e.comp j.toRingHom)).ge.trans (Submodule.span_mono fun _ hd a σ φ k lift =>
      hd a (res σ) φ (fun x => (congrArg e (hr σ x)).trans (k (j x))) lift))⟩

end MainClauses.ArithmeticGeometry.System
