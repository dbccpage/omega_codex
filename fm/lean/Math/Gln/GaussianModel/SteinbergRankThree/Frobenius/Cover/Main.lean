import Gln.GaussianModel.SteinbergRankThree.Frobenius.Cover.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Congruence
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.ArtinMap
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Eigenforms.Twist
import Gln.GaussianModel.Foundations.CompactLieGroups.Basic

namespace SteinbergRankThree.Frobenius
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places Filter Topology Matrix ComplexConjugate
open GaussianFoundations.Ideles (Place DegOne pnorm)
open GaussianFoundations.Motives (Qbar)

variable {Z Z' : Flow} {F : Type} [Field F] [NumberField F]

theorem index_artin (W : Weil Z) (i : F →+* Qbar) : (W.artin i).group.index = Module.finrank ℚ F := by
  rw [i.toRatAlgHom.equivFieldRange.toLinearEquiv.finrank_eq]
  refine .trans ?_ (IntermediateField.finrank_eq_fixingSubgroup_index _ i.toRatAlgHom.fieldRange).symm
  rw [← Subgroup.index_comap_of_surjective _ (f := W.gal.1) W.surjective]
  exact congrArg _ (Subgroup.ext fun z => W.mem_group.trans (by simp))

theorem exists_factor {H : Type} [Group H] [TopologicalSpace H] (g : Z.Hom Z') {T : Subgroup Z} {S : Subgroup Z'} (o : IsOpen (T : Set Z))
    (mem : ∀ u, g u ∈ S ↔ u ∈ T) (τ : T →ₜ* H) (ker : ∀ z : T, g z = 1 → τ z = 1) : ∃ ρ : S →ₜ* H, ∀ (z : T) (s : S), g z = s → ρ s = τ z := by
  let k : T →* S := ((g : Z →* Z').comp T.subtype).codRestrict S fun z => (mem z).2 z.2
  have onto : Function.Surjective k := fun s => (g.surjective s).elim fun z e => ⟨⟨z, (mem z).1 (e ▸ s.2)⟩, Subtype.ext e⟩
  have q : IsQuotientMap k := ((g.isOpenMap.comp o.isOpenMap_subtype_val).subtype_mk _).isQuotientMap (by fun_prop) onto
  obtain ⟨ρ, e⟩ : ∃ ρ : S →* H, ∀ z, ρ (k z) = τ z :=
    ⟨k.liftOfSurjective onto ⟨τ.1, fun z h => ker z (congrArg Subtype.val h)⟩, fun _ => MonoidHom.liftOfRightInverse_comp_apply ..⟩
  exact ⟨⟨ρ, q.continuous_iff.2 (τ.2.congr fun z => (e z).symm)⟩, fun z s h => (congrArg ρ (Subtype.ext h.symm)).trans (e z)⟩

@[simps] noncomputable def bar {d : ℕ} : unitaryGroup (Fin d) ℂ →ₜ* unitaryGroup (Fin d) ℂ where
  toFun := UnitaryGroup.map_star
  map_one' := Subtype.ext (map_one (starRingEnd ℂ).mapMatrix)
  map_mul' a b := Subtype.ext (map_mul (starRingEnd ℂ).mapMatrix a.1 b.1)
  continuous_toFun := (continuous_subtype_val.matrix_map continuous_star).subtype_mk _

theorem spectrum_bar {d : ℕ} (u : unitaryGroup (Fin d) ℂ) : spectrum ℂ (bar u).1 = star (spectrum ℂ u.1) :=
  (spectrum_transpose (star u.1)).trans (spectrum.map_star u.1)

variable {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} {N : Cover Θ Z}

theorem exists_part {A : Artin Z F} {div} (a : Constants.Arithmetic N A div) (index : A.group.index = Module.finrank ℚ F) {H : Type} [Group H]
    [TopologicalSpace H] [Lie.IsLie H] (τ : A.group →ₜ* H) : ∃ (Z' : Flow) (N' : Cover Θ Z') (P : RayClassTheory.Part div N') (ρ : P.S →ₜ* H),
      ∀ᶠ y in likely Θ.primes, ∀ v : DegOne F, Maass.Legs.Selects Θ.primes div y.1 y.2 v → ∀ z ∈ N.act.periods y.2,
        Z.pos z = Real.log (pnorm v.1) → ∃ m, IsConj (ρ (P.Fr v)) (τ ⟨z, m⟩) := by
  obtain ⟨C, code⟩ := a.codes one_ne_zero
  obtain ⟨Y, q, B, c, e⟩ := C.exists_lieCode
  simp only [← e] at code
  have m : ∀ y, N.field (B y) := q.surjective.forall.2 fun d => (code d).1
  have le : A.group ≤ RayClassTheory.group N m := fun z h => (A.mem_group.1 h).elim fun c r =>
    ⟨q.map c, by simp [A.pos_eq r], q.surjective.forall.2 fun d => by rw [(code d).2 z c r, map_mul]⟩
  have eq : A.group = RayClassTheory.group N m := le.antisymm <| Subgroup.relIndex_eq_one.1 <| by
    have := Subgroup.relIndex_mul_index le
    rwa [index, Weil.index_group c a.factors a.hasNumberFields, Nat.mul_eq_right Module.finrank_pos.ne'] at this
  obtain ⟨V, n, small⟩ := (Lie.IsLie.eventually_le_ker τ.1 τ.2).exists_mem_of_smallSets
  obtain ⟨Z', N', g, m', lie, ker, -, mem, per⟩ := Weil.exists_lie c a.factors m (A.isOpen_group.isOpenMap_subtype_val.image_mem_nhds n)
  obtain ⟨P, S, -⟩ := c.exists_part a.factors a.hasNumberFields N' m' lie
  rw [← S, ← eq] at mem
  obtain ⟨ρ, spec⟩ := exists_factor g A.isOpen_group mem τ fun _ h =>
    small ((g : Z →* Z').ker.subgroupOf _) (fun w k => Subtype.val_injective.mem_set_image.1 (ker w k)) h
  refine ⟨Z', N', P, ρ, ?_⟩
  filter_upwards [P.period, RayClassTheory.period_unique N' lie] with y period unique v s z h pos
  obtain ⟨u, k, h'⟩ := period v s
  have e : g z = u := unique _ (per z h) u h' ((g.pos_map z).trans (pos.trans ((P.pos_Fr v).symm.trans (RayClassTheory.pos_of_isConj (P.S.subtype.map_isConj k.symm)))))
  exact ⟨(mem z).1 (e ▸ u.2), spec ⟨z, _⟩ u e ▸ ρ.1.map_isConj k⟩

variable [Datum] {W : Weil Z} {l : Filter (Prime W)} {div : Place E → L.Div}

theorem Prime.pnorm_eq (x : Prime W) : pnorm x.v = x.p := by
  obtain ⟨ψ, h, -⟩ := x.isAt.exists_ringEquiv
  have p : (1 : ℝ) < x.p := mod_cast x.prime.1.one_lt
  have v := Ideles.one_lt_pnorm' x.v
  have key {a b : ℝ} {n : ℤ} (p : 1 < a) (q : 1 < b) (e : a⁻¹ = b ^ n) : b ≤ a := by
    rw [inv_eq_iff_eq_inv, ← _root_.zpow_neg] at e
    simpa only [zpow_one, e] using zpow_le_zpow_right₀ q.le (show 1 ≤ -n from (one_lt_zpow_iff_right₀ q).1 (e ▸ p))
  obtain ⟨n, k⟩ := Ideles.exists_norm_eq_zpow ((map_ne_zero ψ).2 x.ϖ.ne_zero)
  obtain ⟨y, e⟩ := ψ.surjective (algebraMap E _ (Ideles.uniformiser x.v))
  replace e : (pnorm x.v : ℝ)⁻¹ = ‖y‖ := by rw [← h, e, Ideles.norm_uniformiser]
  rw [h, x.norm_ϖ] at k
  exact mod_cast (key p v k).antisymm (key v p (e.trans (Padic.norm_eq_zpow_neg_valuation (norm_pos_iff.1 (by rw [← e]; positivity)))))

theorem Prime.tendsto_v (h : Tendsto Prime.p l atTop) : Tendsto Prime.v l cofinite :=
  le_cofinite_iff_eventually_ne.2 fun v => (h.eventually_ne_atTop (pnorm v)).mono fun x n (e : x.v = v) => n (e ▸ x.pnorm_eq.symm)

theorem congruenceIn (a : Constants.Arithmetic N (W.artin embE) div) (all : Exhausts N div l) {d : ℕ} (pos : 0 < d)
    (τ : (W.artin embE).group →ₜ* unitaryGroup (Fin d) ℂ) {α : Place E → Fin 3 → ℂ}
    (h : ∀ ε > 0, ∀ᶠ x in l, ∀ z : (W.artin embE).group, z.1 = x.θ → ∀ ζ ∈ spectrum ℂ (τ z).1, ∃ i, ‖conj ζ - α x.v i‖ < ε) :
    CongruenceIn Θ div α := by
  obtain ⟨Z', N', P, ρ, spec⟩ := exists_part a (index_artin W _) (bar.comp τ)
  refine ⟨Z', N', P, d, ρ, pos, fun ε p => ?_⟩
  filter_upwards [all.all (h ε p) spec] with v ⟨x, near, y, spec, e, s, per⟩ ζ m
  obtain ⟨mem, k⟩ := spec v s _ per (by rw [← e, x.pnorm_eq, ← x.exp_θ, Flow.exp, Real.log_exp])
  obtain ⟨c, k⟩ := isConj_iff.1 k
  have : ζ ∈ spectrum ℂ (bar (τ ⟨_, mem⟩)).1 :=
    (congrArg (spectrum ℂ ·.1) k).subset ((spectrum.units_conjugate (u := Unitary.toUnits c)).superset m)
  rw [spectrum_bar] at this
  simpa [e] using near ⟨_, mem⟩ rfl _ this

end SteinbergRankThree.Frobenius
