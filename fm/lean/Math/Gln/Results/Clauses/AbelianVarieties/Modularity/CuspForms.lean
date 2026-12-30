import Gln.Results.Clauses.AbelianVarieties.Modularity.Steps
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.AdicRepresentations
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.Main
import Gln.Results.Clauses.GaloisRepresentations.DeligneNewforms.IntegralFrobenius
import Gln.Results.Clauses.Motives.Projectors.PureFrobeniusSystem
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Pure
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Theorem

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open NumberField Filter Polynomial Matrix

namespace MainClauses.ArithmeticGeometry.AbelianModularity

open MainClauses.AbelianCuspForms (Pair WeightForm Rep Constituent MatchesSystem HasPolynomial polynomial)
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicTensorProduct (CF Isob satI)
open LocalLanglandsTheory (compatibilityPrerequisites_holds)

variable {k : Fld} [NumberField k] {ℓ n : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {t : Rep k ℓ n} {π : CF k} {B : Isob k} (c : Qb ≃ₐ[k] AlgebraicClosure k)

theorem motivic_injective : Function.Injective (motivic (k := k)) := fun _ _ h =>
  ((LFunctionPoles.twist_eq_iff _ _ _).1 rfl).symm.trans ((LFunctionPoles.twist_eq_iff _ _ _).1 h)

theorem inf_motivic (π : CF k) (τ) : (motivic π).f.inf τ = (π.f.inf τ).map (· + -1 / 2) := ReciprocityAllWeights.GaloisAwayFromEll.inf_twAbs π.2 (-1 / 2) τ

theorem polynomial_eq (α : RamanujanSelberg.Pl k → Multiset ℂ) (v) :
    polynomial α 1 v = (((α v).map fun z => (√(v.asIdeal.absNorm : ℝ) : ℂ) * z).map (X - C ·)).prod := by
  rw [Multiset.map_map, polynomial, pow_one]
  rfl

theorem sat_motivic (π : CF k) : ∀ᶠ v in cofinite, satI {motivic π} v = (satI {π} v).map fun z => (√(v.asIdeal.absNorm : ℝ) : ℂ) * z := by
  filter_upwards [LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob {π}, LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob {motivic π}] with v s s'
  rw [satI, satI, Multiset.singleton_bind, Multiset.singleton_bind]
  refine (AutomorphicTensorProduct.sat_twAbs compatibilityPrerequisites_holds.inn π.2 _ (s π (Multiset.mem_singleton_self _)) (s' _ (Multiset.mem_singleton_self _))).trans (Multiset.map_congr rfl fun z _ => congrArg (· * z) ?_)
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  exact congrArg₂ _ rfl (by push_cast; ring)

theorem norm_sat (u : π.f.Unitary) : ∀ᶠ v in cofinite, ∀ z ∈ satI {motivic π} v, ‖z‖ = √(RamanujanSelberg.q v) := by
  obtain ⟨P, h, -⟩ := (cusp_form_definitions_comparison_holds.2 k).bijection.2 {π} (Pairs.unit u)
  filter_upwards [h.2, Hodge.eventually_roots ((GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).1.fields k) P, sat_motivic π] with v e one s z hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le s.le hz)
  rw [norm_mul, one.2 y (Multiset.mem_of_le e.le hy), mul_one, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  rfl

open SymmetricPowerDeduction.Loc in
theorem sat_dual (π : CF k) : ∀ᶠ v in cofinite, satI {contragredient π} v = (satI {π} v).map (·⁻¹) := by
  filter_upwards [Dict.hecke_ae {π}] with v un
  have S := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  obtain ⟨α, a⟩ := un π (Multiset.mem_singleton_self _)
  have u : Unr (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV k v) π.f) := (AutomorphicRepresentationsGL.Lt.hecke_sat LocalCoefficients.wlf (LocalCoefficients.Det.locP S) (x := WeilDeligneTheory.ptV k v) (LocalCoefficients.locF_holds _ _ π.f v).1.1 a).1
  have d := (LocalCoefficients.Det.parOps S π.rk (WeilDeligneTheory.ptV k v) π.f).1
  obtain ⟨_, -, p, q⟩ := PureGeometricRepresentations.hecke_of_unr S u
  obtain ⟨β, b, p', q'⟩ := PureGeometricRepresentations.hecke_of_unr (π := AutomorphicTensorProduct.cf π.f.dual π.2) (v := v) S (fun x hx => (LocalCoefficients.wlf.laws _).unramified_dualParameter u x (Multiset.mem_of_le d.le hx))
  rw [satI, satI, Multiset.singleton_bind, Multiset.singleton_bind]
  exact p'.trans (q'.symm.trans ((congrArg sat d).trans (((LocalCoefficients.wlf.laws _).sat_dual u).trans (congrArg _ (q.trans p.symm)))))

theorem IsWeightOne.algebraic (h : IsWeightOne π) : IsLAlgebraic {motivic π} := fun ρ m τ z hz => by
  obtain rfl := Multiset.mem_singleton.1 m
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 (inf_motivic π τ ▸ hz)
  rcases h.2 τ y hy with rfl | rfl
  · exact ⟨0, by norm_num⟩
  · exact ⟨-1, by norm_num⟩

theorem half_injective : Function.Injective fun a : ℤ => 1 / 2 - (a : ℂ) := sub_right_injective.comp Int.cast_injective

theorem inf_eq {R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)} {wt e h} (exact : IsExact σ R {motivic π} wt) (hw : ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R e h) :
    π.f.inf (σ.toRingHom.comp (e.comp (algebraMap k Qb))) = h.map fun a : ℤ => 1 / 2 - (a : ℂ) := by
  have := congrArg (Multiset.map (· + (1 / 2 : ℂ))) (Hodge.inf_eq exact hw)
  rw [Multiset.singleton_bind, inf_motivic, Multiset.map_map, Multiset.map_map] at this
  refine .trans (.trans (Multiset.map_id' _).symm (Multiset.map_congr rfl fun z _ => ?_)) (this.trans (Multiset.map_congr rfl fun z _ => ?_)) <;>
    simp only [Function.comp_apply] <;> ring

theorem IsWeightOne.range {R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)} {wt e h} (one : IsWeightOne π) (exact : IsExact σ R {motivic π} wt)
    (hw : ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R e h) : ∀ a ∈ h, a = 0 ∨ a = 1 := fun a m =>
  (one.2 _ _ (Multiset.mem_of_le (inf_eq exact hw).ge (Multiset.mem_map_of_mem _ m))).imp (fun e => half_injective (e.trans (by norm_num))) fun e => half_injective (e.trans (by norm_num))

theorem st_members : St_members := fun k _ => ⟨motivic_injective, fun ℓ _ σ n R B exact all ρ mem => by
  have e : ρ = motivic (normTwist (((1 : ℤ) : ℂ) / 2) ρ) := by
    rw [motivic, LFunctionPoles.twist_twist, show ((1 : ℤ) : ℂ) / 2 + -1 / 2 = 0 by norm_num, LFunctionPoles.twist_zero]
  refine ⟨_, ⟨Factor.unit exact _ (Multiset.mem_map_of_mem _ mem), fun τ z hz => ?_⟩, e⟩
  obtain ⟨ι, rfl⟩ := (Factor.embeddings k).1 ℓ σ τ
  obtain ⟨h, hw, -⟩ := (exact.weights ι).1
  have m := Multiset.mem_map_of_mem (· + (-1 / 2 : ℂ)) hz
  replace m := Multiset.mem_of_le ((congrArg (fun x : CF k => x.f.inf _) e).trans (inf_motivic _ _)).ge m
  obtain ⟨a, ha, eq⟩ := Multiset.mem_map.1 (Multiset.mem_of_le (Hodge.inf_eq exact hw).le (Multiset.mem_bind.2 ⟨ρ, mem, m⟩))
  rcases all ι h hw a ha with rfl | rfl
  · exact .inl (by push_cast at eq; linear_combination -eq)
  · exact .inr (by push_cast at eq; linear_combination -eq)⟩

theorem matchesSystem_congr {P : Pair k ℂ} {α β : RamanujanSelberg.Pl k → Multiset ℂ} (h : α =ᶠ[cofinite] β) : MatchesSystem P α ↔ MatchesSystem P β :=
  exists_congr fun _ => and_congr_left fun _ => eventually_congr (h.mono fun v e => by rw [polynomial_eq, polynomial_eq, e])

theorem forms : Forms := fun k _ => by
  have one {f : WeightForm k} {π π'} (h : Same f π) (h' : Same f π') : π = π' := Multiset.singleton_inj.1 (Dict.isobaric_unique (h.2.trans h'.2.symm))
  have ex (f : WeightForm k) : ∃ π, Same f π ∧ π.rk = f.f.n ∧ ∀ τ, π.f.inf τ = f.l τ := by
    obtain ⟨ρ, rk, sat, inf, -⟩ := compatibilityPrerequisites_holds.dn k f.f
    refine ⟨⟨ρ.1, ρ.2.1⟩, ⟨ρ.2.2, f.sat.mono fun v h => ?_⟩, rk, fun τ => inf τ _ (f.inf τ).1⟩
    rw [satI, Multiset.singleton_bind]
    exact (sat v _ h).2
  have all {f : WeightForm k} {π} (h : Same f π) : π.rk = f.f.n ∧ ∀ τ, π.f.inf τ = f.l τ := by
    obtain ⟨π', h', a⟩ := ex f
    rwa [one h h']
  have wt {f : WeightForm k} {π} (h : Same f π) : IsWeightOne π := ⟨h.1, fun τ => ((all h).2 τ).symm ▸ (f.inf τ).2⟩
  refine ⟨fun f => existsUnique_of_exists_of_unique ((ex f).imp fun _ => And.left) fun _ _ => one, fun π => ⟨fun h => ?_, fun ⟨_, h⟩ => wt h⟩,
    fun f π h => ⟨(all h).1, (all h).2, fun P => ((matchesSystem_congr h.2).symm.trans (and_iff_right (wt h)).symm)⟩⟩
  obtain ⟨f, -, sat, inf⟩ := compatibilityPrerequisites_holds.up k ⟨π.1, π.2, h.1⟩
  refine ⟨⟨f, satI {π}, π.f.inf, (LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob {π}).mono fun v s => ?_, fun τ => ⟨inf τ, h.2 τ⟩⟩, h.1, .rfl⟩
  rw [satI, Multiset.singleton_bind]
  exact sat v (s π (Multiset.mem_singleton_self _))

omit [NumberField k] in
theorem back (ρ : MainClauses.AbelianCuspForms.GaloisGroup k →* GL (Fin n) (PadicAlgCl ℓ)) : (cohomology c ρ).comp c.autCongr.symm.toMonoidHom = dual ρ :=
  MonoidHom.ext fun g => congrArg (dual ρ) (c.autCongr.apply_symm_apply g)

theorem semisimple_of (h : MainClauses.AbelianCuspForms.Irreducible t) : IsSemisimple t.toMonoidHom := fun U st => by
  obtain rfl | rfl := h.2 U st
  · exact ⟨⊤, fun _ _ _ => trivial, isCompl_bot_top⟩
  · exact ⟨⊥, fun g v hv => by rw [(Submodule.mem_bot _).1 hv, mulVec_zero]; exact zero_mem _, isCompl_top_bot⟩

theorem polynomial_unique {v : RamanujanSelberg.Pl k} {Q Q'} (h : HasPolynomial t v Q) (h' : HasPolynomial t v Q') : Q = Q' := by
  obtain ⟨𝔓, g, max, lies, frob⟩ := Etale.exists_frobenius (AlgebraicClosure k) v
  exact ((h 𝔓 max.isPrime lies g).2 frob).symm.trans ((h' 𝔓 max.isPrime lies g).2 frob)

theorem matches_iff {Q : RamanujanSelberg.Pl k → (PadicAlgCl ℓ)[X]} (h : ∀ᶠ v in cofinite, HasPolynomial t v (Q v)) :
    Matches σ (dual t.toMonoidHom) B ↔ ∀ᶠ v in cofinite, ((Q v).map σ.toRingHom).roots = satI B v := by
  refine eventually_congr ?_
  filter_upwards [h, Dict.hecke_ae B] with v p u
  refine (and_iff_right u).trans ⟨fun e => ?_, fun e 𝔓 max lies g frob => ?_⟩
  · obtain ⟨𝔓, g, max, lies, frob⟩ := Etale.exists_frobenius (AlgebraicClosure k) v
    rw [← e 𝔓 max lies g frob, Dict.charpoly_dual_inv, (p 𝔓 max.isPrime lies g).2 frob]
  · rw [Dict.charpoly_dual_inv, (p 𝔓 max.isPrime lies g).2 frob, e]

theorem isMember {E : Type} [Field E] {P : RamanujanSelberg.Pl k → E[X]} {j : E →+* PadicAlgCl ℓ} (ss : IsSemisimple t.toMonoidHom)
    (h : ∀ᶠ v in cofinite, HasPolynomial t v ((P v).map j)) : IsMember P j (cohomology c t.toMonoidHom) := by
  have val : Continuous fun x => (dual t.toMonoidHom x).val := by
    rw [funext (DualFunctionalEquation.dual_val_eq t.toMonoidHom)]
    exact (Units.continuous_val.comp (t.continuous.comp continuous_inv)).matrix_transpose
  have cont : Continuous (dual t.toMonoidHom) := Units.continuous_iff.2 ⟨val, by
    simp only [← map_inv]
    exact val.comp continuous_inv⟩
  refine ⟨cont.comp (ReciprocityAllWeights.EtaleCohomologyOfVarieties.continuous_autCongr_symm c.symm), fun W st => ?_, h.mono fun v p 𝔔 max' lies' => ?_⟩
  · obtain ⟨W', a, b⟩ := Dict.isSemisimple_dual ss W fun g => by
      obtain ⟨g, rfl⟩ := c.autCongr.surjective g
      exact st g
    exact ⟨W', fun g => a _, b⟩
  obtain ⟨𝔓, max, lies, inert, acts⟩ := Variety.exists_prime c.symm max' lies'
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · exact (congrArg (inverseTranspose _ n) ((p 𝔓 max.isPrime lies _).1 (inert g hg))).trans (map_one _)
  · refine .trans ?_ ((Dict.charpoly_dual_inv (r := t) _).trans ((p 𝔓 max.isPrime lies _).2 (acts g _ hg)))
    rw [← map_inv]
    rfl

include c in
theorem card_eq_one (irr : MainClauses.AbelianCuspForms.Irreducible t) (geo : IsGeometric (dual t.toMonoidHom)) (m : Matches σ (dual t.toMonoidHom) B) : B.card = 1 := by
  have m' := DualFunctionalEquation.matches_dual LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal m
  have g' := DualFunctionalEquation.st_geometric k ℓ n _ geo
  rw [Dict.dual_dual] at m' g'
  exact (Multiset.card_map ..).symm.trans (((isobaricReciprocity.2 k c ℓ σ).compatible n _ _ g' (semisimple_of irr) m').2.1.1 irr)

variable (irr : MainClauses.AbelianCuspForms.Irreducible t) (one : IsWeightOne π) (m : Matches σ (dual t.toMonoidHom) {motivic π})
include irr one m

theorem geometric : IsGeometric (dual t.toMonoidHom) := DualFunctionalEquation.st_geometric k ℓ n _ (Dict.isGeometric_of_matches (semisimple_of irr) one.algebraic m)

theorem exact : ReciprocityAllWeights.GaloisAwayFromEll.IsIrreducibleGeometric (dual t.toMonoidHom) ∧ ∃ wt, IsExact σ (cohomology c t.toMonoidHom) {motivic π} wt :=
  have g := geometric irr one m
  have h := (isobaricReciprocity.2 k c ℓ σ).compatible n _ _ g (Dict.isSemisimple_dual (semisimple_of irr)) m
  ⟨⟨g.1, (h.2.1.2 rfl).2, g.2, g.3⟩, h.2.2⟩

omit irr one m

theorem st_weil : St_weil := fun k _ ℓ _ σ n t π irr one m => by
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain ⟨geo, wt, ex⟩ := exact c irr one m
  obtain ⟨w, E, _, _, j, S, P, good, int, size⟩ := FontaineMazurTheory.effectiveRepresentationsAreArithmetic k ℓ n _ geo.continuous geo.irreducible geo.ramified
    (Deligne.s_integral k c ℓ n _ geo fun ι => (ex.weights ι).1.exists.imp fun h hw => ⟨hw, fun a ha => by have := one.range ex hw a ha; omega⟩)
  have has : ∀ᶠ v in cofinite, HasPolynomial t v ((P v).map j) := S.eventually_cofinite_notMem.mono fun v out 𝔓 prime lies g => by
    have := v.isMaximal
    have max : 𝔓.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal 𝔓 v.asIdeal
    refine ⟨fun i => ?_, fun f => (Dict.charpoly_dual_inv (r := t) g).symm.trans ((good v out 𝔓 max lies).2 g f)⟩
    exact (DFunLike.congr_fun (Dict.dual_dual t.toMonoidHom) g).symm.trans ((congrArg (inverseTranspose _ n) ((good v out 𝔓 max lies).1 g i)).trans (map_one _))
  obtain rfl : w = 1 := by
    have : Infinite (RamanujanSelberg.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
    obtain ⟨v, ⟨out, e⟩, s, u⟩ := ((S.eventually_cofinite_notMem.and ((matches_iff has).1 m)).and ((LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob {motivic π}).and (norm_sat one.1))).exists
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 ((LocalLanglandsTheory.Dict.card_satake_eq_rank₄ compatibilityPrerequisites_holds.inn.glob s).trans (IsobaricReciprocityDirectSums.rank_eq m) ▸ irr.1 : 0 < (satI {motivic π} v).card)
    have a := size v out (σ.toRingHom.comp j) z (by rwa [← Polynomial.map_map, e])
    rw [u z hz, Real.sqrt_eq_rpow] at a
    have := (Real.strictMono_rpow_of_base_gt_one (Dict.one_lt_q v)).injective a
    exact Nat.cast_injective (R := ℝ) (by push_cast; linarith)
  refine ⟨E, inferInstance, inferInstance, j, P, S.eventually_cofinite_notMem.mono fun v out => ⟨int v out, fun e z hz => ?_⟩, has⟩
  rw [size v out e z hz, Real.sqrt_eq_rpow, Nat.cast_one]
  rfl

end MainClauses.ArithmeticGeometry.AbelianModularity
