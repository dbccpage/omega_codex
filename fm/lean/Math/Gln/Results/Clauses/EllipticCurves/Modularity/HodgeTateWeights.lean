import Gln.Results.Clauses.EllipticCurves.Modularity.Steps
import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.SatakeFromPointCounts
import Gln.Results.Clauses.LFunctions.SerreFactors.InvolutionsAndEmbeddings
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Theorem
import Gln.GaussianModel.RankTwo.CombinedTheorems

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open NumberField Polynomial Filter GeneralLinearForms.MainStatements₂

namespace MainClauses.ArithmeticGeometry.Elliptic

theorem roots_pair (x y : ℂ) : (X ^ 2 - C (x + y) * X + C (x * y) : ℂ[X]).roots = {x, y} := by
  rw [show (X ^ 2 - C (x + y) * X + C (x * y) : ℂ[X]) = (X - C x) * (X - C y) by rw [C_add, C_mul]; ring,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero x) (X_sub_C_ne_zero y)), roots_X_sub_C, roots_X_sub_C]
  rfl

theorem roots_scaled {a : ℤ} {q : ℕ} (pos : 0 < q) {x y : ℂ} (prod : x * y = 1) (sum : ((√(q : ℝ) : ℝ) : ℂ) * (x + y) = a) :
    ((X ^ 2 - C a * X + C (q : ℤ) : ℤ[X]).aroots ℂ).map (fun z => ((q : ℝ) : ℂ) ^ (-(((1 : ℤ) : ℂ) / 2)) * z) = {x, y} := by
  have q0 : (0 : ℝ) < q := Nat.cast_pos.2 pos
  have sq : ((√(q : ℝ) : ℝ) : ℂ) * (√(q : ℝ) : ℝ) = q := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt q0.le, Complex.ofReal_natCast]
  have pow : ((q : ℝ) : ℂ) ^ (-(((1 : ℤ) : ℂ) / 2)) = ((√(q : ℝ) : ℝ) : ℂ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow q0.le, Complex.cpow_neg]
    norm_num
  have ne : ((√(q : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 q0).ne'
  generalize ((√(q : ℝ) : ℝ) : ℂ) = r at *
  have := roots_pair (r * x) (r * y)
  rw [show r * x + r * y = a by rw [← sum]; ring, show r * x * (r * y) = q by linear_combination (r * r) * prod + sq] at this
  rw [pow, aroots_def, show (X ^ 2 - C a * X + C (q : ℤ) : ℤ[X]).map (algebraMap ℤ ℂ) = X ^ 2 - C (a : ℂ) * X + C (q : ℂ) by simp, this]
  simp [ne]

variable {k : CharactersWithLocalConditions.Fld} [NumberField k]

theorem exists_unitary (U : RamanujanSelberg.Dn) (O : OverField k) (P : Isobaric k) (τ : k →+* ℂ) : ∃ B : AutomorphicTensorProduct.Isob k, AutomorphicTensorProduct.Unit B ∧ B.card = P.card ∧
    (∀ᶠ v in cofinite, AutomorphicTensorProduct.satI B v = P.roots v) ∧ (B.bind fun π => π.f.inf τ) = P.exponents τ := by
  have each (π : CuspidalRep k) : ∃ ρ : AutomorphicTensorProduct.CF k, ρ.f.Unitary ∧ (∀ᶠ v in cofinite, AutomorphicTensorProduct.sat (ρ.f.loc v) = π.roots v) ∧ ρ.f.inf τ = π.exponents τ := by
    have inv := O.foundations.invariants π
    obtain ⟨φ, mem, inf⟩ := (inv.infinite τ _).2 rfl
    have cusp : RamanujanSelberg.IsCuspForm φ := ((π.generates φ mem.1).ge mem.1).1
    obtain ⟨ρ, -, sat, inf', -⟩ := U k ⟨π.n, π.pos, φ, cusp⟩
    refine ⟨⟨ρ.1, ρ.2.1⟩, ρ.2.2, ?_, inf' τ _ inf⟩
    filter_upwards [mem.2.1] with v ⟨a, ha⟩
    rw [((inv.satake v a).1 ⟨φ, mem, ha⟩).2, ← (sat v a ha).2]
    rfl
  choose ρ unit sat inf using each
  refine ⟨P.map ρ, fun π hπ => ?_, Multiset.card_map .., ?_, ?_⟩
  · obtain ⟨π, -, rfl⟩ := Multiset.mem_map.1 hπ
    exact unit π
  · filter_upwards [Hodge.eventually_members P sat] with v hv
    rw [AutomorphicTensorProduct.satI, Multiset.bind_map, Isobaric.roots]
    exact Multiset.bind_congr hv
  · rw [Multiset.bind_map, Isobaric.exponents]
    exact Multiset.bind_congr fun π _ => inf π

theorem eventually_satI_twist (I : AutomorphicTensorProduct.In) (A : AutomorphicTensorProduct.Isob k) (w : ℤ) : ∀ᶠ v in cofinite,
    AutomorphicTensorProduct.satI (Factor.twist A w) v = (AutomorphicTensorProduct.satI A v).map fun z => (SymplecticTransfer.qv v : ℂ) ^ (-((w : ℂ) / 2)) * z := by
  filter_upwards [LocalLanglandsTheory.Dict.sph_ae I.glob A, LocalLanglandsTheory.Dict.sph_ae I.glob (Factor.twist A w)] with v s s'
  rw [AutomorphicTensorProduct.satI, AutomorphicTensorProduct.satI, Factor.twist, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun π mem => AutomorphicTensorProduct.sat_twAbs I π.2 _ (s π mem) (s' _ (Multiset.mem_map_of_mem _ mem))

theorem hodge_of (I : AutomorphicTensorProduct.In) (U : RamanujanSelberg.Dn) (edition : GeneralLinearForms.MainStatements₂.Result ∧ AllFieldsComplements) : St_hodge := by
  intro k _ W _ ℓ _ σ R A exact good
  have O := edition.1.fields k
  have key (P : Isobaric k) (h : ∀ᶠ v in cofinite, ∃ x y, P.roots v = {x, y} ∧ x * y = 1 ∧ ((√(TotallyRealModularity.q v : ℝ) : ℝ) : ℂ) * (x + y) = TotallyRealModularity.a W v) (τ : k →+* ℂ) :
      A.card = P.card ∧ ((Factor.twist A 1).bind fun π => π.f.inf τ) = P.exponents τ := by
    obtain ⟨B, unit, card, sat, inf⟩ := exists_unitary U O P τ
    obtain rfl : B = Factor.twist A 1 := I.smo k _ _ unit (Factor.unit exact) (by
      filter_upwards [h, sat, good, eventually_satI_twist I A 1] with v ⟨x, y, e, prod, sum⟩ e₁ e₂ e₃
      rw [e₁, e₃, e₂.2, e]
      exact (roots_scaled (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)) prod sum).symm)
    exact ⟨(Multiset.card_map ..).symm.trans card, inf⟩
  refine ⟨fun τ => ?_, fun no => ?_⟩
  · obtain ⟨P, roots, -, inf, -⟩ := (edition.2.fields k).classical.elliptic W
    have e := (key P (roots.mono fun v m => ?_) τ).2
    · have e' : ((Factor.twist A 1).bind fun π => π.f.inf τ) = AutomorphicRepresentationsGL.pz (BaseChangeAndInduction.pE (Factor.twist A 1) τ) :=
        (Multiset.bind_congr fun π _ => ReciprocityAllWeights.GaloisAwayFromEll.infinitesimalCharacter_eq_of_archimedeanParameter ..).trans (Multiset.map_bind ..).symm
      rw [e', (Factor.pE_twist_eq_map_hodge Factor.embeddings exact τ).1, inf, AutomorphicRepresentationsGL.pz, Multiset.map_map] at e
      refine Multiset.map_injective (f := fun b : ℤ => 1 / 2 - (b : ℂ)) (sub_right_injective.comp Int.cast_injective) ?_
      refine .trans (Multiset.map_congr rfl fun b _ => ?_) (e.trans ?_)
      · simp only [Function.comp_apply]
        push_cast
        ring
      · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
        norm_num
    · have ne : Classical2.rt (Classical2.nm v) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)))).ne'
      generalize e : Classical2.trace W v / Classical2.rt (Classical2.nm v) = t at m
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (t ^ 2 - 4)
      obtain ⟨x, y, rfl, prod⟩ : ∃ x y, x + y = t ∧ x * y = 1 := ⟨(t + r) / 2, (t - r) / 2, by ring, by linear_combination hr / 4⟩
      refine ⟨x, y, m.trans (prod ▸ roots_pair x y), prod, ?_⟩
      rw [← e]
      exact mul_div_cancel₀ _ ne
  · obtain ⟨π, two, -, sat⟩ := (edition.2.fields k).elliptic.cuspidal W (.inr no)
    refine (key {π} ?_ (Classical.arbitrary _)).1
    filter_upwards [sat, Hodge.eventually_roots O {π}] with v ⟨a, ⟨_, e⟩, prod, sum⟩ ⟨card, _⟩
    obtain ⟨x, y, rfl⟩ : ∃ x y, a = {x, y} := Multiset.card_eq_two.1 (by rw [← e, card, Isobaric.rank, Multiset.map_singleton, Multiset.sum_singleton, two])
    refine ⟨x, y, e, by simpa using prod, ?_⟩
    rw [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at sum
    exact sum

theorem st_hodge : St_hodge := hodge_of LocalLanglandsTheory.compatibilityPrerequisites_holds.inn LocalLanglandsTheory.compatibilityPrerequisites_holds.dn (theorem_and_complements_of_transfers Collection.Top.transfers)

end MainClauses.ArithmeticGeometry.Elliptic
