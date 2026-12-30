import Gln.Results.Clauses.AutomorphicForms.Newforms.DeligneSerreComparison
import Gln.Results.Clauses.AutomorphicForms.Newforms.ArtinEulerRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Newform
open LocalLanglandsTheory WeilDeligneTheory GeneralLinearForms.MainStatements₂.Classical2
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob SphI satI)

open Polynomial in
theorem two_eq (t d : ℂ) : ∃ x y, x + y = t ∧ x * y = d ∧ two t d = {x, y} := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (t ^ 2 - 4 * d)
  obtain ⟨x, y, rfl, rfl⟩ : ∃ x y, x + y = t ∧ x * y = d := ⟨(t + r) / 2, (t - r) / 2, by ring, by linear_combination hr / 4⟩
  refine ⟨x, y, rfl, rfl, ?_⟩
  rw [two, show (X ^ 2 - C (x + y) * X + C (x * y) : ℂ[X]) = (X - C x) * (X - C y) by rw [C_add, C_mul]; ring,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero x) (X_sub_C_ne_zero y)), roots_X_sub_C, roots_X_sub_C]
  rfl

theorem eul_filter (β : Multiset ℂ) (X : ℂ) : eulerFactorPolynomial (β.filter (· ≠ 0)) X = eulerFactorPolynomial β X := by
  induction β using Multiset.induction_on with
  | empty => simp
  | cons z β ih =>
    by_cases h : z = 0
    · rw [Multiset.filter_cons_of_neg _ (by simpa using h), ih]
      simp [eulerFactorPolynomial, h]
    · rw [Multiset.filter_cons_of_pos _ (by simpa using h)]
      simp only [eulerFactorPolynomial, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
      rw [ih]

theorem eul_two (t d X : ℂ) : eulerFactorPolynomial (two t d) X = 1 - t * X + d * X ^ 2 := by
  obtain ⟨x, y, rfl, rfl, e⟩ := two_eq t d
  simp only [e, eulerFactorPolynomial, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton]
  ring

theorem exists_segments {q : ℝ} (lt : 1 < q) {β : Multiset ℂ} (h : ∀ z ∈ β, ∃ m : ℕ, ‖z‖ = q ^ (-(m : ℝ) / 2)) :
    ∃ a : Multiset (ℂ × ℕ), (∀ y ∈ a, ‖y.1‖ = 1) ∧ ∀ s, euler q a s = eulerFactorPolynomial β ((q : ℂ) ^ (-s)) := by
  choose! m hm using h
  have pos : 0 < q := one_pos.trans lt
  refine ⟨β.map fun z => (z * (q : ℂ) ^ ((m z : ℂ) / 2), m z), fun y mem => ?_, fun s => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 mem
    rw [norm_mul, hm z hz, norm_cpow_eq_rpow_re_of_pos pos, ← Real.rpow_add pos]
    simp [neg_div]
  · rw [euler, Multiset.map_map, eulerFactorPolynomial]
    refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
    simp only [Function.comp_apply]
    rw [mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.2 pos.ne')]
    congr 3
    ring

theorem glue (G : LanglandsGroup) (fr : Free) (O : GeneralLinearForms.MainStatements₂.OverField ℚ) (lev : St_level) (dual : St_dual) : LocalGlobal := by
  refine ⟨⟨⊥, NumberField.of_ringEquiv ℚ _ (IntermediateField.botEquiv ℚ _).symm.toRingEquiv, ⟨(IntermediateField.botEquiv ℚ _).toRingEquiv⟩⟩,
    fun _ _ _ _ _ => fr.newforms.atkinLehner.normal, ?_⟩
  rintro k _ ⟨σ⟩ κ N χ f b e η h
  have one : OnePlace k := ⟨nm_prime_and_mem_asIdeal σ, nm_injective₂ σ⟩
  obtain ⟨ρ, att, -⟩ := fr.correspondence.forth κ N χ f b e η h
  obtain ⟨-, φ, ad, -⟩ := att.vector
  obtain ⟨π₀, r0, sat0, inf0, -⟩ := compatibilityPrerequisites_holds.dn ℚ ⟨2, two_pos, φ, ad.cusp⟩
  obtain ⟨pl, hpl, tr⟩ := RamanujanSelberg.tr k ℚ σ
  obtain ⟨π', r1, inf1, loc1⟩ := tr π₀
  have nmE (w) : nm (pl w) = nm w :=
    (span_eq_and_nm_eq σ (nm_prime_and_mem_asIdeal (.refl ℚ) w).1 ((hpl w _).2 (by rw [map_natCast]; exact (nm_prime_and_mem_asIdeal (.refl ℚ) w).2))).2
  have qE (w) : RamanujanSelberg.q (pl w) = RamanujanSelberg.q w := congrArg Nat.cast (nmE w)
  let π : CF k := ⟨π'.1, π'.2.1⟩
  have u : AutomorphicTensorProduct.Unit {π} := fun _ m => Multiset.mem_singleton.1 m ▸ π'.2.2
  have good : ∀ᶠ v in cofinite, SphI {π} v ∧ satI {π} v = two (b (nm v)) (χ (nm v)) := by
    have : ∀ᶠ p : ℕ in cofinite, ¬p ∣ N := (Set.finite_le_nat N).subset fun p m => Nat.le_of_dvd h.pos (not_not.1 m)
    filter_upwards [(nm_injective₂ σ).tendsto_cofinite.eventually this] with v no
    obtain ⟨w, rfl⟩ := pl.surjective v
    rw [nmE] at no ⊢
    have s := sat0 w _ ((ad.sat w _ no).2 rfl)
    refine ⟨fun _ m => Multiset.mem_singleton.1 m ▸ (loc1 w).1.2 s.1, (Multiset.singleton_bind _ _).trans (((loc1 w).2.1 s.1).trans s.2)⟩
  have only (A : Isob k) (uA : AutomorphicTensorProduct.Unit A) (ae : ∀ᶠ v in cofinite, satI A v = two (b (nm v)) (χ (nm v))) : A = {π} :=
    compatibilityPrerequisites_holds.inn.smo k A {π} uA u ((ae.and good).mono fun v m => m.1.trans m.2.2.symm)
  have loc := ((s_local s_chars s_bridge compatibilityPrerequisites_holds k).2 _ u).2
  have ex (v : AutomorphicTensorProduct.Pl k) := exists_segments (Div.one_lt_q v) (β := roots χ b (nm v)) (by
    obtain ⟨w, rfl⟩ := pl.surjective v
    rw [nmE, qE, ← (att.finite w).1]
    exact (O.ramanujan.1 ρ).finite w)
  choose a unit ha using ex
  obtain ⟨⟨Λ, c1, c2⟩, -⟩ := att.completion
  have norm : ‖sign κ e η‖ = 1 := by simp [sign, h.fricke.1]
  have level : GeneralLinearForms.MainStatements₂.Isobaric.level {ρ} = N := by
    rw [← prod_level (.refl ℚ) h.pos]
    simp [GeneralLinearForms.MainStatements₂.Isobaric.level, GeneralLinearForms.MainStatements₂.Isobaric.conductor, fun w => (att.finite w).2]
  have c : Completes (fun v => euler (RamanujanSelberg.q v) (a v)) (κ.shifts e 1) 0 N (sign κ e η) Λ := by
    refine ⟨c1.shifts.2, Nat.cast_pos.2 h.pos, norm, c2.1, c2.2.1, fun s hs => pl.hasProd_iff.1 ?_⟩
    have := c1.euler s hs
    rw [level] at this
    convert this using 2 with w
    show (euler (RamanujanSelberg.q (pl w)) (a (pl w)) s)⁻¹ = _
    rw [ha, nmE, qE, ← (att.finite w).1, GeneralLinearForms.MainStatements₂.Isobaric.roots, Multiset.singleton_bind]
    rfl
  have eq := compare G one u c (fun z => by have := c1.zeros 0 (congrFun z 0); norm_num at this) unit (good.mono fun v m => funext fun s => by
    rw [(((loc v).2.2.2.2 m.1).2 s).1, ha, roots, eul_filter, m.2, euler, Multiset.map_map, eulerFactorPolynomial]
    simp)
  obtain ⟨ae, -, root⟩ := (ofInterface G).2.rootNumber k _ u
  obtain ⟨gamma, eps⟩ := root _ _ _ _ _ (eq ▸ c)
  have same : ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, roots χ b (nm v) = two (b (nm v)) (χ (nm v)) := good.mono fun v m =>
    Multiset.filter_eq_self.2 fun z hz e0 => ((loc v).2.2.2.2 m.1).1 (by rw [m.2, ← e0]; exact hz)
  refine ⟨π, fun A => ⟨fun m => only A m.1 (m.2.mono fun _ => And.right), fun m => m ▸ ⟨u, good⟩⟩, r1.trans r0, fun τ => ?_,
    G.elim fun D hD => (((localGlobal.2 D hD).2.1 k).1 _ u).elim fun _ m => ⟨m.2.temperedFin, m.2.temperedInf⟩, fun v s => ?_, gamma.symm,
    lev k ⟨σ⟩ one π N _ π'.2.2 h.pos (norm_ne_zero_iff.1 (norm.trans_ne one_ne_zero)) ae eps, ⟨ae, eps⟩,
    ⟨Λ, by rw [← gamma, ← eq]; exact c, c1.zeros⟩, fun m => ?_, fr.newforms.toArtin κ N χ f b e η h,
    fun E _ _ _ r m => dual k ⟨σ⟩ one _ (roots χ b) (fun B uB s => only B uB ((s.and same).mono fun v m => m.1.trans m.2)) (same.mono fun v m => ?_) E r _ m.1⟩
  · have := (inf1 (τ.comp σ.symm)).trans (inf0 _ _ ((ad.inf _ _).2 rfl))
    rwa [show (τ.comp (σ.symm : ℚ →+* k)).comp (σ : k →+* ℚ) = τ from RingHom.ext fun x => congrArg τ (σ.symm_apply_apply x)] at this
  · rw [← congrFun eq v, ha, roots, eul_filter, eul_two]
    rfl
  · obtain ⟨E, _, _, _, r, -, -, art, -⟩ := fr.newforms.toArtin κ N χ f b e η h m
    refine ⟨_, Nat.card_pos, fun p hp => ⟨pow_card art hp, ?_⟩⟩
    obtain ⟨x, y, sum, -, e⟩ := two_eq (b p) (χ p)
    have int (z) (hz : z ∈ two (b p) (χ p)) : IsIntegral ℤ z := by
      by_cases z0 : z = 0
      · exact z0 ▸ isIntegral_zero
      · exact .of_pow Nat.card_pos ((pow_card art hp z (Multiset.mem_filter.2 ⟨hz, z0⟩)).symm ▸ isIntegral_one)
    rw [← sum]
    exact (int x (by simp [e])).add (int y (by simp [e]))
  · obtain ⟨x, y, -, -, e⟩ := two_eq (b (nm v)) (χ (nm v))
    rw [m, e]
    rfl

end MainClauses.ArithmeticGeometry.Newform
