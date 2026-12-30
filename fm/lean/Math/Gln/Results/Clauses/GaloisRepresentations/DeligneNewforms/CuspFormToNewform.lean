import Gln.Results.Clauses.GaloisRepresentations.DeligneNewforms.Steps
import Gln.Results.Clauses.AutomorphicForms.Newforms.Assembly
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Theorem
import Gln.GaussianModel.RankTwo.CombinedTheorems

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Deligne
open LocalLanglandsTheory WeilDeligneTheory GeneralLinearForms.MainStatements₂.Classical2 MainClauses.ArithmeticGeometry.Newform
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob SphI satI)

theorem exists_cusp (O : GeneralLinearForms.MainStatements₂.OverField ℚ) (f : RamanujanSelberg.Form ℚ) (eig : GeneralLinearForms.MainStatements₂.IsEigen f.φ) :
    ∃ ρ : GeneralLinearForms.MainStatements₂.CuspidalRep ℚ, ρ.n = f.n ∧ ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (ρ.roots v) := by
  obtain ⟨e1, -, e2⟩ := O.foundations.eigenforms f
  let ρ : GeneralLinearForms.MainStatements₂.CuspidalRep ℚ := ⟨f.n, f.2, GeneralLinearForms.MainStatements₂.generated f.φ, ⟨_, e1⟩, e2 eig⟩
  have inv := O.foundations.invariants ρ
  obtain ⟨ψ, m, -⟩ := inv.newform
  refine ⟨ρ, rfl, (((GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).2.free.spectrum.strong ℚ f.n f.φ ψ f.2 e1.1 m.1.1 eig m.2.1).2 (e2 eig ψ m.1).symm).mono ?_⟩
  rintro v ⟨a, s, t⟩
  rw [((inv.satake v a).1 ⟨ψ, m, t⟩).2]
  exact s

theorem s_back : St_back := by
  have G : LanglandsGroup := Collection.Top.langlandsGroup.2.1.imp fun _ => And.left
  have O := (GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).1.fields ℚ
  have An := ((GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).2.fields ℚ).analytic
  rintro k _ ⟨σ⟩ π κ e hu rk ⟨m, m0, ord⟩ he sh
  have one : OnePlace k := ⟨nm_prime_and_mem_asIdeal σ, nm_injective₂ σ⟩
  have u : AutomorphicTensorProduct.Unit {π} := fun _ m => Multiset.mem_singleton.1 m ▸ hu
  obtain ⟨cof, loc⟩ := (s_local s_chars s_bridge compatibilityPrerequisites_holds k).2 _ u
  obtain ⟨pl, hpl, tr⟩ := RamanujanSelberg.tr ℚ k σ.symm
  obtain ⟨π₀, r0, -, loc0⟩ := tr ⟨π.1, π.2, hu⟩
  obtain ⟨φ, r1, sat1, -⟩ := compatibilityPrerequisites_holds.up ℚ π₀
  obtain ⟨π₁, -, sat2, -⟩ := compatibilityPrerequisites_holds.dn ℚ φ
  have nmE (v) : nm (pl v) = nm v :=
    (span_eq_and_nm_eq (.refl ℚ) (nm_prime_and_mem_asIdeal σ v).1 ((hpl v _).2 (by rw [map_natCast]; exact (nm_prime_and_mem_asIdeal σ v).2))).2
  have qE (v) : RamanujanSelberg.q (pl v) = RamanujanSelberg.q v := congrArg Nat.cast (nmE v)
  have move {p : RamanujanSelberg.Pl ℚ → Prop} (h : ∀ᶠ v in cofinite, p (pl v)) : ∀ᶠ w in cofinite, p w :=
    (pl.symm.injective.tendsto_cofinite.eventually h).mono fun w t => by rwa [pl.apply_symm_apply] at t
  have sat : ∀ᶠ v in cofinite, SphI {π} v ∧ RamanujanSelberg.Sat (pl v) φ.φ (satI {π} v) := cof.mono fun v c => ⟨c.2, by
    have s := c.2 π (Multiset.mem_singleton_self _)
    have t := sat1 _ ((loc0 v).1.2 s)
    have e : satI {π} v = RamanujanSelberg.satR π₀.1.2 (pl v) := (Multiset.singleton_bind _ _).trans ((loc0 v).2.1 s).symm
    rwa [e]⟩
  obtain ⟨ρ, r2, sat3⟩ := exists_cusp O φ (move (sat.mono fun v t => ⟨_, t.2⟩))
  have good : ∀ᶠ v in cofinite, SphI {π} v ∧ satI {π} v = ρ.roots (pl v) :=
    (sat.and (pl.injective.tendsto_cofinite.eventually sat3)).mono fun v t => ⟨t.1.1, (sat2 _ _ t.1.2).2.symm.trans (sat2 _ _ t.2).2⟩
  have ex (v : AutomorphicTensorProduct.Pl k) := exists_segments (Div.one_lt_q v) (β := ρ.roots (pl v)) (by
    rw [← qE]
    exact (O.ramanujan.1 ρ).finite _)
  choose a unit ha using ex
  obtain ⟨μ, T, Λ, c1, -⟩ := O.riemann.completion {ρ}
  obtain ⟨ε, fe, iff, -⟩ := An.equation _ _ _ _ c1
  have H := (iff _ _ _).2 ⟨rfl, rfl, rfl⟩
  obtain ⟨-, _, off⟩ := An.completion _ _ _ _ c1
  have c : Completes (fun v => euler (RamanujanSelberg.q v) (a v)) μ T (GeneralLinearForms.MainStatements₂.Isobaric.level {ρ}) ε Λ := by
    refine ⟨c1.shifts.2, H.pos, H.norm, (off ∅).2.1, fe, fun s hs => ?_⟩
    have := pl.hasProd_iff.2 (c1.euler s hs)
    convert this using 2 with v
    show (euler (RamanujanSelberg.q v) (a v) s)⁻¹ = (eulerFactorPolynomial (GeneralLinearForms.MainStatements₂.Isobaric.roots {ρ} (pl v)) (GeneralLinearForms.SatakeSystemBackground.qs (pl v) s))⁻¹
    rw [ha, ← qE, GeneralLinearForms.MainStatements₂.Isobaric.roots, Multiset.singleton_bind]
    rfl
  have eq := compare G one u c (fun z => by have := c1.zeros 0 (congrFun z 0); norm_num at this) unit (good.mono fun v m => funext fun s => by
    rw [(((loc v).2.2.2.2 m.1).2 s).1, ha, m.2, euler, Multiset.map_map, eulerFactorPolynomial]
    simp)
  obtain ⟨-, -, root⟩ := (ofInterface G).2.rootNumber k _ u
  obtain ⟨gamma, -⟩ := root _ _ _ _ _ (eq ▸ c)
  obtain ⟨N, χ, f, b, η, h, att⟩ := (GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).2.free.classical.correspondence.back ρ κ e T Λ (r2.trans (r1.trans (r0.trans rk)))
    ⟨m, m0, move ((good.and ord).mono fun v t => by rw [← t.1.2]; exact t.2)⟩ he (by rw [← sh, ← gamma]; exact c1)
  refine ⟨N, χ, f, b, η, h, u, ?_⟩
  have : ∀ᶠ p : ℕ in cofinite, ¬p ∣ N := (Set.finite_le_nat N).subset fun p m => Nat.le_of_dvd h.pos (not_not.1 m)
  filter_upwards [good, (nm_injective₂ σ).tendsto_cofinite.eventually this] with v t no
  refine ⟨t.1, t.2.trans ?_⟩
  rw [(att.finite _).1, nmE, roots]
  refine Multiset.filter_eq_self.2 fun z hz z0 => ?_
  have ne : χ (nm v) ≠ 0 := (((ZMod.isUnit_prime_iff_not_dvd (nm_prime_and_mem_asIdeal σ v).1).2 no).map χ).ne_zero
  obtain ⟨x, y, -, pr, e⟩ := two_eq (b (nm v)) (χ (nm v))
  rw [e, z0] at hz
  rw [← pr] at ne
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> simp at ne

end MainClauses.ArithmeticGeometry.Deligne
