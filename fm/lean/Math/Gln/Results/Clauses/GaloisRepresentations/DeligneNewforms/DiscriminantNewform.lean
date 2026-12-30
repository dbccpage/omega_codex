import Gln.Results.Clauses.GaloisRepresentations.DeligneNewforms.CuspFormToNewform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Deligne
open LocalLanglandsTheory WeilDeligneTheory GeneralLinearForms.MainStatements₂.Classical2 MainClauses.ArithmeticGeometry.Newform
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob SphI satI)

theorem inf_eq (f g : RamanujanSelberg.Form ℚ) (ae : ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v f.φ a ∧ RamanujanSelberg.Sat v g.φ a) {τ l l'} (h : RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l) (h' : RamanujanSelberg.HasInfinitesimalCharacter τ g.φ l') : l = l' := by
  obtain ⟨k, _, ⟨σ⟩⟩ : ∃ (k : Fld) (_ : NumberField k), Nonempty (k ≃+* ℚ) :=
    ⟨⊥, NumberField.of_ringEquiv ℚ _ (IntermediateField.botEquiv ℚ _).symm.toRingEquiv, ⟨(IntermediateField.botEquiv ℚ _).toRingEquiv⟩⟩
  obtain ⟨x₀, -, s0, i0, -⟩ := compatibilityPrerequisites_holds.dn ℚ f
  obtain ⟨y₀, -, t0, j0, -⟩ := compatibilityPrerequisites_holds.dn ℚ g
  obtain ⟨pl, -, tr⟩ := RamanujanSelberg.tr k ℚ σ
  obtain ⟨x', -, i1, s1⟩ := tr x₀
  obtain ⟨y', -, j1, t1⟩ := tr y₀
  let x : CF k := ⟨x'.1, x'.2.1⟩
  let y : CF k := ⟨y'.1, y'.2.1⟩
  have e : ({x} : Isob k) = {y} := compatibilityPrerequisites_holds.inn.smo k {x} {y} (fun _ m => Multiset.mem_singleton.1 m ▸ x'.2.2) (fun _ m => Multiset.mem_singleton.1 m ▸ y'.2.2) (by
    filter_upwards [pl.symm.injective.tendsto_cofinite.eventually ae] with v m
    obtain ⟨w, rfl⟩ := pl.surjective v
    rw [pl.symm_apply_apply] at m
    obtain ⟨a, s, t⟩ := m
    exact ((Multiset.singleton_bind _ _).trans (((s1 w).2.1 (s0 w a s).1).trans (s0 w a s).2)).trans
      ((Multiset.singleton_bind _ _).trans (((t1 w).2.1 (t0 w a t).1).trans (t0 w a t).2)).symm)
  have e1 : x = y := Multiset.singleton_inj.1 e
  have e2 : x'.1 = y'.1 := congrArg (fun z : CF k => z.1) e1
  have e' : x' = y' := Subtype.ext e2
  rw [← i0 τ l h, ← j0 τ l' h', ← i1, ← j1, e']

theorem s_example : St_example := by
  have O := (GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).1.fields ℚ
  obtain ⟨φ, ad⟩ := (GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).2.free.classical.discriminant.adelic
  have no (v : RamanujanSelberg.Pl ℚ) : ¬nm v ∣ 1 := (nm_prime_and_mem_asIdeal (.refl ℚ) v).1.not_dvd_one
  obtain ⟨ρ, r, sat⟩ := exists_cusp O ⟨2, two_pos, φ, ad.cusp⟩ (.of_forall fun v => ⟨_, (ad.sat v _ (no v)).2 rfl⟩)
  have inv := O.foundations.invariants ρ
  obtain ⟨N, χ, f, b, η, h, -⟩ := (GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).2.free.classical.correspondence.evenWeight ρ 11 r ⟨1, one_pos, sat.mono fun v s => by
      obtain ⟨x, y, -, pr, e⟩ := two_eq (tau₀ (nm v)) ((1 : DirichletCharacter ℂ 1) (nm v))
      rw [(ad.sat v _ (no v)).1 s, e, pow_one, Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton, pr,
        Subsingleton.elim ((nm v : ℕ) : ZMod 1) 1, map_one]⟩ (by decide) fun τ => by
    obtain ⟨ψ, m, i⟩ := (inv.infinite τ _).2 rfl
    have c : RamanujanSelberg.IsCuspForm ψ := (show ψ ∈ GeneralLinearForms.MainStatements₂.generated ψ by rw [ρ.generates ψ m.1]; exact m.1).1
    refine (inf_eq ⟨ρ.n, ρ.pos, ψ, c⟩ ⟨2, two_pos, φ, ad.cusp⟩ ((sat.and m.2.1).mono ?_) i ((ad.inf τ _).2 rfl)).trans (by norm_num)
    rintro v ⟨s, a, t⟩
    exact ⟨a, t, ((inv.satake v a).1 ⟨ψ, m, t⟩).2 ▸ s⟩
  exact ⟨N, χ, f, b, η, h⟩

end MainClauses.ArithmeticGeometry.Deligne
