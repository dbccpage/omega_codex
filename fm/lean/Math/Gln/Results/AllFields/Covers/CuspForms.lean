import Gln.Results.AllFields.Covers.Duals
import Gln.Results.Clauses.GaloisRepresentations.Covers.EveryPlaceMain
import Gln.Results.Clauses.NumberFields.ReciprocityModels.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix GaussianFoundations LanglandsGroupTheory

noncomputable section
namespace MainClauses.ArithmeticGeometry.AllSums.Cover
open LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob cf)
open CoverRepresentations.CoverEveryPlace (move satake)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} {D : Datum} {f : D.Z ≃ₜ* Z} {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F]
  {σ : k ≃+* F} {Λ : Labels N F} {y : D.Z}

theorem composite {pos i} (g : Given D pos) (fr : ∀ᶠ v in cofinite, ∃ u, Λ.IsFrob v u) (C : CoverRepresentations.CoverEveryPlace.Composite D f σ Λ y i) : Composite D f σ Λ y := by
  have d {n} {A : Isob k} {ρ : Λ.group →ₜ* GL (Fin n) ℂ} : IsDual D f y A ρ ↔ IsParameter A (dualAlong₂ (move C.group) ρ) :=
    ⟨fun ⟨r, p, e⟩ => (ContinuousMonoidHom.ext fun z => Units.ext ((e z _ rfl).trans (dualAlong_val₂ (move C.group) ρ z).symm) : r = _) ▸ p,
      fun p => ⟨_, p, fun z u e => (Subtype.ext e : u = move C.group z) ▸ dualAlong_val₂ (move C.group) ρ z⟩⟩
  exact ⟨fun n ρ s => by simpa only [d] using sum (move C.group) g s, fun A => by simpa only [d] using representation (move C.group) g A,
    fun n A ρ p => cuspidal _ g (d.1 p), fun n A ρ => d.trans (eigenvalues _ g σ (fun n A ρ p => ((C.eigenvalues n A ρ).1
      ⟨_, p, fun z u e => (Subtype.ext e : u = move C.group z) ▸ CoverRepresentations.dualAlong_val (move C.group) ρ z⟩).2) fr ρ)⟩

variable (σ) in
theorem forms : ∃ rec, Model.Forms rec σ := by
  obtain ⟨a, ε, rec, l⟩ := models.2.1.2.2.1
  have h := (models.2.2.2.2 a ε rec l).1
  exact ⟨rec, (@h k _ F _ _ σ).1⟩

theorem cuspForms (fr : ∀ᶠ v in cofinite, ∃ u, Λ.IsFrob v u) (C : Composite D f σ Λ y) (n : ℕ) : CuspForms Λ n := by
  obtain ⟨rec, M⟩ := forms σ
  have key {n} (h : 0 < n) {π₀ : AutomorphicRepresentationsGL.Cusp k (Fin n)} {π : AutomorphicRepresentation.Rep F n} (c : Model.Carries σ π₀ π) (ρ : Λ.group →ₜ* GL (Fin n) ℂ) :
      IsSemisimple ρ.toMonoidHom ∧ Matches π ρ ↔ IsDual D f y {cf π₀ h} ρ := by
    have s := (M.cuspidal n h π₀ π c).satake
    have e (v) : satake σ {cf π₀ h} v = AutomorphicTensorProduct.sat (π₀.loc (AutomorphicRepresentationsGL.plE σ v)) := Multiset.singleton_bind _ _
    refine .trans (and_congr_right fun _ => ⟨?_, fun b => ⟨_, ?_, b⟩⟩) (C.eigenvalues n _ ρ).symm
    · rintro ⟨α, a, b⟩
      filter_upwards [a, b] with v a b u j
      exact (b u j).trans (((e v).trans ((s v _).1 a).2).symm)
    · filter_upwards [(CoverRepresentations.ae σ).2 (LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob {cf π₀ h})] with v a
      exact (s v _).2 ⟨a _ (Multiset.mem_singleton_self _), (e v).symm⟩
  have rep (A : Isob k) (n) (e : AutomorphicTensorProduct.rank A = n) : ∃ ρ : Λ.group →ₜ* GL (Fin n) ℂ, ∀ ρ', IsDual D f y A ρ' ↔ ∃ a, ∀ u, ρ' u = a * ρ u * a⁻¹ := by
    subst e
    exact C.representation A
  refine ⟨fr, fun π c => ?_, fun ρ i => ?_⟩
  · obtain ⟨π₀, a, -⟩ := (M.bijection n).2 π c
    obtain ⟨ρ, t⟩ := rep {cf π₀ c.1} n (by simp [AutomorphicTensorProduct.rank])
    have q := (C.cuspidal n _ ρ ((t ρ).2 ⟨1, fun _ => by simp⟩)).2
    exact ⟨ρ, q.1.1 rfl, fun ρ' => (key c.1 a ρ').trans (t ρ'), (M.cuspidal n c.1 π₀ π a).unitary.trans
      (.trans ⟨Pairs.unit (π := cf π₀ c.1), fun u => u _ (Multiset.mem_singleton_self _)⟩ q.2)⟩
  · have s := semisimple i
    obtain ⟨A, p, one⟩ := C.sum n ρ s
    have q := C.cuspidal n A ρ p
    obtain ⟨⟨⟨d, π₀⟩, h⟩, rfl⟩ := Multiset.card_eq_one.1 (q.2.1.2 i)
    obtain rfl : n = d := q.1.symm.trans (by simp [AutomorphicTensorProduct.rank])
    obtain ⟨π, a, u⟩ := (M.bijection n).1 h π₀
    refine ⟨π, ⟨(M.cuspidal n h π₀ π a).cuspidal, ((key h a ρ).2 p).2⟩, fun π' b => u π' ?_⟩
    obtain ⟨π₁, a', -⟩ := (M.bijection n).2 π' b.1
    obtain rfl : π₁ = π₀ := eq_of_heq (Sigma.mk.inj (congrArg Subtype.val (Multiset.singleton_inj.1 (one _ ((key h a' ρ).1 ⟨s, b.2⟩))))).2
    exact a'

end MainClauses.ArithmeticGeometry.AllSums.Cover

open MainClauses.ArithmeticGeometry.AllSums Cover in
theorem MainClauses.ArithmeticGeometry.AllSums.s_covers : St_covers := fun G => by
  obtain ⟨O, -, E, -, R⟩ := CoverRepresentations.CoverEveryPlace.result
  refine ⟨fun F _ _ n pos x => ?_, fun L _ Θ Z N F _ _ Λ => ⟨fun a b n => ?_, fun D f h c ⟨_, _, e⟩ k _ σ y i C => (G D h c).elim fun _ g => composite g ((e F).2 Λ).1 C⟩⟩
  · obtain ⟨k, _, ⟨σ⟩⟩ := CoverRepresentations.exists_model F
    obtain ⟨rec, M⟩ := forms σ
    obtain ⟨π₀, -, u, -⟩ := (E k n pos).nonempty
    obtain ⟨π, a, -⟩ := (M.bijection n).1 pos (π₀.twAbs x)
    have o := M.cuspidal n pos _ π a
    refine ⟨π, o.cuspidal, (o.exponent x).2 ?_⟩
    rwa [BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add, Complex.ofReal_neg, add_neg_cancel, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero]
  · obtain ⟨_, -, D, h, -, c, f, -, e⟩ := O.2.1 L Θ Z N a b
    obtain ⟨i, -, x⟩ := R L Θ Z N D f h e
    obtain ⟨k, _, ⟨σ⟩⟩ := CoverRepresentations.exists_model F
    obtain ⟨y, C⟩ := x F Λ k σ
    obtain ⟨_, g⟩ := G D h c
    obtain ⟨_, -, e⟩ := e
    exact cuspForms ((e F).2 Λ).1 (composite g ((e F).2 Λ).1 C) n
