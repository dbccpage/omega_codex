import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.Clauses.NumberFields.ReciprocityModels.Main
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.CuspidalTheorems
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Theorem
import Gln.GaussianModel.RankTwo.CombinedTheorems

set_option autoImplicit false

open NumberField Filter IsDedekindDomain
open scoped Classical

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.VectorsAux
open RamanujanSelberg (G Pl Sat KO finitePlaceEmbedding q)
open AutomorphicRepresentation (Rep rt finiteAdelicInclusion jArch)
open GeneralLinearForms.MainStatements₂ (HasLevel generated)

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {π : Rep F n}

theorem rep_ext {π π' : Rep F n} (c : π.Cuspidal) (c' : π'.Cuspidal) (e : π.V = π'.V) : π = π' := by
  have w := c.2.1.trans c'.2.1.symm
  cases π
  cases π'
  congr

theorem exists_ne (c : π.Cuspidal) : ∃ ψ ∈ π.V, ψ ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot (c.2.1 ▸ π.irr.2.2.1).ne'

theorem sat_iff (c : π.Cuspidal) {v a} : π.HasSatakeParameters v a ↔ ∃ ψ ∈ π.V, ψ ≠ 0 ∧ Sat v ψ a := by
  simp only [Rep.HasSatakeParameters, c.2.1, Submodule.mem_bot, sub_eq_zero]
  exact ⟨fun ⟨d, ψ, m, ne, f, h⟩ => ⟨ψ, m, ne, d, fun k x => congrFun (f k x), fun ϖ u i l => congrFun (h ϖ u i l)⟩,
    fun ⟨ψ, m, ne, d, f, h⟩ => ⟨d, ψ, m, ne, fun k x => funext (f k x), fun ϖ u i l => funext (h ϖ u i l)⟩⟩

theorem level_mono {v : Pl F} {l l' : ℕ} {φ : G F n → ℂ} (le : l ≤ l') (h : HasLevel v l φ) : HasLevel v l' φ := fun k m x => h k m fun a b e => (x a b e).trans (by
  have : 1 ≤ q v := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun z => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 z))
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ this) le)

theorem exists_ideal (c : Pl F →₀ ℕ) : ∃ 𝔫 : Ideal (𝓞 F), 𝔫 ≠ ⊥ ∧ ∀ v, c v ≤ multiplicity v.asIdeal 𝔫 ∧ (¬v.asIdeal ∣ 𝔫 ↔ c v = 0) := by
  have ne : ∏ v ∈ c.support, v.asIdeal ^ c v ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ v.ne_bot
  refine ⟨_, ne, fun v => ⟨?_, not_iff_comm.1 ⟨fun z => ?_, fun d => ?_⟩⟩⟩
  · by_cases z : c v = 0
    · exact z.le.trans (Nat.zero_le _)
    · exact (FiniteMultiplicity.of_prime_left v.prime ne).le_multiplicity_of_pow_dvd (Finset.dvd_prod_of_mem _ (Finsupp.mem_support_iff.2 z))
  · exact (dvd_pow_self _ z).trans (Finset.dvd_prod_of_mem _ (Finsupp.mem_support_iff.2 z))
  · obtain ⟨w, m, d⟩ := (v.prime.dvd_finsetProd_iff _).1 d
    obtain rfl : w = v := HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd (v.prime.dvd_of_dvd_pow d)))
    exact Finsupp.mem_support_iff.1 m

theorem exists_inf (b : Basic F n) (u : AuxiliaryRepCondition π) (τ) : ∃ l, ∀ ψ ∈ π.V, RamanujanSelberg.HasInfinitesimalCharacter τ ψ l := by
  obtain ⟨a, ε, rec, L⟩ := models.2.1.2.2.1
  obtain ⟨φ, p⟩ := ((Model.inputs.xt.2.2 a ε rec L).1 F n π u.1).2.1
  obtain ⟨e, l, s, w, -⟩ := ((((models.2.2.2.2 a ε rec L).2 F).1 n π u.1 u.2).2.1 φ p).2 τ
  obtain ⟨x, y⟩ := (AutomorphicRepComparison.checks2G (UnitarySimilitudeShimura.galoisRepWeightZeroUnitary_of_cohomology LocalLanglandsCorrespondence.Top.coh)).2.2.2.1 F n π τ _ e l s (p.2 τ) w
  simp only [Rep.InfAt, u.1.2.1, Submodule.mem_bot, sub_eq_zero] at x y
  refine ⟨Finset.univ.val.map fun i => s i + l i / 2, fun ψ m => ?_⟩
  have sm := ((b.smooth ψ).1.1 (π.aut ψ m).toSmFin).1
  exact ⟨fun e => ⟨by simp, (((b.place _).1 e).2.2.2.2 ψ sm).1, fun z => congrFun (x e z ψ m)⟩,
    fun e c h => ⟨by simp, (((b.place _).2 e c).2.2.2.2 ψ sm).1, fun z => congrFun (y e c h z ψ m)⟩⟩

theorem translate_mem (b : Basic F n) {U : Submodule ℂ (G F n → ℂ)} (h : ∀ ψ ∈ U, ∀ y, rt (finiteAdelicInclusion y) ψ ∈ U) (v : Pl F) (x) : ∀ ψ ∈ U, rt (finitePlaceEmbedding v x) ψ ∈ U := fun ψ m => by
  obtain ⟨y, e⟩ := b.parts.1 (finitePlaceEmbedding v x)
  rw [b.parts.2.2.2.1, map_one, one_mul] at e
  exact e ▸ h ψ m y

end MainClauses.ArithmeticGeometry.Congruence.VectorsAux

namespace MainClauses.ArithmeticGeometry.Congruence
open VectorsAux
open RamanujanSelberg (G Pl Sat)
open AutomorphicRepresentation (Rep rt finiteAdelicInclusion)
open GeneralLinearForms.MainStatements₂ (CuspidalRep generated IsEigen)

theorem s_vectors (b : St_basic) (s : St_spectral) : St_vectors := fun F _ _ n pos => by
  have E := (GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).2.free
  have b := b F n pos
  have nine := ((s F n pos).nine pos).1
  have link := Model.inputs.checks.2.1 F
  have stable {π : Rep F n} {A h h'} (t : ∀ ψ, ψ ∈ π.V ↔ ψ = 0 ∨ ψ ∈ (CuspidalRep.mk n pos A h h').forms ∧ KFinite ψ) {U} (le : U ≤ π.V) (z : ∀ ψ ∈ U, ∀ y, rt (finiteAdelicInclusion y) ψ ∈ U) (v) :
      GeneralLinearForms.MainStatements₂.Newforms2.StableAt (CuspidalRep.mk n pos A h h') v U := fun ψ m => ⟨((t ψ).1 (le m)).imp_right And.left, fun x => translate_mem b z v x ψ m⟩
  have sat {π : Rep F n} (u : AuxiliaryRepCondition π) {A h h'} (t : ∀ ψ, ψ ∈ π.V ↔ ψ = 0 ∨ ψ ∈ (CuspidalRep.mk n pos A h h').forms ∧ KFinite ψ) (v a) :
      π.HasSatakeParameters v a ↔ (CuspidalRep.mk n pos A h h').conductor v = 0 ∧ (CuspidalRep.mk n pos A h h').roots v = a := by
    refine (sat_iff u.1).trans ⟨fun ⟨ψ, m, ne, y⟩ => ((E.newforms.invariants F _).satake v a).1 ⟨ψ, (((t ψ).1 m).resolve_left ne).1, y⟩, fun ⟨z, e⟩ => ?_⟩
    have P := E.newforms.place F (CuspidalRep.mk n pos A h h') v
    obtain ⟨ψ, m, ne, l⟩ := (P.least π.V (stable t le_rfl (fun ψ m => (π.irr.2.1 ψ m).2.2) v) (u.1.2.1 ▸ π.irr.2.2.1).ne' _).2 le_rfl
    exact ⟨ψ, m, ne, e ▸ (P.hecke ψ (((t ψ).1 m).resolve_left ne).1 l).1 z⟩
  refine ⟨fun φ a c ae => ?_, fun π u => ?_, fun π u U le ne z => ?_⟩
  · obtain ⟨π, cusp, unit, same⟩ := link.2 ⟨n, pos, φ, c⟩
    obtain ⟨forms, -, f, mf, nf, hf⟩ := link.1 n π cusp unit
    obtain ⟨A, h, h', t⟩ := nine π ⟨cusp, unit⟩
    have eig : IsEigen φ := ae.mono fun v y => ⟨_, y⟩
    have ff := (((t f).1 mf).resolve_left nf).1
    obtain rfl : generated φ = A := ((E.spectrum.strong F n φ f pos c (forms f mf nf) eig ff.2.1).1 (ae.mono fun v y => ⟨_, y, hf v _ (same v _ y)⟩)).trans (h' f ff.1)
    have self : φ ∈ generated φ := (((GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).1.fields F).foundations.eigenforms ⟨n, pos, φ, c⟩).1
    refine ⟨π, fun π' => ⟨fun ⟨c', u', y⟩ => ?_, ?_⟩, fun π' => ⟨fun ⟨c', _, y⟩ => ?_, ?_⟩, same, ⟨fun y => ?_, fun m => (π.aut φ m).toSmFin⟩, fun τ l fin y => ?_⟩
    · obtain ⟨A, k, k', t'⟩ := nine π' ⟨c', u'⟩
      obtain ⟨ψ, m, ne⟩ := exists_ne c'
      obtain rfl : generated φ = A := k' φ (k' ψ (((t' ψ).1 m).resolve_left ne).1.1 ▸ y ψ m ne)
      exact rep_ext c' cusp (Submodule.ext fun x => (t' x).trans (t x).symm)
    · rintro rfl
      exact ⟨cusp, unit, fun ψ m ne => (h' ψ (((t ψ).1 m).resolve_left ne).1.1).symm ▸ self⟩
    · exact rep_ext c' cusp (Model.inputs.checks.2.2.1 F n π' π c' cusp ((Eventually.and y ae).mono fun v x => ⟨_, x.1, same v _ x.2⟩))
    · rintro rfl
      exact ⟨cusp, unit, ae.mono fun v => same v _⟩
    · obtain ⟨-, o, k⟩ := (b.smooth φ).1.1 y
      exact (t φ).2 (.inr ⟨⟨self, eig, (b.smooth φ).2.1.1 o⟩, k⟩)
    · obtain ⟨l', x⟩ := exists_inf b ⟨cusp, unit⟩ τ
      have I := (E.newforms.invariants F (CuspidalRep.mk n pos _ h h')).infinite τ
      exact ((I l').1 ⟨f, ff, x f mf⟩).trans ((I l).1 ⟨φ, ⟨self, eig, fin⟩, y⟩).symm ▸ x
  · obtain ⟨A, h, h', t⟩ := nine π u
    refine ⟨(link.1 n π u.1 u.2).2.1, fun v => ⟨fun a a' x y => ((sat u t v a).1 x).2.symm.trans ((sat u t v a').1 y).2, fun ψ m ne fix => ?_⟩⟩
    have P := E.newforms.place F (CuspidalRep.mk n pos A h h') v
    have f := (((t ψ).1 m).resolve_left ne).1
    have l (j) : GeneralLinearForms.MainStatements₂.HasLevel v j ψ := fun k x _ => congrFun (fix k x)
    have z := Nat.le_zero.1 (P.bound 0 ψ f.1 f.2.1 (l 0))
    exact ⟨_, (P.hecke ψ f (l _)).1 z, (sat u t v _).2 ⟨z, rfl⟩⟩
  · obtain ⟨A, h, h', t⟩ := nine π u
    let c : Pl F →₀ ℕ := Finsupp.ofSupportFinite (CuspidalRep.mk n pos A h h').conductor ((E.newforms.invariants F _).unramified.mono fun _ x => x.1)
    obtain ⟨ψ, m, ne, l⟩ := ((E.newforms.global F (CuspidalRep.mk n pos A h h')).least U (stable t le z) ne c).2 fun _ => le_rfl
    obtain ⟨𝔫, ne', y⟩ := exists_ideal c
    exact ⟨𝔫, ne', ψ, m, ne, fun v => ⟨level_mono (y v).1 (l v), (y v).2.trans ⟨fun x => ⟨_, (sat u t v _).2 ⟨x, rfl⟩⟩, fun ⟨a, x⟩ => ((sat u t v a).1 x).1⟩⟩⟩

end MainClauses.ArithmeticGeometry.Congruence
