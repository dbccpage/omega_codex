import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.EigenformFamilies
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.UnramifiedPlaces
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.ArtinFactor
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.FunctionalEquationInfinity
import Gln.Results.Clauses.AutomorphicForms.Transfer.CharacterMultiplicity
import Gln.Reciprocity.LocalLanglands.Compatibility.LocalGlobal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix RamanujanSelberg
open scoped Classical ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Param
open LocalLanglandsTheory
open GeneralLinearForms.MainStatements₂ (Langlands Isobaric UnitaryRep Satake)
open Transfer.Global (bar_cont bar_trace)

variable {L : Langlands} {D : Datum} {θ : L.Z ≃ₜ* D.Z} {K : Type} [Field K] [NumberField K] {ε : K →+* Qb} {n : ℕ} {ρ : D.Z → Mat n} (J : Identifies L D θ)
include J

theorem exists_sum (b : L.Bijection ε) (h : D.IsRep ε ρ) : ∃ P, IsDual θ ε ρ P := by
  have m (z : L.sub ε) : D.H ε (θ z) := (J.H_iff _).2 z.2
  let r : L.sub ε →* Lift.U n := MonoidHom.mk' (fun z => ⟨ρ (θ z), mem_unitaryGroup_iff'.2 (h.unitary _ (m z))⟩) fun x y =>
    Subtype.ext ((congrArg ρ (map_mul θ x.1 y.1)).trans (h.mul _ _ (m x) (m y)))
  have c : Continuous r := (h.cont.comp_continuous (θ.continuous_toFun.comp continuous_subtype_val) m).subtype_mk _
  obtain ⟨P, p, -⟩ := b.automorphic n ⟨(Transfer.Global.bar n).comp r, (bar_cont n).comp c⟩
  refine ⟨P, fun z hz => ?_⟩
  rw [(p ⟨z, hz⟩).trans (bar_trace (r ⟨z, hz⟩)), Complex.conj_conj]
  rfl

theorem exists_dual (b : L.Bijection ε) (P : Isobaric K) : ∃ ρ : D.Z → Mat P.rank, D.IsRep ε ρ ∧ IsDual θ ε ρ P := by
  obtain ⟨r, p⟩ := b.parameter P
  have m {g} (h : D.H ε g) : θ.symm g ∈ L.sub ε := (J.H_iff _).1 (by rwa [θ.apply_symm_apply])
  let s := (Transfer.Global.bar _).comp r.toMonoidHom
  obtain ⟨ρ, e⟩ : ∃ ρ : D.Z → Mat P.rank, ∀ g (z : L.sub ε), θ.symm g = z → ρ g = (s z).val :=
    ⟨fun g => if h : θ.symm g ∈ L.sub ε then (s ⟨_, h⟩).val else 0, fun g z e => (dif_pos (e ▸ z.2)).trans (congrArg (fun z => (s z).val) (Subtype.ext e))⟩
  refine ⟨ρ, ⟨(e 1 1 (map_one _)).trans (by rw [map_one]; rfl), fun g h x y => ?_, fun g x => ?_, ?_⟩, fun z hz => ?_⟩
  · rw [e g ⟨_, m x⟩ rfl, e h ⟨_, m y⟩ rfl, e (g * h) (⟨_, m x⟩ * ⟨_, m y⟩) (map_mul ..), map_mul]
    rfl
  · rw [e g ⟨_, m x⟩ rfl]
    exact (s _).2.1
  · rw [continuousOn_iff_continuous_restrict]
    have c : Continuous fun g : {g | D.H ε g} => (⟨θ.symm g, m g.2⟩ : L.sub ε) := (θ.continuous_invFun.comp continuous_subtype_val).subtype_mk _
    exact (continuous_subtype_val.comp ((bar_cont _).comp (r.continuous_toFun.comp c))).congr fun g => (e g _ rfl).symm
  · rw [e _ ⟨z, hz⟩ (θ.symm_apply_apply z), p ⟨z, hz⟩]
    exact bar_trace _

theorem laws (G : LanglandsGroup) (S : GeneralLinearForms.MainStatements₂.Spectrum.Free) (O : GeneralLinearForms.MainStatements₂.OverField K) (h : L.Laws K) (ε : K →+* Qb) : D.Laws ε := by
  have b := h.bijection ε
  have un := s_unramified s_weil s_reps L D θ J K ε h O
  have fa := s_factor s_weil s_reps L D θ J K ε h O
  have inf := s_infinity s_weil s_reps L D θ J K ε h O
  have F := s_forms S K O
  have key {n} {ρ : D.Z → Mat n} {Y} (a : D.Attached ε ρ Y) : ∃ P, IsDual θ ε ρ P ∧ P.card = Y.r ∧ (∀ v a, Y.HasIsobaricSatakeParameters v a → Satake P v a) ∧ ∀ τ l, Y.HasIsobaricInfinitesimalCharacter τ l → P.exponents τ = l := by
    obtain ⟨P, c, -, s, i⟩ := F.1 Y a.1 (a.2.2.mono fun v => .imp fun _ => And.left)
    obtain ⟨Q, d⟩ := exists_sum J b a.2.1
    obtain rfl : Q = P := O.foundations.unique _ _ (a.2.2.mono fun v ⟨x, y, z⟩ => ((un _ ρ Q a.2.1 d v x).1 z).2.trans (s v x y).2.symm)
    exact ⟨Q, d, c, s, i⟩
  refine ⟨fun Y u s => ?_, fun n ρ r => ?_, fun n n' ρ ρ' r r' e g m => ?_, fun n ρ Y a v x s => ?_, fun n ρ Y l a i x u ζ e => ?_, fun n ρ r => ?_,
    fun n ρ Y a o i => ?_, G.elim fun _ g => (g K ε).sep⟩
  · obtain ⟨P, -, k, t, -⟩ := F.1 Y u s
    rw [← k]
    exact (exists_dual J b P).imp fun ρ r => ⟨u, r.1, s.mono fun v => .imp fun a y => ⟨y, (un _ ρ P r.1 r.2 v a).2 (t v a y)⟩⟩
  · obtain ⟨P, d⟩ := exists_sum J b r
    exact (F.2 P).imp fun Y y => ⟨y.1, r, y.2.mono fun v s => ⟨_, s.1, (un _ ρ P r d v _).2 s.2⟩⟩
  · obtain ⟨P, d⟩ := exists_sum J b r
    obtain ⟨Q, d'⟩ := exists_sum J b r'
    obtain rfl : P = Q := O.foundations.unique _ _ (e.mono fun v ⟨x, y, z⟩ => ((un _ ρ P r d v x).1 y).2.trans ((un _ ρ' Q r' d' v x).1 z).2.symm)
    obtain ⟨z, rfl⟩ := θ.surjective g
    exact (d z ((J.H_iff z).1 m)).trans (d' z ((J.H_iff z).1 m)).symm
  · obtain ⟨P, d, -, t, -⟩ := key a
    exact (un _ ρ P a.2.1 d v x).2 (t v x s)
  · obtain ⟨P, d, -, -, t⟩ := key a
    rw [← t _ _ (i _)]
    exact (inf _ ρ P a.2.1 d).1 x u ζ e
  · obtain ⟨P, d⟩ := exists_sum J b r
    choose f f1 f2 using fa _ ρ P r d
    obtain ⟨μ, T, C, η, Λ, s, c, z⟩ := (inf _ ρ P r d).2.1
    exact ⟨f, μ, T, C, η, Λ, f1, s, (funext₂ f2 : (fun v => euler (q v) (f v)) = _) ▸ c, z⟩
  · obtain ⟨P, d, c, -, t⟩ := key a
    exact (inf _ ρ P a.2.1 d).2.2 (c.trans o) fun τ => t _ _ (i τ)

end MainClauses.ArithmeticGeometry.Param
