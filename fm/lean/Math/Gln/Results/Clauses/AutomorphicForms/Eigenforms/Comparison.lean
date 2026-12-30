import Gln.Results.Clauses.AutomorphicForms.Eigenforms.ComparisonStatement
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.Inputs
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.SatakeParameters
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.GL2Steps
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.FormsAndRepresentations
import Gln.Results.Clauses.GaloisRepresentations.Artin.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Eigen
open RamanujanSelberg (G Pl IsCuspForm Sat)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI SphI cf)
open FiniteCoverTheory.Statement (satake polynomial)
open FormsAsCovers.Statement (params)

variable {k : Fld} [NumberField k] {n : ℕ}

theorem auxiliaryMap_injective {σ σ' : AutomorphicRepresentationsGL.Cusp k (Fin n)} {pos : 0 < n} (h : cf σ pos = cf σ' pos) : σ = σ' := eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2

theorem sphI_singleton_iff {π : CF k} {v} : SphI {π} v ↔ (π.f.loc v).Sph := ⟨fun h => h π (Multiset.mem_singleton_self _), fun h _ m => Multiset.mem_singleton.1 m ▸ h⟩

theorem off_level (f : RankTwoForms.Statement.Eigenform k) : ∀ᶠ v : Pl k in cofinite, ¬v.asIdeal ∣ f.level := by
  simpa only [eventually_cofinite, not_not] using Ideal.finite_factors f.level_ne_bot

theorem polynomial_eq (a : Pl k → Multiset ℂ) (v) : polynomial a 0 v = GeneralLinearForms.MainStatements₂.monic (a v) := by
  simp only [polynomial, GeneralLinearForms.MainStatements₂.monic, pow_zero, one_mul]

theorem everyRank (F : ∀ m pos, Forms k m pos) (pos : 0 < n) : EveryRank k n pos := by
  have sat (φ : G k n → ℂ) (v) (α : Fin n → ℂ) : RamanujanBound.Statement.HasSatake v φ α ↔ Sat v φ (Finset.univ.val.map α) := ram_satake.trans sat_iff
  have key (f : FormsOfAllRanks.Statement.Eigenform n k) : ∃ π : CF k, (∀ π', HasParameters π' (params f) ↔ π' = π) ∧ π.rk = n ∧ ∀ v ∉ f.S, SphI {π} v ∧ satI {π} v = params f v := by
    obtain ⟨g, h⟩ := every_form pos f
    have ae := f.S.eventually_cofinite_notMem.mono h
    have eig : GeneralLinearForms.MainStatements₂.IsEigen g.φ := ae.mono fun _ s => ⟨_, s⟩
    obtain ⟨σ, a, u⟩ := (F _ g.pos).unique g.φ g.cusp eig
    have : Infinite (Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
    obtain ⟨w, hw⟩ := ae.exists
    have x v m := ((F _ g.pos).agrees g.φ σ g.cusp eig a).satake v _ (h v m)
    exact ⟨cf σ g.pos, fun π' => ((F _ g.pos).parameters g.φ _ π' g.cusp ae).trans ⟨fun ⟨σ', e, b⟩ => u σ' b ▸ e, fun e => ⟨σ, e, a⟩⟩,
      hw.1.symm.trans ((Multiset.card_map ..).trans (Finset.card_fin n)), fun v m => ⟨sphI_singleton_iff.2 (x v m).1, (satI_singleton_cf g.pos v).trans (x v m).2⟩⟩
  refine ⟨sat, fun _ => ram_cusp, fun f => (key f).imp fun π h => ⟨(h.1 π).2 rfl, fun π' => (h.1 π').1⟩, fun f π h => ?_, fun f σ c => ?_, fun σ S u h => ?_, ?_⟩
  · obtain ⟨π', a, b⟩ := key f
    exact (a π).1 h ▸ b
  · exact ((F n pos).parameters f.φ _ _ c (f.S.eventually_cofinite_notMem.mono fun v m => (sat _ v _).1 (f.satake v m))).trans
      ⟨fun ⟨_, e, b⟩ => auxiliaryMap_injective e ▸ b, fun b => ⟨σ, rfl, b⟩⟩
  · obtain ⟨φ, c, -, a, s, -⟩ := (F n pos).back σ u
    choose! α hα using fun v (m : v ∉ S) => exists_family (s v (h v m)).1
    exact ⟨⟨φ, S, α, ram_cusp c, fun v m => (sat φ v _).2 ((hα v m).symm ▸ s v (h v m))⟩, rfl, c, a⟩
  · obtain ⟨g, rfl⟩ := exists_form (K := k) pos
    obtain ⟨σ, u, -⟩ := (F _ pos).every g.φ g.cusp
    have fin := eventually_cofinite.1 (words.2.2.2.2.1.unramified k (cf σ pos))
    exact ⟨σ, fin.toFinset, u, fun v m => not_not.1 (mt fin.mem_toFinset.2 m)⟩

theorem covers {pos : 0 < n} (E : EveryRank k n pos) (C : ∀ f : FormsOfAllRanks.Statement.Eigenform n k, FormsAsCovers.Statement.IsCover f) (D : LocalLanglandsTheory.Datum) (h : D.IsLanglands) (b : Param.Bijection D k n) : Covers k n D := fun f π p => by
  obtain ⟨rk, eq⟩ := E.equal f π p
  have B := Pairs.base h
  obtain ⟨e, he⟩ := b.sums
  let A : {A : AutomorphicTensorProduct.Isob k // AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = n} := ⟨{π}, Pairs.unit p.1, by simpa [AutomorphicTensorProduct.rank] using rk⟩
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep (e A)
  have par := (he A ρ).1 hρ.symm
  have att := (b.characters _ ρ).2.1 par
  have unr (v) (m : v ∉ f.S) : D.Unr (LocalLanglandsTheory.inc k) (Param.mat ρ) v (params f v) := (eq v m).2 ▸ (B.lawsA k).good n _ _ att v (eq v m).1
  refine ⟨ρ, (((((LocalLanglandsTheory.localGlobal.2 D h).2.1 k).2 n _ att.2.1).2 _ att.1 ((b.characters _ ρ).1.1 par).2).1).1 rfl, unr, fun ρ' => ⟨?_, ?_⟩, fun L _ _ Θ Z N a c => ?_⟩
  · exact (he A ρ').symm.trans (hρ ▸ (b.classes ρ ρ').1)
  · refine (b.characters _ ρ').2.trans ((and_iff_right att.1).trans ((and_iff_right ((b.characters _ ρ').2.1 ((he _ ρ').1 (e.apply_symm_apply _))).2.1).trans (eventually_congr (p.2.mono fun v x => ?_))))
    rw [x]
  · refine (C f L Θ Z N a c).imp_right fun all Λ => (all Λ).imp fun t x => ⟨x.2, ?_⟩
    filter_upwards [x.1, f.S.eventually_cofinite_notMem] with v y m
    exact ⟨y.1, fun u z => ⟨(y.2 u z).trans (eq v m).2.symm, (y.2 u z).symm ▸ unr v m⟩⟩

theorem rankTwo (O : GeneralLinearForms.MainStatements₂.Foundations k) (S : GeneralLinearForms.MainStatements₂.Spectrum.Free) (F : Forms k 2 two_pos) (A : Artin k 2) (I : FiniteCoverTheory.Statement.ArtinAtEveryPrime)
    (l : St_level) (x : St_exponents) (s : St_smooth) : RankTwo k := by
  have ae (f : RankTwoForms.Statement.Eigenform k) := (off_level f).mono (one_form f).2
  have eig (f : RankTwoForms.Statement.Eigenform k) : GeneralLinearForms.MainStatements₂.IsEigen (n := 2) f.φ := (ae f).mono fun _ y => ⟨_, y⟩
  have good (f : RankTwoForms.Statement.Eigenform k) {σ} (a : IsVector f.φ σ) (v m) := (F.agrees f.φ σ (one_form f).1 (eig f) a).satake v _ ((one_form f).2 v m)
  have back (σ : AutomorphicRepresentationsGL.Cusp k (Fin 2)) (u : σ.Unitary) : ∃ f : RankTwoForms.Statement.Eigenform k, IsVector f.φ σ ∧ (∀ v : Pl k, ¬v.asIdeal ∣ f.level ↔ (σ.loc v).Sph) ∧
      ∀ τ s t, FiniteCoverTheory.Statement.HasExponents f.φ τ s t ↔ σ.inf τ = {s, t} := by
    obtain ⟨φ, c, e, a, sat, inf, lev, sm⟩ := back two_pos u
    have fin := eventually_cofinite.1 (words.2.2.2.2.1.unramified k (cf σ two_pos))
    obtain ⟨f, rfl, d, -⟩ := (l k).2 φ fin.toFinset _ c lev fun v m => sat v (not_not.1 (mt fin.mem_toFinset.2 m))
    obtain ⟨e', ψ, he, m, eq⟩ := sm
    refine ⟨f, a, fun v => (not_congr ((d v).trans fin.mem_toFinset)).trans not_not, fun τ y z => (x k _ τ y z (eq ▸ s S k 2 σ e' O two_pos u he ψ m)).trans
      ⟨(F.agrees _ σ c e a).infinite τ _, fun h => h ▸ inf τ⟩⟩
  have artin (f : RankTwoForms.Statement.Eigenform k) (σ) (a : IsVector f.φ σ) (c r R) (h : LocalLanglandsTheory.IsArtin R) (d : IsDualAlong c r R) :
      HasPolynomials f r ↔ Artin.Corresponds h {cf σ two_pos} := by
    obtain ⟨p, p'⟩ := (((A.2 c).2 r).2 R h d).2 {cf σ two_pos} (Pairs.unit a.1)
    have e (v : Pl k) (m : ¬v.asIdeal ∣ f.level) : GeneralLinearForms.MainStatements₂.HasPolynomial r v (polynomial (satake f) 0 v) = GeneralLinearForms.MainStatements₂.HasPolynomial r v (GeneralLinearForms.MainStatements₂.monic (satI {cf σ two_pos} v)) :=
      congrArg _ ((polynomial_eq _ v).trans (congrArg GeneralLinearForms.MainStatements₂.monic ((satI_singleton_cf two_pos v).trans (good f a v m).2).symm))
    exact ⟨fun y => p.1 ((off_level f).mono fun v m => (e v m).mp (y v m)), fun y v m => (e v m).mpr (p' y v (sphI_singleton_iff.2 (good f a v m).1))⟩
  refine ⟨fun f => ⟨(one_form f).1, (l k).1 f, (one_form f).2⟩, (l k).2, x k, fun f => ?_, back, fun σ u => ⟨fun h => ?_, fun ⟨f, a, h⟩ τ => ?_⟩,
    fun f σ a => ⟨I k f, artin f σ a⟩, A⟩
  · obtain ⟨σ, a, u⟩ := F.unique f.φ (one_form f).1 (eig f)
    exact ⟨σ, fun σ' => ⟨u σ', fun e => e ▸ a⟩, fun π => (F.parameters f.φ _ π (one_form f).1 (ae f)).trans ⟨fun ⟨σ', e, b⟩ => u σ' b ▸ e, fun e => ⟨σ, e, a⟩⟩, good f a⟩
  · obtain ⟨f, a, -, e⟩ := back σ u
    exact ⟨f, a, fun τ => ⟨0, le_rfl, 0, le_rfl, (e τ _ _).2 ((h τ).trans (by norm_num))⟩⟩
  · obtain ⟨r, -, -, p⟩ := I k f h
    obtain ⟨c⟩ := A.1
    obtain ⟨R, y, d⟩ := ((A.2 c).2 r).1
    exact (((artin_correspondence_holds.2.2.2.1 k).2 2 R y).2 _ ((artin f σ a c r R y d).1 p)).1 _ (Multiset.mem_singleton_self _) τ

end MainClauses.ArithmeticGeometry.Eigen
