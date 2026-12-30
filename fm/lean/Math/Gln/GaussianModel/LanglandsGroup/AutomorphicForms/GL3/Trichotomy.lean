import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.Statement
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.GL3.Envelope
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.GL3.IrreducibleUniqueness
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.CubicInduction
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.LowerRank
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.RootsFromCover

namespace LanglandsGroupTheory.RankThree
open Filter SteinbergRankThree SteinbergRankThree.Full SteinbergRankThree.Full.Cases
open GaussianFoundations (Lin World Sheaves Places)
open SteinbergRankThree.Analysis (Place pnorm IsChar HasStandard)
open SteinbergRankThree.Full.Statement (IsCharacter IsBaseChange RankThreeCuspFormHypotheses)
open AutomorphicGLn.Statement (RationalCuspForms AllForms AllSatisfyClassicalTheorems)

variable {L : Lin} [World L] {Θ : GaussianFoundations.Integers.Theta L}
  (characters : ∀ (k : Type) [Field k] [NumberField k] (α : Place k → Multiset ℂ), LanglandsGroupTheory.Statement.IsCharacter α → Represents Θ α)
include characters

theorem represents_character {k : Type} [Field k] [NumberField k] {χ : Place k → ℂ} (c : IsCharacter χ) : Represents Θ fun v => {χ v} := by
  obtain ⟨ψ, a⟩ := isCharacter_iff.1 c
  obtain ⟨ξ, b⟩ := Analysis.exists_charAt ψ
  exact (characters k _ ⟨ξ, rfl⟩).congr (by filter_upwards [a, b] with v a b; rw [a, b])

variable [GaussianFoundations.Integers.Large L] (forms : ∀ α : Place ℚ → Multiset ℂ, LanglandsGroupTheory.Statement.IsCuspForm α → Represents Θ α) {Q : RationalCuspForms} {F : AllForms}
  (K : AllSatisfyClassicalTheorems Q F) (pub : ∀ π, Q.rank π = 3 → RankThreeCuspFormHypotheses Q π) {π : Q.Form}
include forms K pub

theorem represents_of_solves {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {W : Motivic G} {η ω Φ n}
    (h : Solves W.frob (fun p => (Q.α π p).sum) η ω Φ n) (b : Belongs Θ W.frob) (rank : Q.rank π = 3) (tame : Cases.Tame (Q.α π)) :
    Represents Θ fun p : Place ℚ => Q.α π (pnorm p) := by
  by_contra no
  have char {χ : G → ℂ} (c : IsChar 1 χ) : IsCharacter fun v : Place ℚ => χ (W.frob (pnorm v)) :=
    isCharacter_iff.2 ((W.exists_matches c).imp fun _ m => by simpa only [W.Fr_eq] using m.2)
  have zero : ∀ᶠ p in large, 0 ∉ Q.α π p := by
    filter_upwards [large_prime, large_le (eventually_gt_atTop (Q.cond π))] with p prime l
    exact mt (K.1.ramified π _ prime).1 (Nat.not_dvd_of_pos_of_lt (K.1.cond_pos π) l)
  obtain ⟨χ, σ, c, t, cases⟩ := dichotomy K.1 tame (fun χ c => ((pub π rank).twist _ (char c)).imp fun _ => large_place.2) (isDense W) h
    (orthogonal_of_not W K tame fun c e => no (b c e))
  obtain ⟨rfl, ne⟩ | dual := cases
  · obtain ⟨k, _, _, ψ, c, e⟩ := (pub σ rank).induced _ (char c) (not_eventually.1 (mt (large_place (P := fun p => χ (W.frob p) = 1)).2 (not_eventually.2 ne))) <| by
      filter_upwards [large_place.1 (Eventually.and t (large_prime.and zero))] with v ⟨t, prime, zero⟩
      have e := congr(($t).prod)
      rw [Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate, K.1.card_α _ _ prime, rank] at e
      exact ⟨(mul_eq_right₀ (Multiset.prod_ne_zero zero)).1 e.symm, t.symm⟩
    replace e : ∀ᶠ p in large, ∀ s : ℂ, ((Q.α σ p).map fun z => 1 - z * (p : ℂ) ^ (-s)).prod =
      ∏ᶠ (v : Place k) (_ : AutomorphicGLn.Statement.below v = p), (1 - ψ v * (pnorm v : ℂ) ^ (-s)) := large_place.2 e
    exact no (represents_induced (represents_character characters c) ((eventually_map.1 (zero.and e)).mono fun p e =>
      ⟨e.1, fun s => (e.2 s).trans (finprod_cond_eq_prod_of_cond_iff _ fun _ => below_eq)⟩))
  obtain ⟨p, prime, e⟩ := (large_prime.and t).exists
  obtain ⟨g, ν, n, e⟩ := (pub σ (by simpa [K.1.card_α _ _ prime, rank] using congr(($e).card))).adjoint (large_place.1 dual)
  exact no (represents_adjoint (forms _ ⟨g, rfl⟩) (represents_character characters (char c)) (represents_character characters n)
    (((large_place.1 t).and e).mono fun _ e => e.1.symm.trans e.2))

theorem rankThree [CountablyMany] [Sheaves L] [Places L] [GaussianFoundations.Motives.HasReadings L] [Datum] {f : SteinbergRankThree.Statement.Eigenform E D} {div : Place E → L.Div}
    (fields : RayClassTheory.HasNumberFields Θ) (codes : ∀ n ≠ 0, Nonempty (RayClassTheory.IdeleCode div n)) (c : CongruenceIn Θ div f.α) (st : f.Steinberg lam)
    (three : Module.finrank ℚ E = 3) {χ : ℕ → ℂ} (char : IsCharacter fun p : Place ℚ => χ (pnorm p))
    (base : IsBaseChange (fun p => (Q.α π p).map (χ p * ·)) f.α) : Represents Θ fun p : Place ℚ => Q.α π (pnorm p) := by
  obtain ⟨Z, N, P, d, ρ, pos, h⟩ := c
  obtain ⟨X, belongs⟩ := exists_envelope (represents_character characters char) P fields codes
  obtain ⟨ξ, same⟩ := isCharacter_iff.1 char
  obtain ⟨θ, t, value⟩ := X.W.hecke ξ
  replace base : IsBaseChange (fun p => (Q.α π p).map (θ (X.W.frob p) * ·)) f.α := isBaseChange_congr base <| large_place.2 <| by
    filter_upwards [same, value] with v a b; rw [a, ← b, X.W.Fr_eq]
  obtain ⟨A, a, -⟩ := HasStandard.series st subset_rfl
  have u : ∀ᶠ v in cofinite, Analysis.IsUnitary (f.α v) := f.S.eventually_cofinite_notMem.mono fun v m => a v m ▸ A.unitary v m
  obtain ⟨ψ, central⟩ := HasStandard.central f
  obtain ⟨ω, c, e⟩ := X.V.hecke ψ
  obtain ⟨η, ω, Φ, n, s⟩ := exists_solves X.above three P.factors.sum_logb (isDense X.W) base u c (EventuallyEq.trans e (EventuallyEq.symm central))
    (ρ.comp X.q) pos fun δ p => by
      filter_upwards [((eventually_cofinite.1 ((h δ p).and X.isConj)).image Subtype.val).eventually_cofinite_notMem] with v m prime z s
      by_contra no
      exact m ⟨⟨v, prime⟩, fun k => no (k.1 z ((Analysis.spectrum_of_isConj ρ.toMonoidHom k.2).superset s)), rfl⟩
  have some := P.factors.sum_logb.mono fun p e => Finset.nonempty_of_sum_ne_zero (e.trans_ne (by simp [three]))
  have rank : Q.rank π = 3 := by
    refine (eventually_const (f := large)).1 (eventually_map.2 ?_)
    filter_upwards [some, Maass.Legs.eventually_primesAbove.2 base] with p ⟨v, m⟩ e
    simpa [K.1.card_α _ _ p.2] using congr(($(e v m _ _ p.2 (Automorphic.Tower.pnorm_eq_pow m))).card)
  have tame := tame_of_baseChange base u some <| large_place.2 <| (pub π rank).bound.mono fun v b => Multiset.forall_mem_map_iff.2 fun z m => by
    rw [norm_mul, t.norm_eq, one_mul]; exact (b z m).trans_eq (by congr 1; norm_num)
  have sum (x : ℂ) (l : Multiset ℂ) : (l.map (x * ·)).sum = x * l.sum := (map_multiset_sum (AddMonoidHom.mulLeft x) l).symm
  simp only [Cases.Tame, Multiset.forall_mem_map_iff, sum, norm_mul, t.norm_eq, one_mul] at s tame
  exact represents_of_solves characters forms K pub (s.untwist t) belongs rank tame

end LanglandsGroupTheory.RankThree
