import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.GL3.InducedAndTwistedAdjoint
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Main

namespace LanglandsGroupTheory.RankThree
open Filter SteinbergRankThree SteinbergRankThree.Analysis
open GaussianFoundations (Lin World Sheaves Places)

variable {L : Lin} [World L] [Sheaves L] [Places L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L}

theorem represents_of_descends {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] {div : Place F → L.Div} {Fr : Place F → G} {d χ}
    {α : Place F → Multiset ℂ} (h : HasClassFields Θ div) (down : Descends Θ div Fr) (c : IsChar d χ)
    (roots : ∀ᶠ v in cofinite, ∀ k : ℕ, χ (Fr v ^ k) = ((α v).map (· ^ k)).sum) : Represents Θ α := by
  obtain ⟨σ, k, u, e⟩ := c
  obtain ⟨Z, N, S, ρ, -, o, -, -, frob⟩ := down ⟨σ.codRestrict _ u, k.subtype_mk _⟩
  refine h.represents (N := N) o ρ ?_
  filter_upwards [frob, GaussianFoundations.Integers.tendsto_fst_likely.eventually (Maass.Legs.eventually_primesAbove.2 roots)] with x frob r v s
  obtain ⟨u, per, pos, conj⟩ := frob v s
  exact ⟨u, per, pos, charpoly_of_isConj conj ▸ roots_of_traces (A := σ (Fr v)) fun j => by rw [← map_pow, e, r v s.mem]⟩

theorem steinberg [Datum] {f : SteinbergRankThree.Statement.Eigenform E D} {div : Place E → L.Div} (fields : RayClassTheory.HasNumberFields Θ)
    (codes : ∀ n ≠ 0, Nonempty (RayClassTheory.IdeleCode div n)) (c : CongruenceIn Θ div f.α) (st : f.Steinberg lam) (n : ¬f.Degenerate) :
    Represents Θ fun v => {f.α v 0, f.α v 1, f.α v 2} := by
  obtain ⟨Z, N, P, d, ρ, pos, h⟩ := c
  obtain ⟨G, _, _, _, _, _, W, q, down, frob⟩ := Analysis.exists_weil P fields codes
  have near (δ : ℝ) (p : 0 < δ) : ∀ᶠ v in cofinite, (pnorm v).Prime → ∀ z ∈ spectrum ℂ (ρ.comp q (W.Fr v)).1, ∃ i, ‖z - f.α v i‖ < δ := by
    filter_upwards [((eventually_cofinite.1 ((h δ p).and frob)).image Subtype.val).eventually_cofinite_notMem] with v m prime z s
    by_contra no
    exact m ⟨⟨v, prime⟩, fun k => no (k.1 z ((spectrum_of_isConj ρ.toMonoidHom k.2).superset s)), rfl⟩
  obtain ⟨A, a, -⟩ := HasStandard.series st subset_rfl
  replace a := f.S.eventually_cofinite_notMem.mono a
  obtain ⟨ω, central⟩ := HasStandard.central f
  obtain ⟨k, p, χ, c, pow⟩ | ⟨χ, c, one, mean⟩ := HasImage.out W (ρ.comp q) A ω pos (by filter_upwards [a, central] with v a h; rwa [a])
    fun δ p => hasMean_indicator_zero <| by
      filter_upwards [a, near δ p] with v a h prime ⟨z, s, far⟩
      obtain ⟨i, l⟩ := h prime z s
      exact (far i).not_gt (a ▸ l)
  · refine (n (degenerate_of_power W c p fun δ p => (near δ p).mono fun v h prime => ?_)).elim
    obtain ⟨z, s, e⟩ := pow (W.Fr v)
    exact ⟨z, (h prime z s).imp fun _ l => ⟨e, l⟩⟩
  · obtain ⟨roots, -⟩ := claims_of_near W st c one (mean.congr (a.mono fun v a => by rw [Series.trace, a]))
    exact represents_of_descends ⟨P.factors, fields, codes⟩ down c (roots.mono fun v e k => by simp [e, Fin.sum_univ_three, add_assoc])

end LanglandsGroupTheory.RankThree
