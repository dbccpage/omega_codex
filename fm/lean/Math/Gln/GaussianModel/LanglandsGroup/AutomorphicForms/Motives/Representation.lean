import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.Motives.FixedField
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.Motives.PrimeLabelsAgree
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.Motives.FrobeniusConjugates
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.BaseField

noncomputable section
namespace LanglandsGroupTheory.Motivic
open GaussianFoundations GaussianFoundations.Integers Filter Automorphic.Tower
open GaussianFoundations.Motives hiding System
open GaussianFoundations.SlidingFunctions (System Motive IsFrobAt)
open GaussianFoundations.Ideles (pnorm)
open SteinbergRankThree (primeUnder)
open SteinbergRankThree.Decomposition (hom)

variable {τ : Maass.Scale} {L : Lin} [World L] [Integers.Large L] [readings : HasReadings L] {W : Maass.AllFields τ L} (G : RayClassTheory.Ground W) {E : Type} [Field E]
  [NumberField E] {α : Ideles.Place E → Multiset ℂ} {ℓ : ℕ} [Fact ℓ.Prime] {k : IntermediateField ℚ Qbar} [NumberField k] (e : k ≃+* E) {S : System k ℓ}
  {ι : ℚ_[ℓ] →+* ℂ} (U : Motive S ι) (h : ∀ w, U.HasWeight w → ∀ᶠ v in cofinite, ∀ σ, IsFrobAt (primeUnder e.toRingHom v) σ →
    α v = (U.ρ σ).charpoly.roots.map (· / (((pnorm v : ℝ) ^ ((w : ℝ) / 2) : ℝ) : ℂ)))
include h

theorem represents_of_spread [Sheaves L] [Places L] [GaloisCurveConstruction.Saturated L] {D} (s : GaloisCurveConstruction.Spread G.Θ D) : Represents G.Θ α := by
  obtain ⟨M, t, fixes⟩ := exists_fixesFields G
  obtain ⟨⟨Z, N⟩, le, fixes, ⟨𝒲, true⟩, motive⟩ := ((Maass.Legs.eventually_le_covers M).and
    (fixes.eventually.and ((SteinbergRankThree.Weil.eventually_isTrue G).and (eventually_motive U s t)))).exists
  obtain ⟨q, r⟩ := GaloisCurveConstruction.exists_restricts N M le
  obtain ⟨w, weight, H, o, ρ, motive⟩ := motive r
  let i := (algebraMap k Qbar).comp e.symm.toRingHom
  let A := 𝒲.artin i
  let c := Ideles.toQuotient (Ideles.U E 1) Ideles.isCompact_U.isClosed fun _ => Ideles.pos_of_U
  obtain ⟨V, n, through⟩ := Automorphic.Tower.exists_through o ρ (lie_unitary _)
  obtain ⟨V', n', through'⟩ := Automorphic.Tower.exists_through A.isOpen_group (c.map.comp (hom A)) (Ideles.lie_quotient one_ne_zero le_rfl)
  obtain ⟨Y, π, lie, small⟩ := exists_lie_hom (inter_mem n n')
  refine HasClassFields.represents (N := N) ⟨G.factors i, ⟨M, t⟩, fun _ => G.ideleCode i⟩ o ρ ?_
  filter_upwards [likely_isFrobenius N, (SteinbergRankThree.Decomposition.values (true E i) c.map.1 one_ne_zero fun _ => Ideles.toQuotient_eq_one.2).pow,
    tendsto_fst_likely.eventually (motive.and ((eventually_conj N π.1 lie).and
      ((eventually_primes_iff.2 (eventually_inertia_le k)).and (Maass.Legs.eventually_primesAbove.2 (h w weight)))))]
    with ⟨p, v⟩ ⟨⟨z, per, pos⟩, frob⟩ val ⟨⟨θ, frob', motive⟩, conj, un, h⟩ 𝔭 s
  have := Fact.mk p.2
  have norm := Automorphic.Tower.pnorm_eq_pow s.mem
  obtain ⟨g, eq⟩ := conj θ z frob' (frob z per pos)
  replace eq : π.1.1 (z ^ degree 𝔭) = π.1.1 ((g * θ * g⁻¹) ^ degree 𝔭) := by rw [map_pow, map_pow]; exact congrArg (· ^ _) eq
  obtain ⟨m, cls⟩ := val 𝔭 s z per pos
  obtain ⟨m', same⟩ := through' π.1.1 (fun g h => (small g h).2) ⟨_, m⟩ _ eq
  obtain ⟨Ω, _, x, period, l⟩ := (frob'.conj g).point
  obtain ⟨σ, at𝔭, near⟩ := exists_isFrobAt (W := 𝒲) (γ := (Flow.snd GalQ).comp q.hom)
    (fun i => decomposes_periods (SteinbergRankThree.Decomposition.isEuler (true _ i) t le) l) (fun i => fixes r (true _ i)) e un period (motive g).1 norm
    (SteinbergRankThree.Decomposition.hom_mem A ⟨_, m'⟩) (Ideles.toQuotient_eq_one.1 ((map_div c.map ..).trans (div_eq_one.2 (same.trans cls))))
  obtain ⟨u, pow, roots⟩ := (motive g).2 _ σ near
  obtain ⟨m, same⟩ := through π.1.1 (fun g h => (small g h).1) u _ (pow ▸ eq.symm)
  exact ⟨⟨_, m⟩, (Maass.Legs.CoverPoint.place N v).periods.pow_mem per _, by simp [norm, pos], by rw [same, roots, h 𝔭 s.mem σ at𝔭, norm, Nat.cast_pow]⟩

theorem represents [CountablyMany] : Represents G.Θ α := by
  obtain ⟨L', _, _, _, φ, D, keeps, _, _, s⟩ := SteinbergRankThree.Full.exists_spread_keeps G.Θ Integers.Large.swaps
  have := chargedBitReadingsExist_holds.emb φ.toEmb φ.map_perm φ.neutral_iff.2 readings
  exact (represents_of_spread (G.map φ) e U h s).transfer (sameGroup_map G.Θ keeps.slopes)

end LanglandsGroupTheory.Motivic
