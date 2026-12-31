import Gln.GaussianModel.SteinbergRankThree.Automorphic.EntireLFunction
import Gln.GaussianModel.SteinbergRankThree.Automorphic.PrimeMeans
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Twists
import Gln.GaussianModel.SteinbergRankThree.Automorphic.WeilGroup
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Congruence
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.Defs
import Gln.GaussianModel.RankTwo.Automorphic.HeckeCharacters.Main

namespace SteinbergRankThree.Analysis

open Filter Topology
open GaussianFoundations.Ideles (DegOne)

theorem spectrum_of_isConj {G : Type} [Group G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) {a b : G} (h : IsConj a b) :
    spectrum ℂ (ρ b).1 = spectrum ℂ (ρ a).1 := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  rw [map_mul, map_mul, map_inv]
  exact spectrum.units_conjugate (u := Unitary.toUnits (ρ c))

open GaussianFoundations in
def FromCover {F : Type} [Field F] [NumberField F] (α : Place F → Fin 3 → ℂ) : Prop :=
  ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (_ : Integers.Large L) (Θ : Integers.Theta L) (div : Place F → L.Div)
    (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : MeasurableSpace G) (_ : BorelSpace G) (W : Weil F G) (χ : G → ℂ),
    Maass.Legs.Factors Θ.primes div ∧ Descends Θ div W.Fr ∧ IsChar 3 χ ∧ HasMean (fun v => ‖χ (W.Fr v)‖ ^ 2) 1 ∧
      ∀ᶠ v in cofinite, ∀ k : ℕ, χ (W.Fr v ^ k) = ∑ i, α v i ^ k

theorem prod_eq_powers (α : Fin 3 → ℂ) (z : ℂ) : ∏ j, (z - α j) = z ^ 3 - (∑ j, α j ^ 1) * z ^ 2 + ((∑ j, α j ^ 1) ^ 2 - ∑ j, α j ^ 2) / 2 * z -
    ((∑ j, α j ^ 1) ^ 3 - 3 * (∑ j, α j ^ 1) * (∑ j, α j ^ 2) + 2 * ∑ j, α j ^ 3) / 6 := by
  simp only [Fin.sum_univ_three, Fin.prod_univ_three]; ring

variable [Datum] {f : Statement.Eigenform E D}

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (W : Weil E G) {χ : G → ℂ}

theorem degenerate_of_power (c : IsChar 1 χ) {n : ℕ} (p : 0 < n)
    (h : ∀ δ > 0, ∀ᶠ v in cofinite, (pnorm v).Prime → ∃ z i, z ^ n = χ (W.Fr v) ∧ ‖z - f.α v i‖ < δ) : f.Degenerate := by
  obtain ⟨ψ, -, e⟩ := W.exists_matches c
  obtain ⟨θ, same⟩ := exists_charAt ψ
  refine ⟨n, p, θ, fun ε pos => ?_⟩
  obtain ⟨δ, pos, near⟩ := Metric.continuous_iff.1 (continuous_pow (M := ℂ) n) 1 ε pos
  filter_upwards [h δ pos, e, same] with v h e same prime
  obtain ⟨z, i, pow, l⟩ := h prime
  have one : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) p.ne').1 (by rw [← norm_pow, pow, c.norm_eq])
  have ne : z ≠ 0 := by rintro rfl; simp at one
  have k := near (f.α v i / z) (by rwa [dist_eq_norm, div_sub_one ne, norm_div, one, div_one, norm_sub_rev])
  rw [one_pow, dist_eq_norm, div_pow, div_sub_one (pow_ne_zero n ne), norm_div, pow, c.norm_eq, div_one, e, ← same] at k
  exact ⟨i, k⟩

variable [HasStandard] [HasRankin E] [HasCovers E] [HasBlocks E] [HasPhase E]

theorem claims_of_near (st : f.Steinberg lam) (c : IsChar 3 χ) (one : HasMean (fun v => ‖χ (W.Fr v)‖ ^ 2) 1)
    (h : HasMean (fun v => ‖∑ i, f.α v i - χ (W.Fr v)‖ ^ 2) 0) :
    (∀ᶠ v in cofinite, ∀ k : ℕ, χ (W.Fr v ^ k) = ∑ i, f.α v i ^ k) ∧ f.Riemann ∧ f.Ramanujan := by
  obtain ⟨S, ⟨B, cover, b⟩, sub⟩ := ((HasCovers.out W c one).and (eventually_ge_atTop f.S)).exists
  have near {T : Finset (Place E)} (A : Series T) (a : ∀ v ∉ T, A.α v = f.α v) : A.Near B := HasMean.congr h <| by
    filter_upwards [S.eventually_cofinite_notMem, T.eventually_cofinite_notMem] with v s t
    have := b v s 1
    simp only [pow_one] at this
    rw [Series.trace, Series.trace, a v t, this]
  obtain ⟨A, a, -⟩ := HasStandard.series st sub
  have same : ∀ᶠ v in cofinite, v ∉ S ∧ ∀ k : ℕ, ∑ i, f.α v i ^ k = ∑ i, B.α v i ^ k := by
    filter_upwards [HasPhase.out cover (near A a) (HasBlocks.out cover (near A a)), S.eventually_cofinite_notMem] with v h m using ⟨m, a v m ▸ h⟩
  have roots := same.mono fun v h k => (b v h.1 k).trans (h.2 k).symm
  obtain ⟨A, a, entire⟩ := HasStandard.series st subset_rfl
  have roots' : ∀ᶠ v in cofinite, ∀ k : ℕ, χ (W.Fr v ^ k) = ∑ i, A.α v i ^ k := by
    filter_upwards [roots, f.S.eventually_cofinite_notMem] with v h m; rwa [a v m]
  have unit : ∀ᶠ v in cofinite, ∀ i, ‖A.α v i‖ = 1 := same.mono fun v ⟨m, h⟩ i => by
    have : ∏ j, (f.α v i - B.α v j) = 0 := by
      rw [prod_eq_powers, ← h, ← h, ← h, ← prod_eq_powers]; exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    obtain ⟨j, -, e⟩ := Finset.prod_eq_zero_iff.1 this
    rw [a v fun k => m (sub k), sub_eq_zero.1 e, cover.tempered v m]
  have tempered := Finish.ramanujan W A c roots' unit (fun v i => HasRankin.generic v i cover (near A a)) fun T sub =>
    (HasStandard.series st sub).imp fun _ h v m => (h.1 v m).trans (a v fun k => m (sub k)).symm
  refine ⟨roots, fun θ => ?_, fun v m => a v m ▸ tempered v m⟩
  obtain ⟨ψ, prim, e⟩ := exists_primitive θ
  obtain ⟨prod, zeros⟩ := Finish.riemann W A c roots' prim tempered
  exact ⟨_, entire _ prim, fun s l => (prod s l).congr_fun fun v => by rw [a v v.2, e]; rfl, zeros⟩

end

theorem claims_of [HasStandard] [HasRankin E] [HasCovers E] [HasBlocks E] [HasPhase E] [HasImage E] (st : f.Steinberg lam) (c : Congruence f.α)
    (n : ¬f.Degenerate) : FromCover f.α ∧ f.Riemann ∧ f.Ramanujan := by
  obtain ⟨L, _, _, _, _, Θ, div, fields, codes, Z, N, P, d, ρ, pos, h⟩ := c
  obtain ⟨G, _, _, _, _, _, W, q, down, frob⟩ := exists_weil P fields codes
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
  · obtain ⟨roots, h⟩ := claims_of_near W st c one (mean.congr (a.mono fun v a => by rw [Series.trace, a]))
    exact ⟨⟨L, _, _, _, ‹_›, Θ, div, G, _, _, _, ‹_›, W, χ, P.factors, down, c, one, roots⟩, h⟩

end SteinbergRankThree.Analysis
