import Gln.GaussianModel.RankTwo.Descent.Main
import Gln.GaussianModel.RankTwo.Lift.NearModule.Series.GluedTranslates

noncomputable section
namespace RankTwoForms.Same.Fixed
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Descent Arithmetic Arithmetic.ArithmeticSynthesis Lift.Near Filter Topology MeasureTheory Real
open scoped ENNReal

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}
  {Y : Coordinate W} (R : S.Realises Y) (Q : Square Θ) [Q.Crossings] (φ : Lattices.Lat → ℝ) (t d : ℕ → ℝ)

structure Series where
  α : Type
  y : α → ℕ → Posn → L.Sub Unit
  rational (j) : Q.Rational Θ.field atTop t (y j)
  sites (j) : ∃ T : Set Site, T.Countable ∧ ∀ n σ, On T (y j n σ)
  s : Set (Far W)
  typical : s ∈ typicalFar W
  u : Set (ℕ × PrimePlace L)
  usual : u ∈ usual Θ t
  out (ξ : LogLeg) (N : Coeff S) (y' : α → N.k.Sub Unit) : ∃ η, ∀ {P : Arithmetic.Path W} {B : P.Chosen R (Canonical R)} {n : P.I → ℕ} (A : B.Residue Q (d ∘ n))
    (e : N.Hom A.toCoeff) (σ : P.I → Posn) {c}, P.toFar ∈ s → P.ξ = ξ → Tendsto n P.𝒰 atTop → (∀ᶠ i in P.𝒰, (n i, P.x i) ∈ u) → (∀ᶠ i in P.𝒰, Sound Q c (P.x i)) →
      (∀ᶠ i in P.𝒰, (σ i).1 - log (P.p i : ℕ) ∈ Set.Icc 0 2) → (∀ j, e.emb (y' j) = A.red (ulim P.𝒰 fun i => y j (n i) (σ i))) →
        Descent.IsNear (A.spec.comp e.spec) φ η

structure Remote (s : Set (Far W)) (u : Set (ℕ × PrimePlace L)) where
  𝒲 : Ultrafilter (PrimePlace L)
  𝒰 : Ultrafilter ℕ
  c : ℝ
  most : ↑𝒲 ≤ most Θ.primes
  le : ↑𝒰 ≤ (atTop : Filter ℕ)
  sound : ∀ᶠ x in 𝒲, Sound Q c x
  mem (F : Far W) : Tendsto (fun i => (F.p i, F.v i)) F.𝒰 𝒲 → F ∈ s
  usual : ∀ᶠ n in 𝒰, ∀ᶠ x in 𝒲, (n, x) ∈ u

variable {R Q φ t d}

instance (G : Series R Q φ t d) {I : Type} (j) (n : I → ℕ) (σ : I → Posn) : HasLim fun i => G.y j (n i) (σ i) := let ⟨_, c, o⟩ := G.sites j; .of_on c fun _ => o ..

theorem tendsto_log_most : Tendsto (fun x : PrimePlace L => log x.1) (most Θ.primes) atTop := tendsto_atTop.2 fun r => most_iff.1 fun ℓ =>
  tendsto_const_nhds.congr' <| (eventually_ge_atTop r).mono fun s l => .symm <| bot_unique <|
    (Sampling.window_mono Θ (S' := ∅) le_rfl le_rfl fun _ m i => by exact m (l.trans i.1)).trans (by simp)

theorem nonempty_series [Q.Gluing] [Q.Rationals] (h : HasSeries Q R t d) (D : Arithmetic.Depths t d) (diagonals : HasDiagonals S) (type : IsType φ) :
    Nonempty (Series R Q φ t d) := by
  have m (i) : MeasurableSet (level φ i) := (measurableSet_lt measurable_const type.measurable).iff (.const _)
  choose V mV proper close using fun a : _ × ℕ => exists_proper (m a.1) (Nat.one_div_pos_of_nat (n := a.2))
  choose α _ J r o s typ u usu out using fun a => h (V a) (mV a) (proper a)
  choose y rational _ sites glue using fun b : Σ a, α a => exists_glued D (r b.1 b.2) (o b.1 b.2)
  choose shape index out using out
  obtain ⟨c, far, -, good, usual, slow⟩ := exists_stages_slow (W := W) (p := fun _ _ => True)
    ((eventually_countable_forall.2 fun a => slow_eventually (q := fun _ => (· ∈ u a)) (.of_forall fun _ => usu a)).and <|
      eventually_countable_forall.2 fun b : _ × ℕ => slow_eventually (.of_forall fun _ => glue b.1 _ (Nat.one_div_pos_of_nat (n := b.2)))) (by simp)
  refine ⟨_, y, rational, sites, _, eventually_countable_forall.2 typ, good, usual, fun ξ N y' => ?_⟩
  refine (exists_isNear (classes diagonals) type (fun a => presented (shape a ξ) ξ.1 fun k => y' ⟨a, index a ξ k⟩) m mV close ξ.1).imp
    fun η h P B n A e σ k mem pos l avoid sound placed val => h _ _ congr($pos.1) fun a => ?_
  have ⟨i, j⟩ := slow ⟨P.toFar, n, _, far.comp l⟩ rfl avoid
  refine out a ξ P B n A N e _ (mem a) pos l (i a) fun m => ?_
  rw [val]
  obtain ⟨T, cT, oT⟩ := sites ⟨a, index a ξ m⟩
  have := HasLim.of_on cT fun i => oT (n i) (σ i)
  have := HasLim.of_on (by simp [countable_zone]) fun i => o a (index a ξ m) (n i) (P.p i).frob
  refine le_antisymm ?_ ?_ <;> refine red_le_of_reductionRankModulo A (sound.and ((D.tendsto.comp l).eventually_gt_atTop 0)) _ _ fun ε p => ?_ <;>
    obtain ⟨q, lt⟩ := exists_nat_one_div_lt p <;> filter_upwards [j (⟨a, index a ξ m⟩, q), placed] with i h m using le_trans (by simp) ((h _ m).trans lt.le)

variable (Q) in
theorem nonempty_remote (same : ∀ p, Θ.primes.div p = W.primes.div p) {s u} (typ : s ∈ typicalFar W) (usu : u ∈ usual Θ t) : Nonempty (Remote Q s u) := by
  obtain ⟨δ, p, small⟩ := ENNReal.exists_pos_mul_lt (a := 3) (by simp) one_ne_zero
  obtain ⟨bad, few, mem⟩ := Points.Legs.exists_bad typ same p
  obtain ⟨c, sound⟩ := exists_sound Q p
  obtain ⟨ε, e, sum⟩ := ENNReal.exists_pos_sum_of_countable' p.ne' ℕ
  choose n le rare using fun k => (usu _ (e k)).frequently.forall_exists_of_atTop k
  let B k := {x : PrimePlace L | t (n k) + 1 ≤ log x.1 ∧ (n k, x) ∉ u}
  have b s k : window Θ.primes 1 s (B k) ≤ ε k := by
    obtain l | l := le_total (t (n k)) s
    · exact (measure_mono fun _ => And.right).trans (rare k s l)
    · exact (Sampling.window_mono Θ (S' := ∅) le_rfl le_rfl fun x m i => by linarith [m.1, i.2]).trans (by simp)
  have : ∃ᶠ x in most Θ.primes, x ∉ bad ∪ {x | ¬Sound Q c x} ∪ ⋃ k, B k := fun h => small.not_ge <| by
    refine le_trans (by simp) (le_of_tendsto_of_tendsto (Motives.PrimeWeights.tendsto_window Θ.primes zero_le_one) ((most_iff.2 h 1).const_add (δ * 3)) ?_
      |>.trans_eq (add_zero _))
    filter_upwards [few, sound] with s few sound
    refine (measure_univ_le_add_compl (bad ∪ {x | ¬Sound Q c x} ∪ ⋃ k, B k)).trans (add_le_add ?_ (measure_mono fun _ => not_not.2))
    grw [measure_union_le, measure_union_le, measure_iUnion_le, few, sound, ENNReal.tsum_le_tsum (b s), sum]
    exact le_of_eq (by ring)
  obtain ⟨𝒲, l⟩ := Ultrafilter.exists_le _ (h := frequently_iff_neBot.1 this)
  obtain ⟨l, (h : ∀ᶠ _ in 𝒲.toFilter, _)⟩ := (le_inf_iff.1 l).imp_right le_principal_iff.1
  simp only [Set.mem_union, Set.mem_iUnion, B, Set.mem_ofPred, not_or, not_exists, not_and, not_not, eventually_and] at h
  refine ⟨𝒲, (hyperfilter ℕ).map n, c, l, (tendsto_atTop_mono le tendsto_id).mono_left Nat.hyperfilter_le_atTop, h.1.2, fun F k => mem F (k.eventually h.1.1),
    eventually_map.2 (.of_forall fun k => ?_)⟩
  filter_upwards [h.2, l (tendsto_log_most.eventually_ge_atTop (t (n k) + 1))] with x h using h k

end RankTwoForms.Same.Fixed
