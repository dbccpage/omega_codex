import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Intrinsic.Limit
import Gln.GaussianModel.RankTwo.Points.Levels.Frobenius
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.MeanOverPlaces
import Gln.GaussianModel.RankTwo.Lattices.Mertens

noncomputable section
namespace RankTwoForms.Integers.Pascal.Intrinsic
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Planes Points.Levels Filter Topology Set MeasureTheory
open Maass.Reduction.ValuationRanks.Valuations (ord)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} (same : ∀ p, Θ.primes.div p = W.primes.div p)
include same

theorem nonempty_tower : Nonempty (Tower W Θ) := by
  obtain ⟨Λ, -⟩ := Levels.exists_fresh W countable_empty
  obtain ⟨g, h, -⟩ := exists_copies ℕ countable_empty Λ.finite.countable countable_empty (by simp)
  refine ⟨fun ξ => Λ.width (.exp ξ.1), fun _ => Λ.scale_width (Real.exp_pos _), fun _ => ⟨fun i => (Λ.frame _).move (g i), by simpa [Λ.sites_frame] using h.pairwise⟩,
    ⋃ i, g i '' Λ.sites, by simp [Legs.sites, Λ.sites_frame], fun ⟨i, b, t⟩ ⟨m, k⟩ => ?_⟩
  have key s (y : FldInt) : Crosses Θ fun ξ => explicit (Λ.move (g i)) (.exp ξ.1) s (intEmb y) :=
    .of_bounds (D := 2 * classDeg) (fun _ => Frame.bdl_frame_kernel _) (fun _ => ht_explicit_le _ (Real.exp_pos _) s y) fun h o => .of_forall fun p t => by
      have := classDeg_pos
      have k := distAt_explicit_le (Λ.move (g i)) p (Real.exp_pos t.1) (θ := classDeg * h * .exp t.1) (by positivity) s (algebraMap _ _ y)
      rw [embH_algebraMap, distAt_comm (modulus_power (by positivity)).1, power_eq, ← same] at k
      rw [Prod.fst_add, Real.exp_add, p.frob_fst, Real.exp_log (prime_pos p), mul_comm _ (p : ℝ)]
      convert k using 1
      · congr 2; field_simp
      · field_simp
  obtain _ | b := b
  · convert key ⟨t, 0, le_rfl, m.1, m.2⟩ 0 using 2
    exact (eq_of_le_of_rk_le inf_le_left ((rk_step_eq _ none m).trans ((sub_zero t).symm.trans (rk_explicit (Λ.move (g i)) _ ⟨t, 0, le_rfl, m.1, m.2⟩ _).symm)).le).symm
  obtain ⟨y, rfl⟩ := k b rfl
  exact key ⟨1, t, m.1, m.2, le_rfl⟩ y

variable {Q : Square Θ} [Q.Crossings]

variable (Q) in
theorem exists_place : ∃ p v, 0 < Q.unit (p, v) ∧ 0 < ord (power W p 1) v := by
  obtain ⟨c, o, h⟩ := Square.Crossings.comparable (Q := Q) 2⁻¹ (by simp)
  obtain ⟨p, h⟩ := h.exists
  refine ⟨p, by_contra fun n => ENNReal.one_half_lt_one.not_ge (h.trans' (measure_univ.ge.trans (measure_mono_ae ?_)))⟩
  filter_upwards [(placeLaw Θ.primes p).ae_ord_pos] with v l _ m
  have pos : 0 < 1 * Real.log p / classDeg := by have := log_prime_pos p; have := classDeg_pos; positivity
  refine n ⟨v, (Square.Crossings.unit_nonneg _).lt_of_ne fun u => by simpa [← u] using o.trans_le m.1, ?_⟩
  rw [power_eq, ← same, ord_place_smul v (Θ.primes.div_nonneg p) pos.le]; positivity

theorem _root_.RankTwoForms.Square.Models.of_three [HasCopies L] (h : Q.Models W threePoints) (s) : Q.Models W s := models_iff.2 fun ε e => by
  obtain ⟨P⟩ := nonempty_tower same
  obtain ⟨p, v, u, above⟩ := exists_place same Q
  have model {S : Set Site} {δ A} (c : S.Countable) (m : ∀ b t, Θ.field (A b t) ∧ On S (A b t)) (h : Always Q S (Fits W δ Θ threePoints A)) : IsModel W Θ S δ A :=
    ⟨c, m, fun F T ξ s i d => (h _ F T (s ▸ Real.exp_pos _) i d p v u above ξ (by simp [s])).imp fun _ => .imp_right And.right⟩
  replace e : 0 < ε / 5 := by positivity
  obtain ⟨N, sub, fin, net⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).finite_cover_balls e
  obtain ⟨δ, d, H⟩ := (s.eventually_all.2 fun b _ => fin.eventually_all.2 fun t m => P.exists_point b (sub m) e).exists_gt
  obtain ⟨A, S, d, c, o, fits⟩ := exists_fresh h d (P.sites_legs 0 ▸ (P.legs 0).countable)
  have key : ∀ b ∈ s, ∀ t ∈ N, ∀ᶠ T in Site.large, ∃ B ∈ known Θ T, ∀ (M : Width τ) [M.Linear] F (ξ : Posn) U, M.scale = Real.exp ξ.1 →
      Fits W δ Θ threePoints A M F ξ U → dist (step F b t) (seen Θ ξ U B) ≤ ε / 5 + 3 * (ε / 5) := fun b m t l => by
    obtain ⟨f, poly, steady, near⟩ := H b m t l (model c o fits) d.symm
    obtain ⟨B, mem, k⟩ := (Tower.Good.mk c d.symm poly steady).exists_mem (fun δ d => let ⟨A, S, c, o, h⟩ := models_iff.1 h δ d
      ⟨A, S, fun g => model (c.image g) (by simpa [on_perm] using o) (h.move (fun b t => (o b t).1) g)⟩) Q.O e
    exact (eventually_on B).mono fun T o => ⟨B, ⟨mem, o⟩, fun M _ F ξ U s f => (dist_triangle ..).trans (add_le_add (near M F ξ U s f) (dist_back.trans_le (k ξ)))⟩
  obtain ⟨T, c', key⟩ := Site.exists_large (s.eventually_all.2 fun b m => fin.eventually_all.2 (key b m))
  choose! B mem key using key
  choose! r m near using fun t l => mem_iUnion₂.1 (@net t l)
  classical
  refine ⟨fun b t => if b ∈ s ∧ t ∈ Icc 0 1 then B b (r t) else ⊥, _, c.union c', fun b t => ?_, fits.mono subset_union_left fun M _ F ξ U s f b k t l => ?_⟩
  · beta_reduce; split_ifs with h; exacts [known_mono subset_union_right (mem b h.1 _ (m t h.2)), ⟨Class.bot _, Class.bot _⟩]
  beta_reduce; rw [ite_eq_left ⟨k, l⟩]
  exact (dist_triangle ..).trans ((add_le_add ((dist_step F b l (sub (m t l))).trans_le (le_of_lt (near t l))) (key b k _ (m t l) M F ξ U s f)).trans (by linarith))

end RankTwoForms.Integers.Pascal.Intrinsic
