import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.GaloisClasses
import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.ReducedMeans
import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.Points
import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.SmallPlaceSets
import Gln.GaussianModel.RankTwo.Arithmetic.Defs
import Gln.GaussianModel.RankTwo.Arithmetic.FieldProperties
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.PrimePowers

noncomputable section
namespace RankTwoForms.Arithmetic.ArithmeticSynthesis
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Maass Descent Filter Topology Set MeasureTheory
open Planes (power Coordinate)
open Remote (rkAt IsReduction)
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] {I J ι κ : Type} [Finite ι] [Finite κ]

variable {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {c : ℝ}

variable [HasCopies L] {𝒰 : Ultrafilter I}

omit [Sheaves L] [Places L] in
theorem ultrapower_constants_condition (X : (FieldUltrapower 𝒰 L).Sub ι) : old ((constants L).upow 𝒰) X :=
  le_baseConstants_of_swaps (SubField.Swaps.upow (k := constants L) (F := ⊤) (.of_hasSwaps HasCopies.swaps) 𝒰) (by simp [SubField.upow])

omit [Sheaves L] [Places L] in
theorem rich_of_ultrapower_le {F} (l : (constants L).upow 𝒰 ≤ F) : F.Rich := ((Integers.rich le_rfl).upow 𝒰).hasPackingsAndSwaps_of_le_of_le l fun _ _ X _ => ultrapower_constants_condition X

variable [Complete Ω] {S : GenericSurface Ω} {τ : Scale} {W : AllFields τ L} (same : ∀ p, Θ.primes.div p = W.primes.div p)
include same

theorem exists_path {x : I → PrimePlace L} {σ : I → LogLeg} {ξ} (big : Tendsto σ 𝒰 remote) (pos : Tendsto (fun i => σ i - (x i).1.leg.log) 𝒰 (𝓝 ξ))
    (s : ∀ᶠ i in 𝒰, Sound Q c (x i)) :
    Tendsto (fun i => ((x i).1 : ℕ)) 𝒰 atTop ∧ Nonempty (ValuedLimit 𝒰 (fun _ => L) fun i => testAt (power W (x i).1 1) (x i).2) := by
  have t : Tendsto (fun i => ((x i).1 : ℕ)) 𝒰 atTop := by
    exact tendsto_natCast_atTop_iff.1 ((Real.tendsto_exp_atTop.comp ((tendsto_remote.1 big).atTop_add pos.fst_nhds.neg)).congr (by simp [Real.exp_log (prime_pos _)]))
  have : Unbounded (𝒰 : Filter I) := ⟨_, t⟩
  exact ⟨t, by simpa using (ValuedLimit.exists_of_places 𝒰 (fun _ => L) (θ := 1) (fun i => .power W (x i).1 one_pos) (fun i => (x i).2)
    (s.mono fun i s => ⟨by rw [ord_power_pos W _ one_pos, ← same, s.ord_eq]; exact s.order_pos, one_pos⟩)).nonempty⟩

variable {Y : Coordinate W} {R : S.Realises Y} {𝒞 : Choice S W} {P : Path W} (B : P.Chosen R 𝒞) {d d' : P.I → ℝ}

theorem exists_residue (s : ∀ᶠ i in P.𝒰, Sound Q c (P.x i)) (big : Tendsto d P.𝒰 atTop) {K : Lin} [Tensor K] [Complete K] {x : Point (FieldUltrapower P.𝒰 L) K}
    (r : IsReduction P.v (fun i => d i * Q.unit (P.x i)) (𝓝[>] 0) x) :
    ∃ (A : B.Residue Q d) (e : SitedFieldEmbedding A.k K), ∀ {ι : Type} [Finite ι] (X : (FieldUltrapower P.𝒰 L).Sub ι), e (A.red X) = x X := by
  obtain ⟨σ, k⟩ := exists_partialFieldEmb x (F := (constants L).upow P.𝒰) (by
    rintro _ _ _ _ f _ ⟨X, _, n, rfl⟩
    refine le_of_forall_lt_imp_le_of_dense fun c l => r.le_rk_map (.of_forall fun h => ?_)
    simpa only [Remote.rkAt_neutral _ _ _ (n _)] using (tendsto_rk_ultralimit P.𝒰 fun i => (X i).map f).eventually_const_le (by simpa using l))
  obtain ⟨N, _, _, _, y, e, onto, eq⟩ := exists_image x (.id _) (rich_of_ultrapower_le le_rfl) (fun _ _ X _ => ⟨X, trivial, rfl⟩) (fun _ _ X _ => ultrapower_constants_condition X) σ fun X _ => k X
  replace r : IsReduction P.v (fun i => d i * Q.unit (P.x i)) (𝓝[>] 0) y := fun _ _ _ _ f X _ => by rw [← e.rk_eq, Hom.map_map, eq]; exact r f X
  obtain ⟨z, h⟩ := onto.exists_point P.limit.point fun _ _ _ _ f X => by
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    refine P.limit.rk_map_le_iff.2 fun θ p ε l => ((r.rkAt_lt_of_shallow (b := fun i => ord (power W (P.p i) 1) (P.v i) * θ) ?_ (lt_add_of_pos_right _ l)).mono
      fun i l => (meanAt_le _ _ _ (mul_nonneg ENNReal.toReal_nonneg p.le)).trans l.le)
    refine Eventually.frequently (eventually_nhdsWithin_of_forall fun h (q : 0 < h) => ?_)
    filter_upwards [s, big.eventually_ge_atTop (θ / (h * c))] with i s l
    have := s.pos; have := s.unit_pos
    grw [← l, ← s.le, ord_power W _ _ zero_le_one, ← same, s.ord_eq]
    field_simp; exact div_le_self (mul_pos (log_prime_pos _) s.order_pos).le (Nat.one_le_cast.2 fldDeg_pos)
  have comm {ι : Type} [Finite ι] (X : S.const.lin.Sub ι) : z (y (R.atLegs P.generic (S.const.incl X))) = B.f X := by
    rw [h, ← B.embeds.eq_point _ (S.const.incl_mem X), S.const.toLin_incl]
  let f := (y.after (R.atLegs P.generic).toSitedFieldEmbedding).toSitedFieldEmbedding fun _ _ X Y => .trans (by simp [comm, ← Hom.map_sup]) (z.rk_sup_le _ _)
  exact ⟨⟨⟨N, f⟩, y, r, onto, fun _ => rfl, ⟨z, Point.ext fun _ _ => comm⟩, h⟩, e, eq⟩

end RankTwoForms.Arithmetic.ArithmeticSynthesis
