import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.CoarseUltrapower
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.CharacteristicZero

noncomputable section
namespace SteinbergRankThree.Gauss.Primes.Seq
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Maass Maass.Remote Filter Topology RankTwoForms
open RankTwoForms.ValuedField (red test)
open GaussianFoundations.Motives (RegularPlace)
open Maass.Adic (Scalars)
open Maass.Reduction (Coarse aut incl_aut)
open Maass.Reduction.Valuation (excessAtDepth₂ excAt_eq_rkAt exc_val_le_excessAtDepth)
open Maass.Reduction.ValuationRanks.Valuations

variable {L Ω Ω' : Lin} [World L] [Tensor Ω] [Tensor Ω'] {ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}

theorem aut_mul (z z') (X : N.field.lin.Sub ι) : aut N (z * z') X = aut N z' (aut N z X) :=
  N.field.incl.eq_iff.1 (by simp only [incl_aut, N.act.mul_apply _ _ (N.field.incl_mem X)])

variable [Sheaves L] [Places L] {v : L.Place}

variable (N v) in
def Shallow (ξ : Galois.Point N.field.lin Ω) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) (X), rk ((ξ X).map f) = rkAt v 0 f (N.field.incl X)

namespace Shallow
variable {ξ : Galois.Point N.field.lin Ω} {ξ' : Galois.Point N.field.lin Ω'} (h : Shallow N v ξ) {X Y : N.field.lin.Sub ι} {z : Z}

def point : Legs.CoverPoint N Ω where
  toFun X := ξ (N.field.toLin X)
  le := N.act.constants_le
  rk_eq m := (ξ.rk_eq _).trans (N.field.toLin.rk_eq m)
  le_comap x y l := ξ.le_comap (N.field.incl.le_iff.1 (by simpa [x, y]))
  map_perm g _ m := by rw [N.field.toLin.map_perm g m, ξ.map_perm]
  map_map f X n := by
    have m := N.act.constants_le n
    rw [N.field.toLin.map_map f m]
    exact (eq_of_le_of_rk_le (ξ.map_le ..) (by rw [h, ξ.rk_eq, ← N.field.incl.rk_eq, Hom.map_map, N.field.incl_toLin m, rkAt_neutral (n := n)])).symm

include h

theorem excess_eq_excessAt (X Y : N.field.lin.Sub ι) : exc (ξ X) (ξ Y) = excessAtDepth₂ v 0 (N.field.incl X) (N.field.incl Y) := by
  rw [excAt_eq_rkAt, ← Lax.map_prod, ← h, Lax.map_prod, ← Lin.Sub.sup_eq_map, exc]; simp

theorem congr (k : Shallow N v ξ') (e : ξ X = ξ Y) : ξ' X = ξ' Y := by
  apply le_antisymm <;> rw [← excess_eq_zero₂, k.excess_eq_excessAt, ← h.excess_eq_excessAt, e, excess_self₃]

theorem val_eq {X Y : L.Sub ι} (x : N.field X) (y : N.field Y) (e : h.point X = h.point Y) : val v X = val v Y := by
  rw [← N.field.incl_toLin x, ← N.field.incl_toLin y]
  apply le_antisymm <;> refine excess_eq_zero₂.1 (le_antisymm ((exc_val_le_excessAtDepth v 0 _ _).trans_eq ?_) (exc_nonneg ..)) <;>
    rw [← h.excess_eq_excessAt, show ξ _ = ξ _ from e, excess_self₃]

theorem period (m : z ∈ h.point.periods) : z ∈ N.act.periods v := fun ι _ X x => h.val_eq (N.act.mem z x) x (m ι X x)

theorem point_act (z) (X : N.field.lin.Sub ι) : h.point (N.act z (N.field.incl X)) = ξ (aut N z X) := rfl

theorem aut_eq (m : z ∈ h.point.periods) (X : N.field.lin.Sub ι) : ξ (aut N z X) = ξ X :=
  (m ι _ (N.field.incl_mem X)).trans (congrArg (ξ ·) (N.field.toLin_incl X))

theorem isOver [HasCopies L] {p θ} (k : IsFrob N p v θ) : Reduction.Primes.IsOver h.point p := by
  refine ⟨k.orbit.moved.imp fun s => .imp fun t => mt (h.val_eq (N.le (Θ.mem s)) (N.le (Θ.mem t))), θ, fun ι _ X x => ?_, k.pos⟩
  have y := N.act.mem θ x
  refine eq_of_le_of_rk_le (excess_eq_zero₂.1 ((h.excess_eq_excessAt ..).trans ?_)) (by rw [h.point.rk_eq x, h.point.rk_eq y, (N.act θ).rk_eq x])
  rw [N.field.incl_toLin x, N.field.incl_toLin y, excAt_eq_rkAt, k.agree x, sub_self]

end Shallow

theorem tendsto_mean {f : Mat ι κ} {X : L.Sub ι} {l : Filter ℝ} [l.IsCountablyGenerated] {y} (e : IsEnd l) (h : Tendsto (rkAt v · f X) l (𝓝 y)) :
    Tendsto (fun θ => ∫ t in 0..1, rkAt v (t * θ) f X) l (𝓝 y) := by
  simpa using intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := MeasureTheory.volume) (a := 0) (b := 1) (f := fun _ => y)
    (F := fun θ t => rkAt v (t * θ) f X) (fun _ => Nat.card κ) (.of_forall fun θ => ((monotone_rkAt v f X).measurable.comp (measurable_mul_const θ)).aestronglyMeasurable)
    (.of_forall fun _ => .of_forall fun _ _ => (abs_of_nonneg (rkAt_nonneg ..)).trans_le (rkAt_le_card ..)) intervalIntegrable_const
    (.of_forall fun t m => h.comp (e.mul (by simpa using m.1)))

variable [Integers.Large L] {θ : Z} {d : ℝ}

theorem exists_shallow (r : RegularPlace v) : ∃ (Ω : Lin) (_ : Tensor Ω) (ξ : Galois.Point N.field.lin Ω), Shallow N v ξ := by
  obtain ⟨c, -⟩ := Reduction.exists_coarse N r (hyperfilter ℕ)
  exact ⟨_, _, c.ρ.after (udiag _ _), fun _ _ _ _ f X => 
    tendsto_nhds_unique ((c.tendsto_rk f fun _ => X).congr fun _ => tendsto_const_nhds.limUnder_eq) (tendsto_rkAt_right ..)⟩

variable (r : RegularPlace v) (h : HasScale N.field v) (p : 0 < d)
  (m : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X a}, N.field X → 0 ≤ a → rkAt v (d * a) f (N.act θ X) = rkAt v a f X)
include p m

theorem rkAt_zpow (j : ℤ) (f : Mat ι κ) (X) {a} (z : 0 ≤ a) : rkAt v (d ^ j * a) f (N.field.incl (aut N (θ ^ j) X)) = rkAt v a f (N.field.incl X) := by
  have step (j : ℤ) := m f (N.field.incl_mem (aut N (θ ^ j) X)) (a := d ^ j * a) (by positivity)
  simp only [← incl_aut, ← aut_mul, ← zpow_add_one, ← mul_assoc, ← zpow_one_add₀ p.ne', add_comm (1 : ℤ)] at step
  induction j using Int.induction_on with
  | zero => simp [N.act.one_apply (N.field.incl_mem X)]
  | succ j h => rw [step, h]
  | pred j h => rw [← step, sub_add_cancel, h]

theorem dilates {𝒰} (c : Coarse N v 𝒰) (u) : (ruler c u r h).ScalesOrders (fun j => (aut N (θ ^ j)).upow 𝒰) d where
  pos := p
  add i j X := by obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X; simp only [SitedFieldEmbedding.uprod_ultralimit, add_comm i, zpow_add, aut_mul]
  induces j := by
    have e ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) (X) : rk ((c.ρ ((aut N (θ ^ j)).upow 𝒰 X)).map f) = rk ((c.ρ X).map f) := by
      obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
      rw [SitedFieldEmbedding.uprod_ultralimit]
      exact tendsto_nhds_unique_of_eventuallyEq ((c.tendsto_rk f _).comp (IsEnd.mul (.inl rfl) (zpow_pos p j))) (c.tendsto_rk f X)
        (eventually_mem_nhdsWithin.mono fun a z => by simp only [Function.comp, rkAt_zpow p m j f _ (le_of_lt z)])
    obtain ⟨z, k⟩ := exists_point_factor c.ρ (c.ρ.after ((aut N (θ ^ j)).upow 𝒰)) (fun Y => c.onto Y) fun _ _ _ _ f X => (e f X).le
    refine ⟨z.toSitedFieldEmbedding fun ι _ X Y => ?_, fun _ _ X => (k X).symm⟩
    obtain ⟨A, a⟩ := c.onto (X.prod Y)
    rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← Lax.map_prod, ← a, k]; exact (e _ A).ge
  pure j := by
    rintro ⟨g, k, rfl⟩
    refine ⟨_, k.map r h (aut N (θ ^ j)).toHom (zpow_pos p j) fun X _ => rkAt_zpow p m j _ X, Units.ext (Lin.Map.graph_injective ?_)⟩
    rw [val_mapAut, ← Hom.map_graph, graph_ultralimitAut, graph_ultralimitAut, SitedFieldEmbedding.uprod_ultralimit]; simp only [Hom.map_graph]; rfl

include r h

theorem exists_valued [HasNumbers] [zero : CharZero (Scalars L)]
    (fin : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X}, N.field X → Tendsto (rkAt v · f X) atTop (𝓝 (rk (X.map f)))) :
    ∃ (M : Lin) (_ : Tensor M) (_ : ValuedField M) (old : SitedFieldEmbedding N.field.lin M) (frob : ℤ → SitedFieldEmbedding M M), Shallow N v (red.after old) ∧
      (∀ j, IsScalingEmbedding (frob j) (d ^ (-j))) ∧ ∀ {ι : Type} [Finite ι] (j),
        (∀ i (X : M.Sub ι), frob (i + j) X = frob i (frob j X)) ∧ ∀ X : N.field.lin.Sub ι, frob j (old X) = old (aut N (θ ^ j) X) := by
  obtain ⟨c, C⟩ := Reduction.exists_coarse N r (hyperfilter ℕ)
  have := (charZero_iff (udiag (hyperfilter ℕ) _)).1 ((charZero_iff N.field.incl).2 zero)
  have u := Nat.hyperfilter_le_atTop
  obtain ⟨V⟩ := HasNumbers.out C (dilates r h p m c u)
  choose τ pure using (ruler c u r h).exists_pure
  let x := V.old.after (udiag _ _)
  have lim {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X} {l : Filter ℝ} [l.IsCountablyGenerated] {y} (e : IsEnd l)
      (t : Tendsto (rkAt v · f (N.field.incl X)) l (𝓝 y)) : Tendsto (test · f (x X)) l (𝓝 y) := (tendsto_mean e t).congr' (e.pos.mono fun s z => by
    refine .trans ?_ (V.test_compatible pure f _ z).symm
    beta_reduce
    rw [intervalIntegral.integral_comp_mul_right (rkAt v · f _) z.ne', intervalIntegral.integral_comp_mul_right (fun t => upTo c.ρ (τ t) f _) z.ne']
    exact congrArg _ (intervalIntegral.integral_congr_ae (((scalesPos c u r h pure f X).ae_eq (monotone_rkAt _ _ _)).mono fun t e m => by
      simpa using e (by simpa [z.le] using m.1))))
  refine ⟨V.L, _, V.valued, x.toSitedFieldEmbedding fun ι _ X Y => ?_, V.frob, fun _ _ _ _ f X => ?_, V.frob_scales, fun j => ⟨fun i => V.frob_add i j, fun X => ?_⟩⟩
  · rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← Lax.map_prod, ← N.field.incl.rk_eq, Hom.map_map]
    exact (tendsto_nhds_unique (lim (.inr rfl) (fin _ (N.field.incl_mem _))) (ValuedField.tendsto_test_atTop _ _)).le
  · exact tendsto_nhds_unique (ValuedField.tendsto_test_zero _ _) (lim (.inl rfl) (tendsto_rkAt_right ..))
  · exact (V.frob_compat_base j _).trans (congrArg (V.old ·) (SitedFieldEmbedding.uprod_ultralimit ..))

end SteinbergRankThree.Gauss.Primes.Seq
