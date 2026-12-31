import Gln.GaussianModel.RankTwo.BaseField.Covers.Places
import Gln.GaussianModel.Foundations.Motives.Reductions.Order
import Gln.GaussianModel.RankTwo.BaseField.Covers.LargePrimes

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Motives Lin.Sub Filter Topology Galois Places MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Z : Flow} {A X Y : L.Sub ι} {Θ : Integers.Theta L} {ε : ℝ}

theorem Remote.ae_regular (D : PrimeDivisors L RayPrime) (p) : ∀ᵐ v ∂placesOver D p, RegularPlace v ∧ 0 < order (D.div p) v := by
  filter_upwards [ae_order_pos D p, (placesOver_ac D p).ae_le (ae_hasOrder (D.div_nonneg p))] with v a b using ⟨HasOrder.regular b a, a⟩

theorem Remote.most_regular (D : PrimeDivisors L RayPrime) : ∀ᶠ x in most D, RegularPlace x.2 ∧ 0 < order (D.div x.1) x.2 :=
  most_le_likely (likely_of_ae (.of_forall (ae_regular D)))

def Unramified (D : PrimeDivisors L RayPrime) (F : SubField L) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : L.Sub ι⦄, F X → F Y →
  Tendsto (fun x : PrimePlace L => dist (val x.2 X) (val x.2 Y)) (likely D) (𝓝 (dist X Y))

variable [o : Nonempty Θ.Over]

variable (Θ) in
theorem ThetaPeriods.period : ∀ᶠ x in likely Θ.primes, ∀ (ι : Type) [Finite ι] (B : L.Sub ι), Θ.field B → val x.2 (Θ.tr x.1.frob B) = val x.2 B :=
  o.elim fun O => O.likely_period.mono fun _ ⟨u, _, h, e⟩ ι _ B m => by rw [← e, ← O.act_eq u m, h ι B (O.le m)]

theorem Cover.exists_period (N : Cover Θ Z) : ∀ᶠ x in likely Θ.primes, ∃ u ∈ N.act.periods x.2, N.posn u = x.1.frob := (ThetaPeriods.period Θ).mono fun x h => by
  obtain ⟨z, k⟩ := N.position_surjective x.1.frob
  obtain ⟨g, e⟩ := N.galExt.conjugate_point ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (N.act z) (point x.2) (point x.2) fun ι _ B m => by
    rw [N.apply_eq_tr _ m, k]; exact h ι B m
  exact ⟨g.1⁻¹ * z, fun ι _ B m => by simpa [m] using e (N.act.mem g.1⁻¹ m), by simp [N.mem_ker.1 g.2, k]⟩

variable [HasCopies L]

theorem Cover.unramified (N : Cover Θ Z) : Unramified Θ.primes N.field := fun _ _ _ _ a b => by
  obtain ⟨O⟩ := o
  obtain ⟨M, a, b⟩ := ((O.eventually_mem N a).and (O.eventually_mem N b)).exists
  simpa only [Function.comp_def] using (M.2.unramified a b).comp O.tendsto_likely

variable (Θ) in
theorem ThetaPeriods.unramified : Unramified Θ.primes Θ.field := Θ.cover.unramified

theorem Cover.dist_period (N : Cover Θ Z) (m : N.field A) (e : 0 < ε) : ∀ᶠ x in likely Θ.primes, ∀ u ∈ N.act.periods x.2, ∀ z, N.posn (z * u) = 0 →
    dist A (N.act (z * u) A) < dist (val x.2 A) (val x.2 (N.act z A)) + ε := by
  have := eventually_forall_dist (l := (likely Θ.primes).map fun x => (x.1.rat, x.2)) (Y := A) N.isCompact_ker (N.act.continuous m)
    (fun u => by simpa only [tendsto_map'_iff, Function.comp_def] using N.unramified (N.act.mem u m) m) e
  filter_upwards [eventually_map.1 this] with x h u k z p
  simpa only [N.act.val_mul k m, dist_comm] using h (z * u) p

theorem eventually_place (a : Θ.field X) (b : Θ.field Y) (e : 0 < ε) : ∀ᶠ p : RayPrime in cofinite, ∀ v : L.Place,
    (∃ t, ∀ z ∈ Θ.cover.act.periods v, posFlow.pos z ≠ t) → posFlow.of p.frob ∈ Θ.cover.act.periods v →
      ∀ u, exc X Y ≤ exc (val v (Θ.tr u X)) (val v (Θ.tr u Y)) + ε := by
  obtain ⟨O⟩ := o
  filter_upwards [((Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite).comp RayPrime.tendsto_rat).eventually
    (RayClassTheory.LongOrbit.eventually_orbit O.N (O.le a) (O.le b) e)] with p h v ⟨t, n⟩ per u
  let x := Maass.Legs.CoverPoint.place O.N v
  obtain ⟨u, rfl⟩ := O.position_surjective u
  obtain ⟨w, hw⟩ := O.position_surjective p.frob
  obtain ⟨z, m, pos⟩ := (x.mem_periods_base (u := Flow.line.real (Real.log p))).1 fun _ _ B m => by
    change val v _ = val v B
    rw [O.old.cover.apply_eq O.N.toAbove (u' := w) (by rw [← O.toLogPosition_fst, hw]; rfl) m, O.act_eq w (O.auxiliary_comparison m), hw]
    exact per _ _ (O.auxiliary_comparison m)
  obtain ⟨k, ne, pow⟩ := O.exists_pow_mem
  rw [← O.act_eq u a, ← O.act_eq u b]
  exact h p.2 x ⟨⟨t / k, fun z m pos => n (posFlow.of (O.posn ⟨_, pow z⟩))
    (fun ι _ B b => (congrArg _ (O.act_eq _ b).symm).trans (pow_mem m k _ _ (O.le b))) (by simp [O.toLogPosition_fst, pos, mul_div_cancel₀, ne])⟩, z, m, pos⟩ u

end RankTwoForms
