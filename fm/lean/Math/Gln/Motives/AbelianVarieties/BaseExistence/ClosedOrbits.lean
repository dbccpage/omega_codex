import Gln.Motives.AbelianVarieties.BaseExistence.Defs
import Gln.GaussianModel.Arakelov.Places.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.OrdinaryPrimesClosedOrbits

noncomputable section
namespace AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Motives.Fields NumberField MeasureTheory Filter Topology
open GaussianFoundations.Integers (Cover Realisation placesOver)
open GaussianFoundations.Motives.GaloisCurveConstruction (SameField Spread)
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Z : Flow}

theorem periods_ground [GaussianVarieties.Ground] : Periods GaussianVarieties.Setting.Θ := fun p => by
  refine (ae_withDensity_iff (measurable_order _).ennreal_ofReal).2 ((Arakelov.Places.ae_periods.and Arakelov.Places.ae_over).mono fun v h k t => ?_)
  have o : Arakelov.Places.Over (some p) v := (h.2 _).2 (by simpa [GaussianVarieties.Ground.primes_eq] using! k)
  have e := h.1.1 (some p) o
  refine (Arakelov.Places.mem_periods _).symm.trans ?_
  rw [e]; rfl

section Field
open GaussianFoundations.Galois
variable [HasCopies L] {Θ : Integers.Theta L} {N : Cover Θ Z} (R : Realisation N L')

omit [Sheaves L] [Places L] in
theorem base_field {ι : Type} [Finite ι] {X : L'.Sub ι} (a : R.base.Alg X) :
    (Θ.map R.ext.weak).field X ∧ ∀ u, (Θ.map R.ext.weak).cover.act u X = R.base.tr u X := by
  have mem : R.base.Alg ≤ (Θ.map R.ext.weak).field.toClass :=
    R.base.alg_le (SubField.closed _) (fun _ _ _ n => (Θ.map R.ext.weak).constants_le (R.base.C.neutral n))
      fun g z => SubField.perm_mem _ g ((Θ.map R.ext.weak).mem _)
  refine ⟨mem a, fun u => ?_⟩
  refine R.base.alg_ext (((Θ.map R.ext.weak).cover.act u).1.restrict mem) (R.base.tr u) (fun X n => ?_) (fun g z => ?_) a
  · exact ((Θ.map R.ext.weak).cover.act.const u (R.base.C.neutral n)).trans (R.base.tr_const n).symm
  · change (Θ.map R.ext.weak).cover.act u _ = _
    rw [R.base.tr_perm, R.base.tr_code]
    exact (((Θ.map R.ext.weak).cover.act u).map_perm g ((Θ.map R.ext.weak).mem _)).trans
      (congrArg (perm g ·) ((Θ.map R.ext.weak).cover.act_theta u _))

omit [Sheaves L] [Places L] in
theorem spread_of_ord (eq : ∀ p, (Θ.map R.ext.weak).primes.ord p =ᵐ[volume] R.base.ord p) : Spread (Θ.map R.ext.weak) (Θ.map R.ext.weak).primes := fun p ε e => by
  have : PrimeCrossings R.base := (GaloisCurveConstruction.arithmetic (GaloisCurveConstruction.toBase R)).primeCrossings
  obtain ⟨w, ψ, α, o, o', -, -, s⟩ := R.base.exists_steady p e
  have shift {ψ : ℝ → ℝ} (o : Rules.IsOpenProfile (ψ ∘ Flow.line.pos)) u :
      (Θ.map R.ext.weak).cover.act u (R.base.kernel w fun z => ψ (Flow.line.pos z - 0)) = R.base.kernel w fun z => ψ (Flow.line.pos z - Flow.line.pos u) := by
    simp only [sub_zero]
    exact ((base_field R ((R.base.factor w).alg_K _)).2 u).trans ((R.base.factor w).tr_K o.profile u)
  refine ⟨fun t => R.base.kernel w fun z => ψ (Flow.line.pos z - t), fun t => R.base.kernel w fun z => α (Flow.line.pos z - t),
    (base_field R ((R.base.factor w).alg_K _)).1, (base_field R ((R.base.factor w).alg_K _)).1, fun u => ⟨shift o u, shift o' u⟩, ?_⟩
  refine GaloisCurveConstruction.steady_map (Ext.id L') _ s (R.base.ord_nonneg p) (R.base.integral_ord p) fun B b t l => ?_
  have d := (Θ.map R.ext.weak).primes.div_nonneg p
  refine (lenAt_eq_lenMod _ (smul_nonneg l d) b).trans ?_
  exact (lenMod_congr (K := t • (Θ.map R.ext.weak).primes.ord p) (order_smul d l) _).trans (lenMod_congr ((eq p).const_smul t) _)

end Field

theorem isCyclic_line (c : GaussianFoundations.Curve L .line) [MovingDivisors c] [Graphs c] [GraphBoxes c] [Crossings.Arith c] (p) : FormsAsCovers.Graph.Base.IsCyclic c p := by
  have un : Crossings.Unramified c ⟨.id _, Function.surjective_id, fun _ => rfl⟩ p :=
    (Crossings.unramified_iff ..).2 (.of_forall fun v _ u _ z => Flow.line.ext (z.trans (by simp)))
  obtain ⟨f, -, pos, h⟩ := Crossings.exists_frob c ⟨.id _, Function.surjective_id, fun _ => rfl⟩ p
  exact (h un).image_stab.mono fun v h o => ⟨⟨v, f v, (Crossings.log_pos p).trans_eq (pos v).symm, SetLike.ext' ((Set.image_id _).symm.trans (h o))⟩, rfl, pos v⟩

theorem half_notMem {ℓ : ℝ} (l : 0 < ℓ) : ℓ / 2 ∉ AddSubgroup.zmultiples ℓ := fun m => by
  obtain ⟨n, e⟩ := AddSubgroup.mem_zmultiples_iff.1 m
  rw [zsmul_eq_mul] at e
  have : ((2 * n : ℤ) : ℝ) = (1 : ℤ) := mul_right_cancel₀ l.ne' (by push_cast; linarith)
  have := Int.cast_injective this
  omega

section Arith
variable [Grand.Arith L] {N : Cover (Grand.thetaCode L) Z} (R : Realisation N L') (h : Periods (Grand.thetaCode L))
  (h' : Periods ((Grand.thetaCode L).map R.ext.weak))
include h h'

theorem ae_length (p : Nat.Primes) : ∀ᵐ v ∂placesOver (R.ext.weak.primes (Grand.thetaCode L).primes) p,
    Flow.line.HasLength ((GaloisCurveConstruction.toBase R).curve.stab v) (Real.log p) := by
  have lp := Crossings.log_pos p
  have up := GaloisCurveConstruction.ae_stab (GaloisCurveConstruction.toBase R) (D := (Grand.thetaCode L).primes) (p := p) (Real.log p / 2) isClosed_empty
    ((h p).mono fun v k u m e => half_notMem lp ((k _).1 ⟨u, m, e⟩))
  refine (up.and (h' p)).mono fun v k => ?_
  obtain ⟨u, m, e⟩ := (k.2 _).2 (AddSubgroup.mem_zmultiples _)
  have s : u ∈ (GaloisCurveConstruction.toBase R).curve.stab v := fun ι _ X a =>
    (congrArg (val v ·) ((base_field R a).2 u)).symm.trans (m ι X (base_field R a).1)
  obtain ⟨ℓ, l⟩ := Crossings.exists_hasLength ((GaloisCurveConstruction.toBase R).curve.isClosed_stab v) s (e ▸ lp.ne') k.1
  obtain ⟨n, d⟩ := l.dvd u s
  obtain ⟨q, rfl⟩ := Crossings.exists_prime l
  have : p = q := Crossings.prime_eq (j := 1) (n := n) one_ne_zero (by rw [Nat.cast_one, one_mul]; exact e.symm.trans d)
  exact this ▸ l

theorem ord_eq_base (p : Nat.Primes) : (R.ext.weak.primes (Grand.thetaCode L).primes).ord p =ᵐ[volume] (GaloisCurveConstruction.toBase R).curve.ord p := by
  have d := (R.ext.weak.primes (Grand.thetaCode L).primes).div_nonneg p
  have i : Integrable ((R.ext.weak.primes (Grand.thetaCode L).primes).ord p) := integrable_order _
  have j := Crossings.integrable_ord (GaloisCurveConstruction.toBase R).curve p
  have e : ∫ v, (R.ext.weak.primes (Grand.thetaCode L).primes).ord p v = ∫ v, (GaloisCurveConstruction.toBase R).curve.ord p v :=
    ((integral_order d).trans (PrimeDivisors.divisorDegree_div ..)).trans (Crossings.integral_ord (GaloisCurveConstruction.toBase R).curve p).symm
  have n := Crossings.ord_nonneg (GaloisCurveConstruction.toBase R).curve p
  obtain k | k := (FormsAsCovers.Graph.Base.isSteady_prime (GaloisCurveConstruction.toBase R) p).le_or_le d
    (((GaloisCurveConstruction.toBase R).curve.hasZeros Main.riemann).out (GaloisCurveConstruction.arithmetic (GaloisCurveConstruction.toBase R))) (isCyclic_line _ p) zero_le_one
  · refine ((integral_eq_iff_of_ae_le j i (k.mono fun v k => ?_)).1 e.symm).symm
    exact (n v).eq_or_lt.elim (fun z => z.ge.trans (order_nonneg ..)) fun z => (one_mul _).ge.trans (k z)
  · have l := (ae_withDensity_iff (measurable_order _).ennreal_ofReal).1 (ae_length R h h' p)
    refine (integral_eq_iff_of_ae_le i j ((k.and (l.and (GaloisCurveConstruction.toBase R).curve.isLocal)).mono fun v k => ?_)).1 e
    refine (le_or_gt ((R.ext.weak.primes (Grand.thetaCode L).primes).ord p v) 0).elim (·.trans (n v)) fun z => ?_
    exact (k.1 (k.2.2.ord_pos (k.2.1 (ENNReal.ofReal_pos.2 z).ne'))).trans_eq (one_mul _)

end Arith

theorem spread_of_periods [Grand.Arith L] {N : Cover (Grand.thetaCode L) Z} (R : Realisation N L') (h : Periods (Grand.thetaCode L))
    (h' : Periods ((Grand.thetaCode L).map R.ext.weak)) : Spread ((Grand.thetaCode L).map R.ext.weak) ((Grand.thetaCode L).map R.ext.weak).primes :=
  spread_of_ord R (ord_eq_base R h h')

theorem spread_same {Θ Θ' : Integers.Theta L} {D} (s : Spread Θ D) (same : SameField Θ Θ') : Spread Θ' D := fun p ε e =>
  let ⟨X, Y, x, y, act, k⟩ := s p ε e
  ⟨X, Y, same.field.ge x, same.field.ge y, fun u =>
    ⟨(Θ'.cover.apply_eq (same.cover Θ.cover).toAbove rfl (same.field.ge x)).trans (act u).1,
      (Θ'.cover.apply_eq (same.cover Θ.cover).toAbove rfl (same.field.ge y)).trans (act u).2⟩, k⟩

theorem ord_eq_of_spread [Integers.Large L] {Θ Θ' : Integers.Theta L} {D} (s : Spread Θ D) (same : SameField Θ Θ') {K : Cover Θ' Z} (R : Realisation K L') (p) :
    (R.ext.weak.primes D).ord p =ᵐ[volume] R.curve.ord p :=
  have : PrimeCrossings R.curve := (GaloisCurveConstruction.arithmetic R).primeCrossings
  (spread_same s same).ord_eq R p

end AbelianMotives.BaseExistence₄
