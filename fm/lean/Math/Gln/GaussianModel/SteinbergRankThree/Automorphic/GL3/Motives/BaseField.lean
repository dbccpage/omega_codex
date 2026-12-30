import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Main

noncomputable section
namespace SteinbergRankThree.Full
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.GaloisCurveConstruction Filter Topology Set GaussianFoundations.Integers GaussianFoundations.Galois GaussianFoundations.Places MeasureTheory

open GaussianFoundations.Sheaf GaussianFoundations.Graphs GaussianFoundations.Crossings in
theorem exists_spread_keeps {L₀ : Lin} [World L₀] (Θ : Integers.Theta L₀) (s : (Neutral : Class L₀).HasSwaps) :
    ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (φ : Ext L₀ L) (D : _), φ.Keeps ∧ Integers.Large L ∧ Saturated L ∧ Spread (Θ.map φ.weak) D := by
  classical
  obtain ⟨L₁, _, φ₁, k₁, _⟩ := GaussianFoundations.Large.exists_large Θ.primes s
  obtain ⟨L₂, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out (Θ.map φ₁.weak).cover
  have : PrimeCrossings R.base := (AllCrossings.out (arithmetic (toBase R))).2
  let J p v := if ∀ q ≠ p, R.base.ord q v = 0 then R.base.ord p v else 0
  have eq p : R.base.ord p =ᵐ[volume] J p := by
    filter_upwards [ae_all_iff.2 fun q => ae_all_iff.2 fun n : q ≠ p => R.base.ord_disjoint n] with v h using by grind
  have pos p : 0 ≤ J p := fun v => ite_nonneg (R.base.ord_nonneg p v) le_rfl
  have j p : Divisible (J p) := .congr (fun _ l => (R.base.regular_ord p l).imp fun _ h => h.2) (eq p)
  obtain ⟨L₃, _, φ₃, u, k₃, s, dis, h⟩ := exists_divisors L₂
  let D : PrimeDivisors L₃ Nat.Primes := ⟨fun p => u _ (j p), fun p => (h ..).1 (pos p),
    fun p => (h ..).2.1.trans ((integral_congr_ae (eq p)).symm.trans (R.base.integral_ord p)), fun {p q} n => dis _ _ _ _ (funext fun v => by
      have := R.base.ord_nonneg p v; have := R.base.ord_nonneg q v; simp only [Pi.inf_apply, Pi.zero_apply, J]; grind)⟩
  obtain ⟨L, _, φ₄, k₄, large, c⟩ := exists_large D (s R.swaps)
  let χ := φ₄.comp φ₃
  refine ⟨L, _, inferInstance, inferInstance, χ.comp (R.ext.comp φ₁), φ₄.weak.primes D, (k₄.comp k₃).comp (R.keeps.comp k₁), large,
    CopiesDivisors.saturated c large.swaps, fun p ε e => ?_⟩
  set Θ' := Θ.map (χ.comp (R.ext.comp φ₁)).weak
  have const {ι : Type} [Finite ι] {X : L₂.Sub ι} (n : R.base.C X) : Neutral (χ X) := χ.neutral_iff.2 (R.base.C.neutral n)
  let K : SubField L₂ := ⟨R.base.Alg, R.base.closed_alg, fun _ _ => R.base.alg_perm.2⟩
  have mem : K ≤ Θ'.field.preimage χ.toFieldEmbedding :=
    R.base.alg_le (SubField.closed _) (fun _ _ _ n => Θ'.constants_le (const n)) fun g z => SubField.perm_mem _ g (Θ'.mem _)
  have act u {X : L₂.Sub Unit} (a : R.base.Alg X) : Θ'.cover.act u (χ X) = χ (R.base.tr u X) :=
    R.base.alg_ext ((Θ'.cover.act u).comp (χ.toFieldEmbedding.toPartialFieldEmb K) mem).1 (χ.toFieldEmbedding.compPartialFieldEmb (F := K) ⟨R.base.tr u, fun _ _ _ => R.base.tr_perm ..⟩).1
      (fun X n => (Θ'.cover.act.const u (const n)).trans (congrArg (χ ·) (R.base.tr_const n).symm)) (fun g z => by
        change Θ'.cover.act u (χ _) = χ (R.base.tr u _)
        rw [R.base.tr_perm, R.base.tr_code, χ.map_perm, χ.map_perm]
        exact ((Θ'.cover.act u).map_perm g (Θ'.mem _)).trans (congrArg (perm g ·) (Θ'.cover.act_theta u _))) a
  obtain ⟨w, ψ, α, o, o', -, -, s⟩ := R.base.exists_steady p e
  have shift {ψ : ℝ → ℝ} (o : Rules.IsOpenProfile (ψ ∘ Flow.line.pos)) u :
      Θ'.cover.act u (χ (R.base.kernel w fun z => ψ (Flow.line.pos z - 0))) = χ (R.base.kernel w fun z => ψ (Flow.line.pos z - Flow.line.pos u)) := by
    simp only [sub_zero]
    exact (act u ((R.base.factor w).alg_K _)).trans (congrArg (χ ·) ((R.base.factor w).tr_K o.profile u))
  refine ⟨fun t => χ (R.base.kernel w fun z => ψ (Flow.line.pos z - t)), fun t => χ (R.base.kernel w fun z => α (Flow.line.pos z - t)),
    mem ((R.base.factor w).alg_K _), mem ((R.base.factor w).alg_K _), fun u => ⟨shift o u, shift o' u⟩,
    steady_map χ _ s (R.base.ord_nonneg p) (R.base.integral_ord p) fun B b t l => ?_⟩
  rw [WeakExt.primes_div, Ext.weak_div, ← map_smul]
  exact (φ₄.lenAt_eq _ _ (φ₃ B)).trans (((h ..).2.2.2 _ b t l).trans (lenMod_congr ((eq p).const_smul t).symm _))

theorem exists_ground {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [Saturated L] [HasReadings L] {Θ : Integers.Theta L} {D}
    (s : Spread Θ D) {M₀ : Cover Θ (.prod GalQ)} (t : TrueFrobenius M₀) : ∃ Θ' F, Θ'.primes = D ∧ SameField Θ Θ' ∧ SlidingFunctions.Ground Θ' F := by
  choose L' _ _ _ R using fun Z (N : Cover Θ Z) => CoversAreCurves.out N
  replace R Z N := (R Z N).some
  have curves {Z : Flow} (N : Cover Θ Z) (lie : Z.Lie) : ∃ C : FullCurve D Z, Inside N.act (.ofHom (.id Z)) C ∧
      (∀ p, ∀ᵐ v ∂placesOver D p, C.frob (p, v) ∈ N.act.periods v) ∧ C.energy = (R Z N).curve.energy ∧
      ∀ p, (∀ᵐ v ∂placesOver D p, ∀ u ∈ N.act.periods v, Z.pos u = 0 → u = 1) → p ∈ C.good := by
    obtain ⟨θ⟩ := s.nonempty_choice N
    obtain ⟨C, i, e, -, energy, good⟩ := s.exists_curve (R Z N) θ (.ofHom (.id Z)) lie
    exact ⟨C, i, by rw [e]; exact θ.period, funext energy, fun p h => (good p).2 (ae_stab _ 0 isClosed_singleton h)⟩
  have pull {Z Z' : Flow} {M : Cover Θ Z} {N : Cover Θ Z'} {q ψ} {L' : Lin} [World L'] [Sheaves L'] [Places L'] (R' : Realisation M L') (lie : Z'.Lie)
      (r : Restricts M N q) (o : Rules.IsOpenProfile ψ) : R'.curve.energy (ψ ∘ q) = (R Z' N).curve.energy ψ :=
    let ⟨_, i, h, _⟩ := curves N lie; s.energy_eq R' r (i.periods_eq h) _ o
  obtain ⟨C, i, -⟩ := curves Θ.cover Flow.line.lie
  obtain ⟨F, tower⟩ := s.exists_tower t
  have same := i.sameField
  have towers {Z : Flow} (M : Cover (bandTheta C) Z) (le : M₀.field ≤ M.field) : ∃ T : Tower F M.act, ∀ {Z' : Flow} {N : Cover (bandTheta C) Z'} {q} (h),
      Restricts M N q → (T.curve q h).BelongsTo N ∧ ∀ ψ, Rules.IsOpenProfile ψ → (T.curve q h).energy ψ = (R Z' (same.symm.cover N)).curve.energy ψ := by
    obtain ⟨T, ⟨_, _, _, _, R', e⟩, per⟩ := tower (same.symm.cover M) le
    refine ⟨T, fun {Y N q} lie r => ⟨?_, fun ψ o => (T.energy_curve q lie o).trans (e ▸ pull R' lie ⟨r.1, r.2⟩ o)⟩⟩
    have mem w ψ : N.field ((T.curve q lie).K w ψ) := r.mem.2 ⟨T.mem_K q lie w ψ, per.2 q lie w ψ⟩
    exact belongsTo ⟨mem, q.surjective.forall.2 fun u _ _ o m => (r.act (mem ..) u).trans (T.act_K q lie u o m)⟩
      fun p => (per.1 p).mono fun v h => T.frob_curve q lie _ ▸ r.period h
  have composita (Z : ℕ → Flow) (N : ∀ i, Cover (bandTheta C) (Z i)) : ∃ (Z' : Flow) (M : Cover (bandTheta C) Z'), HasTower F M ∧ ∀ i, (N i).field ≤ M.field := by
    obtain ⟨Z', M, le⟩ := GaloisCurveConstruction.exists_compositum (Z := fun i : Option ℕ => i.elim (.prod GalQ) Z) (Option.rec (same.cover M₀) N)
    obtain ⟨T, h⟩ := towers M (le none)
    exact ⟨Z', M, ⟨T, fun Y q lie => (exists_quotient M q).imp fun N r => ⟨(h lie r).1, fun _ _ _ => ⟨r.mem, r.act⟩⟩⟩, fun i => le (some i)⟩
  obtain ⟨T₀, -, per₀, -⟩ := tower M₀ le_rfl
  suffices s : Supplies (bandTheta C) F from ⟨bandTheta C, F, rfl, same, ‹_›, ‹_›, s.appendix,
    ⟨_, same.cover M₀, fun _ => SlidingFunctions.Curves.exists_extension (same.cover M₀) T₀ per₀⟩,
    fun E => let ⟨T, a, b, M, c, d⟩ := SlidingFunctions.Curves.exists_tower s.spread E; ⟨T, a, b, M, c, fun _ q h => (d _ q h).2⟩⟩
  refine ⟨fun N lie => (curves (same.symm.cover N) lie).imp fun _ h => belongsTo h.1 h.2.1, composita, fun c m => ?_,
    ⟨fun Z N => (R Z (same.symm.cover N)).curve.energy, fun lie r => pull _ lie ⟨r.1, r.2⟩,
      fun N lie => (curves (same.symm.cover N) lie).imp fun _ h => ⟨belongsTo h.1 h.2.1, h.2.2⟩, _, _, towers (same.cover M₀) le_rfl⟩, fun p ε e => ?_⟩
  swap
  · obtain ⟨X, Y, x, y, act, s⟩ := s p ε e
    have k u {B : L.Sub Unit} (m : Θ.field B) := (same.symm.cover (bandTheta C).cover).apply_eq Θ.cover.toAbove (u := u) (u' := u) rfl m
    exact ⟨X, Y, same.field.ge x, same.field.ge y, fun u => ⟨(k u x).trans (act u).1, (k u y).trans (act u).2⟩, s⟩
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := c.1
  obtain ⟨Z, N, -, m⟩ := exists_cover_mem (bandTheta C).cover.toAbove E m
  obtain ⟨Z', M, t, le⟩ := composita _ fun _ => N
  exact ⟨Z', M, t, fun a => le 0 (m a)⟩

end SteinbergRankThree.Full
