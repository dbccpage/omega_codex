import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.LimitPlaces
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.LawInCovers
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.BumpProfiles
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.SmoothCutoffs
import Gln.GaussianModel.Foundations.Motives.Assembly.GaloisExtensions
import Gln.GaussianModel.Foundations.Motives.Arithmetic.Main

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Curves
open Filter Topology MeasureTheory Set Motives Motives.GaloisCurveConstruction Places
open Integers (placesOver Cover Realisation CoversAreCurves)
open Rules (IsOpenProfile mass)
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [World L'] [Sheaves L'] [Places L'] {Θ : Integers.Theta L} {Z Z' : Flow}
  {N : Cover Θ Z} {F : Frobenii Θ.primes} (s : Spread Θ Θ.primes)

omit [Integers.Large L] in
private theorem exists_place {p} {Q : L.Place → Prop} (h : ∀ᵐ v ∂placesOver Θ.primes p, Q v) : ∃ v, Q v := h.exists

include s

theorem exists_sharp (R : Realisation N L') (θ : Choice Θ.primes N) (q : Onto Z Z') (lie : Z'.Lie) : ∃ C : FullCurve Θ.primes Z', Inside N.act q C ∧ C.frob = q ∘ θ ∧
    (∀ w ψ u, q u = 1 → N.act u (C.K w ψ) = C.K w ψ) ∧ (∀ ψ, C.energy ψ = R.curve.energy (ψ ∘ q)) ∧ (∀ p, p ∈ C.good ↔ Bounds Θ.primes R p q.hom.toMonoidHom.ker) ∧
    C.Sharp ∧ ∀ p ∈ C.good, ∃ x z, Z.HasLength (R.curve.stab x) (Real.log p) ∧ q '' R.curve.stab x = Subgroup.zpowers z ∧ Z'.pos z = Real.log p ∧
      ∀ᵐ v ∂placesOver Θ.primes p, IsConj (q (θ (p, v))) z := by
  obtain ⟨M, K, energy, good, per⟩ := R.curve.exists_curve q (s.ord_eq R) lie
  have := Zeros.riemann Main.riemann; have := Crossings.arith (arithmetic R)
  have := sharp_quotient q (s.ord_eq R) M K per
  obtain ⟨S, sep, mem, h⟩ := Motives.GaloisCurveConstruction.exists_copy M Θ.primes
  obtain ⟨t, div, dom, alg⟩ := exists_span R sep Θ.primes.div
  replace alg {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) := alg _ (mem o m) (K w ψ ▸ (R.curve.factor w).alg_K _)
  have act u {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : N.act u (t.j (t.inv (M.K w ψ))) = t.j (t.inv (M.K w (Z'.shift (q u) ψ))) := by
    rw [(alg o m).2, K, K]; congr 2
    exact ((R.curve.factor w).tr_K (q.isOpenProfile o).profile u).trans (congrArg _ (by ext; simp [Flow.shift]))
  obtain ⟨C, g, f, e, k⟩ := h t dom div (q ∘ θ) (q.hom.continuous.measurable.comp θ.measurable') (fun x => (q.pos_hom _).trans (θ.pos x))
    fun p => (θ.period p).mono fun v h w ψ o m => (congrArg (val v ·) (act _ o m).symm).trans (h _ _ (alg o m).1)
  obtain ⟨sharp, lim⟩ := sharp_copy t div M C g.le fun o m => ⟨_, dom _ (mem o m), by simp [k, o, m]⟩
  refine ⟨C, ⟨fun w ψ => ?_, fun u w ψ o m => by simpa [k, o, m, o.shift] using act u o m⟩, f, fun w ψ u e => ?_, e ▸ energy, g ▸ good, sharp, fun p i => ?_⟩
  · rw [k]; split_ifs with h; exacts [(alg h.1 h.2).1, by simp]
  · rw [k]; split_ifs with h; exacts [by simp [act u h.1 h.2, e], by simp]
  obtain ⟨c, conj⟩ := M.one_class p (g ▸ i)
  obtain ⟨x, l, st, j⟩ := ((s.ae_hasLength R p).and ((per p (g ▸ i)).and conj)).exists
  exact ⟨x, _, l, st, M.pos_frob _, (lim p i {z | IsConj c z} conj).mono fun v m => .trans (.symm (by rwa [(isClosed_isConj c).closure_eq, f] at m)) j⟩

theorem exists_lFunctions (θ : Choice Θ.primes N) (lie : Z.Lie) {c : Nat.Primes → Z} (pos : ∀ p, Z.pos (c p) = Real.log p)
    (h : ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver Θ.primes p, IsConj (c p) (θ (p, v))) :
    ∃ (n : ℕ) (g : ℕ → Z.ker), Statement.HasLFunctions n g ∧ ∀ p : Nat.Primes, g p = Z.phase (c p) := by
  have := Zeros.riemann Main.riemann
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  obtain ⟨C, -, -, -, -, -, -, k⟩ := exists_sharp s R θ (.ofHom (.id Z)) lie
  obtain ⟨κ, S, solved, -⟩ := exists_spectrum (arithmetic R)
  obtain ⟨n, h⟩ := eventually_atTop.1 (Integers.eventually_prime (C.eventually_good.and h))
  refine ⟨n, _, (Zeros.GivesEulerProducts.out (θ := fun p => if h : p.Prime then c ⟨p, h⟩ else 1) solved.crosses solved.gives solved.integral
    fun p prime l => ?_).hasLFunctions₂, fun p => by simp only [p.2, dite_true]; rfl⟩
  obtain ⟨x, z, -, st, e, a⟩ := k _ (h p l prime).1
  obtain ⟨v, a, b⟩ := exists_place (a.and (h p l prime).2)
  replace st : R.curve.periods (R.curve.place x) = .zpowers z := SetLike.coe_injective ((image_id _).symm.trans st)
  have P : 0 < Z.pos z := e ▸ Integers.log_prime_pos _
  simp only [prime, dite_true]
  refine ⟨pos _, fun j i => ?_⟩
  rw [((b.trans a).pow j).conjugatesOf_eq, ← show Z.pos z = Real.log p from e]
  exact solved.frobenius P (st ▸ Cross.orbits_point (R.curve.place x) (st ▸ Z.hasLength_zpowers P)) i

omit s [Integers.Large L] in
def choice (E : Extension Θ F Z) : Choice Θ.primes E.toCover := ⟨E.θ, fun _ => E.measurable_θ.comp measurable_prodMk_left, E.pos_θ, E.period⟩

theorem matches_galois (E : Extension Θ F Z) (R : Realisation E.toCover L') : Conductors.Matches E.galois R.curve := by
  refine ⟨arithmetic R, fun K _ gal => ?_⟩
  have n := (InfiniteGalois.normal_iff_isGalois K).2 gal
  obtain ⟨Z', q, lie, ker⟩ := Integers.exists_lie_hom ((K.fixingSubgroup_isOpen.preimage E.galois.continuous).mem_nhds (x := 1) (by simp))
  obtain ⟨C, -, -, -, -, -, -, k⟩ := exists_sharp s R (choice E) (.ofHom q) lie
  filter_upwards [Integers.eventually_prime C.eventually_good, eventually_inertia_subset (K.fixingSubgroup_isOpen.mem_nhds (one_mem _))] with p good le prime
  obtain ⟨x, z, l, st, e, a⟩ := k _ (good prime)
  obtain ⟨v, a, σ, f, i⟩ := exists_place (a.and (E.isFrobenius _))
  obtain ⟨g, (a : q g * q (E.θ (⟨p, prime⟩, v)) * _ = _)⟩ := q.surjective.exists.1 (isConj_iff.1 a)
  refine ⟨_, _, R.curve.place x, l, _, f.conj (E.galois g), fun u m t => ?_⟩
  obtain ⟨j, (b : _ = q u)⟩ := Subgroup.mem_zpowers_iff.1 (st.subset ⟨u, m, rfl⟩)
  obtain rfl : j = 1 := by simpa [e, t, l.pos.ne'] using congrArg Z'.pos b
  simpa only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left] using K.fixingSubgroup.mul_mem (n.conj_mem _ (le prime i) (E.galois g))
    (show E.galois _ ∈ _ from ker ((g * E.θ (⟨p, prime⟩, v) * g⁻¹)⁻¹ * u) (by simp [← b, ← a, mul_assoc]))

theorem exists_tower (E : Extension Θ F Z) : ∃ T : Tower Θ.primes Z, T.toFrobenius = E.toFrobenius ∧ T.HasLFunctions ∧ ∃ M : Motives.Tower F E.act, T.Curves M ∧
    ∀ (Z' : Flow) (q : Onto Z Z') (h), Spectral (M.curve q h).toCurve ∧ ∃ N, (M.curve q h).BelongsTo N ∧ Restriction E.toCover N q := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out E.toCover
  choose I₀ least using exists_inertia Θ.primes R
  let I p := (Subgroup.normalClosure (I₀ p : Set Z)).topologicalClosure
  replace least p (H : Subgroup Z) [H.Normal] (c : IsClosed (H : Set Z)) : Bounds Θ.primes R p H ↔ I p ≤ H := (least p H c).trans
    ⟨fun l => Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal l) c, (Subgroup.le_normalClosure.trans (Subgroup.le_topologicalClosure _)).trans⟩
  choose C inside frob fixed energy good sharp _ using fun Z' => exists_sharp s (Z' := Z') R (choice E)
  have mat := matches_galois s E R
  obtain ⟨C₀, strips⟩ := Conductors.Strips.out mat
  let M : Motives.Tower F E.act := {
    frob := E.θ, measurable_frob := E.measurable_θ, pos_frob := E.pos_θ, curve := C _, energy := R.curve.energy, inertia := I, galois := E.galois
    equidistributed := equidistributed_of_lie E.measurable_θ E.pos_θ fun _ q l => (frob _ (.ofHom q) l).subst (C ..).equidistributed
    isCode := isCode_of_curves fun _ q l => ⟨_, inside _ q l, frob ..⟩
    exists_lie m e := by
      obtain ⟨Z', f, M, lie, le, act, Y, y, d⟩ := E.toCover.exists_lie m e
      exact ⟨Z', .ofHom f, Y, lie, le y, d, fun u (h : f u = 1) => by rw [← act u y, h, M.act.one_apply y]⟩
    frob_curve q l := congrFun (frob _ q l)
    mem_K q l := (inside _ q l).mem
    act_K q l := (inside _ q l).act
    energy_curve q l _ _ := energy ..
    good_iff q l p := (good ..).trans (least p _ (isClosed_singleton.preimage q.hom.continuous))
    pos_inertia p := (least p Z.ker Z.isCompact_ker.isClosed).1 (.of_forall fun _ _ _ => id)
    surjective := E.surjective
    galois_frob := E.galois_θ
    galois_inertia p := (least p ((inertia p).comap E.galois.toMonoidHom) ((isClosed_inertia p).preimage E.galois.continuous)).1 <| by
      filter_upwards [s.ae_hasLength R p, (Integers.placesOver_ac _ p).ae_le (Conductors.AllPrimes.out mat)] with v l h u using (h p p.2 l).inertia l
    energy_strip := ⟨C₀, fun E _ _ g ξ h p ι m => (ite_eq_left (strips E g ξ h p ι m).1).trans_le (ENNReal.ofReal_le_ofReal (strips E g ξ h p ι m).2)⟩ }
  let T := tower M (fun _ => Subgroup.is_normal_topologicalClosure _) (fun _ => Subgroup.isClosed_topologicalClosure _) fun p _ m => ⟨(choice E).measurable p m, E.exists_div p m⟩
  have belongs Z' (q : Onto Z Z') lie : Spectral (C _ q lie).toCurve ∧ ∃ N, (C _ q lie).BelongsTo N ∧ Restriction E.toCover N q := by
    obtain ⟨N, r⟩ := exists_quotient E.toCover q
    have mem w ψ : N.field ((C _ q lie).K w ψ) := r.mem.2 ⟨M.mem_K q lie w ψ, fixed _ q lie w ψ⟩
    have b := belongsTo ⟨mem, q.surjective.forall.2 fun u _ _ o m => (r.act (mem ..) u).trans (M.act_K q lie u o m)⟩
      fun p => (E.period p).mono fun v h => frob _ q lie ▸ r.period h
    obtain ⟨_, _, _, _, ⟨R'⟩⟩ := CoversAreCurves.out N
    obtain ⟨_, S, solved, -⟩ := exists_spectrum (arithmetic R')
    exact ⟨⟨_, S, solved.gives, fun _ o => (energy ..).trans (s.energy_eq R r b.periods R' o)⟩, N, b, fun _ _ _ => ⟨r.mem, r.act⟩⟩
  refine ⟨T, rfl, ⟨fun q lie => ?_⟩, M, ⟨rfl, rfl, rfl, sharp _, fun q lie _ _ => (belongs _ q lie).1.exists_auxiliaryFunction, fun {Z'} q lie χ t => ?_⟩, belongs⟩
  · obtain ⟨N, r⟩ := exists_quotient E.toCover q
    exact exists_lFunctions s ⟨q ∘ E.θ, fun p => q.hom.continuous.measurable.comp ((choice E).measurable p), fun _ => (q.pos_hom _).trans (E.pos_θ _),
      fun p => (E.period p).mono fun _ => r.period⟩ lie (fun p => (q.pos_hom _).trans (T.pos_cls p))
        ((C _ q lie).eventually_good.mono fun p g => ae_isConj T q ((M.good_iff q lie p).1 g))
  obtain ⟨_, S, solved, -⟩ := exists_spectrum (arithmetic R)
  obtain ⟨h, pos, le⟩ := (Z'.isCompact_ker.image t.continuous).isBounded.exists_pos_norm_le
  have fin : R.curve.square.energy.Fin ((Z.pos ⁻¹' Ioo 0 1).indicator (χ ∘ q)) := by
    rw [← funext q.pos_hom]; exact (Crossings.energy_ne_top _).1 ((energy _ q lie _).symm.trans_ne t.finite)
  refine (tsum_energy_part_le_of_hump (h := h) fin (fun z => ⟨t.nonneg _, ?_⟩) (fun ξ => (q.surjective (Z'.real ξ)).imp fun u e => ?_) solved.gives
    (t.continuous.comp q.hom.continuous) (C₀ * h)).imp fun _ H K _ gal => ?_
  · simpa [Z'.phase_apply, Z'.real_comm, t.mul_real] using (le_abs_self _).trans (le _ ⟨_, Z'.pos_phase (q z), rfl⟩)
  · exact ⟨by simp [← q.pos_hom, e], fun z => by simpa [e, Z'.real_neg] using t.mul_real (q z) (-ξ)⟩
  have := (InfiniteGalois.normal_iff_isGalois K).2 gal
  have := K.fixingSubgroup.quotient_finite_of_isOpen K.fixingSubgroup_isOpen
  have := QuotientGroup.discreteTopology K.fixingSubgroup_isOpen
  refine H ((QuotientGroup.mk' K.fixingSubgroup).comp E.galois.toMonoidHom) ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp E.galois.continuous))
    _ (Motives.Arithmetic.one_le_genus K) fun ι i ξ => QuotientGroup.forall_mk.2 fun g => ?_
  have := strips K g ξ h pos ι i
  simp only [← QuotientGroup.eq, eq_comm (a := (g : GalQ ⧸ K.fixingSubgroup))] at this
  exact this

end GaussianFoundations.SlidingFunctions.Curves
