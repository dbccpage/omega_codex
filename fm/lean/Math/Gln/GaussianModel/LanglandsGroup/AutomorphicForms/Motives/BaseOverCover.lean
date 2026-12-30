import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Main

noncomputable section
namespace LanglandsGroupTheory.Motivic
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.GaloisCurveConstruction Filter Topology Set GaussianFoundations.Integers GaussianFoundations.Galois GaussianFoundations.Places MeasureTheory TopologicalSpace

variable {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [Saturated L] {Θ : Integers.Theta L} {D : PrimeDivisors L Nat.Primes}

theorem exists_tower (s : Spread Θ D) {M : Cover Θ (.prod GalQ)} (t : TrueFrobenius M) : ∃ F : Frobenii D, ∀ {Z : Flow} (N : Cover Θ Z) {q},
    Restricts N M q → ∃ T : Tower F N.act, T.galois = (Flow.snd GalQ).comp q.hom ∧
      (∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (R : Realisation N L'), T.energy = R.curve.energy) ∧
      (∀ p, ∀ᵐ v ∂placesOver D p, T.frob (p, v) ∈ N.act.periods v) ∧
      ∀ {Z' : Flow} (q : Onto Z Z') (lie w ψ u), q u = 1 → N.act u ((T.curve q lie).K w ψ) = (T.curve q lie).K w ψ := by
  obtain ⟨θ₀, h⟩ : ∃ θ : Choice D M, ∀ p : Nat.Primes, (Measurable[parts D p] fun v => θ (p, v)) ∧
      ∀ᵐ v ∂placesOver D p, ∃ σ, IsFrobenius p σ ∧ σ⁻¹ * Flow.snd GalQ (θ (p, v)) ∈ inertia p := by
    obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out M
    refine exists_choice R (fun p => (isClosed_frobenius p).preimage (Flow.snd GalQ).continuous) fun p => ?_
    have r : Restricts M M (.ofHom (.id _)) := ⟨by simp +contextual, fun _ _ => rfl⟩
    filter_upwards [s.ae_hasLength R p, (placesOver_ac _ p).ae_le (Conductors.AllPrimes.out (matches_of_true R t r))] with v l h
    obtain ⟨u, m, e⟩ := l.mem
    exact ⟨u, ⟨e, (h p p.2 l).imp fun _ h => ⟨h.1, h.2 u m e⟩⟩, m⟩
  have meas {U : Set GalQ} (o : IsOpen U) := (o.preimage (Flow.snd GalQ).continuous).measurableSet
  refine ⟨⟨fun x => Flow.snd GalQ (θ₀ x), fun o => θ₀.measurable' (meas o), fun p => (h p).2, fun p _ c => Saturated.out ((h p).1 (meas c.2)).2⟩, fun {Z} N {q} r => ?_⟩
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  obtain ⟨θ, lift⟩ := r.exists_choice θ₀
  choose I least using exists_inertia D R
  choose C inside frob fixed energy good using fun Z' => s.exists_curve (Z' := Z') R θ
  have mat := matches_of_true R t r
  refine ⟨{
    frob := θ, measurable_frob := θ.measurable', pos_frob := θ.pos, curve := C _, energy := R.curve.energy, inertia := I, galois := (Flow.snd GalQ).comp q.hom
    equidistributed := equidistributed_of_lie θ.measurable' θ.pos fun _ q l => (frob _ (.ofHom q) l).subst (C ..).equidistributed
    isCode := isCode_of_curves fun _ q l => ⟨_, inside _ q l, frob ..⟩
    exists_lie m e := by
      obtain ⟨Z', f, M, lie, le, act, Y, y, d⟩ := N.exists_lie m e
      exact ⟨Z', .ofHom f, Y, lie, le y, d, fun u (h : f u = 1) => by rw [← act u y, h, M.act.one_apply y]⟩
    frob_curve q l := congrFun (frob _ q l)
    mem_K q l := (inside _ q l).mem
    act_K q l := (inside _ q l).act
    energy_curve q l _ _ := energy ..
    good_iff q l p := (good ..).trans (least p _ (isClosed_singleton.preimage q.hom.continuous))
    pos_inertia p := (least p Z.ker Z.isCompact_ker.isClosed).1 (.of_forall fun _ _ _ => id)
    surjective := Function.Surjective.comp (g := Flow.snd GalQ) (fun g => ⟨_, Flow.snd_inr g⟩) q.surjective
    galois_frob p := (lift p).mono fun _ => congrArg (Flow.snd GalQ)
    galois_inertia p := (least p ((inertia p).comap ((Flow.snd GalQ).comp q.hom).toMonoidHom)
        ((Subgroup.isClosed_topologicalClosure _).preimage ((Flow.snd GalQ).comp q.hom).continuous)).1 <| by
      filter_upwards [s.ae_hasLength R p, (placesOver_ac _ p).ae_le (Conductors.AllPrimes.out mat)] with v l h u using (h p p.2 l).inertia l
    energy_strip := (Conductors.Strips.out mat).imp fun _ H E _ _ g ξ h p ι m =>
      (ite_eq_left (H E g ξ h p ι m).1).trans_le (ENNReal.ofReal_le_ofReal (H E g ξ h p ι m).2) }, rfl, ⟨_, _, _, _, R, rfl⟩, θ.period, fixed _⟩

theorem exists_extension {F : Frobenii Θ.primes}
    {Z₀ Z : Flow} (M₀ : Cover Θ Z₀) (T : Motives.Tower F M₀.act) (per : ∀ p, ∀ᵐ v ∂placesOver Θ.primes p, T.frob (p, v) ∈ M₀.act.periods v)
    (M : Cover Θ Z) {q} (r : Restricts M M₀ q) : ∃ E : SlidingFunctions.Extension Θ F Z, E.toCover = M ∧ E.galois = T.galois.comp q.hom := by
  let γ := T.galois.comp q.hom
  have : Countable (Clopens GalQ) := Clopens.countable_iff_secondCountable.2 inferInstance
  have lev (p : Nat.Primes) := (isClosed_singleton (x := Real.log p)).preimage Z.continuous_pos
  have cl (p v) : IsClosed (Z.pos ⁻¹' {_} ∩ M.act.periods v) := (lev p).inter ((isClosed_periods M.act).preimage (.prodMk_right v))
  choose f m e using fun p : Nat.Primes => @exists_selection _ _ (parts Θ.primes p) _ _ _ _ (fun v => Z.pos ⁻¹' {Real.log p} ∩ M.act.periods v ∩ γ ⁻¹' {F (p, v)})
    (Z.real (Real.log p)) (fun v => (cl p v).inter (isClosed_singleton.preimage γ.continuous)) fun S s => (@measurableSet_setOfPred _ (parts Θ.primes p) _).1 <| by
      have part (U : Clopens GalQ) : MeasurableSet[parts Θ.primes p] {v | F (p, v) ∈ U} :=
        ⟨measurable_prodMk_left (F.measurableSet U.isOpen), let ⟨_, n, e⟩ := F.exists_part p U.isClopen; (divisible_order n).congr e⟩
      convert MeasurableSet.iInter fun U : Clopens GalQ => (part U).imp
        (parts_periods Θ.primes p M.act (s.inter_right ((lev p).inter (U.isClosed.preimage γ.continuous)))) using 1
      refine Subset.antisymm (fun v ⟨u, i, h, e⟩ => mem_iInter.2 fun U m => ⟨u, ⟨i, h.1, mem_of_eq_of_mem (x := γ u) e m⟩, h.2⟩) fun v h => by_contra fun n => ?_
      obtain ⟨U, c, m, l⟩ := compact_exists_isClopen_in_isOpen ((s.inter_right (cl p v)).image γ.continuous).isClosed.isOpen_compl (x := F (p, v))
        fun ⟨u, i, e⟩ => n ⟨u, i.1, i.2, e⟩
      obtain ⟨u, i, h⟩ := mem_iInter.1 h ⟨U, c⟩ m
      exact l i.2.2 ⟨u, ⟨i.1, i.2.1, h⟩, rfl⟩
  have ae p := ((per p).and (T.galois_frob p)).mono fun v h => (e p v).resolve_right fun n => n.1 <| let ⟨u, k⟩ := r.lift h.1
    ⟨u, ⟨(q.pos_hom u).symm.trans ((congrArg Z₀.pos k.2).trans (T.pos_frob _)), k.1⟩, (congrArg T.galois k.2).trans h.2⟩
  exact ⟨{
    toCover := M, θ x := f x.1 x.2, galois := γ, surjective := T.surjective.comp q.surjective
    measurable_θ := measurable_from_prod_countable_right fun p _ t => (m p t).1
    pos_θ x := (e x.1 x.2).elim (·.1.1) fun h => by rw [h.2, Z.pos_real]
    isFrobenius p := by filter_upwards [ae p, F.isFrobenius p] with v e h using (show γ (f p v) = _ from e.2) ▸ h
    period p := (ae p).mono fun _ => (·.1.2)
    galois_θ p := (ae p).mono fun _ => (·.2)
    exists_div p _ t := Saturated.out (m p t).2 }, rfl, rfl⟩

theorem exists_ground [HasReadings L] (s : Spread Θ D) {M₀ : Cover Θ (.prod GalQ)} (t : TrueFrobenius M₀) : ∃ Θ' F, ∃ same : SameField Θ Θ',
    SlidingFunctions.Ground Θ' F ∧ ∀ {Z : Flow} (K : Cover Θ Z) {q}, Restricts K M₀ q →
      ∃ E : SlidingFunctions.Extension Θ' F Z, E.toCover = same.cover K ∧ E.galois = (Flow.snd GalQ).comp q.hom := by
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
  obtain ⟨F, tower⟩ := exists_tower s t
  have same := i.sameField
  have towers {Z : Flow} (M : Cover (bandTheta C) Z) (le : M₀.field ≤ M.field) : ∃ T : Tower F M.act, ∀ {Z' : Flow} {N : Cover (bandTheta C) Z'} {q} (h),
      Restricts M N q → (T.curve q h).BelongsTo N ∧ ∀ ψ, Rules.IsOpenProfile ψ → (T.curve q h).energy ψ = (R Z' (same.symm.cover N)).curve.energy ψ := by
    obtain ⟨T, -, ⟨_, _, _, _, R', e⟩, per⟩ := tower _ (exists_restricts (same.symm.cover M) M₀ le).choose_spec
    refine ⟨T, fun {Y N q} lie r => ⟨?_, fun ψ o => (T.energy_curve q lie o).trans (e ▸ pull R' lie ⟨r.1, r.2⟩ o)⟩⟩
    have mem w ψ : N.field ((T.curve q lie).K w ψ) := r.mem.2 ⟨T.mem_K q lie w ψ, per.2 q lie w ψ⟩
    exact belongsTo ⟨mem, q.surjective.forall.2 fun u _ _ o m => (r.act (mem ..) u).trans (T.act_K q lie u o m)⟩
      fun p => (per.1 p).mono fun v h => T.frob_curve q lie _ ▸ r.period h
  have composita (Z : ℕ → Flow) (N : ∀ i, Cover (bandTheta C) (Z i)) : ∃ (Z' : Flow) (M : Cover (bandTheta C) Z'), HasTower F M ∧ ∀ i, (N i).field ≤ M.field := by
    obtain ⟨Z', M, le⟩ := GaloisCurveConstruction.exists_compositum (Z := fun i : Option ℕ => i.elim (.prod GalQ) Z) (Option.rec (same.cover M₀) N)
    obtain ⟨T, h⟩ := towers M (le none)
    exact ⟨Z', M, ⟨T, fun Y q lie => (exists_quotient M q).imp fun N r => ⟨(h lie r).1, fun _ _ _ => ⟨r.mem, r.act⟩⟩⟩, fun i => le (some i)⟩
  obtain ⟨T₀, gal, -, per₀, -⟩ := tower M₀ (q := .ofHom (.id _)) ⟨by simp +contextual, fun _ _ => rfl⟩
  suffices s : Supplies (bandTheta C) F from ⟨bandTheta C, F, same, ⟨‹_›, ‹_›, s.appendix,
    ⟨_, same.cover M₀, fun _ M le => (exists_extension (same.cover M₀) T₀ per₀ M (exists_restricts M _ le).choose_spec).imp fun _ => And.left⟩,
    fun E => let ⟨T, a, b, M, c, d⟩ := SlidingFunctions.Curves.exists_tower s.spread E; ⟨T, a, b, M, c, fun _ q h => (d _ q h).2⟩⟩,
    fun K _ r => (exists_extension (same.cover M₀) T₀ per₀ (same.cover K) ⟨r.1, r.2⟩).imp fun _ h => ⟨h.1, by rw [h.2]; exact DFunLike.ext _ _ fun _ => DFunLike.congr_fun gal _⟩⟩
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

end LanglandsGroupTheory.Motivic
