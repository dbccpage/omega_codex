import Gln.GaussianModel.Foundations.Statement.SlidingFunctions
import Gln.GaussianModel.Foundations.Motives.Assembly.GaloisExtensions

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Curves
open Filter Set GaussianFoundations.Integers Galois Places MeasureTheory Motives Motives.GaloisCurveConstruction TopologicalSpace

theorem exists_extension {L : Lin} [World L] [Sheaves L] [Places L] [GaussianFoundations.Integers.Large L] [Saturated L] {Θ : GaussianFoundations.Integers.Theta L} {F : Frobenii Θ.primes}
    {Z₀ Z : Flow} (M₀ : Cover Θ Z₀) (T : Motives.Tower F M₀.act) (per : ∀ p, ∀ᵐ v ∂placesOver Θ.primes p, T.frob (p, v) ∈ M₀.act.periods v)
    (M : Cover Θ Z) (le : M₀.field ≤ M.field) : ∃ E : SlidingFunctions.Extension Θ F Z, E.toCover = M := by
  obtain ⟨q, r⟩ := exists_restricts M M₀ le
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
    exists_div p _ t := Saturated.out (m p t).2 }, rfl⟩

theorem exists_supplies : ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (Θ : GaussianFoundations.Integers.Theta L) (F : Frobenii Θ.primes),
    GaussianFoundations.Integers.Large L ∧ HasReadings L ∧
      (∃ (Z₀ : Flow) (M₀ : Cover Θ Z₀), ∀ (Z : Flow) (M : Cover Θ Z), M₀.field ≤ M.field → ∃ E : SlidingFunctions.Extension Θ F Z, E.toCover = M) ∧ Supplies Θ F := by
  obtain ⟨L₀, _, Θ₀, swaps, h⟩ := NumberFields.out
  obtain ⟨L, _, _, _, φ, D, large, _, s⟩ := exists_spread Θ₀ swaps
  obtain ⟨readings, M₀, t⟩ := h L φ
  generalize Θ₀.map φ.weak = Θ at s M₀ t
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
  refine ⟨L, _, _, _, bandTheta C, F, large, readings, ⟨_, same.cover M₀, fun _ => exists_extension (same.cover M₀) T₀ per₀⟩,
    fun N lie => (curves (same.symm.cover N) lie).imp fun _ h => belongsTo h.1 h.2.1, composita, fun c m => ?_,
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

end GaussianFoundations.SlidingFunctions.Curves
