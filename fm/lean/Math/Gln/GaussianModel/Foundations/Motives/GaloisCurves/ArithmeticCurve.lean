import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Covers
import Gln.GaussianModel.Foundations.Motives.Conductors.Defs
import Gln.GaussianModel.Foundations.Motives.NumberFields.Statement

noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Filter Topology Set Integers Galois Places MeasureTheory
variable {L L' : Lin} [World L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} (R : Realisation N L')

def toBase : Realisation Θ.cover L' := { R with
  curve := R.base
  alg m := (fieldOf_le (F := .preimage R.ext.toFieldEmbedding ⟨R.base.Alg, R.base.closed_alg, fun _ _ => R.base.alg_perm.2⟩)).2
    ⟨fun _ _ _ n => R.base.alg_of_const (R.const n), R.base.alg_code⟩ m
  code := ⟨Θ.A 0, Θ.mem 0, fun z => by rw [Θ.cover.act_theta, zero_add]; rfl⟩ }

theorem mem_base_stab {v : L'.Place} {u} (h : u ∈ R.curve.stab v) : Z.toLine u ∈ R.base.stab v := fun _ _ X m =>
  have le : R.base.Alg ≤ R.curve.Alg := Constants.algebraic_mono fun _ => R.alg_theta _
  (congrArg (val v ·) (R.base.alg_ext ((R.curve.tr u).restrict le) _ (fun X n => (R.curve.tr_const n).trans (R.base.tr_const n).symm)
    (fun g z => by rw [R.base.tr_perm, R.base.tr_code]; change R.curve.tr _ _ = _; simp [R.tr_theta]) m)).symm.trans (h X (le m))

theorem likely_hasLength : ∀ᶠ x in likely (R.ext.weak.primes Θ.primes), Z.HasLength (R.curve.stab x.2) (Real.log x.1) := by
  have := (toBase R).curve.hasZeros (Join.weilBound ℚ).zeta
  filter_upwards [(toBase R).likely_periodic Flow.line.lie ((toBase R).arithmetic Flow.line.lie).zeros] with x ⟨v, e, p⟩
  have h := Flow.hasLength_zpowers v.pos
  rw [← v.stab_eq, e, p] at h
  obtain ⟨u, m, k⟩ := h.mem
  exact ⟨h.pos, k ▸ R.exists_mem_stab m, fun u m => h.dvd _ (mem_base_stab R m)⟩

theorem arithmetic : R.curve.Arithmetic :=
  ⟨R.base_box.imp fun _ h a b p q l k => (SameBoxes.out R zero_le_one p q).trans (h a b p q l k),
    (eventually_prime (exists_of_likely (likely_hasLength R))).mono fun _ h p => (h p).imp fun _ h => ⟨_, 1, h, by simp⟩⟩

variable [Sheaves L] [Places L]

theorem isClosed_exists_mem {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set Y} {Γ : X → Set Y} (s : IsCompact S)
    (c : IsClosed {x : X × Y | x.2 ∈ Γ x.1}) : IsClosed {x | ∃ u ∈ S, u ∈ Γ x} := by
  have := isCompact_iff_compactSpace.1 s
  convert isClosedMap_fst_of_compactSpace _ (c.preimage (continuous_id.prodMap (continuous_subtype_val (p := (· ∈ S))))) using 1
  ext; simp

omit [HasCopies L] in
theorem isClosed_periods {F : SubField L} (ρ : Acts Z F) : IsClosed {x : L.Place × Z | x.2 ∈ ρ.periods x.1} := by
  simp only [Acts.periods, mem_ofPred_eq, ← dist_eq_zero (x := val _ _)]
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun m =>
    isClosed_eq (continuous_dist_val₂ continuous_fst (ρ.continuous m).snd' continuous_const) continuous_const

theorem stab_val {v : L'.Place} {u} (h : u ∈ R.curve.stab v) (ι : Type) [Finite ι] (B : L.Sub ι) (m : N.field B) :
    val v (R.ext (N.act u B)) = val v (R.ext B) := R.tr_ext m u ▸ h _ (R.alg m)

theorem measure_periods_le (D p) {S : Set Z} (s : IsCompact S) :
    placesOver D p {v | ¬∃ u ∈ S, u ∈ N.act.periods v} ≤ placesOver (R.ext.weak.primes D) p {v | ¬∃ u ∈ S, u ∈ R.curve.stab v} :=
  (N.act.placesOver_periods_le R.ext.weak D p s).trans (measure_mono fun _ => mt (.imp fun _ h => ⟨h.1, stab_val R h.2⟩))

theorem ae_periods {D p} {S : Set Z} (s : IsCompact S) (h : ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p, ∃ u ∈ S, u ∈ R.curve.stab v) :
    ∀ᵐ v ∂placesOver D p, ∃ u ∈ S, u ∈ N.act.periods v := nonpos_iff_eq_zero.1 ((measure_periods_le R D p s).trans_eq h)

theorem likely_stab {D} {S : Nat.Primes → Set Z} (s : ∀ p, IsCompact (S p)) (h : ∀ᶠ x in likely D, ∀ u ∈ N.act.periods x.2, u ∉ S x.1) :
    ∀ᶠ x in likely (R.ext.weak.primes D), ∀ u ∈ R.curve.stab x.2, u ∉ S x.1 := likely_iff.2 <| tendsto_nhds_bot_mono' (likely_iff.1 h) fun p => by
  have c : IsClosed {x : L'.Place × Z | x.2 ∈ R.curve.stab x.1} := by
    simp only [GaussianFoundations.Curve.mem_stab, ← dist_eq_zero (x := val _ _), ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_dist_val₂ continuous_fst (R.curve.continuous_tr _).snd' continuous_const) continuous_const
  have := tsub_le_tsub_left (measure_periods_le R D p (s p)) 1
  rw [← prob_compl_eq_one_sub (by exact (isClosed_exists_mem (Γ := (R.curve.stab ·)) (s p) c).measurableSet.compl),
    ← prob_compl_eq_one_sub (by exact (isClosed_exists_mem (s p) (isClosed_periods N.act)).measurableSet.compl)] at this
  simpa [compl_ofPred, and_comm] using this

theorem matches_of_true {M : Cover Θ (.prod GalQ)} (t : TrueFrobenius M) {q} (r : Restricts N M q) : Conductors.Matches ((Flow.snd GalQ).comp q.hom) R.curve := by
  refine ⟨arithmetic R, fun E _ _ => ?_⟩
  set γ := (Flow.snd GalQ).comp q.hom
  have o := E.fixingSubgroup_isOpen
  replace t := t _ (o.mem_nhds (one_mem _))
  have a := likely_stab R (S := fun p => Z.pos ⁻¹' {Real.log p} \ ⋃ σ ∈ {σ | IsFrobenius p σ}, {u | σ⁻¹ * γ u ∈ E.fixingSubgroup})
    (fun p => (Z.isCompact_preimage_pos isCompact_singleton).diff (isOpen_biUnion fun _ _ => o.preimage (by fun_prop)))
    (t.mono fun x ⟨σ, f, h⟩ u m k => k.2 (mem_biUnion f (h _ (r.period m) ((q.pos_hom u).trans k.1))))
  have b := likely_stab R (S := fun _ => Z.ker \ γ ⁻¹' E.fixingSubgroup) (fun _ => Z.isCompact_ker.diff (o.preimage γ.continuous)) <|
    (t.and N.exists_period).mono fun x ⟨⟨σ, _, h⟩, z, n, e⟩ u m k => k.2 <| by
      simpa [mul_assoc, γ] using mul_mem (inv_mem (h _ (r.period n) ((q.pos_hom z).trans e))) (h (q (z * u))
        (r.period fun ι _ B b => (N.act.val_mul m b z).trans (n ι B b)) (by rw [q.pos_hom, Z.pos_mul, e, Z.mem_ker.1 k.1, add_zero]))
  refine (eventually_prime (exists_of_likely ((likely_hasLength R).and (a.and b)))).mono fun p h prime => ?_
  obtain ⟨v, l, a, b⟩ := h prime
  obtain ⟨z, n, e⟩ := l.mem
  obtain ⟨σ, f, k⟩ := mem_iUnion₂.1 (not_and_not_right.1 (a z n) e)
  refine ⟨_, _, R.curve.place v, l, σ, f, fun u m e' => ?_⟩
  simpa only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left] using
    E.fixingSubgroup.mul_mem k (not_and_not_right.1 (b _ (mul_mem (inv_mem n) m)) (by simp [e, e']))

end GaussianFoundations.Motives.GaloisCurveConstruction
