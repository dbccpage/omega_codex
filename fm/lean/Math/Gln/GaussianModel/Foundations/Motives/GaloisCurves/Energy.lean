import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Tower
import Gln.GaussianModel.Foundations.Motives.Conductors.FrobeniusEnergy

noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Filter Topology Set Integers Galois Places MeasureTheory GaussianFoundations.Cross
open Conductors (slice slice_univ)
variable {L L' L'' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] [World L''] [Sheaves L''] [Places L'']
  {Z Z' : Flow} {Θ : Integers.Theta L} {D : PrimeDivisors L Nat.Primes} {N : Cover Θ Z} {M : Cover Θ Z'} {q : Onto Z Z'}

theorem exists_spectrum {c : GaussianFoundations.Curve L Z} (h : c.Arithmetic) : ∃ κ S, Solved c.square κ S ∧ ∀ (p : Nat.Primes) v,
    Z.HasLength (c.stab v) (Real.log p) → ∀ j > (0 : ℕ), ∀ᵐ z ∂slice κ p j, z ∈ classes (c.stab v) (j * Real.log p) := by
  have := Zeros.riemann Main.riemann
  obtain ⟨κ, k⟩ := exists_crosses c.square
  obtain ⟨⟨C, box⟩, primes⟩ := h
  obtain ⟨S, s⟩ := exists_solved k ⟨|C| + 1, primes.mono fun p h prime => let ⟨v, ℓ, n, l, e⟩ := h prime; ⟨ℓ, n, e, fun j q => by
    simpa using (orbits_point (c.place v) l).le_atom k (fun _ => l) l.pos q (weight_of_quadratic (C := c.square) box _)⟩⟩
  refine ⟨κ, S, s, fun p v l j pos => ?_⟩
  have := l.pos
  have big := (orbits_point (c.place v) l).le_measure k l.pos.le (by positivity) (fun _ => l.multiple j) (weight_one s.binomial (by positivity))
  have total := slice_univ s.full p.2 pos
  rw [slice, Measure.restrict_apply_univ] at total
  have m := (isCompact_classes (c.isClosed_periods (c.place v)) (j * Real.log p)).measurableSet
  rw [slice, ← Measure.restrict_congr_set (ae_eq_of_subset_of_measure_ge (t := Z.pos ⁻¹' {j * Real.log p}) (fun _ => pos_of_classes)
    (by simpa [total, iUnion_const] using big) m.nullMeasurableSet (by simp [total]))]
  exact ae_restrict_mem m

variable [Integers.Large L] (R : Realisation N L')

theorem ae_stab {p} (t : ℝ) {T : Set Z} (c : IsClosed T) (h : ∀ᵐ v ∂placesOver D p, ∀ u ∈ N.act.periods v, Z.pos u = t → u ∈ T) :
    ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p, ∀ u ∈ R.curve.stab v, Z.pos u = t → u ∈ T := by
  obtain ⟨S, closed, sub, all, -⟩ := c.isOpen_compl.exists_iUnion_isClosed
  have c : IsClosed {x : L'.Place × Z | x.2 ∈ R.curve.stab x.1} := by
    simp only [GaussianFoundations.Curve.mem_stab, ← dist_eq_zero (x := val _ _), ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_dist_val₂ continuous_fst (R.curve.continuous_tr _).snd' continuous_const) continuous_const
  have (n : ℕ) : ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p, ¬∃ u ∈ Z.pos ⁻¹' {t} ∩ S n, u ∈ R.curve.stab v := by
    have s := (Z.isCompact_preimage_pos (isCompact_singleton (x := t))).inter_right (closed n)
    have m : MeasurableSet {v | ¬∃ u ∈ Z.pos ⁻¹' {t} ∩ S n, u ∈ R.curve.stab v} := by exact (isClosed_exists_mem (Γ := (R.curve.stab ·)) s c).measurableSet.compl
    rw [Filter.Eventually, mem_ae_iff_prob_eq_one m, ← one_le_prob_iff]
    refine le_trans ?_ (measure_periods_le R D p s)
    exact measure_univ.ge.trans (measure_mono_ae (h.mono fun v h _ (k : ∃ _, _) => k.elim fun u k => sub n k.1.2 (h u k.2 k.1.1)))
  filter_upwards [ae_all_iff.2 this] with v h u m e
  exact by_contra fun n => let ⟨i, k⟩ := mem_iUnion.1 (all.superset n); h i ⟨u, ⟨e, k⟩, m⟩

variable [AllCrossings] (s : Spread Θ D) (r : Restricts N M q) {C : FullCurve D Z'}
  (per : ∀ p ∈ C.good, ∀ᵐ v ∂placesOver D p, M.act.periods v = Subgroup.zpowers (C.frob (p, v)))
include s r per

theorem Spread.exists_place {p g} (good : p ∈ C.good) (h : ∀ᵐ v ∂placesOver D p, IsConj g (C.frob (p, v))) (j : ℕ) :
    ∃ v, Z.HasLength (R.curve.stab v) (Real.log p) ∧ ∀ z ∈ classes (R.curve.stab v) (j * Real.log p), IsConj (g ^ j) (q z) := by
  have closed : IsClosed {z | IsConj (g ^ j) z} := by
    convert (Z'.isCompact_ker.image (f := fun u => u * g ^ j * u⁻¹) (by fun_prop)).isClosed
    refine Subset.antisymm (fun z m => ?_) (image_subset_iff.2 fun u _ => isConj_iff.2 ⟨u, rfl⟩)
    obtain ⟨u, rfl⟩ := isConj_iff.1 m
    refine ⟨_, Z'.pos_phase u, ?_⟩
    conv_rhs => rw [← Z'.real_mul_phase u, mul_assoc (Z'.real _), Z'.real_comm _ (_ * _), Z'.real_comm _ (Z'.phase u)]
    group
  refine ((s.ae_hasLength R p).and (ae_stab R (j * Real.log p) (closed.preimage q.hom.continuous) ?_)).exists.imp fun v k =>
    ⟨k.1, fun z ⟨a, u, m, e, x⟩ => IsConj.trans (k.2 u m e) (q.hom.1.map_isConj (isConj_iff.2 ⟨a, x⟩))⟩
  filter_upwards [h, per p good] with v h per u m e
  obtain ⟨n, k⟩ := Subgroup.mem_zpowers_iff.1 (per.subset (r.period m))
  rw [← q.pos_hom, ← k, Z'.pos_zpow, C.pos_frob] at e
  obtain rfl : n = j := by exact_mod_cast mul_right_cancel₀ (log_prime_pos p).ne' e
  change IsConj _ (q u); rw [← k, zpow_natCast]; exact h.pow j

theorem Spread.energy_eq (R' : Realisation M L'') {ψ} (o : Rules.IsOpenProfile ψ) : R.curve.energy (ψ ∘ q) = R'.curve.energy ψ := by
  have := Zeros.riemann Main.riemann
  obtain ⟨κ, S, a, h⟩ := exists_spectrum (arithmetic R)
  obtain ⟨κ', S', b, h'⟩ := exists_spectrum (arithmetic R')
  suffices _ by
    obtain ⟨x, y⟩ := Conductors.energy_pull q a.crosses b.crosses a.gives b.gives a.integral b.integral this (ψ := ψ) ⟨o.1, o.2, o.3, o.4⟩
    by_cases f : R'.curve.square.Fin ψ
    exacts [(ite_eq_left (x.2 f)).trans ((congrArg _ (y f)).trans (ite_eq_left f).symm), (ite_eq_right (mt x.1 f)).trans (ite_eq_right f).symm]
  refine (eventually_prime C.eventually_good).mono fun p good hp j pos => ?_
  obtain ⟨g, c⟩ := C.one_class _ (good hp)
  obtain ⟨v, l, k⟩ := s.exists_place R r per (good hp) c j
  obtain ⟨v', l', k'⟩ := s.exists_place R' (q := .ofHom (.id _)) ⟨by simp +contextual, fun _ _ => rfl⟩ per (good hp) c j
  exact ⟨_, (h _ v l j pos).mono k, (h' _ v' l' j pos).mono k'⟩

end GaussianFoundations.Motives.GaloisCurveConstruction
