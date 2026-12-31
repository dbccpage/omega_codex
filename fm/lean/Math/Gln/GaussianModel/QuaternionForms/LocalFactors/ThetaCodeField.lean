import Gln.GaussianModel.Foundations.MotivesFromCodes
import Gln.GaussianModel.QuaternionForms.Cone.CrossingMeasureHypothesis
import Gln.GaussianModel.QuaternionForms.Cone.Covers
import Gln.GaussianModel.QuaternionForms.GlobalCurve.GaloisCovers.Theorems

noncomputable section
namespace QuaternionForms
open GaussianFoundations Laurent Integers Set Function Filter Topology MeasureTheory Cone Translations
open GaussianFoundations.Motives.Conductors (slice slice_univ)
open GaussianFoundations.Cross (classes)
variable {K L M : Type} [CField K] [CField L] {α : Translations K Flow.line} {Z : Flow} {β : Translations L Z} {κ : Measure Z}
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [CompactSpace M] [T2Space M]

theorem isClosed_isConj : IsClosed {x : M × M | IsConj x.1 x.2} := by
  convert isClosedMap_snd_of_compactSpace _ (isClosed_eq (f := fun x : M × M × M => x.1 * x.2.1 * x.1⁻¹) (g := (·.2.2)) (by fun_prop) (by fun_prop))
  ext; simp

theorem Cone.Arithmetic.stabiliser (A : Cone.Arithmetic β κ) (f : Z →ₜ* M) {p : Nat.Primes} {g : M} (h : ∀ j > 0, ∀ᵐ z ∂slice κ p j, IsConj (g ^ j) (f z))
    {o : β.Place} (k : o.IsOver p) : (∀ σ ∈ o.D, Z.pos σ = 0 → f σ = 1) ∧ ∃ θ ∈ o.D, Z.pos θ = Real.log p ∧ IsConj g (f θ) := by
  obtain ⟨D, μ, S, d, -⟩ := A.exists_splits k (A.nonempty_completion o).some
  have := S.sigmaFinite
  have key {j : ℕ} (l : 0 < j) (σ : o.D) (e : pos σ = j * Real.log p) : IsConj (g ^ j) (f σ) := by_contra fun n => by
    have c : IsClosed {z | IsConj (g ^ j) (f z)} := isClosed_isConj.preimage (continuous_const.prodMk f.continuous)
    replace h := h j l
    rw [show slice κ p j = _ from S.restrict_prime p (n := j) (by omega)] at h
    obtain ⟨x, h⟩ := (Measure.ae_ae_of_ae_prod (ae_of_ae_map (by fun_prop) h)).exists
    have near := eventually_nhdsWithin_iff.1 ((eventually_nhds_subtype_iff _ σ (Z.pos · = pos σ)).1 ((Spot.cyclic k).isLocallyConstant.eventually_eq σ))
    obtain ⟨z, ⟨a, b⟩, c, m, -⟩ := ((frequently_ae_mem_iff.2 ((Measure.mem_support_iff_forall _).1 (S.support (d.ge σ.2) fun z => by
      simp [← Cocompact.pos_coe, z, l.ne', (Cone.log_prime_pos p).ne', -Real.log_eq_zero] at e) _ (near.and (c.compl_mem_nhds n))).ne').and_eventually
        ((ae_imp_of_ae_restrict h).and (S.mem p))).exists
    exact b ((c ((a (d.le m)).trans e)).trans (f.1.map_isConj (isConj_iff.2 ⟨_, rfl⟩)).symm)
  obtain ⟨θ, e⟩ := (Spot.cyclic k).exists_frobenius
  refine ⟨fun σ m z => ?_, θ, θ.2, e, by simpa using key one_pos θ (by simpa)⟩
  simpa [eq_comm] using (isClosed_isConj.preimage (f := fun x : M × M => (x.1, x.2 * f σ)) (by fun_prop)).mem_of_mapClusterPt
    (mapClusterPt_one_atTop_pow (g, f θ)) ((eventually_gt_atTop 0).mono fun j l => by
      simpa using key l (θ ^ j * ⟨σ, m⟩) (by simpa [e] using! z))

namespace OpsIn.PresentsCover
variable {Λ : Lin} [World Λ] [Large Λ] {Θ : Integers.Theta Λ} {φ : OpsIn K Λ} {ψ : OpsIn L Λ} {N : Integers.Cover Θ Z}

open GaussianFoundations.Cross in
theorem arithmetic (h : ψ.PresentsCover N β) : ∃ (Λ' : Lin) (_ : World Λ') (R : Realisation N Λ') (κ : Measure Z), Cone.Arithmetic β κ ∧
    ∀ (p : Nat.Primes) v, Z.HasLength (R.curve.stab v) (Real.log p) → ∀ j > (0 : ℕ), ∀ᵐ z ∂slice κ p j, z ∈ classes (R.curve.stab v) (j * Real.log p) := by
  obtain ⟨Λ', _, R, κ, k, G⟩ := h.globalCurve
  obtain ⟨⟨C, box⟩, primes⟩ := Motives.GaloisCurveConstruction.arithmetic R
  obtain ⟨S, s⟩ := exists_solved k ⟨|C| + 1, primes.mono fun p h prime => let ⟨v, ℓ, n, l, e⟩ := h prime; ⟨ℓ, n, e, fun j q => by
    simpa using (orbits_point (R.curve.place v) l).le_atom k (fun _ => l) l.pos q (weight_of_quadratic (C := R.curve.square) box _)⟩⟩
  refine ⟨Λ', _, R, κ, ⟨h.algClosed N.act.constants_le, G, S, ⟨_, k, s.gives⟩, s.integral⟩, fun p v l j pos => ?_⟩
  have := l.pos
  have big := (orbits_point (R.curve.place v) l).le_measure k l.pos.le (by positivity) (fun _ => l.multiple j) (weight_one s.binomial (by positivity))
  have total := slice_univ s.full p.2 pos
  rw [slice, Measure.restrict_apply_univ] at total
  have m := (isCompact_classes (R.curve.isClosed_periods (R.curve.place v)) (j * Real.log p)).measurableSet
  rw [slice, ← Measure.restrict_congr_set (ae_eq_of_subset_of_measure_ge (t := Z.pos ⁻¹' {j * Real.log p}) (fun _ => pos_of_classes)
    (by simpa [total, iUnion_const] using big) m.nullMeasurableSet (by simp [total]))]
  exact ae_restrict_mem m

variable (h : φ.PresentsCover Θ.cover α)
include h

theorem integral : α.Integral := ⟨fun X => by
  obtain ⟨N, ψ, k, -⟩ := h.exists_lift (α := X.β) X.i (fun _ => X.out.mem_consts) X.out.apply_map fun _ => X.out.fixed
  obtain ⟨_, _, _, κ, A, -⟩ := k.arithmetic
  exact ⟨κ, A⟩⟩

variable (N) in
theorem exists_extension : ∃ (X : α.Extension Z) (ψ : OpsIn X.L Λ), ψ.PresentsCover N X.β := by
  obtain ⟨L, _, β, ψ, k⟩ := exists_presentsCover N
  obtain ⟨i, e⟩ : ∃ i : K →ₒ L, ∀ a, ψ (i a) = φ a := OpHom.exists_factor (C := Op Λ) ⟨φ.1, φ.2, φ.3⟩ ⟨ψ.1, ψ.2, ψ.3⟩
    fun a => k.mem_range.2 (N.le (h.mem_range.1 ⟨a, rfl⟩))
  have inj : Injective ψ := OpHom.injective (⟨ψ.1, ψ.2, ψ.3⟩ : L →ₒ Op Λ)
  have back {a} (m : Θ.field (ψ a).graph) : a ∈ range i := (h.mem_range.2 m).imp fun b f => inj ((e b).trans f)
  have const (a) : i a ∈ QuaternionForms.consts L ↔ a ∈ QuaternionForms.consts K := by rw [k.mem_consts, e, h.mem_consts]
  refine ⟨⟨L, β, i, Z.toLine.surjective, Z.isCompact_ker, ⟨fun m => ?_, fun ⟨a, m, e⟩ => e ▸ (const a).2 m⟩, fun σ a => inj (Op.graph_inj.1 ?_),
    fun {a} f => back (N.fixed (k.mem_range.1 ⟨a, rfl⟩) fun g z => by rw [← k.act, f g z])⟩, ψ, k⟩
  · obtain ⟨a, rfl⟩ := back (Θ.cover.act.constants_le (k.mem_consts.1 m)); exact ⟨a, (const a).1 m, rfl⟩
  rw [k.act, e, e, h.act]; exact N.apply_eq Θ.cover.toAbove rfl (h.mem_range.1 ⟨a, rfl⟩)

set_option maxHeartbeats 600000 in
omit h in
theorem frobenius [Sheaves Λ] [Places Λ] {X : α.Extension Z} {ψ : OpsIn X.L Λ} (k : ψ.PresentsCover N X.β)
    (f : Z →ₜ* M) (lie : Galois.NoSmallSubgroups M) {P : ℕ → M → Prop} (conj : ∀ p g x, P p x → P p (g * x * g⁻¹))
    (per : ∀ᶠ p : Nat.Primes in cofinite, ∀ᵐ v ∂placesOver Θ.primes p, ∃ u ∈ N.act.periods v, Z.pos u = Real.log p ∧ P p (f u)) :
    X.Frobenius f P := by
  obtain ⟨Λ', _, R, κ, A, cls⟩ := k.arithmetic
  obtain ⟨V, n, lie⟩ := lie
  obtain ⟨U, sub, op, one⟩ := mem_nhds_iff.1 (f.continuous.tendsto' 1 1 (map_one f) n)
  have kill (H : Subgroup Z) (h : ∀ u ∈ H, Z.pos u = 0 → u ∈ U) {u} (m : u ∈ H) (z : Z.pos u = 0) : f u = 1 :=
    (lie ((H ⊓ Z.ker).map f.1) (image_subset_iff.2 fun u m => sub (h u m.1 m.2))).le ⟨u, ⟨m, z⟩, rfl⟩
  obtain ⟨B, m, -, inj⟩ := N.exists_primitive
  have small := N.asymptotic m inj le_rfl (θ := 1) (by simp [N.act.one_apply m, tendsto_const_nhds]) (op.mem_nhds one)
  simp only [Pi.one_apply, Z.pos_one, inv_one, one_mul] at small
  have len := Motives.GaloisCurveConstruction.likely_hasLength R
  obtain ⟨g, law⟩ : ∃ g : Nat.Primes → M, ∀ᶠ p : Nat.Primes in cofinite, ∀ j > 0, ∀ᵐ z ∂slice κ p j, IsConj (g p ^ j) (f z) := by
    refine Eventually.choice (r := fun (p : Nat.Primes) g => ∀ j > 0, ∀ᵐ z ∂slice κ p j, IsConj (g ^ j) (f z)) <|
      (exists_of_likely (len.and (Motives.GaloisCurveConstruction.likely_stab R (fun _ => Z.isCompact_ker.diff op)
        (small.mono fun _ s u m k => k.2 (s u m k.1))))).mono fun p ⟨v, l, s⟩ => ?_
    obtain ⟨θ, t, e⟩ := l.mem
    refine ⟨f θ, fun j z => (cls p v l j z).mono fun _ ⟨a, u, m, q, x⟩ => isConj_iff.2 ⟨f a, ?_⟩⟩
    have := kill _ (fun u m z => by_contra fun n => s u m ⟨z, n⟩) (mul_mem (inv_mem (pow_mem t j)) m) (by simp [e, q])
    simp only [map_mul, map_inv, map_pow, inv_mul_eq_one] at this
    simp [← x, this]
  have meet : ∀ᶠ x in likely Θ.primes, ∃ u ∈ Z.pos ⁻¹' {Real.log x.1} ∩ {z | IsConj (g x.1) (f z)}, u ∈ N.act.periods x.2 := by
    rw [likely_iff] at len ⊢
    refine tendsto_nhds_bot_mono len (law.mono fun p law => ?_)
    have c : IsClosed {z | IsConj (g p) (f z)} := isClosed_isConj.preimage (continuous_const.prodMk f.continuous)
    refine le_trans (Motives.GaloisCurveConstruction.measure_periods_le R Θ.primes p ((Crossings.isCompact_level (Real.log p)).inter_right c)) (measure_mono fun v => mt ?_)
    intro (l : Z.HasLength (R.curve.stab v) (Real.log p))
    have : NeZero (slice κ p 1) := ⟨Measure.measure_univ_pos.1 (by simp [slice_univ A.full p.2 one_pos, Cone.log_prime_pos])⟩
    obtain ⟨_, ⟨a, u, m, e, rfl⟩, c⟩ := ((cls p v l 1 one_pos).and (law 1 one_pos)).exists
    exact ⟨u, ⟨by simpa using e, (pow_one (g p) ▸ c).trans (f.1.map_isConj (isConj_iff.2 ⟨a, rfl⟩)).symm⟩, m⟩
  suffices ∀ᶠ p : Nat.Primes in cofinite, P p (g p) ∧ ∀ j > 0, ∀ᵐ z ∂slice κ p j, IsConj (g p ^ j) (f z) by
    refine (Nat.cofinite_eq_atTop ▸ (Finite.image Subtype.val this).eventually_cofinite_notMem).mono fun p n hp => ?_
    obtain ⟨a, b⟩ := by_contra fun k => n ⟨⟨p, hp⟩, k, rfl⟩
    obtain ⟨o, k⟩ := A.exists_place (some ⟨p, hp⟩)
    obtain ⟨one, θ, m, e, c⟩ := A.stabiliser f b k
    exact ⟨o, k, one, θ, m, e, let ⟨x, e⟩ := isConj_iff.1 c; e ▸ conj _ _ _ a⟩
  refine ((exists_of_likely (small.and (meet.and (likely_of_ae (Q := fun x => ∃ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 ∧ P x.1 (f u)) per)))).mono
    fun p ⟨v, s, ⟨u, ⟨e, c⟩, m⟩, θ, t, q, a⟩ => ?_).and law
  let H : Subgroup Z := ⟨⟨⟨N.act.periods v, fun a b ι _ B m => (N.act.val_mul b m _).trans (a ι B m)⟩, fun _ _ _ m => by rw [N.act.one_apply m]⟩,
    fun {u} a _ _ B m => by rw [← N.act.val_mul a m u⁻¹, inv_mul_cancel, N.act.one_apply m]⟩
  have := kill H s (H.mul_mem (H.inv_mem m) t) (by simp [q, show Z.pos u = _ from e])
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  obtain ⟨x, e⟩ := isConj_iff.1 c.symm
  exact e ▸ conj _ _ _ (this ▸ a)

end OpsIn.PresentsCover
end QuaternionForms
