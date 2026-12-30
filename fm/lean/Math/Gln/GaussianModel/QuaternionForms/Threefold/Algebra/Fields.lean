import Gln.GaussianModel.QuaternionForms.Threefold.Algebra.Form

noncomputable section
namespace QuaternionForms
open Walls Circles Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal Quaternion

variable {B B' B'' R R' R'' ι ι' ι'' : Type} [NRing B] [NRing R] [Fintype ι] [NRing B'] [NRing R'] [Fintype ι'] [NRing B''] [NRing R''] [Fintype ι'']

def Walls.Circles.Rotates (y' : Pt B') (β : B →ᵣ B') (θ : ℍ ≃ₐ[ℝ] ℍ) : Prop :=
  ∀ {y : Pt B} [y.IsAnchored] {a : Symbol y} {b : Symbol y'}, a.SymbolExtends β b → θ (value y a.circ) = value y' b.circ

open Classical in
@[irreducible] def Pt.rot (y : Pt B') (β : B →ᵣ B') : ℍ ≃ₐ[ℝ] ℍ := if Rotates y β .refl then .refl else epsilon (Rotates y β)

variable {y : Pt B} {y' : Pt B'} {y'' : Pt B''} [y.IsAnchored] [y'.IsAnchored] [y''.IsAnchored]

namespace Walls.Circles

theorem exists_rotates (β : B →ᵣ B') : ∃ θ, Rotates y' β θ := by
  by_cases i : (y'.comap β).IsAnchored
  swap
  · exact ⟨.refl, fun {y j a b} ⟨_, p, _⟩ => (i (by rwa [← p.base, p.point])).elim⟩
  obtain ⟨θ, e⟩ := exists_automorphism {x | ∃ (a : Symbol (y'.comap β)) (b : Symbol y'), a.SymbolExtends β b ∧ x = (-1 / 2 : ℝ) • (value _ a.circ, value _ b.circ)}
    (by rintro _ ⟨a, b, h, rfl⟩ _ ⟨c, d, k, rfl⟩; exact ⟨_, _, h.mul k, by simp [isValue.mul]⟩)
    (by rintro _ ⟨a, b, h, rfl⟩; exact congrArg ((-1 / 2 : ℝ) * ·) ((isValue.trace a).trans ((isValue.trace b).trans h.Γ_eq).symm))
  refine ⟨θ, fun {y _ a b} h => ?_⟩
  obtain rfl : y'.comap β = y := let ⟨_, p, _⟩ := h; p.base ▸ p.point
  simpa using e _ ⟨a, b, h, rfl⟩

theorem rotates (β : B →ᵣ B') {a : Symbol y} {b : Symbol y'} (k : a.SymbolExtends β b) : y'.rot β (value y a.circ) = value y' b.circ := by
  unfold Pt.rot
  split_ifs with h
  exacts [h k, Classical.epsilon_spec (exists_rotates (y' := y') β) k]

omit [y.IsAnchored] [y'.IsAnchored] in
theorem Symbol.exists_le [HasConst B'] {β : B →ᵣ B'} (e : y'.comap β = y) (a : Symbol y) : ∃ b : Symbol y', a.SymbolExtends β b := by
  obtain ⟨R, _, P, π, rfl, -⟩ := a.V.Z.exists_baseChange β (.refl _)
  exact ⟨_, ⟨P⟩, ⟨π, rfl, e⟩, rfl, rfl⟩

theorem exists_ne_zero (Z : Variety B R ι) [Nonempty ι] : ∃ a : Symbol y, a.Γ ≠ 0 := by
  obtain ⟨k, c, s, n⟩ : ∃ k : ℝ → ℝ, Continuous k ∧ (∀ t, k t ≠ 0 → 1 < t ∧ t < 3) ∧ ∫ t, k t ≠ 0 := by
    let k : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    refine ⟨k, k.continuous, fun t h => ?_, k.integral_pos.ne'⟩
    have := abs_lt.1 (show |t - 2| < 1 from k.support_eq.le h)
    constructor <;> linarith
  let φ (x : Pt R) := ∏ i, k (ENNReal.truncateToReal 3 (Z.depth i x))
  have C : Continuous fun x : Z.space y => φ x := continuous_finsetProd _ fun i _ =>
    c.comp ((ENNReal.continuous_truncateToReal (by simp)).comp (by fun_prop))
  have S (i) : tsupport (fun x : Z.space y => φ x) ⊆ (fun x => Z.depth i x.1) ⁻¹' Icc 1 3 := by
    refine closure_minimal (fun x m => ?_) (isClosed_Icc.preimage (by fun_prop))
    obtain ⟨a, b⟩ := s _ (Finset.prod_ne_zero_iff.1 m i (Finset.mem_univ i))
    refine ⟨le_of_not_ge fun h => a.not_ge ?_, le_of_not_ge fun h => ?_⟩
    · exact ENNReal.toReal_mono ENNReal.one_ne_top (min_le_of_right_le h : min 3 (Z.depth i x) ≤ 1)
    · simp [ENNReal.truncateToReal, min_eq_left h] at b
  have K : HasCompactSupport fun x : Z.space y => φ x :=
    (Z.isCompact_deep y (c := 1) (by simp)).of_isClosed_subset (isClosed_tsupport _) fun x m i => (S i m).1
  have F (x : Z.space y) (m) (i) : Z.depth i x.1 ≠ ⊤ := ne_top_of_le_ne_top (by simp) (@S i x m).2
  have T : Tests (Z.coords y) (φ ·) (Finset.univ.val.map fun i => .sq (Z.realDepth y i)) := ⟨.of_continuous C K, Multiset.forall_mem_map_iff.2
    fun i _ x m => and_self_iff.2 (affineAt_coord (Z.depth_mem_coords i) (by fun_prop) (F x m i)).smoothAt⟩
  have E := Z.inter_depths C K F
  obtain ⟨l, e⟩ := Multiset.exists_cons_of_mem (Finset.mem_univ_val (Classical.arbitrary ι))
  rw [e, Multiset.map_cons] at T E
  refine ⟨symbol Z T, E.trans_ne ?_⟩
  rw [setIntegral_congr_fun (g := fun t : ι → ℝ => ∏ i, k (t i)) (.univ_pi fun _ => measurableSet_Ioi), setIntegral_eq_integral_of_forall_compl_eq_zero,
    integral_fintype_prod_volume_eq_pow]
  · exact pow_ne_zero _ n
  · exact fun t => not_imp_comm.1 fun m i _ => zero_lt_one.trans (s _ (Finset.prod_ne_zero_iff.1 m i (Finset.mem_univ i))).1
  intro t m
  have p (i) : 0 < (t i).toNNReal := Real.toNNReal_pos.2 (m i trivial)
  have : IsProbabilityMeasure (Z.gauss y _) := ⟨Z.gauss_univ p⟩
  have M : MeasurableSet (Z.space y) := by
    simp only [Variety.space, Variety.spaces, ofPred_and, ofPred_forall]
    exact (isClosed_singleton.preimage (by fun_prop)).measurableSet.inter (.iInter fun i => (isOpen_lt continuous_const (by fun_prop)).measurableSet)
  dsimp only
  rw [integral_subtype_comap M φ, Measure.restrict_eq_self_of_ae_mem (μ := Z.gauss y _) Z.ae_mem_space]
  refine integral_eq_const ((Z.ae_depth_gauss p).mono fun x h => Finset.prod_congr rfl fun i _ => ?_)
  rw [h, ENNReal.truncateToReal, ENNReal.toReal_min (by simp) (by simp), ENNReal.coe_toReal, Real.coe_toNNReal _ (m i trivial).le, ENNReal.toReal_ofNat]
  have a := s 3
  have b := s (t i)
  clear * - a b
  grind

end Walls.Circles

namespace Pt

@[simp] theorem rot_id : y.rot (.id B) = .refl := by
  rw [rot, ite_eq_left]
  intro z _ a b h
  obtain rfl : y = z := let ⟨_, p, _⟩ := h; (congrArg y.comap p.base).symm.trans p.point
  rw [h.circ_eq]
  rfl

theorem rot_mem [HasConst B'] {β : B →ᵣ B'} (e : y'.comap β = y) {a} (m : a ∈ y.algebra) : y'.rot β a ∈ y'.algebra := by
  unfold algebra at m ⊢
  refine Algebra.adjoin_le (S := .comap (y'.rot β).toAlgHom (Algebra.adjoin ℝ (range fun a : Symbol y' => value y' a.circ))) (range_subset_iff.2 fun a => ?_) m
  obtain ⟨b, h⟩ := a.exists_le e
  exact Algebra.subset_adjoin ⟨b, (rotates β h).symm⟩

theorem rot_comp [HasConst B'] [HasConst B''] {β : B →ᵣ B'} {β' : B' →ᵣ B''} (e : y'.comap β = y) (e' : y''.comap β' = y') {a} (m : a ∈ y.algebra) :
    y''.rot (β'.comp β) a = y''.rot β' (y'.rot β a) := by
  unfold algebra at m
  refine Algebra.adjoin_le (S := (y''.rot (β'.comp β)).toAlgHom.equalizer ((y'.rot β).trans (y''.rot β')).toAlgHom) (range_subset_iff.2 fun a => ?_) m
  obtain ⟨b, h⟩ := a.exists_le e
  obtain ⟨c, k⟩ := b.exists_le e'
  refine (rotates _ ?_).trans ((congrArg (y''.rot β') (rotates β h)).trans (rotates β' k)).symm
  obtain ⟨P, p, d, rfl⟩ := h
  obtain ⟨Q, q, n, rfl⟩ := k
  have b : (q.hom.comp p.hom).base = β'.comp β := congrArg₂ NHom.comp q.base p.base
  exact Symbol.le_of (a' := (a.pull p d).pull q n) ⟨_, b, (congrArg y''.comap b).trans (by rw [← comap_comap, e', e])⟩ (n.trans d) (map_comap _ _ _) rfl rfl rfl

theorem algebra_le (Z : Variety B R ι) [Nonempty ι] {V : Submodule ℝ ℍ} (h : ∀ (R ι : Type) [NRing R] [Fintype ι] (Z : Variety B R ι) (c φ f g),
    c.card + 1 = Fintype.card ι → IsTest φ → IsCut (Z.coords y) c (tsupport φ) → AreHessians (Z.coords y) c (tsupport φ) →
      SmoothOn (Z.coords y) f (tsupport φ) → SmoothOn (Z.coords y) g (tsupport φ) → Z.Ω y c φ f g ∈ V) : y.algebra.toSubmodule ≤ V := by
  have m (a : Symbol y) : value y a.circ ∈ V := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1 fun L z =>
    ((value_spec (y := y)).2.1.comp L).dense (fun a n _ p k => (V.mem_dualAnnihilator L).1 z _
      ((Ω_eq ..).subst (motive := (· ∈ V)) (h _ _ a.V.Z _ _ _ _ n a.testsSymbol.1 p k a.left a.right))) a
  have one : 1 ∈ V := by
    obtain ⟨a, n⟩ := exists_ne_zero (y := y) Z
    have := V.add_mem (m (star a)) (m a)
    rwa [← isValue.star, star_eq, sub_add_cancel, isValue.trace, V.smul_mem_iff (by simpa)] at this
  rw [algebra, Algebra.adjoin_eq_span, Submodule.span_le]
  intro x k
  obtain rfl | ⟨r, a, rfl⟩ : x = 1 ∨ ∃ (r : ℝ) (a : Symbol y), x = r • value y a.circ := by
    induction k using Submonoid.closure_induction_left with
    | one => exact .inl rfl
    | mul_left x k z _ i =>
      obtain ⟨b, rfl⟩ := k
      obtain rfl | ⟨r, a, rfl⟩ := i
      exacts [.inr ⟨1, b, by simp⟩, .inr ⟨-2 * r, b * a, by rw [isValue.mul, mul_smul_comm]; module⟩]
  exacts [one, V.smul_mem r (m a)]

end Pt

namespace Variety
variable {Z : Variety B R ι} {P : Variety B' R' ι'} (π : Z.Hom P) (e : y'.comap π.base = y) (s : Surjective π.line) {c : Multiset (Form (Z.space y))}
include s

theorem Hom.Ω_map {φ f g} (t : Tests (Z.coords y) φ (.mul f g ::ₘ c)) :
    P.Ω y' (c.map (.comap (π.map e))) (φ ∘ π.map e) (f ∘ π.map e) (g ∘ π.map e) = y'.rot π.base (Z.Ω y c φ f g) := by
  simp only [Ω_eq]
  exact (rotates (a := symbol Z t) π.base ⟨(⟨P⟩ : Var y'), ⟨π, rfl, e⟩, (Fintype.card_of_bijective ⟨π.line.2, s⟩).symm, rfl⟩).symm

theorem Hom.enlarges {U U' c'} (o : IsRegion (Z.coords y) U) (p : IsCut (Z.coords y) c U) (o' : IsRegion (P.coords y') U')
    (p' : IsCut (P.coords y') c' U') (k : c' = c.map (.comap (π.map e))) (l : π.map e ⁻¹' U ⊆ U') :
    (P.cut o' p').Enlarges (Z.cut o p) (π.map e) (y'.rot π.base) := by
  subst k
  refine ⟨π.pulls e, π.isProperMap e s, l, fun t a b => ?_, fun t a => ?_⟩
  · simpa using π.Ω_map e s (tmul a b (tests_of_isCut_of_testOn p t))
  · simpa using π.inter_map e s (tests_hessian_cons a (tests_of_isCut_of_testOn p t))

end Variety
end QuaternionForms
