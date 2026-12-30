import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Legs

noncomputable section
namespace FormsAsCovers.Blur.Homog
open Grand Chain 𝔸 MeasureTheory Set Filter Topology NumberField Hodge
open Matrix hiding vec
open GaussianFoundations.Ideles (Adele Place)
open scoped Pointwise

variable {n k : ℕ} {c : Chain n} {φ : Test (Fin n) ℝ} {u x : Fin n → 𝔸} {r s : ℝ}

def secondDifference₃ (u : Fin n → 𝔸) (φ : Test (Fin n) ℝ) : Test (Fin n) ℝ := φ - (2⁻¹ : ℝ) • (Test.translate u φ + Test.translate (-u) φ)

theorem secondDifference_apply (x) : secondDifference₃ u φ x = φ x - 2⁻¹ * (φ (x - u) + φ (x + u)) := by simp [secondDifference₃, mul_add]

theorem mirror_wave_eq_mul (η) : Test.mirror (secondDifference₃ u φ) η = (1 - (psi (η ⬝ᵥ u) : ℂ).re) * Test.mirror φ η := by
  have := mirror_translate_add φ u η
  simp [secondDifference₃]; linarith

theorem widen_wave_comm (z : r ≠ 0) (e : real u = 0) : widen r (secondDifference₃ u φ) = secondDifference₃ u (widen r φ) := by
  have (y) (e : real y = 0) (x : Fin n → 𝔸) : vec (r⁻¹ • real (x + y)) (finite (x + y)) = vec (r⁻¹ • real x) (finite x) + y := by
    conv_rhs => rw [← vec_real_finite (_ + y)]
    simp [e]
  ext x
  simp only [widen_apply z, secondDifference_apply, sub_eq_add_neg _ u, this u e, this (-u) (by simp [e])]

theorem upto_mirror_secondDifference_nonneg (p : ∀ η, 0 ≤ Test.mirror φ η) (c : Chain n) (s) : 0 ≤ c.upto s (Test.mirror (secondDifference₃ u φ)) := by
  rw [c.upto_of_zero (by rw [mirror_wave_eq_mul]; simp)]
  exact integral_nonneg fun η => (mul_nonneg (sub_nonneg.2 ((Complex.re_le_norm _).trans (by simp))) (p η)).trans (mirror_wave_eq_mul η).ge

theorem upto_edge_mirror_secondDifference_eq_zero (h : IsProper c) (A : c.Atomic s) (m : u ∈ c.fwd.stab s) : c.mirror.upto (edge c.mirror) (Test.mirror (secondDifference₃ u φ)) = 0 := by
  rw [c.mirror.upto_of_zero (by rw [mirror_wave_eq_mul]; simp)]
  refine integral_eq_zero_of_ae (tendsto_nhds_unique (tendsto_early c.mirror _
    (isClosed_eq (Test.mirror (secondDifference₃ u φ)).continuous continuous_const).measurableSet.compl) (tendsto_const_nhds.congr fun a => .symm ?_))
  have := (c.isTransform (-edge c.mirror) (-a)).map_add_iff.1 (m _ _ ((h.atomic_iff.1 A).le.trans h.edge_le))
  rw [neg_neg, neg_neg] at this
  exact this.mono (q := fun η => Test.mirror (secondDifference₃ u φ) η = 0) fun η e => by simp [mirror_wave_eq_mul, e]

variable [HasField n] {v : Place (Fld n)} {Λ L : Set (Vectors v)} {a : (Fld n)ˣ}

theorem isAt_add (h : IsAt v x) (k : IsAt v u) : IsAt v (x + u) := ⟨by simp [h.1, k.1], fun w o => by simp [h.2 w o, k.2 w o]⟩
theorem isAt_neg (k : IsAt v u) : IsAt v (-u) := ⟨by simp [k.1], fun w o => by simp [k.2 w o]⟩
theorem isAt_sub (h : IsAt v x) (k : IsAt v u) : IsAt v (x - u) := sub_eq_add_neg x u ▸ isAt_add h (isAt_neg k)

structure IsCell (Λ : Set (Vectors v)) (φ : Test (Fin n) ℝ) : Prop where
  apply_zero : φ 0 = 1
  factor : HasFactor v Λ φ
  nonneg (η) : 0 ≤ Test.mirror φ η
  periodic {y : Fin n → 𝔸} : IsAt v y → component v y ∈ Λ → Function.Periodic φ y

namespace IsCell
variable (f : IsCell Λ φ)
include f

theorem apply (m : IsAt v x) : φ x = Λ.indicator 1 (component v x) := by rw [f.factor x m, f.apply_zero, one_mul]

protected theorem widen (p : 0 < r) : IsCell Λ (widen r φ) where
  apply_zero := by simpa using f.apply_zero
  factor x m := by rw [widen_apply_zero, ← f.factor x m, widen_apply p.ne', m.1, smul_zero, ← m.1, vec_real_finite]
  nonneg η := by
    rw [mirror_widen p, Test.smul_apply, widen_apply (inv_pos.2 p).ne']
    exact smul_nonneg (by positivity) (f.nonneg _)
  periodic {x} m l y := by
    rw [widen_apply p.ne', widen_apply p.ne', ← f.periodic m l (vec _ (finite y)), ← vec_real_finite (vec _ (finite y) + x)]
    simp [m.1]

theorem secondDifference_congr (m : IsAt v (u - x)) (l : component v (u - x) ∈ Λ) : secondDifference₃ u φ = secondDifference₃ x φ := by
  ext y
  rw [secondDifference_apply, secondDifference_apply, ← f.periodic m l (y - u), ← f.periodic m l (y + x), sub_add_sub_cancel, add_add_sub_cancel]

theorem wave_zero_eq_one_and_integral_eq_zero (l : IsLattice Λ) (m : IsAt v u) (o : component v u ∉ Λ) : secondDifference₃ u φ 0 = 1 ∧ ∫ x, secondDifference₃ u φ x = 0 := by
  obtain ⟨H, rfl⟩ := l.group
  refine ⟨?_, by rw [← Test.mirror_apply_zero, mirror_wave_eq_mul]; simp⟩
  rw [secondDifference_apply, zero_sub, zero_add, f.apply_zero, f.apply m, f.apply (isAt_neg m), indicator_of_notMem o, indicator_of_notMem (by simpa using o)]; simp

theorem period_wave_mem_Icc (h : HasLeg c v) (l : IsLattice Λ) (m : IsAt v u) (o : component v u ∉ Λ) (i : FinitePlace.embedding v a.1 • Λ ⊆ Λ)
    (j : FinitePlace.embedding v a.1 • component v u ∈ Λ) : period c (secondDifference₃ u φ) ∈ Icc (lam v c Λ - c.fieldAnomaly a) (lam v c Λ) := by
  have pos {ψ : Test (Fin n) ℝ} (z : ψ 0 = 0) (p : ∀ x, IsAt v x → 0 ≤ ψ x) : 0 ≤ period c ψ := by
    rw [period_of_zero c z]
    exact integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_on).2 (h.ae_early_edge.mono fun x ⟨_, A, m⟩ r => p x (h.isAt A m r)))
  have one := (f.wave_zero_eq_one_and_integral_eq_zero l m o).1
  have nn (y) : 0 ≤ Λ.indicator (1 : Vectors v → ℝ) y := indicator_nonneg (fun _ _ => zero_le_one) y
  have e := h.period_eq f.factor
  have g := f.factor.mult a⁻¹
  have z : (multGL n a⁻¹ • φ) 0 = 1 := by rw [Test.act_apply, mulVec_zero, f.apply_zero]
  rw [f.apply_zero] at e
  constructor
  · have := pos (ψ := secondDifference₃ u φ + multGL n a⁻¹ • φ - (2 : ℝ) • φ) (by rw [Test.sub_apply, Test.add_apply, one, z]; norm_num [f.apply_zero]) fun x k => by
      rw [Test.sub_apply, Test.add_apply, g x k, z, Test.smul_apply, secondDifference_apply, f.apply k, f.apply (isAt_sub k m), f.apply (isAt_add k m),
        Units.val_inv_eq_inv_val, map_inv₀, ← preimage_smul₀ ((map_ne_zero _).2 a.ne_zero), map_sub, map_add]
      obtain ⟨H, rfl⟩ := l.group
      generalize component v x = y
      have i {y} (m : y ∈ H) : FinitePlace.embedding v a.1 • y ∈ H := i (smul_mem_smul_set m)
      simp only [SetLike.mem_coe] at o j
      generalize FinitePlace.embedding v a.1 = b at i j
      by_cases p : y ∈ H
      · norm_num [p, i p, sub_eq_add_neg, add_mem_cancel_left p, o]
      by_cases q : b • y ∈ H
      · by_cases s : y - component v u ∈ H <;> by_cases t : y + component v u ∈ H <;> norm_num [p, q, s, t]
      have s : y - component v u ∉ H := fun s => q (by simpa [smul_sub] using add_mem (i s) j)
      have t : y + component v u ∉ H := fun s => q (by simpa using sub_mem (i s) j)
      simp [p, q, s, t]
    rw [h.period_sub, h.period_add, h.period_smul, h.period_eq g, z, h.lam_smul l, h.fixed.fieldAnomaly_inv] at this
    linarith
  · have := pos (ψ := φ - secondDifference₃ u φ) (by simp [one, f.apply_zero]) fun x k => by
      rw [Test.sub_apply, secondDifference_apply, f.apply (isAt_sub k m), f.apply (isAt_add k m)]
      linarith [nn (component v (x - u)), nn (component v (x + u))]
    rw [h.period_sub] at this
    linarith

end IsCell

theorem exists_mem_of_lam_lt (h : HasLeg c v) (l : IsLattice Λ) (k : IsLattice L) (lt : lam v c Λ < lam v c L) :
    ∃ s, c.Atomic s ∧ ∃ x ∈ c.fwd.stab s, real x = 0 ∧ component v x ∈ L \ Λ := by
  have e := (h.lam_sub (k.inter l) k inter_subset_left).2
  have := h.lam_mono (k.inter l) l inter_subset_right
  obtain ⟨x, ⟨d, r⟩, s, A, m⟩ := ((frequently_ae_mem_iff.2 (e ▸ (ENNReal.ofReal_pos.2 (by linarith)).ne')).and_eventually h.ae_early_edge).exists
  exact ⟨s, A, x, m, r, d.1, fun q => d.2 ⟨d.1, q⟩⟩

def integralSublattice (L : Set (Vectors v)) (ξ : Vectors v) : Set (Vectors v) := L ∩ {y | ‖ξ ⬝ᵥ y‖ ≤ 1}

structure IsStable (L : Set (Vectors v)) : Prop extends IsLattice L where
  smul_mem {t : v.adicCompletion (Fld n)} {y} : ‖t‖ ≤ 1 → y ∈ L → t • y ∈ L

theorem IsStable.smul_subset (h : IsStable L) {t : v.adicCompletion (Fld n)} (l : ‖t‖ ≤ 1) : t • L ⊆ L := smul_set_subset_iff.2 fun _ => h.smul_mem l

protected theorem IsStable.isStable_integralSublattice (h : IsStable L) (ξ) : IsStable (integralSublattice L ξ) := by
  obtain ⟨H, rfl⟩ := h.group
  let K := IsUltrametricDist.closedBall_openAddSubgroup (v.adicCompletion (Fld n)) one_pos
  have e : {y : Vectors v | ‖ξ ⬝ᵥ y‖ ≤ 1} = (ξ ⬝ᵥ ·) ⁻¹' K := Set.ext fun _ => mem_closedBall_zero_iff.symm
  have k : Continuous fun y : Vectors v => ξ ⬝ᵥ y := by fun_prop
  refine ⟨?_, fun {t y} l m => ⟨h.smul_mem l m.1, show ‖_‖ ≤ 1 by rw [dotProduct_smul, norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) l).trans m.2⟩⟩
  rw [integralSublattice, e]
  exact ⟨h.isCompact.inter_right (K.isClosed.preimage k), h.isOpen.inter (K.isOpen.preimage k), H ⊓ K.1.comap (.mk' (ξ ⬝ᵥ ·) (dotProduct_add ξ)), rfl⟩

def IsPeriod (a : (Fld n)ˣ) (L : Set (Vectors v)) (ξ : Vectors v) (ψ : Test (Fin n) ℝ) : Prop :=
  ∃ φ u, IsCell (integralSublattice L ξ) φ ∧ IsAt v u ∧ component v u ∈ L ∧ ξ ⬝ᵥ component v u = (FinitePlace.embedding v a.1)⁻¹ ∧ ψ = secondDifference₃ u φ

theorem IsPeriod.order {ξ ψ} (P : IsPeriod a L ξ ψ) (l : IsStable L) (small : ‖FinitePlace.embedding v a.1‖ < 1) (h : HasLeg c v) (H : HasHeight k c)
    (p : 0 < r) (le : r ≤ 1) : lam v c (integralSublattice L ξ) - c.fieldAnomaly a - cost n k * ψ.gauge (n + k) * r * height k c * 2 ≤ c.G (widen r ψ) ∧
      (lam v c (integralSublattice L ξ) + c.fieldAnomaly a < lam v c L → c.G (widen r ψ) ≤ lam v c (integralSublattice L ξ) + cost n k * ψ.gauge (n + k) * r * height k c * 2) := by
  obtain ⟨φ, u, f, m, mem, pole, rfl⟩ := P
  have z := (map_ne_zero (FinitePlace.embedding v)).2 a.ne_zero
  have l' := l.isStable_integralSublattice ξ
  have per := (f.widen p).period_wave_mem_Icc (a := a) h l'.1 m (fun o => (one_lt_inv₀ (norm_pos_iff.2 z)).2 small |>.not_ge (by rw [← norm_inv, ← pole]; exact o.2))
    (l'.smul_subset small.le) ⟨l.smul_mem small.le mem, show ‖_‖ ≤ 1 by rw [dotProduct_smul, pole, smul_eq_mul, mul_inv_cancel₀ z, norm_one]⟩
  have one := abs_le.1 (H.abs_widen_le tail_le_whole p le (secondDifference₃ u φ))
  have two := abs_le.1 (H.abs_widen_le middle_le_whole p le (secondDifference₃ u φ))
  have e := h.G_eq (widen r (secondDifference₃ u φ))
  rw [divisor, period.eq_1 c.mirror] at e
  rw [widen_wave_comm p.ne' m.1] at e one two ⊢
  refine ⟨by linarith [upto_mirror_secondDifference_nonneg (u := u) (f.widen p).nonneg c.mirror (edge c.mirror), per.1, one.1, two.1], fun lt => ?_⟩
  suffices c.mirror.upto (edge c.mirror) (Test.mirror (secondDifference₃ u (widen r φ))) = 0 by linarith [per.2, one.2, two.2]
  obtain ⟨s, A, x, stab, re, inL, out⟩ := exists_mem_of_lam_lt h (l'.1.smul ((map_ne_zero (FinitePlace.embedding v)).2 a⁻¹.ne_zero)) l.1
    (by rwa [h.lam_smul l'.1, h.fixed.fieldAnomaly_inv, sub_neg_eq_add])
  rw [Units.val_inv_eq_inv_val, map_inv₀, mem_inv_smul_set_iff₀ z] at out
  have big : 1 < ‖FinitePlace.embedding v a.1 * ξ ⬝ᵥ component v x‖ := not_le.1 fun q => out ⟨l.smul_mem small.le inL, show ‖_‖ ≤ 1 by rwa [dotProduct_smul]⟩
  have ne := right_ne_zero_of_mul (norm_pos_iff.1 (one_pos.trans big))
  have inv := (norm_inv _).trans_lt (inv_lt_one_of_one_lt₀ big)
  obtain ⟨t, int, near⟩ := (v.denseRange_algebraMap (Fld n)).exists_mem_open (s := {t | ‖t‖ < 1} ∩ (fun t => component v u - t • component v x) ⁻¹' integralSublattice L ξ)
    ((isOpen_lt continuous_norm continuous_const).inter (l'.isOpen.preimage (by fun_prop))) ⟨_, inv, by
      obtain ⟨K, rfl⟩ := l.group
      refine ⟨sub_mem (H := K) mem (l.smul_mem inv.le inL), show ‖_‖ ≤ 1 from ?_⟩
      rw [dotProduct_sub, dotProduct_smul, pole, mul_inv, smul_eq_mul, inv_mul_cancel_right₀ ne, sub_self, norm_zero]; exact zero_le_one⟩
  have stab : multIn n 𝔸 t *ᵥ x ∈ c.fwd.stab s :=
    A.group_time 1 ▸ h.fixed.mult_mem_group 1 h.sharp (h.prime ▸ Period.mk_le_one.1 (le_of_lt int)) (A.group_time 1 ▸ stab)
  rw [(f.widen p).secondDifference_congr (isAt_sub m (h.isAt A stab (by rw [real_mulVec, re, map_zero]))) (by rw [map_sub, component_multIn]; exact near)]
  exact upto_edge_mirror_secondDifference_eq_zero h.1 A stab

theorem exists_frame {ι : Type} [Fintype ι] {ξ : ι → Vectors v} {ψ : ι → Test (Fin n) ℝ} {B : Set (Vectors v)} (P : ∀ i, IsPeriod a L (ξ i) (ψ i))
    (l : IsStable L) (b : IsLattice B) (small : ‖FinitePlace.embedding v a.1‖ < 1) (cut : ∀ y, y ∈ B ↔ ∀ i, ‖ξ i ⬝ᵥ y‖ ≤ 1)
    (fine : B ⊆ FinitePlace.embedding v (a ^ (Fintype.card ι + 2)).1 • L) (k : ℕ) :
    ∃ C, ∀ c : Chain n, HasLeg c v → HasHeight k c → 0 < c.fieldAnomaly a → ∀ r ∈ Ioc (0 : ℝ) 1,
      (∀ i, lam v c B - c.fieldAnomaly a - C * r * height k c ≤ c.G (widen r (ψ i))) ∧
        ∃ i, c.G (widen r (ψ i)) ≤ lam v c B + Fintype.card ι * c.fieldAnomaly a + C * r * height k c := by
  classical
  obtain ⟨C, hC⟩ := Finite.exists_le fun i => cost n k * (ψ i).gauge (n + k)
  refine ⟨2 * C, fun c h H pos r ⟨p, le⟩ => ?_⟩
  have err (i) : cost n k * (ψ i).gauge (n + k) * r * height k c ≤ C * r * height k c := by have := height_nonneg k c; grw [hC]
  have ord (i) := (P i).order l small h H p le
  refine ⟨fun i => ?_, ?_⟩
  · have sub : B ⊆ L := fine.trans (l.smul_subset (by rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) small.le))
    linarith [(ord i).1, err i, h.lam_mono b (l.isStable_integralSublattice (ξ i)).1 fun y m => ⟨sub m, (cut y).1 m i⟩]
  have far := h.lam_mono b (l.1.smul ((map_ne_zero _).2 (Units.ne_zero _))) fine
  have pow (j : ℕ) : c.fieldAnomaly (a ^ (j + 1)) = (j + 1) * c.fieldAnomaly a := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, h.fixed.fieldAnomaly_mul, ih]; push_cast; ring
  rw [h.lam_smul l.1, pow] at far
  push_cast at far
  suffices ∃ i, lam v c (integralSublattice L (ξ i)) ≤ lam v c B + Fintype.card ι * c.fieldAnomaly a from this.imp fun i q => by linarith [(ord i).2 (by linarith), err i]
  by_contra! all
  have (S : Finset ι) : ∃ K, IsStable K ∧ (∀ i ∈ S, K ⊆ integralSublattice L (ξ i)) ∧ lam v c B + Fintype.card ι * c.fieldAnomaly a < lam v c K + S.card * c.fieldAnomaly a := by
    induction S using Finset.induction_on with
    | empty => exact ⟨L, l, by simp, by simp; linarith⟩
    | insert i S o ih =>
      obtain ⟨K, s, sub, lt⟩ := ih
      have t := l.isStable_integralSublattice (ξ i)
      refine ⟨K ∩ integralSublattice L (ξ i), ⟨s.1.inter t.1, fun q m => ⟨s.smul_mem q m.1, t.smul_mem q m.2⟩⟩,
        Finset.forall_mem_insert .. |>.2 ⟨inter_subset_right, fun j m => inter_subset_left.trans (sub j m)⟩, ?_⟩
      rw [Finset.card_insert_of_notMem o, Nat.cast_succ]
      obtain q | q := min_le_iff.1 (h.min_lam_le s.1 t.1 small (s.smul_subset small.le) (t.smul_subset small.le)) <;> linarith [all i, show 0 ≤ S.card * c.fieldAnomaly a by positivity]
  obtain ⟨K, s, sub, lt⟩ := this .univ
  rw [Finset.card_univ] at lt
  linarith [h.lam_mono s.1 b fun y m => (cut y).2 fun i => (sub i (Finset.mem_univ i) m).2]

end FormsAsCovers.Blur.Homog
