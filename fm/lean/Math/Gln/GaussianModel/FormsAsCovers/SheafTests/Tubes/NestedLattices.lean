import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.ChangeOfBasis
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.FixedChain

noncomputable section
namespace FormsAsCovers.Tube
open Grand Grand.𝔸 Grand.Chain Set Filter Topology MeasureTheory
open Matrix hiding vec diag
open NumberField
variable {n : ℕ} {c : Chain n} {t α : ℝ} {x : Fin n → 𝔸} {g : GL (Fin n) ℝ} {u : GL (Fin n) Zhat} {A : Matrix (Fin n) (Fin n) ℤ} {h : GL (Fin n) 𝔸}

theorem mem_points_of_le (e : g.1 = A.map Int.cast) (l : points ((join g u)⁻¹ • c) t ≤ grid n) {v} (m : ι v ∈ points c (t + c.G (join g u • origin n))) :
    v ∈ range (A *ᵥ ·) := by
  have k : WithLp.toLp 2 (g.1 *ᵥ WithLp.toLp 2 (g⁻¹.1 *ᵥ ι v)) = ι v := by simp only [mulVec_mulVec, Units.mul_inv, one_mulVec]
  obtain ⟨w, o⟩ := l (mem_points_inv.2 (k ▸ m))
  exact ⟨w, ι_injective (by rw [← mulVec_ι e, o, k])⟩

theorem points_le_of_mem (e : g.1 = A.map Int.cast) (l : points c (t + c.G (join g u • origin n)) ≤ grid n)
    (k : ∀ v, ι v ∈ points c (t + c.G (join g u • origin n)) → v ∈ range (A *ᵥ ·)) : points ((join g u)⁻¹ • c) t ≤ grid n := fun y m => by
  rw [mem_points_inv] at m
  obtain ⟨v, o⟩ := l m
  obtain ⟨v, rfl⟩ := k v (o ▸ m)
  rw [← mulVec_ι e] at o
  exact ⟨v, WithLp.ofLp_injective 2 (mulVec_injective_of_isUnit g.isUnit (congrArg WithLp.ofLp o))⟩

namespace Stays
variable (s : Stays c)
include s

section
variable (e : g.1 = A.map Int.cast) (m : IsLeast ((fun v => age c (A *ᵥ v)) '' {0}ᶜ) α)
include e m

omit s m in
theorem _root_.FormsAsCovers.Tube.mulVec_ne_zero {v} (z : v ≠ 0) : A *ᵥ v ≠ 0 := fun o =>
  g.det_ne_zero (by rw [e, ← Int.cast_det, exists_mulVec_eq_zero_iff.1 ⟨v, z, o⟩, Int.cast_zero])

theorem grid_le_sub : grid n ≤ points ((join g u)⁻¹ • c) t ↔ start c - α - c.G (join g u • origin n) ≤ t := by
  have k {v} (z : v ≠ 0) := (mem_points_inv (c := c) (u := u) (t := t)).trans (mulVec_ι e v ▸ s.mem_points (mulVec_ne_zero e z))
  obtain ⟨w, z, o⟩ := m.1
  refine ⟨fun l => by linarith [(k z).1 (l (ι_mem w)), show age c _ = _ from o], fun l _ ⟨v, o⟩ => o ▸ ?_⟩
  obtain rfl | z := eq_or_ne v 0
  · simp
  · exact (k z).2 (by linarith [show α ≤ age c _ from m.2 ⟨v, z, rfl⟩])

theorem start_sub (s' : Stays ((join g u)⁻¹ • c)) : start ((join g u)⁻¹ • c) = start c - α - c.G (join g u • origin n) :=
  eq_of_forall_ge_iff fun _ => s'.grid_le_iff.symm.trans (s.grid_le_sub e m)

theorem sub_iff : Stays ((join g u)⁻¹ • c) ↔ ∀ v ∉ range (A *ᵥ ·), age c v < α := by
  have k {v} (o : v ∉ range (A *ᵥ ·)) : ι v ∈ points c (start c - α) ↔ α ≤ age c v := by
    rw [s.mem_points fun z => o ⟨0, by simp [z]⟩, sub_le_sub_iff_left]
  have lt : start c - α < stop c := let ⟨_, _, o⟩ := m.1; (sub_le_self _ (o ▸ s.age_nonneg _)).trans_lt s.start_lt
  refine ⟨fun s' v o => lt_of_not_ge fun l => o (mem_points_of_le e s'.start_mem.2.le (by rwa [s.start_sub e m s', sub_add_cancel, k o])), fun l => ?_⟩
  refine ⟨by simp [s.sharp], _, ?_, ((s.grid_le_sub e m).2 le_rfl).antisymm' (points_le_of_mem e (by simpa using s.points_le lt) fun v p => ?_)⟩
  · rw [join_inv, mem_times_smul, ← join_inv, inv_inv, sub_add_cancel]; exact s.mem_times lt
  · exact by_contra fun o => (l v o).not_ge ((k o).1 (by simpa using p))

theorem age_sub (s' : Stays ((join g u)⁻¹ • c)) {v} (z : v ≠ 0) : age ((join g u)⁻¹ • c) v = age c (A *ᵥ v) - α := by
  have k (t) := (mem_points_inv (c := c) (u := u) (t := t)).trans (mulVec_ι e v ▸ s.mem_points (mulVec_ne_zero e z))
  simp only [s'.mem_points z] at k
  linarith [eq_of_forall_ge_iff fun t => (k t).trans sub_le_iff_le_add.symm, s.start_sub e m s']

theorem isGreatest_sub (s' : Stays ((join g u)⁻¹ • c)) (p : ∃ v, v ∉ range (A *ᵥ ·)) :
    IsGreatest (age c '' (range (A *ᵥ ·))ᶜ) (α - duration ((join g u)⁻¹ • c)) := by
  have f := s.start_sub e m s'
  have z {v} (o : v ∉ range (A *ᵥ ·)) : v ≠ 0 := fun z => o ⟨0, by simp [z]⟩
  unfold duration
  have up {v} (o : v ∉ range (A *ᵥ ·)) := le_of_not_gt fun l =>
    o (mem_points_of_le (t := start c - age c v - c.G (join g u • origin n)) e (s'.points_le l) ((s.mem_points (z o)).2 (by simp)))
  obtain ⟨v, p⟩ := p
  have lt : stop ((join g u)⁻¹ • c) + c.G (join g u • origin n) < stop c := by linarith [up p, s.age_nonneg v, s.start_lt]
  refine ⟨by_contra fun no => (s'.lt_stop ?_ (points_le_of_mem e (s.points_le lt) fun v k => ?_)).false, forall_mem_image.2 fun v o => by linarith [up o]⟩
  · simpa only [← join_inv] using (c.mem_times_smul 1 g⁻¹ u⁻¹).2 (by simpa only [← join_inv, inv_inv] using s.mem_times lt)
  · exact by_contra fun o => no ⟨v, o, by linarith [up o, (s.mem_points (z o)).1 k]⟩

end

theorem exists_sub (s' : Stays ((join g u)⁻¹ • c)) (l : 1 ≤ |g.1.det|) : ∃ A : Matrix (Fin n) (Fin n) ℤ, g.1 = A.map Int.cast := by
  obtain i | i := le_total (start ((join g u)⁻¹ • c) + c.G (join g u • origin n)) (start c)
  · exact (exists_intMatrix fun v => s.start_mem.2.le (points_mono c i (mem_points_inv.1 (s'.start_mem.2.ge (ι_mem v))))).imp fun _ => And.left
  obtain ⟨-, -, k⟩ := exists_intMatrix (g := g⁻¹) fun v => s'.start_mem.2.le <| mem_points_inv.2 <| by
    simpa only [mulVec_mulVec, Units.mul_inv, one_mulVec] using s.grid_le_iff.2 i (ι_mem v)
  obtain ⟨γ, e⟩ := s.exists_change s' (by linarith) (((one_le_inv_iff₀.1 (by simpa using k)).2).trans_lt one_lt_two)
  exact ⟨_, e⟩

end Stays

variable [HasField n] {a : 𝓞 (Fld n)} {b : (Fld n)ˣ} {e : (Fin (frank n) → 𝓞 (Fld n)) ≃+ (Fin n → ℤ)} {M : Matrix (Fin (frank n)) (Fin (frank n)) (𝓞 (Fld n))}

theorem exists_pow_mem (f : c.IsFixed) (s : c.z = 0) (o : b.1 = a) (p : 0 < c.fieldAnomaly b) (T : t ∈ c.times 1) (t') :
    ∃ j : ℕ, ∀ x ∈ c.group 1 t, (multGL n (b ^ j)).1 *ᵥ x ∈ c.group 1 t' := by
  have i : IsIntegral ℤ b.1 := o ▸ a.2
  have lt {t} (T : t ∈ c.times 1) : c.shift 1 b t < t := (Period.shift_le 1 f s T i).lt_of_ne fun e => p.ne <|
    tendsto_nhds_unique_of_eventuallyEq ((c.tendsto_upto_atBot (φ := (multGL n b)⁻¹ • origin n - origin n) (by simp)).comp (c.tendsto_radius 1))
      tendsto_const_nhds <| (c.eventually_mem_times 1).mono fun r R => by
        rw [Function.comp, map_sub]
        simp only [← c.before_eq_upto 1 R, f.before_shift 1 b R, Period.shift_eq_self 1 f s T i e R, origin_zero]; ring
  suffices ∃ j : ℕ, c.shift 1 (b ^ j) t ≤ t' from this.imp fun j l x m => c.group_mono 1 l ((f.mem_group_shift 1 _ T).2 m)
  by_contra! k
  have le := ciInf_le ⟨t', forall_mem_range.2 fun j => (k j).le⟩
  have R := c.isLowerSet_times 1 (le 0) (f.shift_mem 1 _ T)
  have R' := f.shift_mem 1 b⁻¹ R
  have e := f.shift_inv 1 b⁻¹ R
  rw [inv_inv] at e
  obtain ⟨j, l⟩ := exists_lt_of_ciInf_lt (e.symm.trans_lt (lt R'))
  have := f.strictMonoOn_shift 1 b (f.shift_mem 1 _ T) R' l
  rw [e, ← f.shift_mul 1 _ _ T, ← pow_succ'] at this
  exact this.not_ge (le _)

theorem det_toInt : (toInt e M).det = Algebra.norm ℤ M.det := by
  rw [← LinearMap.det_toLin' M, ← LinearMap.det_restrictScalars, ← LinearMap.det_conj _ e.toIntLinearEquiv]
  exact LinearMap.det_toMatrix' _

theorem Acts.exists_older (k : Acts c e) (s : Stays c) (α) : ∃ L : Submodule (𝓞 (Fld n)) _, ∀ v, v ∈ L ↔ v = 0 ∨ α ≤ age c (e v) := by
  obtain l | l := le_total α 0
  · exact ⟨⊤, fun v => by simp [l.trans (s.age_nonneg _)]⟩
  refine ⟨k.vectors (s.mem_times ((sub_le_self _ l).trans_lt s.start_lt)), fun v => ?_⟩
  obtain rfl | z := eq_or_ne v 0
  · simp
  · exact (s.mem_points (by simpa)).trans (by rw [sub_le_sub_iff_left, or_iff_right z])

theorem Acts.isLeast (k : Acts c e) (s : Stays c) (o : g.1 = (toInt e M).map Int.cast) (m : IsLeast (range fun j => age c (e (M *ᵥ Pi.single j 1))) α) :
    IsLeast ((fun v => age c (toInt e M *ᵥ v)) '' {0}ᶜ) α := by
  obtain ⟨j, p⟩ := m.1
  obtain ⟨L, l⟩ := k.exists_older s α
  refine ⟨⟨e (Pi.single j 1), by simp, by simpa only [toInt_mulVec]⟩, forall_mem_image.2 (e.surjective.forall.2 fun v z => ?_)⟩
  replace z := mulVec_ne_zero o z
  rw [toInt_mulVec] at z ⊢
  refine ((l _).1 ?_).resolve_left (by simpa using z)
  rw [pi_eq_sum_univ' v, mulVec_sum]
  exact sum_mem fun j _ => by rw [mulVec_smul]; exact L.smul_mem _ ((l _).2 (.inr (m.2 ⟨j, rfl⟩)))

variable [IsPrincipalIdealRing (𝓞 (Fld n))]

theorem exists_toInt (m : reframe (join g u) ∈ linearGL n) (o : g.1 = A.map Int.cast) : ∃ M, toInt (coords n).vec M = A := by
  have k (a : 𝓞 (Fld n)) : A * toInt (coords n).vec (a • 1) = toInt (coords n).vec (a • 1) * A := by
    obtain rfl | z := eq_or_ne a 0
    · simp
    obtain ⟨b, e⟩ : IsUnit (a : Fld n) := by simpa
    have p : join g u * reframe.symm (multGL n b) = reframe.symm (multGL n b) * join g u :=
      reframe.injective (by rw [reframe.map_mul, reframe.map_mul, reframe.apply_symm_apply, mem_linearGL.1 m])
    have q : (realGL (reframe.symm (multGL n b))).1 = (toInt (coords n).vec (a • 1)).map Int.cast := congrArg (·.map Prod.fst) (isInt_mult e)
    replace p := congrArg (fun g => (realGL g).1) p
    simp only [map_mul realGL, Units.val_mul, q, Chain.join, realGL_joinGL, o] at p
    exact map_injective (Int.cast_injective (α := ℝ)) ((map_mul (Int.castRingHom ℝ).mapMatrix ..).trans (p.trans (map_mul (Int.castRingHom ℝ).mapMatrix ..).symm))
  let f : Module.End (𝓞 (Fld n)) (Fin (frank n) → 𝓞 (Fld n)) := ⟨⟨fun v => (coords n).vec.symm (A *ᵥ (coords n).vec v), by simp [mulVec_add]⟩, fun a v => by
    simp only [AddEquiv.symm_apply_eq, RingHom.id_apply, ← scalar_mulVec, AddEquiv.apply_symm_apply, mulVec_mulVec, k]⟩
  exact ⟨LinearMap.toMatrix' f, mulVec_injective (funext ((coords n).vec.surjective.forall.2 fun v => by simp [f]))⟩

theorem Stays.exists_index (s : Stays (view c h)) (f : c.IsFixed) (m : h ∈ linearGL n) (m' : reframe (join g u) ∈ linearGL n)
    (s' : Stays ((join g u)⁻¹ • view c h)) (l : 1 ≤ |g.1.det|) (o : b.1 = a) (p : Prime a) (pos : 0 < c.fieldAnomaly b) :
    ∃ M, ∃ j : ℕ, g.1 = (toInt (coords n).vec M).map Int.cast ∧ Associated M.det (a ^ j) ∧ |g.1.det| = |(Algebra.norm ℤ a : ℝ)| ^ j := by
  obtain ⟨A, e⟩ := s.exists_sub s' l
  obtain ⟨M, rfl⟩ := exists_toInt m' e
  obtain ⟨r, R, t⟩ := exists_time _ s.start_mem.1
  obtain ⟨r', R', t'⟩ := exists_time _ (s.mem_times ((s.start_le_of_int s' e).trans_lt s.start_lt))
  obtain ⟨j, k⟩ := exists_pow_mem f s.sharp_view.1 o pos ((atomic_smul.1 R).time_mem 1) (c.time 1 r')
  rw [(atomic_smul.1 R).group_time 1, (atomic_smul.1 R').group_time 1] at k
  have i := isInt_mult (b := b ^ j) (a := a ^ j) (by simp [o])
  have (v : Fin (frank n) → 𝓞 (Fld n)) : ∃ w, M *ᵥ w = a ^ j • v := by
    obtain ⟨x, mx, rx, w⟩ := s.start_mem.2.ge (ι_mem ((coords n).vec v))
    rw [← t, R.group_time 1] at mx
    obtain ⟨w, o⟩ := (coords n).vec.surjective.exists.1 <| mem_points_of_le e s'.start_mem.2.le ⟨_, by
      rw [← t', R'.group_time 1, ← conj_mult m, view, mem_stab_inv, Units.val_mul (_ * multGL n (b ^ j)), Units.val_mul _ (multGL n (b ^ j)),
        ← mulVec_mulVec, ← mulVec_mulVec, mulVec_inv]
      exact k _ (mem_stab_inv.1 mx), i.real.2 rx, i.mem w⟩
    exact ⟨w, (coords n).vec.injective (by rwa [← toInt_mulVec, ← scalar_mulVec])⟩
  choose W hW using fun l => this (Pi.single l 1)
  have : M * (of W)ᵀ = a ^ j • 1 := Matrix.ext fun i l => (congrFun (hW l) i).trans (by simp [Pi.single_apply, one_apply])
  obtain ⟨j, -, u, d⟩ := (dvd_prime_pow p (j * frank n)).1 ⟨(of W)ᵀ.det, by rw [← det_mul M, this]; simp [pow_mul]⟩
  refine ⟨M, j, e, ⟨u, d⟩, ?_⟩
  rw [e, ← Int.cast_det, det_toInt]
  norm_cast
  rw [← abs_pow, ← map_pow, ← d, map_mul, abs_mul, Int.isUnit_iff_abs_eq.1 (u.isUnit.map _), mul_one]

end FormsAsCovers.Tube
