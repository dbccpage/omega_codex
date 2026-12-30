import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Volume.IntersectionNumbers
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Volume.BoundingPolytope
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.CubeEdges
import Gln.GaussianModel.AllRanks.VarietyProperties.Lattices

noncomputable section
namespace FormsAsCovers.Blur.Volume
open Grand GaussianFoundations Maass Chain 𝔸 Hodge MeasureTheory Filter Topology Grand.Lower Grand.Toric FormsAsCovers.Graph
open Grand.Chow (of)
open Grand.Volume (vol)

variable {L : Lin} [World L] [Arith L] {n p q : ℕ} [HasField n] [NeZero n] (𝓖 : Setting L n) {c : Chain n} {φ₀ : Test (Fin n) ℝ}

omit [NeZero n] in
theorem sees_of_positive {Y : Numbers (Exponent n) (2 * frank n)} {s} (pos : Export.IsPositive Y s) : Sees Y (Chain.val '' {c | c.IsFixed}) := fun D zero x => by
  by_cases t : IsToric D; swap; simp [Chow.of_eq_zero_of_not_isToric t]
  induction x using Chow.induction with
  | add _ _ a b => simp [mul_add, a, b]
  | prod r k P p =>
    rw [mul_smul_comm, map_smul]; refine smul_eq_zero_of_right _ ?_
    by_cases e : k + 1 = 2 * frank n; swap
    · simpa [Fin.prod_univ_succ] using Y.graded (Fin.cons D P) e
    obtain ⟨K, one, le⟩ := ((eventually_ge_atTop (1 : ℝ)).and (eventually_all.2 fun j => Export.eventually_abs_toric_le_mul_maj (p j).toric s)).exists
    obtain ⟨C, pos⟩ := pos K one
    have {D} (t : IsToric D) (zero : ∀ c : Chain n, c.IsFixed → D c.val = 0) : 0 ≤ Y.num (of D * ∏ j, of (P j)) := by
      simpa using pos k (by omega) 0 le_rfl D P t p fun c f o => ⟨by simp [zero c f], fun j => le j c o⟩
    replace zero := Set.forall_mem_image.1 zero
    exact le_antisymm (by simpa using this t.neg fun c f => neg_eq_zero.2 (zero f)) (this t zero)

theorem Sees.of_neg {E : Type} [AddCommGroup E] {d V} {Y : Numbers E d} (h : Sees (Y.comap (-.id E)) V) : Sees Y ((-·) '' V) := fun D zero x => by
  by_cases t : IsToric D; swap; simp [Chow.of_eq_zero_of_not_isToric t]
  have := h (fun G => D (G.comp (-.id E))) (fun G m => by simpa using zero _ ⟨G, m, rfl⟩) (Chow.map (-.id E) x)
  rw [← Chow.map_of _ t, ← map_mul, Numbers.comap_num, ← AlgHom.comp_apply, ← Chow.map_comp] at this
  simpa using this

theorem sees : Sees 𝓖.numbers ((-Chain.val ·) '' {c | c.IsFixed}) := Set.image_image .. ▸ (sees_of_positive 𝓖.isPositive.exists.choose_spec).of_neg

variable (n) in
def fibre (p : ℕ) : Exponent n := if h : p = 0 then 0 else (Real.log 2 / Real.log p) • anomalyExponent (.mk0 p (Nat.cast_ne_zero.2 h))

theorem val_fibre (h : p.Prime) : c.val (fibre n p) = Real.log 2 / Real.log p * c.zp p - c.z * Real.log 2 := by
  have z : (p : ℚ) ≠ 0 := mod_cast h.ne_zero
  have := (Real.log_pos (Nat.one_lt_cast.2 h.one_lt)).ne'
  rw [fibre, dite_eq_right h.ne_zero, val_apply, Exponent.val_smul, map_smul, ← val_apply, val_anomalyExponent, fieldAnomaly, multGL_eq_scalarGL z (by simp),
    scalarGL_smul, ← anomaly, c.anomaly_nat h.ne_zero, smul_eq_mul]
  field_simp

theorem seg_fibre (h : p.Prime) : seg (fibre n p) (-c.val) = seg (anomalyExponent (JointVariety.two n)) (-c.val) := by
  have : seg (anomalyExponent (JointVariety.two n)) (-c.val) = c.z * Real.log 2 := by
    rw [Chain.z, div_mul_cancel₀ _ (by positivity)]; simp [seg, JointVariety.val_two, anomaly]
  rw [this, seg, AddMonoidHom.neg_apply, val_fibre h]
  have := c.z_nonneg; have := c.fibreWeight_nonneg p
  obtain z | z := mul_eq_zero.1 (c.z_mul_fibreWeight p) <;> simp [z] <;> positivity

theorem of_fibre_pos (h : p.Prime) (pos : 0 < c.val (fibre n p)) : c.leg = p ∧ 0 < c.zFin c.prime := by
  have : 0 < c.zp p := (c.fibreWeight_nonneg p).lt_of_ne' fun z => pos.not_ge (by have := c.z_nonneg; rw [val_fibre h]; simp [z]; positivity)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq c.leg_prime h).1 (not_not.1 (mt c.fibreWeight_eq_zero this.ne'))
  exact ⟨rfl, c.zFin_prime ▸ div_pos this (neg_pos.2 c.log_leg_neg)⟩

def genericVol (P : Val (Exponent n) → ℝ) : ℝ :=
  𝓖.numbers.num (of (seg (anomalyExponent (JointVariety.two n))) * (of (seg (anomalyExponent (JointVariety.two n)).exponentFieldMirror) * of P ^ (2 * frank n - 2))) / (2 * frank n - 2).factorial

variable {P Q : Val (Exponent n) → ℝ}

theorem tendsto_genericVol (a : IsPolytope P) :
    Tendsto (fun t : ℕ => vol 𝓖.numbers (P + t • cube ![anomalyExponent (JointVariety.two n), (anomalyExponent (JointVariety.two n)).exponentFieldMirror]) / t ^ 2) atTop (𝓝 (genericVol 𝓖 P)) :=
  tendsto_vol _ _ _ (by have := fieldRank_pos n; omega) a

theorem genericVol_mono (a : IsPolytope P) (b : IsPolytope Q) (le : ∀ᶠ c in remote n, P (-c.1.val) ≤ Q (-c.1.val)) : genericVol 𝓖 P ≤ genericVol 𝓖 Q := by
  obtain ⟨N, le⟩ := eventually_atTop.1 (eventually_comap.1 le)
  obtain ⟨p, big, u⟩ := Nat.exists_infinite_primes N
  obtain ⟨q, lt, v⟩ := Nat.exists_infinite_primes (p + 1)
  have move (x) : 𝓖.numbers.num (of (seg (-fibre n p)) * (of (seg (-(fibre n q).exponentFieldMirror)) * x)) =
      𝓖.numbers.num (of (seg (anomalyExponent (JointVariety.two n))) * (of (seg (anomalyExponent (JointVariety.two n)).exponentFieldMirror) * x)) := by
    rw [of_seg_neg, of_seg_neg, (sees 𝓖).congr (isToric_seg _) (isToric_seg _) (Set.forall_mem_image.2 fun c _ => seg_fibre u), mul_left_comm,
      (sees 𝓖).congr (isToric_seg _) (isToric_seg (anomalyExponent (JointVariety.two n)).exponentFieldMirror) (Set.forall_mem_image.2 fun c _ => ?_), mul_left_comm]
    simpa only [seg, AddMonoidHom.neg_apply, fieldMirror_val] using seg_fibre (c := c.fieldMirror) v
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← move, ← move]
  refine (sees 𝓖).mono _ _ a b (Set.forall_mem_image.2 fun c f x y => ?_)
  simp only [map_neg, AddMonoidHom.neg_apply, neg_neg, ← fieldMirror_val] at x y
  obtain ⟨rfl, first⟩ := of_fibre_pos u x
  have leg : c.mirror.leg = q := (of_fibre_pos v (by simpa only [val_fibre v, fieldMirror_z, fmirror_zp_eq_mirror_zp] using y)).1
  obtain ⟨rfl, second⟩ := of_fibre_pos v y
  refine le _ (le_min big (by dsimp only; omega)) ⟨c, f, (hasLeg_of_ne f (fun e => c.prime.isPrime.one_notMem ?_) first second).1.1⟩ rfl
  obtain ⟨s, t, one⟩ := ((Nat.coprime_primes u v).2 (by omega)).cast (R := NumberField.RingOfIntegers (Fld n))
  exact one ▸ add_mem (Ideal.mul_mem_left _ _ c.leg_mem_prime) (Ideal.mul_mem_left _ _ (e ▸ c.fieldMirror.leg_mem_prime))

theorem exists_genericVol_pos : ∃ Q, IsPolytope Q ∧ 0 ≤ Q ∧ 0 < genericVol 𝓖 Q := by
  obtain ⟨e, ⟨i, a⟩, ⟨j, b⟩, pos⟩ := JointVariety.exists_cube 𝓖
  have ne : i ≠ j := fun same => by
    obtain ⟨H, c, x, -⟩ := exists_small (matrices L) n
    obtain ⟨D, p, h⟩ := (JointVariety.size_two H).2.2 c x
    rw [← b, ← same, a] at h
    have := h 1 D p.le
    rw [one_smul] at this
    exact p.not_ge (by simpa using this.ge.trans (InvertibleMatrixClass.size_iff_tilt.1 (JointVariety.size_two H).1 D p.le))
  obtain ⟨Q, p, z, h⟩ := exists_pos 𝓖.numbers (m := 2 * frank n - 2) (by have := fieldRank_pos n; omega) ne pos
  exact ⟨Q, p, z, div_pos (by rwa [a, b] at h) (by positivity)⟩

theorem genericVol_le (two : 2 ≤ frank n) (zero : φ₀ 0 = 1) (mass : ∫ x, φ₀ x = 1) (b : IsPolytope Q) :
    ∃ C, ∀ (Φ : Finset (Exponent n)) (h : Φ.Nonempty), ↑Φ ⊆ hodge φ₀ → genericVol 𝓖 (Q + fun G : Val _ => Φ.sup' h G) ≤ C := by
  obtain ⟨H, a, le⟩ := exists_bound two zero mass
  exact ⟨_, fun Φ h sub => genericVol_mono 𝓖 (b.add ⟨Φ, h, rfl⟩) (b.add a) <| (Φ.eventually_all.2 fun ψ m => le ψ (sub m)).mono fun c l =>
    add_le_add le_rfl (Φ.sup'_le h _ l)⟩

theorem finite_volume (two : 2 ≤ frank n) (zero : φ₀ 0 = 1) (mass : ∫ x, φ₀ x = 1) : ∃ Q₀, IsPolytope Q₀ ∧ 0 ≤ Q₀ ∧ ∀ Q, IsPolytope Q → Q₀ ≤ Q →
    ∃ C, ∀ (Φ : Finset (Exponent n)) (h : Φ.Nonempty), ↑Φ ⊆ hodge φ₀ → ∀ᶠ t : ℕ in atTop,
      vol 𝓖.numbers (Q + t • cube ![anomalyExponent (JointVariety.two n), (anomalyExponent (JointVariety.two n)).exponentFieldMirror] + fun G : Val _ => Φ.sup' h G) ≤
        C * vol 𝓖.numbers (Q + t • cube ![anomalyExponent (JointVariety.two n), (anomalyExponent (JointVariety.two n)).exponentFieldMirror]) := by
  obtain ⟨Q₀, a, z, pos⟩ := exists_genericVol_pos 𝓖
  refine ⟨Q₀, a, z, fun Q b l => ?_⟩
  obtain ⟨C, le⟩ := genericVol_le 𝓖 two zero mass b
  obtain ⟨K, lt⟩ := exists_lt_nsmul (pos.trans_le (genericVol_mono 𝓖 a b (.of_forall fun _ => l _))) C
  refine ⟨K, fun Φ h sub => ?_⟩
  filter_upwards [(tendsto_genericVol 𝓖 (b.add ⟨Φ, h, rfl⟩)).eventually_lt ((tendsto_genericVol 𝓖 b).nsmul K) ((le Φ h sub).trans_lt lt), eventually_gt_atTop 0]
    with t lt pos
  rw [nsmul_eq_mul K, ← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity), add_right_comm] at lt
  exact lt.le

end FormsAsCovers.Blur.Volume
