import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.LevelLattices
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.PlaceFamilies
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.ChangeOfBasis
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.Defs

noncomputable section
namespace FormsAsCovers.Tests.Global
open Grand Grand.𝔸 Grand.Limit FormsAsCovers.Tube
variable {n N : ℕ}

abbrev Frame (n : ℕ) := GL (Fin n) ℝ × GL (Fin n) Zhat

def adelic : Frame n →* GL (Fin n) 𝔸 := .mk' (fun x => Chain.join x.1 x.2) fun _ _ => by simp [Chain.join, joinGL_mul]

def look (c : Chain n) (x : Frame n) : Chain n := (adelic x)⁻¹ • c

variable {c : Chain n} {x y : Frame n}

theorem look_look : look (look c x) y = look c (x * y) := by simp only [look, map_mul, mul_inv_rev, mul_smul]
theorem seen_eq (g) : Flat.seen c g = look c (Flat.frame g, 1) := rfl
theorem adelic_apply (i j) : (adelic x).1 i j = (x.1.1 i j, (x.2.1 i j).1) := rfl
theorem look_eq (x y : Frame n) : look c y = (Chain.join (x⁻¹ * y).1 (x⁻¹ * y).2)⁻¹ • look c x := by
  conv_lhs => rw [← mul_inv_cancel_left x y, ← look_look]
  rfl

theorem change_basis {γ} (s : Stays (look c x)) (e : y.1 = x.1 * intCastGL ℝ γ) : Stays (look c y) ∧ duration (look c y) = duration (look c x) ∧
    (∀ v, age (look c y) v = age (look c x) (γ.1.mulVec v)) ∧ ∀ v, age (look c y).mirror v = age (look c x).mirror (Matrix.vecMul v γ⁻¹.1) := by
  rw [look_eq x y]
  exact (s.change (γ := γ) (congrArg Units.val (inv_mul_eq_iff_eq_mul.2 e)) _).imp_right And.right

section
variable [NeZero N]

variable (N) in
def residue : Zhat →+* ZMod N := (Window.mk 1 N N (one_mul N) (NeZero.ne N)).residue

variable (N) in
def mark : Frame n →* Marked n N := (MonoidHom.id _).prodMap (Matrix.GeneralLinearGroup.map (residue N))

variable (N) in
def span (x : Frame n) : Lattices n N := mark N x

theorem span_eq : span N x = span N y ↔ ∃ γ, y.1 = x.1 * intCastGL ℝ γ ∧ ∀ i j, ((x⁻¹ * y).2.1 i j).1 - γ.1 i j ∈ multiples N := by
  refine lattice_eq.trans (exists_congr fun γ => and_congr_right' ?_)
  rw [← inv_mul_eq_iff_eq_mul, ← Prod.snd_inv, ← Prod.snd_mul, ← map_inv, ← map_mul, Units.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j => .trans ?_ ((Window.mk 1 N N (one_mul N) (NeZero.ne N)).residue_eq_zero (y := (x⁻¹ * y).2.1 i j - γ.1 i j))
  rw [map_sub, map_intCast, sub_eq_zero]; rfl

theorem same_tube (e : span N x = span N y) (s : Stays (look c x)) (a : Accurate (look c x) N) :
    Stays (look c y) ∧ Accurate (look c y) N ∧ duration (look c y) = duration (look c x) := by
  obtain ⟨γ, e, k⟩ := span_eq.1 e
  exact ⟨(change_basis s e).1, look_eq x y ▸ s.accurate_change a (congrArg Units.val (inv_mul_eq_iff_eq_mul.2 e)) k, (change_basis s e).2.1⟩

theorem abs_det_intCastGL (γ : GL (Fin n) ℤ) : |(intCastGL ℝ γ).1.det| = 1 := by
  rw [show (intCastGL ℝ γ).1.det = γ.1.det from (Int.cast_det γ.1).symm]
  exact_mod_cast Int.isUnit_iff_abs_eq.1 (Matrix.isUnits_det_units γ)

def spot : Lattices n N → ℝ := Quotient.lift (fun x => -Real.log |x.1.1.det|) fun x y h => by
  obtain ⟨γ, e, -⟩ := lattice_eq.1 (Quotient.sound h)
  simp only [e, Units.val_mul, Matrix.det_mul, abs_mul, abs_det_intCastGL, mul_one]

theorem spot_span : spot (span N x) = -Real.log |x.1.1.det| := rfl

theorem spot_mul : spot (span N (x * y)) = spot (span N x) + spot (span N y) := by
  simp [spot_span, Real.log_mul, Matrix.GeneralLinearGroup.det_ne_zero, add_comm]

theorem span_unique (s : Stays (look c x)) (s' : Stays (look c y)) (a : Accurate (look c x) N) (a' : Accurate (look c y) N)
    (l : (look c x).zp N < duration (look c x)) (d : |spot (span N x) - spot (span N y)| < Real.log 2) : span N x = span N y := by
  rw [look_eq x y] at s' a'
  rw [← mul_inv_cancel_left x y, spot_mul, sub_add_cancel_left, spot_span, neg_neg, abs_lt, ← Real.log_inv] at d
  have p := abs_pos.2 (x⁻¹ * y).1.det_ne_zero
  obtain ⟨γ, e⟩ := s.exists_change s' (one_div (2 : ℝ) ▸ (Real.log_lt_log_iff (by simp) p).1 d.1) ((Real.log_lt_log_iff p two_pos).1 d.2)
  exact span_eq.2 ⟨γ, inv_mul_eq_iff_eq_mul.1 (Units.ext e), s.congruent s' a a' (NeZero.ne N) l e⟩

end

variable [NeZero n] {P G : Type} [Divisors P] [Nonempty G]

theorem gauge_adelic (φ : Test (Fin n) ℝ) (k) : (adelic x • φ).gauge k ≤ ((n * n * size x.1) ^ 2) ^ k * φ.gauge k := by
  have e (x : Frame n) (i j) : ((adelic x).1 i j).2 ∈ multiples ((1 : ℕ) : ℚ)⁻¹ ∧ |((adelic x).1 i j).1| ≤ size x.1 :=
    ⟨by simp [adelic_apply], (entry_le x.1.1 i j).trans (le_max_left ..)⟩
  have d := Test.LevelSeminormBound.of_entries (P := (adelic x)⁻¹.1) (Q := (adelic x).1) (by simp) one_ne_zero
    (by simpa only [map_inv, show size x⁻¹.1 = size x.1 from max_comm ..] using e x⁻¹) (e x)
  have o : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have l : 1 ≤ n * n * size x.1 := one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_size _)
  simpa [l, sq] using d.gauge_le (Test.act_apply _ φ) k

theorem exists_isUnits {c : P → Chain n} (U : Flat.IsUnits c) (h : G → Frame n) : ∃ m : ℕ,
    letI := copies P (fun g => size (h g).1 ^ m) fun _ => pow_pos (size_pos _) _
    Flat.IsUnits fun q : G × P => look (c q.2) (h q.1) := by
  obtain ⟨⟨k, C, b⟩, I, _, int⟩ := And.intro U.bound (Test.norm_integral_le (ι := Fin n) (E := ℝ))
  refine ⟨2 * k, ?_⟩
  let _ := copies P (fun g => size (h g).1 ^ (2 * k)) fun _ => pow_pos (size_pos _) _
  have le (φ : Test (Fin n) ℝ) (q : G × P) : |(look (c q.2) (h q.1)).G φ| ≤
      |C| * (n * n) ^ (2 * k) * (1 + (Chain.origin n).gauge k + I * (Test.mirror (Chain.origin n)).gauge k) * φ.gauge (k + (n + 1)) *
        (size (h q.1).1 ^ (2 * k) * majorant q.2) := by
    have := majorant_pos q.2; have := size_pos (h q.1).1; have := φ.gauge_nonneg (k + (n + 1))
    have a (ψ : Test (Fin n) ℝ) : |(c q.2).G (adelic (h q.1) • ψ)| ≤ |C| * (((n * n * size (h q.1).1) ^ 2) ^ k * ψ.gauge k) * majorant q.2 := by
      have := (adelic (h q.1) • ψ).gauge_nonneg k
      grw [b, ← gauge_adelic, ← le_abs_self C]
    have i : |∫ x, φ x| ≤ I * φ.gauge (k + (n + 1)) := (int φ).trans (by gcongr; exact φ.gauge_mono (by simp))
    have z : |φ 0| ≤ φ.gauge (k + (n + 1)) := φ.norm_le_gauge _ 0
    rw [look, Chain.smul_G, inv_inv]
    grw [abs_sub, abs_sub, abs_mul, abs_mul, i, z, a, a, a, φ.gauge_mono (k.le_add_right (n + 1))]
    exact le_of_eq (by rw [← pow_mul, mul_pow]; ring)
  refine ⟨fun φ => ⟨⟨_, le φ⟩, (Submodule.mem_iInf _).2 fun g => ?_⟩, _, _, le⟩
  rw [Submodule.mem_comap]
  convert sub_mem (sub_mem (U.unit (adelic (h g) • φ)) (Submodule.smul_mem _ (φ 0) (U.unit (adelic (h g) • Chain.origin n))))
    (Submodule.smul_mem _ (∫ x, φ x) (U.unit (adelic (h g) • Test.mirror (Chain.origin n)))) using 1
  ext p; simp [look, Chain.smul_G]

end FormsAsCovers.Tests.Global
