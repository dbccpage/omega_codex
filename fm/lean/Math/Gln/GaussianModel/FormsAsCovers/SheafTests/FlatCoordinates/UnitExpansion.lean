import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.NearlyStandardLattices
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.GreenFunction

noncomputable section
namespace FormsAsCovers.Tests.Flat
open Grand Grand.𝔸 Grand.Entry Tube Real MeasureTheory WithLp Filter Topology
open scoped SchwartzMap Matrix
variable {n : ℕ} {g h : Label n} {v : Fin n → ℝ} {t : Fin n → ℤ} {c c' : Chain n} {w : ℝ}

def β (w : ℝ) (v : Fin n → ℝ) : ℝ := Entry.round _ w (toLp 2 v)

@[fun_prop] theorem continuous_β : Continuous (β (n := n) w) := by unfold β; fun_prop

theorem β_eq_zero (hw : 0 < w) (l : w ≤ ‖v‖) : β w v = 0 := (isBump_round hw).support (l.trans (norm_ofLp_le (toLp 2 v)))

def coef (w : ℝ) (g : Label n) (l : Fin n → ℤ) : ℝ := ∫ s, cos (2 * π * s ⬝ᵥ int l) * β w (comb g s)

def rest (w : ℝ) (T : (Fin n → ℝ) → ℝ) (g : Label n) (y : (Fin n → ℤ) → ℝ) (r : ℝ) (v : Fin n → ℝ) : ℝ :=
  T v - r + ∑' t, (r - y t) * β w (comb g (int t) - v)

structure Expands (w : ℝ) (T : (Fin n → ℝ) → ℝ) (g : Label n) (y b : (Fin n → ℤ) → ℝ) : Prop where
  pos : 0 < w
  narrow : w ≤ 8⁻¹
  near : n * dist g std ≤ 8⁻¹
  zero : y 0 = 0
  nonneg {t : Fin n → ℤ} : t ≠ 0 → ∀ l, 0 ≤ (b l - y t) * coef w g l
  summable (r) : Summable fun l => (b l - r) * coef w g l
  hasSum (r s) : HasSum (fun l => (b l - r) * coef w g l * (1 - cos (2 * π * s ⬝ᵥ int l))) (rest w T g y r (comb g s))

theorem mirror_bump {F : 𝓢(Euc (Fin n), ℝ)} (even : ∀ u, F (-u) = F u) (s : Fin n → ℝ) (l) :
    Test.mirror (bump F 1 (vec (toLp 2 s) 0)) (diag l) = cosine F ((-2 * π) • innerSL ℝ (ι l)) * cos (2 * π * s ⬝ᵥ int l) := by
  have a := Chain.mirror_translate_add (Test.cell F 0 (1 : ℕ)) (vec (toLp 2 s) 0) (diag l)
  have b : (psi (diag l ⬝ᵥ vec (toLp 2 s) 0) : ℂ).re = cos (2 * π * s ⬝ᵥ int l) := by
    rw [psi_dotProduct]
    simp only [finite_vec, dotProduct_zero, Prod.mk_zero_zero, AddChar.map_zero_eq_one, mul_one, fourierChar_apply, Complex.exp_ofReal_mul_I_re, real_diag]
    rfl
  rw [← bump, ← bump, Chain.mirror_of_neg (bump_neg even), b, ← bump_zero, mirror_cell even] at a
  rw [ite_eq_left (by simpa using finite_diag_mem l)] at a
  simp only [Nat.cast_one, inv_one, one_pow, real_diag] at a
  linarith

theorem expands_of (st : Stays c') (hw : 0 < w) (l : w ≤ 8⁻¹) (d : n * dist g std ≤ 8⁻¹) {κ r₀ : ℝ} (k : 0 ≤ κ)
    (e : ∀ φ : Test (Fin n) ℝ, ∫ x, φ x = 0 → c.G φ = κ * c'.G ((Chain.join (frame g) 1)⁻¹ • φ) - φ 0 * r₀) :
    ∃ R, Expands w (T c w) g (fun t => if t = 0 then 0 else R - κ * age c' t) fun l => R + κ * (duration c' + age c'.mirror l) := by
  let A := (LinearEquiv.ofInjectiveEndo _ (comb_injective d)).toContinuousLinearEquiv
  let A' : Euc (Fin n) ≃L[ℝ] Euc (Fin n) := (EuclideanSpace.equiv ..).trans (A.trans (EuclideanSpace.equiv ..).symm)
  obtain ⟨F, eF, B⟩ : ∃ F, (∀ u, F u = β w (comb g u.ofLp)) ∧ ∀ ξ, 0 ≤ cosine (⇑(F : 𝓢(Euc (Fin n), ℝ))) ξ :=
    ⟨subst A' (Entry.round _ w), fun _ => rfl, ((isBump_round hw).subst (w' := (‖A'.symm.toContinuousLinearMap‖ + 1) * w) A' fun u k => by
      have := A'.symm.toContinuousLinearMap.le_opNorm (A' u)
      rw [ContinuousLinearEquiv.coe_coe, A'.symm_apply_apply] at this
      nlinarith [norm_nonneg A'.symm.toContinuousLinearMap]).definite⟩
  have even (u) : F (-u) = F u := by simpa [eF, β] using (isBump_round hw).even _
  have co (l) : cosine F ((-2 * π) • innerSL ℝ (ι l)) = coef w g l := by
    rw [coef, ← (PiLp.volume_preserving_ofLp (Fin n)).integral_comp (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding, cosine]
    congr 1 with u
    simp [eF, EuclideanSpace.inner_eq_star_dotProduct, show (ι l).ofLp = int l from rfl]
  let φ (s : Fin n → ℝ) := bump F 1 (vec (toLp 2 s) 0)
  have lev s : (φ s).level ∣ 1 := level_bump_dvd (by simp) dvd_rfl
  have val s t : φ s (diag t) = β w (comb g (int t) - comb g s) := by
    rw [bump_of_mem (by simpa using finite_diag_mem t), eF, ← map_sub (comb g), real_diag]; rfl
  have mir s l : Test.mirror (φ s) (diag l) = _ := co l ▸ mirror_bump even s l
  have move s : (Chain.join (frame g) 1)⁻¹ • bump (Entry.round _ w) 1 (vec (toLp 2 (comb g s)) 0) = φ s := by
    ext x
    simp [φ, bump_apply, Chain.join, joinGL_mulVec, frame_mulVec d, eF, β]
  have eT s : T c w (comb g s) = κ * (c'.G (φ 0) - c'.G (φ s)) - (φ 0 0 - φ s 0) * r₀ := by
    rw [T, entry_one, e _ (integral_gap ..), ← move, ← move]
    simp [gap_eq, smul_sub, Window.point]
  have key r s : HasSum (fun l => (κ * start c' - r₀ + κ * (duration c' + age c'.mirror l) - r) * coef w g l * cos (2 * π * s ⬝ᵥ int l))
      (κ * c'.G (φ s) - φ s 0 * r₀ - κ * start c'.mirror * (∫ x, φ s x) -
        ∑' t, (r - if t = 0 then 0 else κ * start c' - r₀ - κ * age c' t) * φ s (diag t)) := by
    have lev' : (Test.mirror (φ s)).level ∣ 1 := (Test.level_mirror_dvd _).trans (lev s)
    have a := (((hasSum_diag (lev s)).mul_left (r - κ * start c' + r₀)).add ((st.summable_age (lev s)).hasSum.mul_left κ)).add
      (hasSum_ite_eq 0 ((κ * start c' - r₀) * φ s 0))
    rw [(a.congr_fun fun t => by split_ifs with z <;> simp [z, age] <;> ring).tsum_eq, st.G_eq (lev s), (hasSum_diag (lev s)).tsum_eq]
    convert ((hasSum_diag lev').mul_left (κ * start c' - r₀ + κ * duration c' - r)).add ((st.mirror.summable_age lev').hasSum.mul_left κ) using 1
    · ext l; rw [mir]; ring
    · rw [tsum_mirror]; ring
  refine ⟨κ * start c' - r₀, hw, l, d, by simp, fun {t} z l => mul_nonneg ?_ (co l ▸ B _), fun r => by simpa using (key r 0).summable, fun r s => ?_⟩
  · simp only [z, ite_false]
    nlinarith [st.duration_pos, st.age_nonneg t, st.mirror.age_nonneg l]
  have one : φ 0 0 = 1 := by simpa [β, (isBump_round hw).zero] using val 0 0
  convert (key r 0).sub (key r s) using 1
  · simp [mul_sub]
  rw [tsum_eq_single 0 fun t z => by rw [val, β_eq_zero hw (by simpa using by linarith [le_norm_comb d z]), mul_zero], rest, eT]
  simp only [map_zero, one, ite_true, show ∫ x, φ s x = ∫ x, φ 0 x from sub_eq_zero.1 ((integral_sub (φ s).integrable (φ 0).integrable).symm.trans (integral_bump_sub ..)), val]
  ring

theorem expands (st : Stays (seen c g)) (hw : 0 < w) (l : w ≤ 8⁻¹) (d : n * dist g std ≤ 8⁻¹) :
    ∃ R, Expands w (T c w) g (fun t => if t = 0 then 0 else R - age (seen c g) t) fun l => R + (duration (seen c g) + age (seen c g).mirror l) := by
  simpa only [one_mul] using expands_of (c := c) st hw l d zero_le_one fun φ z => by
    simpa only [z, zero_mul, sub_zero, one_mul, seen, smul_inv_smul] using (seen c g).smul_G (Chain.join (frame g) 1) φ

def dual (g : Label n) : Label n := Matrix.of.symm (Matrix.of g)ᵀ⁻¹

def covol (g : Label n) : ℝ := |(Matrix.of g).det|

theorem of_std : Matrix.of (std (n := n)) = 1 := by ext; simp [std, Matrix.one_eq_pi_single]

theorem tendsto_dual : Tendsto (dual (n := n)) (𝓝 std) (𝓝 std) := by
  have := (continuousAt_matrix_inv (Matrix.of (std (n := n)))ᵀ (by simp [of_std, continuousAt_inv₀])).tendsto.comp
    (continuous_id.matrix_transpose.tendsto _)
  rwa [show (Matrix.of std)ᵀ⁻¹ = Matrix.of (std (n := n)) by simp [of_std]] at this

theorem expands_mirror (st : Stays (seen c g)) (hw : 0 < w) (l : w ≤ 8⁻¹) (d : n * dist g std ≤ 8⁻¹) (d' : n * dist (dual g) std ≤ 8⁻¹) :
    ∃ R b, Expands w (T c.mirror w) (dual g) (fun t => if t = 0 then 0 else R - (covol g)⁻¹ * age (seen c g).mirror t) b := by
  refine (expands_of (c := c.mirror) (r₀ := (seen c g).G ((Chain.join (frame g) 1)⁻¹ • Test.mirror (Chain.origin n))) st.mirror hw l d'
    (inv_nonneg.2 (abs_nonneg (Matrix.of g).det)) fun φ z => ?_).imp fun _ h => ⟨_, h⟩
  have a : Chain.join (frame (dual g)) 1 = dualGL (Chain.join (frame g) 1) := by
    ext1
    simp only [val_dualGL, Chain.join, joinGL_inv, map_one, inv_one]
    ext i j : 1
    refine Prod.ext ?_ (show (1 : Matrix _ _ 𝔸f) i j = (1 : Matrix _ _ 𝔸f) j i by simp only [Matrix.one_apply, eq_comm])
    change (frame (dual g)).1 i j = (frame g)⁻¹.1 j i
    rw [val_frame d', Matrix.coe_units_inv, val_frame d]; rfl
  have b : absDet (Chain.join (frame g) 1) = |(Matrix.of g).det| := by
    rw [Chain.join, map_one, absDet_joinGL _ (one_mem _), val_frame d, Matrix.det_transpose]
  have e := (seen c g).smul_G (Chain.join (frame g) 1) (Test.mirror φ)
  rw [show _ • seen c g = c from smul_inv_smul ..] at e
  simp [Chain.mirror_G, e, a, ← b, Test.mirror_act, z, (absDet_pos _).ne']

namespace Expands
variable {T : (Fin n → ℝ) → ℝ} {y b : (Fin n → ℤ) → ℝ} (E : Expands w T g y b)
include E

theorem rest_near (r) (d : dist v (comb g (int t)) ≤ 3 / 4) : rest w T g y r v = T v - r + (r - y t) * β w (comb g (int t) - v) := by
  rw [rest, tsum_eq_single t fun k z => ?_]
  have := le_norm_comb E.near (sub_ne_zero.2 z)
  rw [map_sub, map_sub, ← dist_eq_norm] at this
  rw [β_eq_zero E.pos (by rw [← dist_eq_norm]; linarith [E.narrow, dist_triangle (comb g (int k)) v (comb g (int t))]), mul_zero]

theorem rest_int (r t) : rest w T g y r (comb g (int t)) = 0 := (E.hasSum r _).unique <| hasSum_zero.congr_fun fun l => by
  rw [show int t ⬝ᵥ int l = (t ⬝ᵥ l : ℤ) by simp [dotProduct, int_apply], mul_comm (2 * π), cos_int_mul_two_pi]; simp

theorem eq (t) : T (comb g (int t)) = y t := by simpa [E.rest_int, sub_eq_zero] using (E.rest_near (t := t) (y t) (dist_self _ |>.trans_le (by norm_num))).symm

theorem rest_short (r) (l : ‖v‖ ≤ 9 / 8) : rest w T g y r v = T v - r + ∑ t ∈ Finset.Icc (-1) 1, (r - y t) * β w (comb g (int t) - v) := by
  rw [rest, tsum_eq_sum fun t z => ?_]
  rw [β_eq_zero E.pos (not_lt.1 fun k => z ?_), mul_zero]
  have a i : |(t i : ℝ)| < 2 := (norm_le_pi_norm (int t) i).trans_lt (by linarith [norm_comb E.near (int t), norm_le_insert' (comb g (int t)) v, E.narrow])
  have b i : |t i| ≤ 1 := Int.le_of_lt_add_one (mod_cast a i)
  exact Finset.mem_Icc.2 (forall_and.1 fun i => abs_le.1 (b i))

theorem series (z : t ≠ 0) (h) : IsSeries (2 * n * dist h g) (fun l => (b l - y t) * coef w g l) fun s => rest w T g y (y t) (comb h s) := by
  choose k e using fun i => LinearMap.surjective_of_injective (comb_injective E.near) (h i)
  refine ⟨E.nonneg z, E.summable _, fun l i => k i ⬝ᵥ int l, fun l => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_, fun s => ?_⟩
  · have a := (norm_comb E.near (k i - Pi.single i 1)).1
    rw [map_sub, e, comb_single, ← dist_eq_norm (h i)] at a
    have a : ‖k i - Pi.single i 1‖ ≤ 2 * dist h g := by linarith [dist_le_pi_dist h g i, dist_nonneg (x := h) (y := g)]
    rw [Pi.sub_apply, ← single_one_dotProduct i (int l), ← sub_dotProduct]
    exact (norm_sum_le_of_le _ fun j _ => norm_mul_le_of_le ((norm_le_pi_norm _ j).trans a) (norm_le_pi_norm (int l) j)).trans (by simp; linarith)
  · simpa only [comb_apply (g := k), comb_apply (g := h), map_sum, map_smul, e, sum_dotProduct, smul_dotProduct] using! E.hasSum (y t) (comb k s)

end Expands
end FormsAsCovers.Tests.Flat
