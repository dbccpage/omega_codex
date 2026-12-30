import Gln.GaussianModel.AllRanks.MirrorAutomorphism.SecondPointGeneric
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Volume.HodgeClassBig
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.DeterminantBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.GenericChain

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Join
open Grand GaussianFoundations Maass Chain 𝔸 FormsAsCovers.Blur.Hodge Filter Topology
open FormsAsCovers.Blur.True (thetas)
variable {n : ℕ} {φ : Grand.Test (Fin n) ℝ}

theorem exists_above (B : ℕ → ℝ) (B0 : ∀ k, 0 ≤ B k) : ∃ θ : Grand.Test (Fin n) ℝ, Blur.Hodge.IsTheta θ ∧
    ∀ x y, finite x ∈ lattice (Fin n) 1 → 0 ≤ y → (∀ k, (1 + ‖real x‖) ^ k * y ≤ B k) → y ≤ θ x := by
  have pos (j k : ℕ) : 0 ≤ B k / (j + 1) ^ k := div_nonneg (B0 k) (by positivity)
  let c (j : ℕ) := ⨅ k, B k / (j + 1) ^ k
  have c₀ (j) : 0 ≤ c j := le_ciInf (pos j)
  let f (j : ℕ) := c j • widen (j + 1) (bell n)
  have θ (j) : Blur.Hodge.IsTheta (f j) := (isTheta_bell.widen (by positivity)).smul (c₀ j)
  obtain ⟨φ, sum⟩ := Test.exists_sums (φ := f) one_ne_zero (fun j => (Test.level_smul_dvd ..).trans ((level_widen_dvd ..).trans (by simp))) fun k => by
    refine (((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)).mul_left (B (k + 2) * (bell n).seminorm k)).of_nonneg_of_le
      (fun _ => Test.seminorm_nonneg ..) fun j => ?_
    have one : (1 : ℝ) ≤ j + 1 := by simp
    rw [Test.seminorm_smul, Real.norm_of_nonneg (c₀ j)]
    refine (mul_le_mul (ciInf_le ⟨0, Set.forall_mem_range.2 (pos j)⟩ (k + 2)) (seminorm_widen_le (by positivity) _ k) (Test.seminorm_nonneg ..) (pos ..)).trans_eq ?_
    rw [max_eq_right one, max_eq_left (inv_le_one_of_one_le₀ one)]; push_cast; field_simp; ring
  have theta : Blur.Hodge.IsTheta φ := by
    refine ⟨fun x => (sum.hasSum _).unique (by simpa only [(θ _).even] using sum.hasSum x), fun x => (sum.hasSum x).nonneg fun j => (θ j).nonneg x, fun ξ => ?_⟩
    obtain ⟨l, C, -, le⟩ := Test.gauge_mirror_le (ι := Fin n) 0
    exact (sum.apply (T := AddMonoidHom.mk' (Test.mirror · ξ) (by simp))
      (.of_gauge (fun φ => ((Test.norm_le_seminorm _ 0 ξ).trans (Test.seminorm_le_gauge ..)).trans (le φ)) one_ne_zero)).nonneg fun j => (θ j).mirror_nonneg ξ
  refine ⟨_, theta.smul (Real.exp_nonneg Real.pi), fun x y int z le => ?_⟩
  have a : y ≤ c ⌊‖real x‖⌋₊ := le_ciInf fun k => by rw [le_div_iff₀' (by positivity), add_comm]; grw [Nat.floor_le (norm_nonneg _)]; exact le k
  have b := le_widen_bell (x := x) (R := ⌊‖real x‖⌋₊ + 1) (by positivity) ⟨(Nat.lt_floor_add_one _).le, int⟩
  have := (mul_le_mul a b (Real.exp_nonneg _) (c₀ _)).trans (le_hasSum (sum.hasSum x) ⌊‖real x‖⌋₊ fun j _ => (θ j).nonneg x)
  rwa [Real.exp_neg, mul_inv_le_iff₀' (Real.exp_pos _)] at this

theorem exists_change_le (φ : Grand.Test (Fin n) ℝ) : ∃ θ, Blur.Hodge.IsTheta θ ∧ ∀ k : ℝ, ∀ᶠ g : GL (Fin n) 𝔸 in 𝓝 1, ∀ x, |k * (g • φ - φ) x| ≤ θ x := by
  obtain ⟨K, c, m⟩ := exists_compact_mem_nhds (1 : GL (Fin n) 𝔸)
  obtain ⟨N, N0, level, le⟩ := φ.steady_act c
  simp only [eventually_principal] at level le
  choose B le using le
  have one := mem_of_mem_nhds m
  have B0 (k) := (Test.seminorm_nonneg ..).trans (le k 1 one)
  have z : (N : ℚ) ≠ 0 := mod_cast N0
  obtain ⟨θ, theta, above⟩ := exists_above (n := n) (fun k => N ^ k * √(2 * B (k * 2))) fun _ => by positivity
  have t : Blur.Hodge.IsTheta (shrink N θ) := scalarGL_smul z θ ▸ theta.act _
  refine ⟨_, t, fun k => ?_⟩
  filter_upwards [m, ((Total.tendsto_gauge_act φ 0).sqrt.const_mul |k|).eventually_le_const (u := 1) (by simp)] with g m small x
  obtain e | e := eq_or_ne ((g • φ - φ) x) 0
  · rw [e]; simpa using t.nonneg x
  have root := above ((N : ℚ) • x) √|(g • φ - φ) x| ?_ (Real.sqrt_nonneg _) fun j => ?_
  · rw [shrink_apply z, abs_mul, ← Real.mul_self_sqrt (abs_nonneg ((g • φ - φ) x)), ← mul_assoc]
    have : |(g • φ - φ) x| ≤ (g • φ - φ).gauge 0 := ((g • φ - φ).norm_le_seminorm 0 x).trans (Test.seminorm_le_gauge ..)
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (le_trans (by gcongr) small)).trans root
  · rw [show finite ((N : ℚ) • x) = (N : ℚ) • finite x from rfl, smul_mem_lattice_iff z]
    simpa using ((Test.hasLevel_iff ..).2 ⟨N0, Test.level_sub_dvd (level g m) (by simpa using level 1 one)⟩).support e
  have bound : (1 + ‖real x‖) ^ (j * 2) * |(g • φ - φ) x| ≤ 2 * B (j * 2) := by
    grw [Test.sub_apply, abs_sub, mul_add, two_mul]
    exact add_le_add (((g • φ).le_seminorm _ x).trans (le _ g m)) ((φ.le_seminorm _ x).trans (by simpa using le (j * 2) 1 one))
  grw [← bound, Real.sqrt_mul (by positivity), pow_mul, Real.sqrt_sq (by positivity), ← mul_assoc, ← mul_pow]
  gcongr
  rw [show real ((N : ℚ) • x) = (N : ℚ) • real x from rfl, Nat.cast_smul_eq_nsmul]
  linarith [norm_nsmul_le (n := N) (a := real x), show (1 : ℝ) ≤ N from mod_cast Nat.pos_of_ne_zero N0]

def AbsorbsTranslations (θ φ : Grand.Test (Fin n) ℝ) : Prop := ∀ k : ℝ, ∀ᶠ g : GL (Fin n) 𝔸 in 𝓝 1, absDet g = 1 → θ + k • (g • φ - φ) ∈ thetas n

theorem AbsorbsTranslations.mem {θ} (h : AbsorbsTranslations θ φ) : θ ∈ thetas n := by simpa using (h 0).self_of_nhds

theorem exists_sways [HasField n] [NeZero n] (mem : φ ∈ thetas n) : ∃ θ, AbsorbsTranslations θ φ := by
  obtain ⟨⟨α, ta, first⟩, β, tb, second⟩ := And.intro (exists_change_le φ) (exists_change_le (Test.mirror φ))
  have t := ta.add tb.mirror
  obtain ⟨θ, theta, self, one, M, M0, big⟩ := Blur.Volume.exists_absorb (fun _ : Unit => -(α + Test.mirror β)) fun _ x => congrArg Neg.neg (t.even x)
  refine ⟨θ, fun k => ?_⟩
  filter_upwards [first (M * k), ((Mirror.continuous_dual (n := n)).tendsto' 1 1 (Units.ext (by simp [dualGL]))).eventually (second (M * k))] with g first second det
  have moved := Polytopes.smul_mem_thetas det mem
  have rest : Blur.Hodge.IsTheta (α + Test.mirror β + (M * k) • (g • φ - φ)) := by
    refine ⟨fun x => congrArg₂ (· + ·) (t.even x) (congrArg (M * k * ·) (congrArg₂ (· - ·) (moved.1.even x) (mem.1.even x))), fun x => ?_, fun x => ?_⟩
    · change 0 ≤ α x + Test.mirror β x + M * k * (g • φ - φ) x
      linarith [neg_le_of_abs_le (first x), tb.mirror_nonneg x]
    rw [map_add, map_add, map_smul, map_sub, Test.mirror_act, det, one_smul, tb.mirror_mirror]
    change 0 ≤ Test.mirror α x + β x + M * k * (dualGL g • Test.mirror φ - Test.mirror φ) x
    linarith [neg_le_of_abs_le (second x), ta.mirror_nonneg x]
  have value {a b c : Grand.Test (Fin n) ℝ} (x : a 0 = 1) (y : b 0 = 1) (z : c 0 = 1) : (a + k • (b - c)) 0 = 1 := show a 0 + k * (b 0 - c 0) = 1 by simp [x, y, z]
  refine ⟨by convert (big ()).add (rest.smul (inv_nonneg.2 M.cast_nonneg)) using 1; generalize g • φ = ψ; match_scalars <;> field_simp <;> ring, value one moved.2.1 mem.2.1, ?_⟩
  rw [← Test.mirror_apply_zero, map_add, map_smul, map_sub, self]
  exact value one ((Test.mirror_apply_zero _).trans moved.2.2) ((Test.mirror_apply_zero _).trans mem.2.2)

end FormsAsCovers.Summit.Robustness.Join
