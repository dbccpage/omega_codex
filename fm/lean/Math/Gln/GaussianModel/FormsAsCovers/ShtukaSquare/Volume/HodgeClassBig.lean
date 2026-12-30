import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Unit
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.Defs

noncomputable section
namespace FormsAsCovers.Blur.Volume
open Grand GaussianFoundations Maass Chain 𝔸 Hodge MeasureTheory Finset Grand.Lower Grand.Toric

variable {n : ℕ}

theorem exists_integral_majorant (ψ : Test (Fin n) ℝ) (int : ∀ x, ψ x ≠ 0 → finite x ∈ lattice (Fin n) 1) : ∃ φ, IsTheta φ ∧ ∀ x, |ψ x| ≤ φ x := by
  have pos (j k : ℕ) : 0 ≤ ψ.seminorm k / (j + 1) ^ k := div_nonneg (ψ.seminorm_nonneg k) (by positivity)
  let c (j : ℕ) := ⨅ k, ψ.seminorm k / (j + 1) ^ k
  have c₀ (j) : 0 ≤ c j := le_ciInf (pos j)
  let f (j : ℕ) := c j • widen (j + 1) (bell n)
  have θ (j) : IsTheta (f j) := (isTheta_bell.widen (by positivity)).smul (c₀ j)
  obtain ⟨φ, sum⟩ := Test.exists_sums (φ := f) one_ne_zero (fun j => (Test.level_smul_dvd ..).trans ((level_widen_dvd ..).trans (by simp))) fun k => by
    refine (((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)).mul_left (ψ.seminorm (k + 2) * (bell n).seminorm k)).of_nonneg_of_le
      (fun _ => Test.seminorm_nonneg ..) fun j => ?_
    have one : (1 : ℝ) ≤ j + 1 := by simp
    rw [Test.seminorm_smul, Real.norm_of_nonneg (c₀ j)]
    refine (mul_le_mul (ciInf_le ⟨0, Set.forall_mem_range.2 (pos j)⟩ (k + 2)) (seminorm_widen_le (by positivity) _ k) (Test.seminorm_nonneg ..) (pos ..)).trans_eq ?_
    rw [max_eq_right one, max_eq_left (inv_le_one_of_one_le₀ one)]; push_cast; field_simp; ring
  have theta : IsTheta φ := by
    refine ⟨fun x => (sum.hasSum _).unique (by simpa only [(θ _).even] using sum.hasSum x), fun x => (sum.hasSum x).nonneg fun j => (θ j).nonneg x, fun ξ => ?_⟩
    obtain ⟨l, C, -, le⟩ := Test.gauge_mirror_le (ι := Fin n) 0
    exact (sum.apply (T := AddMonoidHom.mk' (Test.mirror · ξ) (by simp))
      (.of_gauge (fun φ => ((Test.norm_le_seminorm _ 0 ξ).trans (Test.seminorm_le_gauge ..)).trans (le φ)) one_ne_zero)).nonneg fun j => (θ j).mirror_nonneg ξ
  refine ⟨_, theta.smul (Real.exp_nonneg Real.pi), fun x => ?_⟩
  obtain z | z := eq_or_ne (ψ x) 0
  · simpa [z] using (theta.smul (Real.exp_nonneg Real.pi)).nonneg x
  have a : |ψ x| ≤ c ⌊‖real x‖⌋₊ := le_ciInf fun k => by
    rw [le_div_iff₀' (by positivity), add_comm]; grw [Nat.floor_le (norm_nonneg _)]; exact ψ.le_seminorm k x
  have b := le_widen_bell (x := x) (R := ⌊‖real x‖⌋₊ + 1) (by positivity) ⟨(Nat.lt_floor_add_one _).le, int x z⟩
  have := (mul_le_mul a b (Real.exp_nonneg _) (c₀ _)).trans (le_hasSum (sum.hasSum x) ⌊‖real x‖⌋₊ fun j _ => (θ j).nonneg x)
  rwa [Real.exp_neg, mul_inv_le_iff₀' (Real.exp_pos _)] at this

theorem exists_majorant (ψ : Test (Fin n) ℝ) : ∃ φ, IsTheta φ ∧ ∀ x, |ψ x| ≤ φ x := by
  have z : (ψ.level : ℚ) ≠ 0 := by simp
  obtain ⟨φ, θ, l⟩ := exists_integral_majorant (shrink (ψ.level : ℚ)⁻¹ ψ) fun x h => by
    have := ψ.hasLevel.support (shrink_apply (inv_ne_zero z) ψ x ▸ h)
    rw [show finite ((ψ.level : ℚ)⁻¹ • x) = (ψ.level : ℚ)⁻¹ • finite x from rfl, smul_mem_lattice_iff (inv_ne_zero z)] at this
    simpa using this
  exact ⟨shrink ψ.level φ, scalarGL_smul z φ ▸ θ.act _, fun x => by
    simpa only [shrink_apply z, shrink_apply (inv_ne_zero z), inv_smul_smul₀ z] using l ((ψ.level : ℚ) • x)⟩

theorem exists_absorb {ι : Type} [Fintype ι] (ψ : ι → Test (Fin n) ℝ) (even : ∀ i x, ψ i (-x) = ψ i x) :
    ∃ φ₀, IsTheta φ₀ ∧ Test.mirror φ₀ = φ₀ ∧ φ₀ 0 = 1 ∧ ∃ M : ℕ, M ≠ 0 ∧ ∀ i, IsTheta (φ₀ + (M : ℝ)⁻¹ • ψ i) := by
  choose f θ le using exists_majorant (n := n)
  obtain ⟨φ, t, big⟩ : ∃ φ, IsTheta φ ∧ ∀ i x, |ψ i x| + |Test.mirror (ψ i) x| ≤ φ x :=
    ⟨∑ i, (f (ψ i) + f (Test.mirror (ψ i))), sum_induction _ _ (fun _ _ => .add) (by simpa using isTheta_bell.smul (n := n) le_rfl) fun _ _ => (θ _).add (θ _), fun i x => by
      rw [Test.sum_apply]
      exact (add_le_add (le ..) (le ..)).trans (single_le_sum (fun i _ => ((θ (ψ i)).add (θ (Test.mirror (ψ i)))).nonneg x) (mem_univ i))⟩
  obtain ⟨M, lt⟩ := exists_nat_gt ((φ + Test.mirror φ) 0)
  have p := ((t.add t.mirror).nonneg 0).trans_lt lt
  have rest := (isTheta_bell (n := n)).smul (sub_nonneg.2 lt.le)
  set χ := φ + Test.mirror φ + (M - (φ + Test.mirror φ) 0) • bell n with e
  have u : IsTheta χ := (t.add t.mirror).add rest
  have self : Test.mirror χ = χ := by simp [e, t.mirror_mirror, add_comm]
  have ge (x) : φ x ≤ χ x := le_add_of_le_of_nonneg (le_add_of_nonneg_right (t.mirror_nonneg x)) (rest.nonneg x)
  refine ⟨(M : ℝ)⁻¹ • χ, u.smul (by simp), by rw [map_smul, self], by rw [Test.smul_apply]; simp [e, p.ne'], M, mod_cast p.ne', fun i => ?_⟩
  rw [← smul_add]
  refine .smul ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ (by simp) <;> simp only [map_add Test.mirror χ, self, Test.add_apply χ, u.even, even] <;>
    have := (big i x).trans (ge x) <;> clear * - this <;> grind

variable {L : Lin} [World L] [Arith L] [HasField n] [NeZero n]

theorem exists_big (𝓖 : Setting L n) : ∃ φ₀, IsTheta φ₀ ∧ φ₀ 0 = 1 ∧ ∫ x, φ₀ x = 1 ∧ ∃ (Φ : Finset (Exponent n)) (h : 0 ∈ Φ),
    (∀ ψ ∈ Φ, IsTheta (φ₀ + ψ.val)) ∧ 0 < Grand.Volume.vol 𝓖.numbers fun G => Φ.sup' ⟨0, h⟩ G := by
  classical
  have even (j x) : (𝓖.edge j).val (-x) = (𝓖.edge j).val x := by rw [← 𝓖.even j, Exponent.val_exponentFieldMirror, Test.realPartFourierTransform_neg]
  obtain ⟨φ₀, θ, self, one, M, z, abs⟩ := exists_absorb (fun s => ∑ j ∈ s, (𝓖.edge j).val) (by simp [even])
  let e (j) := (M : ℝ)⁻¹ • 𝓖.edge j
  refine ⟨φ₀, θ, one, by rw [← Test.mirror_apply_zero, self, one], univ.image fun s => ∑ j ∈ s, e j, mem_image.2 ⟨∅, by simp⟩,
    forall_mem_image.2 fun s _ => by simpa [e, smul_sum] using abs s, ?_⟩
  have scale : cube 𝓖.edge = M • cube e := by
    have (j : Fin _) : 𝓖.edge j = M • e j := by simp [e, ← Nat.cast_smul_eq_nsmul ℝ, z]
    ext G; simp [cube, seg, this, mul_sum, mul_max_of_nonneg]
  have := 𝓖.vol_cube
  rw [scale, vol_nsmul _ (isPolytope_cube e)] at this
  refine (pos_of_mul_pos_right (one_pos.trans_eq this.symm) (by simp)).trans_eq (congrArg _ (funext fun G => le_antisymm ?_ (sup'_le _ _ (forall_mem_image.2 fun s _ => ?_))))
  · refine le_sup'_of_le G (mem_image_of_mem (fun s => ∑ j ∈ s, e j) (mem_univ (univ.filter fun j => 0 ≤ G (e j)))) ?_
    rw [map_sum, sum_filter]; simp [cube, seg, max_def']
  · rw [map_sum, cube, Finset.sum_apply]
    exact (sum_le_sum fun j _ => lin_le_seg (e j) G).trans (sum_le_univ_sum_of_nonneg fun j => seg_nonneg _ G)

end FormsAsCovers.Blur.Volume
