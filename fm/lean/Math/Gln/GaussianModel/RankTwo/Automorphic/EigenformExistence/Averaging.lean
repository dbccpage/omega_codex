import Gln.GaussianModel.RankTwo.Automorphic.Measure.Iwasawa

noncomputable section
namespace Automorphic.Existence
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement
open Matrix.GeneralLinearGroup (map)
open scoped BoundedContinuousFunction

theorem exists_equivariant {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (L H : Subgroup G) [IsClosed (L : Set G)] [CompactSpace H] {χ : G → Circle} (c : Continuous χ) (mul : ∀ k ∈ H, ∀ l ∈ H, χ (k * l) = χ k * χ l)
    (one : ∀ k ∈ H, k ∈ L → χ k = 1) : ∃ φ : G →ᵇ ℂ, φ 1 ≠ 0 ∧ (∀ l ∈ L, ∀ g, φ (l * g) = φ g) ∧ ∀ k ∈ H, ∀ g, χ k * φ (g * k) = φ g := by
  have c : Continuous fun k : H => (χ k : ℂ) := by fun_prop
  obtain ⟨u, a, b, l⟩ := exists_continuous_zero_one_of_isCompact ((isClosed_le (Complex.continuous_re.comp c) (continuous_const (y := 0))).isCompact.image
    (f := fun k : H => ((k.1⁻¹ : G) : G ⧸ L)) (QuotientGroup.continuous_mk.comp (by fun_prop))) (isClosed_singleton (x := ((1 : G) : G ⧸ L)))
    (Set.disjoint_singleton_right.2 fun ⟨k, l, e⟩ => by norm_num [one k k.2 (by simpa using QuotientGroup.eq.1 e)] at l)
  obtain ⟨Φ, d, e⟩ : ∃ Φ : G → ℝ, Continuous Φ ∧ ∀ g, Φ g = u (g⁻¹ : G) := ⟨_, u.2.comp (QuotientGroup.continuous_mk.comp continuous_inv), fun _ => rfl⟩
  let := borel H
  have : BorelSpace H := ⟨rfl⟩
  have t : Continuous fun p : G × H => χ p.2 * (Φ (p.1 * p.2) : ℂ) := c.snd'.mul (by fun_prop)
  refine ⟨.ofNormedAddCommGroup (fun g => ∫ k : H, χ k * (Φ (g * k) : ℂ) ∂.haar)
    (continuousOn_univ.1 (continuousOn_integral_of_compact_support isCompact_univ t.continuousOn (by simp))) _
    fun g => norm_integral_le_of_norm_le_const (C := 1) (.of_forall fun k => by simpa [e, abs_of_nonneg (l _).1] using (l _).2), ?_⟩
  simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  refine ⟨Complex.ne_zero_of_re_pos ?_, fun x m g => congrArg _ (funext fun k => ?_), fun x m g => ?_⟩
  · have t := t.comp (.prodMk_right 1)
    refine lt_of_lt_of_eq ?_ (integral_re (t.integrable_of_hasCompactSupport (.of_compactSpace _)))
    refine (RCLike.continuous_re.comp t).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (.of_compactSpace _) (fun k => ?_)
      (by simp [e, b rfl, one 1 H.one_mem L.one_mem])
    obtain p | p := le_total (χ k : ℂ).re 0
    · simp [e, a ⟨k, p, rfl⟩]
    · simpa [e] using mul_nonneg p (l _).1
  · rw [e, e, mul_assoc, mul_inv_rev x, QuotientGroup.mk_mul_of_mem _ (inv_mem m)]
  · rw [← integral_const_mul, eq_comm, ← integral_mul_left_eq_self _ ⟨x, m⟩]
    simp [mul x m, mul_assoc]

variable {F : Type} [Field F] [NumberField F]

theorem isCompact_congruence (𝔫 : Ideal (𝓞 F)) : IsCompact (congruence 𝔫 : Set (GA F)) := by
  refine isCompact_maxCompact.of_isClosed_subset ?_ fun k m => have m := mem_congruence.1 m
    mem_maxCompact.2 ⟨by rw [m.1]; simp, fun v => localLevel_mono (by simp [absAt_le_one]) (m.2 v)⟩
  have (v : Place F) : IsClosed {k : GA F | ∀ i j, ‖((map (ev v) k).1 - 1) i j‖ ≤ absAt v 𝔫} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le (((Units.continuous_val.matrix_map (continuous_ev v)).sub continuous_const).matrix_elem i j).norm continuous_const
  rw [show (congruence 𝔫 : Set (GA F)) = {k | _} from Set.ext fun _ => mem_congruence, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_eq (.units_map _ (continuous_id.matrix_map continuous_arch)) continuous_const).inter (isClosed_iInter fun v => (this v).inter (this v).inv)

theorem isClosed_field : IsClosed (Set.range (algebraMap F (Adele F))) := CompactlyGeneratedSpace.isClosed fun K c => by
  rw [← Set.image_preimage_eq_range_inter]; exact ((finite_of_isCompact c).image _).isClosed

variable (F) in
def rational : Subgroup (GA F) where
  carrier := {g | ∃ z γ, g = diagonalGL z z * rationalToAdelicGL2 γ}
  one_mem' := ⟨1, 1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨z, γ, rfl⟩ ⟨w, δ, rfl⟩
    exact ⟨z * w, γ * δ, by rw [Commute.mul_mul_mul_comm (diagonalGL_comm ..).symm, diagonalGL_mul, map_mul]⟩
  inv_mem' := by rintro _ ⟨z, γ, rfl⟩; exact ⟨z⁻¹, γ⁻¹, by rw [mul_inv_rev, diagonalGL_inv, diagonalGL_comm, map_inv]⟩

theorem entry_eq_zero {k : GA F} (m : k ∈ (rational F).topologicalClosure) (a : map arch k = 1) {i j} (n : i ≠ j) (v : Place F) : ev v (k.1 i j) = 0 := by
  obtain ⟨x, e⟩ : k.1 i j ^ 2 * k.det⁻¹.1 ∈ Set.range (algebraMap F _) := by
    refine closure_minimal ?_ (isClosed_field.preimage (((Units.continuous_val.matrix_elem i j).pow 2).mul
      (Units.continuous_coe_inv.comp Matrix.GeneralLinearGroup.continuous_det))) m
    rintro _ ⟨z, γ, rfl⟩
    refine ⟨γ.1 i j ^ 2 / γ.det, Units.eq_mul_inv_iff_mul_eq _ |>.2 ?_⟩
    rw [map_mul, det_diagonalGL, Matrix.GeneralLinearGroup.map_det, Units.val_mul, mul_left_comm, Units.coe_map, MonoidHom.coe_coe, ← map_mul,
      div_mul_cancel₀ _ γ.det.ne_zero]
    fin_cases i <;> simp [Matrix.vecMul, dotProduct] <;> ring
  have z : arch (k.1 i j) = 0 := congr(($a).1 i j).trans (Matrix.one_apply_ne n)
  obtain rfl : x = 0 := by simpa [z] using congrArg arch e
  rw [map_zero, eq_comm, Units.mul_left_eq_zero] at e
  simpa using congrArg (ev v) e

end Automorphic.Existence
