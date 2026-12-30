import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.NormalisedTraces
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem

set_option maxHeartbeats 200000

noncomputable section

open PadicHodge

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.AxTateTraces

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def kerChi : Subgroup (Γ p) where
  carrier := {g | chi g = 1}
  one_mem' := chi_one
  mul_mem' {a b} ha hb := by
    change chi (a * b) = 1
    rw [chi_mul, show chi a = 1 from ha, show chi b = 1 from hb, one_mul]
  inv_mem' {a} ha := by
    have := chi_mul a⁻¹ a
    rw [inv_mul_cancel, chi_one, show chi a = 1 from ha, mul_one] at this
    exact this.symm

theorem one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem antitone_filtration : Antitone (CyclotomicLevelSubgroup₂ p) := fun m n h g hg =>
  le_trans (show ‖chi g - 1‖ ≤ _ from hg) (zpow_le_zpow_right₀ one_lt.le (by omega))

theorem exists_level (b : Qp p) (hb : ∀ g ∈ kerChi p, g b = b) : ∃ m, ∀ g ∈ CyclotomicLevelSubgroup₂ p m, g b = b := by
  have mono : Monotone fun m => IntermediateField.fixedField (CyclotomicLevelSubgroup₂ p m) := fun m n h x hx =>
    (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => (IntermediateField.mem_fixedField_iff _ _).1 hx g (antitone_filtration h hg)
  have hK : b ∈ ⨆ m, IntermediateField.fixedField (CyclotomicLevelSubgroup₂ p m) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⨆ m, IntermediateField.fixedField (CyclotomicLevelSubgroup₂ p m)),
      IntermediateField.mem_fixedField_iff]
    refine fun g hg => hb g ?_
    have h : ∀ m : ℕ, ‖chi g - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) := fun m => by
      obtain ⟨ζ, hζ⟩ := exists_prim (p := p) m
      refine (fix_iff hζ g).1 ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg ζ ?_)
      exact le_iSup (fun m => IntermediateField.fixedField (CyclotomicLevelSubgroup₂ p m)) m
        ((IntermediateField.mem_fixedField_iff _ _).2 fun h hh => (fix_iff hζ h).2 hh)
    change chi g = 1
    by_contra hne
    obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p (norm_pos_iff.2 (sub_ne_zero.2 hne))
    exact (h m).not_gt hm
  rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed mono.directed_le, Set.mem_iUnion] at hK
  obtain ⟨m, hm⟩ := hK
  exact ⟨m, (IntermediateField.mem_fixedField_iff _ _).1 hm⟩

theorem lin_pow (γ : Γ p) (k : ℕ) (y : Qp p) : ((γ.toLinearMap : Module.End ℚ_[p] (Qp p)) ^ k) y = (γ ^ k) y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem tate_alg {γ : Γ p} (hγ : ‖chi γ - 1‖ < ‖(p : ℤ_[p])‖) (ψ : Matrix ι ι ℤ_[p]) (hψ : ∀ a b, ‖(ψ - 1) a b‖ ≤ (p : ℝ)⁻¹ ^ 2)
    {δ : ℝ} (δ0 : 0 ≤ δ) (x : ι → Qp p) (h₁ : ∀ a, ∀ g ∈ kerChi p, g (x a) = x a) (h₂ : ∀ a, ‖γ (x a) - mat ψ x a‖ ≤ δ) (a : ι) :
    ‖mat ψ x a - x a‖ ≤ p * δ := by
  choose k hk using fun a => exists_level (x a) (h₁ a)
  obtain ⟨m, hm⟩ := Finite.bddAbove_range k
  have xF : ∀ a, ∀ g ∈ CyclotomicLevelSubgroup₂ p (m + 1), g (x a) = x a := fun a g hg => hk a g (antitone_filtration ((hm ⟨a, rfl⟩).trans m.le_succ) hg)
  have hl : ∀ l, ‖chi (γ ^ p ^ l) - 1‖ < ‖(p : ℤ_[p])‖ := fun l => by
    rw [chi_pow, norm_pow_p_pow hγ]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one _))) hγ
  choose T T₁ T₂ using fun l => avg_bound (hl l) m
  let F : Submodule ℚ_[p] (Qp p) :=
    { carrier := {y | ∀ g ∈ CyclotomicLevelSubgroup₂ p (m + 1), g y = y}
      add_mem' := fun hy hz g hg => by rw [map_add, hy g hg, hz g hg]
      zero_mem' := fun g _ => map_zero g
      smul_mem' := fun c y hy g hg => (g.toLinearMap.map_smul c y).trans (congrArg (c • ·) (hy g hg)) }
  refine tuple γ.toLinearMap ψ F T (fun y => (norm_gal γ y).le) hψ (fun y hy g hg => ?_)
    (fun l y h => T₁ l y (by rwa [lin_pow] at h)) (fun l y hy => by rw [lin_pow]; exact T₂ l y hy) δ0 m x xF (fun a => ?_) h₂ a
  · have : γ⁻¹ * g * γ ∈ CyclotomicLevelSubgroup₂ p (m + 1) := by
      change ‖chi _ - 1‖ ≤ _
      rw [chi_mul, chi_mul, mul_right_comm, ← chi_mul, inv_mul_cancel, chi_one, one_mul]
      exact hg
    have := congrArg γ (hy _ this)
    rwa [← AlgEquiv.mul_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul] at this
  · rw [lin_pow]
    refine xF a _ ?_
    change ‖chi _ - 1‖ ≤ _
    rw [chi_pow, norm_pow_p_pow hγ, ← PadicInt.norm_p_pow, norm_pow, pow_succ]
    exact mul_le_mul_of_nonneg_left hγ.le (by positivity)

omit [DecidableEq ι] in
theorem coe_mat (ψ : Matrix ι ι ℤ_[p]) (x : ι → Qp p) (a : ι) :
    algebraMap (Qp p) ℂ_[p] (mat ψ x a) = mat ψ (fun b => algebraMap (Qp p) ℂ_[p] (x b)) a := by
  change algebraMap (Qp p) ℂ_[p] (∑ b, _) = ∑ b, _
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]

theorem tate_norm {γ : Γ p} (hγ : ‖chi γ - 1‖ < ‖(p : ℤ_[p])‖) (ψ : Matrix ι ι ℤ_[p]) (hψ : ∀ a b, ‖(ψ - 1) a b‖ ≤ (p : ℝ)⁻¹ ^ 2)
    {δ : ℝ} (δ0 : 0 < δ) (x : ι → ℂ_[p]) (h₁ : ∀ a g, chi g = 1 → ‖σC g (x a) - x a‖ ≤ δ)
    (h₂ : ∀ a, ‖σC γ (x a) - mat ψ x a‖ ≤ δ) (a : ι) : ‖mat ψ x a - x a‖ ≤ (p : ℝ) ^ (p + 1) * δ := by
  choose b b₁ b₂ using fun a => axC (kerChi p) (x a) δ δ0 (h₁ a)
  have p1 := one_lt (p := p)
  have r0 : 0 ≤ (p : ℝ) ^ p * δ := by positivity
  have r1 : δ ≤ (p : ℝ) ^ p * δ := le_mul_of_one_le_left δ0.le (one_le_pow₀ p1.le)
  have r2 : (p : ℝ) ^ p * δ ≤ p * ((p : ℝ) ^ p * δ) := le_mul_of_one_le_left r0 p1.le
  have nj : ∀ y : Qp p, ‖algebraMap (Qp p) ℂ_[p] y‖ = ‖y‖ := PadicComplex.norm_extends p
  obtain ⟨c, hc⟩ : ∃ c : ι → ℂ_[p], c = fun a => algebraMap (Qp p) ℂ_[p] (b a) := ⟨_, rfl⟩
  have c₁ : ∀ a, algebraMap (Qp p) ℂ_[p] (b a) = c a := fun a => by rw [hc]
  have c₂ : ∀ a, ‖x a - c a‖ ≤ (p : ℝ) ^ p * δ := fun a => by rw [← c₁]; exact b₂ a
  have c₃ : ∀ a, ‖mat ψ x a - mat ψ c a‖ ≤ (p : ℝ) ^ p * δ := fun a => by
    have := mat_le ψ zero_le_one r0 (fun _ _ => PadicInt.norm_le_one _) (x - c) c₂ a
    rwa [map_sub, one_mul] at this
  have h := tate_alg hγ ψ hψ r0 b b₁ (fun a => by
    have e : algebraMap (Qp p) ℂ_[p] (γ (b a)) = σC γ (c a) := by rw [← c₁]; exact (σC_coe γ (b a)).symm
    rw [← nj, map_sub, coe_mat, ← hc, e,
      show σC γ (c a) - mat ψ c a = σC γ (x a) - mat ψ x a + (mat ψ x a - mat ψ c a) - σC γ (x a - c a) by rw [map_sub]; ring]
    exact sub_le (add_le ((h₂ a).trans r1) (c₃ a)) (by rw [norm_σC]; exact c₂ a)) a
  rw [← nj, map_sub, coe_mat, ← hc, c₁] at h
  rw [pow_succ', mul_assoc, show mat ψ x a - x a = mat ψ c a - c a + (mat ψ x a - mat ψ c a) - (x a - c a) by ring]
  exact sub_le (add_le h ((c₃ a).trans r2)) ((c₂ a).trans r2)

theorem ax_norm {δ : ℝ} (δ0 : 0 < δ) (x : ℂ_[p]) (h : ∀ g, ‖σC g x - x‖ ≤ δ) :
    ∃ q : ℚ_[p], ‖x - algebraMap ℚ_[p] ℂ_[p] q‖ ≤ (p : ℝ) ^ p * δ := by
  obtain ⟨b, b₁, b₂⟩ := axC ⊤ x δ δ0 fun g _ => h g
  obtain ⟨q, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p]) b).2 fun g => b₁ g trivial
  exact ⟨q, b₂⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.AxTateTraces
