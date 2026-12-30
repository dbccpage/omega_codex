import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.LongQuotient

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module Cores

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  {ℓ : ℕ → ℝ}

theorem core_rationalGL_mul (γ : GL (Fin n) ℚ) (g : G k n) : core ℓ (rationalGL₂ k γ * g) = (core ℓ g).comap γ.1.vecMulLinear := by
  ext x
  rw [Submodule.mem_comap, mem_core, mem_core,
    (Submodule.comap_surjective_of_injective (f := γ.1.vecMulLinear) (rowEquiv γ).injective).forall]
  simp only [closed_rationalGL_mul, Submodule.mem_comap]

theorem core_mul_maximalCompact (g : G k n) {κ : G k n} (hκ : κ ∈ Kmax k n) : core ℓ (g * κ) = core ℓ g := by
  have this (ρ S x) : Near ρ S (g * κ) x ↔ Near ρ S g x :=
    ⟨fun h => by simpa using near_mul_maximalCompact (inv_mem hκ) h, near_mul_maximalCompact hκ⟩
  simp only [core, this]

theorem measurableSet_core (_hℓ : Monotone ℓ) (S : Submodule ℚ (Fin n → ℚ)) : MeasurableSet {g : G k n | core ℓ g = S} := by
  have : Countable (Submodule ℚ (Fin n → ℚ)) :=
    Function.Surjective.countable (f := fun s : Finset (Fin n → ℚ) => Submodule.span ℚ ↑s) IsNoetherian.noetherian
  simp only [SetLike.ext_iff, mem_core]
  exact measurableSet_setOfPred.2 (.forall fun x => .iff (.forall fun S =>
    .imp (.forall fun y => .imp (measurable_near _ S y) measurable_const) measurable_const) measurable_const)

theorem measurableSet_long (ρ : ℝ) : MeasurableSet (long k n ρ) :=
  measurableSet_setOfPred.2 (.forall fun _ =>
    .imp (measurableSet_setOfPred.1 ((isClosed_within ρ).preimage (Cores.continuous_vec _)).measurableSet) measurable_const)

theorem core_eq_bot (hℓ : Monotone ℓ) {g : G k n} : core ℓ g = ⊥ ↔ g ∈ long k n (ℓ 0) := by
  have : Closed ℓ g ⊥ ↔ g ∈ long k n (ℓ 0) := by
    have : adelic g ⊥ = ⊥ := by simp [adelic]
    simp [Cores.Closed, near_iff, this, long, ratVec_apply]
  rw [← this]
  exact ⟨fun h => h ▸ closed_core hℓ g, fun h => le_bot_iff.1 h.core_le⟩

theorem core_block (hℓ : Monotone ℓ) (e : r + s = n) (h : G k r) (X) (g : G k s) :
    core ℓ (block e h X g) = firstSpan n r ↔ core ℓ h = ⊤ ∧ g ∈ long k s (ℓ r) := by
  rw [← closed_firstSpan e h X]
  have c := closed_core hℓ (block e h X g)
  refine ⟨fun E => ?_, fun ⟨top, H⟩ => le_antisymm H.core_le ?_⟩
  · rw [E] at c
    have := ((closed_pad e h X g hℓ c _).2 (closed_core hℓ h)).core_le
    rw [E, firstSpan_eq e, Submodule.map_le_map_iff_of_injective (pad_injective e)] at this
    exact ⟨top_le_iff.1 this, c⟩
  · have E := Submodule.map_comap_eq_self (f := pad e ℚ) (H.core_le.trans (by simp [firstSpan_eq e]))
    rw [← E, closed_pad e h X g hℓ H] at c
    rw [← E, firstSpan_eq e, ← top]
    exact Submodule.map_mono c.core_le

theorem exists_comap_eq_firstSpan {S : Submodule ℚ (Fin n → ℚ)} (h : lastVec ℚ n ∉ S) :
    ∃ γ : GL (Fin n) ℚ, lastVec ℚ n ᵥ* γ.1 = lastVec ℚ n ∧ S.comap γ.1.vecMulLinear = firstSpan n (finrank ℚ S) := by
  obtain ⟨T, hT⟩ := (S ⊔ ℚ ∙ lastVec ℚ n).exists_isCompl
  have dim := Submodule.finrank_add_eq_of_isCompl hT
  rw [Submodule.finrank_sup_span_singleton h, finrank_fin_fun] at dim
  have gen (S : Submodule ℚ (Fin n → ℚ)) : ∃ t, finrank ℚ S = t ∧ ∃ b : Fin t → Fin n → ℚ, Submodule.span ℚ (Set.range b) = S :=
    let ⟨b, _, hb, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (S : Set (Fin n → ℚ))
    ⟨_, by rw [Submodule.span_eq], b, hb.trans S.span_eq⟩
  obtain ⟨t, ht, b, hb⟩ := gen S
  obtain ⟨u, hu, c, hc⟩ := gen T
  obtain rfl : n = t + u + 1 := by omega
  let M : Matrix (Fin (t + u + 1)) (Fin (t + u + 1)) ℚ := .of (Fin.snoc (Fin.append b c) (lastVec ℚ _))
  have row (i) : M i ∈ M.vecMulLinear.range := ⟨Pi.single i 1, single_one_vecMul i M⟩
  have top : M.vecMulLinear.range = ⊤ := by
    rw [eq_top_iff, ← hT.sup_eq_top, ← hb, ← hc]
    simp only [sup_le_iff, Submodule.span_le, Set.range_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
    · convert row (i.castAdd u).castSucc; ext; simp [M]
    · convert row (Fin.last _); ext; simp [M]
    · convert row (i.natAdd t).castSucc; ext; simp [M, -Fin.castSucc_natAdd]
  have unit : IsUnit M := vecMul_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 top)
  refine ⟨unit.unit, ?_, (Submodule.eq_of_le_of_finrank_eq (fun x hx => ?_) ?_).symm⟩
  · have : lastVec ℚ (t + u + 1) = Pi.single (Fin.last _) 1 := by ext i; simp [lastVec, Pi.single_apply, Fin.ext_iff]
    conv_lhs => rw [this, single_one_vecMul]
    ext; simp [M]
  · change x ᵥ* M ∈ S
    rw [vecMul_eq_sum]
    refine S.sum_mem fun i _ => ?_
    by_cases hi : i.1 < t
    · refine S.smul_mem _ (hb.le (Submodule.subset_span ⟨⟨i, hi⟩, ?_⟩))
      exact ((Fin.snoc_castSucc (α := fun _ => Fin (t + u + 1) → ℚ) _ _ _).trans (Fin.append_left b c ⟨i, hi⟩)).symm
    · rw [show x i = 0 from hx i (by simpa [ht] using hi), zero_smul]
      exact S.zero_mem
  · rw [Cores.finrank_comap, ht, Cores.finrank_firstSpan (add_assoc t u 1).symm]

variable [IsImaginaryQuadratic k]

variable (k n) in
theorem exists_core_short : ∃ C : ℝ, 1 ≤ C ∧ ∀ ℓ : ℕ → ℝ, Monotone ℓ → 0 ≤ ℓ 0 → ∀ g : G k n, ∀ x ∈ core ℓ g,
    (fun i => (x i : k)) ∈ shortSpan (C * ℓ (finrank ℚ (core ℓ g) - 1)) g := by
  obtain ⟨C, hC, step⟩ := exists_near_short k n
  refine ⟨C ^ (n + 1), one_le_pow₀ hC, fun ℓ hℓ h0 g => ?_⟩
  set ρ := ℓ (finrank ℚ (core ℓ g) - 1)
  have hρ : 0 ≤ ρ := h0.trans (hℓ (Nat.zero_le _))
  let S (j : ℕ) := core ℓ g ⊓ (shortSpan (C ^ j * ρ) g).comap (castMap k n)
  have mono (j) : S j ≤ S (j + 1) := inf_le_inf_left _ (Submodule.comap_mono (shortSpan_mono
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC j.le_succ) hρ) g))
  have key (j) (h : ¬core ℓ g ≤ S j) : j ≤ finrank ℚ (S j) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have h' : ¬core ℓ g ≤ S j := fun le => h (le.trans (mono j))
      refine (ih h').trans_lt (Submodule.finrank_lt_finrank_of_lt ((mono j).lt_of_not_ge fun le =>
        h' (Closed.core_le fun x hx => le ⟨(closed_core hℓ g).mem hℓ inf_le_left hx, ?_⟩)))
      have lt := Submodule.finrank_lt_finrank_of_lt (show S j < core ℓ g from inf_le_left.lt_of_not_ge h')
      have := step (C ^ j * ρ) (by positivity) g (S j) x
        (near_mono hx ((hℓ (Nat.le_sub_one_of_lt lt)).trans (le_mul_of_one_le_left hρ (one_le_pow₀ hC))) le_rfl) inf_le_right
      rwa [← mul_assoc, ← pow_succ'] at this
  have : core ℓ g ≤ S (n + 1) := by_contra fun h => by simpa using (key _ h).trans (Submodule.finrank_le _)
  exact fun x hx => (this hx).2

variable (k n) in
theorem exists_long_shortSpan : ∃ C : ℝ, 1 ≤ C ∧ ∀ ρ ≥ 0, ∀ g ∈ real k n, g ∈ long k n (C * ρ) → shortSpan ρ g = ⊥ := by
  have pos := im_intGen_pos k
  set w := emb k (intGen k)
  have bound {ρ : ℝ} {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) (h : ‖a + b * w‖ ≤ ρ) :
      ‖a‖ + ‖b‖ ≤ (1 + (1 + ‖w‖) / w.im) * ρ := by
    have h₁ : ‖b‖ ≤ ρ / w.im := by
      rw [le_div_iff₀ pos, ← Complex.abs_re_eq_norm.2 hb]
      simpa [ha, hb, abs_of_pos pos] using (Complex.abs_im_le_norm _).trans h
    have h₂ := norm_sub_le_of_le h (norm_mul_le_of_le h₁ (le_refl ‖w‖))
    rw [add_sub_cancel_right] at h₂
    exact (add_le_add h₂ h₁).trans_eq (by ring)
  set C := 1 + (1 + ‖w‖) / w.im
  refine ⟨1 + n * C, le_add_of_nonneg_right (by positivity), fun ρ hρ g hg long => Submodule.span_eq_bot.2 fun x hx => ?_⟩
  choose a b hab using fun i => exists_rat_coords (x i)
  have re (a j) : ratVec g a j ∈ realAdeles k :=
    sum_mem fun i _ => mul_mem (ratCast_mem_realAdeles _) (mem_real_iff.1 hg i j)
  have zero (a) (h : ∀ j, Small (C * ρ) (ratVec g a j)) : a = 0 :=
    long a ⟨(Cores.within_of_small h).1, (Cores.within_of_small h).2.trans (by linarith)⟩
  have small (j) : Small (C * ρ) (ratVec g a j) ∧ Small (C * ρ) (ratVec g b j) := by
    have h := hx j
    rw [show vec x g j = ratVec g a j + ratVec g b j * principal k (intGen k) by
      simp only [ratVec_apply, vec, vecMul, dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib, hab, map_add, map_mul]
      exact Finset.sum_congr rfl fun i _ => by ring] at h
    have int := (isMul_coords_iff one_ne_zero (re a j) (re b j)).1 (isMul_one_iff.2 h.1)
    have le := bound (mem_realAdeles_iff.1 (re a j)).1 (mem_realAdeles_iff.1 (re b j)).1 h.2
    exact ⟨⟨int.1.isInt, le_of_add_le_of_nonneg_left le (norm_nonneg _)⟩, int.2.isInt, le_of_add_le_of_nonneg_right le (norm_nonneg _)⟩
  ext i
  simp [hab, zero a fun j => (small j).1, zero b fun j => (small j).2]

end AutomorphicGLn.Family.GeometricSide₂
