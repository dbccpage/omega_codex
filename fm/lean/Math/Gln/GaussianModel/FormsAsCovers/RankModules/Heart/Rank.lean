import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.RankInHeart
import Gln.GaussianModel.FormsAsCovers.ShearedStability.Deformation

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing FormsAsCovers.Shear

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {A B C E K X Y Q : D}

section Pencil
open Hall.Angles
variable (F : RankFn D)

theorem r_le_left {f : A ⟶ B} {g : B ⟶ C} (t : IsTri f g) (q : B ⟶ Q) : F.r q ≤ F.r (f ≫ q) + F.r g := by
  linarith [F.sylvester f q, F.exact t]

theorem r_le_right {f : A ⟶ B} {g : B ⟶ C} (t : IsTri f g) (y : Y ⟶ B) : F.r y ≤ F.r (y ≫ g) + F.r f := by
  linarith [F.sylvester y g, F.exact t]

theorem r_pencil (div : ∀ {n : ℤ}, n ≠ 0 → ∀ E : D, IsIso (n • 𝟙 E)) {k : K ⟶ Y} {x s : Y ⟶ Q} {c : Q ⟶ C} (t : IsTri k x) (z : x ≫ c = 0)
    {R : ℝ} (h : ∀ n : ℤ, F.r (s + n • x) ≤ R) : F.r x + F.r (k ≫ s ≫ c) ≤ R := by
  have all (n : ℕ) : ∃ (V : D) (v : V ⟶ Y), v ≫ s ≫ c = 0 ∧ (∀ m : ℤ, n ≤ m → ∃ w, w ≫ v ≫ (s + m • x) = v ≫ x) ∧
      n * (F.r x + F.r (k ≫ s ≫ c) - R) ≤ F.r v := by
    induction n with
    | zero => exact ⟨Y, 0, by simp, fun _ _ => ⟨0, by simp⟩, by simp⟩
    | succ n ih =>
      obtain ⟨V, v, o, inv, le⟩ := ih
      obtain ⟨N, u, t'⟩ := IsTri.cocone (s + (n : ℤ) • x)
      have e : u ≫ s = -((n : ℤ) • u ≫ x) := eq_neg_of_add_eq_zero_left (by simpa only [Preadditive.comp_add, Preadditive.comp_zsmul] using t'.zero)
      refine ⟨V ⊞ N, biprod.desc v u, by ext <;> simp [o, reassoc_of% e, z], fun m l => ?_, ?_⟩
      · obtain ⟨w, a⟩ := inv m (by omega)
        have := div (n := m - n) (by omega) N
        have b : u ≫ (s + m • x) = ((m - n) • 𝟙 N) ≫ u ≫ x := by
          simp only [Preadditive.comp_add, e, Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.id_comp]; module
        refine ⟨biprod.map w (CategoryTheory.inv ((m - n) • 𝟙 N)), ?_⟩
        ext
        · simp only [biprod.inl_map_assoc, biprod.inl_desc_assoc, a]
        · simp only [biprod.inr_map_assoc, biprod.inr_desc_assoc, b, IsIso.inv_hom_id_assoc]
      obtain ⟨w, a⟩ := inv n le_rfl
      have a := a ▸ F.right w (v ≫ (s + (n : ℤ) • x))
      have b := F.frobenius biprod.inr (biprod.desc v u) (s + (n : ℤ) • x)
      have b' := F.right biprod.inl (biprod.desc v u ≫ (s + (n : ℤ) • x))
      have d := F.frobenius biprod.inl (biprod.desc v k) (s ≫ c)
      have d' := F.right biprod.inr (biprod.desc v k ≫ s ≫ c)
      have f := F.sylvester (biprod.desc v k) x
      rw [show biprod.desc v k ≫ x = biprod.fst ≫ v ≫ x by ext <;> simp [t.zero]] at f
      simp only [biprod.inr_desc, biprod.inl_desc, biprod.inr_desc_assoc, biprod.inl_desc_assoc, t'.zero, o, F.zero] at b b' d d'
      push_cast; linarith [F.right (biprod.fst : V ⊞ K ⟶ V) (v ≫ x), F.exact t', h n]
  by_contra! l
  obtain ⟨n, b⟩ := exists_nat_gt (F.dim Y / (F.r x + F.r (k ≫ s ≫ c) - R))
  obtain ⟨V, v, -, -, le⟩ := all n
  linarith [(div_lt_iff₀ (sub_pos.2 l)).1 b, F.le_tgt v]

end Pencil

variable [IsTriangulated D] {σ : Stability D} {θ w : ℝ}

theorem rank_nonneg_of_heart (h : InHeart σ E) : 0 ≤ Shear.rank σ E := rank_eq_proj σ ▸ σ.proj_nonneg (Between.mono h)

theorem dim_of_heart (h : InHeart σ E) : (σ.rankFn 0).dim E = Shear.rank σ E := by
  rw [Hall.Angles.dim_rankFn, rank_eq_proj, σ.rk_eq_proj (Between.mono h)]

theorem dim_le_mass (σ : Stability D) (E : D) : (σ.rankFn 0).dim E ≤ σ.mass E := by simpa using σ.rk_le_mass 0 E

theorem mass_le_of_middle (h : σ.Between (-(π / 2) + w) (π / 2 - w) E) (l : w ∈ Ioc 0 (1 / 2)) : w * σ.mass E ≤ 2 * Shear.rank σ E := by
  obtain ⟨p, l⟩ := l
  have := two_le_pi
  have a := σ.mass_mul_cos_le' (θ := 0) (w := π / 2 - w) h.mono (by linarith) (by linarith)
  have b : 1 / 2 * w ≤ sin w := le_trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ pi_pos).2 (by linarith [pi_le_four])) p.le) (mul_le_sin p.le (by linarith))
  rw [cos_pi_div_two_sub, ← rank_eq_proj] at a
  nlinarith [σ.mass_nonneg E]

theorem rank_le_of_edge (h : σ.Between (θ - w) (θ + w) E) (e : cos θ = 0) (l : w ≤ 1) : Shear.rank σ E ≤ w * σ.mass E := by
  by_cases z : IsZero E
  · simp [σ.mass_zero z, (rank_additive σ).zero z]
  obtain ⟨p, t, ⟨a, b⟩, k⟩ := σ.proj_sector h z (by linarith [two_le_pi])
  have c : cos t ≤ w := by have := abs_cos_sub_cos_le t θ; grind
  rw [rank_eq_proj, k, sub_zero]
  nlinarith [σ.norm_Z_le E]

theorem dim_le_of_above (h : σ.above (π / 2 - w) E) (l : w ∈ Ioc 0 1) : (σ.rankFn 0).dim E ≤ w * σ.mass E := by
  obtain ⟨p, l⟩ := l
  have := two_le_pi
  have b := h.between_lo (π / 2)
  rw [Hall.Angles.dim_rankFn, ← σ.rk_lo (a := π / 2) E, σ.rk_eq_proj b.mono, ← rank_eq_proj]
  grw [rank_le_of_edge (w := w) b.mono cos_pi_div_two l, σ.mass_lo_le]

theorem r_le_sum_left {n : ℕ} {s : Fin n → (A ⟶ B)} (h : ∀ {Q} (q : B ⟶ Q), σ.above (-(π / 2)) Q → (∀ i, s i ≫ q = 0) → q = 0) (q : B ⟶ Q) :
    (σ.rankFn 0).r q ≤ ∑ i, (σ.rankFn 0).r (s i ≫ q) := by
  obtain ⟨C, c, t⟩ := IsTri.cone (biproduct.desc s)
  have a := (σ.rankFn 0).comp_inj c ((σ.rankFn 0).inj (σ.isTri (-(π / 2)) C) (by simpa using σ.rk_of_below (θ := 0) (σ.below_lo (-(π / 2)) C)))
  rw [h (c ≫ σ.hiπ _ C) (σ.above_hi ..) fun i => by rw [← biproduct.ι_desc s, Category.assoc, t.zero_assoc]; simp, (σ.rankFn 0).zero] at a
  grw [r_le_left _ t q, ← a, add_zero, biproduct.desc_eq, Preadditive.sum_comp, (σ.rankFn 0).sum_le]
  exact Finset.sum_le_sum fun i _ => by rw [Category.assoc]; exact (σ.rankFn 0).right ..

theorem r_le_sum_right {n : ℕ} {s : Fin n → (A ⟶ B)} (h : ∀ {Y} (y : Y ⟶ A), σ.below (π / 2) Y → (∀ i, y ≫ s i = 0) → y = 0) (y : Y ⟶ A) :
    (σ.rankFn 0).r y ≤ ∑ i, (σ.rankFn 0).r (y ≫ s i) := by
  obtain ⟨C, c, t⟩ := IsTri.cocone (biproduct.lift s)
  have a := (σ.rankFn 0).onto_comp ((σ.rankFn 0).onto (σ.isTri (π / 2) C) (by simpa using σ.rk_of_above (θ := 0) (σ.above_hi (π / 2) C))) c
  rw [h (σ.loι _ C ≫ c) (σ.below_lo ..) fun i => by rw [← biproduct.lift_π s, Category.assoc, t.zero_assoc]; simp, (σ.rankFn 0).zero] at a
  grw [r_le_right _ t y, ← a, add_zero, biproduct.lift_eq, Preadditive.comp_sum, (σ.rankFn 0).sum_le]
  exact Finset.sum_le_sum fun i _ => by rw [← Category.assoc]; exact (σ.rankFn 0).left ..

end FormsAsCovers.Labels
