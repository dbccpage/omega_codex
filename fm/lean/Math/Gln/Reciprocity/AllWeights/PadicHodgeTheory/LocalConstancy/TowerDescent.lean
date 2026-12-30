import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.AxSenTate

noncomputable section

open DeRhamLocal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable {A G : Type} [NormedCommRing A] [IsDomain A] [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra ℂ_[p] A]
  [Group G] [MulSemiringAction G A] (𝒞 : Cover p A G)

variable {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra ℚ_[p] B]
  [MulSemiringAction (PadicAbsoluteGaloisGroup₃ p) B] (𝒬 : Periods p B)

variable {d : ℕ} {Γ : Subgroup (PadicAbsoluteGaloisGroup₃ p)} {ρ : G → Matrix (Fin d) (Fin d) ℚ_[p]}

namespace DescAux

open Filter Topology

theorem limit {H W : Type} [NormedAddCommGroup W] [IsUltrametricDist W] [CompleteSpace W] (D : H → W → W)
    (cont : ∀ h, Continuous (D h)) {c k : ℝ} (c0 : 0 < c) (k0 : 0 < k) (k1 : k < 1)
    (st : ∀ (w : W) (δ : ℝ), 0 < δ → (∀ h, ‖D h w‖ ≤ δ) → ∃ w₁, (∀ h, ‖D h w₁‖ ≤ k * δ) ∧ ‖w₁ - w‖ ≤ c * δ)
    {w : W} {δ : ℝ} (pos : 0 < δ) (near : ∀ h, ‖D h w‖ ≤ δ) : ∃ w', (∀ h, D h w' = 0) ∧ ‖w' - w‖ ≤ c * δ := by
  choose! f f1 f2 using st
  let s : ℕ → W := fun n => Nat.rec w (fun n x => f x (k ^ n * δ)) n
  have s0 : s 0 = w := rfl
  have ss : ∀ n, s (n + 1) = f (s n) (k ^ n * δ) := fun _ => rfl
  have ps : ∀ n : ℕ, 0 < k ^ n * δ := fun n => by positivity
  have a : ∀ n h, ‖D h (s n)‖ ≤ k ^ n * δ := by
    intro n
    induction n with
    | zero => simpa [s0] using near
    | succ n ih =>
      intro h
      rw [ss, pow_succ', mul_assoc]
      exact f1 _ _ (ps n) ih h
  have b : ∀ n, ‖s (n + 1) - s n‖ ≤ c * (k ^ n * δ) := fun n => by
    rw [ss]; exact f2 _ _ (ps n) (a n)
  have e : ∀ n, ‖s n - w‖ ≤ c * δ := by
    intro n
    induction n with
    | zero => rw [s0, sub_self, norm_zero]; positivity
    | succ n ih =>
      rw [← sub_add_sub_cancel _ (s n)]
      refine MatAux.add_le ((b n).trans (mul_le_mul_of_nonneg_left ?_ c0.le)) ih
      exact mul_le_of_le_one_left pos.le (pow_le_one₀ k0.le k1.le)
  have cs : CauchySeq s := by
    refine cauchySeq_of_le_geometric k (c * δ) k1 fun n => ?_
    rw [dist_comm, dist_eq_norm]
    exact (b n).trans (le_of_eq (by ring))
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete cs
  refine ⟨l, fun h => ?_, le_of_tendsto' (hl.sub_const w).norm e⟩
  have t1 : Tendsto (fun n => ‖D h (s n)‖) atTop (𝓝 ‖D h l‖) := (((cont h).tendsto l).comp hl).norm
  have t2 : Tendsto (fun n : ℕ => k ^ n * δ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one k0.le k1).mul_const δ
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' t1 t2 fun n => a n h)

theorem step {H R W : Type} [Group H] [NormedCommRing R] [MulSemiringAction H R] [NormedAddCommGroup W] [IsUltrametricDist W]
    [Module R W] (le : ∀ (x : R) (w : W), ‖x • w‖ ≤ ‖x‖ * ‖w‖) (iso : ∀ (h : H) (x : R), ‖h • x‖ = ‖x‖)
    (a : H → W →+ W) (mul : ∀ g h w, a (g * h) w = a g (a h w)) (lin : ∀ g (x : R) w, a g (x • w) = (g • x) • a g w)
    (norm : ∀ g w, ‖a g w‖ ≤ ‖w‖) (N : Subgroup H) [Fintype (H ⧸ N)] {α : R} {c r δ : ℝ} (c0 : 0 ≤ c) (r0 : 0 ≤ r) (pos : 0 ≤ δ)
    (nα : ‖α‖ ≤ c) (fα : ∀ n ∈ N, ‖n • α - α‖ ≤ c * r) (tα : ‖∑ θ : H ⧸ N, θ.out • α - 1‖ ≤ c * r) {w : W}
    (near : ∀ h, ‖a h w - w‖ ≤ δ) (fw : ∀ n ∈ N, ‖a n w - w‖ ≤ r * δ) :
    ∃ w₁, (∀ h, ‖a h w₁ - w₁‖ ≤ c * r * δ) ∧ ‖w₁ - w‖ ≤ c * δ := by
  have le' : ∀ (h : H) {x : R} {v : W} {s t : ℝ}, ‖x‖ ≤ s → ‖v‖ ≤ t → ‖(h • x) • v‖ ≤ s * t := fun h x v s t hx hv => by
    refine (le _ _).trans ?_
    rw [iso]
    exact mul_le_mul hx hv (norm_nonneg _) ((norm_nonneg _).trans hx)
  let F : H → W := fun h => (h • α) • (a h w - w)
  refine ⟨w + ∑ θ : H ⧸ N, F θ.out, fun g => ?_, ?_⟩
  · have e1 : ∀ h, a g (F h) = F (g * h) - (g • h • α) • (a g w - w) := fun h => by
      simp only [F]
      rw [lin, map_sub, ← mul, mul_smul, ← smul_sub, sub_sub_sub_cancel_right]
    have e2 : a g (w + ∑ θ : H ⧸ N, F θ.out) - (w + ∑ θ : H ⧸ N, F θ.out)
        = (∑ θ : H ⧸ N, F (g * θ.out) - ∑ θ : H ⧸ N, F θ.out) - (g • (∑ θ : H ⧸ N, θ.out • α - 1)) • (a g w - w) := by
      rw [map_add, map_sum]
      simp only [e1]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.smul_sum, smul_sub g, smul_one, sub_smul, one_smul]
      abel
    rw [e2]
    refine MatAux.sub_le (InvAux.translate N F (by positivity) (fun h n hn => ?_) g) (le' g tα (near g))
    have e3 : F (h * n) - F h = ((h * n) • α) • a h (a n w - w) + (h • (n • α - α)) • (a h w - w) := by
      simp only [F]
      rw [map_sub, ← mul, smul_sub h, ← mul_smul, sub_smul]
      simp only [smul_sub]
      abel
    rw [e3]
    refine MatAux.add_le ?_ (le' h (fα n hn) (near h))
    rw [mul_assoc c]
    exact le' _ nα ((norm _ _).trans (fw n hn))
  · rw [add_sub_cancel_left]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun θ _ => le' _ nα (near _)

variable {𝒞 𝒬}

theorem exists_level_all {ι : Type} [Fintype ι] (P : ι → 𝒞.H → Prop) (h : ∀ i, ∃ N, 𝒞.IsLevel N ∧ ∀ σ ∈ N, P i σ) :
    ∃ N, 𝒞.IsLevel N ∧ ∀ σ ∈ N, ∀ i, P i σ := by
  classical
  suffices k : ∀ s : Finset ι, ∃ N, 𝒞.IsLevel N ∧ ∀ σ ∈ N, ∀ i ∈ s, P i σ by
    obtain ⟨N, hN, hP⟩ := k Finset.univ
    exact ⟨N, hN, fun σ hσ i => hP σ hσ i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, 𝒞.isLevel_top, fun _ _ i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s _ ih =>
    obtain ⟨N, hN, hP⟩ := ih
    obtain ⟨N', hN', hP'⟩ := h i
    refine ⟨N ⊓ N', hN.inf hN', fun σ hσ j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hP' σ hσ.2
    · exact hP σ hσ.1 j hj

theorem map_act (h : G) (U : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)) :
    U.map (h • ·) = (MulSemiringAction.toRingHom G (𝒞.Lam 𝒬) h).mapMatrix U := rfl

theorem norm_map_act (h : G) (U : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)) : ‖U.map (h • ·)‖ ≤ ‖U‖ :=
  (mat_norm_le_iff (norm_nonneg _)).2 fun i j => (Cover.norm_act h (U i j)).le.trans (mat_norm_entry_le U i j)

theorem norm_rat_sub {M : Matrix (Fin d) (Fin d) ℚ_[p]} {η : ℝ} (pos : 0 ≤ η) (h : ∀ i j, ‖(M - 1) i j‖ ≤ η) :
    ‖M.map (algebraMap ℚ_[p] (𝒞.Lam 𝒬)) - 1‖ ≤ η := by
  have e : M.map (algebraMap ℚ_[p] (𝒞.Lam 𝒬)) - 1 = (algebraMap ℚ_[p] (𝒞.Lam 𝒬)).mapMatrix (M - 1) := by
    rw [map_sub, map_one]
    rfl
  rw [e]
  exact (mat_norm_le_iff pos).2 fun i j => (norm_algebraMap' (𝒞.Lam 𝒬) ((M - 1) i j)).le.trans (h i j)

end DescAux

open DescAux

namespace Cover

variable {𝒞 𝒬} (ρ) in
def star (h : G) (U : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)) : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬) :=
  (ρ h).map (algebraMap ℚ_[p] _) * U.map (h • ·)

variable {𝒞} {n : ℕ}

theorem star_mul {𝒬 : Periods p B} (h : G) (U V : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)) : star ρ h (U * V) = star ρ h U * V.map (h • ·) := by
  rw [star, star, map_act, map_mul, ← mul_assoc]
  rfl
theorem IsSystem.star_star {𝒬 : Periods p B} (s : 𝒞.IsSystem Γ n ρ) {a b : G} (ha : 𝒞.gal a ∈ Γ) (hb : 𝒞.gal b ∈ Γ)
    (U : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)) : star ρ (a * b) U = star ρ a (star ρ b U) := by
  have e1 : ((ρ b).map (algebraMap ℚ_[p] (𝒞.Lam 𝒬))).map (a • ·) = (ρ b).map (algebraMap ℚ_[p] (𝒞.Lam 𝒬)) :=
    Matrix.ext fun i j => act_rat a (ρ b i j)
  have e2 : (U.map (b • ·)).map (a • ·) = U.map ((a * b) • ·) := Matrix.ext fun i j => (mul_smul a b (U i j)).symm
  have e3 : star ρ b U = (ρ b).map (algebraMap ℚ_[p] _) * U.map (b • ·) := rfl
  rw [e3, star_mul, star, star, e1, e2, s.mul a b ha hb, Matrix.map_mul]
theorem IsSystem.star_one {𝒬 : Periods p B} (s : 𝒞.IsSystem Γ n ρ) (U : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)) : star ρ 1 U = U := by
  have e : U.map ((1 : G) • ·) = U := Matrix.ext fun i j => one_smul G (U i j)
  rw [star, e, s.one, Matrix.map_one _ (map_zero _) (map_one _), one_mul]

theorem IsSystem.exists_fixed (s : 𝒞.IsSystem Γ (n + 1) ρ) : ∃ U : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬),
    ‖U - 1‖ ≤ 𝐪 ^ n ∧ ∀ σ ∈ 𝒞.H, star ρ σ U = U := by
  obtain ⟨c, lt, hc⟩ := InvAux.exists_c 𝒬
  have c0 : 0 < c := by linarith
  have r0 := InvAux.r_pos 𝒬
  have q0 := InvAux.q_pos (p := p)
  let a : 𝒞.H → Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬) →+ Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬) := fun σ =>
    AddMonoidHom.mk' (star ρ (σ : G)) fun U V => by rw [star, star, star, map_act, map_add, mul_add]; rfl
  have ha : ∀ σ U, a σ U = (ρ σ).map (algebraMap ℚ_[p] _) * U.map ((σ : G) • ·) := fun _ _ => rfl
  have mem : ∀ σ : 𝒞.H, 𝒞.gal σ ∈ Γ := fun σ => by
    have e : 𝒞.gal σ = 1 := σ.2.1
    rw [e]
    exact one_mem _
  have lev : ∀ σ : 𝒞.H, ‖(ρ σ).map (algebraMap ℚ_[p] (𝒞.Lam 𝒬)) - 1‖ ≤ 𝐪 ^ (n + 1) := fun σ =>
    norm_rat_sub (by positivity) (s.level σ σ.2.1)
  have norm : ∀ σ U, ‖a σ U‖ ≤ ‖U‖ := fun σ U => by
    have := MatAux.add_le ((lev σ).trans (pow_le_one₀ q0.le InvAux.q_lt.le)) mat_norm_one_le
    rw [sub_add_cancel] at this
    rw [ha]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) this).trans (norm_map_act _ U))
  have lin : ∀ (σ : 𝒞.H) (x : 𝒞.Lam 𝒬) U, a σ (x • U) = (σ • x) • a σ U := fun σ x U => by
    have e : (x • U).map ((σ : G) • ·) = (σ • x) • U.map ((σ : G) • ·) :=
      Matrix.ext fun i j => smul_mul' (σ : G) x (U i j)
    rw [ha, ha, e, Matrix.mul_smul]
  have le : ∀ (x : 𝒞.Lam 𝒬) (U : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)), ‖x • U‖ ≤ ‖x‖ * ‖U‖ := fun x U =>
    (mat_norm_le_iff (by positivity)).2 fun i j =>
      (norm_mul_le x (U i j)).trans (mul_le_mul_of_nonneg_left (mat_norm_entry_le U i j) (norm_nonneg _))
  obtain ⟨U, h1, h2⟩ := @limit 𝒞.H (Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)) _ _ matComplete (fun σ U => a σ U - U)
    (fun σ => (AddMonoidHomClass.continuous_of_bound (a σ) 1 fun U => (norm σ U).trans (one_mul _).ge).sub continuous_id)
    _ _ c0 (mul_pos c0 r0) hc (fun w δ pos near => by
      have w0 : 0 < ‖w‖ + 1 := by positivity
      obtain ⟨N₁, l₁, k₁⟩ := s.exists_level (div_pos (mul_pos r0 pos) w0)
      obtain ⟨N₂, l₂, k₂⟩ := exists_level_all (fun (i : Fin d × Fin d) (σ : 𝒞.H) => ‖σ • w i.1 i.2 - w i.1 i.2‖ ≤ 𝒬.r * δ)
        fun i => exists_level_near _ (mul_pos r0 pos)
      have l := l₁.inf l₂
      haveI := l.finite
      haveI : Finite (𝒞.H ⧸ N₁ ⊓ N₂) := Subgroup.finite_quotient_of_finiteIndex
      haveI : Fintype (𝒞.H ⧸ N₁ ⊓ N₂) := Fintype.ofFinite _
      obtain ⟨α, nα, fα, tα, -⟩ := l.exists_average 𝒬 lt
      rw [finsum_eq_sum_of_fintype] at tα
      refine step le InvAux.norm_act a (fun g h U => s.star_star (mem g) (mem h) U) lin norm (N₁ ⊓ N₂) c0.le r0.le pos.le
        nα fα tα near fun σ hσ => ?_
      rw [ha, ← sub_add_sub_cancel _ (w.map ((σ : G) • ·)), ← sub_one_mul]
      refine MatAux.add_le ((norm_mul_le _ _).trans ?_)
        ((mat_norm_le_iff (mul_pos r0 pos).le).2 fun i j => k₂ σ hσ.2 (i, j))
      refine (mul_le_mul (norm_rat_sub (div_pos (mul_pos r0 pos) w0).le (k₁ σ hσ.1))
        ((norm_map_act _ w).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
        (div_pos (mul_pos r0 pos) w0).le).trans (div_mul_cancel₀ _ w0.ne').le)
    1 (𝐪 ^ (n + 1)) (by positivity) (fun σ => by
      rw [ha, map_act, map_one, mul_one]
      exact lev σ)
  refine ⟨U, h2.trans ?_, fun σ hσ => sub_eq_zero.1 (h1 ⟨σ, hσ⟩)⟩
  rw [pow_succ', ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) ((mul_le_mul_of_nonneg_left 𝒬.le_r c0.le).trans hc.le)

end Cover

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
