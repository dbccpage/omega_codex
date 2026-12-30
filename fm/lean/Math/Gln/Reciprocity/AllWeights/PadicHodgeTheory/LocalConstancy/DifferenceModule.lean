import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.TowerDescent

noncomputable section

open DeRhamLocal Matrix

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

namespace BasisAux

section
variable {E : Type} [NormedRing E] [IsUltrametricDist E] {a b : E} {δ : ℝ}

theorem near_mul (le : δ ≤ 1) (ha : ‖a - 1‖ ≤ δ) (hb : ‖b - 1‖ ≤ δ) : ‖a * b - 1‖ ≤ δ := by
  have e : a * b - 1 = (a - 1) * (b - 1) + ((a - 1) + (b - 1)) := by noncomm_ring
  rw [e]
  refine MatAux.add_le ((norm_mul_le _ _).trans ?_) (MatAux.add_le ha hb)
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha.trans le)).trans hb

theorem near_inv (lt : δ < 1) (ha : ‖a - 1‖ ≤ δ) (inv : a * b = 1) : ‖b - 1‖ ≤ δ := by
  have e : -(b - 1) = (a - 1) + (a - 1) * (b - 1) := by
    rw [sub_mul, mul_sub, inv]
    noncomm_ring
  have n := IsUltrametricDist.norm_add_le_max (a - 1) ((a - 1) * (b - 1))
  rw [← e, norm_neg] at n
  rcases le_max_iff.mp n with h | h
  · exact h.trans ha
  · have k := h.trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
    nlinarith [norm_nonneg (b - 1), norm_nonneg (a - 1)]

omit [IsUltrametricDist E] in
theorem exists_inv [CompleteSpace E] (ha : ‖a - 1‖ < 1) : ∃ b, a * b = 1 := by
  have i := mul_neg_geom_series (1 - a) (by rwa [norm_sub_rev])
  rw [sub_sub_cancel] at i
  exact ⟨_, i⟩
end

section
variable {d E E' : Type} [Fintype d] [DecidableEq d] [NormedCommRing E] [IsUltrametricDist E]
  [NormedCommRing E'] [IsUltrametricDist E']

theorem near_transpose {M : Matrix d d E} : ‖Mᵀ - 1‖ ≤ ‖M - 1‖ := by
  rw [← transpose_one, ← transpose_sub, transpose_one]
  exact (mat_norm_le_iff (norm_nonneg _)).mpr fun i j => mat_norm_entry_le (M - 1) j i

theorem near_map (F : E →+* E') (le : ∀ m, ‖F m‖ ≤ ‖m‖) (M : Matrix d d E) : ‖M.map F - 1‖ ≤ ‖M - 1‖ := by
  have e : M.map F - 1 = F.mapMatrix (M - 1) := by rw [map_sub, map_one]; rfl
  rw [e]
  exact (mat_norm_le_iff (norm_nonneg _)).mpr fun i j => (le _).trans (mat_norm_entry_le (M - 1) i j)

theorem mem_of_eq {T T₀ : Subring E} {γ : E →+* E} {R : E → E} {c : ℝ} (h : TateSen T T₀ γ R c) {X V₁ V₂ : Matrix d d E}
    (hX : ∀ i j, X i j ∈ T) (m₁ : ∀ i j, V₁ i j ∈ T₀) (m₂ : ∀ i j, V₂ i j ∈ T₀) (n₁ : c * ‖V₁ - 1‖ < 1) (n₂ : c * ‖V₂ - 1‖ < 1)
    (e : V₁ * X.map γ = X * V₂) (i j : d) : X i j ∈ T₀ := by
  have c0 : 0 ≤ c := zero_le_one.trans h.one_le
  have k : Xᵀ ∈ (T₀.matrix : Subring (Matrix d d E)) := by
    refine h.matrix.mem_of_eq (V₁ := V₁ᵀ) (V₂ := V₂ᵀ) (fun i j => hX j i) (fun i j => m₁ j i) (fun i j => m₂ j i)
      ((mul_le_mul_of_nonneg_left near_transpose c0).trans_lt n₁) ((mul_le_mul_of_nonneg_left near_transpose c0).trans_lt n₂) ?_
    rw [← transpose_mul, ← e, transpose_mul]
    rfl
  exact k j i
end

end BasisAux

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable {A G : Type} [NormedCommRing A] [IsDomain A] [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra ℂ_[p] A]
  [Group G] [MulSemiringAction G A] (𝒞 : Cover p A G)

variable {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra ℚ_[p] B]
  [MulSemiringAction (PadicAbsoluteGaloisGroup₃ p) B] (𝒬 : Periods p B)

variable {B' : Type} [NormedCommRing B'] [NormOneClass B'] [IsUltrametricDist B'] [CompleteSpace B'] [NormedAlgebra ℚ_[p] B']
  [MulSemiringAction (PadicAbsoluteGaloisGroup₃ p) B'] (𝒬' : Periods p B')

variable {d : ℕ} {Γ : Subgroup (PadicAbsoluteGaloisGroup₃ p)} {ρ : G → Matrix (Fin d) (Fin d) ℚ_[p]}

namespace BasisAux

open Cover

variable {𝒞 𝒬} {U U' V : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)} {n : ℕ}

theorem near_act (h : G) (U : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)) : ‖U.map (h • ·) - 1‖ ≤ ‖U - 1‖ :=
  near_map (MulSemiringAction.toRingHom G (𝒞.Lam 𝒬) h) (fun m => (norm_act h m).le) U

theorem near_star (s : 𝒞.IsSystem Γ n ρ) {δ : ℝ} (le : 𝐪 ^ n ≤ δ) (lt : δ < 1) (hU : ‖U - 1‖ ≤ δ) (inv : U * U' = 1)
    {σ : G} (one : 𝒞.gal σ = 1) : ‖U' * Cover.star ρ σ U - 1‖ ≤ δ := by
  refine near_mul lt.le (near_inv lt hU inv) (near_mul lt.le ?_ ((near_act σ U).trans hU))
  refine (near_map (algebraMap ℚ_[p] (𝒞.Lam 𝒬)) (fun m => (norm_algebraMap' _ m).le) (ρ σ)).trans (le_trans ?_ le)
  exact (mat_norm_le_iff (by positivity)).mpr (s.level σ one)

theorem star_eq (inv : U * U' = 1) (h : G) (V : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)) :
    Cover.star ρ h V = Cover.star ρ h U * (U' * V).map (h • ·) := by
  rw [← Cover.star_mul, ← mul_assoc, inv, one_mul]

theorem mem_inf (inv : U * U' = 1) (hU : ∀ σ ∈ 𝒞.H, Cover.star ρ σ U = U) (hV : ∀ σ ∈ 𝒞.H, Cover.star ρ σ V = V) (i j : Fin d) :
    (U' * V) i j ∈ 𝒞.LambdaInfinity 𝒬 := by
  refine mem_lambdaInfinity fun σ => ?_
  have e := star_eq (ρ := ρ) inv σ V
  rw [hU _ σ.2, hV _ σ.2] at e
  have e' := congrArg (U' * ·) e
  simp only [← mul_assoc, mul_eq_one_comm.mp inv, one_mul] at e'
  exact (congrFun (congrFun e' i) j).symm

theorem mem_zero {γ : G} {R : 𝒞.Lam 𝒬 → 𝒞.Lam 𝒬} {c : ℝ}
    (ts : TateSen (𝒞.LambdaInfinity 𝒬) (𝒞.Lzero 𝒬) (MulSemiringAction.toRingHom G _ γ) R c)
    (inv : U * U' = 1) (hU : ∀ σ ∈ 𝒞.H, Cover.star ρ σ U = U) (hV : ∀ σ ∈ 𝒞.H, Cover.star ρ σ V = V)
    {W : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)} (m₁ : ∀ i j, (U' * Cover.star ρ γ U) i j ∈ 𝒞.Lzero 𝒬) (m₂ : ∀ i j, W i j ∈ 𝒞.Lzero 𝒬)
    (n₁ : c * ‖U' * Cover.star ρ γ U - 1‖ < 1) (n₂ : c * ‖W - 1‖ < 1) (e : Cover.star ρ γ V = V * W) (i j : Fin d) :
    (U' * V) i j ∈ 𝒞.Lzero 𝒬 := by
  refine mem_of_eq ts (mem_inf inv hU hV) m₁ m₂ n₁ n₂ ?_ i j
  rw [mul_assoc, mul_assoc, ← e, star_eq inv γ V]
  rfl

omit [IsDomain A] [NormOneClass A] [IsUltrametricDist A] in
theorem gal_conj {σ : G} (one : 𝒞.gal σ = 1) (h : G) : 𝒞.gal (h⁻¹ * σ * h) = 1 := by
  rw [map_mul, map_mul, one, mul_one, ← map_mul, inv_mul_cancel, map_one]

theorem star_conj (s : 𝒞.IsSystem Γ n ρ) {σ h : G} (one : 𝒞.gal σ = 1) (hh : 𝒞.gal h ∈ Γ) (U : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)) :
    Cover.star ρ σ (Cover.star ρ h U) = Cover.star ρ h (Cover.star ρ (h⁻¹ * σ * h) U) := by
  rw [← s.star_star (one ▸ Γ.one_mem) hh, ← s.star_star hh (gal_conj one h ▸ Γ.one_mem)]
  congr 1
  group

theorem star_fixed (s : 𝒞.IsSystem Γ n ρ) (hU : ∀ σ ∈ 𝒞.H, Cover.star ρ σ U = U) {h : G} (hh : 𝒞.gal h ∈ Γ) :
    ∀ σ ∈ 𝒞.H, Cover.star ρ σ (Cover.star ρ h U) = Cover.star ρ h U := fun σ hσ => by
  rw [star_conj s (𝒞.mem_H.mp hσ).1 hh, hU _ (Subgroup.Normal.conj_mem' inferInstance σ hσ h)]

theorem commutator_mem {σ h : G} (one : 𝒞.gal σ = 1) (hh : 𝒞.gal h = 1) : σ⁻¹ * (h⁻¹ * σ * h) ∈ 𝒞.H := by
  refine 𝒞.mem_H.mpr ⟨by rw [map_mul, gal_conj one, map_inv, one, mul_one, inv_one], ?_⟩
  have e : h * (σ * (σ⁻¹ * (h⁻¹ * σ * h))) = σ * h := by group
  have k := congrArg 𝒞.kummerCocycle₅ e
  generalize σ⁻¹ * (h⁻¹ * σ * h) = τ at k
  simp only [kummerCocycle_mul₇, one, hh, map_one, Units.val_one, one_mul] at k
  linear_combination k

theorem mem_all (s : 𝒞.IsSystem Γ n ρ) {γ : G} {R : 𝒞.Lam 𝒬 → 𝒞.Lam 𝒬} {c : ℝ} (one : 𝒞.gal γ = 1)
    (ts : TateSen (𝒞.LambdaInfinity 𝒬) (𝒞.Lzero 𝒬) (MulSemiringAction.toRingHom G _ γ) R c)
    (inv : U * U' = 1) (hU : ∀ σ ∈ 𝒞.H, Cover.star ρ σ U = U) (m : ∀ i j, (U' * Cover.star ρ γ U) i j ∈ 𝒞.Lzero 𝒬)
    (near : ∀ σ, 𝒞.gal σ = 1 → c * ‖U' * Cover.star ρ σ U - 1‖ < 1) {h : G} (hh : 𝒞.gal h ∈ Γ) :
    ∀ i j, (U' * Cover.star ρ h U) i j ∈ 𝒞.Lzero 𝒬 := by
  have c0 : 0 ≤ c := zero_le_one.trans ts.one_le
  have step : ∀ g, 𝒞.gal g ∈ Γ → (∀ i j, (U' * Cover.star ρ (g⁻¹ * γ * g) U) i j ∈ 𝒞.Lzero 𝒬) →
      ∀ i j, (U' * Cover.star ρ g U) i j ∈ 𝒞.Lzero 𝒬 := fun g hg k =>
    mem_zero ts inv hU (star_fixed s hU hg) (W := (U' * Cover.star ρ (g⁻¹ * γ * g) U).map (g • ·)) m
      (fun i j => act_mem_Lzero g (k i j)) (near γ one)
      ((mul_le_mul_of_nonneg_left (near_act g _) c0).trans_lt (near _ (gal_conj one g)))
      ((star_conj s one hg U).trans (star_eq inv g _))
  have g1 := gal_conj one h
  refine step h hh (step _ (g1 ▸ Γ.one_mem) ?_)
  generalize h⁻¹ * γ * h = g at g1
  have k := commutator_mem one g1
  have e := s.star_star (one ▸ Γ.one_mem : 𝒞.gal γ ∈ Γ) ((𝒞.mem_H.mp k).1 ▸ Γ.one_mem : 𝒞.gal (γ⁻¹ * (g⁻¹ * γ * g)) ∈ Γ) U
  rw [hU _ k, mul_inv_cancel_left] at e
  rw [e]
  exact m

theorem dual_eq (U U' : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)) (g : G) :
    Uᵀ * Cover.star (fun g => (ρ g⁻¹)ᵀ) g U'ᵀ = ((U' * Cover.star ρ g⁻¹ U).map (g • ·))ᵀ := by
  have mul : ∀ X Y : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬), (X * Y).map (g • ·) = X.map (g • ·) * Y.map (g • ·) :=
    fun X Y => map_mul (MulSemiringAction.toRingHom G (𝒞.Lam 𝒬) g).mapMatrix X Y
  have e₁ : (U.map (g⁻¹ • ·)).map (g • ·) = U := Matrix.ext fun i j => smul_inv_smul g (U i j)
  have e₂ : ((ρ g⁻¹).map (algebraMap ℚ_[p] (𝒞.Lam 𝒬))).map (g • ·) = (ρ g⁻¹).map (algebraMap ℚ_[p] (𝒞.Lam 𝒬)) :=
    Matrix.ext fun i j => act_rat g _
  unfold Cover.star
  rw [mul, mul, e₁, e₂, transpose_mul, transpose_mul, mul_assoc]
  rfl

end BasisAux

namespace Cover

open BasisAux

variable {𝒞 𝒬} (Γ ρ) in
structure IsBasis (η : ℝ) (U U' : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)) : Prop where
  inv : U * U' = 1
  fixed : ∀ σ ∈ 𝒞.H, star ρ σ U = U
  mem : ∀ h, 𝒞.gal h ∈ Γ → ∀ i j, (U' * star ρ h U) i j ∈ 𝒞.Lzero 𝒬
  near : ∀ σ, 𝒞.gal σ = 1 → ‖U' * star ρ σ U - 1‖ ≤ η

theorem exists_basis {η : ℝ} (pos : 0 < η) : ∃ n, ∀ (d : ℕ) (Γ : Subgroup (PadicAbsoluteGaloisGroup₃ p)) (ρ : G → Matrix (Fin d) (Fin d) ℚ_[p]),
    𝒞.IsSystem Γ n ρ → ∃ U U' : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬), IsBasis Γ ρ η U U' := by
  obtain ⟨γ, R, c, one, ts, solve⟩ := 𝒞.tateSen 𝒬
  have c1 := ts.one_le
  have c0 : 0 < c := by linarith
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (x := min η (1 / 2) / c ^ 4) (y := 𝐪) (by positivity) (inv_lt_one_of_one_lt₀ p1)
  rw [lt_div_iff₀' (by positivity), lt_min_iff] at hn
  have q0 : (0 : ℝ) ≤ 𝐪 ^ n := by positivity
  have up : ∀ {a b : ℕ}, a ≤ b → c ^ a * 𝐪 ^ n ≤ c ^ b * 𝐪 ^ n := fun le =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ c1 le) q0
  have u02 := up (a := 0) (b := 2) (by norm_num)
  have u24 := up (a := 2) (b := 4) (by norm_num)
  have u34 := up (a := 3) (b := 4) (by norm_num)
  rw [pow_zero, one_mul] at u02
  have lt2 : c ^ 2 * 𝐪 ^ n < 1 := by linarith [hn.2]
  refine ⟨n + 1, fun d Γ ρ s₁ => ?_⟩
  have s := s₁.mono (Nat.le_succ n)
  haveI : @CompleteSpace (Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)) PseudoMetricSpace.toUniformSpace := matComplete
  obtain ⟨U₀, n₀, f₀⟩ := s₁.exists_fixed 𝒬
  obtain ⟨U₀', i₀⟩ := BasisAux.exists_inv (n₀.trans_lt (u02.trans_lt lt2))
  have nG := near_star s le_rfl (u02.trans_lt lt2) n₀ i₀ one
  obtain ⟨M, hM, V, hV, nM, e⟩ := exists_descent_near (ts.matrix (d := Fin d)) solve.matrix mat_norm_one_le
    (U := U₀' * star ρ γ U₀) (mem_inf i₀ f₀ (star_fixed s f₀ (one ▸ Γ.one_mem)))
    ((mul_le_mul_of_nonneg_left nG (by positivity)).trans hn.2.le)
  have nU : ‖U₀ * M - 1‖ ≤ c ^ 2 * 𝐪 ^ n :=
    near_mul lt2.le (n₀.trans u02) (nM.trans (mul_le_mul_of_nonneg_left nG (by positivity)))
  obtain ⟨U', i⟩ := BasisAux.exists_inv (nU.trans_lt lt2)
  have f : ∀ σ ∈ 𝒞.H, star ρ σ (U₀ * M) = U₀ * M := fun σ hσ => by
    rw [Cover.star_mul, f₀ σ hσ]
    congr 1
    exact Matrix.ext fun i j => act_eq_of_mem (hM i j) ⟨σ, hσ⟩
  have eV : U' * star ρ γ (U₀ * M) = V := by
    have e' : star ρ γ (U₀ * M) = U₀ * M * V := by
      rw [mul_assoc, ← e, ← mul_assoc, ← mul_assoc, i₀, one_mul, Cover.star_mul]
      rfl
    rw [e', ← mul_assoc, mul_eq_one_comm.mp i, one_mul]
  refine ⟨U₀ * M, U', i, f, fun h hh => mem_all s one ts i f (eV ▸ hV) (fun σ hσ => ?_) hh,
    fun σ hσ => (near_star s u02 lt2 nU i hσ).trans (u24.trans hn.1.le)⟩
  refine (mul_le_mul_of_nonneg_left (near_star s u02 lt2 nU i hσ) c0.le).trans_lt ?_
  rw [← mul_assoc, ← pow_succ']
  linarith [hn.2]

theorem exists_compare : ∃ η, 0 < η ∧ η < 1 ∧ ∀ (d : ℕ) (Γ : Subgroup (PadicAbsoluteGaloisGroup₃ p)) (ρ : G → Matrix (Fin d) (Fin d) ℚ_[p])
    (U U' V V' : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)), IsBasis Γ ρ η U U' → IsBasis Γ ρ η V V' → ∀ i j, (U' * V) i j ∈ 𝒞.Lzero 𝒬 := by
  obtain ⟨γ, R, c, one, ts, -⟩ := 𝒞.tateSen 𝒬
  have c1 := ts.one_le
  have c0 : 0 < c := by linarith
  have lt : c * (2 * c)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  refine ⟨(2 * c)⁻¹, by positivity, inv_lt_one_of_one_lt₀ (by linarith), fun d Γ ρ U U' V V' hU hV => ?_⟩
  refine mem_zero ts hU.inv hU.fixed hV.fixed (hU.mem γ (one ▸ Γ.one_mem)) (hV.mem γ (one ▸ Γ.one_mem))
    ((mul_le_mul_of_nonneg_left (hU.near γ one) c0.le).trans_lt lt) ((mul_le_mul_of_nonneg_left (hV.near γ one) c0.le).trans_lt lt) ?_
  rw [← mul_assoc, hV.inv, one_mul]

variable {𝒞 𝒬 𝒬'} {η : ℝ} {U U' : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)}

theorem IsBasis.dual {n : ℕ} (s : 𝒞.IsSystem Γ n ρ) (h : IsBasis Γ ρ η U U') : IsBasis Γ (fun g => (ρ g⁻¹)ᵀ) η U'ᵀ Uᵀ := by
  have _ := s
  have inv : U'ᵀ * Uᵀ = 1 := by rw [← transpose_mul, h.inv, transpose_one]
  refine ⟨inv, fun σ hσ => ?_, fun g hg i j => ?_, fun σ hσ => ?_⟩
  · have e := dual_eq (ρ := ρ) U U' σ
    rw [h.fixed _ (inv_mem hσ), mul_eq_one_comm.mp h.inv, Matrix.map_one _ (smul_zero σ) (smul_one σ), transpose_one] at e
    have e' := congrArg (U'ᵀ * ·) e
    simpa only [← mul_assoc, inv, one_mul, mul_one] using e'
  · rw [dual_eq]
    exact act_mem_Lzero g (h.mem g⁻¹ (by rw [map_inv]; exact inv_mem hg) j i)
  · rw [dual_eq]
    exact near_transpose.trans ((near_act σ _).trans (h.near _ (by rw [map_inv, hσ, inv_one])))

theorem IsBasis.map (h : IsBasis Γ ρ η U U') {Φ : 𝒞.Lam 𝒬 →ₐ[ℚ_[p]] 𝒞.Lam 𝒬'} (le : ∀ m, ‖Φ m‖ ≤ ‖m‖)
    (comm : ∀ (g : G) m, Φ (g • m) = g • Φ m) (mem : ∀ m ∈ 𝒞.Lzero 𝒬, Φ m ∈ 𝒞.Lzero 𝒬') : IsBasis Γ ρ η (U.map Φ) (U'.map Φ) := by
  have st : ∀ g, star ρ g (U.map Φ) = (star ρ g U).map Φ := fun g => by
    unfold star
    rw [Matrix.map_mul]
    congr 1
    · exact Matrix.ext fun i j => (Φ.commutes _).symm
    · exact Matrix.ext fun i j => (comm g _).symm
  refine ⟨?_, fun σ hσ => by rw [st, h.fixed σ hσ], fun g hg i j => ?_, fun σ hσ => ?_⟩
  · rw [← Matrix.map_mul, h.inv, Matrix.map_one _ (map_zero Φ) (map_one Φ)]
  · rw [st, ← Matrix.map_mul]
    exact mem _ (h.mem g hg i j)
  · rw [st, ← Matrix.map_mul]
    exact (near_map (Φ : 𝒞.Lam 𝒬 →+* 𝒞.Lam 𝒬') le _).trans (h.near σ hσ)

end Cover

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
