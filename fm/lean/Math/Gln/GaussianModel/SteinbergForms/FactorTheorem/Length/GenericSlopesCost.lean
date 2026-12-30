import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.DensityTheorem
import Gln.GaussianModel.SteinbergRankThree.Labels.SlowlyVaryingFunctions

noncomputable section
namespace SteinbergForms.Length
open Filter Topology SteinbergRankThree.Half Set Matrix Function
open scoped MatrixGroups NNReal

section
variable [SteinbergRankThree.Datum] {m : ℕ} {z : Hs m} {h : MatrixEntryIndex₃ m} {r : ℝ} {P : Type} [Leaf P] {R : ℕ} {u : ℝ → P → ℝ}

theorem indep_of_beside (b : h ∈ beside z) : LinearIndependent ℚ_[ℓ] (h *ᵥ z.vec) := Fintype.linearIndependent_iff.2 fun a e =>
  congrFun (show a = 0 by simpa [rowAt_apply, e] using b.2 a)

theorem mem_beside_of_mem_atop (o : h ∈ overStandardVertex z ℓ) : h ∈ beside z := ⟨o.1, fun a => (o.2 a).symm ▸ le_mul_of_one_le_left (norm_nonneg _) one_lt_l.le⟩

theorem rowAt_single (h : MatrixEntryIndex₃ m) (i) : rowAt z h (Pi.single i 1) = (h *ᵥ z.vec) i := by simp [rowAt_apply, Pi.single_apply]

theorem norm_form_ray (b : h ∈ beside z) (a) : ‖(ray (h *ᵥ z.vec)).form a‖ = ‖rowAt z h a‖ / ‖rowAt z h (Pi.single (.last m) 1)‖ := by
  rw [form_ray (indep_of_beside b), rowAt_single, inv_mul_eq_div, norm_div, rowAt_apply]

theorem mem_region_of_form {f : (Fin (m + 1) → ℚ_[ℓ]) → ℝ} {A B : ℝ} (e : ∀ a, ‖z.form a‖ = f a / f (Pi.single (.last m) 1)) (pB : 0 ≤ B)
    (hA : ∀ a, f a ≤ ‖a‖ * A) (hB : ∀ a, ‖a‖ ≤ B * f a) (l : A * B ≤ ℓ ^ R) : z ∈ region (Hs m) R := by
  have a (i) : f (Pi.single i 1) ≤ A := by simpa [Pi.norm_single] using hA (Pi.single i 1)
  have b : 1 ≤ B * f (Pi.single (.last m) 1) := by simpa [Pi.norm_single] using hB (Pi.single (.last m) 1)
  have p := pos_of_mul_pos_right (one_pos.trans_le b) pB
  refine mem_region_iff_height.2 (Hs.height_le_iff.2 ⟨fun i => (?_ : ‖z.vec i‖ ≤ ℓ ^ R), fun x => (?_ : ‖x‖ ≤ ℓ ^ R * ‖z.form x‖)⟩) <;> grw [← l]
  · rw [← Hs.form_single, e, div_le_iff₀ p]; nlinarith [a i, a (.last m)]
  · rw [e, ← mul_div_assoc, le_div_iff₀ p]; nlinarith [hB x, a (.last m), norm_nonneg x]

theorem ray_mem_two (v : z ∈ region (Hs m) 0) (b : h ∈ beside z) : ray (h *ᵥ z.vec) ∈ region (Hs m) 2 :=
  mem_region_of_form (norm_form_ray b) l_pos.le (norm_rowAt_le v b.1) b.2 (sq _).ge

theorem ray_mem_zero (o : h ∈ overStandardVertex z ℓ) : ray (h *ᵥ z.vec) ∈ region (Hs m) 0 :=
  mem_region_of_form (A := 1) (norm_form_ray (mem_beside_of_mem_atop o)) zero_le_one (by simp [o.2]) (by simp [o.2]) (by simp)

theorem ray_mul {g} (b : h ∈ beside z) (b' : up g * h ∈ beside z) : ray ((up g * h) *ᵥ z.vec) = g • ray (h *ᵥ z.vec) := by
  ext i
  rw [vec_ray (indep_of_beside b'), Hs.vec_smul, Hs.factor, ← rowAt_single, ← rowAt_single]
  simp only [form_ray (indep_of_beside b), ← rowAt_apply, rowAt_mul, single_one_vecMul, inv_mul_eq_div]
  exact (div_div_div_cancel_right₀ ((indep_of_beside b).ne_zero _) ..).symm

theorem exists_ray_eq (z : Hs m) {y} (v : y ∈ region (Hs m) 0) : ∃ h ∈ overStandardVertex z 1, ray (h *ᵥ z.vec) = y := by
  have e : (of fun i j => if j = .last m then y.vec i else 0) *ᵥ z.vec = y.vec := by ext; simp [mulVec, dotProduct]
  exact ⟨_, ⟨fun i j => by rw [of_apply]; split <;> simp [norm_vec v], fun a => by rw [rowAt, e]; exact norm_form v a⟩, (congrArg ray e).trans (ray_vec y)⟩

theorem mem_of_steps (H : Submonoid (GL (Fin (m + 1)) ℚ_[ℓ])) (k : ∀ g, Bdd 1 g → (∀ z ∈ region (Hs m) 0, g • z ∈ region (Hs m) 1) → g ∈ H) (g) : g ∈ H := by
  have one := one_lt_l.le
  have k (g : GL _ _) (A B : ℝ) (a : A ≤ ℓ) (b : B ≤ ℓ) (l : A * B ≤ ℓ ^ 1) (h : ∀ i j, ‖g.1 i j‖ ≤ A ∧ ‖g⁻¹.1 i j‖ ≤ B) : g ∈ H :=
    k g (fun i j => by simpa using And.intro ((h i j).1.trans a) ((h i j).2.trans b)) fun z v => mem_region_of_form (f := (‖· ᵥ* g.1‖))
      (fun a => by simp [Hs.form_smul, Hs.factor, norm_form v, inv_mul_eq_div, row_def]) ((norm_nonneg _).trans (h 0 0).2)
      (norm_vecMul_le fun i j => (h i j).1) (fun a => by simpa [mul_comm] using norm_vecMul_le (fun i j => (h i j).2) (a ᵥ* g.1)) l
  let H' : Subgroup (GL (Fin (m + 1)) ℚ_[ℓ]) := ⟨⟨⟨{g | g ∈ H ∧ g⁻¹ ∈ H}, fun a b => ⟨mul_mem a.1 b.1, mul_mem b.2 a.2⟩⟩, H.one_mem, H.one_mem⟩, And.symm⟩
  have k (g : GL _ _) (h : ∀ i j, ‖g.1 i j‖ ≤ 1 ∧ ‖g⁻¹.1 i j‖ ≤ ℓ) : g ∈ H' :=
    ⟨k g 1 ℓ one le_rfl (by simp) h, k g⁻¹ ℓ 1 le_rfl one (by simp) fun i j => (h i j).symm⟩
  let D : (Fin (m + 1) → ℚ_[ℓ]ˣ) →* GL _ _ := .mk' Length.diag fun _ _ => Units.ext (diagonal_mul_diagonal ..).symm
  have d (x) : D x ∈ H' := by
    have (i) (x : ℚ_[ℓ]ˣ) (a : ‖x.1‖ ≤ 1) (b : ‖x.1‖⁻¹ ≤ ℓ) : x ∈ (H'.comap D).comap (.mulSingle (fun _ : Fin (m + 1) => ℚ_[ℓ]ˣ) i) := k _ fun j j' => by
      change ‖diagonal _ j j'‖ ≤ 1 ∧ ‖diagonal _ j j'‖ ≤ ℓ
      simp only [diagonal_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_apply]; split_ifs <;> simp [a, b, one]
    refine Subgroup.pi_mem_of_mulSingle_mem (H := H'.comap D) x fun i => ?_
    have n : ‖(x i / ellUnit ^ (x i).1.valuation).1‖ = 1 := by simp [Padic.norm_eq_zpow_neg_valuation (x i).ne_zero, (zpow_pos l_pos _).ne']
    simpa using mul_mem (this i _ n.le (by rwa [n, inv_one])) (zpow_mem (this i ellUnit Padic.norm_p_lt_one.le (by simp)) (x i).1.valuation)
  obtain ⟨g', h, e⟩ : ∃ g' ∈ H', g'.1 = g.1 := by
    refine diagonal_transvection_induction_of_det_ne_zero (fun M => ∃ g ∈ H', g.1 = M) _ g.det_ne_zero (fun x n => ?_) (fun ⟨i, j, n, c⟩ => ?_)
      fun _ _ _ _ ⟨_, a, e⟩ ⟨_, b, f⟩ => ⟨_, mul_mem a b, congr($e * $f)⟩
    · exact ⟨_, d fun i => .mk0 (x i) fun e => n (det_diagonal.trans (Finset.prod_eq_zero (Finset.mem_univ i) e)), rfl⟩
    obtain rfl | z := eq_or_ne c 0
    · exact ⟨1, one_mem _, by simp⟩
    have b (x : ℚ_[ℓ]) (l : ‖x‖ ≤ 1) (a b) : ‖transvection i j x a b‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max ..).trans <| by
      simp only [one_apply, single_apply]; split_ifs <;> simp [l]
    refine ⟨_, mul_mem (mul_mem (d (Pi.mulSingle i (.mk0 c z))) (k ⟨transvection i j 1, transvection i j (-1), by simp [transvection_mul_transvection_same _ _ n],
      by simp [transvection_mul_transvection_same _ _ n]⟩ fun _ _ => ⟨b _ (by simp) _ _, (b _ (by simp) _ _).trans one⟩)) (d (Pi.mulSingle i (.mk0 c z)⁻¹)), ?_⟩
    change Matrix.diagonal (α := ℚ_[ℓ]) _ * transvection i j (1 : ℚ_[ℓ]) * Matrix.diagonal (α := ℚ_[ℓ]) _ = transvection i j c
    ext a b; simp only [mul_diagonal, diagonal_mul, transvection, Matrix.add_apply, one_apply, single_apply, Pi.mulSingle_apply]
    clear * - n z; split_ifs <;> first | omega | simp [z]
  exact Units.ext e ▸ h.1

theorem exists_generic {z : P} (v : z ∈ region P R) {p : P → Prop} (h : ∀ᶠ z in SteinbergRankThree.generic P, p z) : ∃ z ∈ region P R, p z := by
  let l : Filter P := .comk (fun s => ∀ z, ∀ r > 0, ∃ y ∈ SteinbergRankThree.Half.disc z r, ∃ r > 0, ∀ x ∈ SteinbergRankThree.Half.disc y r, x ∉ s) (fun z _ _ => ⟨z, by simp, 1, by simp⟩)
    (fun _ h _ s z r p => let ⟨y, a, r, p, h⟩ := h z r p; ⟨y, a, r, p, fun x d k => h x d (s k)⟩) fun _ h _ k z r p => by
      obtain ⟨y, a, s, q, h⟩ := h z r p
      obtain ⟨x, b, t, q', k⟩ := k y _ (lt_min p q)
      exact ⟨x, disc_trans (disc_mono inf_le_left b) a, _, lt_min q q', fun w d =>
        not_or.2 ⟨h w (disc_trans (disc_mono inf_le_left d) (disc_mono inf_le_right b)), k w (disc_mono inf_le_right d)⟩⟩
  have le : l ≤ SteinbergRankThree.generic P := le_iInf₂ fun s h => le_principal_iff.2 fun z r p => by
    obtain ⟨𝕜, k⟩ := (Coef.eventually_has z).exists
    obtain ⟨y, a, -, r, p, s⟩ := h 𝕜 z k r p
    exact ⟨y, a, r, p, fun _ d => not_not.2 (s d)⟩
  obtain ⟨r, q, s⟩ := exists_radius z
  obtain ⟨y, d, _, _, k⟩ := le h z r q
  exact ⟨y, disc_subset_region v s d, not_not.1 (k y (by simp))⟩

theorem IsSuper.exists_rational {κ ε : ℝ} (h : IsSuper (region P (R + 1)) u) (low : ∀ z ∈ region P R, ∀ θ ≥ 0, κ * θ ≤ u θ z) {z : P} (v : z ∈ region P R) {𝕜 : Coef}
    (hz : 𝕜.Has z) {r : ℝ≥0} (p : 0 < r) (big : ∀ θ ≥ 0, ∃ δ > 0, ∀ y ∈ SteinbergRankThree.Half.disc z r, 𝕜.Has y → y ∈ region P R → ∀ x ∈ SteinbergRankThree.Half.disc y δ,
      x ∈ region P R → (κ + ε) * θ ≤ u θ x) : ∀ y ∈ region P R, ∀ θ ≥ 0, (κ + ε / 2 ^ Fintype.card (Var P)) * θ ≤ u θ y := by
  have lim := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := ‖(ℓ : Cl)‖₊) norm_l_lt
  obtain ⟨e, l, s⟩ := ((lim.eventually_lt_const p).and (((lim.mul_const (ℓ : ℝ≥0)).mul_const (height z)).eventually_lt_const (u := 1) (by simp))).exists
  let φ (x : Var P → Cl) : P := pointAt fun v => coord z v + ℓ ^ e * x v
  have hφ (x) (l : ∀ v, ‖x v‖ ≤ ℓ) : φ x ∈ region P R ∧ ∀ v, coord (φ x) v = coord z v + ℓ ^ e * x v := by
    obtain ⟨y, d, f⟩ := exists_mem_disc s (x := fun v => ℓ ^ e * x v) fun v => by rw [nnnorm_mul, nnnorm_pow]; gcongr; exact l v
    simpa [φ, ← f] using disc_subset_region v s d
  refine fun y => h.identity v (pow_pos (nnnorm_pos.2 l_ne) e) fun y d _ θ t => ?_
  obtain ⟨δ, q, big⟩ := big θ t
  obtain ⟨J, lJ⟩ := (lim.eventually_lt_const q).exists
  convert h.remez (a := (κ + ε) * θ) (x := fun v => (coord y v - coord z v) / ℓ ^ e) t J φ (fun T x l r => ⟨fun t k => region_mono R.le_succ (hφ _ (l t k)).1, fun v =>
    (RatOn.add (.const _) (.mul (.const _) (r v))).congr fun t k => ((hφ _ (l t k)).2 v).symm⟩) (fun x l => low _ (hφ x l).1 θ t) (fun k x lx => ?_)
    (fun v => by rw [norm_div, norm_pow]; exact div_le_one_of_le₀ (d v) (by positivity)) using 1
  · ring
  · simp [φ, mul_div_cancel₀ _ (pow_ne_zero _ l_ne)]
  have a := hφ (k ·) fun _ => (norm_nat_le _).trans one_lt_l.le
  have b := hφ (fun v => k v + ℓ ^ J * x v) fun v => (ultrametric_norm_add_le₇ (norm_nat_le _) (by grw [norm_mul, norm_pow, lx, norm_nat_le]; simp)).trans one_lt_l.le
  have nat (k : ℕ) : ‖(k : Cl)‖₊ ≤ 1 := norm_nat_le k
  refine big _ (fun v => by grw [a.2, add_sub_cancel_left, nnnorm_mul, nat (k v), nnnorm_pow, l, mul_one])
    (fun v => a.2 v ▸ add_mem (hz v) (mul_mem (pow_mem (natCast_mem ..) _) (natCast_mem ..))) a.1 _ (fun v => ?_) b.1
  grw [a.2, b.2, add_sub_add_left_eq_sub, ← mul_sub, add_sub_cancel_left, ← Nat.cast_pow, nnnorm_mul, nat, nnnorm_mul, show ‖x v‖₊ ≤ 1 from lx v, nnnorm_pow, lJ]; simp

end

variable [Datum] {R : ℕ} {C ε θ κ : ℝ} {V : ℝ → Set G} {z : Hs₂} {r : Fin 2 → ℝ} {u : G → LocalGL₂ → ℝ → Hs₂ → ℝ}

theorem exists_vertex₂ : (region Hs₂ 0).Nonempty := let ⟨z, v⟩ := Lam.exists_vertex (m := m); ⟨fun _ => z, mem_region_pi.2 fun _ => v⟩

theorem mulSingle_smul_eq (j a) (z : Hs₂) : (Pi.mulSingle j a : LocalGL₂) • z = update z j (a • z j) := by ext1 i; by_cases e : i = j <;> simp [e]

namespace IsLaminationLengthCost
variable (c : IsLaminationLengthCost (R + 2) C V r u)
include c

theorem spread_leaf {g h} (low : ∀ z ∈ region Hs₂ 0, ∀ θ ≥ 0, κ * θ ≤ u g h θ z) : ∀ z ∈ region Hs₂ (R + 1), ∀ θ ≥ 0, κ * θ ≤ u g h θ z := fun _ =>
  let ⟨y, v⟩ := exists_vertex₂
  let ⟨_, p, s⟩ := exists_radius y
  (c.super g h).identity (region_mono bot_le v) p fun x d _ => low x (disc_subset_region v s d)

theorem spread_all {g h} (low : ∀ z ∈ region Hs₂ 0, ∀ θ ≥ 0, κ * θ ≤ u g h θ z) (g' h') : ∀ z ∈ region Hs₂ 0, ∀ θ ≥ 0, κ * θ ≤ u g' h' θ z := by
  let Low (h) := ∀ z ∈ region Hs₂ 0, ∀ θ ≥ 0, κ * θ ≤ u g h θ z
  have step (j a) : ∀ h, Low h → Low (h * Pi.mulSingle j a) := by
    refine mem_of_steps ⟨⟨{a | ∀ h, Low h → Low (h * Pi.mulSingle j a)}, fun a b h l => by simpa [Pi.mulSingle_mul, mul_assoc] using b _ (a h l)⟩, by simp⟩
      (fun a b k h l z v => ?_) a
    have v' : (Pi.mulSingle j a : LocalGL₂) • z ∈ region Hs₂ 1 := by
      rw [mulSingle_smul_eq]; rw [mem_region_pi] at v ⊢
      exact (forall_update_iff z fun _ y => y ∈ region _ 1).2 ⟨k _ (v j), fun i _ => region_mono bot_le (v i)⟩
    refine (c.super _ _).mul_le (B := C * r j) (region_mono bot_le v) ((eventually_ge_atTop 0).mono fun θ t => ?_).frequently
    linarith [c.spread_leaf l _ (region_mono (by omega) v') θ t, abs_le.1 (c.frame j g h b z (region_mono bot_le v) (region_mono (by omega) v') θ t)]
  have all (a) : Low (h * a) := by convert step 1 (a 1) _ (step 0 (a 0) h low) using 1; ext1 j; fin_cases j <;> simp
  refine fun z v θ t => le_of_forall_pos_le_add fun δ p => ?_
  obtain ⟨ε, p, l⟩ := exists_pos_mul_lt p θ
  obtain ⟨γ, k⟩ := Γ.denseRange_toG.mem_nhds (Continuous.tendsto' (f := fun x => g'⁻¹ * (x * g)) (by fun_prop) (g' * g⁻¹) 1 (by simp) (c.nhds ε p))
  have := c.continuous g' h' ε p _ k z (region_mono bot_le v) θ t
  have e := c.invariant γ g (h * (h⁻¹ * ((unitMat γ.1)⁻¹ * h'))) z (region_mono bot_le v) θ t
  have e := e ▸ all _ z v θ t
  simp only [mul_inv_cancel_left] at this e; linarith [abs_le.1 this]

theorem le_leastRate : κ ≤ leastRate u ↔ ∀ z ∈ region Hs₂ 0, ∀ θ ≥ 0, κ * θ ≤ u 1 1 θ z := by
  have := exists_vertex₂.to_subtype
  rw [leastRate, le_ciInf_iff ⟨0, forall_mem_range.2 fun z : region Hs₂ 0 => (c.super 1 1).rate_nonneg (region_mono bot_le z.2)⟩, Subtype.forall]
  exact forall₂_congr fun z v => (c.super 1 1).le_rate (region_mono bot_le v)

theorem mul_le (g h) (m : z ∈ region Hs₂ (R + 1)) (t : 0 ≤ θ) : leastRate u * θ ≤ u g h θ z :=
  c.spread_leaf (c.spread_all (c.le_leastRate.1 le_rfl) g h) z m θ t

theorem exists_slow (t : 0 ≤ θ) (p : 0 < ε) : ∃ δ > 0, ∀ g h, ∀ y ∈ region Hs₂ (R + 1), ∀ x ∈ SteinbergRankThree.Half.disc y δ, x ∈ region Hs₂ (R + 1) →
    |u g h θ x - u g h θ y| ≤ ε * θ := by
  obtain ⟨η, p, l⟩ := exists_pos_mul_lt p C
  obtain ⟨j, k⟩ := Finite.exists_min fun j => (ℓ : ℝ≥0) ^ (-C - θ / (η * r j))
  refine ⟨_, NNReal.rpow_pos (p := -C - θ / (η * r j)) ell_pos, fun g h y v x d v' => ?_⟩
  refine (c.slow g h y (region_mono (by omega) v) x (region_mono (by omega) v') θ t η p fun i => Fin.lastCases ?_ fun a => (d ⟨i, a⟩).trans (k i)).trans (by gcongr)
  simp; positivity

theorem eventually_le (g h) (p : 0 < ε) : ∀ᶠ z in SteinbergRankThree.generic Hs₂, z ∈ region Hs₂ (R + 1) → rate (u g h · z) ≤ leastRate u + ε := by
  refine mem_iInf_of_mem _ (mem_iInf_of_mem (fun 𝕜 z hz ρ q => by_contra fun n => ?_) (mem_principal_self _))
  have v : z ∈ region Hs₂ (R + 1) := by_contra fun o => let ⟨δ, p, s⟩ := exists_radius z; n ⟨z, by simp, hz, δ, p, fun y d v =>
    (o (by rwa [mem_region_iff_height, ← height_eq_of_mem_disc s d, ← mem_region_iff_height])).elim⟩
  have p' : 0 < ε / 3 := by positivity
  have := (c.super g h).exists_rational (ε := ε / 3) (fun z v θ => c.mul_le g h v) v hz q fun θ t => (c.exists_slow t p').imp fun δ k =>
    ⟨k.1, fun y d hy vy x e vx => not_lt.1 fun l => n ⟨y, d, hy, δ, k.1, fun w f vw => (lt_of_mul_lt_mul_right (by
      linarith [abs_le.1 (k.2 g h y vy x e vx), abs_le.1 (k.2 g h y vy w f vw), ((c.super g h).le_rate (region_mono (by omega) vw)).1 le_rfl θ t]) t).le⟩⟩
  exact (c.le_leastRate.2 (c.spread_all (fun z v => this z (region_mono bot_le v)) 1 1)).not_gt (lt_add_of_pos_right _ (by positivity))

theorem isTest (v : z ∈ region Hs₂ 0) (S : Finset G) : IsTest z ((S.card + 1) * C) r fun y θ h => ∑ g ∈ S, u g y θ fun j => ray (h j *ᵥ (z j).vec) := by
  rw [mem_region_pi] at v
  have zero {h : Fin 2 → MatrixEntryIndex₃ m} (o : ∀ j, h j ∈ overStandardVertex (z j) ℓ) {R} : (fun j => ray (h j *ᵥ (z j).vec)) ∈ region Hs₂ R :=
    region_mono bot_le (mem_region_pi.2 fun j => ray_mem_zero (o j))
  have two {h : Fin 2 → MatrixEntryIndex₃ m} (o : ∀ j, h j ∈ beside (z j)) : (fun j => ray (h j *ᵥ (z j).vec)) ∈ region Hs₂ (R + 2) :=
    region_mono (by omega) (mem_region_pi.2 fun j => ray_mem_two (v j) (o j))
  have upd (h : Fin 2 → MatrixEntryIndex₃ m) (j k) : (fun i => ray (update h j k i *ᵥ (z i).vec)) = update (fun i => ray (h i *ᵥ (z i).vec)) j (ray (k *ᵥ (z j).vec)) :=
    funext (apply_update (fun i (k : MatrixEntryIndex₃ m) => ray (k *ᵥ (z i).vec)) h j k)
  have sum {f f' : G → ℝ} {x} (l : ∀ g, |f g - f' g| ≤ x) : ∑ g ∈ S, f g ≤ ∑ g ∈ S, f' g + (S.card + 1) * x := by
    have := S.sum_le_card_nsmul _ _ fun g _ => (abs_le.1 (l g)).2
    rw [Finset.sum_sub_distrib, nsmul_eq_mul] at this; linarith [(abs_nonneg _).trans (l 1)]
  refine ⟨v, c.pos, fun y => (IsSuper.sum S (c.super · y)).pull _ (fun _ => two) fun T x k ⟨j, a⟩ => ratOn_ray (fun t m => indep_of_beside (k.mem t m j))
    (fun a => .sum (s := .univ) fun b => (k.rat ⟨j, a, b⟩).mul (.const ((z j).vec b))) _, fun j x y => ?_, fun j y a b θ t h o => ?_, fun j y a b θ t h o k ok s => ?_, fun y θ t η p h l => ?_⟩
  · have : (Pi.mulSingle j (.scalar _ x) : LocalGL₂) = fun i => .scalar _ ((Pi.mulSingle j x : Fin 2 → _) i) := by ext1 i; by_cases e : i = j <;> simp [e]
    simp only [this, c.scalar]
  · simp only [c.vertex j _ y b _ (zero fun j => over_subset (o j)) θ t, mulSingle_smul_eq, upd,
      ray_mul (subset_beside (o j)) (subset_beside (b.up_mul_mem_atop (v j) (o j)))]
  · refine (exists_ray_eq (z j) (ray_mem_zero ok)).imp fun k' e => ⟨e.1, ?_⟩
    have v₀ := zero (R := R + 2) ((forall_update_iff h fun j k => k ∈ overStandardVertex (z j) ℓ).2 ⟨ok, fun i _ => over_subset (o i)⟩)
    have v₂ := two ((forall_update_iff h fun j k => k ∈ beside (z j)).2 ⟨s, fun i _ => subset_beside (o i)⟩)
    simp only [upd, e.2, ray_mul (mem_beside_of_mem_atop ok) s, mul_assoc] at v₀ v₂ ⊢
    exact sum fun g => by simpa [mulSingle_smul_eq] using c.frame j g y b _ v₀ (by simpa only [mulSingle_smul_eq, update_idem, update_self]) θ t
  have one := c.one_le
  have l (j a b) := (l j a b).trans_le (Real.rpow_le_rpow_of_exponent_le (z := -C - θ / (η * r j)) one_lt_l.le (by nlinarith [S.card.cast_nonneg (α := ℝ)]))
  have o (j) : h j ∈ overStandardVertex (z j) 1 := polydisc_subset (v j) (ρ := -C - θ / (η * r j)) (by linarith [div_nonneg t (mul_pos p (c.pos j)).le]) fun w => l j w.1 w.2
  simp only [mul_assoc _ C, mul_assoc _ (C * η), Pi.one_apply, one_mulVec, ray_vec]
  refine sum fun g => (abs_sub_comm ..).trans_le (c.slow g y z (region_mono bot_le (mem_region_pi.2 v)) _ (zero fun j => over_subset (o j)) θ t η p fun j k => ?_)
  have n : ‖(h j *ᵥ (z j).vec) (.last m)‖ = 1 := by rw [← rowAt_single, (o j).2, Pi.norm_single, norm_one]
  have d := norm_mulVec_le (v j) fun a b => (l j a b).le
  simp only [sub_mulVec, one_mulVec, Pi.sub_apply] at d
  rw [vec_ray (indep_of_beside (subset_beside (o j))), inv_mul_eq_div, div_sub' (norm_ne_zero_iff.1 (by simp [n])), norm_div, n, div_one]
  convert ultrametric_norm_sub_le₇ (d k) (y := ((h j *ᵥ (z j).vec) (.last m) - 1) * (z j).vec k) (by simpa [norm_vec (v j)] using d (.last m)) using 2; ring

end IsLaminationLengthCost

variable {H : Type*} {f : H → G}

theorem neBot_typical (d : DenseRange fun p : Γ × H => (Γ.toG p.1 * f p.2, Γ.toSL p.1)) : (typical.comap f).NeBot :=
  comap_neBot fun _ ⟨_, o, e, k⟩ => let ⟨p, m⟩ := d.exists_mem_open o e.nonempty; ⟨p.2, k _ _ m⟩

theorem exists_cover (d : DenseRange fun p : Γ × H => (Γ.toG p.1 * f p.2, Γ.toSL p.1)) (n : ∀ g v, ∃ v', g * f v' = f v * g) {O : Set (G × LocalSL)} (o : IsOpen O)
    (e : O.Nonempty) : ∃ S : Finset H, ∀ g s, ∃ v ∈ S, ∃ γ, (Γ.toG γ * (g * f v), Γ.toSL γ * s) ∈ O := by
  obtain ⟨A, B, a, b, k⟩ := IsLattice.cocompact₂ Γ.toG Γ.toSL
  obtain ⟨S, cov⟩ := (a.prod b).elim_finite_subcover (fun v => ⋃ γ, (fun y : G × LocalSL => (Γ.toG γ * (y.1 * f v), Γ.toSL γ * y.2)) ⁻¹' O)
    (fun _ => isOpen_iUnion fun _ => o.preimage (by fun_prop)) fun y _ => by
      obtain ⟨p, m⟩ := d.exists_mem_open (o.preimage (continuous_mul_const y)) (e.preimage (mul_right_surjective y))
      obtain ⟨v, e⟩ := n y.1 p.2
      exact mem_iUnion₂.2 ⟨v, p.1, by rw [mem_preimage, e, ← mul_assoc]; exact m⟩
  refine ⟨S, fun g s => ?_⟩
  obtain ⟨δ, m⟩ := k g s
  obtain ⟨v, mv, m⟩ := mem_iUnion₂.1 (@cov (_, _) m)
  obtain ⟨γ, m⟩ := mem_iUnion.1 m
  exact ⟨v, mv, γ * δ, by simpa only [mem_preimage, map_mul, mul_assoc] using m⟩

theorem exists_cover_typical (d : DenseRange fun p : Γ × H => (Γ.toG p.1 * f p.2, Γ.toSL p.1)) (n : ∀ g v, ∃ v', g * f v' = f v * g) {S : Set G} :
    S ∈ typical → ∃ s : Finset H, ∀ g, ∃ v ∈ s, g * f v ∈ S
  | ⟨_, o, e, k⟩ => (exists_cover d n o e.nonempty).imp fun _ h g => let ⟨v, m, γ, h⟩ := h g 1; ⟨v, m, k γ _ (by simpa using h)⟩

theorem eventually_typical {I : Type*} {𝒰 : Ultrafilter I} {r : I → _} {u : I → _} {z : I → Hs₂} (c : ∀ᶠ i in 𝒰, IsLaminationLengthCost (R + 2) C V (r i) (u i))
    (v : ∀ i, z i ∈ region Hs₂ 0) (p : 0 < ε) : ∀ᶠ g in typical, ∀ᶠ i in 𝒰, rate (u i g 1 · (z i)) ≤ leastRate (u i) + ε := by
  classical
  obtain ⟨_, c₀⟩ := c.exists
  have v' (i) {R} : z i ∈ region Hs₂ R := region_mono bot_le (v i)
  let B := {y : G × LocalSL | ∀ᶠ i in 𝒰, ∀ θ ≥ 0, (leastRate (u i) + ε) * θ ≤ u i y.1 (fun j => (y.2 j).toGL) θ (z i)}
  have gl (γ : Γ) (s : LocalSL) : (fun j => ((Γ.toSL γ * s) j).toGL) = unitMat γ.1 * fun j => (s j).toGL := by ext1; simp [Γ.toGL_toSL]
  refine ⟨(closure B)ᶜ, isClosed_closure.isOpen_compl, interior_eq_empty_iff_dense_compl.1 (eq_empty_of_forall_notMem fun y m => ?_), fun γ g n =>
    (Ultrafilter.eventually_not.2 fun h => n (subset_closure ?_)).mono fun _ => not_lt.1⟩
  swap
  · filter_upwards [c, h] with i c l θ t
    rw [← mul_one (Γ.toSL γ), gl, c.invariant γ _ _ _ (v' i) θ t]
    simpa [Pi.one_def] using ((c.super g 1).le_rate (v' i)).1 l.le θ t
  obtain ⟨O, nO, sub, cpt⟩ := local_compact_nhds (mem_interior_iff_mem_nhds.1 m)
  obtain ⟨S, cov⟩ := exists_cover (f := id) (Dense.mono (range_subset_iff.2 fun x => ⟨(x.2, (Γ.toG x.2)⁻¹ * x.1), by simp [Prod.map]⟩)
    (denseRange_id.prodMap Γ.denseRange_toSL)) (fun g v => mul_left_surjective ..) isOpen_interior ⟨y, mem_interior_iff_mem_nhds.2 nO⟩
  have p' : 0 < ε / 3 := by positivity
  obtain ⟨W, nW, den⟩ := density SteinbergForms.m (C := (S.card + 1) * C) (by have := c₀.one_le; positivity) p'
  have nh := prod_mem_nhds (c₀.nhds _ p') nW
  obtain ⟨A, net⟩ := cpt.elim_finite_subcover (fun b : B => (·⁻¹ * b.1) ⁻¹' interior (V (ε / 3) ×ˢ W)) (fun _ => isOpen_interior.preimage (by fun_prop)) fun x m =>
    let ⟨b, k, m⟩ := mem_closure_iff_nhds.1 (sub m) _ ((continuous_const_mul x⁻¹).tendsto' x 1 (by simp) (interior_mem_nhds.2 nh))
    mem_iUnion.2 ⟨⟨b, m⟩, k⟩
  obtain ⟨i, c, bad⟩ := (c.and (A.eventually_all.2 fun b _ => b.2)).exists
  obtain ⟨δ, pδ, lδ⟩ := exists_pos_mul_lt p' (S.card : ℝ)
  obtain ⟨x, vx, good⟩ := exists_generic (v i) (S.eventually_all.2 fun g _ => c.eventually_le g 1 pδ)
  choose h o e using fun j => exists_ray_eq (z i j) (mem_region_pi.1 vx j)
  have low := den (S.card * leastRate (u i) + 2 * ε / 3) (c.isTest (v i) S) (fun s => ?_) 1 h o
  · simp only [e] at low
    have a := ge_of_tendsto (tendsto_finsetSum S fun g _ => (c.super g 1).tendsto_rate (region_mono bot_le vx))
      ((eventually_gt_atTop 0).mono fun θ t => ((le_div_iff₀ t).2 (low θ t.le)).trans_eq (Finset.sum_div ..))
    have b := S.sum_le_card_nsmul _ _ fun g m => good g m (region_mono bot_le vx)
    rw [nsmul_eq_mul] at b; linarith
  obtain ⟨g, mg, γ, k⟩ := cov 1 s
  obtain ⟨b, mb, k⟩ := mem_iUnion₂.1 (net (interior_subset k))
  obtain ⟨w, k, e⟩ : ∃ w ∈ V (ε / 3) ×ˢ W, b.1 = (Γ.toG γ * g * w.1, Γ.toSL γ * (s * w.2)) := ⟨_, interior_subset k, by simp [mul_assoc]⟩
  refine ⟨w.2, k.2, fun θ t => ?_⟩
  have a := bad b mb θ t
  have d := c.continuous (Γ.toG γ * g) (unitMat γ.1 * fun j => (s j * w.2 j).toGL) _ p' _ k.1 _ (v' i) θ t
  have f := S.single_le_sum (fun g _ => sub_nonneg.2 (c.mul_le g (fun j => (s j * w.2 j).toGL) (v' i) t)) mg
  rw [e, gl] at a; rw [c.invariant γ _ _ _ (v' i) θ t] at d
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Pi.mul_apply, Pi.one_apply, one_mulVec, ray_vec] at f a ⊢
  linarith [abs_le.1 d]

end SteinbergForms.Length
