import Gln.GaussianModel.SteinbergRankThree.Generation.Nakayama.LocalSolution

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration.Global
open Half Filter Function
open scoped NNReal MatrixGroups

variable [Datum] {𝕜 : Coef} {m R C n : ℕ} {t : Fin m → Plot} (p : Patch t) (I : CoordinateGeneration.Ideals t 𝕜 C) {z : Hs}

theorem nef_gap_point (h : 𝕜.Has z) (γ : SL(3, ℚ_[ℓ])) : Nef 𝕜 fun y => canon y * gap z (γ • y) := by
  have k : 𝕜.Has (γ⁻¹ • z) := (Hs.isFn_sl_smul isFn_id _).has h
  obtain ⟨δ, e⟩ := exists_logForm_eq (γ⁻¹ • z)
  convert (isFn_const (inv_mem ((isFn_logForm δ).apply_mem k))).nef.mul ((nef_gap 𝕜).comp ((isFn_point k).prodMk isFn_id)) with y
  simp [e, mul_assoc, ← gap_sl_smul γ _ y]

def allowed (R n : ℕ) (b : Hs → ℝ≥0) (i : Fin m) : Submodule 𝕜.int ((∀ i, (t i).U) × (Factor m → Hs) → Cl) :=
  Fam 𝕜 (update · i default) (region _ R) (fun _ => total t n b) ⊔
    Fam 𝕜 id (region _ R) (fun u y => total t n b y * I.cell i (u i) (y (some (.inl i))) ^ n) ⊔
      Fam 𝕜 id (region _ R) fun u y => total t n b y * I.graph i (u i) (y none) (y (some (.inr i))) ^ n

def outcome (R n : ℕ) (a b e : Hs → ℝ≥0) :=
  (⨆ i, allowed I R n b i) ⊔ Fam 𝕜 id (region _ R) (fun _ => total t n e) ⊔ Fam 𝕜 id (region _ R) fun _ => total t n a

theorem total_mono {a b : Hs → ℝ≥0} (h : ∀ y, a y ≤ b y) (y) : total t n a y ≤ total t n b y := mul_le_mul_left (h _) _

variable {I} in
theorem outcome_le {R' a b e a' b' e'} (l : R ≤ R') (A : (Fam 𝕜 id (region _ R') fun _ => total t n a) ≤ outcome I R n a' b' e')
    (B : ∀ y, b y ≤ b' y) (E : ∀ y, e y ≤ e' y) : outcome I R' n a b e ≤ outcome I R n a' b' e' := by
  refine sup_le (le_sup_of_le_left (sup_le_sup (iSup_mono fun i => sup_le_sup (sup_le_sup ?_ ?_) ?_) ?_)) A <;>
    refine Fam_mono (region_mono l) fun u y => ?_
  exacts [total_mono B y, mul_le_mul_left (total_mono B y) _, mul_le_mul_left (total_mono B y) _, total_mono E y]

variable {I} in
theorem le_outcome {R' a a' b e} (l : R ≤ R') (A : ∀ y, a y ≤ a' y) : (Fam 𝕜 id (region _ R') fun _ => total t n a) ≤ outcome I R n a' b e :=
  le_sup_of_le_right (Fam_mono (region_mono l) fun _ => total_mono A)

theorem sources_le (W : ∀ i, 7 * C ≤ (t i).width) (h : 𝕜.Has z) {ι} {σ : ι → _} (T : Tame 𝕜 (region Hs R) σ) {w} (l : 7 * (C + p.order) ≤ w)
    (γ M E d) : ∀ᶠ n : ℕ in atTop, ∀ i, ∀ ρ : Hs → ℝ≥0, (∀ y, ρ y = σ i y * canon y ^ (w * (d + n))) →
      sources 𝕜 R p (total t (d + n) ρ)
        (error p z γ (fun _ u x y => I.cell _ u y.1 ⊔ I.graph _ u (γ⁻¹ • x) y.2) M ((ℓ : ℝ≥0)⁻¹ ^ E) · · ^ (7 * n)) ≤
      outcome I R (d + n) (fun y => ρ y * ((ℓ : ℝ≥0)⁻¹ ^ M * gap z (γ • y) ^ p.order) ^ (d + n)) ρ fun y => ρ y * ((ℓ : ℝ≥0)⁻¹ ^ E) ^ (d + n) := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le l
  choose v W using fun i => Nat.exists_eq_add_of_le (W i)
  have o := ell_pos; have q := inv_le_one_of_one_le₀ one_lt_ell.le
  have K (j : Factor m) (n : ℕ) : Nef 𝕜 fun y : Factor m → Hs => canon (y j) ^ n := ((nef_canon 𝕜).comp (isFn_apply j)).pow n
  have K' (s : Finset (Factor m)) : Nef 𝕜 fun y : Factor m → Hs => ∏ j ∈ s, canon (y j) ^ C := by
    simpa only [Finset.prod_fn] using Nef.prod (s := s) fun j _ => K j C
  let ω (y : Factor m → Hs) := canon (y none) ^ p.order * ∏ j, canon (y j) ^ C
  have N (s : Finset (Factor m)) {ν} (h : Nef 𝕜 fun y : Factor m → Hs => (∏ j ∈ s, canon (y j) ^ C) * ν y) : Nef 𝕜 (ω * ν) := by
    convert ((K none p.order).mul (K' sᶜ)).mul h using 1; ext1; simp only [ω, Pi.mul_apply, ← s.prod_compl_mul_prod]; ring
  have A (i u) : Nef 𝕜 (ω * fun y => I.cell i u (y (some (.inl i)))) :=
    N {some (.inl i)} (by simpa using (I.nef_cell i u).comp (isFn_apply (A := fun _ : Factor m => Hs) _))
  have B (i u) : Nef 𝕜 (ω * fun y => I.graph i u (y none) (y (some (.inr i)))) := N {none, some (.inr i)} (by
    simpa [canon₂, mul_pow] using (I.nef_graph i u).comp ((isFn_apply (A := fun _ : Factor m => Hs) none).prodMk (isFn_apply (some (.inr i)))))
  let ν (u : ∀ i, (t i).U) : Fin 6 → (Factor m → Hs) → ℝ≥0 :=
    let a i y := I.cell i (u i) (y (some (.inl i)))
    let b i y := I.graph i (u i) (y none) (y (some (.inr i)))
    ![fun _ => (ℓ : ℝ≥0)⁻¹ ^ E, a (p.test 0), b (p.test 0), a (p.test 1), b (p.test 1), fun y => (ℓ : ℝ≥0)⁻¹ ^ M * gap z (γ • y none) ^ p.order]
  have nef (u j) : Nef 𝕜 (ω * ν u j) := by
    fin_cases j
    · exact ((K _ _).mul (K' _)).mul (nef_inv_ell E)
    iterate 4 first | exact A _ _ | exact B _ _
    convert ((K' .univ).mul (nef_inv_ell M)).mul (((nef_gap_point h γ).comp (isFn_apply none)).pow p.order) using 1
    ext1; simp [ω, ν]; ring
  have le (u j y) : ν u j y ≤ 1 := by
    fin_cases j
    exacts [pow_le_one' q _, I.cell_le .., I.graph_le .., I.cell_le .., I.graph_le .., mul_le_one' (pow_le_one' q _) (pow_le_one' (gap_le_one ..) _)]
  have T' := ((T.comp (isFn_apply (A := fun _ : Factor m => Hs) none) fun _ m => mem_region_pi.1 m _).reindex Prod.fst).mul
    ((Tame.const ((K none w).mul (.prod (s := .univ) fun i _ => ((nef_canon₂ 𝕜).comp (isFn_pair i)).pow (v i)) R)).pow Prod.snd)
  choose D H using fun u => T'.split (domain_region ..) (ω := ω) ((K _ _).mul (K' _) R) (nef u · R) (le u)
  filter_upwards [eventually_all.2 fun u => eventually_ge_atTop (D u + 6 * d)] with n L i ρ e
  have G (i) {a e} : allowed I R (d + n) ρ i ≤ outcome I R (d + n) a ρ e := le_sup_of_le_left (le_sup_of_le_left (le_iSup _ i))
  refine sup_le (sup_le (le_sup_left.trans (le_sup_left.trans (G _))) (le_sup_left.trans (le_sup_left.trans (G _)))) (Fam_le fun u => ?_)
  refine (Sec_mono le_rfl fun y _ => mul_le_mul' (le_of_eq ?_) (pow_le_pow_left' ?_ _)).trans ((H u (i, d + n) (d + n) (7 * n) (7 * (d + n))
    (by have := L u; simp; omega) (by omega) (((ℓ : ℝ≥0)⁻¹ ^ E) ^ (d + n)) (by positivity)).trans ?_)
  all_goals
    have S (y) : σ i (y none) * ((fun y : Factor m → Hs => canon (y none) ^ w) * ∏ i, (fun y => canon₂ (pair i y)) ^ v i) y ^ (d + n) *
        ω y ^ (7 * (d + n)) = total t (d + n) ρ y := by
      have P : ∏ j, canon (y j) = canon (y none) * ∏ i, canon₂ (pair i y) := by simp [canon₂, pair, Finset.prod_mul_distrib]
      generalize d + n = n at e
      simp only [total, e, W, ω, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, pow_mul _ _ n, Finset.prod_pow, pow_add, Finset.prod_mul_distrib, P, pair]
      ring
  · exact (S y).symm
  · simp [error, ν, pair, Fin.univ_succ, sup_assoc, -sup_le_iff]
  simp only [S]
  refine (sup_le le_rfl (le_iSup_of_le 0 le_rfl)).trans (iSup_le fun j f x => ?_)
  fin_cases j
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (single_mem (Sec_mono le_rfl (fun y _ => (mul_right_comm ..).le) x)))
  iterate 2
    · exact G _ (Submodule.mem_sup_left (Submodule.mem_sup_right (single_mem x)))
    · exact G _ (Submodule.mem_sup_right (single_mem x))
  · exact Submodule.mem_sup_right (single_mem (Sec_mono le_rfl (fun y _ => (mul_right_comm ..).le) x))

theorem patch_step {K : ℝ≥0} (o : 0 < K) (W : ∀ i, 7 * C ≤ (t i).width) : ∀ᶠ c : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ R, ∀ᶠ R' in atTop,
    ∀ (T : ℕ) (z) (𝕜 : Coef), 𝕜.Has z → ∀ (I : CoordinateGeneration.Ideals t 𝕜 C) (a b x), p.Serves (ℓ * (1 ⊔ K)) z I a b x → ∀ w ≥ k,
      ∀ {ι κ} {τ : ι → _} {σ : κ → _}, Tame 𝕜 (region Hs R') τ → Tame 𝕜 (region Hs R') σ → ∀ᶠ n : ℕ in atTop, ∀ i j v,
        (∀ y, τ i y * (1 ⊔ spread x y / K) ^ (k * n) ≤ σ j y * canon y ^ (w * n)) →
          Sec 𝕜 (region _ R') (total t n fun y => τ i y * a y ^ n) ≤ .comap (single 𝕜 v) (outcome I R n
            (fun y => (ℓ : ℝ≥0)⁻¹ ^ n * σ j y * (a y * canon y ^ w) ^ n) (fun y => ℓ ^ (c * n) * (σ j y * (b y * canon y ^ w) ^ n))
              fun y => (ℓ : ℝ≥0)⁻¹ ^ (T * n) * (σ j y * (b y * canon y ^ w) ^ n)) := by
  obtain ⟨c, H⟩ := exists_local p
  obtain ⟨k, H⟩ := H (c + 1)
  filter_upwards [eventually_ge_atTop c] with c' lc
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (7 * (C + p.order))] with k' lk lw R
  filter_upwards [H R, eventually_ge_atTop R] with R' H r T z 𝕜 h I a b x ⟨γ, X, Z, B, a', A, L, e⟩ w l ι κ τ σ U V
  have q := ell_pos
  obtain ⟨ω, N, O⟩ : ∃ ω, Nef 𝕜 ω ∧ ∀ n ρ y, total t n ρ y = ρ (y none) * (ω y * metric p y) ^ n :=
    ⟨_, .prod (s := (Finset.univ.map p.test)ᶜ) fun i _ => ((nef_canon₂ 𝕜).comp (isFn_pair i)).pow (t i).width, fun n ρ y => by
      simp only [total, pow_mul, Finset.prod_pow]; rw [← (Finset.univ.map p.test).prod_compl_mul_prod, Finset.prod_map, Finset.prod_apply]; rfl⟩
  obtain ⟨d, H⟩ := H z (by grw [← Z, ← le_sup_left, mul_one]) 𝕜 h _ B γ
    ((((U.reindex Prod.fst).mul ((Tame.const (A R')).pow Prod.snd)).comp (isFn_apply (A := fun _ : Factor m => Hs) none)
      fun _ m => mem_region_pi.1 m _).mul ((Tame.const (N R')).pow Prod.snd))
  have S (y) : swell p.radius (γ • y) ^ k ≤ (1 ⊔ spread x y / K) ^ k' := by
    refine pow_le_pow (sup_le_sup_left ?_ _) le_sup_left lk
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) o]
    grw [← X, ← le_sup_right, height_le_spread (γ • x) (γ • y), spread_sl_smul]; apply le_of_eq; ring
  rw [← map_add_atTop_eq_nat d, eventually_map]
  filter_upwards [H, sources_le p I W h (((V.subset (region_mono r)).reindex Prod.fst).mul ((Tame.const ((nef_ell c).mul A R)).pow Prod.snd))
    (lw.trans l) γ (c + 1) (c + T) d] with n H G i j v
  rw [add_comm n d]; intro D
  replace G := G (j, d + n) _ fun _ => rfl
  replace H := H (i, d + n) v ((ℓ : ℝ≥0)⁻¹ ^ (c + T)) (by positivity)
  generalize d + n = s at G H D ⊢
  simp only [Pi.mul_apply] at G H
  have F (y : Factor m → Hs) : τ i (y none) * a' (y none) ^ s * ω y ^ s * (ℓ ^ c * swell p.radius (γ • y none) ^ k * metric p y) ^ s ≤
      total t s (fun y => σ j y * (ℓ ^ c * a' y) ^ s * canon y ^ (w * s)) y := by
    grw [S, O, mul_right_comm (σ j _), ← D]; apply le_of_eq; ring
  refine (Sec_mono le_rfl fun y _ => by rw [O, e]; apply le_of_eq; ring).trans (H.trans (Submodule.comap_mono (le_trans ?_
    (G.trans (outcome_le le_rfl (le_outcome le_rfl fun y => ?_) (fun y => ?_) fun y => ?_)))))
  · exact sup_le_sup (sup_le_sup (Fam_mono le_rfl fun _ => F) (Fam_mono le_rfl fun _ => F)) (Fam_mono le_rfl fun _ y => mul_le_mul_left (F y) _)
  · apply le_of_eq; simp only [e, mul_pow, inv_pow]; field_simp; ring
  · grw [← L y, ← pow_le_pow_right₀ one_lt_ell.le (Nat.mul_le_mul_right s lc)]; apply le_of_eq; ring
  · grw [← L y]; apply le_of_eq; simp only [mul_pow, inv_pow]; field_simp; ring

end SteinbergRankThree.CoordinateGeneration.Global
