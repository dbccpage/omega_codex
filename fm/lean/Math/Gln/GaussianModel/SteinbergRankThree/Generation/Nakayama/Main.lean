import Gln.GaussianModel.SteinbergRankThree.Generation.Nakayama.ErrorSplitting
import Gln.GaussianModel.SteinbergRankThree.Generation.Nakayama.PeakDecay

namespace SteinbergRankThree.CoordinateGeneration
open Half Filter Function Global
open scoped NNReal MatrixGroups

variable [Datum]

theorem Global.Tame.total {𝕜 R ι m} {σ : ι → _} (h : Tame 𝕜 (region Hs R) σ) (t : Fin m → Plot) (n : ι → ℕ) :
    Tame 𝕜 (region _ R) fun i => total t (n i) (σ i) := by
  have N := Nef.prod (s := .univ) (fun i _ => ((nef_canon₂ 𝕜).comp (isFn_pair i)).pow (t i).width) R
  have T := (h.comp (isFn_apply (A := fun _ : Factor m => Hs) none) fun _ m => mem_region_pi.1 m _).mul ((Tame.const N).pow n)
  unfold CoordinateGeneration.total
  simpa only [pair, pow_mul, Finset.prod_pow, Finset.prod_apply, Pi.pow_apply] using T

theorem Global.exists_monomials (R) : ∃ s : Finset (GL (Fin 3) ℚ_[ℓ]), ∀ {𝕜 ι m} {σ : ι → _} (t : Fin m → Plot), Tame 𝕜 (region Hs R) σ →
    ∀ᶠ n : ℕ in atTop, ∀ i k, ∀ ε > 0, Sec 𝕜 (region _ R) (total t n fun y => σ i y * canon y ^ (2 * (n + k))) ≤
      (⨆ γ : Fin k → s, Sec 𝕜 (region _ R) (total t n fun y => (∏ j, ‖slash 2 (γ j) peak y‖₊) * (σ i y * canon y ^ (2 * n)))) ⊔
        Sec 𝕜 (region _ R) (total t n fun y => ε * (σ i y * canon y ^ (2 * (n + k)))) := by
  refine (exists_peaks R).imp fun s G 𝕜 ι m σ t T => ?_
  have Θ (γ : s) : (fun y : Factor m → Hs => slash 2 γ.1 peak (y none)) ∈ Sec 𝕜 (region _ R) fun y => canon (y none) ^ 2 :=
    ⟨IsFn.comp (g := slash 2 γ.1 peak) (by is_fn) (isFn_apply (A := fun _ : Factor m => Hs) none), fun y _ => slash_peak_le γ.1 (y none)⟩
  have H := ((T.reindex Prod.fst).total t Prod.snd).monomials (domain_region 𝕜 R) Θ fun y m => G (y none) (mem_region_pi.1 m none)
  refine H.mono fun n H i k ε p => ?_
  refine (Sec_mono le_rfl fun y _ => ?_).trans ((H (i, n) k ε p).trans
    (sup_le_sup (iSup_mono fun γ => Sec_mono le_rfl fun y _ => ?_) (Sec_mono le_rfl fun y _ => ?_)))
  all_goals apply le_of_eq; simp only [total]; ring

theorem Global.exists_step : ∃ K : ℝ≥0, ∀ (m) (t : Fin m → Plot) (S : Set (Patch t)) (C : ℕ), S.Finite → (∀ i, 7 * C ≤ (t i).width) →
    ∃ w c : ℕ, ∀ R, ∃ R' ≥ R, ∀ (T : ℕ) (z) (𝕜 : Coef), 𝕜.Has z → ∀ (I : Ideals t 𝕜 C) (a b), Nef 𝕜 a → (∀ x, ∃ p ∈ S, p.Serves K z I a b x) →
      ∀ {ι} {σ : ι → _}, Tame 𝕜 (region Hs R') σ → ∀ᶠ n : ℕ in atTop, ∀ i,
        (Fam 𝕜 id (region _ R') fun _ => total t n fun y => σ i y * (a y * canon y ^ w) ^ n) ≤ outcome I R n
          (fun y => (ℓ : ℝ≥0)⁻¹ ^ n * σ i y * (a y * canon y ^ w) ^ n) (fun y => ℓ ^ (c * n) * (σ i y * (b y * canon y ^ w) ^ n))
            fun y => (ℓ : ℝ≥0)⁻¹ ^ (T * n) * (σ i y * (b y * canon y ^ w) ^ n) := by
  obtain ⟨K, o, x, X⟩ := exists_centres
  refine ⟨ℓ * (1 ⊔ K), fun m t S C F W => ?_⟩
  obtain ⟨c, H⟩ := (F.eventually_all.2 fun p _ => patch_step p o W).exists
  obtain ⟨k, H, k₀⟩ := ((F.eventually_all.2 H).and (eventually_ne_atTop 0)).exists
  refine ⟨36 * k + 2, c, fun R => ?_⟩
  obtain ⟨R', H, r⟩ := ((F.eventually_all.2 fun p m => H p m R).and (eventually_ge_atTop R)).exists
  refine ⟨R', r, fun T z 𝕜 h I a b A P ι σ V => ?_⟩
  choose p M P using P
  obtain ⟨s, G⟩ := exists_monomials R'
  have U := ((Tame.prod fun γ : s => (isFn_peak.slash 2 γ).nefOn).reindex Prod.fst).mul
    (((V.reindex Prod.fst).mul ((Tame.const (nef_canon 𝕜 R')).pow (Prod.snd : ι × ℕ → ℕ))).reindex Prod.snd)
  replace H (γ : s) := H _ (M (x γ)) T z 𝕜 h I a b _ (P _) (36 * k + 2) (by omega) U V
  filter_upwards [eventually_ne_atTop 0, eventually_all.2 H, G t ((V.reindex Prod.fst).mul ((Tame.const (A R')).pow Prod.snd))] with n n₀ H D i
  have E {ρ τ} (e : ∀ y, ρ y = τ y) : Sec 𝕜 (region _ R') (total t n ρ) ≤ Sec 𝕜 (region _ R') (total t n τ) := by rw [funext e]
  refine Fam_le fun v => (E fun y => ?_).trans ((D (i, n) (18 * (k * n)) _ (pow_pos (inv_pos.2 ell_pos) n)).trans
    (sup_le (iSup_le fun γ => ?_) fun f m => ?_))
  · ring
  · obtain ⟨j, X⟩ := X (k * n) (mul_ne_zero k₀ n₀) (γ ·)
    refine (E fun y => ?_).trans (H (γ j) (⟨_, γ⟩, i, 2 * n) i v fun y => ?_) <;> dsimp only
    · ring
    · grw [mul_right_comm, X]; apply le_of_eq; ring
  · exact le_outcome r (fun _ => le_rfl) (single_mem (E (fun y => by ring) m))

theorem exists_covers : ∃ K : ℝ≥0, ∀ (m) (t : Fin m → Plot) (S : Set (Patch t)) (C : ℕ), S.Finite → (∀ i, 7 * C ≤ (t i).width) →
    ∃ w c : ℕ, ∀ R T : ℕ, ∃ R', ∀ (z) (𝕜 : Coef), 𝕜.Has z → ∀ (I : Ideals t 𝕜 C) (a b), Nef 𝕜 a → (∀ x, ∃ p ∈ S, p.Serves K z I a b x) →
      ∀ 𝓡 : Finset (Hs → ℝ≥0), (∀ ρ ∈ 𝓡, NefOn 𝕜 (region Hs R') ρ) → ∀ᶠ n : ℕ in atTop, ∀ σ ∈ Submonoid.closure (𝓡 : Set (Hs → ℝ≥0)),
        I.Covers R R' n (σ * (a * canon ^ w) ^ n) (σ * (b * canon ^ w) ^ n) (ℓ ^ (c * n)) ((ℓ : ℝ≥0)⁻¹ ^ (T * n)) := by
  refine exists_step.imp fun K H m t S C F W => ?_
  obtain ⟨w, c, H⟩ := H m t S C F W
  refine ⟨w, c, fun R T => ?_⟩
  have G (j : ℕ) : ∃ R' ≥ R, ∀ (z) (𝕜 : Coef), 𝕜.Has z → ∀ (I : Ideals t 𝕜 C) (a b), Nef 𝕜 a → (∀ x, ∃ p ∈ S, p.Serves K z I a b x) →
      ∀ {ι} {σ : ι → _}, Tame 𝕜 (region Hs R') σ → ∀ᶠ n : ℕ in atTop, ∀ i,
        (Fam 𝕜 id (region _ R') fun _ => total t n fun y => σ i y * (a y * canon y ^ w) ^ n) ≤ outcome I R n
          (fun y => (ℓ : ℝ≥0)⁻¹ ^ (j * n) * σ i y * (a y * canon y ^ w) ^ n) (fun y => ℓ ^ (c * n) * (σ i y * (b y * canon y ^ w) ^ n))
            fun y => (ℓ : ℝ≥0)⁻¹ ^ (T * n) * (σ i y * (b y * canon y ^ w) ^ n) := by
    induction j with
    | zero => exact ⟨R, le_rfl, by intros; exact .of_forall fun n i => le_outcome le_rfl (by simp)⟩
    | succ j G =>
      obtain ⟨R₁, r, G⟩ := G
      obtain ⟨R₂, r', H⟩ := H R₁
      refine ⟨R₂, r.trans r', fun z 𝕜 h I a b A P ι σ V => ?_⟩
      filter_upwards [H T z 𝕜 h I a b A P V, G z 𝕜 h I a b A P
        (((Tame.const (nef_inv_ell 1 R₁)).pow Prod.snd).mul ((V.subset (region_mono r')).reindex Prod.fst))] with n H G i
      replace G := G (i, n)
      simp only [pow_one] at G
      have q := pow_le_one' (inv_le_one_of_one_le₀ one_lt_ell.le) n
      exact (H i).trans (outcome_le r (G.trans (outcome_le le_rfl (le_outcome le_rfl fun y => le_of_eq (by ring))
        (fun y => by grw [q, one_mul]) fun y => by grw [q, one_mul])) (fun _ => le_rfl) fun _ => le_rfl)
  obtain ⟨R', -, G⟩ := G T
  refine ⟨R', fun z 𝕜 h I a b A P 𝓡 N => ?_⟩
  have L (y) : a y ≤ b y := by
    obtain ⟨p, -, γ, -, -, -, a', -, l, e⟩ := P z
    exact (e y).trans_le (mul_le_of_le_of_le_one (l y) (pow_le_one' (gap_le_one ..) _))
  filter_upwards [G z 𝕜 h I a b A P (σ := Subtype.val) ⟨𝓡, N, Subtype.prop⟩] with n G σ s f B
  obtain ⟨_, U, e', E', D⟩ := Submodule.mem_sup.1 (G ⟨σ, s⟩ (x := uncurry f) fun u => ⟨B u, fun _ => rfl⟩)
  obtain ⟨_, V, e, E, rfl⟩ := Submodule.mem_sup.1 U
  obtain ⟨g, X, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp ..).1 V
  choose g' U q Q k using fun i => Submodule.mem_sup.1 (X i)
  choose r U p V k' using fun i => Submodule.mem_sup.1 (U i)
  have M (c : ℝ≥0) (ρ y) : c * total t n ρ y = total t n (c * ρ ·) y := (mul_assoc ..).symm
  simp only [M]
  refine ⟨fun i => curry (r i), fun i => curry (p i), fun i => curry (q i), fun i u => (U i u).1, fun i u => (V i u).1, fun i u => (Q i u).1, fun u y m => ?_⟩
  refine le_of_eq_of_le (congrArg _ ?_) (Global.add_le ((E u).1.2 y m) (((E' u).1.2 y m).trans (total_mono (fun y => by grw [L, mul_assoc]; rfl) y)))
  rw [← uncurry_apply_pair f, ← D]
  simp [Finsupp.sum_fintype, ← k, ← k', fun i => (U i u).2, add_assoc]

end SteinbergRankThree.CoordinateGeneration
