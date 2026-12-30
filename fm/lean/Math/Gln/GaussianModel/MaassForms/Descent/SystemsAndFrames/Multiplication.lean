import Gln.GaussianModel.MaassForms.Descent.SystemsAndFrames.RiemannInequality
import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames

namespace Maass.Descent.Compare
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

variable {G : HaarGroup} {S : Scene G} {R : Set Site} {w θ γ r : ℝ} {B U U₁ U₂ X : S.Ω.Sub Unit} {ψ φ ψ₁ ψ₂ : Profile G}

variable (R) in
structure IsTwist (θ r : ℝ) (B U : S.Ω.Sub Unit) (ψ : Profile G) : Prop where
  neutral : Neutral U
  on : On Rᶜ U
  rk_eq : rk U = r
  vanishes : van (S.ord ψ) U B ≤ θ * r
  fills {φ : Profile G} : Disjoint (φ.about S.x) (ψ.about S.x) → r * φ.mass - van (S.ord φ) U B ≤ θ * r

variable (b : Bdl B) (o : On Rᶜ B)
include b o

theorem IsTwist.van_le (t : IsTwist R θ r B U ψ) (d : Disjoint (φ.about S.x) (ψ.about S.x)) (σ : System S R w) (l : X ≤ U) :
    van (S.ord φ) X σ.A ≤ van (S.ord φ) X (σ.A ⊔ B) + (1 - rk σ.A) * (θ * r) := by
  have := σ.corankPos
  refine (van_le_of_le (S.isIdeal φ) σ.bdl t.neutral.1 b (On.indep_compl σ.on_A t.on) (On.indep_compl σ.on_A o) l).trans ?_
  rw [t.rk_eq, S.integral_ord]; gcongr; exact t.fills d

theorem System.van_le (σ : System S R w) (u : Bdl U) (o' : On Rᶜ U) (v : van (S.ord ψ) U B ≤ θ) (l : X ≤ U) :
    van (S.ord ψ) X (σ.A ⊔ B) ≤ (1 - rk σ.A) * θ := by
  have := σ.corankPos
  refine (van_mono (S.isIdeal ψ) u l _).trans ?_
  rw [van_indep (S.isIdeal ψ) σ.bdl b (On.indep_compl σ.on_A o') (On.indep_compl σ.on_A o)]; gcongr

variable (pw : 0 < w) (pγ : 0 < γ) (pr : 0 < r) (t₁ : IsTwist R (γ ^ 2 * w) r B U₁ ψ₁) (t₂ : IsTwist R (γ ^ 2 * w) r B U₂ ψ₂)
  (d : Disjoint (ψ₁.about S.x) (ψ₂.about S.x)) (m₁ : 1 - ψ₁.mass / w ≤ γ)
include pw pγ pr t₁ t₂ d m₁

theorem step₁ (e : Disjoint (φ.about S.x) (ψ₁.about S.x)) : ∀ᶠ σ in systems S R w, ∀ X, Neutral X → X ≤ σ.N ⊓ U₁ ⊔ σ.N ⊓ U₂ →
    van (S.ord ψ₁) X (σ.A ⊔ B) ≤ γ ^ 2 * w * r * (1 - rk σ.A) → van (S.ord φ) X (σ.A ⊔ B) ≤ γ ^ 2 * w * r * (1 - rk σ.A) →
      exc X (σ.K φ ⊓ U₁) ≤ 20 * γ * r * rk σ.N := by
  filter_upwards [rk_le_of_van pw t₂.on (t₂.rk_eq ▸ pr) ψ₁ pγ, excess_system_kernel_le pw t₁.neutral t₁.on (t₁.rk_eq ▸ pr) φ pγ] with σ h₂ h₁ X n l v v'
  rw [t₂.rk_eq] at h₂; rw [t₁.rk_eq] at h₁
  have pa := σ.corankPos; have pN := σ.rk_pos
  have n₁ := Neutral.inf σ.neutral t₁.neutral
  have J := S.isIdeal ψ₁
  have second := h₂ (σ.N ⊓ U₂ ⊓ (X ⊔ σ.N ⊓ U₁)) (Neutral.inf (Neutral.inf σ.neutral t₂.neutral) (Neutral.sup n n₁)) inf_le_left
    ((t₂.van_le b o d σ (inf_le_left.trans inf_le_right)).trans (by
      linarith [van_mono J (Bdl.sup n.1 n₁.1) (inf_le_right (a := σ.N ⊓ U₂)) (σ.A ⊔ B), van_sup_le J n n₁ (σ.A ⊔ B),
        σ.van_le b o t₁.neutral.1 t₁.on t₁.vanishes (inf_le_right (a := σ.N)), van_nonneg J X (σ.A ⊔ B)]))
  have first := h₁ (X ⊓ (σ.N ⊓ U₁)) (Neutral.inf n n₁) inf_le_right ((t₁.van_le b o e σ (inf_le_right.trans inf_le_right)).trans (by
    linarith [van_mono (S.isIdeal φ) n.1 (inf_le_left (b := σ.N ⊓ U₁)) (σ.A ⊔ B), van_nonneg J X (σ.A ⊔ B)]))
  have x : X ≤ σ.N ⊓ U₁ ⊔ σ.N ⊓ U₂ ⊓ (X ⊔ σ.N ⊓ U₁) := by rw [← sup_inf_assoc_of_le _ le_sup_right]; exact le_inf l le_sup_left
  have a := (excess_mono₃ x (le_refl (σ.N ⊓ U₁))).trans ((excess_sup_le₂ ..).trans (add_le_add (excess_self₃ _).le (excess_le_rk₂ ..)))
  have c : rk (X ⊓ (σ.N ⊓ U₁) ⊓ σ.K φ) ≤ rk (X ⊓ (σ.K φ ⊓ U₁)) := rk_mono (by order)
  rw [excess_eq_rank_sub_rank_inf₂] at a first ⊢
  linear_combination a + c + first + second + r * rk σ.N * max_le m₁ pγ.le

theorem nearIso (cR : R.Countable) {Y : Profile G → S.Ω.Sub Unit} (s : Finset (Profile G)) (m₂ : 1 - ψ₂.mass / w ≤ γ) (pm : 0 < 1 - ψ₁.mass / w)
    (u : U₁ ⊓ U₂ = ⊥) (l₁ : U₁ ≤ Y 0) (l₂ : U₂ ≤ Y 0) (lB : B ≤ Y 0) (rB : rk (Y 0) - rk B = r) (sl : SlopesLe 0 ⊥ B (ψ₁.mass - w))
    (hB : ht B ≤ (1 + γ) * r * w) (nY : ∀ φ, Neutral (Y φ)) (oY : ∀ φ, On Rᶜ (Y φ)) (lY : ∀ φ, Y φ ≤ Y 0)
    (rY : ∀ φ, rk (Y φ) * (1 - ψ₁.mass / w) = max (1 - φ.mass / w) 0 * r)
    (vY : ∀ φ ∈ insert 0 (s : Set (Profile G)), Disjoint (φ.about S.x) (ψ₁.about S.x) ∧ van (S.ord φ) (Y φ) B ≤ γ ^ 2 * w / 2 * r) :
    ∀ᶠ σ in systems S R w, NearIso ⊤ (200 * (100 * γ)) σ.N (fun φ : s => σ.K φ) (Y 0) fun φ => Y φ := by
  have q := mul_pos pγ pr
  have q' : 0 < γ ^ 2 * w / 2 * r := by positivity
  have f := s.finite_toSet.insert 0
  obtain ⟨ε₀, p₀, step₃⟩ := rk_le_of_slopes pw b o sl q
  obtain ⟨ε, pε, e₀, e₁, e₂⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ γ * r ∧ ∀ φ ∈ insert ψ₁ (insert ψ₂ (insert 0 (s : Set (Profile G)))), ε * φ.mass ≤ γ ^ 2 * w / 2 * r :=
    ((eventually_le_nhds p₀).and ((eventually_le_nhds q).and (((f.insert _).insert _).eventually_all.2 fun φ _ =>
      ((continuous_mul_const _).tendsto' 0 0 (zero_mul _)).eventually (ge_mem_nhds q')))).exists_gt
  filter_upwards [riemann cR pw b (nY 0) lB o (oY 0) ε pε, step₃, step₁ b o pw pγ pr t₁ t₂ d m₁ d.symm, rk_K_le S R pw pγ ψ₂,
    f.eventually_all.2 fun φ m => step₁ b o pw pγ pr t₁ t₂ d m₁ (vY φ m).1, s.eventually_all.2 fun φ _ => rk_K_le S R pw pγ φ, van_K S R pw q' ψ₁,
    le_rk_K S R w q ψ₁, le_rk_K S R w (half_pos pm) ψ₁] with σ ⟨D, nD, lD, rD, xD⟩ step₃ h₂ r₂ h rK vU rU pU
  have pa := σ.corankPos; have pN := σ.rk_pos; have qN := mul_pos q pN
  replace step₃ := step₃ D nD (xD.trans (by gcongr))
  have bAB := Bdl.sup σ.bdl b
  have vD (φ) (m : φ ∈ insert ψ₁ (insert ψ₂ (insert 0 (s : Set (Profile G))))) : van (S.ord φ) D (σ.A ⊔ B) ≤ γ ^ 2 * w / 2 * r * (1 - rk σ.A) := by
    have v := van_le_excess_mul_integral (S.isIdeal φ) nD.1 bAB
    have := φ.mass_nonneg
    rw [S.integral_ord] at v
    linear_combination v + φ.mass * xD + (1 - rk σ.A) * e₂ φ m
  have rV := rk_sup_add_inf (σ.N ⊓ U₁) (σ.N ⊓ U₂)
  have rN : rk (σ.N ⊓ U₁) = rk σ.N * r := by rw [(On.indep_compl σ.on_N t₁.on).rk_inf, t₁.rk_eq]
  rw [← inf_inf_distrib_left, u, inf_bot_eq, rk_bot, rN, (On.indep_compl σ.on_N t₂.on).rk_inf, t₂.rk_eq] at rV
  have nV := Neutral.sup (Neutral.inf σ.neutral t₁.neutral) (Neutral.inf σ.neutral t₂.neutral)
  have lV := sup_le (inf_le_inf_left σ.N l₁) (inf_le_inf_left σ.N l₂)
  have lV' : σ.N ⊓ U₁ ≤ _ ⊔ σ.N ⊓ U₂ := le_sup_left
  generalize σ.N ⊓ U₁ ⊔ σ.N ⊓ U₂ = V at h₂ h rV nV lV lV'
  have injective : rk (V ⊓ D) ≤ 22 * γ * r * rk σ.N := by
    have v (φ m) : van (S.ord φ) (V ⊓ D) (σ.A ⊔ B) ≤ γ ^ 2 * w * r * (1 - rk σ.A) :=
      ((van_mono (S.isIdeal φ) nD.1 inf_le_right _).trans (vD φ m)).trans (by linarith [mul_pos q' pa])
    have a := rk_le_rk_add_excess (V ⊓ D) (σ.K ψ₂ ⊓ U₁)
    rw [(On.indep_compl (σ.on_K _) t₁.on).rk_inf, t₁.rk_eq] at a
    linear_combination a + h₂ _ (Neutral.inf nV nD) inf_le_left (v _ (.inl rfl)) (v _ (.inr (.inl rfl))) + r * r₂ + r * rk σ.N * max_le m₂ pγ.le
  have surjective : exc (σ.N ⊓ Y 0) (V ⊔ D) ≤ 24 * γ * r * rk σ.N := by
    rw [excess_of_ge₂ (sup_le lV lD)]; rw [excess_of_ge₂ lD, rB] at rD
    linear_combination rD + injective - rk_sup_add_inf V D - rV + rk σ.N * (e₁ + (div_le_iff₀ pw).2 hB)
  have step₄ (φ) (m : φ ∈ insert 0 (s : Set (Profile G))) {Z} (oZ : On R Z) (lZ : σ.K φ ≤ Z) (rZ : rk Z ≤ (max (1 - φ.mass / w) 0 + γ) * rk σ.N) :
      dist (Z ⊓ U₁ ⊔ D) (Y φ ⊓ σ.K ψ₁ ⊔ D) ≤ 100 * γ * rk (σ.N ⊓ U₁) := by
    have nP := Neutral.inf (nY φ) (σ.neutral_K ψ₁)
    have rP := (On.indep_compl (σ.on_K ψ₁) (oY φ)).symm.rk_inf
    obtain ⟨lP, lP'⟩ := le_inf_iff.1 (le_refl (Y φ ⊓ σ.K ψ₁))
    generalize Y φ ⊓ σ.K ψ₁ = P at nP rP lP lP'
    have v (χ) := (van_mono (S.isIdeal χ) (Bdl.sup nP.1 nD.1) (inf_le_left (b := V)) _).trans (van_sup_le (S.isIdeal χ) nP nD (σ.A ⊔ B))
    have x := h φ m ((P ⊔ D) ⊓ V) (Neutral.inf (Neutral.sup nP nD) nV) inf_le_right
      (by linarith only [v ψ₁, vD ψ₁ (.inl rfl), vU, van_mono (S.isIdeal ψ₁) (σ.neutral_K _).1 lP' σ.A, van_anti (S.isIdeal ψ₁) bAB le_sup_left P])
      (by linarith only [v φ, vD φ (.inr (.inr m)), σ.van_le b o (nY φ).1 (oY φ) (vY φ m).2 lP])
    have a : exc (P ⊔ D) ((P ⊔ D) ⊓ V ⊔ D) ≤ exc (σ.N ⊓ Y 0) (V ⊔ D) := by
      rw [inf_sup_assoc_of_le _ le_sup_right]
      refine (excess_inf_le₂ ..).trans ?_
      rw [excess_self₃, zero_add]
      exact excess_mono₃ (sup_le (le_inf (lP'.trans (σ.le _)) (lP.trans (lY φ))) lD) le_rfl
    have c := (excess_triangle₄ (P ⊔ D) _ (Z ⊓ U₁ ⊔ D)).trans (add_le_add (a.trans surjective)
      ((excess_sup_right_le ..).trans ((excess_mono₃ le_rfl (inf_le_inf_right _ lZ)).trans x)))
    have z := rk_sup_le (Z ⊓ U₁) D
    rw [(On.indep_compl oZ t₁.on).rk_inf, t₁.rk_eq] at z
    have := rk_nonneg (Y φ)
    rw [dist_comm, dist_eq_two_mul_excess, rN]
    linear_combination 2 * c + z + r * rZ - rk_sup_add_inf P D + rk_mono (inf_le_inf_right D lP') + step₃ - rP + rk (Y φ) * rU - rk σ.N * rY φ +
      γ * r * rk σ.N * rk_le_one (Y φ) + 9 * qN
  refine NearIso.of_congruent (Q := U₁) (Q' := σ.K ψ₁) (D := D) IsRich.out ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_ ?_
    (On.indep_compl σ.on_N t₁.on) (On.indep_compl (σ.on_K _) (oY 0)).symm (fun φ => ⟨σ.le _, On.indep_compl (σ.on_K _) t₁.on⟩)
    (fun φ => ⟨lY _, (On.indep_compl (σ.on_K _) (oY _)).symm⟩) (fun _ => ⟨auxiliaryOperator_top, auxiliaryOperator_top⟩) (by positivity) ?_ ?_
    (step₄ 0 (.inl rfl) σ.on_N (σ.le 0) (le_mul_of_one_le_left pN.le (by simpa using pγ.le))) fun φ => step₄ φ (.inr φ.2) (σ.on_K _) le_rfl (rK _ φ.2)
  · rw [Ne, ← rk_eq_zero, rN]; positivity
  · rw [Ne, ← rk_eq_zero, (On.indep_compl (σ.on_K ψ₁) (oY 0)).symm.rk_inf]
    exact (mul_pos (pr.trans_le (t₁.rk_eq ▸ rk_mono l₁)) (by linarith only [pU, mul_pos pm pN])).ne'
  · rw [rN]; linarith only [rk_mono (inf_le_inf_right D lV'), injective, qN]
  · rw [rN]; linarith only [rk_mono (inf_le_inf_right D (inf_le_right : Y 0 ⊓ σ.K ψ₁ ≤ _)), step₃, qN]

end Maass.Descent.Compare
