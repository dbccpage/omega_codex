import Gln.GaussianModel.Foundations.CurveSquare.Cancellation.Rank

noncomputable section
namespace GaussianFoundations.Rules.Cancel
open Filter Topology GaussianFoundations.Flow Factor
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} (F G : Factor C) {A A' D M T T' X Y : L.Sub Unit} (J : C.Div) (α ψ R : Z → ℝ) (w : ℝ)
  {V : Z → ℝ} {c v δ η ν : ℝ}

def diag : L.Sub Unit := F.Γ (G.K α ⊓ G.T w) ⊓ F.K R ⊓ F.T (w + mass R)

def first : L.Sub Unit := F.K (R + ψ) ⊓ F.T (w + mass R) ⊓ (G.van J ⊓ G.T w)

def second : L.Sub Unit := F.van J ⊓ F.K R ⊓ F.T (w + mass R) ⊓ (G.K ψ ⊓ G.T w)

def span : L.Sub Unit := first F G J ψ R w ⊔ second F G J ψ R w ⊔ diag F G α R w

variable {F G J α ψ R w}

theorem eventually_add_shift (r : IsProfile R) (p : IsProfile V) : ∀ᶠ t in cocompact Z, R + Z.shift t V = Z.shift t V ⊔ R := by
  filter_upwards [((IsCompact.inv p.compact).mul r.compact).compl_mem_cocompact] with t h
  ext σ
  by_cases e : R σ = 0
  · simp [e, (p.shift t).nonneg]
  have : Z.shift t V σ = 0 := by_contra fun n => h ⟨_, Set.inv_mem_inv.2 (subset_tsupport V n), σ, subset_tsupport R e, by simp⟩
  simp [this, r.nonneg]

theorem freeze (r : IsProfile R) (p : IsProfile V) (h : ∀ t, exc (A ⊓ (G.K (Z.shift t V) ⊓ T) ⊔ F.K (R + Z.shift t V) ⊓ T' ⊓ A') D ≤ c)
    (a : C.Alg A := by member) (a' : C.Alg A' := by member) (t : C.Alg T := by member) (t' : C.Alg T' := by member) (d : C.Alg D := by member) :
    ∀ᶠ y in C.generic, exc (A ⊓ (G.van (C.graph y V) ⊓ T) ⊔ F.van (C.graph y V) ⊓ F.K R ⊓ T' ⊓ A') D ≤ c := by
  have : NoncompactSpace Z := ⟨fun k => noncompact_univ ℝ (by
    simpa [Function.Surjective.range_eq fun s => (⟨Z.real s, by simp⟩ : ∃ z, Z.pos z = s)] using k.image (f := Z.pos) (by fun_prop))⟩
  have m := (((Mixed.fixed a).inf (.inf (.moved (G.alg_K V)) (.fixed t))).sup
    ((((Mixed.moved (F.alg_K V)).inf (.fixed (F.alg_K R))).inf (.fixed t')).inf (.fixed a'))).sup (.fixed d)
  filter_upwards [C.distant m, F.val_K, G.val_K] with y lim e e'
  rw [← (e V p).2, ← (e' V p).2]
  refine le_of_tendsto (lim.sub_const _) ((eventually_add_shift r p).mono fun u e => ?_)
  simpa only [F.tr_K p, G.tr_K p, e, F.K_sup (p.shift u) r, exc] using h u

theorem h0_le_inf (k : ∀ U, Bdl U → U ≤ Y ⊔ M → ν * rk U ≤ ht U) (b : Bdl M) (l : X ≤ Y ⊓ M) (p : 0 ≤ v) :
    h0 ⊥ Y (ν + v) ≤ h0 ⊥ (Y ⊓ M) (ν + v) + v * (rk Y - rk X) + (ht M - ν * rk M) := h0_bot_le_of fun U u le => by
  have e := excess_mono₃ le (l.trans inf_le_right)
  rw [excess_eq_rank_sub_rank_inf₂, excess_of_ge₂ (l.trans inf_le_left)] at e
  linear_combination le_h0_bot (Bdl.inf u b) (inf_le_inf_right M le) (ν + v) + k _ (Bdl.sup u b) (sup_le_sup_right le M) +
    ht_sup_add_inf u b - ν * rk_sup_add_inf U M + v * e

section
variable (d : Disjoint F.sites G.sites)
include d

theorem diag_eq : diag F G α R w = F.Γ (G.K α) ⊓ (G.T w ⊓ (F.K R ⊓ F.T (w + mass R))) := by
  simp only [diag, Γ_inf, F.Γ_eq (G.T w), inf_assoc]

variable [C.Wide] (a : C.Diagonal δ α) (e : C.degree J = w - mass α)
include a e

theorem meet_left (r : IsProfile R) (l : w + mass R ≤ F.width) : F.Γ (G.K α) ⊓ F.van J ⊓ F.K R ⊓ F.T (w + mass R) = ⊥ := by
  have := F.rk_sections_K (G.K α) J r l
  rw [show w + mass R - C.degree J - mass R = comass α by linarith [a.comass], G.h0_K_comass a.fin.1] at this
  simpa [F.width_pos.ne'] using this

theorem meet_right (l : w ≤ G.width) : F.Γ (G.K α) ⊓ G.van J ⊓ G.T w = ⊥ := by
  have := G.rk_sections (F.reg_K α) (by member) l J
  rw [e, sub_sub_cancel, ← a.comass, F.h0_K_comass a.fin.1, Factor.symm d a.fin.1, a.adj] at this
  simpa [G.width_pos.ne'] using this

end

theorem K_add_le (F : Factor C) (r : IsProfile R) (p : IsProfile ψ) : F.K (R + ψ) ≤ F.K R :=
  F.K_anti r (r.add p) (le_add_of_nonneg_right p.nonneg)

variable [C.Wide] (G) (f : C.Fin ψ) (m : mass ψ < w) (l : w ≤ G.width)
include f m l

theorem rk_span_le [C.Subadditive] (v : C.Fin V) (one : mass V = 1) (hη : 0 < η) :
    ∀ᶠ α in C.thin, ∀ {F : Factor C}, Disjoint F.sites G.sites → ∀ {R}, C.Fin R → w + mass R ≤ F.width → ∀ᶠ y in C.generic,
      F.width * G.width * (rk (span F G (C.graph y ((w - mass α) • V)) α ψ R w) - rk (diag F G α R w)) ≤ mass α * (w - mass ψ + η) := by
  filter_upwards [exchange_shift G f v one m l hη, C.eventually_mass_le ((mass_nonneg f.profile).trans_lt m)] with α h small F d R r l₁
  replace h := h d r l₁
  simp only [← le_div_iff₀' (mul_pos F.width_pos G.width_pos)] at h ⊢
  refine (freeze r.profile (v.profile.smul (sub_nonneg.2 small)) h).mono fun y k => le_trans ?_ k
  have := K_add_le F r.profile f.profile
  rw [span, ← exc, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, diag_eq d, first, second]
  refine sub_le_sub_left (rk_mono (le_inf inf_le_left (le_inf inf_le_right (inf_le_of_left_le (sup_le ?_ ?_))))) _ <;> order

theorem h0_span_le (p : 0 ≤ v) (hη : 0 < η) : ∃ θ > 0, ∀ {F : Factor C}, Disjoint F.sites G.sites → ∀ {δ α J R}, C.Diagonal δ α →
    C.degree J = w - mass α → C.Fin R → w + mass R ≤ F.width →
    F.width * G.width * (rk (span F G J α ψ R w) - rk (diag F G α R w)) ≤ mass α * (w - mass ψ + θ) →
    F.width * G.width * (h0 ⊥ (span F G J α ψ R w) (comass R + v) - v * rk (diag F G α R w)) ≤ mass α * (C.V ψ w v + η) + w * C.E R := by
  have pG := G.width_pos
  obtain ⟨b, hb, near⟩ := SmoothingHypothesisPrice.near C.prices (G.K ψ ⊓ G.T w) v (div_pos (half_pos hη) pG)
  obtain ⟨θ, hθ, small⟩ := exists_pos_mul_lt (half_pos hη) (v + b)
  refine ⟨θ, hθ, fun {F} d δ α J R a e r l₁ rank => ?_⟩
  have pF := F.width_pos; have pα := a.mass_pos
  have pw := (mass_nonneg f.profile).trans m.le
  have ex : max (w + mass R - C.degree J - mass R) 0 = mass α := by rw [max_eq_left] <;> linarith
  have K := F.bundle_kernel_inf_truncation r ((sub_le_self _ (C.degree_nonneg J)).trans l₁)
  obtain ⟨bN, hN⟩ := F.ht_van_K J r.1 l₁ K.1
  have rN := (F.rk_van_K J r.profile l₁).trans ex
  replace K := K.2
  rw [← hN, ex] at K
  have le : span F G J α ψ R w ⊔ F.van J ⊓ F.K R ⊓ F.T (w + mass R) ⊓ G.T w ≤ F.K R := by
    have := K_add_le F r.profile f.profile
    simp only [span, first, second, diag, sup_le_iff]; and_intros <;> order
  have meet : span F G J α ψ R w ⊓ (F.van J ⊓ F.K R ⊓ F.T (w + mass R) ⊓ G.T w) ⊓ diag F G α R w = ⊥ := by
    rw [eq_bot_iff, ← meet_left d a e r.profile l₁, diag_eq d]; order
  have zero : h0 ⊥ (F.van J ⊓ F.K R ⊓ F.T (w + mass R)) (comass R) ≤ 0 := (h0_bot_mono (by order) le_rfl).trans (F.h0_K_comass r.1).le
  have o : On F.sites (F.van J ⊓ F.K R ⊓ F.T (w + mass R)) := by member
  have lX : F.van J ⊓ F.K R ⊓ F.T (w + mass R) ⊓ (G.K ψ ⊓ G.T w) ≤ span F G J α ψ R w := le_sup_of_le_left le_sup_right
  have lD : diag F G α R w ≤ span F G J α ψ R w := le_sup_right
  generalize F.van J ⊓ F.K R ⊓ F.T (w + mass R) = N, span F G J α ψ R w = Y, diag F G α R w = D at *
  replace lX : N ⊓ (G.K ψ ⊓ G.T w) ≤ Y ⊓ (N ⊓ G.T w) := le_inf lX (inf_le_inf_left _ inf_le_right)
  have cut := h0_le_inf (fun U u k => F.comass_mul_le r.1 u (k.trans le)) (Bdl.inf bN (G.neutral_T w).1) lX p
  have ex : exc (Y ⊓ (N ⊓ G.T w)) (G.K ψ ⊓ G.T w) ≤ rk Y - rk D - rk (N ⊓ (G.K ψ ⊓ G.T w)) := by
    have := rk_sup_add_inf (Y ⊓ (N ⊓ G.T w)) D
    rw [meet, rk_bot] at this
    refine (excess_mono₃ le_rfl inf_le_right).trans ((excess_of_ge₂ lX).trans_le ?_)
    linarith [rk_mono (sup_le inf_le_left lD : Y ⊓ (N ⊓ G.T w) ⊔ D ≤ Y)]
  replace near := near (X := Y ⊓ (N ⊓ G.T w)) (isSubbundlePair_bot bN) .bot_left F.indep bot_le (inf_le_of_right_le inf_le_left) (comass R)
  have i : Indep N (G.T w) := F.indep
  rw [rk_bot, bot_sup_eq] at near
  rw [(F.indep : Indep N (G.K ψ ⊓ G.T w)).rk_inf] at cut ex
  rw [i.rk_inf, i.ht_inf bN (G.neutral_T w).1, ht_T] at cut
  have rA := (G.rk_K_T f.profile l).trans (max_eq_left (sub_pos.2 m).le)
  have rT := (G.rk_T l).trans (max_eq_left pw)
  have hA : G.width * (h0 ⊥ (G.K ψ ⊓ G.T w) v + η / 2 / G.width) = C.V ψ w v + η / 2 := by
    rw [mul_add, G.h0_K_T f.1 l, mul_div_cancel₀ _ pG.ne']
  linear_combination F.width * G.width * (cut + near + zero + b * ex) + (v + b) * (rank - congr($rN * $rA)) + congr($rN * $hA) +
    F.width * (ht N - comass R * rk N) * rT + w * (K - comass R * rN) + mass α * small

end GaussianFoundations.Rules.Cancel
