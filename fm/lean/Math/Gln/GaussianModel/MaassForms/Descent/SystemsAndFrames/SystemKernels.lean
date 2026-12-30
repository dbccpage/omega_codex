import Gln.GaussianModel.MaassForms.Descent.SystemsAndFrames.Lengths
import Gln.GaussianModel.MaassForms.Descent.Hypotheses

noncomputable section
namespace Maass.Descent.Compare
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

variable {G : HaarGroup} {S : Scene G} {R : Set Site} {w ε η γ t : ℝ} {ψ φ : Profile G} {B Y Y' : S.Ω.Sub Unit}

structure System (S : Scene G) (R : Set Site) (w : ℝ) where
  N : S.Ω.Sub Unit
  A : S.Ω.Sub Unit
  K : Profile G → S.Ω.Sub Unit
  pos : 0 < w
  rk_pos : 0 < rk N
  corankPos : 0 < 1 - rk A
  neutral : Neutral N
  bdl : Bdl A
  neutral_K : ∀ ψ, Neutral (K ψ)
  le : ∀ ψ, K ψ ≤ N
  on_N : On R N
  on_A : On R A
  on_K : ∀ ψ, On R (K ψ)

def System.Good (σ : System S R w) (ε : ℝ) (s : Finset (Profile G)) : Prop :=
  IsComplete w ε σ.N σ.A ∧ ∀ ψ ∈ s, IsKernel w ε σ.N σ.A (S.ord ψ) (σ.K ψ)

variable (S R w) in
open Classical in
def systems : Filter (System S R w) where
  sets := {p | ∃ ε > 0, ∃ s, ∀ σ : System S R w, σ.Good ε s → σ ∈ p}
  univ_sets := ⟨1, one_pos, ∅, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨ε, p, s, h⟩ l => ⟨ε, p, s, fun σ g => l (h σ g)⟩
  inter_sets := fun ⟨ε, p, s, h⟩ ⟨ε', p', s', h'⟩ => ⟨min ε ε', lt_min p p', s ∪ s', fun σ ⟨c, k⟩ =>
    ⟨h σ ⟨c.mono σ.pos.le inf_le_left, fun ψ m => (k ψ (by simp [m])).mono σ.pos.le inf_le_left⟩,
      h' σ ⟨c.mono σ.pos.le inf_le_right, fun ψ m => (k ψ (by simp [m])).mono σ.pos.le inf_le_right⟩⟩⟩

theorem complete_perm {N A : S.Ω.Sub Unit} (h : IsComplete w ε N A) (g) : IsComplete w ε (perm g N) (perm g A) where
  neutral := by simpa using h.neutral
  ne_bot e := h.ne_bot (by simpa using congr(perm g⁻¹ $e))
  bdl := by simpa using h.bdl
  ne_top e := h.ne_top (by simpa using congr(perm g⁻¹ $e))
  rk_le {X} n l := by
    obtain ⟨X, rfl⟩ : ∃ Y, perm g Y = X := ⟨_, perm_perm_inv g X⟩
    simpa using h.rk_le (X := X) (by simpa using n) (by simpa using l)
  h0_le := by
    have := h0_perm g (isSubbundlePair_top h.bdl) (-w)
    rw [Lax.map_top] at this
    simpa [this] using h.h0_le

theorem exists_of_eventually (i : R.Infinite) (pw : 0 < w) {p : System S R w → Prop} (h : ∀ᶠ σ in systems S R w, p σ) (s₀ : Finset (Profile G)) :
    ∃ ε > 0, ∃ s ⊇ s₀, ∀ (N A) (K : Profile G → S.Ω.Sub Unit), IsComplete w ε N A → (∀ ψ ∈ s, IsKernel w ε N A (S.ord ψ) (K ψ)) →
      ∃ g σ, p σ ∧ σ.N = perm g N ∧ σ.A = perm g A ∧ (∀ ψ ∈ s, σ.K ψ = perm g (K ψ)) ∧ ∀ ψ ∉ s, σ.K ψ = ⊥ := by
  classical
  obtain ⟨ε, e, s', h⟩ := h
  obtain ⟨s, l₀, l⟩ := exists_ge_ge s₀ s'
  refine ⟨ε, e, s, l₀, fun N A K c k => ?_⟩
  obtain ⟨T, t, oN, oA, oK⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (s.eventually_all.2 fun ψ _ => eventually_on (K ψ))))
  obtain ⟨g, r⟩ : ∃ g : Equiv.Perm Site, g '' T ⊆ R := by
    obtain ⟨f, j⟩ := Set.countable_iff_exists_injOn.1 t
    obtain ⟨g, e⟩ := Site.exists_extend t ((Subtype.val_injective.comp i.natEmbedding.injective).comp_injOn j)
    exact ⟨g, Set.image_subset_iff.2 fun x m => by simp [e x m]⟩
  have c' := complete_perm c g
  let σ : System S R w := ⟨perm g N, perm g A, fun ψ => if ψ ∈ s then perm g (K ψ) else ⊥, pw, c'.rk_pos, corank_pos c'.ne_top, c'.neutral, c'.bdl,
    fun ψ => by split_ifs with m; exacts [by simpa using (k ψ m).neutral, Class.bot _],
    fun ψ => by split_ifs with m; exacts [by simpa using (k ψ m).le, bot_le], On.mono (On.image oN g) r, On.mono (On.image oA g) r,
    fun ψ => by split_ifs with m; exacts [On.mono (On.image (oK ψ m) g) r, Class.bot _]⟩
  refine ⟨g, σ, h σ ⟨c', fun ψ m => ⟨σ.neutral_K ψ, σ.le ψ, ?_, ?_⟩⟩, rfl, rfl, fun _ m => ite_eq_left m, fun _ m => ite_eq_right m⟩
  · simpa [σ, l m] using (k ψ (l m)).le_rk
  · simpa [σ, l m] using (k ψ (l m)).van_le

section
variable (S R) (pw : 0 < w) (p : 0 < η)
include p

variable (w) in
theorem rule₁ : ∀ᶠ σ in systems S R w, ∀ X c, Neutral X → X ≤ σ.N → exc X σ.A ≤ c * (1 - rk σ.A) → rk X ≤ (c + η) * rk σ.N :=
  ⟨η, p, ∅, fun σ h X c n l e => (div_le_iff₀ σ.rk_pos).1 (by linarith [h.1.rk_le n l, (div_le_iff₀ σ.corankPos).2 e])⟩

variable (w) in
theorem le_rk_K (ψ : Profile G) : ∀ᶠ σ in systems S R w, (1 - ψ.mass / w - η) * rk σ.N ≤ rk (σ.K ψ) :=
  ⟨η, p, {ψ}, fun σ h => (le_div_iff₀ σ.rk_pos).1 (S.integral_ord ψ ▸ (h.2 ψ (by simp)).le_rk)⟩

include pw

theorem rule₂ : ∀ᶠ σ in systems S R w, h0 σ.A ⊤ (-w) ≤ η * (1 - rk σ.A) :=
  ⟨η / w, by positivity, ∅, fun σ h => by simpa [pw.ne'] using h.1.h0_le⟩

theorem van_K (ψ : Profile G) : ∀ᶠ σ in systems S R w, van (S.ord ψ) (σ.K ψ) σ.A ≤ η * (1 - rk σ.A) :=
  ⟨η / w, by positivity, {ψ}, fun σ h => by simpa [pw.ne'] using (h.2 ψ (by simp)).van_le⟩
end

theorem van_ord_add (d : Disjoint (ψ.about S.x) (φ.about S.x)) (X Y : S.Ω.Sub Unit) :
    van (S.ord (ψ + φ)) X Y = van (S.ord ψ) X Y + van (S.ord φ) X Y := by
  rw [van_congr (S.ord_add ψ φ), van_add (S.isIdeal _) (S.isIdeal _) (S.ord_disjoint d)]

variable (pw : 0 < w)
include pw

theorem rk_le_of_van (o : On Rᶜ Y) (r : 0 < rk Y) (ψ : Profile G) (p : 0 < γ) : ∀ᶠ σ in systems S R w, ∀ X, Neutral X → X ≤ σ.N ⊓ Y →
    van (S.ord ψ) X σ.A ≤ 4 * γ ^ 2 * w * rk Y * (1 - rk σ.A) → rk X ≤ (max (1 - ψ.mass / w) 0 + 9 * γ) * rk Y * rk σ.N := by
  have m₀ := le_max_right (1 - ψ.mass / w) 0
  have m₁ : w - ψ.mass ≤ max (1 - ψ.mass / w) 0 * w := (div_le_iff₀ pw).1 (by simp [sub_div, pw.ne'])
  generalize max (1 - ψ.mass / w) 0 = c at *
  obtain ⟨φ, m, d⟩ := (ψ.about S.x).exists_disjoint S.x (m := (c + γ) * w) (by positivity)
  have q : 0 < γ ^ 2 * w * rk Y := by positivity
  filter_upwards [rule₁ S R w (mul_pos p r), rule₂ S R pw q, le_rk_K S R w p φ, van_K S R pw q φ] with σ h₁ h₂ h₃ h₄ X n l v
  have n' := Neutral.inf n (σ.neutral_K φ)
  have z := zero_estimate (S.isIdeal (φ + ψ)) n' σ.bdl w
  rw [van_ord_add d, S.integral_ord, Divisor.mass_add, m] at z
  have a := h₁ _ (6 * γ * rk Y) n' (inf_le_right.trans (σ.le φ)) (le_of_mul_le_mul_left (by
    linarith [van_mono (S.isIdeal ψ) n.1 (inf_le_left (b := σ.K φ)) σ.A, van_mono (S.isIdeal φ) (σ.neutral_K φ).1 (inf_le_right (a := X)) σ.A,
      mul_le_mul_of_nonneg_right m₁ (exc_nonneg (X ⊓ σ.K φ) σ.A)]) (mul_pos p pw))
  have b := excess_mono₃ l (inf_le_left : σ.K φ ⊓ Y ≤ _)
  rw [isProduct_inf.excess_tensor_eq (On.indep_compl σ.on_N o) (On.indep_compl (σ.on_K φ) o), excess_of_ge₂ (σ.le φ), excess_eq_rank_sub_rank_inf₂] at b
  rw [m, mul_div_cancel_right₀ _ pw.ne'] at h₃
  linarith [mul_le_mul_of_nonneg_right h₃ r.le]

variable (S R) in
theorem rk_K_le (p : 0 < η) (ψ : Profile G) : ∀ᶠ σ in systems S R w, rk (σ.K ψ) ≤ (max (1 - ψ.mass / w) 0 + η) * rk σ.N := by
  filter_upwards [rk_le_of_van pw (Y := (⊤ : S.Ω.Sub Unit)) (On Rᶜ).top (by simp) ψ (γ := η / 9) (by positivity),
    van_K S R pw (η := 4 * (η / 9) ^ 2 * w) (by positivity) ψ] with σ h v
  exact (h _ (σ.neutral_K ψ) (by simpa using σ.le ψ) (by simpa using v)).trans_eq (by simp [mul_div_cancel₀])

theorem excess_system_kernel_le (y : Neutral Y) (o : On Rᶜ Y) (r : 0 < rk Y) (ψ : Profile G) (p : 0 < γ) : ∀ᶠ σ in systems S R w, ∀ X, Neutral X → X ≤ σ.N ⊓ Y →
    van (S.ord ψ) X σ.A ≤ 3 * γ ^ 2 * w * rk Y * (1 - rk σ.A) → exc X (σ.K ψ) ≤ 10 * γ * rk Y * rk σ.N := by
  obtain c | c := le_total (1 - ψ.mass / w) 0
  · filter_upwards [rk_le_of_van pw o r ψ p] with σ h X n l v
    have := σ.corankPos; have := σ.rk_pos
    refine (excess_le_rk₂ ..).trans ((h X n l (v.trans (by gcongr; norm_num))).trans ?_)
    rw [max_eq_right c, zero_add]; gcongr; norm_num
  filter_upwards [rk_le_of_van pw o r ψ p, van_K S R pw (η := γ ^ 2 * w * rk Y) (by positivity) ψ, le_rk_K S R w p ψ] with σ h h₁ h₂ X n l v
  have n' := Neutral.inf (σ.neutral_K ψ) y
  have a := h _ (Neutral.sup n n') (sup_le l (inf_le_inf_right _ (σ.le ψ))) (by
    linarith [van_sup_le (S.isIdeal ψ) n n' σ.A, van_mono (S.isIdeal ψ) (σ.neutral_K ψ).1 (inf_le_left (b := Y)) σ.A])
  refine (excess_mono₃ le_rfl (inf_le_left (b := Y))).trans ?_
  rw [max_eq_left c] at a
  rw [exc, (On.indep_compl (σ.on_K ψ) o).rk_inf]
  linarith [mul_le_mul_of_nonneg_right h₂ r.le]

theorem excess_le_of_zero_estimate (s : IsSubbundlePair Y' Y) (o' : On Rᶜ Y') (o : On Rᶜ Y) (h : SlopesLe 0 Y' Y t) (l : 0 ≤ w + t) (pγ : 0 < γ) (p : 0 < η) :
    ∃ ε > 0, ∀ᶠ σ in systems S R w, ∀ X (ψ : Profile G), Neutral X → ψ.mass = w + t + γ → exc X (σ.A ⊔ Y) ≤ ε * (1 - rk σ.A) →
      van (S.ord ψ) X (σ.A ⊔ Y') ≤ ε * (1 - rk σ.A) → exc X (σ.A ⊔ Y') ≤ η * (1 - rk σ.A) := by
  obtain ⟨b', b, le⟩ := id s
  have q : 0 < γ * η / 4 := by positivity
  obtain ⟨M, pM, m⟩ := ((eventually_ge_atTop 0).and (((tendsto_h0 (isSubbundlePair_top b)).comp tendsto_neg_atTop_atBot).eventually (ge_mem_nhds q))).exists
  obtain ⟨ε, pε, e⟩ := exists_pos_mul_lt q (w + M + 1)
  refine ⟨ε, pε, ?_⟩
  filter_upwards [rule₂ S R pw q] with σ r X ψ n d x v
  have z := zero_estimate_layer (S.isIdeal ψ) n ⟨Bdl.sup σ.bdl b', Bdl.sup σ.bdl b, sup_le_sup_left le _⟩ l (w + M)
  have h₁ := h0_sup_le σ.bdl s (On.indep_compl σ.on_A o') (On.indep_compl σ.on_A o) w t
  have h₂ := h0_sup_le σ.bdl (isSubbundlePair_top b) (On.indep_compl σ.on_A o) .top_right w M
  rw [S.integral_ord, d] at z
  rw [h.h0_eq s (by simp)] at h₁
  rw [sup_top_eq] at h₂
  refine le_of_mul_le_mul_left ?_ pγ
  linarith [mul_le_mul_of_nonneg_left x (add_nonneg pw.le pM), mul_le_mul_of_nonneg_left e.le σ.corankPos.le,
    mul_le_mul_of_nonneg_left (show h0 Y ⊤ (-M) ≤ _ from m) σ.corankPos.le]

theorem rk_le_of_slopes (b : Bdl B) (o : On Rᶜ B) (h : SlopesLe 0 ⊥ B (ψ.mass - w)) (p : 0 < η) :
    ∃ ε > 0, ∀ᶠ σ in systems S R w, ∀ D, Neutral D → exc D (σ.A ⊔ B) ≤ ε * (1 - rk σ.A) → rk (σ.K ψ ⊓ D) ≤ η * rk σ.N := by
  have q : 0 < η / 4 := by positivity
  obtain ⟨φ, m, d⟩ := (ψ.about S.x).exists_disjoint S.x (mul_pos q pw).le
  obtain ⟨ε, e, z⟩ := excess_le_of_zero_estimate pw (isSubbundlePair_bot b) (Class.bot _) o h (by simp) (mul_pos q pw) q
  refine ⟨ε, e, ?_⟩
  filter_upwards [z, rule₁ S R w q, le_rk_K S R w q φ, van_K S R pw (half_pos e) ψ, van_K S R pw (half_pos e) φ] with σ z h₁ h₂ v v' D n x
  rw [sup_bot_eq] at z
  have n' := Neutral.inf (Neutral.inf (σ.neutral_K ψ) n) (σ.neutral_K φ)
  have a := h₁ _ _ n' (inf_le_right.trans (σ.le φ)) (z _ (φ + ψ) n' (by rw [Divisor.mass_add, m]; ring)
    ((excess_mono₃ (inf_le_left.trans inf_le_right) le_rfl).trans x) (by
      rw [van_ord_add d]
      linarith [van_mono (S.isIdeal φ) (σ.neutral_K φ).1 (inf_le_right (a := σ.K ψ ⊓ D)) σ.A,
        van_mono (S.isIdeal ψ) (K := σ.K ψ ⊓ D ⊓ σ.K φ) (σ.neutral_K ψ).1 (inf_le_left.trans inf_le_left) σ.A]))
  have c := excess_mono₃ ((inf_le_left (b := D)).trans (σ.le ψ)) (le_refl (σ.K φ))
  rw [excess_of_ge₂ (σ.le φ), excess_eq_rank_sub_rank_inf₂] at c
  rw [m, mul_div_cancel_right₀ _ pw.ne'] at h₂
  linarith

end Maass.Descent.Compare
