import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Defs
import Gln.GaussianModel.RankTwo.Descent.Classes.Order

noncomputable section
namespace SteinbergRankThree.Descent.Truth
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls RankTwoForms RankTwoForms.Surf RankTwoForms.Hybrid RankTwoForms.Descent

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {X B R : Sys (Fun k)} {α : S.SystemClass₂} {ε κ b c η h : ℝ}

def HasSmallHeightSubsystem (B : Sys (Fun k)) (α : S.SystemClass₂) (c η h : ℝ) : Prop := ∃ Q N A C Y,
  S.V.const Q ∧ Q ≠ ⊥ ∧ sys N A = B * sys Q ⊥ ∧ S.V.const C ∧ C ≤ N ∧ S.V.Subsheaf Y ∧ Y ≤ C ∧
    exc N C ≤ c * exc N A ∧ exc Y A ≤ η * exc N A ∧ exc C Y ≤ 4 * exc N A ∧ dot α (S.chern Y) ≤ h * exc N A

private theorem excess_near {N A N' A' : (Fun k).Sub Unit} (l : N' ≤ N) (d : dist (N' ⊓ A') (N' ⊓ A) ≤ c) (g : exc N (N' ⊔ A) ≤ c) :
    exc (N' ⊓ A') A ≤ c ∧ exc (N' ⊓ A) A' ≤ c ∧ exc N A - 2 * c ≤ exc N' A' ∧ exc N' A' ≤ exc N A + c := by
  have a : exc (N' ⊓ A') A ≤ c := ((excess_mono₃ le_rfl inf_le_right).trans (excess_le_dist₂ ..)).trans d
  have b : exc (N' ⊓ A) A' ≤ c := ((excess_mono₃ le_rfl inf_le_right).trans (excess_le_dist₂ ..)).trans ((dist_comm ..).trans_le d)
  rw [sup_comm, exc_sup_eq_sub_of_le l] at g
  exact ⟨a, b, by linarith [excess_le_add_inf₂ N' A A'], by linarith [excess_le_add_inf₂ N' A' A, excess_mono₃ l (le_refl A)]⟩

theorem small_height_of_incl (i : Sys.Incl S.V.const ε X R) (j : Sys.Incl S.V.const ε B R) (x : S.Fixed X) (o : B.Over S.V.const S.V.field)
    (r : R.Over S.V.const S.V.field) (nef : Nef α) (e0 : 0 < ε) (e1 : ε ≤ 1 / 4) (k0 : 0 < κ) (b1 : b ≤ 1)
    (few : R.hull S.V.const (2 / ε * κ) < (1 + ε) * κ) (many : b * κ ≤ X.hull S.V.const κ) (low : dot α (S.cls X) ≤ h) :
    HasSmallHeightSubsystem B α ((1 + 4 * ε) * (1 - b + 4 * ε) * κ) (6 * ε) ((1 + 4 * ε) * (1 + ε) * h) := by
  obtain ⟨N, A, rfl⟩ := R.exists_rep
  obtain ⟨P, N₁, A₁, p, p0, eq₁, l₁, d₁, g₁⟩ := Sys.incl_sys_iff.1 i
  obtain ⟨Q, N₂, A₂, q, q0, eq₂, l₂, d₂, g₂⟩ := Sys.incl_sys_iff.1 j
  obtain ⟨out₁, in₁, lo₁, hi₁⟩ := excess_near l₁ d₁ g₁
  obtain ⟨-, in₂, lo₂, -⟩ := excess_near l₂ d₂ g₂
  obtain ⟨-, -, r0⟩ := Sys.over_sys.1 r
  obtain ⟨n₂, -⟩ := Sys.over_sys.1 (eq₂ ▸ o.mul (Sys.over_const q q0))
  obtain ⟨fixed, zero⟩ := cls_const (S := S) (Sys.over_const p p0)
  obtain ⟨n₁, a₁, r₁, y₁⟩ := fixed_sys.1 (eq₁ ▸ x.mul fixed)
  rw [← Sys.hull_mul_const S.rich x.isOver.source (Sys.over_const p p0) k0.le, ← eq₁, Sys.hull_sys, le_div_iff₀ r₁] at many
  rw [Sys.hull_sys, div_lt_iff₀ r0] at few
  obtain ⟨K, c, few⟩ : ∃ K, S.V.const K ∧ exc N K + 2 / ε * κ * exc K A < (1 + ε) * κ * exc N A := by
    by_contra! no; exact few.not_ge (le_rawHull no)
  have rel : exc K A ≤ ε * exc N A := by
    have := (le_add_of_nonneg_left (exc_nonneg N K)).trans few.le
    field_simp at this
    nlinarith [mul_pos e0 r0]
  have r₂ : exc N A ≤ (1 + 4 * ε) * exc N₂ A₂ := by grw [← lo₂]; nlinarith [mul_pos e0 r0]
  have half : exc N A ≤ 2 * exc N₂ A₂ := by nlinarith only [lo₂, e1, r0]
  have y := Class.sup _ y₁ (subsheaf_const c)
  refine ⟨Q, N₂, A₂, (N₁ ⊔ K) ⊓ N₂, (N₁ ⊓ A₁ ⊔ K) ⊓ N₂, q, q0, eq₂, Class.inf _ (Class.sup _ n₁ c) n₂, inf_le_right,
    Class.inf _ y (subsheaf_const n₂), by gcongr; exact inf_le_left, ?_, ?_, ?_, ?_⟩
  · have : 0 ≤ 1 - b := by linarith
    trans (1 - b + 4 * ε) * κ * exc N A
    · grw [excess_inf_self₂, l₂, sup_comm, exc_sup_eq_sub_of_le l₁]
      grw [unnormalisedHull_le_add_inf n₁ k0.le A₁ A, rawHull_le k0.le c, in₁] at many
      have one : 1 * κ * exc K A ≤ 2 / ε * κ * exc K A := by gcongr; exacts [exc_nonneg .., (one_le_div e0).2 (by linarith)]
      have : (b - 2 * ε) * κ * exc N A ≤ exc N₁ K + κ * exc K A + κ * (ε * exc N A) := by
        obtain b0 | b0 := le_total 0 b
        · grw [← many, ← lo₁]; linarith [show 0 ≤ (1 - b) * κ * ε * exc N A by positivity]
        · have := exc_nonneg N₁ K; have := exc_nonneg K A
          exact le_trans (b := 0) (by nlinarith only [b0, e0, mul_pos k0 r0]) (by positivity)
      linarith
    · grw [r₂]; linarith
  · grw [excess_triangle₄ _ (A ⊓ N₂), excess_inf_right_le, excess_sup_le₂, out₁, rel, inf_comm, in₂, half]; linarith
  · grw [excess_inf_right_le, excess_sup_right_le, excess_self_inf₃, hi₁]; nlinarith only [half, e1, r0]
  · have := ((poles_inf_le y (subsheaf_const n₂)).trans ((poles_sup_le y₁ (subsheaf_const c)).add (.refl _))).dot nef
    rw [poles_const c, poles_const n₂, poles_kernel n₁ a₁, eq₁, cls_mul x fixed, zero, poles_eq_chern] at this
    simp only [add_zero, dot_smul_right] at this
    have h0 := (nef.dot_nonneg (nef_cls X)).trans low
    grw [this, low, hi₁, r₂]; linarith

theorem HasSmallHeightSubsystem.lower {K F : RankTwoForms.Ground} {e : K.Hom F} {α} {B : Sys (Fun K.k)} (x : HasSmallHeightSubsystem (Fun.sys e.emb.toPoint B) α c η h) (low : Lowering e α) :
    HasSmallHeightSubsystem B ((1, 0) : K.S.SystemClass₂) c η h := by
  obtain ⟨Q₀, N, A, C, Y, q₀, z₀, eq, cc, l, y, l', corank, move, size, height⟩ := x
  obtain ⟨N, A, Q, T, t, n, a, o, q, z, rfl, rfl, rfl⟩ : ∃ (N' A' Q : _) (T : Set Site), T.Countable ∧ On T N' ∧ On T A' ∧ On Tᶜ Q ∧ F.S.V.const Q ∧ Q ≠ ⊥ ∧
      sys N' A' = B ∧ Q ⊓ Fun.map e.emb N' = N ∧ Fun.map e.emb A' = A := by
    obtain ⟨N', A', rfl⟩ := B.exists_rep
    obtain ⟨T, t, n, a⟩ := Sys.exists_sites N' A'
    obtain ⟨Q, Z, U, -, d, o, -, same⟩ := (sys Q₀ ⊥).exists_off t
    obtain ⟨g₀, rfl, rfl⟩ := sys_eq_iff.1 same.symm
    rw [← same, funSys_eq, sysAt_sys, Fun.point_toPoint, Fun.point_toPoint, mul_comm,
      sys_mul_of_disjoint d.symm o (by simp) (SitedFieldEmbedding.on _ n) (SitedFieldEmbedding.on _ a)] at eq
    obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 eq.symm
    exact ⟨perm g N', perm g A', perm g (perm g₀ Q₀), g '' T, t.image _, On.image n g, On.image a g,
      Set.image_compl_eq g.bijective ▸ On.image (On.compl o d) g, by simpa, by simpa [← rk_eq_zero] using z₀, by simp, by simp, by simp⟩
  obtain ⟨U, u, on⟩ := exists_on_family ![Q, C, Y]
  obtain ⟨R, r, big, d⟩ := Limit.exists_infinite (t.union u)
  obtain ⟨d, d'⟩ := Set.disjoint_union_right.1 d
  obtain ⟨δ, -, low⟩ := low R r big
  obtain ⟨oq, oc, oy⟩ : On Rᶜ Q ∧ On Rᶜ C ∧ On Rᶜ Y := have h i := On.compl (on i) d'; ⟨h 0, h 1, h 2⟩
  have const {C : (Fun F.k).Sub Unit} (c : F.S.V.const C) (o : On Rᶜ C) : K.S.V.const (δ.upow _ C) := by
    rw [Surf.const_eq] at c ⊢
    obtain ⟨C, -, rfl⟩ := c
    exact ⟨δ C, trivial, (δ.degenerationUltrapower_diag _ ((SitedFieldEmbedding.on_iff _).1 o)).symm⟩
  obtain ⟨y', low⟩ := low Y y oy
  generalize δ.upow (Filter.hyperfilter ℕ) = δ at *
  have oa := (Fun.map e.emb).on (On.compl a d)
  have on := Class.inf _ oq ((Fun.map e.emb).on (On.compl n d))
  have off := δ.toDegenerates.off d.symm oq o
  have source : δ (Q ⊓ Fun.map e.emb N) = δ Q ⊓ N := by simpa using δ.toDegenerates.map_inf d.symm oq o n
  have kernel : δ (Fun.map e.emb A) = A := by simpa using δ.base (On.compl a d)
  have rank : exc (Q ⊓ Fun.map e.emb N) (Fun.map e.emb A) = exc (δ Q ⊓ N) A := by
    have h := excess_inf_sup_of_on_compl₂ n a off (Class.bot _)
    have h' := excess_inf_sup_of_on_compl₂ ((Fun.map e.emb).on n) ((Fun.map e.emb).on a) o (Class.bot _)
    rw [sup_bot_eq, inf_comm] at h h'
    rw [h, h']; simp [δ.rk_eq oq]
  rw [rank] at corank move size height
  exact ⟨δ Q, δ Q ⊓ N, A, δ C, δ Y, const q oq, by rwa [Ne, ← rk_eq_zero, δ.rk_eq oq, rk_eq_zero],
    by rw [sys_mul n a off (Class.bot _), sup_bot_eq, inf_comm], const cc oc, source ▸ δ.mono oc on l, y', δ.mono oy oc l',
    (source ▸ δ.exc_value_le₂ on oc).trans corank, (kernel ▸ δ.exc_value_le₂ oy oa :).trans move, (δ.exc_value_le₂ oc oy).trans size, low.trans height⟩

end SteinbergRankThree.Descent.Truth
