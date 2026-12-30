import Gln.GaussianModel.AllRanks.CountingFunctions.Sizes
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.NonincreasingFunctionsCost

noncomputable section
namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls Grand Grand.Count Lin.Sub Finset

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {H : Count.Sizes k} {A B N Y K₁ K₂ : Ω.Sub Unit} {s t δ γ Λ : ℝ} {S : Set Site}

def HtLe (H : Count.Sizes k) (A : Ω.Sub Unit) (s : ℝ) : Prop := ∀ h ∈ H, Bdl (h.emb.total A) ∧ ht (h.emb.total A) ≤ s

namespace HtLe

theorem mono (a : HtLe H A s) (l : s ≤ t) : HtLe H A t := fun h m => (a h m).imp_right l.trans'

theorem const (a : k A) : HtLe H A 0 := fun h _ => neutral_iff_le.1 (h.neutral a)

theorem inf (a : HtLe H A s) (b : HtLe H B t) : HtLe H (A ⊓ B) (s + t) := fun h m => by
  simpa using And.intro (Bdl.inf (a h m).1 (b h m).1) ((ht_inf_le (a h m).1 (b h m).1).trans (add_le_add (a h m).2 (b h m).2))

theorem sup (a : HtLe H A s) (b : HtLe H B t) : HtLe H (A ⊔ B) (s + t) := fun h m => by
  simpa using And.intro (Bdl.sup (a h m).1 (b h m).1) ((ht_sup_le (a h m).1 (b h m).1).trans (add_le_add (a h m).2 (b h m).2))

theorem copy (a : HtLe H A s) (g) : HtLe H (perm g A) s := fun h m => by
  rw [h.emb.total.map_perm, subbundle_perm_iff, ht_perm g (a h m).1]; exact a h m

theorem of_tilt (a : ∀ h ∈ H, ∀ T > 0, tiltHt T (h.emb A) ≤ s) : HtLe H A s := fun h m => by
  refine bdl_and_height_le_of_approximation fun ε e => ?_
  obtain ⟨T, T0, big⟩ : ∃ T > 0, s ≤ T * ε := ⟨max s 1 / ε, by positivity, by simp [e.ne']⟩
  obtain ⟨Y, y, -, eq⟩ := exists_tiltHt' T0.le (h.emb.total A)
  have l : tiltHt T (h.emb.total A) ≤ s := a h m T T0
  exact ⟨Y, y, le_of_mul_le_mul_left (by linarith [ht_nonneg y]) T0, by linarith [mul_nonneg T0.le (dist_nonneg (x := Y) (y := h.emb.total A))]⟩

theorem of_size (x : H.Size (sys N B) s) : HtLe H (N ⊓ B) (exc N B * s) := of_tilt fun h m T p => by
  obtain ⟨n, -, q⟩ := Sys.over_sys.1 x.over
  grw [← x.le p.le, ← H.le_tilt m _ p.le, h.excess_mul_tilt_eq_tiltHt n trivial p.le]
  exact (congrArg _ (h.emb.total.map_inf N B)).le

end HtLe

namespace Sum

theorem exists_meet (i : Indep B A) (y : HtLe H Y s) (m : ℕ) :
    ∃ Z Q : Ω.Sub Unit, Indep Q A ∧ rk Q = rk B ^ m ∧ dist Z (Q ⊔ A) ≤ m * dist Y (B ⊔ A) ∧ HtLe H Z (m * s) := by
  obtain ⟨S, T, cS, cT, d, a, b⟩ := i.symm.exists_countable
  induction m with
  | zero => exact ⟨⊤, ⊤, by simp, by simp, by simp, by simpa using HtLe.const (H := H) k.top⟩
  | succ m ih =>
    obtain ⟨Z, Q, j, r, near, z⟩ := ih
    obtain ⟨U, cU, q⟩ := exists_on Q
    obtain ⟨g, fix, new⟩ := exists_copy cS cT (cU.union cS) d
    rw [Set.disjoint_union_left] at new
    have j' := (On.indep a (On.image b g) new.2).symm
    refine ⟨Z ⊓ perm g Y, Q ⊓ perm g B, j.inf_left j', by simp [(On.indep q (On.image b g) new.1).rk_inf, r, pow_succ], ?_,
      (z.inf (y.copy g)).mono (by push_cast; linarith)⟩
    have e : Q ⊓ perm g B ⊔ A = (Q ⊔ A) ⊓ perm g (B ⊔ A) := by simpa [On.fixed a fix] using inf_sup_pow j j'
    grw [e, dist_inf_inf, Emb.dist_eq, near]; push_cast; linarith

theorem exists_cancel (i : Indep B A) (p : 0 < 1 - rk B) (y : HtLe H Y ((1 - rk B) * s)) (s0 : 0 ≤ s) (δ0 : 0 ≤ δ)
    (near : dist Y (B ⊔ A) ≤ (1 - rk B) * δ) {M : ℝ} (M0 : 0 < M) : ∃ Z, dist Z A ≤ (M + 1) * δ + M⁻¹ ∧ HtLe H Z ((M + 1) * s) := by
  obtain ⟨m, lo, hi⟩ : ∃ m : ℕ, M ≤ m * (1 - rk B) ∧ m * (1 - rk B) ≤ M + 1 := by
    refine ⟨⌈M / (1 - rk B)⌉₊, (div_le_iff₀ p).1 (Nat.le_ceil _), ?_⟩
    grw [(Nat.ceil_lt_add_one (div_pos M0 p).le).le, add_mul, div_mul_cancel₀ _ p.ne']; simp
  have decay (m : ℕ) : rk B ^ m * (1 + m * (1 - rk B)) ≤ 1 := by
    have := rk_nonneg B
    grw [one_add_mul_le_pow (by linarith) m, ← mul_pow]
    exact pow_le_one₀ (by positivity) (by nlinarith)
  obtain ⟨Z, Q, -, r, d, z⟩ := exists_meet i y m
  have thin : dist (Q ⊔ A) A ≤ M⁻¹ := by
    rw [dist_comm, dist_of_le le_sup_right, ← one_div]
    exact (excess_le_rk₂ Q A).trans ((le_div_iff₀ M0).2 (by nlinarith [r ▸ decay m, rk_nonneg Q]))
  exact ⟨Z, by grw [dist_triangle Z (Q ⊔ A), d, thin, near, ← mul_assoc, hi], z.mono (by grw [← mul_assoc, hi])⟩

variable [Complete Ω]

theorem exists_span (r : k.Rich) (i₁ : IsMinimiser k Λ N B K₁) (i₂ : IsMinimiser k ((1 + δ) * Λ) N B K₂) (le : K₂ ≤ K₁) (p : 0 < Λ) (δ0 : 0 ≤ δ)
    (n : On S N) (b : On S B) (o₁ : On S K₁) (o₂ : On S K₂) (a : On Sᶜ A)
    (h : rawHull k (2 * Λ) N (B ⊔ A) ≤ rawHull k (2 * Λ) N B * (1 - rk A) + γ * Λ) :
    ∃ K, k K ∧ K ≤ K₁ ∧ 2 * exc K (B ⊔ K₂ ⊔ A) + rk A * exc K₁ (B ⊔ K₂) - exc K (B ⊔ K₂) ≤ δ * exc K₁ (B ⊔ K₂) + γ := by
  have l : 0 ≤ 2 * Λ := by positivity
  have more {P Q : Ω.Sub Unit} (c : k P) (p : On S P) (q : On S Q) : rawHull k (2 * Λ) P Q * (1 - rk A) ≤ rawHull k (2 * Λ) P (Q ⊔ A) := by
    simpa [excess_of_ge₂] using le_unnormalisedHull_inf_sup (M := ⊤) r l c k.top p q (by simp) a
  have i := isMinimiser i₁.mem l (B ⊔ K₂ ⊔ A)
  refine ⟨_, i.mem, i.le, le_of_mul_le_mul_left ?_ p⟩
  have c₁ := unnormalisedHull_add_quot i₁.mem l i₁.le (B ⊔ A)
  have c₂ := unnormalisedHull_add_quot i₂.mem l le (B ⊔ A)
  rw [sup_right_comm] at c₁ c₂
  have a1 : 0 ≤ 1 - rk A := sub_nonneg.2 (rk_le_one A)
  have top := (i₁.layer i₂ l).2.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (exc_nonneg ..))
  have low := (i₁.unnormalisedHull_self p.le le_rfl (le_sup_left (b := K₂))).ge.trans (rawHull_le p.le i.mem)
  have z : 0 ≤ rk A * δ * Λ * exc K₁ (B ⊔ K₂) := by have := rk_nonneg A; have := exc_nonneg K₁ (B ⊔ K₂); positivity
  linear_combination h + c₁ + c₂ + more i₂.mem o₂ b + more i₁.source n ((On S).sup b o₁) + (1 - rk A) * i₁.split l +
    (1 - rk A) * (i₂.restrict i₁.mem le i₁.le).split l + (1 - rk A) * top - i.eq + low + z

theorem exists_quotient (r : k.Rich) (n : k N) (y : k Y) (le : Y ≤ N) (i : Indep N A) (j : Indep B A) (b : HtLe H (N ⊓ B) s) :
    ∃ Q Z : Ω.Sub Unit, Indep Q A ∧ 1 - rk Q = exc N B ∧ HtLe H Z s ∧ dist Z (Q ⊔ A) ≤ 2 * exc Y (B ⊔ A) + rk A * exc N B - exc Y B := by
  obtain ⟨C, c, ic, compl⟩ := Lower.exists_compl_indep r n i.symm
  have ind := (i.inf_left j).sup_left ic.symm
  have meet : N ⊓ (N ⊓ B ⊔ C) = N ⊓ B := by rw [inf_comm, sup_inf_assoc_of_le _ inf_le_left, compl.symm.inf_eq_bot, sup_bot_eq]
  have same {X} (l : X ≤ N) : exc X (N ⊓ B ⊔ C) = exc X B := by rw [← excess_inf_right_of_le₂ l, meet, excess_inf_right_of_le₂ l]
  have e : 1 - rk (N ⊓ B ⊔ C) = exc N B := by rw [← same le_rfl, exc, ← sup_assoc, sup_inf_self, compl.sup_eq_top]; simp
  refine ⟨_, Y ⊔ (N ⊓ B ⊔ C), ind, e, by simpa using (HtLe.const y).sup (b.sup (.const c)), ?_⟩
  have x : exc (Y ⊔ (N ⊓ B ⊔ C)) (N ⊓ B ⊔ C ⊔ A) ≤ exc Y (B ⊔ A) := by
    have d : N ⊓ B ⊔ A = (N ⊔ A) ⊓ (B ⊔ A) := by simpa using inf_sup_pow i j
    grw [excess_sup_le₂, excess_eq_zero₂.2 (le_sup_left (b := A)), add_zero, ← excess_inf_right_of_le₂ (le_sup_of_le_left (b := A) le) (B ⊔ A), ← d]
    exact excess_mono₃ le_rfl (sup_le_sup_right le_sup_left _)
  have u : rk (Y ⊔ (N ⊓ B ⊔ C)) - rk (N ⊓ B ⊔ C) = _ := same le
  rw [dist_eq_two_mul_excess, ind.rk_sup]
  linear_combination 2 * x - u + rk A * e

theorem exists_near (r : k.Rich) {O : Sys Ω} (o : H.Size O s) {J : ℕ} {κ M : ℝ} (κ0 : 0 < κ) (δ0 : 0 < δ) (M0 : 0 < M) (a : 0 < 1 - rk A)
    (lo : κ ≤ O.hull k κ) (hi : O.hull k ((1 + δ) ^ J * κ) ≤ (1 + δ) ^ J * κ / 2)
    (h : ∀ i < J, (O * sys ⊤ A).hull k (2 * ((1 + δ) ^ i * κ)) ≤ O.hull k (2 * ((1 + δ) ^ i * κ)) + δ / (2 * J) * ((1 + δ) ^ i * κ)) :
    ∃ Z, dist Z A ≤ (M + 1) * (2 * δ) + M⁻¹ ∧ HtLe H Z ((M + 1) * (2 * J * s)) := by
  obtain ⟨S, cS, oA⟩ := exists_on A
  obtain ⟨N, B, T, -, d, n, b, rfl⟩ := O.exists_off cS
  replace oA : On Tᶜ A := On.mono oA d.subset_compl_right
  obtain ⟨kn, -, p⟩ := Sys.over_sys.1 o.over
  rw [Sys.hull_sys] at lo hi
  let K (i : ℕ) := minimiser k ((1 + δ) ^ i * κ) N B
  have best (i : ℕ) : IsMinimiser k ((1 + δ) ^ i * κ) N B (K i) := isMinimiser kn (by positivity) B
  have oK (i) : On T (K i) := on_minimiser (by positivity) n b
  have anti (i) : K (i + 1) ≤ K i := (best i).le_of_lt (best (i + 1)) (by gcongr <;> linarith) le_rfl le_rfl
  have total : exc N B / 2 ≤ ∑ i ∈ range J, exc (K i) (B ⊔ K (i + 1)) := by
    rw [sum_excess_chain_eq_sub fun i _ => anti i, show K 0 = N from minimiser_eq_self kn (by positivity) (by simpa using (le_div_iff₀ p).1 lo)]
    have : exc (K J) B ≤ exc N B / 2 :=
      le_of_mul_le_mul_left (by linarith [(best J).mul_share_le, (div_le_iff₀ p).1 hi]) (by positivity : 0 < (1 + δ) ^ J * κ)
    linarith
  have J0 : 0 < J := Nat.pos_of_ne_zero (by rintro rfl; rw [sum_range_zero] at total; linarith)
  obtain ⟨i, m, share⟩ := exists_le_of_sum_le (f := fun _ => exc N B / (2 * J)) (nonempty_range_iff.2 J0.ne')
    (total.trans' (by rw [sum_const, card_range, nsmul_eq_mul]; field_simp; rfl))
  have defect := h i (mem_range.1 m)
  rw [sys_mul n b (by simp) oA, Sys.hull_sys, Sys.hull_sys, excess_inf_sup_of_on_compl₂ n b (by simp) oA, show exc ⊤ A = 1 - rk A by simp [excess_of_ge₂],
    inf_top_eq, div_le_iff₀ (by positivity), add_mul, ← mul_assoc (_ / exc N B), div_mul_cancel₀ _ p.ne'] at defect
  obtain ⟨Y, y, le, near⟩ := exists_span (γ := δ * (exc N B / (2 * J))) r (best i) (by simpa only [pow_succ', mul_assoc] using best (i + 1))
    (anti i) (by positivity) δ0.le n b (oK _) (oK _) oA (defect.trans (add_le_add le_rfl (by
      grw [sub_le_self 1 (rk_nonneg A)]; exact le_of_eq (by ring))))
  have size : HtLe H (K i ⊓ (B ⊔ K (i + 1))) (exc N B * s) := by
    rw [← inf_sup_assoc_of_le _ (anti i), ← inf_eq_left.2 (best i).le, inf_assoc]
    simpa using ((HtLe.const (best i).mem).inf (.of_size o)).sup (.const (best (i + 1)).mem)
  obtain ⟨Q, Z, ind, e, z, dz⟩ := exists_quotient r (best i).mem y le (On.indep_compl (oK i) oA) (On.indep_compl ((On T).sup b (oK _)) oA) size
  rw [← e] at share near dz
  have s0 := o.nonneg
  refine exists_cancel ind (share.trans_lt' (by positivity)) (z.mono ?_) (by positivity) (by positivity) ?_ M0
  · grw [(div_le_iff₀ (by positivity)).1 share, mul_assoc]
  · linear_combination dz + near + δ * share

end Sum
end FormsAsCovers.Tuples
