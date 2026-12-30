import Gln.GaussianModel.RankTwo.Multipliers.Balls.Matrix.SubmoduleLattice
import Gln.GaussianModel.MaassForms.Variety.Hull.SourceKernel

noncomputable section
namespace RankTwoForms.Spot
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset

variable {Ω L : Lin} [Tensor Ω] [Tensor L] {k F : SubField Ω} {ψ : Spot k F L} {U : Set Site} {C A Y : Ω.Sub Unit} {P P' P'' Q Q' : L.Sub Unit}

theorem excess_step_le₂ (p : ψ.Keeps U P) (p' : ψ.Keeps U P') (q : ψ.Keeps U Q) (q' : ψ.Keeps U Q') (l : P' ≤ P) (l' : Q' ≤ Q)
    (c : F C) (a : F A) (oc : On (U ∪ ψ.sites)ᶜ C) (oa : On (U ∪ ψ.sites)ᶜ A) (r : rk C = rk A) :
    exc (P' ⊔ P ⊓ ψ C) (Q' ⊔ Q ⊓ ψ A) ≤ (1 - rk A) * exc P' Q' + rk A * exc P Q + (exc (P ⊓ Q ⊓ ψ C) (P' ⊔ ψ A) - exc (P ⊓ Q' ⊓ ψ C) (P' ⊔ ψ A)) := by
  have := RankLattice.isModular (α := L.Sub Unit)
  have m := p.inf q
  have h₁ := p.rk_layer p' c oc
  have h₂ := m.rk_layer (p'.inf q) c oc
  have h₃ := m.rk_layer (p.inf q') a oa
  have h₄ := m.rk_layer ((p'.inf q).sup (p.inf q')) a oa
  rw [excess_of_ge₂ (by order)] at h₁ h₂ h₃ h₄
  have h₅ := rk_sup_add_inf (P' ⊓ Q) (P ⊓ Q')
  rw [show P' ⊓ Q ⊓ (P ⊓ Q') = P' ⊓ Q' by order] at h₅
  have h₆ := rk_sup_add_inf (P' ⊓ Q ⊔ P ⊓ Q ⊓ ψ C) (P ⊓ Q' ⊔ P ⊓ Q ⊓ ψ A)
  rw [show P' ⊓ Q ⊔ P ⊓ Q ⊓ ψ C ⊔ (P ⊓ Q' ⊔ P ⊓ Q ⊓ ψ A) = P ⊓ Q ⊓ ψ C ⊔ (P' ⊓ Q ⊔ P ⊓ Q' ⊔ P ⊓ Q ⊓ ψ A) by ac_rfl] at h₆
  have h₇ : rk ((P' ⊓ Q ⊔ P ⊓ Q ⊓ ψ C) ⊓ (P ⊓ Q' ⊔ P ⊓ Q ⊓ ψ A)) ≤ rk ((P' ⊔ P ⊓ ψ C) ⊓ (Q' ⊔ Q ⊓ ψ A)) := by gcongr <;> simp
  have h₈ : exc (P ⊓ Q ⊓ ψ C) (P' ⊓ Q ⊔ P ⊓ Q' ⊔ P ⊓ Q ⊓ ψ A) ≤ exc (P ⊓ Q ⊓ ψ C) (P' ⊔ ψ A ⊔ P ⊓ Q' ⊓ ψ C) := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
    refine sub_le_sub_left (rk_mono (le_inf inf_le_left ?_)) _
    have e := (p'.sup (p.inf q')).inf_sup q a oa
    rw [sup_comm P', sup_inf_assoc_of_le _ (by order), sup_comm _ (P' ⊓ Q)] at e
    rw [inf_comm _ (ψ A), ← sup_inf_assoc_of_le (ψ A) (z := P ⊓ Q) (by order), e]
    order
  rw [Hulls.exc_sup_eq_sub_of_le (c := P ⊓ Q' ⊓ ψ C) (by gcongr), exc.eq_1 _ (_ ⊔ _ ⊔ _)] at h₈
  rw [r] at h₁ h₂
  rw [excess_eq_rank_sub_rank_inf₂ (P' ⊔ _), excess_eq_rank_sub_rank_inf₂ P', excess_eq_rank_sub_rank_inf₂ P]
  linarith [congr($h₅ * rk A)]

theorem excess_piece_le₂ {a b : L.Sub Unit} (p : ψ.Keeps U P) (p' : ψ.Keeps U P') (p'' : ψ.Keeps U P'') (ka : ψ.Keeps U a) (kb : ψ.Keeps U b) (y : F Y) (o : On (U ∪ ψ.sites)ᶜ Y) :
    exc (P' ⊓ b ⊔ P ⊓ ψ Y ⊓ b) (P'' ⊔ P' ⊓ ψ Y ⊔ a) ≤ (1 - rk Y) * exc (P' ⊓ b) (P'' ⊔ a) + rk Y * exc (P ⊓ b) (P' ⊔ a) := by
  refine (excess_sup_le₂ ..).trans (add_le_add ?_ ?_)
  · refine (excess_mono₃ le_rfl (d := P'' ⊔ a ⊔ P' ⊓ b ⊓ ψ Y) (by order)).trans_eq ?_
    rw [Hulls.exc_sup_eq_sub_of_le inf_le_left, (p'.inf kb).excess_inf_value_eq_mul_rank (p''.sup ka) y o]; ring
  · refine (excess_mono₃ le_rfl (d := ψ Y ⊓ (P' ⊔ a)) (by rw [inf_comm, p'.sup_inf ka y o]; order)).trans_eq ?_
    rw [inf_right_comm, Hulls.excess_inf_right_of_le₂ inf_le_right, (p.inf kb).excess_inf_value_eq_mul_rank (p'.sup ka) y o, mul_comm]

private theorem sum_mix_le {f g e : ℕ → ℝ} {r c d : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (h : ∀ N, ∑ i ∈ range N, f i ≤ c) (h' : ∀ N, ∑ i ∈ range N, e i ≤ d)
    (z : g 0 ≤ (1 - r) * f 0) (s : ∀ i, g (i + 1) ≤ (1 - r) * f (i + 1) + r * f i + e i) : ∀ N, ∑ i ∈ range N, g i ≤ c + d
  | 0 => add_nonneg (h 0) (h' 0)
  | N + 1 => by
    have a := sum_le_sum fun i (_ : i ∈ range N) => s i
    have b := h (N + 1)
    rw [sum_range_succ'] at b ⊢
    simp only [sum_add_distrib, ← mul_sum] at a
    nlinarith [h N, h' N]

variable {T : ℕ → Set Site} {C A : ℕ → Ω.Sub Unit} {f : ℕ → L.Sub Unit} {δ : ℝ} {m : ℕ}
  (t : Pairwise fun i j => Disjoint (T i) (T j)) (u : ∀ i, Disjoint (U ∪ ψ.sites) (T i)) (c : ∀ i, F (C i)) (a : ∀ i, F (A i))
  (oc : ∀ i, On (T i) (C i)) (oa : ∀ i, On (T i) (A i)) (r : ∀ i, rk (C i) = rk (A i)) (keeps : ∀ j, ψ.Keeps U (f j)) (anti : Antitone f) (top : f 0 = ⊤)
  (small : ∀ i N, ∑ j ∈ range N, exc (f j ⊓ ψ (C i)) (f (j + 1) ⊔ ψ (A i)) ≤ δ)
include t u c a oc oa r keeps anti top small

theorem exists_walk (m K d : ℕ) : ∃ (V : Set Site) (P Q : ℕ → L.Sub Unit), (∀ i ≥ d, Disjoint (V ∪ ψ.sites) (T i)) ∧ (∀ j, ψ.Keeps V (P j)) ∧ (∀ j, ψ.Keeps V (Q j)) ∧
    Antitone P ∧ Antitone Q ∧ Q 0 = ⊤ ∧ (∀ j, sorted (fun i => ψ (C i)) d j ≤ P j) ∧ (∀ j, Q (j + m) ≤ sorted (fun i => ψ (A i)) d j ⊔ f m) ∧
    (∀ j, ψ.Keeps V (sorted (fun i => ψ (A i)) d j)) ∧ U ⊆ V ∧ (∀ i ≥ d, ∀ N, ∑ j ∈ range N, exc (P j ⊓ ψ (C i)) (P (j + 1) ⊔ ψ (A i)) ≤ δ) ∧
    ∀ N, ∑ j ∈ range N, ∑ s ∈ range K, exc (P j) (Q (j - s)) ≤ d * δ := by
  induction d with
  | zero =>
    refine ⟨U, f, f, fun i _ => u i, keeps, keeps, anti, anti, top, fun j => by cases j <;> simp [top], fun j => le_sup_of_le_right (anti (by simp)),
      .sorted (by simp), subset_rfl, fun i _ => small i, fun N => ?_⟩
    simp [excess_eq_zero₂.2 (anti (Nat.sub_le ..))]
  | succ d h =>
    obtain ⟨V, P, Q, v, p, q, ap, aq, q0, lo, hi, ks, sub, flux, walk⟩ := h
    have fc (i) (l : d ≤ i) := On.compl (oc i) (v i l)
    have fa (i) (l : d ≤ i) := On.compl (oa i) (v i l)
    have kc (i) : ψ.Keeps (V ∪ T i) (ψ (C i)) := keeps_value (c i) (On.compl (oc i) ((u i).mono_left (by simp))) (On.inr (oc i))
    have ka (i) : ψ.Keeps (V ∪ T i) (ψ (A i)) := keeps_value (a i) (On.compl (oa i) ((u i).mono_left (by simp))) (On.inr (oa i))
    have up {Z i} (z : ψ.Keeps V Z) : ψ.Keeps (V ∪ T i) Z := z.mono (by simp)
    have v' (i) (l : d + 1 ≤ i) : Disjoint (V ∪ T d ∪ ψ.sites) (T i) := by
      rw [Set.union_right_comm]; exact (v i (by omega)).union_left (t (by omega))
    refine ⟨V ∪ T d, fun j => P j ⊔ P (j - 1) ⊓ ψ (C d), fun j => Q j ⊔ Q (j - 1) ⊓ ψ (A d), v', fun j => (up (p _)).sup ((up (p _)).inf (kc d)),
      fun j => (up (q _)).sup ((up (q _)).inf (ka d)), fun i j l => sup_le_sup (ap l) (inf_le_inf_right _ (ap (by omega))),
      fun i j l => sup_le_sup (aq l) (inf_le_inf_right _ (aq (by omega))), by simp [q0], ?_, ?_, ?_, sub.trans (by simp), fun i l => ?_, ?_⟩
    · rintro (_ | j)
      exacts [le_sup_of_le_left (by simpa using lo 0), sup_le_sup (lo _) (inf_le_inf_right _ (lo j))]
    · rintro (_ | j)
      · simp
      have := inf_le_inf_right (ψ (A d)) (hi j)
      rw [(ks j).sup_inf ((keeps m).mono sub) (a d) (fa d le_rfl)] at this
      simp only [sorted_succ, show j + 1 + m - 1 = j + m by omega]
      exact (sup_le_sup (hi _) this).trans (by order)
    · rintro (_ | j)
      exacts [.top, (up (ks _)).sup ((up (ks j)).inf (ka d))]
    · have o : On (V ∪ T i ∪ ψ.sites)ᶜ (C d) := On.compl (oc d) (by rw [Set.union_right_comm]; exact (v d le_rfl).union_left (t (by omega)))
      have key (j) := excess_piece_le₂ (up (p (j - 1))) (up (p j)) (up (p (j + 1))) (ka i) (kc i) (c d) o
      simp only [← (up (p _)).sup_inf ((up (p _)).inf (kc d)) (c i) (On.compl (oc i) (v' i l))] at key
      refine add_zero δ ▸ sum_mix_le (e := 0) (rk_nonneg (C d)) (rk_le_one _) (flux i (by omega)) (by simp) ?_ fun j => by simpa using key (j + 1)
      simpa [excess_eq_zero₂.2 (inf_le_left.trans le_sup_left : P 0 ⊓ ψ (C i) ≤ P 0 ⊔ ψ (A i))] using key 0
    · rw [Nat.cast_succ, add_one_mul]
      refine sum_mix_le (rk_nonneg (A d)) (rk_le_one _) walk (flux d le_rfl) (by simp [q0, exc]) fun j => ?_
      have := sum_le_sum fun s (_ : s ∈ range K) => excess_step_le₂ (p j) (p (j + 1)) (q (j + 1 - (s + 1))) (q (j + 1 - s)) (ap (by simp)) (aq (by omega))
        (c d) (a d) (fc d le_rfl) (fa d le_rfl) (r d)
      rw [sum_add_distrib, sum_range_sub fun s => exc (P j ⊓ Q (j + 1 - s) ⊓ ψ (C d)) _, sum_add_distrib, ← mul_sum, ← mul_sum] at this
      refine this.trans (add_le_add (by simp) ((sub_le_self _ (exc_nonneg ..)).trans (excess_mono₃ (by order) le_rfl)))

theorem sum_excess_sorted_le (y : F Y) (oy : On ψ.sitesᶜ Y) (uy : On U Y) (last : f m = ψ Y) (K d N : ℕ) :
    K * (1 - rk Y) * (∑ j ∈ range N, exc (sorted (fun i => ψ (C i)) d j) (sorted (fun i => ψ (A i)) d j) - (K + m)) ≤ d * δ := by
  obtain ⟨V, P, Q, -, -, -, -, aq, -, lo, hi, -, -, -, walk⟩ := exists_walk t u c a oc oa r keeps anti top small m K d
  have ks {X : ℕ → Ω.Sub Unit} (x : ∀ i, F (X i)) (o : ∀ i, On (T i) (X i)) (j) : ψ.Keeps Uᶜ (sorted (fun i => ψ (X i)) d j) :=
    .sorted (fun i _ => keeps_value (x i) (On.compl (o i) ((u i).mono_left (by simp))) (On.compl (o i) ((u i).mono_left (by simp)))) j
  have key (i j) := (ks c oc i).excess_sup_value_eq_mul_corank (ks a oa j) y (by rw [Set.compl_union, compl_compl]; exact On.inter uy oy)
  set x := sorted (fun i => ψ (C i)) d
  set z := sorted (fun i => ψ (A i)) d
  have shift (s : ℕ) : ∑ j ∈ range N, (rk (z (j - s)) - rk (z j)) ≤ s := by
    induction s with
    | zero => simp
    | succ s h =>
      have := sum_range_sub (fun j => rk (z (j - (s + 1)))) N
      simp only [Nat.add_sub_add_right, sum_sub_distrib, Nat.cast_succ] at this h ⊢
      linarith [rk_le_one (z (0 - (s + 1))), rk_nonneg (z (N - (s + 1)))]
  have tri := sum_le_sum fun j (_ : j ∈ range N) => (excess_triangle₄ (x j) (z (j - (K + m))) (z j)).trans_eq
    congr(_ + $(excess_of_ge₂ (sorted_antitone (fun i => ψ (A i)) d (Nat.sub_le j (K + m)))))
  rw [sum_add_distrib] at tri
  calc _ ≤ K * (1 - rk Y) * ∑ j ∈ range N, exc (x j) (z (j - (K + m))) :=
        mul_le_mul_of_nonneg_left (by have := shift (K + m); push_cast at this; linarith) (mul_nonneg (by simp) (sub_nonneg.2 (rk_le_one Y)))
    _ ≤ _ := by
      refine (mul_sum ..).trans_le ((sum_le_sum fun j _ => ?_).trans (walk N))
      refine le_trans (by rw [key]; simp; linarith) (card_nsmul_le_sum _ _ (exc (x j) (z (j - (K + m)) ⊔ ψ Y)) fun s h => excess_mono₃ (lo j) ?_)
      obtain l | l := le_total j (K + m)
      · simp [Nat.sub_eq_zero_of_le l, z]
      · exact (aq (by grind)).trans (last ▸ hi _)

end RankTwoForms.Spot
