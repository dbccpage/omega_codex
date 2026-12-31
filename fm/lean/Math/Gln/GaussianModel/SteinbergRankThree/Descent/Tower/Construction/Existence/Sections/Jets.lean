import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.ApproximateGeneration
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.JetTransfer
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Entropy
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Sections.ApproximateGeneration
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Sections.PassageToJets
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Sections.StaircaseVanishing

namespace RankTwoForms.Hybrid.Factor₃
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Nagata Stair Finset SubsystemClass
variable {A : Multi} {n : ℕ} [NeZero n] {α : Type} {u : ℕ → ℕ} {K : Fin n → Ground} {O : ∀ j, Origin₃ (K j)} {z : ∀ j, α → Centre (K j) (A.ground j)} {B : Ball}
  {l : α → ℕ} {R C k m q P : ℕ} {lam : ∀ j : Fin n, (A.S j).SystemClass₂} {M v W : ℝ} {S : Fin n → Set Site} (Φ : ∀ j, Factor₃ (O j) (z j) B l R u (lam j) M C k m (S j))
  (d : Pairwise fun i j => Disjoint (S i) (S j)) (h : Sizes O B l R C k m q lam M v W P) (pos : ∀ i, 0 < u i) (top : Tendsto u 𝒩 atTop)
  (e : Fin q → α) (s : Fin q → Finset (Fin n))

noncomputable def descended (i : ℕ) := subsystemClassMk (valueIntersection Φ i ⊓ vanishing Φ e s i) (valueIntersection Φ i ⊓ source Φ i) (jets Φ i)

include d in
theorem isPart_after : IsPart (A.scaled u n) (descended Φ e s) := isPart_of_le (jets_eq Φ d ▸ (cls_outer fun j => (Φ j).norm.1.pow m).1.mul (cls_outer fun j => (Φ j).rational').1)
  ((const_vanishing Φ e s).mono fun i => Class.inf _ (const_valueIntersection Φ i)) fun _ => inf_le_inf_left _ inf_le_left

include h

theorem Sizes.P_le : P ≤ k := by exact_mod_cast (le_self_pow₀ (by linarith [h.big]) (by omega)).trans h.pow_le

theorem Sizes.m_pos : 0 < m := by have : 16 ≤ P := mod_cast h.big; have := h.P_le.trans h.le_m; omega

include Φ pos top in
theorem sum_pullback_le : M • ∑ j, A.pullback u j (lam j) ≤ (4 * M) • NS.H _ := by
  have := h.m_pos
  rw [← cls_power Φ pos top h.m_pos h.nef h.M_pos, show 4 * M = 2 * (M * 2) by ring]
  refine cls_outer_le (fun j => (Φ j).norm.1.pow m) fun j i => le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h.degree j i) h.M_pos.le)
  rw [← Varieties.degree_cls ((Φ j).norm.1.pow m), Varieties.cls_pow (Φ j).norm.1, map_smul, ← tendsto_const_nhds_iff.1 ((Φ j).terms.fst top i)]
  simp; field_simp

include d

include pos top in
theorem cls_jets_le : NS.cls (A.scaled u n) (fun i => sys (valueIntersection Φ i ⊓ source Φ i) (jets Φ i)) ≤ M • ∑ j, A.pullback u j (lam j) + (2 * (M / P)) • NS.H _ := by
  rw [jets_eq Φ d, NS.cls_mul (cls_outer fun j => (Φ j).norm.1.pow m).1 (cls_outer fun j => (Φ j).rational').1, cls_power Φ pos top h.m_pos h.nef h.M_pos]
  exact add_le_add le_rfl (cls_outer_le (fun j => (Φ j).rational') fun j i => ((Φ j).thin' i).trans
    (div_le_div_of_nonneg_left h.M_pos.le (by linarith [h.big]) (mod_cast h.P_le)))

include pos top in
theorem localShare_descended {I : Fin q → _} {ν : NS (A.scaled u n)} (small : ∀ j, (O j).Small B) (thick : ∀ a, 0 < l (e a)) (ideal : ∀ a, IsIdeal (A.scaled u n) (I a))
    (has : ∀ a, Contains u R (I a) (fun j t i => (O j).ham (z j (e a)) (rung B R t) (l (e a) * u i)) (s a)) (coprime : Pairwise fun a b => divisor (A.scaled u n) (I a + I b) = 0)
    (nef : ν.Nef) (eq : M • ∑ j, A.pullback u j (lam j) - divisor (A.scaled u n) (∏ a, I a) = ν) (lo : (M ^ 2) ^ n / P ≤ ν.vol)
    (hi : ν.vol ≤ (M ^ 2 * v) ^ n - ∑ a, (M ^ 2 * v) ^ #(s a)ᶜ * (l (e a) ^ 2) ^ #(s a) * low (fun j => weights₃ (O j) B R) (s a) (R + 1)) :
    localShare (A.scaled u n) (∏ a, I a) (descended Φ e s) + (1 - limShare (A.scaled u n) (descended Φ e s)) • divisor (A.scaled u n) (∏ a, I a) ≤ (4 * (M / P)) • NS.H _ := by
  have big := h.big
  have p : (1 : ℝ) ≤ P := by linarith
  have M0 := h.M_pos
  have all : IsIdeal (A.scaled u n) (∏ a, I a) := .prod fun a _ => ideal a
  have bound := sum_pullback_le Φ h pos top
  have div := (sub_nonneg.1 (eq ▸ nef.nonneg)).trans bound
  have x := isPart_after Φ d e s
  have before := le_share Φ d h e s pos top all nef (eq ▸ (sub_le_self _ (divisor_nonneg all.1)).trans bound) eq lo hi <|
    (localShare_prod_le (fun a _ => ideal a) (coprime.set_pairwise _) (isPart_before Φ d e s)).trans
      (sum_nonpos fun a _ => localShare_before Φ d small top e s a (thick a) (ideal a) (has a))
  have after := le_of_tendsto_of_tendsto (isPart_before Φ d e s).tendsto (x.tendsto.add_const (n / k : ℝ))
    (share_le_jets Φ d (const_vanishing Φ e s) (fun _ => inf_le_left) (on_vanishing Φ e s d))
  have share : 1 - limShare (A.scaled u n) (descended Φ e s) ≤ 10 / (16 * P) := by
    have : n / (k : ℝ) ≤ 1 / P ^ 2 := by grw [← (pow_le_pow_right₀ p (by omega : 3 ≤ 40)).trans h.pow_le, h.n_le]; apply le_of_eq; field_simp
    calc _ ≤ (10 / (P * P) : ℝ) := by linear_combination before + after + this
      _ ≤ _ := by gcongr
  obtain ⟨Z, hZ, le⟩ : ∃ Z : ℝ, (P : ℝ) ^ n = Z ∧ P ≤ Z := ⟨_, rfl, le_self_pow₀ p (NeZero.ne n)⟩
  have Z0 : 0 < Z := by linarith
  have hk : Z ^ 40 ≤ k := by rw [← hZ, ← pow_mul']; exact h.le_k
  have hR : (R + 2 : ℝ) ^ n ≤ Z ^ 8 := by
    rw [← hZ, pow_right_comm]; gcongr
    nlinarith [h.R_eq, one_le_pow₀ p (n := 7), pow_succ (P : ℝ) 7]
  have each (a) := localShare_after Φ d small top e s a (thick a) (ideal a) (has a) (ε := M * (P / Z ^ 20))
    (((single_le_sum (fun a _ => divisor_nonneg (ideal a).1) (mem_univ a)).trans (divisor_prod fun a _ => ideal a).ge).trans div) (by positivity)
    (by grw [← (pow_le_pow_right₀ (p.trans le) (by omega : 20 ≤ 40)).trans hk, show (4 : ℝ) ≤ P by linarith]; apply le_of_eq; ring) fun j t m => by
      have w : (O j).weight (rung B R t) + 1 ≤ W := h.weight j (t + 1) (by omega)
      have := (le_self_pow₀ (by linarith [h.le_W]) (NeZero.ne n)).trans h.W_le
      refine mul_le_mul (h.thin _) (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) (by positivity) M0.le
      grw [show (O j).weight (rung B R t) ≤ P ^ 2 by nlinarith, ← hk]; apply le_of_eq; ring
  grw [localShare_prod_le (fun a _ => ideal a) (coprime.set_pairwise _) x, smul_le_smul share div (sub_nonneg.2 x.share_mem.2) (smul_nonneg (by positivity) NS.H_nonneg)]
  refine (add_le_add (sum_le_card_nsmul _ _ _ fun a _ => each a) le_rfl).trans ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, ← add_smul, card_univ, Fintype.card_fin]
  refine smul_le_smul_of_nonneg_right ?_ NS.H_nonneg
  calc _ ≤ Z * (Z ^ 8 * (Z * (M * (Z / Z ^ 20)))) + 10 / (16 * P) * (4 * M) := by gcongr; exacts [h.q_le.trans le, h.n_le.trans le]
    _ = M / Z ^ 9 + 5 / 2 * (M / P) := by field_simp; ring
    _ ≤ M / P + 3 * (M / P) := by gcongr; exacts [le.trans (le_self_pow₀ (p.trans le) (by omega)), by norm_num]
    _ = _ := by ring

theorem eventually_absorbs (eq : k = P ^ (40 * n)) : ∀ᶠ i in 𝒩, ∃ X, ∃ μ ∈ Set.Icc 1 (P ^ (40 * C * n ^ 2) : ℝ),
    Label.Absorbs (A.var n).const (A.var n).field (1 / P) μ X (sys (valueIntersection Φ i ⊓ source Φ i) (jets Φ i)) := by
  have big := h.big
  have p : (1 : ℝ) ≤ P := by linarith
  filter_upwards [eventually_all.2 fun j => (Φ j).entropy, eventually_all.2 fun j => ((A.pull u j).rational (rational_after Φ j)).over] with i le o
  have hull := hull_prod_le (Λ := k ^ C) (δ := 1 / k) (fun j => (o j).pow k) (by positivity) (fun j => by
    rw [← map_pow, one_div_mul_eq_div]; exact (hull_sysMap_le _ (fun _ => A.const_value) (by positivity)).trans (le j)) univ_nonempty
  have Λ : ((k : ℝ) ^ C) ^ n = P ^ (40 * C * n ^ 2) := by rw [eq]; push_cast; ring
  rw [prod_pow, card_univ, Fintype.card_fin, Λ] at hull
  have two : (2 : ℝ) ≤ (1 + 1 / P / 2) ^ (2 * P) := le_trans (le_of_eq (by push_cast; field_simp; norm_num)) (one_add_mul_le_pow (le_trans (by norm_num) (by positivity : (0 : ℝ) ≤ _)) _)
  obtain ⟨X, μ, lo, hi, x⟩ := Label.exists_absorbs (A.var n).rich (A.var n).le (.prod (s := univ) fun j _ => o j) (η := 1 / P) (by positivity)
    (J := 2 * P * P * (40 * C * n ^ 2)) (L := k) (one_le_pow₀ p (n := 40 * C * n ^ 2))
    (by rw [pow_mul _ (2 * P * P), pow_mul _ (2 * P)]; gcongr; grw [← two]; exact_mod_cast Nat.lt_two_pow_self.le)
    (by
      push_cast
      calc _ ≤ (8 * (2 * P * P * (40 * P * P ^ 2)) : ℝ) := by gcongr; exacts [mod_cast h.C_le, mod_cast h.n_le]
        _ = (640 * P ^ 5 : ℝ) := by ring
        _ < P ^ 34 * P ^ 5 := by gcongr; grw [← big]; norm_num
        _ = 1 / P * P ^ 40 := by field_simp
        _ ≤ _ := by gcongr; exact h.pow_le)
    (hull.trans <| (mul_le_mul_of_nonneg_right (by
      grw [← (pow_le_pow_right₀ p (by omega : 2 ≤ 40)).trans h.pow_le, h.n_le]; field_simp; linarith) (by positivity)).trans_eq (one_div_mul_eq_div ..))
  exact ⟨X, μ, ⟨lo, hi⟩, sys_jets Φ d i ▸ x⟩

end RankTwoForms.Hybrid.Factor₃
