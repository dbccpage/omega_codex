import Gln.GaussianModel.SteinbergForms.HodgeMetric.Purity.TwoLists
import Gln.GaussianModel.Foundations.Galois.LinearAlgebra
import Gln.GaussianModel.MaassForms.Congruence.Functions.RatioPoles
import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

noncomputable section

namespace SteinbergForms.Pure

open GaussianFoundations RankTwoForms ValuedField Lin.Sub Filter

variable {K : Lin} [Tensor K] {P ι β : Type} [Finite ι] [Finite β] {w : Weight P} [w.IsMean] {Q : K.Sub Unit} {A : P → K.Sub Unit}
  {R Δ : K.Sub ι} {Z : P → K.Sub ι} {Γ : K.Sub β} {W : Set Site} {ν c ε : ℝ}

theorem le_excess_tensor (p : 0 < c) (e : 0 < ε) (z : 0 ≤ ν) (share : ∀ J ≤ Q, c * (rk J - ε) ≤ w fun y => exc J (A y)) (q : On Wᶜ Q) (r : On W R) (o : On Wᶜ Γ) (l : Γ ≤ Q.pow β)
    (h : ∀ᶠ y in w.ae, On Wᶜ (A y) ∧ On W (Z y) ∧ exc R (Z y) = ν ∧ Δ ≤ (A y).pow ι ⊔ Z y) :
    ν * (rk Γ - 2 * Nat.card β * ε) ≤ exc (Γ.tens R) (Δ.right β) := by
  let gain (J : K.Sub Unit) := exc ((Γ ⊓ J.pow β).tens R) (Δ.right β) - ν * rk (Γ ⊓ J.pow β)
  suffices -(ν * Nat.card β * (2 * ε)) ≤ gain Q by simp only [gain, inf_of_le_left l] at this; linarith
  by_contra! no
  have (n : ℕ) : ∃ J ≤ Q, On Wᶜ J ∧ gain J ≤ gain Q ∧ rk J + n • (c * ε) ≤ rk Q := by
    induction n with
    | zero => exact ⟨Q, by simpa⟩
    | succ n ih =>
      obtain ⟨J, a, _, b, k⟩ := ih
      have big : 2 * ε < rk J := lt_of_not_ge fun s => no.not_ge <| b.trans' <| by
        have : rk (Γ ⊓ J.pow β) ≤ Nat.card β * (2 * ε) := by grw [inf_le_right, ← s]; simp
        simp only [gain]; nlinarith [exc_nonneg ((Γ ⊓ J.pow β).tens R) (Δ.right β)]
      obtain ⟨y, ⟨oA, oZ, eZ, δ⟩, drop⟩ : ∃ y, (On Wᶜ (A y) ∧ On W (Z y) ∧ exc R (Z y) = ν ∧ Δ ≤ (A y).pow ι ⊔ Z y) ∧ c * ε < exc J (A y) := by
        by_contra! k
        have := (share J a).trans (w.mono_ae (g := fun _ => c * ε) (h.mono k))
        simp at this; nlinarith
      refine ⟨J ⊓ A y, inf_le_left.trans a, by sites, b.trans' ?_, by rw [exc] at drop; rw [succ_nsmul]; linarith [rk_sup_add_inf J (A y)]⟩
      simp only [gain, pow_inf, ← inf_assoc]
      have oX : On Wᶜ (Γ ⊓ J.pow β) := by sites
      generalize Γ ⊓ J.pow β = X at *
      have h₁ := Galois.excess_tensor₂ (B := (A y).pow β) (A' := R) (B' := Z y) oX (by sites) (by simpa) (by simpa)
      set N := ((A y).pow β).left ι ⊔ (Z y).right β
      have d : Δ.right β ≤ N := by grw [δ]; simp [N, right_sup]
      have h₂ : rk ((X ⊓ (A y).pow β).tens R ⊔ Δ.right β) ≤ rk ((X.tens R ⊔ Δ.right β) ⊓ N) :=
        rk_mono (le_inf (by grw [inf_le_left]) (sup_le (inf_le_left.trans (le_sup_of_le_left (by grw [inf_le_right]))) d))
      have h₃ := rk_sup_add_inf (X.tens R ⊔ Δ.right β) N
      rw [sup_assoc, sup_of_le_right d] at h₃
      rw [eZ] at h₁
      simp only [exc] at h₁ ⊢; linarith [congr(ν * $(rk_sup_add_inf X ((A y).pow β)))]
  obtain ⟨n, k⟩ := exists_lt_nsmul (mul_pos p e) (rk Q)
  obtain ⟨J, -, -, -, _⟩ := this n
  linarith [rk_nonneg J]

variable [ValuedField K] {Λ : K.Mod Unit} {I : P → K.Mod Unit} {μ g C e t m : ℝ}

omit [w.IsMean] in
theorem Balanced.share (h : Balanced w Q A μ Λ t ε) (p : 0 < t) (q : 0 < rk Q) (v : Λ ≲ ball 0) (e : span Λ = Q) (J) (l : J ≤ Q) :
    μ / rk Q * (rk J - ε * rk Q) ≤ w fun y => exc J (A y) := by
  have s : span (Λ ⊓ sub J) = J := by simpa [e]
  have k (y) : len (Λ ⊓ sub J) (twist t Λ ⊔ sub (A y)) ≤ t * exc J (A y) := by
    grw [len_mono_right (Z := twist t (Λ ⊓ sub J) ⊔ sub (A y)) _ (by grw [inf_le_left]), len_sup_sub p .., s]
  have := (h _ inf_le_left).trans (w.mono k (.of_mem (b := t * rk J) fun y => ⟨len_nonneg _ _, by grw [k, excess_le_rk₂]⟩))
  rw [← len_inf_of_le (inf_le_right (a := Λ)), show twist t Λ ⊓ sub J = twist t (Λ ⊓ sub J) by simp, len_twist_self _ p.le, s, w.const_mul] at this
  field_simp at this ⊢; exact this

theorem gens_act (Φ : K.Map β ι) {X Y : K.Mod β} {E : K.Sub β} (Z) (l : X ⊔ Y ≤ sub E) :
    gens X (Y ⊔ sub (Φ.preimage Z ⊓ E)) = gens (Φ.act X) (Φ.act Y ⊔ sub Z) := by
  have k : sub Φ.ker ≤ sub (Φ.preimage Z) := sub.mono fun x h => by simp_all
  rw [sup_le_iff] at l
  rw [Hom.map_inf, ← sup_inf_assoc_of_le _ l.2, ← gens_inf, inf_comm _ (sub E), ← inf_assoc, inf_of_le_left l.1, gens_inf]
  refine gens_eq_of_len fun t _ => ?_
  rw [← sup_of_le_left (a := _ ⊔ twist t X) (le_sup_of_le_left (le_sup_of_le_right (a := Y) k)), ← len_act_act .., act_sup, act_sup, act_twist, ← preact_sub,
    ← top_inf_eq (Φ.submodulePreimage _), act_inf_preact, sup_right_comm, inf_comm, ← sup_inf_assoc_of_le _ (by rw [← act_twist, ← act_sup]; gcongr; exact le_top),
    len_inf_of_le (by gcongr; exact le_top), sup_right_comm]

variable (w Q A μ Λ I ι β g C e t m) in
structure Row where
  (U W : Set Site)
  (ν s ε : ℝ)
  (R Δ : K.Sub ι)
  Z : P → K.Sub ι
  Γ : K.Sub β
  B : P → K.Sub β
  Φ : P → K.Map (β × ι) ι
  (N V T : K.Mod (β × ι))
  pos : 0 < μ ∧ 0 < ν ∧ 0 < g ∧ 0 < e ∧ 0 < rk Q ∧ e ≤ 1 ∧ μ ≤ e * rk Q ∧ 0 ≤ s ∧ 0 < t
  sites : U.Countable ∧ W.Countable ∧ Disjoint U W ∧ On (U ∪ W)ᶜ Q ∧ Lies (U ∪ W)ᶜ Λ ∧ Lies W N ∧ Lies (U ∪ W) V
  on : On W R ∧ Lies W T ∧ ∀ y, On W (Φ y).graph ∧ On W (Z y)
  apart : ∃ X ⊆ W, On X R ∧ On Xᶜ Γ ∧ ∀ y, On X (Z y) ∧ On Xᶜ (B y)
  within : Λ ≲ ball 0 ∧ N ≲ V ∧ V ≲ ball 0
  full : span V = R.right β ∧ V ≲ T ∧ T ≲ V
  nonneg : 0 ≤ C
  span_eq : span Λ = Q
  kernel (y) : On (U ∪ W)ᶜ (A y) ∧ A y ≤ Q ∧ exc Q (A y) = μ
  support : ∃ X : Set Site, X.Countable ∧ ∀ y, On X (A y)
  ideal (y) : Lies U (I y) ∧ ball s ≤ I y ∧ I y ≤ ball (-s)
  balanced : Balanced w Q A μ Λ t ε
  small : 0 < ε ∧ ε ≤ e
  row (y) : (Φ y).image (R.right β) = R ∧ (Z y).right β ⊔ (B y).left ι ≤ (Φ y).preimage (Z y)
  diagonal : ∀ᶠ y in w.ae, exc R (Z y) = ν ∧ Z y ≤ R ∧ Δ ≤ Z y ⊓ Q.pow ι ⊔ R ⊓ (A y).pow ι
  le : Δ ≤ R ⊓ Q.pow ι ∧ Γ ≤ Q.pow β
  corank : Nat.card β * exc (R ⊓ Q.pow ι) Δ - ν * (rk Γ - 2 * Nat.card β * (ε * rk Q)) ≤ (1 + e) * ν * rk Q
  relations : (w fun y => exc Γ (B y ⊔ (A y).pow β)) ≤ e / 3 * (e * (e * μ))
  lower : (w fun y => gens ((Φ y).act (I y • N)) ((Φ y).act V ⊔ sub (Z y))) ≤ e / 3 * (e * ν)
  upper : (w fun y => gens ((Φ y).act (twist C V)) ((Φ y).act (I y • (N ⊔ T)) ⊔ sub (Z y))) ≤ e / 3 * (e * ν)
  atom : w.prob {y | gens ((Φ y).act N) ((Φ y).act T ⊔ sub (Z y)) < g * ν} ≤ m

namespace Row

variable (S : Row ι β w Q A Λ I μ g C e t m)

theorem excess_narrowRow_le {y} (r : exc S.R (S.Z y) = S.ν) (δ : S.Δ ≤ S.Z y ⊓ Q.pow ι ⊔ S.R ⊓ (A y).pow ι) :
    exc (S.Δ.right β ⊔ S.Γ.tens S.R) ((S.Φ y).preimage (S.Z y) ⊓ S.R.right β ⊓ Q.pow _ ⊔ S.R.right β ⊓ (A y).pow _) ≤
      exc S.Γ (S.B y ⊔ (A y).pow β) * S.ν := by
  obtain ⟨X, s, oR, oΓ, k⟩ := S.apart
  obtain ⟨oA, aQ, -⟩ := S.kernel y
  obtain ⟨oZ, oB⟩ := k y
  obtain ⟨a, b⟩ := sup_le_iff.1 (S.row y).2
  have o : On S.W ((S.Φ y).preimage (S.Z y)) := (On S.W).relPreimage (S.on.2.2 y).1 (S.on.2.2 y).2
  generalize (S.Φ y).preimage (S.Z y) = Z at *
  have e := Galois.excess_tensor₂ (B := S.B y ⊔ (A y).pow β) (A' := S.R) (B' := S.Z y) oΓ (by sites) (by simpa) (by simpa)
  have l : S.Δ.right β ⊔ S.Γ.tens S.R ≤ S.R.right β ⊓ Q.pow _ := by grw [S.le.1, S.le.2]; simp [tens, right_inf, inf_comm]
  have d : S.R.right β ⊓ Q.pow _ ⊓ (Z ⊔ (A y).pow _) ≤ Z ⊓ S.R.right β ⊓ Q.pow _ ⊔ S.R.right β ⊓ (A y).pow _ := by
    have : S.R.right β ⊓ (Z ⊔ (A y).pow _) = S.R.right β ⊓ Z ⊔ S.R.right β ⊓ (A y).pow _ := by
      rw [inf_comm _ ((A y).pow _), ← sup_inf_assoc_of_le _ inf_le_left, inf_sup_pow (X := S.R.right β) (X' := Z) (Q := A y) (by sites) (by sites)]; order
    rw [inf_right_comm, this, sup_comm, sup_inf_assoc_of_le _ (by grw [inf_le_right, aQ]), sup_comm, inf_comm Z]
  rw [← r, ← e]
  calc _ ≤ exc (S.Δ.right β ⊔ S.Γ.tens S.R) (Z ⊔ (A y).pow _) := by grw [← d, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_of_le_left l, excess_eq_rank_sub_rank_inf₂]
    _ = exc (S.Γ.tens S.R) (Z ⊔ (A y).pow _) := by
      rw [exc, sup_comm (S.Δ.right β), sup_assoc, sup_of_le_right (a := S.Δ.right β), exc]
      grw [δ, inf_le_left (a := S.Z y), inf_le_right, ← a]; simp [right_sup]
    _ ≤ _ := by gcongr exc _ ?_; grw [left_sup, a, b]; simp

theorem corank_le : exc (S.R.right β ⊓ Q.pow _) (S.Δ.right β ⊔ S.Γ.tens S.R) ≤ (1 + e) * S.ν * rk Q := by
  obtain ⟨X, s, oR, oΓ, k⟩ := S.apart
  obtain ⟨pμ, pν, -, -, pQ, -, -, -, pt⟩ := S.pos
  have := S.sites.2.2.2.1
  have h := le_excess_tensor (Δ := S.Δ) (div_pos pμ pQ) (mul_pos S.small.1 pQ) pν.le (S.balanced.share pt pQ S.within.1 S.span_eq)
    (by sites) oR oΓ S.le.2 <| S.diagonal.mono fun y h =>
    ⟨by have := (S.kernel y).1; sites, (k y).1, h.1, h.2.2.trans (by order)⟩
  have := S.corank
  rw [excess_eq_sub S.le.1] at this
  rw [exc, sup_comm] at h
  rw [excess_eq_sub (by grw [S.le.1, S.le.2]; simp [tens, right_inf, inf_comm]), show S.R.right β ⊓ Q.pow _ = (S.R ⊓ Q.pow ι).right β by simp [right_inf]]
  simp only [rk_right] at *; linarith

theorem sandwich {y} (a : exc S.Γ (S.B y ⊔ (A y).pow β) ≤ e * (e * μ)) (b : gens ((S.Φ y).act (I y • S.N)) ((S.Φ y).act S.V ⊔ sub (S.Z y)) ≤ e * S.ν)
    (c : gens ((S.Φ y).act (twist C S.V)) ((S.Φ y).act (I y • (S.N ⊔ S.T)) ⊔ sub (S.Z y)) ≤ e * S.ν) (r : exc S.R (S.Z y) = S.ν)
    (δ : S.Δ ≤ S.Z y ⊓ Q.pow ι ⊔ S.R ⊓ (A y).pow ι) : ∃ Z T, On S.W Z ∧ Lies S.W T ∧ Z ≤ span S.V ∧ (S.V ≲ T ∧ T ≲ ball 0 ⊔ sub Z) ∧ exc (span S.V) Z = S.ν ∧
      exc (S.Δ.right β ⊔ S.Γ.tens S.R) (Z ⊓ Q.pow _ ⊔ span S.V ⊓ (A y).pow _) ≤ e * S.ν * (e * μ) ∧ Sandwich C (e * S.ν) (I y) S.N S.V Z T ∧
        (¬gens ((S.Φ y).act S.N) ((S.Φ y).act S.T ⊔ sub (S.Z y)) < g * S.ν → t * (g * S.ν) ≤ len S.N (twist t T)) := by
  obtain ⟨pμ, pν, -, pe, -, -, -, -, pt⟩ := S.pos
  obtain ⟨eV, vT, tV⟩ := S.full
  obtain ⟨-, wN, wV⟩ := S.within
  obtain ⟨-, -, dUW, -, -, oN, -⟩ := S.sites
  obtain ⟨oR, oT, k⟩ := S.on
  have o : On S.W ((S.Φ y).preimage (S.Z y)) := (On S.W).relPreimage (k y).1 (k y).2
  have oZ : On S.W ((S.Φ y).preimage (S.Z y) ⊓ S.R.right β) := by clear k; sites
  clear k
  have sN := wN.span_le.trans eV.le
  have sT := tV.span_le.trans eV.le
  have eq {X Y} (x : span X ≤ S.R.right β) (z : span Y ≤ S.R.right β) := gens_act (S.Φ y) (S.Z y) (sup_le (span_le_iff.1 x) (span_le_iff.1 z))
  have sI {X} (x : span X ≤ S.R.right β) : span (I y • X) ≤ S.R.right β := by rw [span_smul]; exact inf_le_left.trans x
  refine ⟨(S.Φ y).preimage (S.Z y) ⊓ S.R.right β, S.N ⊔ S.T ⊔ sub ((S.Φ y).preimage (S.Z y) ⊓ S.R.right β), oZ,
    (Lies S.W).sup ((Lies S.W).sup oN oT) (lies_sub.2 oZ), eV ▸ inf_le_right,
    ⟨vT.trans_le (le_sup_of_le_left le_sup_right), ((wN.sup tV).trans wV).sup_sup .rfl⟩, ?_, by grw [eV, S.excess_narrowRow_le r δ, a, mul_right_comm],
    ⟨by gcongr; exact le_sup_left, (eq (sI sN) eV.le).trans_le b, ?_⟩,
    fun h => ?_⟩
  · rw [eV, ← r, excess_eq_rank_sub_rank_inf₂, inf_left_comm, inf_idem, inf_comm, ← excess_eq_rank_sub_rank_inf₂, ← Maass.Congruence.excess_image_eq, (S.row y).1]
  · obtain ⟨oI, low, -⟩ := S.ideal y
    have : span (I y) = ⊤ := by simpa using span.mono low
    rw [smul_sup_eq (Lies.apart oI ((Lies S.W).sup oN oT) dUW) (Lies.apart oI (lies_sub.2 oZ) dUW),
      smul_sub_eq, this, pow_top, inf_top_eq, eq (by simp [eV]) (sI (by simp [sN, sT]))]; exact c
  have := le_len_sup_twist S.N (twist t (S.T ⊔ sub ((S.Φ y).preimage (S.Z y) ⊓ S.R.right β))) pt.le
  rw [gens_twist, eq sN sT, ← Hom.map_sup, sup_comm _ S.N, ← sup_assoc] at this
  exact this.trans' (mul_le_mul_of_nonneg_left (not_lt.1 h) pt.le)

include S in
theorem setup : Nonempty (Setup w Q A μ Λ I (β × ι) g C e t (e + m)) := by
  obtain ⟨pμ, pν, -, pe, -, -, -, -, pt⟩ := S.pos
  have markov {f : P → ℝ} {c} (h : w f ≤ e / 3 * c) (p : 0 < c := by positivity) (z : ∀ y, 0 ≤ f y := by simp [exc_nonneg]) (b : Bdd f := by fun_prop) :
      w.prob {y | f y ≤ c}ᶜ ≤ e / 3 := by simpa [Set.compl_def] using (w.prob_gt_le z p).trans ((div_le_iff₀ p).2 h)
  have both {s s' : Set P} {a b} (h : w.prob sᶜ ≤ a) (k : w.prob s'ᶜ ≤ b) : w.prob (s ∩ s')ᶜ ≤ a + b := by grw [Set.compl_inter, w.prob_union_le, h, k]
  have good := (both (both (both (markov S.relations) (markov S.lower)) (markov S.upper)) (b := 0) S.diagonal).trans_eq (c := e) (by ring)
  refine ⟨⟨S.U, S.W, S.ν, S.s, S.N, S.V, S.Δ.right β ⊔ S.Γ.tens S.R, _, _, S.pos, S.sites, S.within, S.nonneg, S.span_eq, S.kernel, S.support, S.ideal,
    fun B l => (S.balanced B l).trans' (by grw [S.small.2]), by grw [S.le.1, S.le.2]; simp [tens, right_inf, inf_comm, S.full.1, S.span_eq],
    by simpa only [span_smul, S.full.1, S.span_eq] using S.corank_le, good,
    ⟨Set.inter_subset_left, both good ((congrArg w.prob (compl_compl _)).trans_le S.atom)⟩, fun y ⟨⟨⟨a, b⟩, c⟩, r, _, δ⟩ => ?_⟩⟩
  obtain ⟨Z, T, a, b, c, d, e, f, g, h⟩ := S.sandwich a b c r δ
  exact ⟨Z, T, a, b, c, d, e, f, g, (h ·.2)⟩

end Row

end SteinbergForms.Pure
