import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.MonomialSection
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.HighPowerGeneration
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Minimiser

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Finset

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {w' : ℕ → Weight P} {A E : P → K.Sub Unit} {σ : ℕ → K.Mod Unit}
  {Y : K.Sub Unit} {T : Set Site} {t : ℕ → ℝ} {B N a k m n : ℕ} {b c d x y C L Q Λ γ θ : ℝ}

theorem exists_stable (f : ℕ → ℝ) (p : 0 < B) (h : f a - f (a + B * m) ≤ B * c) : ∃ i ≥ a, i + m ≤ a + B * m ∧ f i - f (i + m) ≤ c := by
  obtain ⟨i, l, k⟩ := exists_le_of_sum_le (g := fun _ => c) (nonempty_range_iff.2 p.ne')
    ((sum_range_sub' (fun i => f (a + i * m)) B).trans_le (by simpa using h))
  exact ⟨a + i * m, by simp, by nlinarith [mem_range.1 l], by simpa [add_mul, add_assoc] using k⟩

theorem exists_relations (h : w.hullAt θ (Λ + L) (ball 0) A ≤ w.hullAt θ Λ (ball 0) A + c) (θ₀ : 0 < θ) (Λ₀ : 0 ≤ Λ) (L₀ : 0 ≤ L) (γ₁ : γ ≤ 1)
    (Y : K.Sub Unit) : ∃ J ≤ lat Y, (1 - γ) * θ * (rk Y - rk (fib J)) ≤ Λ * gap w A (lat Y) (ball θ) + θ * c ∧ L * gap w A J (ball (γ * θ)) ≤ θ * c := by
  have v : vanish (ball 0) A (fun _ => θ) = fun z => ball θ ⊔ sub (A z) := by funext; simp [vanish]
  obtain ⟨J, m⟩ : ∃ J, w.IsLenMinimiser (Λ + L) (ball 0) (fun z => ball θ ⊔ sub (A z)) J := ⟨_, (w.isGreatest_lenMinimiser (Λ + L) (ball 0) fun z => ball θ ⊔ sub (A z)).1⟩
  have j := m.le; have := m.within
  simp only [Weight.hullAt, v, ← m.eq] at h
  have k (Y : K.Sub Unit) : len (lat Y) J + L * gap w A J (ball θ) ≤ Λ * gap w A (lat Y) (ball θ) + θ * c := by
    have a := w.lenHull_le Λ (fun z => ball θ ⊔ sub (A z)) (sup_le (lat_le_ball Y) j)
    have b := len_eq_of_le_left (lat_le_ball Y) J
    have c := mul_le_mul_of_nonneg_left (gap_sup_le (w := w) (A := A) (lat Y) J (ball θ)) Λ₀
    field_simp at h; simp only [gap, Weight.lenShare] at a c h ⊢; linarith
  refine ⟨twist (-((1 - γ) * θ)) J ⊓ lat Y, inf_le_right, ?_, ?_⟩
  · have g := mul_gens_le_len (lat Y) J (mul_nonneg (sub_nonneg.2 γ₁) θ₀.le)
    rw [← gens_twist (-((1 - γ) * θ)), twist_twist, neg_add_cancel, twist_zero, gens_lat, ← fib_inf_ball, inf_assoc] at g
    exact g.trans (by nlinarith [k Y, gap_nonneg w A J (ball θ)])
  · grw [gap_mono inf_le_left le_rfl (by within), ← gap_twist ((1 - γ) * θ) _ _ (by within)]
    simpa [← add_mul] using k ⊥

variable (w w' A E σ T t N n d x y C Q Λ γ) in
structure Ladder : Prop where
  countable : T.Countable
  hasLim : HasLim A
  on (z) : On Tᶜ (A z)
  on' (z) : On T (E z)
  lies (k : ℕ) : Lies T (σ k)
  target : Target w A x
  pos : 0 < n ∧ 0 < d ∧ 0 < Λ ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < Q
  t_pos (j) : 0 < t j
  anti : StrictAnti t
  fast {i j} : i < j → t j ≤ Q * t i ∧ C * t j ≤ t i
  outer {j} : j ≤ N → Target (w' j) A x ∧ Target (w' j) E y ∧ ∀ k, Monomial (w' j) E y (C * t j) ((min k n : ℕ) * (d * t j)) (Q * t j) (σ k)
  tail {j l} : j ≤ N → l ≤ n → gap (w' j) E ((Ioc l n).sup σ) (ball ((min l n : ℕ) * (d * t j) + d * t j)) ≤ Q * t j * y
  relations {i : ℕ} {Y : K.Sub Unit} : i ≤ N → On Tᶜ Y → ∃ J ≤ lat Y, rk Y - rk (fib J) ≤ n * y * Λ * ((w fun z => val (t i) (lat Y) (A z)) + 4 * γ * x) ∧
    ∀ j ∈ Ioc i N, gap (w' j) (fun z => E z ⊔ A z) J (ball (C * t j)) ≤ Q * t j * (y * x)

namespace Ladder
variable (h : Ladder w w' A E σ T t N n d x y C Q Λ γ) (big : 5 * n ≤ B * γ)
include h big

theorem step (o : On Tᶜ Y) (m₀ : 0 < m) (le : a + B * (B * m) ≤ N) (c : (n + k + 1) * d ≤ C)
    (good : ∀ j ∈ Ioo a (a + B * (B * m)), gap (w' j) A (lat Y) (ball (k * (d * t j))) ≤ 5 * k * (Q * t j) * x) :
    ∃ b ≥ a, b + m ≤ a + B * (B * m) ∧ ∃ Y' : K.Sub Unit, rk Y - rk Y' ≤ Λ * ((w fun z => val (t (b + m)) (lat Y) (A z)) + 6 * γ * x) ∧
      ∀ j ∈ Ioo b (b + m), gap (w' j) A (lat Y') (ball ((k + 1) * (d * t j))) ≤ 5 * (k + 1) * (Q * t j) * x := by
  obtain ⟨n₀, d₀, Λ₀, γ₀, γ₁, -⟩ := h.pos
  have n₁ : (1 : ℝ) ≤ n := mod_cast n₀
  have B₀ : 0 < B := Nat.pos_of_ne_zero (by rintro rfl; simp at big; linarith)
  have x₀ := h.target.pos
  obtain ⟨-, ⟨y₀, -⟩, s⟩ := h.outer (zero_le (a := N))
  have := h.hasLim; have := h.lies
  obtain ⟨S, cS, oY, oA⟩ := exists_common_sites Y A
  obtain ⟨i, i₁, i₂, share⟩ := exists_stable (a := a) (m := B * m) (c := γ * x) (fun i => w fun z => val (t i) (lat Y) (A z)) B₀ <| by
    nlinarith [h.target.val_le (t a) (lat Y), w.nonneg fun z => exc_nonneg (lead (t (a + B * (B * m))) (lat Y ⊔ sub (A z))) (red (A z))]
  obtain ⟨J, j₀, corank, deep⟩ := h.relations (i := i) (by omega) o
  let Z (j) := J ⊔ lat Y * (Ioc j n).sup σ
  have n₂ (j) : (Ioc j n).sup σ ≤ ball 0 := Finset.sup_le fun k _ => (s k).le
  obtain ⟨b, b₁, b₂, stable⟩ := exists_stable (a := i) (m := m) (c := n * y * Λ * (γ * x)) (fun i => ∑ j ∈ range n, rk (lead (t i) (Z j))) B₀ <| by
    rw [← sum_sub_distrib]
    refine (sum_le_card_nsmul _ _ (rk Y - rk (fib J)) fun j _ => sub_le_sub ((rk_lead_le ..).trans (rk_mono ?_)) ?_).trans ?_
    · simpa [Z] using (le_lat_iff.1 j₀).1
    · rw [← lead_zero]; exact rk_mono (lead_mono (h.t_pos _).le le_sup_left)
    · grw [card_range, nsmul_eq_mul, corank, h.target.val_le]
      have : 0 ≤ n * y * Λ * x := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (show n * (1 + 4 * γ) ≤ B * γ by nlinarith) this]
  obtain ⟨l, l₁, Y', r, v⟩ := exists_cut_sum (Z := Z) (σ := σ) (q := Λ * ((w fun z => val (t i) (lat Y) (A z)) + 5 * γ * x)) (cS.mono Set.inter_subset_left)
    (On.inter oY o) (fun _ => by sites) (fun k => ⟨(s k).le, (s k).rk_eq⟩) y₀ n₀ j₀ (h.t_pos (b + m)).le (h.anti (show b < b + m by omega)) (fun _ => rfl) (by linarith)
  refine ⟨b, by omega, by omega, Y', r.trans (mul_le_mul_of_nonneg_left ?_ Λ₀.le), fun j mem => ?_⟩
  · linarith [w.mono fun z => val_mono (h.anti.antitone b₂) (le_refl (lat Y)) (A z)]
  obtain ⟨j₁, j₂⟩ := mem_Ioo.1 mem
  obtain ⟨u, u', s⟩ := h.outer (j := j) (by omega)
  have t₀ := h.t_pos j; have σ₀ := (s l).le; have := n₂ l
  have c : (min l n : ℕ) * (d * t j) + (k * (d * t j) + d * t j) ≤ C * t j := by grw [← c, min_le_right]; linarith
  have g := (s l).gap_cut (S := T) (J := J) (Y := lat Y) (N := (Ioc l n).sup σ) (h := t (b + m)) (e := d * t j) u u' h.on h.on' (h.lies l)
    (by sites) (by sites) (by within) (by positivity) (le_min c (c.trans (h.fast j₁).2)) ⟨(h.t_pos _).le, (h.fast j₂).1⟩ (good j (by grind)) (h.tail (by omega) l₁)
    ((gap_mono le_rfl (ball_le_ball c)).trans (deep j (by grind)))
  refine le_of_mul_le_mul_left (le_trans ?_ (g.trans_eq (by ring))) y₀
  rw [gap, ← (w' j).const_mul, add_one_mul]
  exact (w' j).mono (fun z => v _ _ (by positivity) (On.inter (oA z) (h.on z))) ((Bdd.const y).mul (bdd_len ..)) (bdd_len ..)

theorem chain (c : (n + k) * d ≤ C) (m₀ : 0 < m) (le : (B * B) ^ k * m ≤ N) : ∃ a, a + m ≤ N ∧ ∃ Y : ℕ → K.Sub Unit, Y 0 = ⊤ ∧
    1 - rk (Y k) ≤ Λ * ∑ l ∈ range k, ((w fun z => val (t (a + m)) (lat (Y l)) (A z)) + 6 * γ * x) ∧
    ∀ l ≤ k, ∀ j ∈ Ioo a (a + m), gap (w' j) A (lat (Y l)) (ball (l * (d * t j))) ≤ 5 * l * (Q * t j) * x := by
  obtain ⟨n₀, d₀, Λ₀, -⟩ := h.pos
  have B₀ : 0 < B := Nat.pos_of_ne_zero (by rintro rfl; exact big.not_gt (by simpa))
  have := h.hasLim
  induction k generalizing m with
  | zero => exact ⟨0, by simpa using le, fun _ => ⊤, by simp⟩
  | succ k ih =>
    push_cast at c
    obtain ⟨a, a₁, Y, y, r, good⟩ := ih (m := B * (B * m)) (by nlinarith) (by positivity) (le.trans' (by ring_nf; rfl))
    obtain ⟨g, e, o⟩ := exists_move_off (A := A) h.countable h.on fun _ : Unit => lat (Y k)
    obtain ⟨b, b₁, b₂, Y', r', good'⟩ := h.step big (Y := perm g (Y k)) (k := k) (by simpa using o ()) m₀ a₁ (by linarith) fun j m => by
      rw [← move_lat, gap_fixed e]; exact good k le_rfl j m
    simp only [← move_lat, val_move (e _), (perm g).rk_eq] at r'
    refine ⟨b, by omega, Function.update Y (k + 1) Y', by simpa, ?_, fun l i j m => ?_⟩
    · rw [sum_congr rfl fun l m => by rw [Function.update_of_ne (mem_range.1 m).ne], sum_range_succ, Function.update_self]
      have := sum_le_sum fun l (_ : l ∈ range k) => add_le_add_left (w.mono fun z => val_mono (h.anti.antitone b₂) (le_refl (lat (Y l))) (A z)) (6 * γ * x)
      nlinarith
    obtain rfl | n := eq_or_ne l (k + 1)
    exacts [by simpa using good' j m, by simpa [n] using good l (by omega) j (by grind)]

theorem flag (c : (n + k) * d ≤ C) (le : (B * B) ^ k * 2 ≤ N) (k₀ : 0 < k) (L₀ : 0 ≤ L) (hull : ∀ j ≤ N, b ≤ w.hullAt (t j) L (ball 0) A) :
    ∃ j ≤ N, ∃ G, HasFlag (w' j) A k (d * t j) (Q * t j) ((k + 1) * (5 * k * (Q * t j) * x)) G ∧ b ≤ (Λ + L / k) * w G + Λ * (1 + 6 * k * γ) * x := by
  obtain ⟨n₀, d₀, Λ₀, -, -, Q₀⟩ := h.pos
  obtain ⟨a, a₁, Y, y, r, good⟩ := h.chain big c two_pos le
  have t₀ := h.t_pos (a + 1); have t₁ := h.t_pos (a + 2); have x₀ := h.target.pos
  let Z (l) := (Icc l k).sup fun i => lat (Y i)
  have z {l i} (a : l ≤ i) (b : i ≤ k) : lat (Y i) ≤ Z l := le_sup (f := fun i => lat (Y i)) (by grind)
  refine ⟨a + 1, by omega, _, ⟨Z, fun _ _ l => sup_mono (by grind), le_antisymm (by simp [Z]) (by simpa [y] using z le_rfl (zero_le (a := k))),
    by simp [Z], fun l => ?_, rfl⟩, ?_⟩
  · refine (gap_finsetSup_le (x := 5 * k * (Q * t (a + 1)) * x) (by simp) fun i m => ?_).trans (by gcongr; norm_cast; simp)
    obtain ⟨p, q⟩ := mem_Icc.1 m
    exact (gap_mono le_rfl (by gcongr)).trans ((good i q (a + 1) (by simp)).trans (by gcongr))
  have v {l i} (p : l ≤ i) (q : i ≤ k) := w.mono fun u => val_mono (h.fast (Nat.lt_succ_self (a + 1))).1 (z p q) (A u)
  have e : b ≤ 1 - rk (Y k) + L * w fun z => val (t (a + 2)) (lat (Y k)) (A z) := by
    refine (hull _ a₁).trans ((div_le_iff₀ t₁).2 ((w.lenHull_le L _ (sup_le (lat_le_ball (Y k)) (ball_le_ball t₁.le))).trans ?_))
    have p := len_eq_of_le_left (lat_le_ball (Y k)) (ball (t (a + 2)))
    have q := gap_le_val (w := w) (A := A) (lat_le_ball (Y k)) t₁.le
    rw [← gap_sup_of_le le_rfl, gap] at q
    rw [len_ball_ball t₁.le, len_lat_ball _ t₁.le] at p
    simp only [Weight.lenShare, vanish, twist_ball, add_zero]; simp at p; nlinarith
  have p := sum_le_sum fun l (m : l ∈ range k) => v (le_refl (l + 1)) (mem_range.1 m)
  have q := sum_le_sum fun l (m : l ∈ range k) => v (l := l + 1) (mem_range.1 m) le_rfl
  have s := sum_range_sub (fun l => w fun z => val (t (a + 2)) (lat (Y l)) (A z)) k
  have u := h.target.val_le (t (a + 2)) (lat (Y 0))
  have u' := w.nonneg fun z => exc_nonneg (lead (t (a + 2)) (lat (Y k) ⊔ sub (A z))) (red (A z))
  simp only [w.map_sum, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at r q s ⊢
  have := mul_le_mul_of_nonneg_left q (show 0 ≤ L / k by positivity)
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)] at this
  nlinarith

end Ladder
end RankTwoForms.Leaf.Near
