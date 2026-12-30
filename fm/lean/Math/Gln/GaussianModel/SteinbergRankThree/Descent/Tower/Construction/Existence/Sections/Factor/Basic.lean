import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Factor.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Nagata.ConditionCount
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Sections.Factor.Defs

noncomputable section
namespace RankTwoForms.Hybrid.Factor₃
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Nagata SubsystemClass Surf Lin.Sub
variable {K L : Ground} {O : Origin₃ K} {B B' : Ball} {u v : ℕ → ℕ} {z : Centre K L} {ε δ c : ℝ}

theorem weight_le (h : O.Small (rung B 0 1)) {R t} (l : t ≤ R) : letI V := K.S.cls (O.prod B.members)
    O.weight (rung B R (t + 1)) ≤ weights₃ O B R t + dot V V / (R + 1) := by
  let z := K.centre
  have p := B.pos
  have l' : (t : ℝ) ≤ R := mod_cast l
  have x := z.fixed_vanishing (O.fixed_prod B.members)
  have lt : 4 * (B.radius * _) < (z.vanishing (O.prod B.members)).share := h.proper.lt z
  norm_num at lt
  have le {t : ℕ} (l : t ≤ R + 1) : B.radius * ((t + 1) / (R + 1)) ≤ B.radius * 2 := by gcongr; field_simp; norm_cast; omega
  have small {t} (l : t ≤ R + 1) : O.Small (rung B R t) := h.mono ⟨le_rfl, (le l).trans_eq (by norm_num)⟩
  let ξ (t : ℕ) := Blocks.limit (K.upow _).S (z.vanishing (O.prod B.members)) (B.radius * (t / (R + 1)))
  have sq {t} (l : t ≤ R + 2) : dot (ξ t) (ξ t) = dot (K.S.cls (O.prod B.members)) (K.S.cls (O.prod B.members)) - 2 * weights₃ O B R t := by
    obtain _ | t := t
    · simp only [ξ, Nat.cast_zero, zero_div, mul_zero, Blocks.limit_zero x, weights₃, sub_zero]
      rw [Centre.whole_vanishing, show (K.S.map _).cls _ = _ from Balls.cls_map z.toHom (O.fixed_prod _)]; exact IsChange.dot_cl ..
    · have s := small (t := t) (by omega)
      rw [show ξ (t + 1) = O.rest z (rung B R t) by simp [ξ, s.proper.rest_eq]]
      exact s.dot_sub_sq z _
  have w : 0 ≤ weights₃ O B R t := by cases t <;> simp [weights₃, Origin₃.weight]
  have hi : B.radius * (↑(t + 2) / (R + 1)) ≤ B.radius * 2 := mod_cast le (t := t + 1) (by omega)
  have lo : B.radius * (t / (R + 1)) < B.radius * (↑(t + 2) / (R + 1)) := by gcongr; simp
  have n : Nef (ξ t) := Blocks.nef_limit x (by positivity) (by linarith)
  have n' : Nef (ξ (t + 2)) := Blocks.nef_limit x (by positivity) (by linarith)
  have d : 0 < 4 * B.radius - B.radius * (t / (R + 1)) := by linarith
  have c0 : 0 ≤ 1 - 1 / (R + 1 : ℝ) := by simp [inv_le_one_iff₀]
  have : (1 - 1 / (R + 1 : ℝ)) • ξ t ≼ ξ (t + 2) := (Blocks.smul_le_smul n.nonneg (by rw [le_div_iff₀ d]; push_cast; field_simp; nlinarith)).trans <|
    (Blocks.limit_concave (γ := 4 * B.radius) x (by positivity) (by linarith) (by positivity) lo (by linarith) (by linarith)).left
      ((Blocks.nef_limit x (by positivity) (by linarith)).smul (by rw [sub_nonneg, div_le_one d]; linarith))
  have := this.dot ((n.smul c0).add n')
  simp only [dot_add_left, dot_smul_left, dot_smul_right, dot_comm (ξ (t + 2)) (ξ t)] at this
  have a := sq (t := t) (by omega)
  have b := sq (t := t + 2) (by omega)
  rw [weights₃] at b
  linear_combination (this + b - a + (1 / (R + 1 : ℝ)) ^ 2 * n.dot_nonneg n) / 2 + (1 / (R + 1 : ℝ)) * (a + 2 * w)

section
variable {C N A G : (Fun L.k).Sub Unit} {S : Set Site}

theorem subsys_inf (c : On S C) (n : On S N) (a : On S A) (g : On Sᶜ G) : subsystemClassMk (C ⊓ G) (N ⊓ G) A = subsystemClassMk C N A * SubsystemClass.full (sys G ⊥) := by
  rw [full_sys, subsystemClassMk_mul c n a g g (Class.bot _), sup_bot_eq]

theorem colength_mul (X : SubsystemClass (Fun L.k)) (g : 0 < rk G) : colength (X * SubsystemClass.full (sys G ⊥)) = colength X := by
  simp [colength, ← _root_.sub_mul, mul_div_mul_right _ _ g.ne']

theorem excess_congr_of_inf_eq {A'} (e : N ⊓ A = N ⊓ A') : exc N A = exc N A' := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, e]

end

variable {Z N A A' G : ℕ → (Fun L.k).Sub Unit}

variable (O z B v ε Z N A) in
structure Vanishing : Prop where
  isOver : L.OverSub fun n => subsystemClassMk (Z n) (N n) (A n)
  le : O.error z B v (fun n => subsystemClassMk (Z n) (N n) (A n)) ≤ ε

namespace Vanishing

theorem inf (h : Vanishing O B v z ε Z N A) {S : ℕ → Set Site} (o : ∀ n, On (S n) (Z n) ∧ On (S n) (N n) ∧ On (S n) (A n) ∧ On (S n)ᶜ (G n))
    (g : ∀ n, (sys (G n) ⊥).Over L.S.V.const L.S.V.field) : Vanishing O B v z ε (fun n => Z n ⊓ G n) (fun n => N n ⊓ G n) A := by
  have e (n) := subsys_inf (o n).1 (o n).2.1 (o n).2.2.1 (o n).2.2.2
  constructor <;> simp only [e]
  · exact h.1.mono fun n h => h.mul (over_full.2 (g n))
  · exact (O.error_mul_full z B v h.1 (.of_forall g)).trans_le h.2

theorem kernel (h : Vanishing O B v z ε Z N A) (e : ∀ n, N n ⊓ A n = N n ⊓ A' n) (a : ∀ᶠ n in 𝒩, L.S.V.field (A' n)) : Vanishing O B v z ε Z N A' := by
  have o : L.OverSub fun n => subsystemClassMk (Z n) (N n) (A' n) := by filter_upwards [h.1, a] with n h a; simp_all [excess_congr_of_inf_eq (e n)]
  exact ⟨o, by linarith [h.2, (abs_le.1 (O.abs_error_sub_le z B v (θ := 0) h.1 o (by simp [e]))).1]⟩

theorem sup {α : Type} {s : Finset α} {Z : α → _} (h : ∀ a ∈ s, Vanishing O B v z ε (Z a) N A) (n : s.Nonempty) :
    Vanishing O B v z (s.card * ε) (fun n => s.sup (Z · n)) N A := by
  induction n using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h
  | cons a s m _ ih =>
    obtain ⟨x, y⟩ := (Finset.forall_mem_cons ..).1 h
    replace y := ih y
    simp only [Finset.sup_cons, Finset.card_cons]
    refine ⟨?_, (O.error_sup_le z B v x.1 y.1).trans (by push_cast; linarith [x.2, y.2])⟩
    filter_upwards [x.1, y.1] with n x y
    rw [over_subsystemClassMk] at *
    exact ⟨Class.sup _ x.1 y.1, sup_le x.2.1 y.2.1, x.2.2⟩

end Vanishing

theorem inf_kernel {m} (b : O.Copy z B m) {N A} (o : On b.sitesᶜ N ∧ On b.sitesᶜ A) : letI σ := Fun.map z.emb
    N ⊓ σ b.trivial ⊓ (A ⊔ σ b.kernel) = N ⊓ σ b.trivial ⊓ A := by
  rw [kernel_inf_sup o.1 o.2 (by simpa using b.on_trivial) (by simpa using b.on_kernel), ← Hom.map_inf, b.disjoint.eq_bot]
  simp [inf_right_comm]

theorem vanishing_copy (b : ∀ n, O.Copy z B (v n)) {p : ℕ → ℝ} (h : O.Small B') (l : B ≤ B') (top : Tendsto v 𝒩 atTop) (x : (fam L u).Over fun n => sys (N n) (A n))
    (off : ∀ n, On (b n).sitesᶜ (N n) ∧ On (b n).sitesᶜ (A n)) (p0 : ∀ n, 0 ≤ p n)
    (null : Tendsto (fun n => ((b n).within (N n) (A n) ((b n).relations (N n) (A n) (p n))).share) 𝒩 (𝓝 0)) :
    Vanishing O B' v z 0 (fun n => (b n).vanishing (N n) ((b n).relations (N n) (A n) (p n))) (fun n => N n ⊓ Fun.map z.emb (b n).trivial) A := by
  have y : L.OverSub _ := x.mono fun n x => (b n).over_sections x (off n) (p0 n)
  have i : L.OverSub _ := x.mono fun n x => (b n).over_hamming x (off n)
  have j : L.OverSub _ := x.mono fun n x => (b n).over_relations x (off n) (p0 n)
  have g (n) := z.change.overSub (b n).over_trivial
  refine .kernel ⟨y, le_trans ?_ (O.error_le z B' v j null)⟩ (fun n => inf_kernel _ (off n)) (x.mono fun _ x => (Sys.over_sys.1 x).2.1)
  refine (O.error_between z B' v y (x.mono fun n x => (show ((b n).within ..).Over _ _ from (b n).within_trivial (off n) ▸ (g n).mul (over_full.2 x))) ?_).trans_le
    (le_trans ?_ ((O.error_sup_le z B' v i j).trans ?_))
  · simp only [(b _).within_trivial (off _), O.error_mul_full z B' v (.of_forall g) x]
    refine tendsto_nhds_unique (h.tendsto_share z top (.of_forall fun n => (b n).over_trivial) ?_) (by simp [(b _).excess_trivial, (b _).excess_source₂, (b _).rk_pos.ne'])
    simpa only [whole_subsystemClassMk, (b _).sys_eq] using Nagata.rational_pow top (O.fixed_prod B.members)
  · refine O.error_mono z B' v ?_ ?_ (.of_forall fun _ => subsystemClassMk_le inf_le_right) <;> filter_upwards [x, y, i, j] with n x y i j <;>
      simp only [Origin₃.Copy.sections, over_subsystemClassMk] at y i j
    · exact (b n).over_within x (off n) y.1 (y.2.1.trans (inf_le_inf_left _ (by simpa using (b n).le)))
    · exact (b n).over_within x (off n) (Class.sup _ i.1 j.1) (sup_le i.2.1 j.2.1)
  · simp only [(b _).within_hamming (off _), O.error_mul_full z B' v (.of_forall fun _ => (O.fixed_hamming ..).isOver) x]
    simpa using (h.error_hamming z top l one_pos).le

theorem exists_relations {κ : ℕ → ℝ} (x : (fam L u).Over fun n => sys (N n) (A n)) (p : ∀ n, 0 < κ n)
    (h : ∀ j : ℕ, ∀ᶠ n in 𝒩, (sys (N n) (A n)).hull L.S.V.const (j * κ n) ≤ c * κ n) : ∃ J : ℕ → (Fun L.k).Sub Unit,
    (∀ n, J n ≤ N n ∧ ∀ S, On S (N n) → On S (A n) → On S (J n)) ∧ Tendsto (fun n => (subsystemClassMk (J n) (N n) (A n)).share) 𝒩 (𝓝 0) ∧
      ∀ᶠ n in 𝒩, L.S.V.const (J n) ∧ colength (subsystemClassMk (J n) (N n) (A n)) ≤ c * κ n := by
  obtain ⟨k, t, few⟩ := (slow_tendsto.and (slow_of_eventually (.of_forall h))).exists
  replace t := (tendsto_natCast_atTop_atTop (R := ℝ)).comp t
  have p0 (n) := mul_nonneg (k n).cast_nonneg (p n).le
  let J n := N n ⊓ minimiser L.S.V.const (k n * κ n) (N n) (A n)
  have a : ∀ᶠ n in 𝒩, L.S.V.const (J n) ∧ colength (subsystemClassMk (J n) (N n) (A n)) + k n * κ n * (subsystemClassMk (J n) (N n) (A n)).share ≤ c * κ n := by
    filter_upwards [x, few] with n x few
    have m := isMinimiser (k := L.S.V.const) (Sys.over_sys.1 x).1 (p0 n) (A n)
    rw [show J n = _ from inf_of_le_right m.le]
    refine ⟨m.mem, few.trans_eq' ?_⟩
    rw [Sys.hull_sys, m.eq, colength_subsystemClassMk, share_subsys, excess_of_ge₂ m.le]; ring
  refine ⟨J, fun n => ⟨inf_le_left, fun S x y => Class.inf _ x (on_minimiser (p0 n) x y)⟩, squeeze_zero' (.of_forall fun _ => share_nonneg _) ?_ (t.const_div_atTop c),
    a.mono fun n a => a.imp_right (le_add_of_nonneg_right (mul_nonneg (p0 n) (share_nonneg _))).trans⟩
  filter_upwards [a, t.eventually_gt_atTop 0] with n a q
  have : 0 ≤ colength (subsystemClassMk (J n) (N n) (A n)) := by rw [colength_subsystemClassMk]; exact div_nonneg (sub_nonneg.2 (rk_mono inf_le_left)) (exc_nonneg ..)
  exact (le_div_iff₀' q).2 (le_of_mul_le_mul_right (by dsimp only [Function.comp]; linarith) (p n))

end RankTwoForms.Hybrid.Factor₃
