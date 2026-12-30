import Gln.GaussianModel.RankTwo.BaseChange.Slopes.SlopeAdditivity
import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace RankTwoForms.Slopes
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

theorem sweep {α : Type*} [Lattice α] {P : α → Prop} {r d : α → ℝ} (S : HarderNarasimhanLattice P r d) [S.IsComplete] {a b : α} (p : HarderNarasimhanLattice.Pair P a b) {t h : ℝ} (h0 : 0 < h) (m : ℕ)
    (lo : S.QuotientSlopesGe a b t) (hi : S.Le a b (t + m * h)) (f : α → ℝ → ℝ)
    (H : ∀ x y s, HarderNarasimhanLattice.Pair P x y → a ≤ x → y ≤ b → t ≤ s → s ≤ t + m * h → S.QuotientSlopesGe x y s → S.Le x y (s + h) → f y s ≤ f x (s + h)) :
    f b t ≤ f a (t + (m + 1) * h) := by
  have all (j : ℕ) (l : j ≤ m + 1) : f b t ≤ f (S.step a b (t + j * h)) (t + j * h) := by
    induction j with
    | zero => simp [(S.step_eq_right p).2 lo]
    | succ j ih =>
      rw [Nat.cast_succ, add_one_mul, ← add_assoc]
      exact (ih (by omega)).trans (H _ _ _ (S.pair_steps p (by linarith)) (S.le_step p _) (S.step_le p _) (le_add_of_nonneg_right (by positivity))
        (by gcongr; omega) ((S.ge_step p _).quot (S.le_step p _)) ((S.le_quot_step p _).sub (S.step_le p _)))
  simpa [S.step_eq_left p hi (t := t + (m + 1) * h) (by linarith)] using all _ le_rfl

variable {Ω L : Lin} [Ranked Ω] [Ranked L] [Complete Ω] [Degrees Ω] [Degrees L] {ι : Type} [Finite ι] {e : Emb Ω L} {B : L.Sub ι} {Y : Ω.Sub ι} {c u v h : ℝ}

variable (ι e) in
structure KeepsSlopes : Prop where
  bdl {X : Ω.Sub ι} : Bdl X → Bdl (e X)
  ht {X : Ω.Sub ι} : Bdl X → ht (e X) = ht X
  ge {X' X : Ω.Sub ι} {a} : IsSubbundlePair X' X → SlopesGe 0 X' X a → SlopesGe 0 (e X') (e X) a

variable (e B) in
def shadow (c : NNReal) : HarderNarasimhanLattice (fun X : Ω.Sub ι => Bdl X) rk fun X => c * rk (e X ⊓ B) - ht X :=
  .ofRank (fun {X Y} x y => ⟨Bdl.sup x y, Bdl.inf x y, by
    have a : rk (e X ⊓ B ⊔ e Y ⊓ B) ≤ rk (e (X ⊔ Y) ⊓ B) := rk_mono (by rw [e.map_sup]; order)
    have b := rk_sup_add_inf (e X ⊓ B) (e Y ⊓ B)
    rw [← inf_inf_distrib_right, ← e.map_inf] at b
    linear_combination ht_sup_add_inf x y + (c : ℝ) * (a - b)⟩)
    ⟨c * rk B, fun X x => by linear_combination ht_nonneg x + (c : ℝ) * rk_mono (inf_le_right (a := e X) (b := B))⟩

instance (c) : (shadow e B c).IsComplete := HarderNarasimhanLattice.isComplete_of_closed _ fun a => isSeqClosed_iff_isClosed.1 fun Z X z t =>
  have cont : Continuous fun X : Ω.Sub ι => c * rk (e X ⊓ B) - a := by fun_prop
  (bdl_and_height_le_of_tendsto t ((cont.tendsto X).comp t) (.of_forall fun n => ⟨(z n).1, le_sub_comm.1 (z n).2⟩)).imp_right le_sub_comm.1

namespace KeepsSlopes
variable (k : KeepsSlopes ι e) (b : Bdl B)
include k b

theorem piece {X Z : Ω.Sub ι} {c : NNReal} {m : ℕ} {s : ℝ} (p : IsSubbundlePair X Z) (h0 : 0 < h) (eq : (c : ℝ) = m * h) (s0 : 0 ≤ s) (s1 : s ≤ c)
    (lo : (shadow e B c).QuotientSlopesGe X Z s) (hi : (shadow e B c).Le X Z (s + h)) :
    c * (GaussianFoundations.ht (e X ⊓ B) - GaussianFoundations.ht (e Z ⊓ B)) ≤ s * (GaussianFoundations.ht X - GaussianFoundations.ht Z) + h * (3 * c + 2 * h) * (rk Z - rk X) := by
  have bounds {X Z : Ω.Sub ι} (l : X ≤ Z) : rk (e X ⊓ B) ≤ rk (e Z ⊓ B) ∧ rk (e Z ⊓ B) - rk (e X ⊓ B) ≤ rk Z - rk X :=
    have l' := inf_le_inf_right B (e.le_iff.2 l)
    ⟨rk_mono l', by simpa only [excess_of_ge₂ l', e.excess_hom_eq, excess_of_ge₂ l] using excess_inf_right_le (e Z) (e X) B⟩
  have := sweep (hn 0) p (t := s - c) h0 (m + 1) (slopesGe_zero.2 fun U u l l' => by linear_combination lo U u l l' + (c : ℝ) * (bounds l').2)
    (slopesLe_zero.2 fun U u l l' => by push_cast; linear_combination hi U u l l' + (c : ℝ) * (bounds l).1 + (rk U - rk X) * eq)
    (fun U t => s * GaussianFoundations.ht U - c * GaussianFoundations.ht (e U ⊓ B) - t * (c * (rk (e U ⊓ B) - rk (e X ⊓ B)) + GaussianFoundations.ht X - GaussianFoundations.ht U - s * (rk U - rk X)) -
      2 * c * h * rk U + t * h * (rk Z - rk X)) fun U V t q l l' t0 _ ge le => by
    have u := k.bdl q.1; have v := Bdl.inf (k.bdl q.2) b
    have uv := e.le_iff.2 q.le
    have a₁ := slopesGe_zero.1 (k.ge q ge) _ (Bdl.sup u v) le_sup_left (sup_le uv inf_le_left)
    have a₂ := ht_sup_add_inf u v
    have a₃ := rk_sup_add_inf (e U) (e V ⊓ B)
    simp only [← inf_assoc, inf_of_le_left uv, k.ht q.1, k.ht q.2, e.rk_eq] at a₁ a₂ a₃
    have : 0 ≤ c + s + t := by linarith
    linear_combination (c : ℝ) * (a₁ + a₂ + t * a₃) + (c + s + t) * slopesGe_zero.1 ge U q.1 le_rfl q.le + 2 * (c : ℝ) * slopesLe_zero.1 le V q.2 q.le le_rfl +
      t ^ 2 * rk_mono q.le + h * (hi U q.1 l (q.le.trans l') + h * rk_mono (q.le.trans l'))
  have s2 := sub_nonneg.2 s1
  push_cast at this
  linear_combination this + (c - s) * lo X p.1 le_rfl p.le - h * (rk Z - rk X) * eq

theorem le_skew (y : Bdl Y) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (H : ∀ X, Bdl X → c ≤ GaussianFoundations.ht X + u * exc X Y + v * exc Y X) :
    c ≤ GaussianFoundations.ht B + u * exc B (e Y) + v * exc (e Y) B := by
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  obtain ⟨Λ, Λ0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const (half_pos ε0)).eventually_ge_atTop ((u + v) * GaussianFoundations.ht Y))).exists
  lift Λ to NNReal using Λ0.le
  have cont : Continuous fun h : ℝ => h * ((3 * Λ + 2 * h + (u + v)) * Nat.card ι + v * rk Y - c) := by fun_prop
  obtain ⟨m, m0, err⟩ := ((eventually_gt_atTop 0).and (((cont.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat (Λ : ℝ))).eventually_le_const
    (u := Λ * (ε / 2)) (by rw [zero_mul]; positivity))).exists
  have h0 : (0 : ℝ) < Λ / m := by positivity
  have eq : (Λ : ℝ) = m * (Λ / m) := by field_simp
  dsimp at err big
  generalize (Λ / m : ℝ) = h at *
  have := sweep (shadow e B Λ) (a := ⊥) (b := ⊤) ⟨Class.bot _, Class.top _, bot_le⟩ (t := 0) h0 m
    (fun X x _ l => by linear_combination ht_nonneg x + ht_top (L := Ω) (ι := ι) + (Λ : ℝ) * rk_mono (inf_le_inf_right B (e.le_iff.2 l)))
    (fun X x _ _ => by
      simp only [Lax.map_bot, bot_inf_eq, rk_bot, ht_bot, ← eq]
      linear_combination ht_nonneg x + (Λ : ℝ) * (rk_mono (inf_le_left (a := e X) (b := B)) + e.rk_eq X))
    (fun X s => u * GaussianFoundations.ht X - (u + v) * GaussianFoundations.ht (X ⊓ Y) - Λ * (GaussianFoundations.ht (e X ⊓ B) + u * rk (e X ⊓ B) - (u + v) * rk (e (X ⊓ Y) ⊓ B)) +
      s * (GaussianFoundations.ht X + u * rk X + v * rk Y - (u + v) * rk (X ⊓ Y) - c) - h * (3 * Λ + 2 * h + (u + v)) * rk X) fun X Z s p _ _ s0 s1 ge le => by
    have zy := Bdl.inf p.2 y
    have a₁ := le _ (Bdl.sup p.1 zy) le_sup_left (sup_le p.le inf_le_left)
    have a₂ := (shadow e B Λ).supermodular p.1 zy
    have a₃ := rk_sup_add_inf X (Z ⊓ Y)
    have a₄ := H X p.1
    rw [← inf_assoc, inf_of_le_left p.le] at a₂ a₃
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm Y] at a₄
    linear_combination k.piece b p h0 eq s0 (by linarith) ge le + u * ge X p.1 le_rfl p.le + h * a₄ +
      (u + v) * (a₁ + a₂ + s * a₃ + h * rk_mono (sup_le p.le (inf_le_left (b := Y))))
  simp only [Lax.map_bot, Lax.map_top, bot_inf_eq, top_inf_eq, rk_bot, rk_top, ht_bot, ht_top] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm B, e.rk_eq]
  refine le_of_mul_le_mul_left ?_ Λ0
  linear_combination this + big + err + (c - v * rk Y) * eq

end KeepsSlopes

theorem Frames.Computes.keepsSlopes {Ω L : Lin} [World Ω] [World L] {k : SubField Ω} [Plenty k] {𝓐 : Frames k ⊤} (H : 𝓐.Computes) (e : SitedFieldEmbedding Ω L)
    (bdl : ∀ {X : Ω.Sub ι}, Bdl X → Bdl (e X) ∧ ht (e X) = ht X) (unit : ∀ {X : Ω.Sub Unit}, Bdl X → Bdl (e X) ∧ ht (e X) = ht X)
    (sub : ∀ {X : Ω.Sub ι} {v}, Bdl X → 0 < v → SlopesGe 0 ⊥ X (-v) → SlopesGe 0 ⊥ (e X) (-v)) : KeepsSlopes ι e.toEmb := by
  refine ⟨fun x => (bdl x).1, fun x => (bdl x).2, fun {Z' Z a} q g => slopesGe_of_approx (c := 1) (bdl q.2).1 fun ε ε0 => ?_⟩
  obtain ⟨Y', Y, b, s, l', l, -, -, r, g₀, g⟩ := exists_bounded q g (on_univ _) (on_univ _) ε0
  refine ⟨e Y', e Y, ⟨(bdl s.1).1, (bdl s.2).1, e.le_iff.2 s.le⟩, e.le_iff.2 l', e.le_iff.2 l, by simpa using r, slopesGe_zero.2 fun X x lo hi => ?_⟩
  generalize a - ε = a at g ⊢
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  obtain ⟨δ, d, d₁, d₂⟩ := exists_small ((small (ε := 1 / 2) id).and (small (ε := ε) (4 * (rk (e Y) - rk X) * ·)))
  obtain ⟨w, w0, w₁, w₂⟩ := ((eventually_gt_atTop 0).and <| (eventually_ge_atTop (a - b)).and (eventually_ge_atTop a)).exists
  obtain ⟨T, cT, oX, o', o⟩ := Site.exists_large ((eventually_on X).and <| (eventually_on Y').and (eventually_on Y))
  obtain ⟨K, bK, oK, gK, rK, hK⟩ := H.exists_knife_off cT w0 d
  have bM := Bdl.sup s.1 (Bdl.inf s.2 (Bdl.pow bK))
  have main := ht_sup_le_of_ge (subquotient_bot_of_bdl (bdl bM).1) (sub bM (by linarith) (H.ge_cut s bK o' o oK g₀ g gK (add_pos w0 d) (by linarith))) x bot_le
  have iX := On.indep_compl oX (e.on oK); have iY := On.indep_compl (e.on o) (e.on oK)
  have eq := (adds_pow_quot ⟨x, (bdl s.2).1, hi⟩ (unit bK).1).ht_eq
  rw [e.map_sup, e.map_inf, Lax.map_pow, ← sup_assoc, sup_of_le_left lo, rk_sup_inf_pow iY iX hi, e.rk_eq K] at main
  simp only [rk_top, Nat.card_unique, Nat.cast_one, ht_top, (unit bK).2, e.rk_eq K] at eq
  have := sub_nonneg.2 (rk_mono hi)
  dsimp at d₁
  refine le_of_mul_le_mul_left (a := rk K) ?_ (by linarith)
  linear_combination main - eq + (rk (e Y) - rk X) * (hK + (w + δ) * rk_le_one K) + ε * (rK + d₁) + d₂ / 2

end RankTwoForms.Slopes
