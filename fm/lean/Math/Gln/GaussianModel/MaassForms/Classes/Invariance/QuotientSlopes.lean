import Gln.GaussianModel.MaassForms.Variety.Defs
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace Maass.Invariance
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

variable {L L' : Lin} [World L] [World L'] {B N A Z K Y Y' : L.Sub Unit} {c w : ℝ}

theorem adds_sup_inf (z : IsSubbundlePair A Z) (h : IsSubbundlePair B N) (i : Indep (A.prod Z) (B.prod N)) : Adds A Z B N (B ⊔ A ⊓ N) (B ⊔ Z ⊓ N) := by
  simpa using adds_layer z h i

structure Stretches (ψ : SitedFieldEmbedding L L') (c : ℝ) : Prop where
  pos : 0 < c
  bdl {X : L.Sub Unit} : Bdl X → Bdl (ψ X)
  ht_eq {X : L.Sub Unit} : Bdl X → ht (ψ X) = c * ht X
  h0_eq {X : L.Sub Unit} (w) : Bdl X → h0 ⊥ (ψ X) (c * w) = c * h0 ⊥ X w
  negative (M) : ∃ Z : L.Sub Unit, Bdl Z ∧ 0 < rk Z ∧ h0 ⊥ Z M ≤ 0

namespace Stretches
variable {ψ : SitedFieldEmbedding L L'} (s : Stretches ψ c)
include s

theorem subquotient_map₂ (h : IsSubbundlePair B N) : IsSubbundlePair (ψ B) (ψ N) := ⟨s.bdl h.1, s.bdl h.2, ψ.mono h.3⟩

theorem exists_narrow (m : ℝ) {δ : ℝ} (p : 0 < δ) : ∃ M ≥ m, ∃ Z : L.Sub Unit, Bdl Z ∧ 0 < rk Z ∧ h0 ⊥ Z M ≤ 0 ∧ ht Z ≤ (M + δ) * rk Z := by
  obtain ⟨Z, z, r, h⟩ := s.negative m
  let S := (fun X => ht X / rk X) '' {X | Bdl X ∧ 0 < rk X ∧ X ≤ Z}
  have ne : S.Nonempty := ⟨_, Z, ⟨z, r, le_rfl⟩, rfl⟩
  have lo : m ∈ lowerBounds S := Set.forall_mem_image.2 fun X x => (le_div_iff₀ x.2.1).2 <| by
    simpa using (le_h0 ⟨Class.bot _, z, bot_le⟩ x.1 bot_le x.2.2 m).trans h
  obtain ⟨_, ⟨X, x, rfl⟩, l⟩ := Real.lt_sInf_add_pos ne p
  refine ⟨_, le_csInf ne lo, X, x.1, x.2.1, h0_le ⟨Class.bot _, x.1, bot_le⟩ fun Y y _ le => ?_, (div_le_iff₀ x.2.1).1 l.le⟩
  obtain e | p := (rk_nonneg Y).eq_or_lt
  · simpa [← e] using ht_nonneg y
  · simpa using (le_div_iff₀ p).1 (csInf_le ⟨m, lo⟩ ⟨Y, ⟨y, p, le.trans x.2.2⟩, rfl⟩)

theorem h0_le_of_slopesGe {m} (h : IsSubbundlePair B N) (ge : SlopesGe 0 ⊥ B m) (w) : h0 (ψ B) (ψ N) (c * w) ≤ c * h0 B N w := by
  have c0 := s.pos
  refine le_of_forall_pos_le_add fun δ p => ?_
  obtain ⟨S, t, b, n⟩ := Sys.exists_sites B N
  obtain ⟨M, l, Z, o, z, r, neg, top⟩ : ∃ M ≥ -m - w, ∃ Z : L.Sub Unit, On Sᶜ Z ∧ Bdl Z ∧ 0 < rk Z ∧ h0 ⊥ Z M ≤ 0 ∧ ht Z ≤ (M + δ / c) * rk Z := by
    obtain ⟨M, l, Z, z, h⟩ := s.exists_narrow (-m - w) (div_pos p c0)
    obtain ⟨g, -, o⟩ := exists_perm_off t (X := (⊤ : L.Sub Unit)) (by simp) Z
    have := h0_perm g ⟨Class.bot _, z, bot_le⟩ M
    exact ⟨M, l, _, o, by simp_all [ht_perm]⟩
  have h' := s.subquotient_map₂ h
  have e := h0_step h' (-(c * w)); rw [neg_neg] at e
  have y := subquotient_left_step h' (-(c * w)); have y' := step_le h' (-(c * w)); have oy := on_step h' (ψ.on b) (ψ.on n) (-(c * w))
  generalize step (ψ B) (ψ N) _ = Y at *
  have z₀ : IsSubbundlePair ⊥ Z := ⟨Class.bot _, z, bot_le⟩; have b₀ : IsSubbundlePair ⊥ B := ⟨Class.bot _, h.1, bot_le⟩
  have P := adds_sup_inf z₀ h (by sites)
  have Q := adds_sup_inf ⟨Class.bot _, s.bdl z, bot_le⟩ y (by sites [ψ.on b, ψ.on o])
  simp only [bot_inf_eq, sup_bot_eq] at P Q
  have up := h0_subadd b₀ P.isSubbundlePair_tensor (M + w)
  grw [P.h0_le (a := -M) ((slopesLe_iff z₀).2 (by simpa)), ge.h0_eq b₀ (by linarith)] at up
  have lo := le_h0 ⟨Class.bot _, s.bdl P.isSubbundlePair_tensor.2, bot_le⟩ Q.isSubbundlePair_tensor.2 bot_le (by grw [y']; simp) (c * (M + w))
  grw [s.h0_eq _ P.isSubbundlePair_tensor.2, up] at lo
  have d := Q.ht_eq; have k := Q.rk_eq
  simp only [ht_bot, rk_bot, sub_zero, zero_sub, neg_add_cancel_left, ψ.rk_eq, s.ht_eq z, s.ht_eq h.1] at lo d k e
  rw [sub_eq_iff_eq_add.1 k] at lo
  have r₀ : 0 ≤ rk Y - rk B := by simpa using rk_mono y.3
  have r₁ : rk Y - rk B ≤ 1 := by linarith [rk_nonneg B, show rk Y ≤ 1 by simpa using rk_mono (le_top (a := Y))]
  field_simp at top
  rw [e]; refine le_of_mul_le_mul_left ?_ r
  nlinarith [mul_le_mul_of_nonneg_left top r₀, mul_le_mul_of_nonneg_left r₁ (mul_pos r p).le]

theorem h0_le (h : IsSubbundlePair B N) (w) : h0 (ψ B) (ψ N) (c * w) ≤ c * h0 B N w := GaussianFoundations.h0_le (s.subquotient_map₂ h) fun Y y l l' => by
  have b : IsSubbundlePair ⊥ B := ⟨Class.bot _, h.1, bot_le⟩
  have t := tendsto_step_atBot b
  suffices ht B ≤ (c * h0 B N w + ht Y - c * w * (rk Y - rk B)) / c by rw [le_div_iff₀ s.pos] at this; rw [s.ht_eq h.1, ψ.rk_eq]; linarith
  refine (bdl_and_height_le_of_tendsto t ((Continuous.tendsto (f := fun X => (c * h0 B N w + ht Y - c * w * (rk Y - rk X)) / c) (by fun_prop) B).comp t)
    ((eventually_le_atBot (-w)).mono fun m le => ⟨bundle_step b m, ?_⟩).frequently).2
  have k : IsSubbundlePair (step ⊥ B m) N := ⟨bundle_step b m, h.2, (step_le b m).trans h.3⟩
  have := le_h0 (s.subquotient_map₂ k) y ((ψ.mono (step_le b m)).trans l) l' (c * w)
  have c0 := s.pos
  grw [s.h0_le_of_slopesGe k (slopesGe_step b m), h0_subadd (subquotient_step_right b m) h, (slopesLe_step b m).h0_eq (subquotient_step_right b m) (by linarith),
    s.ht_eq k.1, ψ.rk_eq] at this
  exact (le_div_iff₀ c0).2 (by linarith)

theorem h1_le (h : IsSubbundlePair B N) (w) : h1 (ψ B) (ψ N) (c * w) ≤ c * h1 B N w := by
  have := h0_sub_h1 (ψ B) (ψ N) (c * w)
  rw [s.ht_eq h.1, s.ht_eq h.2, ψ.rk_eq, ψ.rk_eq] at this
  linear_combination s.h0_le h w - this + c * h0_sub_h1 B N w

theorem isEven {D t η} (n : Bdl N) (h : IsEven N A D t η) : IsEven (ψ N) (ψ A) (c * D) (c * t) η := by
  obtain ⟨B, b, l, d, g, e⟩ := h
  have b₀ : IsSubbundlePair ⊥ B := ⟨Class.bot _, b, bot_le⟩; have c0 := s.pos
  refine ⟨ψ B, s.bdl b, ψ.mono l, by rwa [← ψ.map_inf, ψ.dist_eq, ψ.excess_hom_eq], ?_, ?_⟩
  · simpa using (slopesGe_iff (a := -(c * t)) (s.subquotient_map₂ b₀)).2 (by
      rw [slopesGe_iff b₀, neg_neg] at g; grw [neg_neg, s.h1_le b₀, g, mul_zero])
  · grw [← mul_neg, s.h0_le ⟨b, n, l⟩, s.h1_le ⟨b, n, l⟩, ← mul_add, e, ψ.excess_hom_eq, mul_assoc]

end Stretches

theorem excess_le_of_slopes {μ} (n : Neutral N) (h : IsSubbundlePair A N) (z : h0 ⊥ A μ ≤ 0) (y : Neutral Y) (y' : Neutral Y') (k : Neutral K) (l : K ≤ N ⊓ Y)
    {S : Set Site} (a : On S A) (o : On S N) (b : On Sᶜ Y) (b' : On Sᶜ Y') (w) :
    μ * exc K Y' ≤ (w + μ) * exc K (A ⊔ Y') + h0 A N (-w) * exc Y Y' := by
  have u : Neutral (Y ⊔ Y') := Class.sup _ y y'
  have q : IsSubbundlePair Y' (Y ⊔ Y') := ⟨y'.1, u.1, le_sup_right⟩
  have P := adds_sup_inf ⟨Class.bot _, h.1, bot_le⟩ q (by sites)
  have Q := adds_sup_inf h q (by sites)
  have e : exc (K ⊔ Y') (Y' ⊔ A ⊓ (Y ⊔ Y')) = exc K (A ⊔ Y') := by
    rw [← sup_inf_assoc_of_le _ q.3, excess_eq_rank_sub_rank_inf₂, inf_left_comm, inf_of_le_left (sup_le_sup_right (l.trans inf_le_right) _), inf_comm, ← excess_eq_rank_sub_rank_inf₂]
    simp [exc, sup_comm, sup_left_comm, sup_assoc]
  simp only [bot_inf_eq, sup_bot_eq] at P
  generalize Y' ⊔ A ⊓ (Y ⊔ Y') = Z at *
  have k : Neutral (K ⊔ Y') := Class.sup _ k y'
  have p := le_h0 P.isSubbundlePair_tensor (Class.inf _ k.1 P.isSubbundlePair_tensor.2) (le_inf le_sup_right P.isSubbundlePair_tensor.3) inf_le_right μ
  have q := le_h0 Q.isSubbundlePair_tensor (Class.sup _ k.1 P.isSubbundlePair_tensor.2) le_sup_right
    (sup_le (sup_le (le_sup_of_le_right (l.trans (inf_le_inf_left _ le_sup_left))) le_sup_left) Q.isSubbundlePair_tensor.3) (-w)
  rw [(P.alike_left y' u).h0_eq, z.antisymm (h0_nonneg P.1 _)] at p; rw [(Q.alike_left y' u).h0_eq] at q
  have := ht_sup_add_inf k.1 P.isSubbundlePair_tensor.2
  have m := excess_eq_rank_sub_rank_inf₂ (K ⊔ Y') Z
  rw [← e]; simp only [exc] at m ⊢
  linear_combination p + q + this + k.2 - y'.2 - μ * m

end Maass.Invariance
