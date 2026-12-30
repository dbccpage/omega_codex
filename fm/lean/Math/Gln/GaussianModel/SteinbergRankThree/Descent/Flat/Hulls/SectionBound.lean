import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Hulls.FieldExtension
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Hulls.HullGrowth
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Hulls.Volumes

namespace SteinbergRankThree.Descent.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter Topology RankTwoForms.Nagata
open RankTwoForms (Fun)

variable {G : HaarGroup} {A : Base G} {w C Λ ε : ℝ}

theorem tendsto_pad {𝓕 : Family A.V} {X : ℕ → Sys A.Ω} (x : 𝓕.Over X) (z : 0 < w) (l : 0 ≤ Λ) : ∀ᶠ p in 𝓕.pads (w * 𝓕.unit ·),
    Tendsto (fun n => 𝓕.term X Λ (n, p n)) 𝓕.𝒰 (𝓝 (𝓕.hull (fun n => (p n).1 * X n) Λ)) := by
  filter_upwards [hullIn_pad x z, 𝓕.pads_over fun n => mul_pos z (𝓕.unit_pos n)] with p h ⟨o, k⟩
  exact h Λ l ▸ Family.tendsto_hullIn (o.mul x) k l

theorem hullAt_le_of_bounded {𝓕 : Family A.V} {X : ℕ → Sys A.Ω} (x : 𝓕.Over X) (z : 0 < w) (c : 0 ≤ C) (l : 0 ≤ Λ)
    (b : ∀ᶠ p in 𝓕.pads (w * 𝓕.unit ·), 𝓕.BoundedBy (fun n => (p n).1 * X n) C) : 𝓕.hullAt X w Λ ≤ 𝓕.hullAt X w C := by
  refine le_of_forall_gt_imp_ge_of_dense fun a h => ?_
  obtain ⟨d, h, lt⟩ := exists_between h
  refine Family.hullAt_le_of_eventually x.sourced z l (Family.eventually_of_pads ?_)
  filter_upwards [b, tendsto_pad x z l, tendsto_pad x z c, Family.pads_of_eventually (Family.eventually_term_lt x.sourced z c h)] with p b s t k
  exact s.eventually_le_const (((b Λ l).trans (le_of_tendsto t (k.mono fun _ => le_of_lt))).trans_lt lt)

variable {F : A.Over} {K L : RankTwoForms.Ground} {e : K.Hom L} (q : Square F e) {u : ℕ → ℕ} (t : Tendsto u (hyperfilter ℕ) atTop)
  {P : ℕ → Sys A.Ω} {X : ℕ → Sys F.Ω}

theorem hull_up {Y Z : Sys A.Ω} (y : Y.Over A.v.const A.v.field) (z : Z.Over A.v.const A.v.field) (Λ : ℝ) :
    (F.incl.sys Y * F.incl.sys Z).hull F.consts Λ = (Y * Z).hull A.v.const Λ := by
  have l : A.v.const ≤ A.v.field := A.V.le
  rw [← Sys.hull_map F.incl.fn.emb l (consts_iff F) (y.mul z), Sys.map_mul _ l y z]

theorem Square.eventually_section_bound [Agrees q.low] [Agrees q.high] (r : (family A.V t).Over P) (x : (family F.V t).Over X) (z : 0 < w) (c : 0 ≤ C) (e0 : 0 < ε)
    (b : ∀ᶠ p in (family F.V t).pads (w * (family F.V t).unit ·), (family F.V t).BoundedBy (fun n => (p n).1 * X n) C)
    (h : ∀ M, Full (fam K u) M → ∃ B > 0, ∀ Λ ≥ B,
      (fam K u).hull (fun n => image q.low (P n) * M n) Λ ≤ (fam L u).hull (fun n => image q.high (X n) * Fun.sys e.emb.toPoint (M n)) B) :
    ∀ᶠ n in 𝒩, ∀ᶠ p in F.V.pads (w * (family F.V t).unit n), letI κ := p.2 * (family F.V t).unit n ^ 2
      (F.incl.sys (P n) * p.1).hull F.consts (2 * (C * κ)) ≤ (X n * p.1).hull F.v.const (C * κ) + ε * κ := by
  simp only [← map_pads F, eventually_map]
  refine Family.eventually_of_pads (𝓕 := family A.V t) ?_
  filter_upwards [(tendsto_up F t _).eventually (b.and (tendsto_pad x z c)), tendsto_pad r z (mul_nonneg zero_le_two c), full_pad q.low t z,
    (family A.V t).pads_over fun n => mul_pos z ((family A.V t).unit_pos n)] with p ⟨b, hi⟩ lo f ⟨o, k⟩
  obtain ⟨B, b0, h⟩ := h _ f
  have o' : (family F.V t).Over fun n => F.incl.sys (p n).1 := Eventually.mono o fun _ => Pads.over_up F
  have key : (family A.V t).hull (fun n => (p n).1 * P n) (2 * C) ≤ (family F.V t).hull (fun n => F.incl.sys (p n).1 * X n) (2 * B) := by
    refine (hull_eq q.low t (o.mul r) c).trans_le (.trans ?_ (hull_eq q.high t (o'.mul x) b0.le).ge)
    gcongr 2 * ?_
    refine (Varieties.hull_mono (𝓕 := fam K u) (Eventually.mono (o.mul r) fun _ => over_image q.low) c (le_max_right B C)).trans ?_
    refine le_of_eq_of_le (iInf_congr fun _ => (fam K u).lim_congr ?_) ((h _ (le_max_left B C)).trans_eq (iInf_congr fun _ => (fam L u).lim_congr ?_))
    · filter_upwards [o, r] with n o r; rw [Pi.mul_apply, image_mul _ o r, mul_comm (image ..)]
    · filter_upwards [o, o', x] with n o o' x; rw [Pi.mul_apply, image_mul _ o' x, q.image_up o, mul_comm (image ..)]
  filter_upwards [lo.eventually_lt (hi.add_const ε) ((key.trans (b _ (by positivity))).trans_lt (lt_add_of_pos_right _ e0)), o, r, k] with n h o r k
  have κ : 0 < (p n).2 * max (u n : ℝ) 1 ^ 2 := by positivity
  simp only [Family.term, Prod.map_fst, Prod.map_snd, id, div_add' _ _ _ κ.ne', div_lt_div_iff_of_pos_right κ] at h ⊢
  rw [hull_up r o, mul_comm (P n), mul_comm (X n), ← mul_assoc 2, mul_comm (2 * C), mul_comm C]
  exact h.le

end SteinbergRankThree.Descent.Pads
