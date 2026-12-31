import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.FullSystems.ExactCuts

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X Y Z V K : ∀ n, Sys (Ω n)} {a : Fin 2 → ℝ} {α β : 𝓕.Cl} {v σ Λ : ℝ}

theorem BoxLike.cls_sub_le (z : BoxLike 𝓕 Z) (s : 0 < σ) (k : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (Z n) ∧ σ * (Z n).rank ≤ (K n).rank) :
    𝓕.Rational K ∧ 𝓕.cls K ≼ 𝓕.cls Z := by
  refine ⟨(z.rational.of_share s k).1, fun α nef => ?_⟩
  obtain ⟨C, h⟩ := skolem.1 (k.mono fun _ => And.left)
  obtain ⟨N, h⟩ := skolem.1 h
  obtain ⟨A, h⟩ := skolem.1 h
  simp only [eventually_and] at h
  obtain ⟨c, le, eK, eZ⟩ := h
  have x : 𝓕.Rational fun n => sys (N n) (A n) := z.rational.congr (eZ.mono fun _ => .symm)
  have pos := Eventually.mono x.over fun _ x => (Sys.over_sys.1 x).2.2
  have mem : ∀ᶠ n in 𝓕.𝒰, exc (C n) (A n) / exc (N n) (A n) ∈ Set.Icc σ 1 := by
    filter_upwards [k, le, eK, eZ, pos] with n k l a b p using ⟨(le_div_iff₀ p).2 (by simpa [← a, ← b] using k.2), (div_le_one p).2 (excess_mono₃ l le_rfl)⟩
  obtain ⟨ρ, ⟨lo, hi⟩, share⟩ : ∃ ρ ∈ Set.Icc σ 1, Tendsto _ _ (𝓝 ρ) := ⟨_, 𝓕.lim_mem mem, 𝓕.tendsto_lim mem⟩
  have h := nef.dot_mono (cls_pieces x (c.and le) share)
  simp only [cls_congr eK, cls_congr eZ, map_add, map_smul, smul_eq_mul] at h
  obtain rfl | hi := hi.eq_or_lt
  · linarith
  have q := z.cls_le_quot ⟨(x.pieces (c.and le) share).2.1 hi, (1 - ρ) / 2, by linarith, by
    filter_upwards [le, eZ, pos, share.eventually_le_const (show ρ < (1 + ρ) / 2 by linarith)] with n l e p t
    refine ⟨⟨_, _, _, le_sup_of_le_left inf_le_right, rfl, e⟩, ?_⟩
    simp only [← e, Sys.rank_sys, Cut.excess_sup_of_le₄ l]
    linarith [(div_le_iff₀ p).1 t]⟩ nef
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left q (sub_pos.2 hi).le]) (s.trans_le lo)

theorem Full.vol_mono (a : Nef α) (b : Nef β) (h : α ≼ β) : 𝓕.vol α ≤ 𝓕.vol β := by
  linarith [h a, h b, vol_eq_dot α, vol_eq_dot β, Varieties.dot_comm α β]

theorem BoxLike.colon (z : BoxLike 𝓕 Z) (x : 𝓕.Over X) (y : 𝓕.Rational Y) (sub : ∀ᶠ n in 𝓕.𝒰, (X n * Y n).IsSub (𝓕.const n) (Z n))
    (share : Tendsto (fun n => (X n * Y n).rank / (Z n).rank) 𝓕.𝒰 (𝓝 σ)) (nef : Nef α) (le : 𝓕.cls Z ≼ α + 𝓕.cls Y)
    (pos : 0 < 𝓕.vol α) (l : 0 ≤ Λ) (many : 𝓕.vol α ≤ σ * 𝓕.hull X Λ) :
    Full 𝓕 X ∧ Inverse 𝓕 X Y Z ∧ 𝓕.cls X ≼ α ∧ α ≼ 𝓕.cls X := by
  have s0 := pos_of_mul_pos_left (pos.trans_le many) (hull_nonneg x l)
  have s1 : σ ≤ 1 := le_of_tendsto share (sub.mono fun n h => div_le_one_of_le₀ h.rank_le (Sys.rank_nonneg _))
  have half : ∀ᶠ n in 𝓕.𝒰, ((X * Y) n).IsSub (𝓕.const n) (Z n) ∧ σ / 2 * (Z n).rank ≤ ((X * Y) n).rank := by
    filter_upwards [sub, z.rational.over, share.eventually_const_le (half_lt_self s0)] with n s z l using ⟨s, (le_div_iff₀ z.pos).1 l⟩
  have ⟨r, h⟩ := z.cls_sub_le (half_pos s0) half
  replace r := r.of_mul x y.over
  replace h : 𝓕.cls X ≼ α := (h.trans le).congr (by rw [cls_mul r y]; abel)
  grw [Full.hull_le_of_vol (f := fun w => 𝓕.vol (α + ∑ i, w i • 𝓕.ruling i)) r (by simp [vol_eq_dot]; fun_prop) (by simp) pos.le (fun T K δ d k => by
    have o := ((r.mul T.rational).of_share d k).1
    have := ((z.mul_box T.box).cls_sub_le (K := K * Y) (mul_pos d (half_pos s0)) (by
      filter_upwards [k, half, y.over, T.over] with n ⟨k, a⟩ ⟨h, b⟩ y t
      simp only [Pi.mul_apply, Sys.rank_mul] at k a h b ⊢
      have := (Y n).rank_nonneg
      have := (T.sys n).rank_nonneg
      exact ⟨(k.mul_right y.source).trans (mul_right_comm (X n) .. ▸ h.mul_right t.source), by linear_combination (Y n).rank * a + δ * (T.sys n).rank * b⟩)).2
    rw [cls_mul o y, cls_mul z.rational T.rational] at this
    rw [← T.box.cls_eq]
    exact Full.vol_mono (.cls K) (nef.add (.cls _)) ((this.add le).congr (by abel))) l] at many
  obtain rfl := s1.antisymm ((le_mul_iff_one_le_left pos).1 (by grw [price_hull_le_parameter₂ x pos.le] at many; exact many))
  have ⟨f, e⟩ := full_of_hull r pos (Full.vol_mono (.cls X) nef h) (by linarith)
  have k : α ≼ 𝓕.cls X := .of_length (by simpa using (Nef.cls X).length_sq_le_of_vol (δ := 0) nef h pos (by simp [e]))
  exact ⟨f, ⟨r, y, z, sub, share, le.trans (k.add (.refl _))⟩, h, k⟩

end SteinbergRankThree.Descent
