import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Lines.OrdinaryLine
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Pencils

noncomputable section

namespace FormsAsCovers.Blur.Thick.Lines
open Grand GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Finset Filter FormsAsCovers.Blur.Gauss
open GaussianFoundations.Motives (Qbar)

variable {ι σ : Type} [Finite ι] [Finite σ] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {q D N δ H h ε : ℝ} {T : Set Site}

variable (W) in
structure IsAxisPencil (q D N δ : ℝ) (Z : Qbar → L.Sub ι) : Prop where
  out : ∃ (T : Set Site) (Y : (axis W).Ω.Sub ι) (B : Finset Qbar), T.Countable ∧ (∀ c, On T (Z c)) ∧ Bdl Y ∧ ht Y ≤ q * D ∧ |Gauss.corank₃ Y - q| ≤ q * δ ^ 2 ∧ #B ≤ N ∧
    ∀ c ∉ B, distAt ((D / N) • (axis W).div c) Y ((axis W).emb (Z c)) ≤ q * δ ^ 2

theorem IsAxisPencil.of_size {Z : Qbar → L.Sub σ} {Y} (m : (axis W).Member T H h Z Y) (c : T.Countable) (R : L.Sub (σ ⊕ ι))
    (size : HasSize (((axis W).emb R).relImage Y) (q * D) ε) (rank : |Gauss.corank₃ (((axis W).emb R).relImage Y) - q| ≤ ε) (e0 : 0 < ε) (h0 : 0 < h) (D0 : 0 < D)
    (small : 3 * ε ≤ q * δ ^ 2) (many : 2 * H * h ≤ ε ^ 2 * N) (deep : D * h ≤ ε * N) : IsAxisPencil W q D N δ fun c => R.relImage (Z c) := by
  obtain ⟨Y', b, ht', near⟩ := size
  obtain ⟨S, c', on⟩ := exists_on R
  have N0 : 0 < N := pos_of_mul_pos_right ((mul_pos D0 h0).trans_le deep) e0.le
  have t : 0 < ε / h := by positivity
  let B := {c | ε < (red ((ε / h) • (axis W).div c)).relLoss ((axis W).emb R) Y}
  have few (s : Finset Qbar) (l : ↑s ⊆ B) : #s ≤ N := by
    have sum (X : L.Sub σ) : ∑ c ∈ s, ε / h * (red ((ε / h) • (axis W).div c)).loss Y ((axis W).emb X) ≤ H := by
      have := sum_loss_le (S := s) (fun c _ => ((axis W).posDiv c t).nonneg) (((axis W).disjoint_smul t.le).set_pairwise _) m.bdl ((axis W).neutral X).1
      rw [((axis W).neutral X).2, add_zero] at this
      simpa only [map_smul, (axis W).divisorDegree_div, smul_eq_mul, mul_one] using this.trans m.ht_le
    have := add_le_add (sum (R.map .fst)) (sum (R.comap .inl))
    grw [← sum_add_distrib, ← card_nsmul_le_sum _ _ (ε / h * ε) fun c k => ?_, nsmul_eq_mul] at this
    · exact le_of_mul_le_mul_left (by field_simp at this; linarith) (sq_pos_of_pos e0)
    rw [← mul_add]; gcongr
    refine (l k).le.trans ((Spec.relLoss_le ..).trans ?_)
    simp only [Spec.mapLoss, ← red_map _ ((axis W).neutral R), Spec.rk_eq, Hom.map_map, Hom.map_comap]; linarith
  have fin : B.Finite := Set.not_infinite.1 fun i => let ⟨s, l, e⟩ := i.exists_subset_card_eq (⌊N⌋₊ + 1); (few s l).not_gt (by simpa [e] using Nat.lt_floor_add_one N)
  refine ⟨T ∪ S, Y', fin.toFinset, c.union c', fun c => by sites [m.on_value c], b, ht', ?_, few _ (by simp), fun c out => ?_⟩
  · have := (abs_rk_sub_le ..).trans near
    simp only [Gauss.corank₃, abs_le] at this rank ⊢; constructor <;> linarith
  have z : 0 < D / N := by positivity
  have mono := loss_red_anti (U := (axis W).div c) ⟨(axis W).div_nonneg c, by simp⟩ z ((div_le_div_iff₀ N0 h0).2 deep) Y' ((axis W).emb (R.relImage (Z c)))
  rw [loss_red_eq ((axis W).posDiv c z), loss_red_eq ((axis W).posDiv c t), div_le_div_iff_of_pos_right two_pos, sub_le_sub_iff_left] at mono
  have zero : (red ((ε / h) • (axis W).div c)).relLoss ((axis W).emb R) ((axis W).emb (Z c)) ≤ 0 := (Spec.relLoss_le ..).trans (by
    have e X : (red ((ε / h) • (axis W).div c)).loss ((axis W).emb (Z c)) ((axis W).emb X) = 0 := by
      rw [← Spec.dist_sup_eq_loss, red_sup ((axis W).neutral _) ((axis W).neutral _), dist_self]
    simp only [Spec.mapLoss, ← red_map _ ((axis W).neutral R), Spec.rk_eq, ← Hom.map_map, ← Hom.map_comap, e]; simp)
  have out : dist _ _ ≤ ε := not_lt.1 (mt fin.mem_toFinset.2 out)
  grw [mono, distAt_eq ((axis W).posDiv c t), Hom.map_relImage, dist_le_zero.1 zero, dist_triangle _ ((red _ ((axis W).emb R)).relImage (red _ Y)),
    dist_triangle _ (red _ (((axis W).emb R).relImage Y)), out, Spec.dist_le, near, dist_relImage, dist_self, m.dist_le c t, mul_div_cancel₀ _ h0.ne']
  linarith

def joint {Q : Width τ} [Q.Linear] (F : Frame W Q) (κ : ℝ) (S : Finset Qbar) (Z : Qbar → L.Sub ι) : ℝ := Gauss.corank₃ (S.inf fun c => Z c ⊔ (cells F κ {c}).pow ι)

theorem IsAxisPencil.joint_le {Z : Qbar → L.Sub ι} (h : IsAxisPencil W q D N δ Z) (q0 : 0 < q) (D0 : 0 < D) (N1 : 1 ≤ N) (d0 : 0 < δ) (d1 : δ ≤ 1 / 20) : ∃ T : Set Site, T.Countable ∧
    ∀ {Q : Width τ} [Q.Linear] (F : Frame W Q), Q.scale = D / δ ^ 2 → T ⊆ F.sitesᶜ → ∀ n : ℕ, 3 * N ≤ δ ^ 4 * n → ∀ S,
      joint F (n : ℝ)⁻¹ S Z ≤ q * (1 + 2 * δ) + (n : ℝ)⁻¹ * (#S * (7 * q * δ) + N * Nat.card ι) := by
  classical
  obtain ⟨T, Y, B, count, on, bdl, deg, rank, few, near⟩ := h
  have sq : δ ^ 2 ≤ δ / 20 := by nlinarith
  have qs := mul_le_mul_of_nonneg_left sq q0.le
  have qd := mul_pos q0 d0
  rw [abs_le] at rank
  obtain ⟨T'', c'', o''⟩ := exists_on Y
  refine ⟨_, count.union c'', fun F sc fresh n many S => ?_⟩
  have l0 : 0 < D / δ ^ 2 := by positivity
  rw [Set.union_subset_iff] at fresh
  have z c := On.mono (on c) fresh.1
  have n0 : (0 : ℝ) < n := pos_of_mul_pos_right (lt_of_lt_of_le (by linarith) many) (by positivity)
  obtain ⟨j, lo, hi⟩ : ∃ j : ℕ, 2 * N ≤ j * δ ^ 2 ∧ j * δ ^ 2 ≤ 3 * N := ⟨⌈2 * N / δ ^ 2⌉₊, (div_le_iff₀ (by positivity)).1 (Nat.le_ceil _), by
    grw [Nat.ceil_lt_add_one (by positivity)]; field_simp; linarith⟩
  have j0 : (0 : ℝ) < j := pos_of_mul_pos_left (lt_of_lt_of_le (by linarith) lo) (by positivity)
  have jk : j * (n : ℝ)⁻¹ ≤ δ ^ 2 := (mul_inv_le_iff₀ n0).2 (le_of_mul_le_mul_right (by linarith) (sq_pos_of_pos d0))
  have k : (n : ℝ)⁻¹ ≤ δ ^ 2 := (le_mul_of_one_le_left (by positivity) (mod_cast j0)).trans jk
  have t0 : 0 < (1 + δ) * (D / δ ^ 2) / j := by positivity
  obtain ⟨A, a, b⟩ := axis_roch F (sc.symm ▸ l0) z (On.mono o'' fresh.2) bdl (B := B) (ε := q * δ ^ 2) t0 (fun c n => by
    have := loss_red_anti (U := (axis W).div c) ⟨(axis W).div_nonneg c, by simp⟩ t0 (t := D / N) (by field_simp; nlinarith) Y ((axis W).emb (Z c))
    rw [loss_red_eq ((axis W).posDiv c t0), loss_red_eq ((axis W).posDiv c (by positivity))] at this
    linarith [near c n]) (inv_pos.2 n0) (by linarith) (j := j) d0 (by rw [sc]; field_simp)
  have y : Gauss.corank₃ Y ≤ q * (1 + δ / 20) := by linarith
  have y0 := corank_nonneg₃ Y
  replace a : Gauss.corank₃ A ≤ q * (1 + 2 * δ) := by grw [a, jk, y, sq]; nlinarith
  replace b c (m : c ∉ B) : exc A (Z c ⊔ (cells F (n : ℝ)⁻¹ {c}).pow ι) ≤ (n : ℝ)⁻¹ * (7 * q * δ) := by
    refine (b c m).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    grw [sc, deg, k, y]; field_simp; linarith
  have all c : exc A (Z c ⊔ (cells F (n : ℝ)⁻¹ {c}).pow ι) ≤ (n : ℝ)⁻¹ * (7 * q * δ + if c ∈ B then (Nat.card ι : ℝ) else 0) := by
    split_ifs with m
    · grw [excess_mono₃ le_top le_sup_right, ← Gauss.corank_eq_exc_top, Gauss.corank₃, rk_pow, rk_cells F (by positivity), ← le_max_left, card_singleton, Nat.cast_one]
      nlinarith [inv_pos.2 n0]
    · rw [add_zero]; exact b c m
  grw [joint, Gauss.corank_eq_exc_top, excess_triangle₄ _ A, ← Gauss.corank_eq_exc_top, a, Gauss.excess_finsetInf_le₃, sum_le_sum fun c _ => all c, ← mul_sum, sum_add_distrib, sum_ite_mem, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, card_le_card inter_subset_right, few]

end FormsAsCovers.Blur.Thick.Lines
