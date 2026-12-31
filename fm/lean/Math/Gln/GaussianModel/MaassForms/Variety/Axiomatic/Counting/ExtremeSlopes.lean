import Gln.GaussianModel.MaassForms.Variety.Degree.Family

namespace Maass.Varieties.Printed.Counting
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules Lin.Sub Filter Topology
noncomputable section

section World
variable {L : Lin} [World L] {κ : Type} [Finite κ] {A A' B N : L.Sub κ} {t : ℝ} {S : Set Site}

def move (t : ℝ) (A : L.Sub κ) : L.Sub κ := smoothing (2 * t) A t

theorem bdl_move_slope (t : ℝ) (A : L.Sub κ) : Bdl (move t A) := subbundle_smoothing ..
theorem on_move (o : On S A) (t : ℝ) : On S (move t A) := on_smoothing o ..
theorem perm_move (g) (t : ℝ) (A : L.Sub κ) : perm g (move t A) = move t (perm g A) := perm_smoothing ..

theorem move_eq (l : 0 ≤ t) (A : L.Sub κ) : ht (move t A) + t * dist (move t A) A = tiltHt t A := by
  refine le_antisymm (le_tiltHt fun X x => ?_) (tiltHt_le l (bdl_move_slope ..) A)
  have h := le_hp x (2 * t) A t
  rw [hp_eq, abs_of_nonneg (by positivity)] at h
  rw [dist_eq_two_mul_excess X, dist_eq_two_mul_excess (move ..), move]
  linarith

theorem le_move (l : 0 ≤ t) (b : Bdl B) (h : ht B + t * dist B A ≤ tiltHt t A) : B ≤ move t A := by
  refine le_smoothing b ?_
  rw [← move_eq l, dist_eq_two_mul_excess B, dist_eq_two_mul_excess (move ..), move] at h
  rw [hp_eq, abs_of_nonneg (by positivity)]
  linarith

theorem move_mono (l : 0 ≤ t) (h : A ≤ A') : move t A ≤ move t A' := by
  have b := bdl_move_slope t A
  have b' := bdl_move_slope t A'
  refine le_sup_left.trans (le_move l (Bdl.sup b b') ?_)
  have d (X Y : L.Sub κ) : dist (X ⊔ Y) A' + dist (X ⊓ Y) A ≤ dist X A + dist Y A' := by
    have p : rk (X ⊔ Y ⊔ A') ≤ rk (X ⊔ A ⊔ (Y ⊔ A')) := rk_mono (by order)
    have q : rk (X ⊓ Y ⊔ A) ≤ rk ((X ⊔ A) ⊓ (Y ⊔ A')) := rk_mono (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup inf_le_right h))
    simp only [dist_eq_two_mul_excess, exc]
    linarith [rk_sup_add_inf X Y, rk_sup_add_inf (X ⊔ A) (Y ⊔ A')]
  linarith [mul_le_mul_of_nonneg_left (d (move t A) (move t A')) l, ht_sup_add_inf b b', move_eq l A, move_eq l A', tiltHt_le l (Bdl.inf b b') A]

theorem move_neutral (l : 0 < t) (n : Neutral N) : move t N = N := by
  have e := move_eq l.le N
  rw [tiltHt_neutral l.le n] at e
  exact dist_le_zero.1 (by nlinarith [ht_nonneg (bdl_move_slope t N)])

theorem move_le (l : 0 < t) (n : Neutral N) (h : A ≤ N) : move t A ≤ N := (move_mono l.le h).trans (move_neutral l n).le

theorem slopesGe_move (l : 0 ≤ t) (A : L.Sub κ) : SlopesGe 0 ⊥ (move t A) (-t) := slopesGe_of_tiltHt l (move_eq l A)

theorem slopesLe_move (l : 0 ≤ t) (A N : L.Sub κ) : SlopesLe 0 (move t A) N t := slopesLe_of_tiltHt l (move_eq l A) N

end World

theorem eventually_short {I : Type} {l : Filter I} {h d : ℝ → I → ℝ} {f : ℝ → ℝ} {s ε : ℝ} (pos : ∀ᶠ n in l, ∀ t, 0 ≤ h t n ∧ 0 ≤ d t n)
    (min : ∀ᶠ n in l, ∀ t, ∀ u ≥ 0, h u n + u * d u n ≤ h t n + u * d t n)
    (lim : ∀ t ≥ 0, Tendsto (fun n => h t n + t * d t n) l (𝓝 (f t))) (deg : Tendsto f atTop (𝓝 s)) (e : 0 < ε) :
    ∀ᶠ t in atTop, ∀ᶠ n in l, t * d t n ≤ ε ∧ |h t n - s| ≤ ε := by
  obtain ⟨u, u0, lo⟩ := ((eventually_ge_atTop 0).and (deg.eventually_const_lt (show s - ε / 3 < s by linarith))).exists
  filter_upwards [eventually_gt_atTop 0, deg.eventually_lt_const (show s < s + ε / 3 by linarith),
    eventually_ge_atTop (u * (s + ε / 3) / (ε / 3))] with t t0 hi big
  filter_upwards [pos, min, (lim u u0).eventually_const_lt lo, (lim t t0.le).eventually_lt_const hi] with n pos min lo hi
  rw [div_le_iff₀ (by positivity)] at big
  have a : u * d t n ≤ ε / 3 := le_of_mul_le_mul_left (by nlinarith [(pos t).1]) t0
  have b := min t u u0
  have c := mul_nonneg t0.le (pos t).2
  exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {N A N' A' : ∀ n, (Ω n).Sub Unit} {i : ι} {t ε : ℝ}

variable (𝓕) in
def moved (i : ι) (t : ℝ) (N A : ∀ n, (Ω n).Sub Unit) (n : I) : ((𝓕.term n).height i).L.Sub Unit :=
  move (t * 𝓕.unit n) (((𝓕.term n).height i).emb (N n) ⊓ ((𝓕.term n).height i).emb (A n))

theorem moved_move {Ω : Lin} [Tensor Ω] {k F : SubField Ω} (h : Height k F) {N A : Ω.Sub Unit} {η : ℝ} (x : (sys N A).Over k F) (l : 0 < t)
    (d : dist (move t (h.emb N ⊓ h.emb A)) (h.emb N ⊓ h.emb A) ≤ η * exc N A) : h.Moved N A (move t (h.emb N ⊓ h.emb A)) t η :=
  have ⟨n, a, p⟩ := Sys.over_sys.1 x
  ⟨n, a, p, ⟨bdl_move_slope .., (h.neutral n).1, move_le l (h.neutral n) inf_le_left⟩, d, slopesGe_move l.le _⟩

theorem lemma_15_1' (x : 𝓕.Over fun n => sys (N n) (A n)) {s : ℝ} (deg : Tendsto (𝓕.tilt (fun n => sys (N n) (A n)) i) atTop (𝓝 s)) (e : 0 < ε) :
    ∀ᶠ t in atTop, ∀ᶠ n in 𝓕.𝒰, ((𝓕.term n).height i).Moved (N n) (A n) (moved 𝓕 i t N A n) (t * 𝓕.unit n) (ε / t) ∧
      SlopesLe 0 (moved 𝓕 i t N A n) (((𝓕.term n).height i).emb (N n)) (t * 𝓕.unit n) ∧
      |ht (moved 𝓕 i t N A n) - s * (𝓕.unit n * exc (N n) (A n))| ≤ ε * (𝓕.unit n * exc (N n) (A n)) := by
  have o := Eventually.mono x fun n h => Sys.over_sys.1 h
  have k := eventually_short (l := (𝓕.𝒰 : Filter I)) (h := fun t n => ht (moved 𝓕 i t N A n) / (𝓕.unit n * exc (N n) (A n)))
    (d := fun t n => dist (moved 𝓕 i t N A n) (((𝓕.term n).height i).emb (N n) ⊓ ((𝓕.term n).height i).emb (A n)) / exc (N n) (A n))
    (o.mono fun n h t => ⟨div_nonneg (ht_nonneg (bdl_move_slope ..)) (mul_pos (𝓕.unit_pos n) h.2.2).le, div_nonneg dist_nonneg h.2.2.le⟩)
    (o.mono fun n ⟨_, _, p⟩ t u l => by
      have u0 := 𝓕.unit_pos n
      have := (move_eq (𝓕.mul_unit_nonneg_for_price l n) (((𝓕.term n).height i).emb (N n) ⊓ ((𝓕.term n).height i).emb (A n))).trans_le
        (tiltHt_le (B := moved 𝓕 i t N A n) (𝓕.mul_unit_nonneg_for_price l n) (bdl_move_slope ..) _)
      field_simp
      unfold moved at this ⊢
      linarith)
    (fun t l => (x.tendsto_tilt i l).congr' (o.mono fun n ⟨c, a, p⟩ => by
      have u0 := 𝓕.unit_pos n
      simp only [Height.tilt_sys _ ((𝓕.term n).le c) a, ← move_eq (𝓕.mul_unit_nonneg_for_price l n), moved]
      field_simp)) deg e
  filter_upwards [k, eventually_gt_atTop 0] with t k t0
  filter_upwards [k, x, o] with n ⟨d, h⟩ x ⟨_, _, p⟩
  have u0 := 𝓕.unit_pos n
  refine ⟨moved_move _ x (by positivity) ?_, slopesLe_move (𝓕.mul_unit_nonneg_for_price t0.le n) _ _, ?_⟩
  · rwa [← le_div_iff₀' t0, div_le_iff₀ p] at d
  · rwa [div_sub' (by positivity), abs_div, abs_of_pos (mul_pos u0 p), div_le_iff₀ (by positivity), mul_comm _ s] at h

theorem lemma_15_1 (x : 𝓕.Rational fun n => sys (N n) (A n)) (i : ι) (e : 0 < ε) :
    ∀ᶠ t in atTop, ∀ᶠ n in 𝓕.𝒰, ((𝓕.term n).height i).Moved (N n) (A n) (moved 𝓕 i t N A n) (t * 𝓕.unit n) (ε / t) ∧
      SlopesLe 0 (moved 𝓕 i t N A n) (((𝓕.term n).height i).emb (N n)) (t * 𝓕.unit n) ∧
      |ht (moved 𝓕 i t N A n) - 𝓕.deg (fun n => sys (N n) (A n)) i * (𝓕.unit n * exc (N n) (A n))| ≤ ε * (𝓕.unit n * exc (N n) (A n)) :=
  lemma_15_1' x.1 (x.tendsto_deg i) e

theorem moved_mono {n : I} (l : 0 ≤ t) (c : 𝓕.field n (N n)) (a : 𝓕.field n (A n)) (c' : 𝓕.field n (N' n)) (a' : 𝓕.field n (A' n))
    (h : N n ⊓ A n ≤ N' n ⊓ A' n) : moved 𝓕 i t N A n ≤ moved 𝓕 i t N' A' n := by
  refine move_mono (𝓕.mul_unit_nonneg_for_price l n) ?_
  rw [← PHom.map_inf _ c a, ← PHom.map_inf _ c' a']
  exact PHom.mono _ (Class.inf _ c a) (Class.inf _ c' a') h

end
end Maass.Varieties.Printed.Counting
