import Gln.GaussianModel.RankTwo.MainComponent.Basic.Proportions
import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {X : I → Samp K P} {κ : I → ℝ} {N : Fam K P I}
  {Y Z J J' : I → K.Mod Unit} {m m' : Level} {a b c c' k k' s : ℝ} {i : I} {M : K.Mod Unit}

namespace Surface

variable (𝓢 X κ) in
structure Scaled : Prop extends 𝓢.Even X where
  unit_pos (i : I) : 0 < κ i

theorem Flat.scaled (h : 𝓢.Flat 𝒰 X κ a b) : 𝓢.Scaled X κ := ⟨h.toEven, h.unit_pos⟩

theorem Scaled.pos (e : 𝓢.Scaled X κ) (i) : 0 < κ i * 𝓢.w (X i).rank := mul_pos (e.unit_pos i) (e.rank_pos i)

namespace LengthLe

theorem of_len_le (h : 𝓢.LengthLe 𝒰 κ N Y J c) (l : ∀ i, Y i ≲ J i → Z i ≲ J' i ∧ len (Z i) (J' i) ≤ len (Y i) (J i)) : 𝓢.LengthLe 𝒰 κ N Z J' c :=
  fun ε p => (h ε p).mono fun i h => (l i h.1).imp_right h.2.trans'

theorem mono (h : 𝓢.LengthLe 𝒰 κ N Y J c) (l : Z ≤ Y) (j : J ≤ J') : 𝓢.LengthLe 𝒰 κ N Z J' c :=
  h.of_len_le fun i w => ⟨w.mono (l i) (j i), len_mono (l i) (j i)⟩

protected theorem trans (h : 𝓢.LengthLe 𝒰 κ N Y Z c) (h' : 𝓢.LengthLe 𝒰 κ N Z J c') : 𝓢.LengthLe 𝒰 κ N Y J (c + c') := fun ε p => by
  filter_upwards [h _ (half_pos p), h' _ (half_pos p)] with i x y using ⟨x.1.trans y.1, by linarith [len_triangle _ _ _ x.1 y.1, x.2, y.2]⟩

protected theorem sup (h : 𝓢.LengthLe 𝒰 κ N Y J c) (h' : 𝓢.LengthLe 𝒰 κ N Z J c') : 𝓢.LengthLe 𝒰 κ N (Y ⊔ Z) J (c + c') := fun ε p => by
  filter_upwards [h _ (half_pos p), h' _ (half_pos p)] with i x y using ⟨x.1.sup y.1, (len_sup_le _ _ _ (x.1.sup y.1)).trans (by linarith [x.2, y.2])⟩

protected theorem inf (h : 𝓢.LengthLe 𝒰 κ N Y J c) (h' : 𝓢.LengthLe 𝒰 κ N Y J' c') : 𝓢.LengthLe 𝒰 κ N Y (J ⊓ J') (c + c') := fun ε p => by
  filter_upwards [h _ (half_pos p), h' _ (half_pos p)] with i x y using ⟨x.1.inf y.1, (len_inf_le _ _ _ (x.1.inf y.1)).trans (by linarith [x.2, y.2])⟩

protected theorem twist (h : 𝓢.LengthLe 𝒰 κ N Y J c) (s) : 𝓢.LengthLe 𝒰 κ N (fun i => twist s (Y i)) (fun i => twist s (J i)) c :=
  h.of_len_le fun _ w => ⟨by simpa, (len_twist _ _ _ w).le⟩

variable (e : 𝓢.Scaled N.familySample κ)
include e

theorem weaken (h : 𝓢.LengthLe 𝒰 κ N Y J c) (l : c ≤ c') : 𝓢.LengthLe 𝒰 κ N Y J c' :=
  fun ε p => (h ε p).mono fun i h => ⟨h.1, h.2.trans (by have := e.pos i; gcongr)⟩

theorem of_tendsto (w : ∀ i, Y i ≲ J i) (h : Tendsto (fun i => len (Y i) (J i) / (κ i * 𝓢.w (N.familySample i).rank)) 𝒰 (𝓝 c)) : 𝓢.LengthLe 𝒰 κ N Y J c :=
  fun _ p => (h.eventually_le_const (lt_add_of_pos_right c p)).mono fun i h => ⟨w i, (div_le_iff₀ (e.pos i)).1 h⟩

theorem of_le (l : Y ≤ J) : 𝓢.LengthLe 𝒰 κ N Y J 0 := of_tendsto e (fun i => (l i).within) (by simp [len_of_le (l _)])

theorem exists_tendsto (h : 𝓢.LengthLe 𝒰 κ N Y J c) : ∃ x ∈ Set.Icc 0 c, Tendsto (fun i => len (Y i) (J i) / (κ i * 𝓢.w (N.familySample i).rank)) 𝒰 (𝓝 x) := by
  have n (i) := div_nonneg (len_nonneg (Y i) (J i)) (e.pos i).le
  have u (ε p) := (h ε p).mono fun i h => (div_le_iff₀ (e.pos i)).2 h.2
  have t := tendsto_ultrafilterLimitMean_of_le ((u 1 one_pos).mono fun i => (abs_of_nonneg (n i)).trans_le)
  exact ⟨_, ⟨ge_of_tendsto' t n, le_of_forall_pos_le_add fun ε p => le_of_tendsto t (u ε p)⟩, t⟩

theorem nonneg (h : 𝓢.LengthLe 𝒰 κ N Y J c) : 0 ≤ c := (h.exists_tendsto e).elim fun _ h => h.1.1.trans h.1.2

end LengthLe

section
variable (𝓢 𝒰 κ N Y m k)

def both : Weight (P ⊕ P) := 𝓢.w.map .inl + 𝓢.g.map .inr

def depth : P ⊕ P → ℝ := Sum.elim (fun z => m (𝓢.plane z)) fun _ => k

@[fun_prop] theorem bdd_depth : Bdd (𝓢.depth m k) := (m.bdd 𝓢.plane).elim fun C h => ⟨max C |k|, by simp [depth, h]⟩

abbrev cond (i : I) : P ⊕ P → K.Mod Unit := vanish (N.lat i) (fun z => N.kernel i (z.elim id id)) (𝓢.depth m k)

theorem lenShare_cond (i M) : 𝓢.both.lenShare (𝓢.cond N m k i) M =
    𝓢.w.lenShare (vanish (N.lat i) (N.kernel i) fun z => m (𝓢.plane z)) M + 𝓢.g.lenShare (vanish (N.lat i) (N.kernel i) fun _ => k) M := rfl

def HullLe (c : ℝ) : Prop := ∀ Λ > 0, ∀ ε > 0, ∀ᶠ i in 𝒰, 𝓢.both.lenHull (Λ * κ i) (Y i) (𝓢.cond N m k i) ≤ (c + ε) * (κ i * 𝓢.w (N.familySample i).rank)

end

theorem withinAll_cond (l : M ≤ N.lat i) : M ≲ᵤ 𝓢.cond N m k i := .vanish (bdd_depth ..) l.within

theorem lenHull_cond_points (l : M ≤ N.lat i) (Λ) :
    𝓢.both.lenHull Λ M (𝓢.cond N m 0 i) = 𝓢.w.lenHull Λ M (vanish (N.lat i) (N.kernel i) fun z => m (𝓢.plane z)) :=
  iInf_congr fun J => by rw [lenShare_cond, 𝓢.g.lenShare_vanish_of_nonpos (J.2.1.trans l) _ fun _ => le_rfl, add_zero]

theorem lenHull_cond_gauss (l : M ≤ N.lat i) (Λ) : 𝓢.both.lenHull Λ M (𝓢.cond N 0 k i) = 𝓢.g.lenHull Λ M (vanish (N.lat i) (N.kernel i) fun _ => k) :=
  iInf_congr fun J => by rw [lenShare_cond, 𝓢.w.lenShare_vanish_of_nonpos (J.2.1.trans l) _ fun _ => by simp, zero_add]

theorem HullLe.of_forall_pos (h : ∀ ε > 0, 𝓢.HullLe 𝒰 κ N Y m k (c + ε)) : 𝓢.HullLe 𝒰 κ N Y m k c :=
  fun Λ l ε p => by simpa [add_assoc] using h _ (half_pos p) Λ l _ (half_pos p)

namespace Scaled
variable (e : 𝓢.Scaled N.familySample κ)
include e

theorem dim_le (h : 𝓢.Has 𝒰 N J m k) (l : 𝓢.LengthLe 𝒰 κ N Y J c) : 𝓢.dim 𝒰 κ N Y m k ≤ c := csInf_le ⟨0, fun _ ⟨_, _, h⟩ => h.nonneg e⟩ ⟨J, h, l⟩

theorem dim_nonneg (Y m k) : 0 ≤ 𝓢.dim 𝒰 κ N Y m k := Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h.nonneg e

theorem dim_eq_zero (h : 𝓢.Has 𝒰 N Y m k) : 𝓢.dim 𝒰 κ N Y m k = 0 := (e.dim_le h (.of_le e le_rfl)).antisymm (e.dim_nonneg ..)

theorem hullLe_of_eventually (l : Y ≤ N.lat) (h : ∀ ε > 0, ∀ᶠ i in 𝒰, ∃ J ≤ N.lat i, Y i ≲ J ∧ 𝓢.both.lenShare (𝓢.cond N m k i) J ≤ ε * 𝓢.w (N.familySample i).rank ∧
    len (Y i) J ≤ (c + ε) * (κ i * 𝓢.w (N.familySample i).rank)) : 𝓢.HullLe 𝒰 κ N Y m k c := fun Λ q ε p => by
  filter_upwards [h (ε / (1 + Λ)) (by positivity)] with i ⟨J, j, w, s, n⟩
  have := e.unit_pos i
  grw [𝓢.both.lenHull_le_inf _ _ _ J w (withinAll_cond (l i)), 𝓢.both.lenShare_le_lenShare _ inf_le_right (withinAll_cond j), s, n]
  apply le_of_eq; field_simp; ring

theorem hullLe_of_small (l : Y ≤ N.lat)
    (h : ∀ ε > 0, ∃ J ≤ N.lat, 𝓢.share 𝒰 N J m ≤ ε ∧ 𝓢.gaussShare 𝒰 N J k ≤ ε ∧ 𝓢.LengthLe 𝒰 κ N Y J (c + ε)) : 𝓢.HullLe 𝒰 κ N Y m k c := by
  refine e.hullLe_of_eventually l fun ε p => ?_
  have q : 0 < ε / 4 := by positivity
  obtain ⟨J, j, s, g, n⟩ := h _ q
  filter_upwards [(e.share_le_iff j).1 s _ q, (e.gaussShare_le_iff j).1 g _ q, n (3 * ε / 4) (by positivity)] with i s g n
  exact ⟨J i, j i, n.1, by rw [lenShare_cond]; linarith, by linarith [n.2]⟩

theorem hullLe_of_has (l : Y ≤ N.lat) (h : 𝓢.Has 𝒰 N J m k) (n : 𝓢.LengthLe 𝒰 κ N Y J c) : 𝓢.HullLe 𝒰 κ N Y m k c :=
  e.hullLe_of_small l fun _ p => ⟨J, h.le, h.points.trans_le p.le, h.gauss.trans_le p.le, n.weaken e (by linarith)⟩

variable [Unbounded (𝒰 : Filter I)]

theorem exists_has (l : Y ≤ N.lat) (h : 𝓢.HullLe 𝒰 κ N Y m k c) : ∃ J ≤ Y, 𝓢.Has 𝒰 N J m k ∧ 𝓢.LengthLe 𝒰 κ N Y J c ∧ (∀ i, Y i ≲ J i) ∧
    (∀ i, ∀ M ≤ Y i, 𝓢.both.lenShare (𝓢.cond N m k i) M = 0 → M ≤ J i) ∧
    ∀ i S, Lies S (Y i) → On S (N.source i) → (∀ z, On S (N.kernel i z)) → Lies S (J i) := by
  obtain ⟨δ, p, t, h⟩ := exists_slow_pos fun δ p => h δ⁻¹ (inv_pos.2 p) δ p
  have q (i) := mul_pos (inv_pos.2 (p i)) (e.unit_pos i)
  have u (i) := withinAll_cond (𝓢 := 𝓢) (m := m) (k := k) (l i)
  let J (i) := 𝓢.both.lenMinimiser ((δ i)⁻¹ * κ i) (Y i) (𝓢.cond N m k i)
  have n (i) : 𝓢.both.IsLenMinimiser _ _ _ (J i) := 𝓢.both.isLenMinimiser _ _ _ (u i) (q i).le
  have j : J ≤ N.lat := fun i => (n i).le.trans (l i)
  have z (ε) (o : 0 < ε) : ∀ᶠ i in 𝒰, 𝓢.both.lenShare (𝓢.cond N m k i) (J i) ≤ ε * 𝓢.w (N.familySample i).rank := by
    filter_upwards [h, (t.mul (t.const_add c)).eventually_le_const (u := ε) (by simpa)] with i h o
    have := p i; have := e.unit_pos i; have := e.rank_pos i
    grw [← o]
    refine le_of_mul_le_mul_left (((le_add_of_nonneg_left (len_nonneg ..)).trans ((n i).eq.trans_le h)).trans_eq (by field_simp)) (q i)
  refine ⟨J, fun i => (n i).le, ⟨j, (e.share_eq_zero_iff j).2 fun ε o => (z ε o).mono fun i => le_trans ?_,
    (e.gaussShare_eq_zero_iff j).2 fun ε o => (z ε o).mono fun i => le_trans ?_⟩, fun ε o => ?_, fun i => (n i).within,
    fun i M a b => (n i).le_of_lenShare a b (u i) (q i).le, fun i S y s a => ?_⟩
  · exact le_add_of_nonneg_right (𝓢.g.lenShare_nonneg _ _ (N.withinAll i (j i) fun _ => k))
  · exact le_add_of_nonneg_left (𝓢.w.lenShare_nonneg _ _ (N.withinAll i (j i) fun z => m (𝓢.plane z)))
  · filter_upwards [h, t.eventually_le_const o] with i h o
    have := e.pos i
    exact ⟨(n i).within, by grw [← o, ← h, ← (n i).eq]; exact le_add_of_nonneg_right (mul_nonneg (q i).le (Weight.lenShare_nonneg _ _ _ (withinAll_cond (j i))))⟩
  · obtain ⟨T, t, cT, y⟩ := Lies.exists_countable y
    obtain ⟨U, cU, s', a'⟩ := exists_common_sites (N.source i) (N.kernel i)
    exact Lies.mono (𝓢.both.lies_lenMinimiser (S := T ∪ U ∩ S) _ (cT.union (cU.mono Set.inter_subset_left)) (Lies.inl y)
      (fun z => Lies.inr (Lies.vanish (lies_lat.2 (On.inter s' s)) (On.inter (a' _) (a _)))) (u i) (q i).le) (Set.union_subset t Set.inter_subset_right)

theorem dim_le_of_hullLe (l : Y ≤ N.lat) (h : 𝓢.HullLe 𝒰 κ N Y m k c) : 𝓢.dim 𝒰 κ N Y m k ≤ c := (e.exists_has l h).elim fun _ h => e.dim_le h.2.1 h.2.2.1

theorem dim_le_of_small (l : Y ≤ N.lat)
    (h : ∀ ε > 0, ∃ J ≤ N.lat, 𝓢.share 𝒰 N J m ≤ ε ∧ 𝓢.gaussShare 𝒰 N J k ≤ ε ∧ 𝓢.LengthLe 𝒰 κ N Y J (c + ε)) : 𝓢.dim 𝒰 κ N Y m k ≤ c :=
  e.dim_le_of_hullLe l (e.hullLe_of_small l h)

theorem dim_le_of_eventually (l : Y ≤ N.lat) (h : ∀ ε > 0, ∀ᶠ i in 𝒰, ∃ J ≤ N.lat i, Y i ≲ J ∧
    𝓢.w.lenShare (vanish (N.lat i) (N.kernel i) fun z => m (𝓢.plane z)) J ≤ ε * 𝓢.w (N.familySample i).rank ∧
    𝓢.g.lenShare (vanish (N.lat i) (N.kernel i) fun _ => k) J ≤ ε * 𝓢.w (N.familySample i).rank ∧
    len (Y i) J ≤ (c + ε) * (κ i * 𝓢.w (N.familySample i).rank)) : 𝓢.dim 𝒰 κ N Y m k ≤ c :=
  e.dim_le_of_hullLe l <| e.hullLe_of_eventually l fun ε p => (h _ (half_pos p)).mono fun i ⟨J, j, w, s, g, n⟩ =>
    ⟨J, j, w, by rw [lenShare_cond]; linarith, by linarith [mul_pos p (e.pos i)]⟩

theorem dim_le_of_lenHull (l : Y ≤ N.lat) (h : ∀ Λ > 0, ∀ ε > 0, ∀ᶠ i in 𝒰,
    𝓢.w.lenHull (Λ * κ i) (Y i) (vanish (N.lat i) (N.kernel i) fun z => m (𝓢.plane z)) ≤ (c + ε) * (κ i * 𝓢.w (N.familySample i).rank)) : 𝓢.dim 𝒰 κ N Y m 0 ≤ c :=
  e.dim_le_of_hullLe l (by simpa only [HullLe, lenHull_cond_points (l _)])

theorem dim_le_of_gaussHull (l : Y ≤ N.lat) (h : ∀ Λ > 0, ∀ ε > 0, ∀ᶠ i in 𝒰,
    𝓢.g.lenHull (Λ * κ i) (Y i) (vanish (N.lat i) (N.kernel i) fun _ => k) ≤ (c + ε) * (κ i * 𝓢.w (N.familySample i).rank)) : 𝓢.dim 𝒰 κ N Y 0 k ≤ c :=
  e.dim_le_of_hullLe l (by simpa only [HullLe, lenHull_cond_gauss (l _)])

end Scaled
end Surface
end RankTwoForms.Component
