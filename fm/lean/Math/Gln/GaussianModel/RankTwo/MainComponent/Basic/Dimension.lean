import Gln.GaussianModel.RankTwo.MainComponent.Basic.Length

noncomputable section
namespace RankTwoForms.Component.Surface
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {κ : I → ℝ} {N : Fam K P I}
  {Y Z J J' : I → K.Mod Unit} {m m' : Level} {a b c k k' s ε Λ : ℝ} {S : I → Set Site}

variable (𝓢 𝒰 κ N) in
structure Sized : Prop extends 𝓢.Scaled N.familySample κ where
  unbounded : Unbounded (𝒰 : Filter I)
  finite : ∀ s > (0 : ℝ), ∃ J c, 𝓢.Has 𝒰 N J s s ∧ 𝓢.LengthLe 𝒰 κ N N.lat J c

variable (𝓢 𝒰 κ N J m k) in
structure IsLargest : Prop extends 𝓢.Has 𝒰 N J m k where
  within (i) : N.lat i ≲ J i
  ge {Y : I → K.Mod Unit} : 𝓢.Has 𝒰 N Y m k → 𝓢.LengthLe 𝒰 κ N Y J 0

theorem exists_bound (m : Level) (k : ℝ) : ∃ s > (0 : ℝ), m ≤ s ∧ k ≤ s := by
  obtain ⟨C, h⟩ := m.exists_forall_le
  exact ⟨max 1 (max C k), by positivity, fun Λ => by simp [h], by simp⟩

theorem IsLargest.inf (h : 𝓢.IsLargest 𝒰 κ N J m k) (e : 𝓢.Even N.familySample) (h' : 𝓢.IsLargest 𝒰 κ N J' m' k') : 𝓢.IsLargest 𝒰 κ N (J ⊓ J') (m ⊔ m') (max k k') :=
  ⟨h.toHas.inf e h'.toHas, fun i => (h.within i).inf (h'.within i), fun y => by
    simpa using (h.ge (y.mono e le_rfl le_sup_left le_sup_left)).inf (h'.ge (y.mono e le_rfl le_sup_right le_sup_right))⟩

namespace Sized
variable (e : 𝓢.Sized 𝒰 κ N)
include e

theorem exists_length (l : Y ≤ N.lat) (m k) : ∃ c J, 𝓢.Has 𝒰 N J m k ∧ 𝓢.LengthLe 𝒰 κ N Y J c := by
  obtain ⟨s, p, a, b⟩ := exists_bound m k
  obtain ⟨J, c, h, n⟩ := e.finite s p
  exact ⟨c, J, h.mono e.toEven le_rfl a b, n.mono l le_rfl⟩

theorem le_dim (l : Y ≤ N.lat) (h : ∀ J x, 𝓢.Has 𝒰 N J m k → 𝓢.LengthLe 𝒰 κ N Y J x → c ≤ x) : c ≤ 𝓢.dim 𝒰 κ N Y m k :=
  le_csInf (e.exists_length l m k) fun x ⟨J, a, b⟩ => h J x a b

theorem hullLe (l : Y ≤ N.lat) (m k) : 𝓢.HullLe 𝒰 κ N Y m k (𝓢.dim 𝒰 κ N Y m k) := .of_forall_pos fun ε p => by
  obtain ⟨c, ⟨J, h, n⟩, o⟩ := Real.lt_sInf_add_pos (e.exists_length l m k) p
  exact e.hullLe_of_has l h (n.weaken e.toScaled o.le)

theorem exists_dim (l : Y ≤ N.lat) (m k) : ∃ J ≤ Y, 𝓢.Has 𝒰 N J m k ∧ 𝓢.LengthLe 𝒰 κ N Y J (𝓢.dim 𝒰 κ N Y m k) ∧ (∀ i, Y i ≲ J i) ∧
    (∀ i, ∀ M ≤ Y i, 𝓢.both.lenShare (𝓢.cond N m k i) M = 0 → M ≤ J i) ∧
    ∀ i S, Lies S (Y i) → On S (N.source i) → (∀ z, On S (N.kernel i z)) → Lies S (J i) := have := e.unbounded; e.exists_has l (e.hullLe l m k)

def largest (m : Level) (k : ℝ) : I → K.Mod Unit := (e.exists_dim le_rfl m k).choose

theorem has_largest (m k) : 𝓢.Has 𝒰 N (e.largest m k) m k := (e.exists_dim le_rfl m k).choose_spec.2.1

theorem largest_le (m k) : e.largest m k ≤ N.lat := (e.has_largest m k).le

theorem within_largest (m k i) : N.lat i ≲ e.largest m k i := (e.exists_dim le_rfl m k).choose_spec.2.2.2.1 i

theorem lies_largest (o : N.IsSupportedOn S) (m k i) : Lies (S i) (e.largest m k i) :=
  (e.exists_dim le_rfl m k).choose_spec.2.2.2.2.2 i _ (lies_lat.2 (o.source i)) (o.source i) (o.kernel i)

theorem twist_le_largest (p : 0 ≤ s) (a : m ≤ s) (b : k ≤ s) (i) : twist s (N.lat i) ≤ e.largest m k i :=
  (e.exists_dim le_rfl m k).choose_spec.2.2.2.2.1 i _ (twist_le _ p) <| Weight.lenShare_eq_zero _ fun z => twist_le_vanish (z.rec (fun _ => a _) fun _ => b)

theorem isLargest (m k) : 𝓢.IsLargest 𝒰 κ N (e.largest m k) m k := by
  refine ⟨e.has_largest m k, e.within_largest m k, fun {Y} y => ?_⟩
  have n : 𝓢.LengthLe 𝒰 κ N N.lat (e.largest m k) _ := (e.exists_dim le_rfl m k).choose_spec.2.2.1
  have w := e.within_largest m k
  have h := y.sup e.toEven (e.has_largest m k)
  obtain ⟨x, a, t⟩ := n.exists_tendsto e.toScaled
  obtain ⟨x', -, t'⟩ := (n.mono le_rfl (le_sup_right (a := Y))).exists_tendsto e.toScaled
  have := e.dim_le h (.of_tendsto e.toScaled (fun i => (w i).trans_le le_sup_right) t')
  refine .weaken e.toScaled (.of_tendsto e.toScaled (fun i => (y.le i).trans_within (w i)) ((t.sub t').congr fun i => ?_)) (by linarith [a.2])
  rw [← len_add le_sup_right (h.le i) (w i), Pi.sup_apply, len_sup, ← sub_div, add_sub_cancel_left]

theorem tendsto_of_isLargest (h : 𝓢.IsLargest 𝒰 κ N J m k) (l : Y ≤ N.lat) :
    Tendsto (fun i => len (Y i) (J i) / (κ i * 𝓢.w (N.familySample i).rank)) 𝒰 (𝓝 (𝓢.dim 𝒰 κ N Y m k)) := by
  obtain ⟨J', -, j, n, -⟩ := e.exists_dim l m k
  obtain ⟨x, a, t⟩ := (n.trans (h.ge j)).exists_tendsto e.toScaled
  rwa [(e.dim_le h.toHas (.of_tendsto e.toScaled (fun i => (l i).trans_within (h.within i)) t)).antisymm (by simpa using a.2)]

theorem tendsto_dim (l : Y ≤ N.lat) (m k) : Tendsto (fun i => len (Y i) (e.largest m k i) / (κ i * 𝓢.w (N.familySample i).rank)) 𝒰 (𝓝 (𝓢.dim 𝒰 κ N Y m k)) :=
  e.tendsto_of_isLargest (e.isLargest m k) l

theorem lengthLe_of_isLargest (h : 𝓢.IsLargest 𝒰 κ N J m k) (l : Y ≤ N.lat) : 𝓢.LengthLe 𝒰 κ N Y J (𝓢.dim 𝒰 κ N Y m k) :=
  .of_tendsto e.toScaled (fun i => (l i).trans_within (h.within i)) (e.tendsto_of_isLargest h l)

theorem lengthLe_dim (l : Y ≤ N.lat) (m k) : 𝓢.LengthLe 𝒰 κ N Y (e.largest m k) (𝓢.dim 𝒰 κ N Y m k) := e.lengthLe_of_isLargest (e.isLargest m k) l

theorem dim_le_add_length (l : Z ≤ N.lat) (h : 𝓢.LengthLe 𝒰 κ N Y Z c) (m k) : 𝓢.dim 𝒰 κ N Y m k ≤ c + 𝓢.dim 𝒰 κ N Z m k :=
  e.dim_le (e.has_largest m k) (h.trans (e.lengthLe_dim l m k))

theorem dim_mono (j : Y ≤ Z) (l : Z ≤ N.lat) (a : m ≤ m') (b : k ≤ k') : 𝓢.dim 𝒰 κ N Y m k ≤ 𝓢.dim 𝒰 κ N Z m' k' :=
  e.dim_le ((e.has_largest m' k').mono e.toEven le_rfl a b) ((e.lengthLe_dim l m' k').mono j le_rfl)

theorem dim_submodular (l : Y ≤ N.lat) (l' : Z ≤ N.lat) (m k) :
    𝓢.dim 𝒰 κ N (Y ⊔ Z) m k + 𝓢.dim 𝒰 κ N (Y ⊓ Z) m k ≤ 𝓢.dim 𝒰 κ N Y m k + 𝓢.dim 𝒰 κ N Z m k :=
  le_of_tendsto_of_tendsto' ((e.tendsto_dim (sup_le l l') m k).add (e.tendsto_dim (inf_le_left.trans l) m k))
    ((e.tendsto_dim l m k).add (e.tendsto_dim l' m k)) fun i => by
      simp only [← add_div]
      exact div_le_div_of_nonneg_right (len_submodular_left _ _ _ ((sup_le (l i) (l' i)).trans_within (e.within_largest m k i))) (e.pos i).le

theorem dim_sup_le (l : Y ≤ N.lat) (l' : Z ≤ N.lat) (m k) : 𝓢.dim 𝒰 κ N (Y ⊔ Z) m k ≤ 𝓢.dim 𝒰 κ N Y m k + 𝓢.dim 𝒰 κ N Z m k :=
  (le_add_of_nonneg_right (e.dim_nonneg ..)).trans (e.dim_submodular l l' m k)

theorem dim_sup_has (l : Y ≤ N.lat) (h : 𝓢.Has 𝒰 N J m k) : 𝓢.dim 𝒰 κ N (Y ⊔ J) m k = 𝓢.dim 𝒰 κ N Y m k :=
  le_antisymm (by simpa [e.dim_eq_zero h] using e.dim_sup_le l h.le m k) (e.dim_mono le_sup_left (sup_le l h.le) le_rfl le_rfl)

theorem dim_max (h : 𝓢.IsLargest 𝒰 κ N J m k) (l : Y ≤ N.lat) (m' k') :
    𝓢.dim 𝒰 κ N Y (m ⊔ m') (max k k') = 𝓢.dim 𝒰 κ N Y m k + 𝓢.dim 𝒰 κ N (Y ⊓ J) m' k' :=
  have j := h.inf e.toEven (e.isLargest m' k')
  tendsto_nhds_unique (e.tendsto_of_isLargest j l) <| ((e.tendsto_of_isLargest h l).add (e.tendsto_dim (inf_le_left.trans l) m' k')).congr fun i => by
    simp only [Pi.inf_apply, len_inf_eq _ _ _ ((l i).trans_within (j.within i)), add_div]

theorem dim_add (h : 𝓢.IsLargest 𝒰 κ N J m k) (l : Y ≤ N.lat) (a : m ≤ m') (b : k ≤ k') :
    𝓢.dim 𝒰 κ N Y m' k' = 𝓢.dim 𝒰 κ N Y m k + 𝓢.dim 𝒰 κ N (Y ⊓ J) m' k' := by rw [← e.dim_max h l, sup_of_le_right a, max_eq_right b]

theorem dim_largest (a : m ≤ m') (b : k ≤ k') : 𝓢.dim 𝒰 κ N (e.largest m k) m' k' = 𝓢.dim 𝒰 κ N N.lat m' k' - 𝓢.dim 𝒰 κ N N.lat m k := by
  rw [e.dim_add (e.isLargest m k) le_rfl a b, inf_of_le_right (e.largest_le m k), add_sub_cancel_left]

theorem dim_of_has (h : 𝓢.Has 𝒰 N Y m k) (m' k') : 𝓢.dim 𝒰 κ N Y (m' ⊔ m) (max k' k) = 𝓢.dim 𝒰 κ N Y m' k' := by
  rw [e.dim_max (e.isLargest m' k') h.le, e.dim_eq_zero (h.of_le e.toEven inf_le_left), add_zero]

theorem dim_submodular_right (l : Y ≤ N.lat) (m m' k k') :
    𝓢.dim 𝒰 κ N Y (m ⊔ m') (max k k') + 𝓢.dim 𝒰 κ N Y (m ⊓ m') (min k k') ≤ 𝓢.dim 𝒰 κ N Y m k + 𝓢.dim 𝒰 κ N Y m' k' := by
  have h := e.isLargest (m ⊓ m') (min k k')
  have j := (e.isLargest m k).inf e.toEven h
  rw [sup_inf_self, sup_inf_self] at j
  rw [e.dim_max j l, e.dim_add h l inf_le_right inf_le_right]
  linarith [e.dim_mono (inf_le_inf_left Y (inf_le_right (a := e.largest m k) (b := e.largest (m ⊓ m') (min k k')))) (inf_le_left.trans l) (le_refl m') (le_refl k')]

theorem lenHull_le (l : Y ≤ N.lat) (m : Level) (q : 0 < Λ) (p : 0 < ε) : ∀ᶠ i in 𝒰,
    𝓢.w.lenHull (Λ * κ i) (Y i) (vanish (N.lat i) (N.kernel i) fun z => m (𝓢.plane z)) ≤ (𝓢.dim 𝒰 κ N Y m 0 + ε) * (κ i * 𝓢.w (N.familySample i).rank) := by
  simpa only [lenHull_cond_points (l _)] using e.hullLe l m 0 Λ q ε p

theorem gaussHull_le (l : Y ≤ N.lat) (k : ℝ) (q : 0 < Λ) (p : 0 < ε) : ∀ᶠ i in 𝒰,
    𝓢.g.lenHull (Λ * κ i) (Y i) (vanish (N.lat i) (N.kernel i) fun _ => k) ≤ (𝓢.dim 𝒰 κ N Y 0 k + ε) * (κ i * 𝓢.w (N.familySample i).rank) := by
  simpa only [lenHull_cond_gauss (l _)] using e.hullLe l 0 k Λ q ε p

theorem le_bothHull (l : Y ≤ N.lat) (h : c < 𝓢.dim 𝒰 κ N Y m k) :
    ∀ᶠ Λ in atTop, ∀ᶠ i in 𝒰, c * (κ i * 𝓢.w (N.familySample i).rank) ≤ 𝓢.both.lenHull (Λ * κ i) (Y i) (𝓢.cond N m k i) := by
  have := e.unbounded
  have := mt (e.dim_le_of_hullLe l) h.not_ge
  simp only [HullLe, not_forall, ← Ultrafilter.eventually_not, not_le] at this
  obtain ⟨Λ, q, ε, p, h⟩ := this
  refine (eventually_ge_atTop Λ).mono fun Λ' o => h.mono fun i h => ?_
  have := e.unit_pos i
  linarith [𝓢.both.lenHull_mono (mul_le_mul_of_nonneg_right o this.le) le_rfl (fun _ => le_rfl) (withinAll_cond (𝓢 := 𝓢) (m := m) (k := k) (l i)), mul_pos p (e.pos i)]

theorem le_lenHull (l : Y ≤ N.lat) (h : c < 𝓢.dim 𝒰 κ N Y m 0) : ∀ᶠ Λ in atTop, ∀ᶠ i in 𝒰,
    c * (κ i * 𝓢.w (N.familySample i).rank) ≤ 𝓢.w.lenHull (Λ * κ i) (Y i) (vanish (N.lat i) (N.kernel i) fun z => m (𝓢.plane z)) := by
  simpa only [lenHull_cond_points (l _)] using e.le_bothHull l h

theorem le_gaussHull (l : Y ≤ N.lat) (h : c < 𝓢.dim 𝒰 κ N Y 0 k) : ∀ᶠ Λ in atTop, ∀ᶠ i in 𝒰,
    c * (κ i * 𝓢.w (N.familySample i).rank) ≤ 𝓢.g.lenHull (Λ * κ i) (Y i) (vanish (N.lat i) (N.kernel i) fun _ => k) := by
  simpa only [lenHull_cond_gauss (l _)] using e.le_bothHull l h

end Sized
end RankTwoForms.Component.Surface
