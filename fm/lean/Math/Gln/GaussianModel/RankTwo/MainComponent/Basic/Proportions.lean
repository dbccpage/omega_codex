import Gln.GaussianModel.RankTwo.MainComponent.Defs
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Exponent
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Basic
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology MeasureTheory

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {N : Fam K P I} {X : I → Samp K P}
  {Y Z J : I → K.Mod Unit} {v : Weight P} {f f' : P → ℝ} {m m' : Level} {κ : I → ℝ} {a b c k k' s : ℝ}

@[fun_prop] theorem Level.bdd {Q : Type*} (m : Level) (e : Q → Lattices.Lat) : Bdd fun z => m (e z) := m.exists_forall_norm_le.imp fun _ h _ => h _

theorem Level.integrable (m : Level) : Integrable m := m.integrable_of_isFiniteMeasure

theorem Level.integrable_comp (m : Level) (φ : ℝ → ℝ) : Integrable fun Λ => φ (m Λ) := Level.integrable (m.map φ)

theorem Level.integrable_comp₂ (m m' : Level) (φ : ℝ → ℝ → ℝ) : Integrable fun Λ => φ (m Λ) (m' Λ) := Level.integrable ((m.pair m').map φ.uncurry)

namespace Fam
variable (N) (i : I)

@[simp] theorem span_lat : span (N.lat i) = N.source i := ValuedField.span_lat _
theorem lat_le_ball : N.lat i ≤ ball 0 := ValuedField.lat_le_ball _
theorem lat_le_sub : N.lat i ≤ sub (N.source i) := ValuedField.lat_le_sub _

theorem rank_familySample (z) : (N.familySample i).rank z = exc (N.source i) (N.kernel i z) := Samp.rank_sampledSystem ..

theorem withinAll {Y : K.Mod Unit} (l : Y ≤ N.lat i) (f : P → ℝ) (d : Bdd f := by fun_prop) : Y ≲ᵤ vanish (N.lat i) (N.kernel i) f := .vanish d l.within

end Fam

namespace Surface

theorem IsFrame.flat (h : 𝓢.IsFrame 𝒰 X κ a b) : 𝓢.Flat 𝒰 X κ a b := h.elim fun _ h => h.1.flat h.2

theorem IsFrame.exists_fst (h : 𝓢.IsFrame 𝒰 X κ a b) (p : 0 < c) : ∃ V, 𝓢.Rect 𝒰 V c 0 ∧ 𝓢.IsFrame 𝒰 (X * V) κ (a + c) b :=
  h.elim fun q h => (h.1.block h.2 p).imp fun _ k => ⟨k.1, q, h.1, k.2⟩

theorem IsFrame.exists_snd (h : 𝓢.IsFrame 𝒰 X κ a b) (p : 0 < c) : ∃ V, 𝓢.Rect 𝒰 V 0 c ∧ 𝓢.IsFrame 𝒰 (X * V) κ a (b + c) :=
  h.elim fun q h => (h.1.mirror h.2 p).imp fun _ k => ⟨k.1, q, h.1, k.2⟩

variable (𝓢) in
@[simp] theorem mean_level (m : Level) : (𝓢.w fun z => m (𝓢.plane z)) = ∫ Λ, m Λ := 𝓢.law m.measurable (Level.bdd m id)

variable (𝓢) in
theorem mean_level_comp (m : Level) (φ : ℝ → ℝ) : (𝓢.w fun z => φ (m (𝓢.plane z))) = ∫ Λ, φ (m Λ) := 𝓢.mean_level (m.map φ)

variable (𝓢) in
theorem prob_plane {U : Set Lattices.Lat} (u : MeasurableSet U) : 𝓢.w.prob (𝓢.plane ⁻¹' U) = volume.real U :=
  (𝓢.law (φ := U.indicator fun _ => 1) (measurable_const.indicator u) ((Bdd.const 1).indicator U)).trans (integral_indicator_one u)

variable (𝓢 𝒰 v N Y f) in
def shareOn : ℝ := limUnder (𝒰 : Filter I) fun i => v.lenShare (vanish (N.lat i) (N.kernel i) f) (Y i) / 𝓢.w (N.familySample i).rank

theorem share_eq : 𝓢.share 𝒰 N Y m = 𝓢.shareOn 𝒰 N Y 𝓢.w fun z => m (𝓢.plane z) := rfl
theorem gaussShare_eq : 𝓢.gaussShare 𝒰 N Y k = 𝓢.shareOn 𝒰 N Y 𝓢.g fun _ => k := rfl

theorem shareOn_congr (h : ∀ᶠ i in 𝒰, Y i = Z i) : 𝓢.shareOn 𝒰 N Y v f = 𝓢.shareOn 𝒰 N Z v f :=
  congrArg Filter.lim (map_congr (h.mono fun _ h => by simp only [h]))

theorem shareOn_of_le_twist (l : ∀ i, Y i ≤ twist s (N.lat i)) (h : ∀ z, f z ≤ s) : 𝓢.shareOn 𝒰 N Y v f = 0 := by
  simp only [shareOn, fun i => v.lenShare_eq_zero fun z => (l i).trans (twist_le_vanish (A := N.kernel i) (h z)), zero_div]
  exact tendsto_const_nhds.limUnder_eq

theorem shareOn_twist (l : ∀ i, Y i ≲ N.lat i) (s : ℝ) : 𝓢.shareOn 𝒰 N (fun i => twist s (Y i)) v f = 𝓢.shareOn 𝒰 N Y v fun z => f z - s := by
  simp only [shareOn, fun i => v.lenShare_vanish_twist _ (N.kernel i) f s _ (l i)]

theorem shareOn_max (l : Y ≤ N.lat) : (𝓢.shareOn 𝒰 N Y v fun z => max (f z) 0) = 𝓢.shareOn 𝒰 N Y v f := by
  simp only [shareOn, fun i => v.lenShare_vanish_max (l i) (N.kernel i) f]

theorem shareOn_sup_twist (h : ∀ z, f z ≤ s) : 𝓢.shareOn 𝒰 N (fun i => Y i ⊔ twist s (N.lat i)) v f = 𝓢.shareOn 𝒰 N Y v f := by
  simp only [shareOn, fun i => v.lenShare_sup_of_le (fun z => twist_le_vanish (M := N.lat i) (A := N.kernel i) (h z)) (Y i)]

theorem share_of_nonpos (l : Y ≤ N.lat) (h : m ≤ 0) : 𝓢.share 𝒰 N Y m = 0 := shareOn_of_le_twist (s := 0) (fun i => by simpa [twist_zero] using l i) fun _ => h _
theorem gaussShare_of_nonpos (l : Y ≤ N.lat) (h : k ≤ 0) : 𝓢.gaussShare 𝒰 N Y k = 0 := shareOn_of_le_twist (s := 0) (fun i => by simpa [twist_zero] using l i) fun _ => h

theorem share_twist (l : Y ≤ N.lat) (s : ℝ) : 𝓢.share 𝒰 N (fun i => twist s (Y i)) m = 𝓢.share 𝒰 N Y (m - s) := shareOn_twist (fun i => (l i).within) s
theorem gaussShare_twist (l : Y ≤ N.lat) (s : ℝ) : 𝓢.gaussShare 𝒰 N (fun i => twist s (Y i)) k = 𝓢.gaussShare 𝒰 N Y (k - s) :=
  shareOn_twist (fun i => (l i).within) s

theorem share_sup_zero (l : Y ≤ N.lat) : 𝓢.share 𝒰 N Y (m ⊔ 0) = 𝓢.share 𝒰 N Y m := shareOn_max l
theorem gaussShare_max_zero (l : Y ≤ N.lat) : 𝓢.gaussShare 𝒰 N Y (max k 0) = 𝓢.gaussShare 𝒰 N Y k := shareOn_max l

theorem has_zero (l : Y ≤ N.lat) : 𝓢.Has 𝒰 N Y 0 0 := ⟨l, share_of_nonpos l le_rfl, gaussShare_of_nonpos l le_rfl⟩

theorem has_twist_lat (p : 0 ≤ s) (h : ∀ Λ, m Λ ≤ s) (g : k ≤ s) : 𝓢.Has 𝒰 N (fun i => twist s (N.lat i)) m k :=
  ⟨fun _ => twist_le _ p, shareOn_of_le_twist (fun _ => le_rfl) fun _ => h _, shareOn_of_le_twist (fun _ => le_rfl) fun _ => g⟩

theorem Has.of_share (l : Y ≤ N.lat) (h : 𝓢.share 𝒰 N Y m = 0) : 𝓢.Has 𝒰 N Y m 0 := ⟨l, h, (has_zero l).gauss⟩
theorem Has.of_gaussShare (l : Y ≤ N.lat) (h : 𝓢.gaussShare 𝒰 N Y k = 0) : 𝓢.Has 𝒰 N Y 0 k := ⟨l, (has_zero l).points, h⟩
theorem Has.fst (h : 𝓢.Has 𝒰 N Y m k) : 𝓢.Has 𝒰 N Y m 0 := .of_share h.le h.points
theorem Has.snd (h : 𝓢.Has 𝒰 N Y m k) : 𝓢.Has 𝒰 N Y 0 k := .of_gaussShare h.le h.gauss

theorem Has.twist_of_le (h : 𝓢.Has 𝒰 N Y m k) (l : ∀ i, twist s (Y i) ≤ N.lat i) : 𝓢.Has 𝒰 N (fun i => twist s (Y i)) (m + s) (k + s) :=
  ⟨l, by rw [share_twist h.le, add_sub_cancel_right, h.points], by rw [gaussShare_twist h.le, add_sub_cancel_right, h.gauss]⟩

protected theorem Has.twist (h : 𝓢.Has 𝒰 N Y m k) (p : 0 ≤ s) : 𝓢.Has 𝒰 N (fun i => twist s (Y i)) (m + s) (k + s) :=
  h.twist_of_le fun i => (twist_le _ p).trans (h.le i)

namespace Even

protected theorem mul {V : I → Samp K P} (e : 𝓢.Even X) (e' : 𝓢.Even V) : 𝓢.Even (X * V) :=
  ⟨fun i z => by simp [Samp.rank_mul', e.rank_eq i, e'.rank_eq i], fun i => by
    simpa [Samp.rank_mul', e.rank_eq i, e'.rank_eq i] using mul_pos (e.rank_pos i) (e'.rank_pos i)⟩

theorem mean_rank_mul (e : 𝓢.Even X) (V : Samp K P) (i) : 𝓢.w (X i * V).rank = 𝓢.w (X i).rank * 𝓢.w V.rank := by
  simp [Samp.rank_mul', e.rank_eq i]

variable (e : 𝓢.Even N.familySample)
include e

theorem excess_kernel_eq_weight_rank (i z) : exc (N.source i) (N.kernel i z) = 𝓢.w (N.familySample i).rank := by rw [← e.rank_eq i z, Fam.rank_familySample]

theorem rankModulo_span_kernel_le {i} {Y : K.Mod Unit} (l : Y ≤ N.lat i) (z) : exc (span Y) (N.kernel i z) ≤ 𝓢.w (N.familySample i).rank := by
  rw [← e.excess_kernel_eq_weight_rank i z, ← N.span_lat]; gcongr

theorem lenShare_lat (v : Weight P) (i) (f : P → ℝ) : v.lenShare (vanish (N.lat i) (N.kernel i) f) (N.lat i) = (v fun z => max (f z) 0) * 𝓢.w (N.familySample i).rank := by
  rw [← v.lenShare_vanish_max le_rfl, v.lenShare_vanish_self _ _ (fun _ => le_max_right ..) (N.lat_le_ball i).within]; simp [e.excess_kernel_eq_weight_rank]

theorem tendsto_shareOn (l : Y ≤ N.lat) (v : Weight P) (f : P → ℝ) (d : Bdd f := by fun_prop) :
    Tendsto (fun i => v.lenShare (vanish (N.lat i) (N.kernel i) f) (Y i) / 𝓢.w (N.familySample i).rank) 𝒰 (𝓝 (𝓢.shareOn 𝒰 N Y v f)) := by
  refine tendsto_nhds_limUnder ⟨_, tendsto_ultrafilterLimitMean_of_le (C := v fun z => max (f z) 0) (.of_forall fun i => ?_)⟩
  rw [abs_of_nonneg (div_nonneg (v.lenShare_nonneg _ _ (N.withinAll i (l i) f)) (e.rank_pos i).le), div_le_iff₀ (e.rank_pos i), ← e.lenShare_lat]
  exact v.lenShare_le_lenShare _ (l i) (N.withinAll i le_rfl f)

theorem shareOn_le_iff (l : Y ≤ N.lat) (d : Bdd f := by fun_prop) : 𝓢.shareOn 𝒰 N Y v f ≤ c ↔
    ∀ ε > 0, ∀ᶠ i in 𝒰, v.lenShare (vanish (N.lat i) (N.kernel i) f) (Y i) ≤ (c + ε) * 𝓢.w (N.familySample i).rank := by
  simp only [← div_le_iff₀ (e.rank_pos _)]
  exact ⟨fun h ε p => (e.tendsto_shareOn l v f).eventually_le_const (by linarith),
    fun h => le_of_forall_pos_le_add fun ε p => le_of_tendsto (e.tendsto_shareOn l v f) (h ε p)⟩

theorem le_shareOn_iff (l : Y ≤ N.lat) (d : Bdd f := by fun_prop) : c ≤ 𝓢.shareOn 𝒰 N Y v f ↔
    ∀ ε > 0, ∀ᶠ i in 𝒰, (c - ε) * 𝓢.w (N.familySample i).rank ≤ v.lenShare (vanish (N.lat i) (N.kernel i) f) (Y i) := by
  simp only [← le_div_iff₀ (e.rank_pos _)]
  exact ⟨fun h ε p => (e.tendsto_shareOn l v f).eventually_const_le (by linarith),
    fun h => le_of_forall_sub_le fun ε p => ge_of_tendsto (e.tendsto_shareOn l v f) (h ε p)⟩

theorem shareOn_nonneg (l : Y ≤ N.lat) (d : Bdd f := by fun_prop) : 0 ≤ 𝓢.shareOn 𝒰 N Y v f :=
  ge_of_tendsto' (e.tendsto_shareOn l v f) fun i => div_nonneg (v.lenShare_nonneg _ _ (N.withinAll i (l i) f)) (e.rank_pos i).le

theorem shareOn_eq_zero_iff (l : Y ≤ N.lat) (d : Bdd f := by fun_prop) : 𝓢.shareOn 𝒰 N Y v f = 0 ↔
    ∀ ε > 0, ∀ᶠ i in 𝒰, v.lenShare (vanish (N.lat i) (N.kernel i) f) (Y i) ≤ ε * 𝓢.w (N.familySample i).rank := by
  rw [← (e.shareOn_nonneg l d).ge_iff_eq', e.shareOn_le_iff l d]; simp only [zero_add]

theorem shareOn_lat : 𝓢.shareOn 𝒰 N N.lat v f = v fun z => max (f z) 0 := by
  simp only [shareOn, e.lenShare_lat, mul_div_cancel_right₀ _ (e.rank_pos _).ne']; exact tendsto_const_nhds.limUnder_eq

theorem shareOn_mono (j : Y ≤ Z) (l : Z ≤ N.lat) (h : ∀ z, f z ≤ f' z) (d : Bdd f := by fun_prop) (d' : Bdd f' := by fun_prop) :
    𝓢.shareOn 𝒰 N Y v f ≤ 𝓢.shareOn 𝒰 N Z v f' :=
  le_of_tendsto_of_tendsto' (e.tendsto_shareOn (j.trans l) v f) (e.tendsto_shareOn l v f') fun i =>
    div_le_div_of_nonneg_right (v.lenShare_vanish_mono (j i) h (l i).within) (e.rank_pos i).le

theorem shareOn_submodular (l : Y ≤ N.lat) (l' : Z ≤ N.lat) (d : Bdd f := by fun_prop) :
    𝓢.shareOn 𝒰 N (Y ⊔ Z) v f + 𝓢.shareOn 𝒰 N (Y ⊓ Z) v f ≤ 𝓢.shareOn 𝒰 N Y v f + 𝓢.shareOn 𝒰 N Z v f :=
  le_of_tendsto_of_tendsto' ((e.tendsto_shareOn (sup_le l l') v f).add (e.tendsto_shareOn (inf_le_left.trans l) v f))
    ((e.tendsto_shareOn l v f).add (e.tendsto_shareOn l' v f)) fun i => by
      simp only [← add_div]; exact div_le_div_of_nonneg_right (v.lenShare_submodular _ _ _ (N.withinAll i (sup_le (l i) (l' i)) f)) (e.rank_pos i).le

theorem shareOn_sup_le (l : Y ≤ N.lat) (l' : Z ≤ N.lat) (d : Bdd f := by fun_prop) : 𝓢.shareOn 𝒰 N (Y ⊔ Z) v f ≤ 𝓢.shareOn 𝒰 N Y v f + 𝓢.shareOn 𝒰 N Z v f :=
  (le_add_of_nonneg_right (e.shareOn_nonneg (inf_le_left.trans l) d)).trans (e.shareOn_submodular l l' d)

theorem shareOn_le_add (l : Y ≤ N.lat) (f f' : P → ℝ) (d : Bdd f := by fun_prop) (d' : Bdd f' := by fun_prop) :
    𝓢.shareOn 𝒰 N Y v f ≤ 𝓢.shareOn 𝒰 N Y v f' + v fun z => max (f z - f' z) 0 :=
  le_of_tendsto_of_tendsto' (e.tendsto_shareOn l v f) ((e.tendsto_shareOn l v f').add_const _) fun i => by
    have := e.rank_pos i
    rw [div_add' _ _ _ this.ne', ← v.mul_const]; gcongr
    refine (v.lenShare_vanish_le_add _ _ f f' _ (l i).within ((l i).trans (N.lat_le_ball i)).within).trans ?_
    gcongr; exact e.rankModulo_span_kernel_le (l i) _

theorem shareOn_modular (l : Y ≤ N.lat) (f f' : P → ℝ) (d : Bdd f := by fun_prop) (d' : Bdd f' := by fun_prop) :
    (𝓢.shareOn 𝒰 N Y v fun z => max (f z) (f' z)) + (𝓢.shareOn 𝒰 N Y v fun z => min (f z) (f' z)) = 𝓢.shareOn 𝒰 N Y v f + 𝓢.shareOn 𝒰 N Y v f' :=
  tendsto_nhds_unique ((e.tendsto_shareOn l v _).add (e.tendsto_shareOn l v _)) <| ((e.tendsto_shareOn l v f).add (e.tendsto_shareOn l v f')).congr fun i => by
    simp only [← add_div, Weight.lenShare, ← v.map_add]; congr 2; ext z
    rcases le_total (f z) (f' z) with h | h <;> simp [vanish, h, add_comm]

theorem tendsto_share (l : Y ≤ N.lat) (m : Level) : Tendsto (fun i => 𝓢.w.lenShare (vanish (N.lat i) (N.kernel i) fun z => m (𝓢.plane z)) (Y i) /
    𝓢.w (N.familySample i).rank) 𝒰 (𝓝 (𝓢.share 𝒰 N Y m)) := e.tendsto_shareOn l _ _

theorem share_le_iff (l : Y ≤ N.lat) : 𝓢.share 𝒰 N Y m ≤ c ↔ ∀ ε > 0, ∀ᶠ i in 𝒰,
    𝓢.w.lenShare (vanish (N.lat i) (N.kernel i) fun z => m (𝓢.plane z)) (Y i) ≤ (c + ε) * 𝓢.w (N.familySample i).rank := e.shareOn_le_iff l

theorem le_share_iff (l : Y ≤ N.lat) : c ≤ 𝓢.share 𝒰 N Y m ↔ ∀ ε > 0, ∀ᶠ i in 𝒰,
    (c - ε) * 𝓢.w (N.familySample i).rank ≤ 𝓢.w.lenShare (vanish (N.lat i) (N.kernel i) fun z => m (𝓢.plane z)) (Y i) := e.le_shareOn_iff l

theorem share_eq_zero_iff (l : Y ≤ N.lat) : 𝓢.share 𝒰 N Y m = 0 ↔ ∀ ε > 0, ∀ᶠ i in 𝒰,
    𝓢.w.lenShare (vanish (N.lat i) (N.kernel i) fun z => m (𝓢.plane z)) (Y i) ≤ ε * 𝓢.w (N.familySample i).rank := e.shareOn_eq_zero_iff l

theorem share_nonneg (l : Y ≤ N.lat) (m) : 0 ≤ 𝓢.share 𝒰 N Y m := e.shareOn_nonneg l

theorem share_lat (p : 0 ≤ m) : 𝓢.share 𝒰 N N.lat m = ∫ Λ, m Λ := by simp [share_eq, e.shareOn_lat, show ∀ Λ, 0 ≤ m Λ from p]

theorem share_mono (j : Y ≤ Z) (l : Z ≤ N.lat) (h : m ≤ m') : 𝓢.share 𝒰 N Y m ≤ 𝓢.share 𝒰 N Z m' := e.shareOn_mono j l fun _ => h _

theorem share_le_integral (l : Y ≤ N.lat) (p : 0 ≤ m) : 𝓢.share 𝒰 N Y m ≤ ∫ Λ, m Λ := (e.share_mono l le_rfl le_rfl).trans (e.share_lat p).le

theorem share_submodular (l : Y ≤ N.lat) (l' : Z ≤ N.lat) (m) : 𝓢.share 𝒰 N (Y ⊔ Z) m + 𝓢.share 𝒰 N (Y ⊓ Z) m ≤ 𝓢.share 𝒰 N Y m + 𝓢.share 𝒰 N Z m :=
  e.shareOn_submodular l l'

theorem share_sup_le (l : Y ≤ N.lat) (l' : Z ≤ N.lat) (m) : 𝓢.share 𝒰 N (Y ⊔ Z) m ≤ 𝓢.share 𝒰 N Y m + 𝓢.share 𝒰 N Z m := e.shareOn_sup_le l l'

theorem share_le_add (l : Y ≤ N.lat) (m m' : Level) : 𝓢.share 𝒰 N Y m ≤ 𝓢.share 𝒰 N Y m' + ∫ Λ, max (m Λ - m' Λ) 0 :=
  (e.shareOn_le_add l _ _).trans (congrArg _ (𝓢.mean_level_comp (m - m') (max · 0))).le

theorem share_modular (l : Y ≤ N.lat) (m m' : Level) : 𝓢.share 𝒰 N Y (m ⊔ m') + 𝓢.share 𝒰 N Y (m ⊓ m') = 𝓢.share 𝒰 N Y m + 𝓢.share 𝒰 N Y m' :=
  e.shareOn_modular l (fun z => m (𝓢.plane z)) fun z => m' (𝓢.plane z)

theorem tendsto_gaussShare (l : Y ≤ N.lat) (k : ℝ) : Tendsto (fun i => 𝓢.g.lenShare (vanish (N.lat i) (N.kernel i) fun _ => k) (Y i) /
    𝓢.w (N.familySample i).rank) 𝒰 (𝓝 (𝓢.gaussShare 𝒰 N Y k)) := e.tendsto_shareOn l _ _

theorem gaussShare_le_iff (l : Y ≤ N.lat) : 𝓢.gaussShare 𝒰 N Y k ≤ c ↔ ∀ ε > 0, ∀ᶠ i in 𝒰,
    𝓢.g.lenShare (vanish (N.lat i) (N.kernel i) fun _ => k) (Y i) ≤ (c + ε) * 𝓢.w (N.familySample i).rank := e.shareOn_le_iff l

theorem le_gaussShare_iff (l : Y ≤ N.lat) : c ≤ 𝓢.gaussShare 𝒰 N Y k ↔ ∀ ε > 0, ∀ᶠ i in 𝒰,
    (c - ε) * 𝓢.w (N.familySample i).rank ≤ 𝓢.g.lenShare (vanish (N.lat i) (N.kernel i) fun _ => k) (Y i) := e.le_shareOn_iff l

theorem gaussShare_eq_zero_iff (l : Y ≤ N.lat) : 𝓢.gaussShare 𝒰 N Y k = 0 ↔ ∀ ε > 0, ∀ᶠ i in 𝒰,
    𝓢.g.lenShare (vanish (N.lat i) (N.kernel i) fun _ => k) (Y i) ≤ ε * 𝓢.w (N.familySample i).rank := e.shareOn_eq_zero_iff l

theorem gaussShare_nonneg (l : Y ≤ N.lat) (k) : 0 ≤ 𝓢.gaussShare 𝒰 N Y k := e.shareOn_nonneg l

theorem gaussShare_lat (p : 0 ≤ k) : 𝓢.gaussShare 𝒰 N N.lat k = k := by simp [gaussShare_eq, e.shareOn_lat, p]

theorem gaussShare_mono (j : Y ≤ Z) (l : Z ≤ N.lat) (h : k ≤ k') : 𝓢.gaussShare 𝒰 N Y k ≤ 𝓢.gaussShare 𝒰 N Z k' := e.shareOn_mono j l fun _ => h

theorem gaussShare_le_self (l : Y ≤ N.lat) (p : 0 ≤ k) : 𝓢.gaussShare 𝒰 N Y k ≤ k := (e.gaussShare_mono l le_rfl le_rfl).trans (e.gaussShare_lat p).le

theorem gaussShare_submodular (l : Y ≤ N.lat) (l' : Z ≤ N.lat) (k) :
    𝓢.gaussShare 𝒰 N (Y ⊔ Z) k + 𝓢.gaussShare 𝒰 N (Y ⊓ Z) k ≤ 𝓢.gaussShare 𝒰 N Y k + 𝓢.gaussShare 𝒰 N Z k := e.shareOn_submodular l l'

theorem gaussShare_sup_le (l : Y ≤ N.lat) (l' : Z ≤ N.lat) (k) : 𝓢.gaussShare 𝒰 N (Y ⊔ Z) k ≤ 𝓢.gaussShare 𝒰 N Y k + 𝓢.gaussShare 𝒰 N Z k := e.shareOn_sup_le l l'

theorem gaussShare_le_add (l : Y ≤ N.lat) (k k' : ℝ) : 𝓢.gaussShare 𝒰 N Y k ≤ 𝓢.gaussShare 𝒰 N Y k' + max (k - k') 0 := by
  simpa [gaussShare_eq] using e.shareOn_le_add (𝒰 := 𝒰) (v := 𝓢.g) l (fun _ => k) fun _ => k'

end Even

namespace Has
variable (h : 𝓢.Has 𝒰 N J m k) (e : 𝓢.Even N.familySample)
include e

theorem of_le_zero (l : J ≤ N.lat) (p : 𝓢.share 𝒰 N J m ≤ 0) (g : 𝓢.gaussShare 𝒰 N J k ≤ 0) : 𝓢.Has 𝒰 N J m k :=
  ⟨l, p.antisymm (e.share_nonneg l m), g.antisymm (e.gaussShare_nonneg l k)⟩

include h

protected theorem mono (l : Y ≤ J) (p : m' ≤ m) (g : k' ≤ k) : 𝓢.Has 𝒰 N Y m' k' :=
  .of_le_zero e (l.trans h.le) (h.points ▸ e.share_mono l h.le p) (h.gauss ▸ e.gaussShare_mono l h.le g)

theorem of_le (l : Y ≤ J) : 𝓢.Has 𝒰 N Y m k := h.mono e l le_rfl le_rfl

theorem share_sup (l : Y ≤ N.lat) : 𝓢.share 𝒰 N (Y ⊔ J) m = 𝓢.share 𝒰 N Y m :=
  le_antisymm (by simpa [h.points] using e.share_sup_le (𝒰 := 𝒰) l h.le m) (e.share_mono le_sup_left (sup_le l h.le) le_rfl)

theorem gaussShare_sup (l : Y ≤ N.lat) : 𝓢.gaussShare 𝒰 N (Y ⊔ J) k = 𝓢.gaussShare 𝒰 N Y k :=
  le_antisymm (by simpa [h.gauss] using e.gaussShare_sup_le (𝒰 := 𝒰) l h.le k) (e.gaussShare_mono le_sup_left (sup_le l h.le) le_rfl)

protected theorem sup (h' : 𝓢.Has 𝒰 N Y m k) : 𝓢.Has 𝒰 N (J ⊔ Y) m k :=
  ⟨sup_le h.le h'.le, (h'.share_sup e h.le).trans h.points, (h'.gaussShare_sup e h.le).trans h.gauss⟩

protected theorem max (h' : 𝓢.Has 𝒰 N J m' k') : 𝓢.Has 𝒰 N J (m ⊔ m') (max k k') :=
  .of_le_zero e h.le (by linarith [e.share_modular (𝒰 := 𝒰) h.le m m', e.share_nonneg (𝒰 := 𝒰) h.le (m ⊓ m'), h.points, h'.points])
    (max_rec' (𝓢.gaussShare 𝒰 N J · ≤ 0) h.gauss.le h'.gauss.le)

protected theorem inf (h' : 𝓢.Has 𝒰 N Y m' k') : 𝓢.Has 𝒰 N (J ⊓ Y) (m ⊔ m') (max k k') := (h.of_le e inf_le_left).max e (h'.of_le e inf_le_right)

end Has
end Surface
end RankTwoForms.Component
