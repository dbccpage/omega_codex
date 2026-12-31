import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.ComparableQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.AnnihilatedQuotients

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations.Laurent RamanujanBound RamanujanBound.Axes Filter Topology Transport Values Tests.Filtration
open QuaternionForms (Rk)
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg Below IsSharp rowModuleFunctor gauge_eq)
open Summit.Near (EvenSiteBaseChange)
open Summit.Model.Over (mul)
open FormsAsCovers.Shear (tw)
open Weak (ample)
open Products.Rough (ex dm HasLengths submoduleKoszulLength hom_act convex_of convex_smul)
open scoped ENNReal

variable {P K V : Type} [Divisors P] [OpField K] [Algebra ℚ Kᵐᵒᵖ] [AddCommGroup V] [Module Kᵐᵒᵖ V] {d R : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {h : Deg H}
  {φ : X.self.all.Alg H →+* Module.End Kᵐᵒᵖ V} {G N J : Sub (X.self.all.deg H) φ} {η x : ℝ} (am : IsAmple (X.self.all.rich H) h) (fin : G.IsFinite)
include fin

theorem exists_drop (N J) : ∃ f : G.sp N ⟶ G.sp (J ⊔ N), ∀ ⦃a η⦄, 0 ≤ η → Rk (J.row a) (N.row a) ≤ .ofReal η → isoError (f.app a) ≤ η :=
  (fin.exists_hom (u := .id) (C := N) (C' := J ⊔ N) fin (fun _ _ => rfl) (fun _ => (Submodule.map_id _).le) fun _ => (Submodule.map_id _).trans_le le_sup_right).imp fun f rank a η p l => by
    have := ENNReal.toReal_le_add ((Rk.triangle (G.row a) ((J ⊔ N).row a) _).trans (add_le_add le_rfl ((Rk.sup_self ..).trans_le l))) (fin.ne_top _) (by simp)
    rw [isoError_eq, rank, fin.len_sp_obj_eq_toReal, fin.len_sp_obj_eq_toReal, Submodule.map_id, ← ENNReal.toReal_ofReal p]
    change (Rk _ _).toReal + (Rk _ _).toReal - 2 * (Rk _ _).toReal ≤ _; linarith only [this]

theorem len_drop (J) {a} : len ((G.sp (J ⊔ N)).obj a) ≤ len ((G.sp N).obj a) := by
  rw [fin.len_sp_obj_eq_toReal, fin.len_sp_obj_eq_toReal]; exact ENNReal.toReal_mono (fin.ne_top _) (QuaternionForms.Gauge.anti_right _ le_sup_right)

theorem small_earlier (le : J ≤ G) (pos : 0 ≤ η) (reg : ∀ x ∈ Set.Icc (1 / 2 : ℝ) ((d + 2) * R), Ranks.koszulHomologyLength₃ am.axes (G.sp N) (x • h) ≤ η)
    (small : Rk (J.row (R • h)) (N.row (R • h)) ≤ .ofReal η) (m : x ∈ Set.Ico (1 / 2 : ℝ) R) :
    Rk (J.row (x • h)) (N.row (x • h)) ≤ .ofReal ((d + 1 + (d + 2) ^ ((d + 1) * R)) * η) := by
  have z := am.smul (sub_pos.2 m.2)
  obtain ⟨b, eq⟩ : ∃ b, x • h + ((d + 1) * R) • h = b := ⟨_, rfl⟩
  let T : Sub _ φ := G ⊓ ⟨fun a => ⨅ s ∈ X.self.all.deg H (b - a), (N.row b).comap (φ s), fun a c s i v k => by
    simp only [Submodule.mem_comap, Submodule.mem_iInf] at k ⊢
    exact fun t j => by simpa using k (t * s) (sub_add_sub_cancel b c a ▸ SetLike.mul_mem_graded j i)⟩
  obtain ⟨f, rank⟩ := (fin.mono (inf_le_left : T ≤ _)).exists_hom (u := .id) (C := N) (C' := N) fin (fun _ _ => rfl) (fun _ => (Submodule.map_id _).trans_le inf_le_left) fun _ => (Submodule.map_id _).le
  simp only [Submodule.map_id] at rank
  have down := Ranks.rank_down (𝔸 := am.axes) (a := x • h) (η := η) (q := (d + 1) * R) (n := (d + 1) * R) f (fun k l => by
    rify at l; convert reg (x + k) ⟨by linarith [m.1, k.cast_nonneg (α := ℝ)], by linarith [m.2]⟩ using 2; rw [am.axes_h]; module)
    (by rw [am.axes_h, eq, rank, QuaternionForms.Gauge.eq_zero (X := T.row b) (Y := N.row b) _ (inf_le_right.trans ((iInf₂_le 1 (sub_self b ▸ SetLike.one_mem_graded _)).trans (by rw [map_one]; rfl)))]; exact pos) le_rfl
  rw [rank, ← ENNReal.le_ofReal_iff_toReal_le ((fin.mono inf_le_left).ne_top _) (by positivity)] at down
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (Rk.triangle _ (T.row (x • h)) _).trans (add_le_add ((Rk.anti_right (show J.row (x • h) ⊓ ⨅ i, (N.row (R • h)).comap (φ (z.axes.x i)) ≤ T.row (x • h) from
    fun v k => ⟨le _ k.1, ?_⟩)).trans ?_) down)
  · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_iInf]
    intro s o
    obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (mem_span (𝔸' := z.axes) (A := X.self.all.rich H) z.nef
      (show IsConvex (b - x • h - (d + 1) • z.axes.h).1 from convex_of (convex_smul am.nef (show 0 ≤ (d + 1) * x by have := one_half_pos.trans_le m.1; positivity)) (by rw [z.axes_h, ← eq]; module)) o)
    rw [← DirectSum.decompose_of_mem_same (X.self.all.deg H) o, ← GradedRing.proj_apply, ← e, map_sum, map_sum, LinearMap.sum_apply,
      show b - x • h = b - R • h + z.axes.h by rw [z.axes_h]; module]
    refine sum_mem fun i _ => ?_
    rw [GradedRing.proj_apply, DirectSum.coe_decompose_mul_add_of_right_mem _ (z.axes.mem i), map_mul]
    exact N.stable (SetLike.coe_mem _) ((Submodule.mem_iInf _).1 k.2 i)
  rw [Rk.self_inf]
  exact (Rk.iInf_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (Rk.mono_left (J.stable (by convert z.axes.mem i; rw [z.axes_h]; module))).trans
    ((Rk.comap_le ..).trans small)).trans_eq (by rw [← ENNReal.ofReal_nsmul]; simp))

omit fin in
variable (d R) in
open scoped NNReal in
theorem exists_absorbs : ∃ r > (0 : ℝ), ∃ n₀, ∀ {P P₀ ι : Type} [Divisors P] [Divisors P₀] {d₀} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {pull U} {f : X₀.Hom X pull}
    {𝒰 : Ultrafilter ι} {L : ι → Level X pull U} {𝕋 : ι → EvenSiteBaseChange X.self} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (𝕋 i).base.Cᵐᵒᵖ (V i)]
    {φ : ∀ i, X.self.all.Alg (L i).H →+* Module.End (𝕋 i).base.Cᵐᵒᵖ (V i)} {m G N n η} (_ : Alike (φ := φ) f 𝒰 m G N n η), n₀ ≤ n →
    (∀ᶠ i in 𝒰, ∀ x ∈ Set.Icc (1 / 2 : ℝ) n, Ranks.koszulHomologyLength₃ (L i).ample.axes ((G i).sp (N i false)) (x • (L i).p) ≤ η) → ∀ᶠ i in 𝒰, ∀ ⦃J⦄, J ≤ G i → letI p := (L i).p
    (∀ k, Rk (J.row (R • p)) ((N i k).row (R • p)) ≤ η) → ∀ x ∈ Set.Ico (1 / 2 : ℝ) (R - (d + 1)), (∀ k, Rk (J.row (x • p)) ((N i k).row (x • p)) ≤ .ofReal (r * η)) ∧
      (∀ S ∈ insert ((J ⊔ N i false) ⊓ (J ⊔ N i true)) (Set.range (J ⊔ N i ·)), Ranks.koszulHomologyLength₃ (L i).ample.axes ((G i).sp S) (x • p) ≤ r * η) ∧
      ∀ ⦃Z⦄, IsNearIsoToQuotients ((G i).row (x • p)) Z (N i · |>.row (x • p)) ↑(14 * η) → IsNearIsoToQuotients ((G i).row (x • p)) Z (fun k => (J ⊔ N i k).row (x • p)) (.ofReal (r * η)) := by
  have one : 1 ≤ Alike.cost d := Alike.cost_fourteen_le_constant.trans' (by norm_num)
  obtain ⟨c, c0, eq⟩ : ∃ c > (0 : ℝ), (d + 1 + (d + 2) ^ ((d + 1) * R)) * Alike.cost d = c := ⟨_, by positivity, rfl⟩
  have w : 0 < Alike.cost d + 2 ^ (d + 1) * ((d + 2) * c) := by positivity
  refine ⟨2 * (Alike.cost d + 2 ^ (d + 1) * ((d + 2) * c)) + (14 + 4 * c), by positivity, (d + 2) * R + beyond d (beyond d 0), ?_⟩
  intro P P₀ ι _ _ d₀ X X₀ pull U f 𝒰 L 𝕋 V _ _ φ m G N n η A far reg
  have pos : (0 : ℝ) < η := A.pos
  have := mul_pos w pos; have := mul_pos c0 pos
  filter_upwards [A.regular far reg] with i reg J le small x o
  have near (x o k) := (small_earlier (x := x) (L i).ample (A.finite i) le (by positivity) (fun x o => reg x (mod_cast o) _ (.inr ⟨k, rfl⟩))
    ((small k).trans (ENNReal.ofReal_coe_nnreal.ge.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left pos.le one)))) o).trans_eq (congrArg _ (by rw [← mul_assoc, eq] : _ = c * η))
  have here := near x ⟨o.1, o.2.trans_le (sub_le_self _ (by positivity))⟩
  have flaw (k) : Ranks.koszulHomologyLength₃ (L i).ample.axes ((G i).sp (J ⊔ N i k)) (x • (L i).p) ≤ Alike.cost d * η + 2 ^ (d + 1) * ((d + 2) * (c * η)) := by
    obtain ⟨f, drop⟩ := exists_drop (A.finite i) (N i k) J
    have := (Ranks.abs_koszulHomologyLength_sub_le_sum_isoError (𝔸 := (L i).ample.axes) (c := x • (L i).p) f).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ (c * η) fun j l => drop (by positivity) (by
      rw [Finset.mem_range_succ_iff] at l; rify at l
      rw [IsAmple.axes_h, ← Nat.cast_smul_eq_nsmul ℝ, ← add_smul]; exact near _ ⟨le_add_of_le_of_nonneg o.1 j.cast_nonneg, by linarith [o.2]⟩ k)) (by positivity))
    rw [abs_le, Finset.card_range, nsmul_eq_mul] at this; push_cast at this
    linarith only [this, reg x ⟨o.1, by push_cast; nlinarith [o.2, d.cast_nonneg (α := ℝ), R.cast_nonneg (α := ℝ)]⟩ _ (.inr ⟨k, rfl⟩)]
  refine ⟨fun k => (here k).trans (ENNReal.ofReal_le_ofReal (by linarith)), Set.forall_mem_insert.2 ⟨(koszulHomologyLength_subquotient_inf_le _ (A.finite i) (by rw [← sup_sup_distrib_left, A.sum, sup_of_le_right le]) _).trans
    (by linarith [flaw true, flaw false]), Set.forall_mem_range.2 fun k => by linarith [flaw k]⟩, fun Z ties => ?_⟩
  have zero {A B : Submodule (𝕋 i).base.Cᵐᵒᵖ (V i)} (l : A ≤ B) := ((Grand.ParametrisedFamilies.gauge _).eq_zero l).trans_le (bot_le (a := ENNReal.ofReal (c * η)))
  refine (ties.near ⟨zero le_rfl, zero le_rfl⟩ ⟨zero inf_le_left, zero le_rfl⟩ fun k => ⟨zero le_sup_right, (gauge_eq ..).trans_le ((Rk.sup_self ..).trans_le (here k))⟩).mono ?_
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul zero_le_four, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)

end FormsAsCovers.Summit.Robustness.Compare
