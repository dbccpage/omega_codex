import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.Main
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.ProjectorEmbedding

noncomputable section
namespace SteinbergForms.Leaf.Narrow
open Finset
open scoped NNReal
variable [SteinbergRankThree.Datum] {c c' : Rim} {A : Annulus} {μ s : ℝ} {E E' : Set (Roots ℂ_[SteinbergRankThree.Datum.ℓ])} {j k : ℕ}

theorem size_eq (e : c.depth = c'.depth) (h : ‖c.centre - c'.centre‖₊ ≤ pw c.depth) : c.size = c'.size := funext fun y => eq_of_forall_ge_iff fun r => by
  simp only [Rim.size, ← e, max_le_iff]; exact and_congr_left fun l => (nn_le_iff (by simpa using h.trans l)).symm

def canon (c : Rim) : Rim := have : Nonempty Rim := ⟨c⟩; Function.invFun Rim.size c.size
@[simp] theorem size_canon : (canon c).size = c.size := have : Nonempty Rim := ⟨c⟩; Function.apply_invFun_apply

variable (A μ s k E) in
def Steep : Prop := ∃ (V : Finset Rim) (β : Rim →₀ ℝ), #V ≤ k ∧ (∀ c ∈ V, A.Holds μ c ∧ canon c = c) ∧ (∀ c, β c ≠ 0 → c ∈ V ∨ A.Misses c) ∧ (∀ c, β c ≤ k * s) ∧
  ∃ a, ∀ y ∈ A.set 0, let w := a * β.prod (·.size y ^ ·); 1 ≤ w ∧ (y ∈ A.set (2 * μ) → w ≤ 1) ∧ (y ∈ E → pw (-μ * s) ≤ w)

theorem Steep.empty : Steep A μ s ∅ 0 := ⟨∅, 0, by simp, by simp, by simp, by simp, 1, by simp⟩
theorem Steep.mono (p : 0 ≤ s) (l : j ≤ k) (e : E' ⊆ E) : Steep A μ s E j → Steep A μ s E' k
  | ⟨V, β, a, b, c, d, w, h⟩ => ⟨V, β, a.trans l, b, c, fun c => by grw [d, l], w, fun y m => let ⟨a, b, c⟩ := h y m; ⟨a, b, (c <| e ·)⟩⟩
open Classical in
theorem Steep.union : Steep A μ s E j → Steep A μ s E' k → Steep A μ s (E ∪ E') (j + k)
  | ⟨V, β, a, b, c, d, w, h⟩, ⟨V', β', a', b', c', d', w', h'⟩ => ⟨V ∪ V', β + β', by grw [card_union_le, a, a'], by grind, by grind [Finsupp.add_apply],
    fun c => by simpa [add_mul] using add_le_add (d c) (d' c), w * w', fun y m => by
      obtain ⟨⟨a, b, c⟩, d, e, f⟩ := And.intro (h y m) (h' y m)
      rw [Finsupp.prod_add_index' (by simp) fun _ => NNReal.rpow_add (by simp [Rim.size]), mul_mul_mul_comm]
      exact ⟨one_le_mul a d, fun m => mul_le_one' (b m) (e m), by
        rintro (m | m); exacts [le_mul_of_le_of_one_le (c m) d, le_mul_of_one_le_of_le a (f m)]⟩⟩

theorem holds_canon (h : A.Holds μ c) : A.Holds μ (canon c) ∧ canon (canon c) = canon c := ⟨by simpa only [Annulus.Holds, size_canon] using h, by rw [canon, size_canon]; rfl⟩

theorem steep {μ : ℚ} (p : 0 < (μ : ℝ)) (o : 0 ≤ s) {x} (m : x ∈ A.set (2 * μ)) : Steep A μ s (A.set μ)ᶜ (1 + #A.holes) := by
  classical
  let c : Rim := ⟨x, A.depth + 2 * μ, by have := A.pos; rify at this ⊢; linarith⟩
  have X : ‖x - A.centre‖₊ ≤ pw (A.depth + μ) := m.1.trans (negPower_anti (by linarith))
  have C : A.Holds μ c := by
    simp only [Annulus.Holds, Rim.size, c, ← nndist_eq_nnnorm, nndist_comm _ x]; simp only [nndist_eq_nnnorm]
    exact ⟨max_le X (negPower_anti (by push_cast; linarith)), fun h k => le_sup_of_le_left ((negPower_anti (by linarith)).trans (m.2 h k))⟩
  have O : Steep A μ s {y | pw (A.depth + μ) < ‖y - x‖₊} 1 := ⟨{canon c}, .single (canon c) s, le_rfl,
    fun _ h => mem_singleton.1 h ▸ holds_canon C,
    by grind, by grind, (pw c.depth)⁻¹ ^ s, fun y _ => by
      rw [Finsupp.prod_single_index (by simp), size_canon, ← NNReal.mul_rpow, ← negPower_rpow]
      refine ⟨NNReal.one_le_rpow ((one_le_inv_mul₀ (negPower_pos _)).2 le_sup_right) o, fun k => NNReal.rpow_le_one (inv_mul_le_one_of_le₀
        (max_le (by simpa [c] using nn_sub_le k.1 m.1) le_rfl) zero_le) o, fun k => NNReal.rpow_le_rpow ((le_inv_mul_iff₀ (negPower_pos _)).2 ?_) o⟩
      exact le_sup_of_le_left (le_trans (by simp [← pw_add, c]; linarith) (le_of_lt k))⟩
  let E (h : _ × ℚ) := {y | ‖y - h.1‖₊ < pw (h.2 - μ) ∧ ∃ p, A.Holds μ ⟨h.1, h.2 - 2 * μ, p⟩}
  have H (h) (m : h ∈ A.holes) : Steep A μ s (E h) 1 := by
    obtain e | ⟨_, -, q, k⟩ := (E h).eq_empty_or_nonempty; · exact .mono o zero_le e.le .empty
    let b : Rim := ⟨h.1, h.2, by rify at q ⊢; linarith⟩
    have B : A.Misses b := fun y k => by simpa using k.2 h m
    refine ⟨{canon _}, .single (canon ⟨h.1, _, q⟩) s + .single b (-s), le_rfl, by simpa using holds_canon k, by grind [Finsupp.add_apply],
      by grind [Finsupp.add_apply], 1, fun y x => ?_⟩
    have z := (negPower_pos _).trans_le (B y x)
    rw [Finsupp.prod_add_index' (by simp) fun _ => NNReal.rpow_add (by simp [Rim.size]), Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      size_canon, one_mul, NNReal.rpow_neg, ← div_eq_mul_inv, ← NNReal.div_rpow, ← negPower_rpow, show b.size y = _ from max_eq_left (B y x)]
    refine ⟨NNReal.one_le_rpow ((one_le_div₀ z).2 le_sup_left) o, fun k => NNReal.rpow_le_one (div_le_one_of_le₀ (max_le le_rfl (by simpa using k.2 h m)) zero_le) o,
      fun k => NNReal.rpow_le_rpow ((le_div_iff₀ z).2 (le_sup_of_le_right ((mul_le_mul_right k.1.le _).trans (by simp [← pw_add]; linarith)))) o⟩
  refine (O.union (E' := A.holes.sup E) (k := #A.holes) ?_).mono o le_rfl fun y k => (lt_or_ge (pw (A.depth + μ)) ‖y - x‖₊).imp_right fun l => ?_
  · exact A.holes.induction_on' .empty fun h t m _ n i => by simpa [n, add_comm] using (H h m).union i
  obtain ⟨h, i, M⟩ := exists_min_image {h ∈ A.holes | ‖y - h.1‖₊ < pw (h.2 - μ)} (·.2) <| filter_nonempty_iff.2 <| by
    by_contra! h; exact k ⟨by simpa using nn_add_le l X, h⟩
  obtain ⟨i, d⟩ := mem_filter.1 i
  have r : pw (h.2 - 2 * μ) ≤ pw (A.depth + μ) := le_of_not_gt fun k =>
    (m.2 h i).not_gt (by simpa using nn_sub_lt (d.trans_le (negPower_anti (by linarith))) (lt_of_le_of_lt l k))
  rw [negPower_le_negPower] at r
  refine le_sup (f := E) i ⟨d, by have := A.pos; rify at this ⊢; linarith, max_le ?_ (by simpa), fun g j => le_of_not_gt fun k => ?_⟩
  · simpa using nn_sub_le (d.le.trans (negPower_anti (by linarith))) (nn_add_le l X)
  obtain ⟨a, b⟩ := max_lt_iff.1 k
  rw [powNeg_lt_powNeg_iff] at b; push_cast at b
  have := M g (mem_filter.2 ⟨j, by simpa using nn_sub_lt (d.trans_le (negPower_anti (by linarith))) a⟩)
  rify at this; linarith
end SteinbergForms.Leaf.Narrow

namespace SteinbergForms.Leaf.Setting
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Finset
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop ValuedField Filling.Stage Filling.Limit
open Filling (Divisor)
open Listing
open scoped NNReal Pointwise MatrixGroups Topology
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G}

theorem _root_.SteinbergForms.Leaf.Annulus.special_zone (A : Annulus) (W : Finset (Fin 2 × (Fin (m + 1) → ℚ_[ℓ]))) (q : ℚ) : Special (A.zone 0 W (pw q)) := by
  convert (((vertical_dist A.centre A.depth).special (.pw A.depth)).inter (.biInter (s := A.holes) fun h _ => (Vertical.pw h.2).special (vertical_dist h.1 (h.2 + 1)))).inter
    (.biInter (s := W) fun l _ => (Vertical.pw q).special (vertical_wall l.1 l.2 (q + 1)))
  ext; simp [Annulus.zone, Annulus.set, zero_lt_one.not_ge]

theorem _root_.SteinbergForms.Leaf.Annulus.Inner.exists_fixes {A : Annulus} {W} {Y : Set (Pt (m + 1))} : A.Inner 0 W Y → ∃ V ⊇ Y, A.Inner 0 W V ∧ ∃ s : Stage, s.Fixes (· ∈ V) := by
  rintro ⟨b, c, p, l⟩
  obtain ⟨⟨V, a, i⟩, q, -, k⟩ := And.intro b.exists_affinoid (exists_negPower_between p)
  have b := a.1.subset (Set.inter_subset_left (t := A.zone 0 W (pw q)))
  exact ⟨_, Set.subset_inter i (l.trans (A.zone_mono le_rfl k.le)), ⟨b, _, negPower_pos q, Set.inter_subset_right⟩,
    ((Special.inter (fun U h => ⟨{U ∩ V}, by simp, by simpa using h.inter a⟩) (A.special_zone W q)).fixes b).exists⟩

theorem _root_.SteinbergForms.Leaf.Narrow.nn_power (t) : ‖(power K t).1‖₊ = pw t := by ext; simp [pw, Real.rpow_neg, Real.inv_rpow]
theorem _root_.SteinbergForms.Leaf.Narrow.deep_iff {t} {a : Bop K} : Deep t a ↔ ‖a‖₊ ≤ pw t := by rw [← Narrow.nn_power (K := K), Deep, ← norm_power (K := K)]; rfl
theorem _root_.SteinbergForms.Leaf.Narrow.exists_negPower_eq {c : ℝ≥0} (p : 0 < c) : ∃ t, pw t = c := ⟨_, NNReal.eq (Real.rpow_logb (inv_pos.2 ell_gt_zero) ell_inv_lt.ne p)⟩

variable (L) in
theorem exists_operator_narrow_sections_le (two : 2 ≤ m) (M : ℕ) : ∃ ε > 0, ∀ (v : Vertex m) (D : Divisor (m + 1)), (∀ k, Divisor.deg D k ∈ Set.Ico 0 ε) →
    ∀ (A : Annulus) (μ : ℚ) W Y, #A.holes ≤ M → 0 < (μ : ℝ) → HasPoles W D → A.Inner (2 * μ) W Y → ∀ c > (0 : ℝ≥0),
      ∃ (V : _) (θ : _) (ρ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K), A.Inner 0 W V ∧ (∀ C, ∃ t, ∀ φ : L.Fun, φ.IsBoundedByPow .univ V (fun _ => C) → Deep t (ρ φ)) ∧
        ∀ φ : L.Fun, φ.IsBoundedByPow .univ V (c * v.bound D 0 ·) → φ.IsSection V θ → Deep 0 (ρ φ) → φ.IsBoundedByPow .univ Y (pw (μ * M - 1) * c * v.bound D 0 ·) := by
  obtain ⟨κ, k0, list⟩ := L.exists_listing two
  obtain ⟨ε, e0, small⟩ := (((by fun_prop : Continuous fun ε : ℝ => κ * ((1 + M) * ((ε * ε) ^ m * ((1 + M) * M + 1)))).tendsto 0).eventually_lt_const (u := 1)
    (by simp [show m ≠ 0 by omega])).exists_gt
  refine ⟨ε, e0, fun v D deg A μ W Y holes p poles ⟨bd, d, d0, sub⟩ c c0 => ?_⟩
  obtain rfl | ⟨z, i⟩ := Y.eq_empty_or_nonempty; · exact ⟨∅, 0, 0, ⟨bd, d, d0, bot_le⟩, fun _ => ⟨0, fun _ _ => .zero⟩, fun _ _ _ _ => .empty⟩
  obtain ⟨V, β, card, hV, flat, le, a, wt⟩ := (Narrow.steep p M.cast_nonneg (sub i).1).mono M.cast_nonneg (add_le_add_right holes 1) le_rfl
  let τ : Side → ℝ := Sum.elim (fun _ => ε) fun _ => (1 + M) * M + 1
  have τ0 (k) : 0 < τ k := k.rec (fun _ => e0) fun _ => by dsimp [τ]; positivity
  obtain ⟨_, -, list⟩ := list v V (fun c x c' y n e => lt_of_not_ge fun l => n (by rw [← (hV c x).2, ← (hV c' y).2, Narrow.canon, Narrow.size_eq e l]; rfl))
    _ le_rfl L.isOpen_window L.nonempty_window
  obtain ⟨h, H⟩ := eventually_bound (L := L) (v := v) (V := V) D β
  obtain ⟨X, ⟨unit, -⟩, H, into⟩ := ((list _ univ_mem 1 one_pos).and_eventually <| H.and <| eventually_into two p (hV · · |>.1) poles (deg · |>.1)
    (fun c m => (flat c (by simpa using m)).imp_right .inl) τ0 (by rintro (k | c) -; exacts [(deg k).2, (le c).trans_lt (by simp [τ])]) one_pos).exists
  obtain ⟨Y', θ, inner, into⟩ := into Y ⟨bd, d, d0, sub.trans (A.zone_mono (by positivity) le_rfl)⟩ (pw (-μ * M))
  obtain ⟨b', d', d1, sub'⟩ := inner
  obtain ⟨U, both, inner, s, fix⟩ := Annulus.Inner.exists_fixes (A := A) (W := W) ⟨bd.union b', _, lt_min d0 d1,
    Set.union_subset (sub.trans (A.zone_mono (by positivity) inf_le_left)) (sub'.trans (A.zone_mono le_rfl inf_le_right))⟩
  obtain ⟨own, YU⟩ := Set.union_subset_iff.1 both
  let r (j) := X.unit * X.share (X.leaves j) * (X.rim j).volume m τ
  have r0 (j) : 0 ≤ r j := by have := X.covolume_pos; simp only [r, unit, Listing.share, Rim.volume, τ, Sum.elim_inl, Sum.elim_inr]; positivity
  have r1 : ∑ j, r j < 1 := by
    simp only [r, mul_assoc, ← mul_sum, X.sum_share (·.volume m τ)]; simp only [Rim.volume, τ, Sum.elim_inl, Sum.elim_inr, sum_const, nsmul_eq_mul, unit]
    grw [card]; simpa using small
  obtain ⟨S, cS, iS, -⟩ := exists_room L.countable
  obtain ⟨T, -, iT, dT⟩ := exists_room (L.countable.union cS)
  let e := Fintype.equivFin (Option X.J)
  obtain ⟨π, B, -, rank⟩ := exists_blocks (K := K) (m := fun j => (e.symm j).elim (1 - ∑ j, r j) r) iS (fun j => by cases e.symm j; exacts [sub_nonneg.2 r1.le, r0 _])
    ((e.symm.sum_comp (·.elim (1 - ∑ j, r j) r)).trans (by simp))
  have R : X.Jets τ (L.sites ∪ S ∪ T) 1 (fun j => π (e (some j))) := fun j => (X.nonempty_jet τ0 j 1 (X.measurable j) (X.leaves_subset j) (L.countable.union cS) le_sup_left le_sup_left
    (iT.mono (Set.subset_sdiff.2 ⟨le_sup_right, dT.symm⟩)) .one (B.proj _) .one ((B.on _).mono le_sup_right) (by simp [rank, r])
    ((single_le_sum (fun j _ => r0 j) (mem_univ j)).trans_lt r1)).some
  have a0 : a ≠ 0 := fun e => by simpa [e] using (wt _ (A.zone_mono (ν := 0) (by positivity) le_rfl (sub i)).1).1
  obtain ⟨u, E⟩ := Narrow.exists_negPower_eq (c := pw (-μ * M) / a / c) (by have := negPower_pos (-μ * M); positivity)
  obtain ⟨f, F⟩ : ∃ f : L.End, ∀ φ, (f φ - φ).IsBoundedByPow .univ U 0 ∧ (f φ).IsBoundedByPow .univ Uᶜ 0 := ⟨_, Fun.mul_indicator fix⟩
  have on {φ : L.Fun} {w} (l : φ.IsBoundedByPow .univ U w) : (f φ).IsBoundedByPow .univ U w := sub_add_cancel (f φ) φ ▸ ((F φ).1.of_zero le_rfl le_rfl).add l
  refine ⟨U, θ - u, ∑ j, (power K (u - h (X.rim j))).1 • (R j).read ∘ₗ f, inner, fun C => ?_, fun φ l sec deep => ?_⟩
  · obtain ⟨⟨t, e⟩, b, l⟩ := And.intro (Narrow.exists_negPower_eq (c := max C 1) (by simp)) (Finite.exists_le (h <| X.rim ·))
    refine ⟨u - b + t, fun φ k => ?_⟩
    rw [LinearMap.sum_apply]; refine .sum fun j _ => (Deep.power _).mul (t := t) (Narrow.deep_iff.2 ((R j).le ?_)) (by linarith [l j])
    exact ((on k).union ((F φ).2.of_zero le_rfl le_rfl)).mono le_top (by simp) (by simp [e])
  obtain ⟨-, _, -, zone⟩ := inner
  have split (z) : v.bound D β z = v.bound D 0 z / a * (a * β.prod (·.size z.base ^ ·)) := by simp [Vertex.bound]; field_simp
  have scale (z) : ‖(power K u).1‖₊ * (c * v.bound D 0 z) = v.bound D 0 z / a * pw (-μ * M) := by rw [Narrow.nn_power, E]; field_simp
  have S : (f φ - φ).IsSection U (θ - u) := ⟨fun _ l _ => ((F φ).1.of_zero le_rfl l).near,
    fun γ => (Fun.IsBoundedByPow.of_zero ((F φ).1.act γ) (by simp) Set.inter_subset_right).sub ((F φ).1.of_zero le_top Set.inter_subset_left)⟩
  have rd (j) : ‖(R j).read (op (power K u).1 • f φ)‖₊ ≤ v.bound D β (X.point j).2 := by
    have C (t) (x : Bop K) := (on_power (K := K) ∅ t).central x
    have : π (e j) * (∑ j, (power K (u - h (X.rim j))).1 • (R j).read ∘ₗ f) φ = (power K (u - h (X.rim j))).1 * (R j).read (f φ) := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, mul_sum, ← (C _ _).left_comm]
      rw [Fintype.sum_eq_single j fun i n => by rw [← (R i).mul_read, ← mul_assoc (π _), B.mul (by simpa using n.symm)]; simp, (R j).mul_read]
    have := (Deep.power_inv (u - h (X.rim j))).mul (((B.proj _).deep.mul deep le_rfl).of_eq this) le_rfl
    rw [Units.inv_mul_cancel_left] at this; rw [H j _ (X.point_mem j).2, ← Narrow.deep_iff, map_smul]; exact this.mul (.power u)
  have := (into R (op (power K u).1 • f φ) (by simp) (((sub_add_cancel (f φ) φ ▸ S.add sec).mono YU le_rfl).smul (by simp [Narrow.nn_power]))
    (((on l).smul _).mono le_top YU fun z m => by grw [scale, split, ← (wt _ (zone (YU m)).1).1, mul_one, mul_comm])
    (((on l).smul _).mono le_top (fun _ m => YU m.1) fun z m => by grw [scale, split, (wt _ (zone (YU m.1)).1).2.2 m.2]) rd).smul (power K u)⁻¹.1
  rw [smul_smul, ← op_mul, Units.mul_inv, op_one, one_smul] at this
  refine Fun.IsBoundedByPow.mono (sub_sub_cancel (f φ) φ ▸ this.sub ((F φ).1.of_zero le_rfl own)) le_top le_rfl fun z m => ?_
  grw [Narrow.deep_iff.1 (.power_inv u), split, (wt _ (A.zone_mono (ν := 0) (by positivity) le_rfl (sub m)).1).2.1 (sub m).1, negPower_neg u, E, sub_eq_add_neg, pw_add, neg_mul,
    negPower_neg (μ * M)]
  apply le_of_eq; field_simp

theorem _root_.SteinbergForms.Leaf.Narrow.exists_greatest {S : AddSubmonoid L.Fun} (mul : ∀ φ ∈ S, ∀ x : Bop K, ‖x‖ ≤ 1 → op x • φ ∈ S) {ρ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K} {t ε : ℝ}
    (b : ∀ φ ∈ S, Deep t (ρ φ)) (p : 0 < ε) : ∃ T ∈ S, ∀ φ ∈ S, ∃ x y : Bop K, Shrinks x ε ∧ ‖y‖ ≤ 1 ∧ Deep 0 (ρ (op x • φ - op y • T)) := by
  have B : BddAbove (.range fun φ : S => (ρ φ).len 0) := ⟨_, Set.forall_mem_range.2 fun φ => len_mono_left (deep_iff.1 (b _ φ.2)) _⟩
  obtain ⟨T, l⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ φ : S, (ρ φ).len 0) p)
  refine ⟨T, T.2, fun φ m => ?_⟩
  have := (ρ φ).lattice_within; have := (ρ T).lattice_within
  obtain ⟨a, e⟩ := exists_lattice ((ρ φ).lattice ⊔ (ρ T).lattice)
  obtain ⟨c, d, u, v, rfl⟩ := lattice_le_sup₂_iff.1 e.le
  have k := le_ciSup B ⟨_, add_mem (mul _ m c u) (mul _ T.2 d v)⟩
  simp only [map_add, map_smul, op_smul_eq_mul, Bop.len, e] at k l; rw [len_sup_eq _ _ _] at k
  obtain ⟨x, s, h⟩ := Shrinks.exists_le (a := val (ρ φ)) (X := (ρ φ).lattice) (Z := (ρ T).lattice ⊔ ball 0) le_rfl (by within)
  rw [← lattice_mul, ← lattice_one, lattice_le_sup₂_iff] at h
  obtain ⟨y, z, i, j, e⟩ := h
  exact ⟨x, y, s.mono (by linarith), i, by simpa [e]⟩

theorem _root_.SteinbergForms.Leaf.Shrinks.le_len_mul {x : Bop K} {ε} (h : Shrinks x ε) (a : Bop K) (t) : a.len t ≤ (a * x).len t + ε := by
  have := len_triangle a.lattice (a * x).lattice (ball t) (lattice_mul a x ▸ h.within.act (val a)) (lattice_within_ball ..)
  have k := (len_act_le (val a) _ _ h.within).trans h.len_le
  rw [← lattice_mul] at k; exact this.trans ((add_le_add_left k _).trans (add_comm ..).le)

end SteinbergForms.Leaf.Setting
