import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.NearbySubquotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.TwistLipschitz
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.NearlyRegularModule
import Gln.GaussianModel.Ramanujan.LengthCategory.CauchyUltraproductComplete

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Inner
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology QuaternionForms Hodge Set
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open scoped ENNReal

open Limits
open Ranks (koszulHomologyLength₃)
open _root_.FormsAsCovers.Summit.Transport.Frame (irreg irreg_nonneg)

variable {P ι : Type} [Divisors P] {d K N : ℕ} {X : Summit.Model P d} {η ε m : ℝ} {𝒰 : Ultrafilter ι}

namespace Cover
variable (C : Cover X)

abbrev Mod := GrMod (C.Y.all.deg C.H) (GenericFibreTheory.Rational.Spaces C.Fᵐᵒᵖ)

def Spans (M : C.Mod) (Q : C.Cx) (S : Set (Deg C.H)) (ε : ℝ) : Prop :=
  ∃ (T : C.Mod) (u : T ⟶ M) (v : T ⟶ coh 0 Q), ∀ c ∈ S, isoError (u.app c) + isoError (v.app c) + irreg Q c ≤ ε

def served {h} (am : IsAmple C.A h) (k N : ℕ) (M : C.Mod) (m ε : ℝ) : Set (Deg C.H) :=
  {c | c ∈ C.A.nef ∧ k • h - c ∈ C.A.nef ∧ ∀ n ≤ N, koszulHomologyLength₃ am.axes M (c + n • h) ≤ ε ∧ len (M.obj (c + n • h)) ≤ m}

variable {C}

theorem Spans.twist {M Q S} (h : C.Spans M Q S ε) (g) : C.Spans (M.twist g) ((Shear.tw _ _ g).obj Q) {c | c + g ∈ S} ε := by
  obtain ⟨T, u, v, k⟩ := h
  obtain ⟨e⟩ : Nonempty (coh 0 ((Shear.tw _ _ g).obj Q) ≅ (coh 0 Q).twist g) := Rate.Fast.rows_tw 0 g Q
  refine ⟨T.twist g, (GrMod.twistF _ _ g).map u, (GrMod.twistF _ _ g).map v ≫ e.inv, fun c m => le_of_eq_of_le ?_ (k _ m)⟩
  rw [Frame.irreg_tw]
  exact congrArg (_ + · + _) (isoError_comp_iso (v.app (c + g)) ((GrMod.eval _ _ c).mapIso e).inv)

theorem len_le_rank (R : Sub (C.Y.all.deg C.H) C.φ) {s g} (u : s ∈ injective C.Y C.H) (mem : s ∈ C.Y.all.deg C.H g) (D) :
    len ((C.Γ.sp R).obj (D + g)) ≤ rank ((C.Γ.sp R).act D (D + g) s) + (dim (C.Γ.row (D + g)) ⊥ - dim (C.Γ.row D) ⊥) := by
  replace mem : s ∈ C.Y.all.deg C.H (D + g - D) := by simpa
  have l := Submodule.map_le_iff_le_comap.2 (C.Γ.stable mem)
  have f := fin_of_le (C.finite _) l
  have e := dim_sup f (C.finite (D + g)) ⊥
  have r : rank ((C.Γ.sp R).act D (D + g) s) = dim ((C.Γ.row D).map (C.φ s)) (R.row (D + g)) := C.finite.rank_act mem
  have i : dim ((C.Γ.row D).map (C.φ s)) (.map (C.φ s) ⊥) = dim (C.Γ.row D) ⊥ := congrArg _ <| Rk.map_eq (by
    obtain ⟨_, _, m, u, rfl⟩ := u
    rw [C.eq, Tests.Filtration.value_of m]; exact ((Module.End.isUnit_iff _).1 (u.map C.ρ)).1) _ _
  rw [sup_of_le_right l, sup_bot_eq] at e
  rw [Submodule.map_bot] at i
  linarith [length_subquotient_eq_dim (R := R) (D := D + g) C.finite, (lies_dim (C.finite (D + g)) _).between f (.refl (U := R.row (D + g)))]

end Cover

variable {C : ι → Cover X} {Z : ∀ i, Set (Form ((C i).Y.all.deg (C i).H))} {h : ∀ i, Deg (C i).H} {am : ∀ i, IsAmple (C i).A (h i)} {M M' : ∀ i, (C i).Mod}
  {σ : (∀ i, (C i).Mod) → ℝ} {t : ∀ i, (C i).Cx → ℝ} {Q : ∀ i, (C i).Cx}

variable (𝒰 N h M) in
def Bounded : Prop := ∃ m, ∀ᶠ i in 𝒰, ∀ n ∈ Finset.Icc 1 N, len ((M i).obj (n • h i)) ≤ m

theorem Bounded.isFit_of_bounded (b : Bounded N 𝒰 h M) : Ranks.IsFit 𝒰 (L := fun i => (C i).stage (Z i) (am i)) N M := b.imp fun _ k => k.mono fun _ k n m => ⟨k n m, nofun⟩

theorem bounded_iff (f : ∀ i, M i ⟶ M' i) (l : ∀ᶠ i in 𝒰, ∀ n ∈ Finset.Icc 1 N, isoError ((f i).app (n • h i)) ≤ ε) : Bounded N 𝒰 h M ↔ Bounded N 𝒰 h M' := by
  constructor <;> exact fun ⟨m, k⟩ => ⟨m + ε, (k.and l).mono fun i k n m => by linarith [k.1 n m, k.2 n m, abs_le.1 (abs_len_sub_le ((f i).app (n • h i)))]⟩

theorem rank_map (r : Ranks.IsRank 𝒰 (L := fun i => (C i).stage (Z i) (am i)) N σ) (f : ∀ i, M i ⟶ M' i)
    (l : ∀ᶠ i in 𝒰, ∀ n ∈ Finset.Icc 1 N, isoError ((f i).app (n • h i)) ≤ ε) (b : Bounded N 𝒰 h M) : |σ M - σ M'| ≤ N * (N * ε) :=
  r.near f b.isFit_of_bounded ((bounded_iff f l).1 b).isFit_of_bounded (l.mono fun _ k => (Finset.sum_le_card_nsmul _ _ _ k).trans (by simp))

theorem rank_spans {S : ∀ i, Set (Deg (C i).H)} (r : Ranks.Extends 𝒰 (L := fun i => (C i).stage (Z i) (am i)) N t σ) (deep : HasDeepSizeBound 𝒰 h Q) (b : Bounded N 𝒰 h M) (pos : 0 < ε)
    (k : ∀ᶠ i in 𝒰, Member C Z i (Q i) ∧ (C i).Spans (M i) (Q i) (S i) ε ∧ ∀ n ∈ Finset.Icc 1 N, n • h i ∈ S i) : ∀ᶠ i in 𝒰, |σ M - t i (Q i)| ≤ (3 * N ^ 2 + 1) * ε := by
  have some i : ∃ (T : (C i).Mod) (u : T ⟶ M i) (v : T ⟶ coh 0 (Q i)), (C i).Spans (M i) (Q i) (S i) ε → ∀ c ∈ S i, isoError (u.app c) + isoError (v.app c) + irreg (Q i) c ≤ ε := by
    by_cases s : (C i).Spans (M i) (Q i) (S i) ε
    exacts [let ⟨_, u, v, k⟩ := s; ⟨_, u, v, fun _ => k⟩, ⟨M i, 0, 0, s.elim⟩]
  choose T u v near using some
  replace near : ∀ᶠ i in 𝒰, ∀ n ∈ Finset.Icc 1 N, isoError ((u i).app (n • h i)) ≤ ε ∧ isoError ((v i).app (n • h i)) ≤ ε ∧ irreg (Q i) (n • h i) ≤ ε := k.mono fun i k n m => by
    refine ⟨?_, ?_, ?_⟩ <;> linarith [near i k.2.1 _ (k.2.2 n m), isoError_nonneg ((u i).app (n • h i)), isoError_nonneg ((v i).app (n • h i)), irreg_nonneg (Q i) (n • h i)]
  have x := near.mono fun _ k n m => (k n m).1
  have c := (bounded_iff u x).2 b
  have one := abs_le.1 (rank_map r.1 u x c)
  have two := abs_le.1 (rank_map r.1 v (near.mono fun _ k n m => (k n m).2.1) c)
  filter_upwards [near, r.rows (Q := Q) (fun ε p => (deep ε p).mono fun _ g => (k.mono fun i k => (member_iff (am i)).2 k.1).and g) pos] with i near e
  have s := mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun n m => (near n m).2.2) N.cast_nonneg
  replace e : |σ (fun i => coh 0 (Q i)) - t i (Q i)| ≤ N * (N * ε) + ε := e.trans (add_le_add_left (s.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])) _)
  rw [abs_le] at e ⊢; constructor <;> linarith

variable (X) in
theorem exists_sheaf [NeZero d] (k : ℕ) : ∃ N > 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Cover X} {Z K Δ t} {h : ∀ i, Deg (C i).H} {c m ε : ℝ} (am : ∀ i, IsAmple (C i).A (h i))
    (R : ∀ i, Sub ((C i).Y.all.deg (C i).H) (C i).φ), IsTestCompatible 𝒰 C Z K Δ t → N ≤ K → (∀ i, (C i).Rel ≤ R i) →
    (∀ᶠ i in 𝒰, h i - (C i).p ∈ (C i).A.nef ∧ Dom (C i).A (c • (C i).p) (h i) ∧ ∀ n ≤ d, (n + 1) • h i ∈ (C i).served (am i) k N ((C i).Γ.sp (R i)) m ε) →
    ∃ Q, HasDeepSizeBound 𝒰 h Q ∧ ∀ᶠ i in 𝒰, Member C Z i (Q i) ∧ size (h i) (Q i) ≤ cost d 1 * ((d + 1) * (m + N * ε)) ∧
      (C i).Spans ((C i).Γ.sp (R i)) (Q i) ((C i).served (am i) k N ((C i).Γ.sp (R i)) m ε) (N * ε) := by
  obtain ⟨N, N0, round⟩ := ((eventually_gt_atTop 0).and (Ranks.exists_bare d k)).exists
  refine ⟨N, N0, fun {_ 𝒰 C Z K _ _ h c m ε} am R test large le good => ?_⟩
  choose Q bare using fun i => round ((C i).stage (Z i) (am i)) (am i).axes rfl ((C i).Γ.sp (R i))
  have c0 : 0 < max c 1 := by positivity
  replace good := good.mono fun i g => And.intro g.1 (And.intro (g.2.1.of_le (C i).ample.nef (le_max_left c 1)) g.2.2)
  generalize max c 1 = c at c0 good
  obtain ⟨b, b0, grows⟩ := test.grows (N * c) (by positivity)
  have key : ∀ᶠ i in 𝒰, (∀ D ∈ ((C i).stage (Z i) (am i)).window N, len (((C i).Γ.sp (R i)).obj D) ≤ b) ∧
      ∀ θ ∈ Icc 0 1, ((C i).stage (Z i) (am i)).Covers N ((C i).Γ.sp (R i)) θ (b * c * θ) := by
    filter_upwards [good, grows] with i good grows
    have w : (C i).InNefDegreeRange 0 c (h i) := ⟨by simpa using (am i).nef, good.2.1.2⟩
    have win {D : Deg (C i).H} (m : D - h i ∈ (C i).A.nef ∧ N • h i - D ∈ (C i).A.nef) : (C i).InNefDegreeRange 0 (N * c) D :=
      ⟨by simpa using add_mem m.1 (am i).nef, by convert add_mem m.2 (nsmul_mem w.2 N) using 1; module⟩
    refine ⟨fun D m => (Cover.length_subquotient_eq_dim (C i).finite).trans_le ((ENNReal.toReal_mono ((C i).finite D) (Rk.anti_right bot_le)).trans (grows (win m)).1),
      fun θ l s u mem D m _ => (Cover.len_le_rank (R i) u mem D).trans (add_le_add_right (sub_le_iff_le_add'.2 ?_) _)⟩
    exact ((grows (win m)).2 (θ * c) ⟨mul_nonneg l.1 c0.le, mul_le_mul_of_nonneg_right (l.2.trans (mod_cast N0)) c0.le⟩ (w.smul l.1).mono).trans_eq (by unfold dim; ring)
  have lim (x : ℝ) {ε} (p : 0 < ε) := Eventually.and (Ioo_mem_nhdsGT one_pos)
    ((((continuous_const_mul x).tendsto' 0 0 (by simp)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually_le_const p)
  refine ⟨Q, fun ε p => (lim (N * (b * c + 2 * b)) p).mono fun θ ⟨l, small⟩ => key.mono fun i ⟨bound, covers⟩ => ?_, ?_⟩
  · have θ0 := l.1
    exact (add_le_add ((bare i).thin_le bound (Ioo_subset_Icc_self l) (by positivity) (covers θ (Ioo_subset_Icc_self l)))
      (mul_le_mul_of_nonneg_left ((bare i).size bound) θ0.le)).trans (by linarith)
  filter_upwards [key, good, test.kills] with i ⟨bound, covers⟩ ⟨nef, _, ray⟩ kills
  obtain ⟨T, u, v, near⟩ := (bare i).near
  have spans D (s : D ∈ (C i).served (am i) k N ((C i).Γ.sp (R i)) m ε) : isoError (u.app D) + isoError (v.app D) + irreg (Q i) D ≤ N * ε := by
    obtain ⟨_, e⟩ := near D s.1 s.2.1
    rw [isoError_of_isIso, zero_add]
    exact e ε fun n l => ⟨le_of_eq_of_le (congrArg _ (by change (n + 1) • h i = _; module)) ((ray 0 zero_le).2.2 n l.le).1, (s.2.2 n l.le).1⟩
  refine ⟨(member_iff (am i)).1 ((bare i).has bound rfl ⟨fun y m => ?_, nofun⟩ (fun y m n _ => ?_) fun ε p => (lim (b * c) p).mono fun θ ⟨l, small⟩ s u mem D m n =>
    (covers θ (Ioo_subset_Icc_self l) s u mem D m n).trans (add_le_add_right small _)), ?_, _, u, v, spans⟩
  · exact (((Dom.of_nef (C i).ample.nef nef).smul (by positivity)).trans (kills y m).1).of_le (am i).nef (by gcongr)
  · exact rank_eq_zero_iff.1 (((C i).finite.rank_act (by simpa using y.mem)).trans 
      (congrArg ENNReal.toReal (Rk.eq_zero ((Submodule.map_le_iff_le_comap.2 ((kills y m).2 _)).trans (le i _)))))
  rw [← (isSize_size (h i)).iso (Shear.twAdd (add_neg_cancel (h i)) (Q i) ≪≫ Shear.twZero rfl _)]
  refine (size_tw (am i).nef (K := 1) (Dom.refl (am i).nef).neg.congr _).trans (mul_le_mul_of_nonneg_left ?_ (cost_twist_constant_pos ..).le)
  rw [size_eq_sum]
  refine (Finset.sum_le_card_nsmul _ _ (m + N * ε) fun n l => ?_).trans_eq (by simp [mul_add])
  specialize ray n (Finset.mem_range_succ_iff.1 l)
  have short := (ray.2.2 0 zero_le).2
  have e := spans _ ray
  rw [zero_smul, add_zero] at short
  rw [Tests.Mods.row_tw, ← succ_nsmul]
  unfold Frame.irreg at e
  linarith [abs_le.1 (abs_len_sub_le (u.app ((n + 1) • h i))), abs_le.1 (abs_len_sub_le (v.app ((n + 1) • h i)))]

end FormsAsCovers.Summit.Robustness.Inner
