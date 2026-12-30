import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.SliceKernels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.RowFunctor

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Language Transport Filter Finset
open FormsAsCovers.Shear (tw)
open FormsAsCovers.Tests.Cox (IsomorphismClass ob ob_eq_ob_iff_nonempty_iso ext_ob_iff_isExt)
open Transport.Frame (irreg)
open Robustness.Hodge (IsPlain IsGauge Under scale factors reach imageCostMassFactor sliceCostConst quarter)
open Robustness.Ranks (side ofReal_side side_nonneg neg_le_irreg pos_le_irreg)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] {w : Axes.Form 𝒜} {E : 𝔸.Mod R} {h : G}

inductive Drops (p : 𝔸.Mod R → Prop) (h : G) (E : 𝔸.Mod R) : 𝔸.Mod R → ℝ → Prop
  | refl {X} : ob E = ob X → Drops p h E X 0
  | sub {X Y Z η} : Drops p h E Y η → IsExt X Y Z → p X → p Z → Drops p h E X (η + size h Z)
  | quot {X Y Z η} : Drops p h E Y η → IsExt X Y Z → p X → p Z → Drops p h E Z (η + size h X)

theorem Made.le {s t : Multiset (IsomorphismClass 𝔸 R)} {X} (m : Made IsomorphismClass.Ext s t X) {μ : 𝔸.Mod R → ℝ} (k : Rate.Fast.IsSemi μ) : μ X.out ≤ tot s (μ ·.out) + tot t (μ ·.out) := by
  induction m with
  | ext e _ _ a b => rw [tot_add, tot_add]; linarith [k.le_add e]
  | _ => simp [tot]

theorem kills_biprod {N Y : 𝔸.Mod R} (a : Kills w (𝟙 N.obj)) (b : Kills w (𝟙 Y.obj)) : Kills w (𝟙 (N ⊞ Y).obj) :=
  have key {X} (f : X ⟶ N ⊞ Y) (k : Kills w (𝟙 X.obj)) : f ≫ Shear.sec w.cen w.g _ = 0 := ObjectProperty.hom_ext _ (k.src (f := f.hom))
  have : Shear.sec w.cen w.g (N ⊞ Y) = 0 := biprod.hom_ext' _ _ ((key _ a).trans comp_zero.symm) ((key _ b).trans comp_zero.symm)
  kills_id.2 congr(($this).hom)

theorem exists_biprod (s : Multiset (𝔸.Mod R)) : ∃ Y O, IsZero O ∧ Made IsomorphismClass.Ext (s.map ob) {ob O} (ob Y) ∧ ∀ y : Axes.Form 𝒜, (∀ N ∈ s, Kills y (𝟙 N.obj)) → Kills y (𝟙 Y.obj) := by
  induction s using Multiset.induction with
  | empty => exact ⟨_, _, isZero_zero _, .bad _, fun _ _ => (FinPart.isZero_iff.1 (isZero_zero _)).eq_of_src ..⟩
  | cons N s ih =>
    obtain ⟨Y, O, z, m, k⟩ := ih
    refine ⟨N ⊞ Y, O, z, by simpa using Made.ext (ext_ob_iff_isExt.2 (.biprod N Y)) (.good _) m, fun y l => ?_⟩
    exact kills_biprod (l N (by simp)) (k y (Multiset.forall_mem_cons.1 l).2)

variable [NeZero r] [Algebra ℚ R] {A : Rich 𝔸}

theorem exists_plain (am : IsAmple A h) : ∃ σ : Stability (𝔸.Mod R), IsPlain am.axes A σ ∧ ∀ {X : 𝔸.Mod R} {η}, (∀ n ≤ (scale r).b₁.toNat, irreg X (n • h) ≤ η) →
    σ.mass (σ.lo (-(1 / 10)) X) ≤ (scale r).C * (#(Icc 0 (scale r).b₁) * η) ∧ σ.mass (σ.hi (1 / 10) X) ≤ (scale r).C * (#(Icc 0 (scale r).b₁) * η) := by
  obtain ⟨σ, st⟩ := (Grand.GradedComplexes.exists_standard r 0).choose_spec (scale r) (Nat.le_succ _) am.axes am.rich.regular R
  have us : Thick.IsUsual (scale r) σ := ⟨st, Nat.le_add_left ..⟩
  have sz (X : 𝔸.Mod R) : size am.axes.h X = ‖(switch am.axes).obj X‖ := (size_switch X).symm.trans (size_polar _)
  have up {g} (d : Dom A h g) : σ.Raises σ.toSlicing (tw am.axes R g).obj (1 / 10) := fun _ X b =>
    (am.rich.below us.mild d.1 ((st.turns_twist (n := -1) (by simpa using us.2)).below b)).of_iso (Shear.twAdd (by simp) X)
  have t := st.turns_U.mono (show (1 / 10 / 8 : ℝ) ≤ 1 / 80 by norm_num)
  have sum {J} {X : 𝔸.Mod R} {η} (l : ∀ n ≤ (scale r).b₁.toNat, side J X (n • h) ≤ η) :
      (scale r).C * (((switch am.axes).obj X).obj.hsum (scale r) J).toReal ≤ (scale r).C * (#(Icc 0 (scale r).b₁) * η) := by
    have e : ((switch am.axes).obj X).obj.hsum (scale r) J = ∑ n ∈ Icc 0 (scale r).b₁, .ofReal (side J X (n • h)) :=
      sum_congr rfl fun _ _ => (ofReal_side.trans (tsum_congr fun _ => (Same.homologyLength_large_obj ..).symm)).symm
    have := (scale r).one_le_C
    grw [e, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => side_nonneg, ENNReal.toReal_ofReal (sum_nonneg fun _ _ => side_nonneg),
      sum_le_card_nsmul _ _ η fun n m => ?_, nsmul_eq_mul]
    rw [mem_Icc] at m; lift n to ℕ using m.1
    simpa using l n (by omega)
  refine ⟨σ.comap (switch am.axes), ⟨am, ⟨fun _ _ b => t.below b, fun _ _ a => t.above a⟩, fun n b => (am.rich.below us.mild n b).of_iso (switchTw ..),
    fun d => ⟨fun _ _ b => (up d b).of_iso (switchTw ..), fun _ _ a => (Tests.Mods.lowers_of_raises (up d.neg) a).of_iso (switchTw ..)⟩,
    fun X => by rw [Stability.mass_comap]; exact sz X ▸ st.mass_le _, fun X => by rw [Stability.mass_comap]; exact sz X ▸ st.norm_le _,
    fun X => by rw [Stability.mass_comap]; exact st.mass_le_U _⟩, fun {X _} l => ⟨?_, ?_⟩⟩
  · have c := (σ.comap (switch am.axes)).cuts (-(1 / 10)) X
    rw [Stability.mass_comap, ← σ.mass_iso (Slicing.Cuts.loIso (σ := σ.toSlicing) ⟨c.1.map (switch am.axes), c.2, c.3⟩)]
    exact (st.mass_lo_le _).trans (sum fun n m => neg_le_irreg.trans (l n m))
  have c := (σ.comap (switch am.axes)).cuts (1 / 10) X
  rw [Stability.mass_comap, ← σ.mass_iso (Slicing.Cuts.hiIso (σ := σ.toSlicing) ⟨c.1.map (switch am.axes), c.2, c.3⟩)]
  exact (st.mass_hi_le _).trans (sum fun n m => pos_le_irreg.trans (l n m))

def power (r : ℕ) [NeZero r] : ℕ := factors r * 81

variable (A h E) in
def Shares (N : 𝔸.Mod R) : Prop := ∀ y : Axes.Form 𝒜, Dom A h y.g → Kills y (𝟙 E.obj) → Nil y N.obj

variable (A h w E) in
structure IsSplit (N : 𝔸.Mod R) (C m : ℝ) (start : ℕ := 1) : Prop where
  made : ∃ (s t : Multiset (𝔸.Mod R)) (O : _), IsZero O ∧ Made IsomorphismClass.Ext (s.map ob) (t.map ob) (ob E) ∧ Made IsomorphismClass.Ext (s.map ob) {ob O} (ob N) ∧
    (∀ X ∈ N ::ₘ s, Shares E h A X ∧ Kills (w ^ power r) (𝟙 X.obj)) ∧ (∀ X ∈ t, Shares E h A X) ∧ tot t (size h) ≤ C * m ∧ ∀ ⦃μ⦄, IsGauge h A μ → tot s μ ≤ C * μ E
  under : Under A h C N E
  drops {η : ℝ} : (∀ n ≤ (scale r).b₁.toNat, irreg E ((n + start) • h) ≤ η) → ∃ δ ≤ C * (η + m), Drops (Shares E h A) h E N δ

def sliceSum (r : ℕ) [NeZero r] : ℝ := (cost r 1 + 2) * cutConstantCost r ⊔ (2 * sliceCostConst r + (cost r 1 + 1) * (2 * cutConstantCost r)) ⊔
  (2 + imageCostMassFactor r) * (2 * (scale r).C ^ 2 * #(Icc 0 (scale r).b₁))

theorem sliceSum_nonneg : 0 ≤ sliceSum r := le_sup_of_le_left (le_sup_of_le_left (mul_nonneg (by linarith [cost_twist_constant_pos r 1]) cutConstantCost_nonneg))

theorem exists_sliced {m} (pos : 0 ≤ m) (am : IsAmple A h) (small : ∀ k ≤ power r, Dom A h (k • w.g))
    (bound : ∀ k ∈ range (factors r), ∀ n ∈ range (reach r + 1), rk w E (n • h + k • w.g) ≤ m) : ∃ N, IsSplit w E h A N (sliceSum r) m 0 := by
  obtain ⟨σ, f, ends⟩ := exists_plain (R := R) am
  obtain ⟨⟨k⟩, q, b, one⟩ := And.intro (nonempty_quarterKernelsImages pos am f (small _ (by unfold power; omega)) bound) ((eventually_between σ E).and (eventually_ge_atTop 1)).exists
  obtain ⟨N, I, e, kills, tiny, under, nil⟩ := k.exists_kernel am.nef fun j l => by rw [pow_g, smul_smul, mul_comm]; exact small _ (Nat.mul_le_mul_left _ l)
  have z := Slicing.isZero_lo.2 b.1; have := pi_gt_three; have := (scale r).one_le_C
  have c := σ.cuts_lo (by linarith : -(π / 4) ≤ π / 4) E
  have two : IsExt (quarter σ (-1) E) (σ.slice (-(π / 4)) (π / 4) E) (quarter σ 0 E) := by
    simpa [quarter] using (σ.cuts_slice (by linarith : -(π / 4) ≤ 0) (by linarith : 0 ≤ π / 4) E).1
  have made := made_lo σ k.ext one (s := (Ico (-q) (-1)).1.map k.N + {N}) (t := {σ.lo ((-q : ℤ) * (π / 4)) E} + (Ico (-q) (-1)).1.map k.I + {I}) (by
    simpa only [Multiset.map_add, Multiset.map_singleton, zero_add, add_zero] using Made.ext (ext_ob_iff_isExt.2 (σ.cuts_lo (by simp; linarith : (-1 : ℤ) * (π / 4) ≤ (1 : ℤ) * (π / 4)) E).1)
      (made_lo σ k.ext (neg_le_neg one) (s := 0) (t := {_}) (.bad _)) (.ext (ext_ob_iff_isExt.2 (by simpa using! e)) (.good (ob N)) (.bad (ob I))))
  obtain ⟨Y, O, zero, sum, dies⟩ := exists_biprod (((Ico (-q) (-1)).1 + (Ico 1 q).1).map k.N)
  rw [ob_eq_ob_iff_nonempty_iso.2 ⟨b.2.loIso⟩, add_comm _ ({N} : Multiset _), add_assoc ({N} : Multiset _), ← Multiset.map_add] at made
  have both := Made.ext (ext_ob_iff_isExt.2 (.biprod N Y)) (.good _) sum
  have like {X} (l : Robustness.Hodge.Like A h h X E) : Shares E h A X := fun _ d k => Tests.Mods.nil_of_kills (l.kills d k)
  have mid : Shares E h A (σ.slice (-(π / 4)) (π / 4) E) := fun y d x => (Tests.Mods.nilClass y).fin.ext₂ two (like (f.like_slice ..) y d x) (like (f.like_slice ..) y d x)
  have sN : Shares E h A N := fun y d x => (Tests.Mods.nilClass y).fin.ext₁ e (mid y d x) (nil y d x)
  have sY : Shares E h A Y := fun y d x => Tests.Mods.nil_of_kills (dies y (Multiset.forall_mem_map_iff.2 fun j _ => (k.like j).1.kills d x))
  have sS : Shares E h A (N ⊞ Y) := fun y d x => (Tests.Mods.nilClass y).fin.ext₂ (.biprod N Y) (sN y d x) (sY y d x)
  have rest {μ} (s : Rate.Fast.IsSemi μ) : μ Y ≤ ∑ j ∈ Ico (-q) (-1), μ (k.N j) + ∑ j ∈ Ico 1 q, μ (k.N j) := by
    simpa only [tot_map, tot_one, tot_add, s.iso (Tests.Cox.outIso _), s.iso zero.isoZero, s.zero, add_zero] using! sum.le s
  have gauge {μ} (g : IsGauge h A μ) : μ N + (∑ j ∈ Ico (-q) (-1), μ (k.N j) + ∑ j ∈ Ico 1 q, μ (k.N j)) ≤ sliceSum r * μ E := by
    have := g.semi.nonneg E
    grw [sliceSum, ← le_sup_left, ← le_sup_right, g.semi.le₁ e, g.semi.le_add two, (f.under_slice ..).2 g, (f.under_slice ..).2 g, under.2 g, k.gauge _ g, k.gauge _ g]; linarith
  rw [← pow_mul] at kills
  have more (j) : Kills (w ^ power r) (𝟙 (k.N j).obj) := (k.kills j).of_dvd (pow_dvd_pow _ (by unfold power; omega))
  refine ⟨N ⊞ Y, ⟨N ::ₘ ((Ico (-q) (-1)).1 + (Ico 1 q).1).map k.N, _, O, zero, Multiset.singleton_add N _ ▸ made, by simpa only [Multiset.singleton_add, Multiset.map_cons, zero_add] using both,
    Multiset.forall_mem_cons.2 ⟨⟨sS, kills_biprod kills (dies _ (Multiset.forall_mem_map_iff.2 fun j _ => more j))⟩,
    (Multiset.forall_mem_cons (p := fun X => Shares E h A X ∧ Kills (w ^ power r) (𝟙 X.obj))).2
      ⟨⟨sN, kills⟩, Multiset.forall_mem_map_iff.2 fun j _ => ⟨like (k.like j).1, more j⟩⟩⟩, fun X m => ?_, ?_, fun μ g => ?_⟩,
    ⟨sliceSum_nonneg, fun μ g => by grw [g.semi.le_add (.biprod N Y), rest g.semi, gauge g]⟩, fun {η} reg => ⟨_, ?_,
      ((((Drops.refl rfl).sub (σ.isExt (π / 4) E) (like (f.like_lo ..)) fun y d x => (Tests.Mods.nilClass y).fin.ext₃ (σ.isExt ..) (like (f.like_lo ..) y d x) (like .refl y d x)).quot c.1
        (like (f.like_lo ..)) mid).sub e sN nil).quot (IsExt.biprod N Y).inv (fun y d x => (Tests.Mods.nilClass y).fin.ext₁ (IsExt.biprod N Y).inv (sN y d x) (sS y d x)) sS⟩⟩
  · simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_map] at m
    obtain ((rfl | ⟨j, -, rfl⟩) | rfl) | ⟨j, -, rfl⟩ := m
    exacts [like (.zero z), like (k.like j).2, nil, like (k.like j).2]
  · simp only [tot_add, tot_one, tot_map, (isSize_size h).iso z.isoZero, (isSize_size h).zero]
    grw [sliceSum, ← le_sup_left, ← le_sup_left]
    have le (J : Finset ℤ) : tot J.1 (size h <| k.I ·) ≤ cutConstantCost r * m := k.small J
    linarith [le (Ico (-q) (-1)), le (Ico 1 q)]
  · simpa only [← Multiset.singleton_add, tot_add, tot_one, tot_map] using! gauge g
  have lo := ((σ.mass_iso (σ.loLoIso (by linarith : -(π / 4) ≤ -(1 / 10)) E)).ge.trans (σ.mass_lo_le ..)).trans (ends reg).1
  have hi := ((σ.mass_iso (σ.hiHiIso (by linarith : 1 / 10 ≤ π / 4) E)).ge.trans (σ.mass_hi_le ..)).trans (ends reg).2
  have h₁ := mass_quarterKernelsImages σ E (neg_le_neg one); have h₂ := mass_quarterKernelsImages σ E one
  rw [σ.mass_zero z, zero_add, Int.cast_neg, Int.cast_one, neg_one_mul] at h₁
  rw [σ.mass_iso b.2.loIso, Int.cast_one, one_mul, σ.mass_cuts (σ.cuts (π / 4) E), add_right_inj] at h₂
  have : 0 ≤ imageCostMassFactor r := (f.exists_kernel (y := w ^ factors r) (small _ (by unfold power; omega)) (σ.between_slice 0 _ E)).choose_spec.choose_spec.2.2.2.2.1.1
  have le (J) : ∑ j ∈ J, size h (k.N j) ≤ (1 + imageCostMassFactor r) * ((scale r).C * ∑ j ∈ J, σ.mass (quarter σ j E)) := by
    rw [mul_sum, mul_sum]; exact sum_le_sum fun j _ => (k.le j).trans (by gcongr; exact f.le_mass _)
  have mass (X) : size h X ≤ _ := f.le_mass X
  have := (Frame.irreg_nonneg ..).trans (reg 0 (by simp))
  grw [(isSize_size h).shift, rest (isSize_size h).1, le, le, ← h₁, ← h₂, tiny, mass, mass, lo, hi, mul_add (sliceSum r)]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right le_sup_right this) (mul_le_mul_of_nonneg_right (le_sup_left.trans le_sup_left) pos))
  linarith [mul_nonneg (cutConstantCost_nonneg (r := r)) pos]

def splitCostConstant (r : ℕ) [NeZero r] : ℝ := cost r 1 * (sliceSum r * (1 + cost r 1))

theorem splitCostConstant_nonneg : 0 ≤ splitCostConstant r := by have := cost_twist_constant_pos r 1; have := sliceSum_nonneg (r := r); unfold splitCostConstant; positivity

omit [NeZero r] [Algebra ℚ R] in
theorem rk_eq (g) : rk w E g = (Tests.Mods.row E g + Tests.Mods.row E (g + w.g) - lossAt g (g + w.g) w.x E) / 2 :=
  hasSum_rk.unique (by simpa [isoError_eq] using (((hasSum_row E g).add (hasSum_row E (g + w.g))).sub (hasSum_lossAt g (g + w.g) w.x E)).div_const 2)

theorem exists_isSplit {m} (pos : 0 ≤ m) (am : IsAmple A h) (small : ∀ k ≤ power r, Dom A h (k • w.g))
    (bound : ∀ k ∈ range (factors r), ∀ n ∈ range (reach r + 1 + 1), rk w E (n • h + k • w.g) ≤ m) : ∃ N, IsSplit w E h A N (splitCostConstant r) m := by
  obtain ⟨N, ⟨s, t, O, z, x, y, good, bad, tiny, gauge⟩, under, drops⟩ := exists_sliced (E := (tw 𝔸 R h).obj E) pos am small fun k a n b =>
    le_of_eq_of_le (by simp only [rk_eq, lossAt_tw, Tests.Mods.row_tw, succ_nsmul, add_right_comm _ _ h]) (bound k a (n + 1) (by simpa using b))
  let T := (tw 𝔸 R (-h)).obj
  have := cost_twist_constant_pos r 1; have := sliceSum_nonneg (r := r); have d : Dom A ((1 : ℝ) • h) h := (Dom.refl am.nef).congr
  have back : ob E = ob (T ((tw 𝔸 R h).obj E)) := ob_eq_ob_iff_nonempty_iso.2 ⟨(Shear.twAdd (add_neg_cancel h) E ≪≫ Shear.twZero rfl E).symm⟩
  have le {μ g} (k : IsGauge h A μ) (d : Dom A ((1 : ℝ) • h) g) (X) : μ ((tw 𝔸 R g).obj X) ≤ cost r 1 * μ X := by
    cases k with
    | size => exact size_tw am.nef d _
    | loss s p => exact (add_le_add (loss_tw am.nef d ..) (mul_le_mul_of_nonneg_left (size_tw am.nef d _) p)).trans_eq (by ring)
  have made {s t : Multiset _} {X} (k : Made IsomorphismClass.Ext (s.map ob) (t.map ob) (ob X)) : Made IsomorphismClass.Ext ((s.map T).map ob) ((t.map T).map ob) (ob (T X)) := by
    simpa [Tests.Cox.twist_isoClass] using! k.map (IsomorphismClass.twist (-h)) fun _ _ _ => ext_twist _
  have kills {y g} {X : 𝔸.Mod R} (k : Kills y (𝟙 X.obj)) := annihilates_ob_iff.1 (Tests.Cox.twist_isoClass (g := g) (M := X) ▸ (annihilates_ob_iff.2 k).twist g :)
  have shares {X} (k : Shares ((tw 𝔸 R h).obj E) h A X) : Shares E h A (T X) := fun y d x => nil_iff.2 ((nil_iff.1 (k y d (kills x))).imp fun _ => kills)
  have more {a b} (p : 0 ≤ b) (l : a ≤ b ∨ a ≤ cost r 1 * b) : cost r 1 * (sliceSum r * a) ≤ splitCostConstant r * b := by
    rw [splitCostConstant, mul_assoc, mul_assoc]; gcongr; obtain l | l := l <;> nlinarith
  refine ⟨T N, ⟨s.map T, t.map T, T O, (tw 𝔸 R (-h)).map_isZero z, back ▸ made x, made (t := {O}) y, ?_, Multiset.forall_mem_map_iff.2 (shares <| bad · ·), ?_, fun μ g => ?_⟩,
    ⟨splitCostConstant_nonneg, fun μ g => by grw [le g d.neg, under.2 g, more (g.semi.nonneg E) (.inr (le g d E))]⟩, fun {η} reg => ?_⟩
  · rw [← Multiset.map_cons]; exact Multiset.forall_mem_map_iff.2 fun X m => (good X m).imp shares kills
  · grw [tot_map, tot_le_mul fun X _ => le .size d.neg X, tiny, more pos (.inl le_rfl)]
  · grw [tot_map, tot_le_mul fun X _ => le g d.neg X, gauge g, more (g.semi.nonneg E) (.inr (le g d E))]
  obtain ⟨δ, l, k⟩ := drops fun n m => le_of_eq_of_le (congrArg₂ (· - ·) ((Tests.Mods.row_tw ..).trans (congrArg _ (succ_nsmul ..).symm))
    (len_congr (Robustness.Ranks.exists_twist E (succ_nsmul h n).symm).choose)) (reg n m)
  suffices ∃ ε ≤ cost r 1 * δ, Drops (Shares E h A) h E (T N) ε from
    this.imp fun _ => .imp_left fun x => by grw [x, l, more (add_nonneg ((Frame.irreg_nonneg ..).trans (reg 0 (by simp))) pos) (.inl le_rfl)]
  clear l y good under drops
  induction k with
  | refl e => exact ⟨0, by simp, .refl (back.trans (ob_eq_ob_iff_nonempty_iso.2 ((ob_eq_ob_iff_nonempty_iso.1 e).map (tw 𝔸 R (-h)).mapIso)))⟩
  | sub _ t x y ih => obtain ⟨_, l, k⟩ := ih; exact ⟨_, by grw [l, le .size d.neg, mul_add], k.sub (t.map (tw 𝔸 R (-h))) (shares x) (shares y)⟩
  | quot _ t x y ih => obtain ⟨_, l, k⟩ := ih; exact ⟨_, by grw [l, le .size d.neg, mul_add], k.quot (t.map (tw 𝔸 R (-h))) (shares x) (shares y)⟩

end FormsAsCovers.Summit.Fibres.Finer
