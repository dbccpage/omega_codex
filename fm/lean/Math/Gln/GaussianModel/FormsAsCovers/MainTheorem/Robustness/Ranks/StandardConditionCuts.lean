import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.RowFunctor
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.LowPart
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.Cuts

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp coneCongr coneMap coneObj Low)
open RamanujanBound.Lines (BoxCohomologyVanishesBelow BoxCohomologyVanishesAbove mem_box)
open Real
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {X Q : 𝔸.Mod R} {Y : 𝔸.Large R} {c g h : G} {θ η : ℝ} {n j : ℤ}

theorem above_tw (up : ∀ {θ X}, σ.below θ X → σ.below θ ((tw 𝔸 R g).obj X)) (x : σ.above θ X) : σ.above θ ((tw 𝔸 R (-g)).obj X) :=
  σ.above_iff.2 fun _ b => (Perp.map_iff (tw 𝔸 R g)).1 ((up b).perp (x.of_iso (Shear.twAdd (neg_add_cancel g) X ≪≫ Shear.twZero rfl X).symm))

theorem boxGE_mono {V : (lines r).Large R} {c : ℤ} (v : BoxCohomologyVanishesBelow c j V) (l : n ≤ c) : BoxCohomologyVanishesBelow n j V := by
  suffices ∀ (k : ℕ) (a : Fin r → ℤ), (∀ i, a i ≤ c + 1) → ∑ i, (c + 1 - a i) < k → ∀ n < j, V.hl a n = 0 from
    fun a m => this _ a (fun i => by have := mem_box.1 m i; omega) (Int.lt_add_one_of_le (Int.self_le_toNat _) : _ < ((_ + 1 : ℕ) : ℤ))
  intro k
  induction k with
  | zero => exact fun a l s => absurd s (sum_nonneg fun i _ => sub_nonneg.2 (l i)).not_gt
  | succ k ih =>
    intro a l s n p
    by_cases! m : ∀ i, c ≤ a i
    · exact v a (mem_box.2 fun i => by have := l i; have := m i; omega) n p
    obtain ⟨i, m⟩ := m
    have z (d : ℤ) (u : 1 ≤ d) (v : d ≤ 2) := ih (a + Pi.single i d) (fun k => by have := l k; by_cases e : k = i <;> simp [e] <;> omega)
      (by simp only [Pi.add_apply, ← sub_sub, sum_sub_distrib (g := Pi.single i d), Finset.sum_pi_single', mem_univ, ite_true]; omega)
    have := Lines.Box.cohomologyLength_sub_single_le V i (a + Pi.single i 1) n
    rw [add_sub_cancel_right, add_assoc a, ← Pi.single_add, z 1 le_rfl one_le_two n p, z (1 + 1) one_le_two le_rfl (n + -1) (by omega)] at this
    simpa

variable [NeZero r] {s : Scale r}

theorem arg_lt {w : ℂ} (re : Scale.half r s.ε * (s.v + 1) ≤ w.re) (im : w.im = s.point.im) : r * w.arg < s.ε / 8 := by
  have e := s.pos
  have p : 0 < w.re := lt_of_lt_of_le (by unfold Scale.half; positivity) re
  have l := le_tan (Complex.arg_nonneg_iff.2 (im ▸ s.point.im_pos.le)) (Complex.arg_lt_pi_div_two_iff.2 (.inl p))
  have h : 512 * r * (r + 1) / s.ε ^ 2 < Scale.half r s.ε := by simpa [Scale.half] using Nat.lt_floor_add_one _
  replace re := (mul_lt_mul_of_pos_right h (by positivity)).trans_le re
  grw [l, Complex.tan_arg, im, ← mul_div_assoc, div_lt_iff₀ p]
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left re (by positivity))
  show r * (64 * (r + 1) * (s.v + 1) / s.ε) = _
  field_simp; ring

theorem homologyLength_eq_zero_of_U_obj (z : ((𝔸.U R).obj Y).hl (fun _ => n) j = 0) : Y.hl (n • 𝔸.h) j = 0 := by
  simpa using (cohomologyLength_le_up ((𝔸.toSpace.push R).obj Y) n j).trans z.le

theorem lines_left {L : (lines r).Mod R} (a : (s.lines R).above (1 / 20) L) (l : n ≤ s.b₀) (p : j < 1) : L.obj.hl (fun _ => n) j = 0 :=
  Lines.boxCohomologyVanishesBelow_of_above (c := n) (j := 1) a (by
    push_cast; linarith [s.le, arg_lt (s := s) (w := s.point - n) (by simp [Scale.point]; linarith [Int.cast_le (R := ℝ).2 l]) (by simp)]) _ (by simp [mem_box]) j p

section
variable (st : Standard s σ)
include st

theorem low_left (a : Low s σ Y) (l : n ≤ s.b₀) (p : j < 1) : (cone a.i).hl (n • 𝔸.h) j = 0 := by
  have := s.le; have := pi_gt_three
  obtain ⟨L, V, i, q, t, -, ge, -⟩ := exists_sections s a.neg a.fin
  obtain ⟨k, e, -⟩ := Blur.Letters.exists_compare st a t ge
  exact homologyLength_eq_zero_of_U_obj (zero₂ ((ext_comp e).of_iso (coneObj k) (coneMap ..) t.coneIso)
    (lines_left (Descent.above_cone (A := (FinPart.map (𝔸.U R)).obj a.A) e ((s.upper_of_box ge).of_iso t.coneIso.symm) (a.lines.mono.of_iso (coneMap ..).symm)) l p)
    (boxGE_mono ge (l.trans s.le_far) _ (by simp [mem_box]) j p))

theorem near_standard (x : Descent.Tame s X.obj) (q : Descent.Tame s Q.obj) (f : X ⟶ Q) (pos : 0 ≤ η) (near : Descent.Near s f.hom η) :
    ∃ t ∈ Set.Icc (2 / 5 : ℝ) (3 / 5), ∀ {O W} {i : O ⟶ X} {p : X ⟶ W}, σ.IsCut t i p → σ.mass (cone (i ≫ f)) ≤ 496 * s.C ^ 5 * η + σ.mass (σ.hi (1 / 10) Q) := by
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := And.intro (x.nonempty_low st) (q.nonempty_low st)
  have := s.one_le_C
  have le := Low.mass_lo_le st a b pos near
  obtain ⟨t, m, small⟩ : ∃ t ∈ Set.Icc (2 / 5 : ℝ) (3 / 5), σ.mass (cone (σ.loMap t (a.map b f.hom))) ≤ 496 * s.C ^ 5 * η := by
    obtain rfl | pos := pos.eq_or_lt
    · obtain ⟨_, g, e, k⟩ := Descent.exists_low σ (a.map b f.hom) (3 / 4)
      have := (tri_cone g).isIso_left.2 (σ.isZero_of_mass (by linarith))
      exact ⟨1 / 2, by norm_num, by rw [k _ (by norm_num), mul_zero]; exact (σ.mass_zero ((tri_cone _).isIso_left.1 ((σ.loFunctor _).map_isIso g))).le⟩
    · exact (Descent.exists_low_cut σ (fun _ : Unit => a.map b f.hom) (fun _ => by positivity) fun _ => le).imp fun t k => ⟨k.1, (k.2 ()).trans (by simp; linarith)⟩
  have cut {X : 𝔸.Mod R} (a : Low s σ X.obj) : σ.IsCut t (σ.loι t a.A ≫ (⟨a.i⟩ : a.A ⟶ X)) (toCone _) :=
    ⟨tri_cone _, σ.below_lo .., (ext_comp rfl).above₂ ((σ.above_hi ..).of_iso (σ.isTri ..).coneIso.symm)
      ((Slicing.upper_obj.1 (a.upper.of_iso (coneObj (⟨a.i⟩ : a.A ⟶ X)))).mono (by linarith [m.2]))⟩
  refine ⟨t, m, fun {O W i p} c => ?_⟩
  obtain ⟨e, k⟩ := (cut a).unique_lo c
  have x := σ.isNorm.le_add (ext_comp (f := σ.loMap t (a.map b f.hom)) (g := σ.loι t b.A ≫ (⟨b.i⟩ : b.A ⟶ Q)) (h := e.hom ≫ i ≫ f)
    (by rw [reassoc_of% k, Slicing.loMap_ι_assoc]; exact _ ≫= ObjectProperty.hom_ext _ (a.map_i b _)))
  linarith [σ.mass_iso (coneCongr (f := e.hom ≫ i ≫ f) (f' := i ≫ f) e (.refl _) (by simp)), σ.mass_iso (cut b).cuts.hiIso,
    σ.antitone_mass_hi Q (show 1 / 10 ≤ t by linarith [m.1])]

end

variable [Module ℝ G] (A : Rich 𝔸)

structure IsRange (h : G) (p q : ℕ) (C : ℝ) (τ : Stability (𝔸.Mod R)) : Prop where
  le_mass (X : 𝔸.Mod R) : size h X ≤ C * τ.mass X
  hi_le {X : 𝔸.Mod R} {η : ℝ} : (∀ n ∈ Icc p q, side (.Ioi 0) X (n • h) ≤ η) → τ.mass (τ.hi (1 / 10) X) ≤ C * η
  lo_le {X : 𝔸.Mod R} {η : ℝ} : (∀ n ∈ Icc p q, side (.Iio 0) X (n • h) ≤ η) → τ.mass (τ.lo (-(1 / 10)) X) ≤ C * η
  left {X : 𝔸.Mod R} : τ.above (1 / 10) X → Clean A (p • h) 1 X.obj
  right {X : 𝔸.Mod R} {c : G} : τ.below (-(1 / 10)) X → c - q • h ∈ A.nef → ∀ j ≥ 0, X.obj.hl c j = 0
  low {Y : 𝔸.Large R} : (∀ n ∈ Icc p q, Y.hl (n • h) 0 ≠ ∞ ∧ ∀ j < 0, Y.hl (n • h) j = 0) →
    ∃ (O : 𝔸.Mod R) (i : O.obj ⟶ Y), τ.above (-1) O ∧ ∀ n ≤ p, ∀ j < 1, (cone i).hl (n • h) j = 0
  near {X Q : 𝔸.Mod R} {η : ℝ} (f : X ⟶ Q) : (∀ n ∈ Icc p q, isoError ((cohMap f).app (n • h)) ≤ η ∧ ∀ j < 0, X.obj.hl (n • h) j = 0 ∧ Q.obj.hl (n • h) j = 0) →
    ∃ t ∈ Set.Icc (2 / 5 : ℝ) (3 / 5), τ.mass (cone (τ.loι t X ≫ f)) ≤ C * η + τ.mass (τ.hi (1 / 10) Q)

namespace IsRange
variable {A} {p q : ℕ} {C : ℝ} (k : IsRange A h p q C σ)
include k

theorem clean (x : σ.above (-3) X) : Clean A (p • h) 0 X.obj := fun c m j l => by
  have := pi_gt_d2
  simpa [Frame.homologyLength_shift] using k.left (x.shift (-1)) m (j + 1) (by omega)

theorem no_pos (x : σ.below 3 X) (m : c - q • h ∈ A.nef) (l : 0 < j) : X.obj.hl c j = 0 := by
  have := pi_gt_d2
  simpa [Frame.homologyLength_shift] using k.right (x.shift 1) m (j - 1) (by omega)

theorem above (x : ∀ n ∈ Icc p q, ∀ j < 0, X.obj.hl (n • h) j = 0) : σ.above (-(1 / 10)) X :=
  σ.mass_lo_eq_zero.1 ((σ.mass_nonneg _).antisymm' ((k.lo_le fun n m => (side_eq_zero (x n m)).le).trans_eq (mul_zero _)))

end IsRange

theorem exists_range (r p : ℕ) [NeZero r] : ∃ q ≥ p, ∃ C ≥ 1, ∀ (i : Frame.Case r) {h}, IsAmple i.A h → ∃ τ : Stability (i.𝔸.Mod i.c.R), IsRange i.A h p q C τ := by
  obtain ⟨v, std⟩ := Grand.GradedComplexes.exists_standard r 0
  obtain ⟨s, ε, b₀, hv⟩ : ∃ s : Scale r, s.ε = 1 / 10 ∧ s.b₀ = p ∧ s.v = v + 1 := ⟨⟨1 / 10, by simp, le_rfl, p, v + 1⟩, rfl, rfl, rfl⟩
  have f₀ := s.le_far; have f₁ := s.far_le; have C1 := s.one_le_C
  obtain ⟨q, b₁⟩ := Int.eq_ofNat_of_zero_le (a := s.b₁) (by omega)
  obtain ⟨C, ⟨c₁, c₂⟩, c₃⟩ := (((eventually_ge_atTop s.C).and (eventually_ge_atTop (s.C * #(Icc s.b₀ s.b₁)))).and (eventually_ge_atTop (496 * s.C ^ 5))).exists
  refine ⟨q, by omega, C, C1.trans c₁, ?_⟩
  rintro @⟨G, B, S, _, _, _, _, _, _, 𝒜, _, 𝔸, A, ⟨R⟩⟩
  change ∀ {h : G}, IsAmple A h → ∃ σ : Stability (𝔸.Mod R), IsRange A h p q C σ
  intro h ample
  obtain ⟨𝔸', A', _, rfl, nef⟩ : ∃ (𝔸' : Axes 𝒜 r) (A' : Rich 𝔸'), Same 𝔸 𝔸' ∧ 𝔸'.h = h ∧ A'.nef = A.nef := ⟨ample.axes, ample.rich, inferInstance, rfl, rfl⟩
  obtain ⟨σ, st⟩ := std s (by omega) 𝔸' A'.regular R
  have up {g} (m : g ∈ A.nef) {θ X} (b : σ.below θ X) : σ.below θ ((tw 𝔸' R g).obj X) := A'.toAmple.below (Thick.IsUsual.mild ⟨st, by omega⟩) (nef ▸ m) b
  have all {P : G → Prop} (k : ∀ n ∈ Icc p q, P (n • 𝔸'.h)) (n) (m : n ∈ Icc s.b₀ s.b₁) : P (n • 𝔸'.h) := by
    rw [mem_Icc] at m; lift n to ℕ using by omega
    simpa using k n (mem_Icc.2 (by omega))
  have first : p ∈ Icc p q := mem_Icc.2 (by omega)
  have sum {J} {X : 𝔸.Mod R} {η} (l : ∀ n ∈ Icc p q, side J X (n • 𝔸'.h) ≤ η) : s.C * (((switch 𝔸').obj X).obj.hsum s J).toReal ≤ C * η := by
    have pos := side_nonneg.trans (l p first)
    have e : ((switch 𝔸').obj X).obj.hsum s J = ∑ n ∈ Icc s.b₀ s.b₁, .ofReal (side J X (n • 𝔸'.h)) :=
      sum_congr rfl fun _ _ => (ofReal_side.trans (tsum_congr fun _ => (Same.homologyLength_large_obj ..).symm)).symm
    grw [e, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => side_nonneg, ENNReal.toReal_ofReal (sum_nonneg fun _ _ => side_nonneg),
      sum_le_card_nsmul _ _ _ (all (P := (side J X · ≤ η)) l), ← c₂, nsmul_eq_mul, mul_assoc]
  have tame {Y : 𝔸.Large R} (k : ∀ n ∈ Icc p q, Y.hl (n • 𝔸'.h) 0 ≠ ∞ ∧ ∀ j < 0, Y.hl (n • 𝔸'.h) j = 0) : Descent.Tame s ((Same.large 𝔸 R 𝔸').obj Y) :=
    have k := all (P := fun a => Y.hl a 0 ≠ ∞ ∧ ∀ j < 0, Y.hl a j = 0) k
    ⟨sum_eq_zero fun n m => ENNReal.tsum_eq_zero.2 fun j => (Same.homologyLength_large_obj ..).trans ((k n m).2 j j.2),
      ENNReal.sum_ne_top.2 fun n m => ((tsum_singleton ..).trans (Same.homologyLength_large_obj ..)).trans_ne (k n m).1⟩
  refine ⟨σ.comap (switch 𝔸'), fun X => ?_, fun {X η} l => ?_, fun {X η} l => ?_, fun {X} x c m j l => ?_, fun {X c} x m j l => ?_, fun {Y} k => ?_, fun {X Q η} f k => ?_⟩
  · have := σ.mass_nonneg ((switch 𝔸').obj X)
    grw [← size_switch (𝔸' := 𝔸'), size_polar, st.norm_le, Stability.mass_comap, c₁]
  · have c := (σ.comap (switch 𝔸')).cuts (1 / 10) X
    rw [Stability.mass_comap, ← σ.mass_iso (Slicing.Cuts.hiIso (σ := σ.toSlicing) ⟨c.1.map (switch 𝔸'), c.2, c.3⟩), ← ε]
    exact (st.mass_hi_le _).trans (sum l)
  · have c := (σ.comap (switch 𝔸')).cuts (-(1 / 10)) X
    rw [Stability.mass_comap, ← σ.mass_iso (Slicing.Cuts.loIso (σ := σ.toSlicing) ⟨c.1.map (switch 𝔸'), c.2, c.3⟩), ← ε]
    exact (st.mass_lo_le _).trans (sum l)
  · simpa [b₀] using homologyLength_eq_zero_of_U_obj (lines_left (st.turns_U.above (above_tw (X := (switch 𝔸').obj X) (up m) x)).mono le_rfl l)
  · have a := arg_lt (s := s) (w := starRingEnd ℂ (1 + s.b₁ - s.point))
      (by have := Int.cast_le (R := ℝ).2 (show s.far ≤ s.b₁ by omega); simp [Scale.point, Scale.far] at this ⊢; linarith) (by simp)
    rw [Complex.arg_conj, ite_eq_right (by simp [Complex.arg_eq_pi_iff, s.point.im_ne_zero])] at a
    simpa [b₁] using homologyLength_eq_zero_of_U_obj (n := s.b₁) (Lines.boxCohomologyVanishesAbove_of_below (c := s.b₁) (j := -1) (st.turns_U.below (up (X := (switch 𝔸').obj X) m x)) (by push_cast; linarith) _
      (by simp [mem_box]) j (by omega))
  · obtain ⟨a⟩ := (tame k).nonempty_low st
    have e := (switch (𝔸 := 𝔸) 𝔸').objObjPreimageIso a.A
    obtain ⟨i, k⟩ := (Same.large 𝔸 R 𝔸').map_surjective (X := ((switch (𝔸 := 𝔸) 𝔸').objPreimage a.A).obj) (e.hom.hom ≫ a.i)
    refine ⟨_, i, (Slicing.upper_obj.1 ((ext_cone a.i).upper₁ (θ := -1) (st.upper_of_U (upper_U s a.neg)).mono a.upper)).of_iso e.symm, fun n l j m => ?_⟩
    rw [← Same.homologyLength_large_obj (𝔸' := 𝔸'), ← cohomologyLength_congr₂ (coneCongr ((isFin _).ι.mapIso e) (.refl _) ((Category.comp_id _).trans k) ≪≫ coneMap (Same.large 𝔸 R 𝔸') i)]
    simpa using low_left (n := n) st a (by omega) m
  · have pos := (isoError_nonneg _).trans (k p first).1
    obtain ⟨t, m, l⟩ := near_standard st (tame fun n m => ⟨cohomologyLength_ne_top₂ X.2 _ _, fun j l => ((k n m).2 j l).1⟩) (tame fun n m => ⟨cohomologyLength_ne_top₂ Q.2 _ _, fun j l => ((k n m).2 j l).2⟩)
      ((switch 𝔸').map f) pos fun n m => by
        have := all (P := fun a => isoError ((cohMap f).app a) ≤ η) (fun n m => (k n m).1) n (mem_Icc.2 m)
        change ((Same.large 𝔸 R 𝔸').obj _).hl _ _ + ((Same.large 𝔸 R 𝔸').obj _).hl _ _ ≤ 2 * hrank ((Same.large 𝔸 R 𝔸').map f.hom) _ _ + _
        rw [Same.homologyLength_large_obj, Same.homologyLength_large_obj, Same.hrank_large, hrank_eq]; erw [cohomologyLength_eq, cohomologyLength_eq]
        rw [isoError_eq] at this
        exact (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1 (by simp [ENNReal.toReal_add, ENNReal.mul_eq_top, pos, len_nonneg]; linarith)
    have c := (σ.comap (switch 𝔸')).isCut t X; have d := (σ.comap (switch 𝔸')).cuts (1 / 10) Q
    refine ⟨t, m, ?_⟩
    rw [Stability.mass_comap, Stability.mass_comap, ← σ.mass_iso (Slicing.Cuts.hiIso (σ := σ.toSlicing) ⟨d.1.map (switch 𝔸'), d.2, d.3⟩), ← σ.mass_iso (coneMap ..), Functor.map_comp]
    grw [← c₃]; exact l ⟨c.1.map (switch 𝔸'), c.2, c.3⟩

end FormsAsCovers.Summit.Robustness.Ranks
