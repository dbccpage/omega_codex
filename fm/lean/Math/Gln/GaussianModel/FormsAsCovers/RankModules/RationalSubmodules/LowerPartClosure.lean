import Gln.GaussianModel.FormsAsCovers.RankModules.Heart.Koszul
import Gln.GaussianModel.FormsAsCovers.RankModules.Heart.RegularObjects

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing FormsAsCovers.Hall.Angles

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {r : ℕ} {P : Perfect D r} {A B K M Q : D} {a b β θ w : ℝ} {steps : ℝ → ℕ}

def RightCont (σ : Stability D) : Prop := ∀ ⦃θ E⦄, σ.above θ E → ∀ ε > 0, ∃ w ∈ Ioc (0 : ℝ) (1 / 2), σ.mass (σ.lo (θ + w) E) ≤ ε

theorem eq_zero_of_r {f : A ⟶ B} (l : w ∈ Ioc 0 (1 / 2)) (a : σ.below (π / 2 - w) A) (b : σ.above (-(π / 2) + w) B)
    (z : (σ.rankFn 0).r f ≤ 0) : f = 0 := by
  have := l.1; have := l.2; have := two_le_pi
  obtain ⟨C, g, c⟩ := IsTri.cone f
  obtain ⟨I, u, v, rfl, -, x, _, y⟩ := exists_image (θ := -(π / 2)) c a.mono b.mono
  have i : σ.Between (-(π / 2) + w) (π / 2 - w) I := ⟨x.isExt.above₁ b (σ.above_hi ..), y.isExt.below₂ a (σ.below_lo ..).mono⟩
  rw [RankFn.comp_inj _ u (rank_of_above x (σ.above_hi ..)), rank_of_below y (σ.below_lo ..), dim_of_heart ⟨i.1.mono, i.2.mono⟩] at z
  rw [(σ.isNorm.isZero (by nlinarith [mass_le_of_middle i l] : σ.mass I ≤ 0)).eq_zero_of_tgt u, zero_comp]

namespace Perfect
set_option linter.unusedSectionVars false

variable (P M) in
structure Sections where
  sec (a b : ℝ) : Set ((P.T a).obj M ⟶ (P.T b).obj M)
  narrow {a b s} {η : ℝ} : s ∈ sec a b → 0 < η →
    s ∈ AddSubgroup.closure {x | ∃ c ≤ b, c ≤ a + η ∧ ∃ n ∈ sec a c, ∃ y : P.T c ⟶ P.T b, x = n ≫ y.app M}

theorem Sections.eq_zero (S : P.Sections M) {f : A ⟶ M} {g : M ⟶ Q} {η : ℝ} (p : 0 < η)
    (h : ∀ c ≤ b, c ≤ a + η → ∀ n ∈ S.sec a c, (P.T a).map f ≫ n ≫ (P.T c).map g = 0) {s} (m : s ∈ S.sec a b) :
    (P.T a).map f ≫ s ≫ (P.T b).map g = 0 := by
  have k := S.narrow m p
  clear m
  induction k using AddSubgroup.closure_induction with
  | mem _ m =>
    obtain ⟨c, u, v, n, k, y, rfl⟩ := m
    rw [Category.assoc, ← y.naturality, reassoc_of% h c u v n k, zero_comp]
  | zero => simp
  | add _ _ _ _ x y => simp [x, y]
  | neg _ _ x => simp [x]

variable (fit : P.Fits σ β steps)
include fit

theorem Fits.exists_raises (p : 0 < w) : ∃ η > 0, ∀ {a c : ℝ}, c ≤ a + η → σ.Raises σ.toSlicing (P.T (a - c)).obj w :=
  ⟨(steps w : ℝ)⁻¹, by simpa using (fit.slow p).1, fun l => (fit.positive.raises (fit.slow p).2 1 (by push_cast; linarith)).mono⟩

omit fit in
theorem r_nonpos (bdd : ∃ C, ∀ E, σ.mass ((P.T b).obj E) ≤ C * σ.mass E) {x : ℝ}
    (h : ∀ ε > 0, ∃ E, σ.mass E ≤ ε ∧ x ≤ (σ.rankFn 0).dim ((P.T b).obj E)) : x ≤ 0 := le_of_forall_gt fun ε p => by
  obtain ⟨C, c⟩ := bdd
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p |C|
  obtain ⟨E, m, e⟩ := h δ q
  exact (e.trans ((dim_le_mass ..).trans ((c E).trans (mul_le_mul (le_abs_self C) m (σ.mass_nonneg _) (abs_nonneg C))))).trans_lt l

variable (cont : RightCont σ) (bdd : ∀ b, ∃ C, ∀ E, σ.mass ((P.T b).obj E) ≤ C * σ.mass E) (S : P.Sections M) {y : K ⟶ M}
  (lifts : ∀ {a b}, ∀ s ∈ S.sec a b, ∃ v, v ≫ (P.T b).map y = (P.T a).map y ≫ s)
include cont bdd lifts

theorem Sections.r_lo {p : M ⟶ Q} (z : σ.loι θ K ≫ y ≫ p = 0) {s} (m : s ∈ S.sec a b) :
    (σ.rankFn 0).r ((P.T a).map (σ.loι θ K ≫ y) ≫ s ≫ (P.T b).map p) ≤ 0 := r_nonpos (bdd b) fun ε pos => by
  obtain ⟨w, l, small⟩ := cont (σ.above_hi θ K) ε pos
  obtain ⟨η, q, slow⟩ := fit.exists_raises l.1
  obtain ⟨Z, g, t⟩ := IsTri.cone (σ.loι (θ + w) K ≫ y)
  obtain ⟨g', e⟩ := (σ.isTri (θ + w) K).desc (y ≫ g) (by simpa using t.zero)
  have k := S.eq_zero (f := σ.loι θ K ≫ y) (g := g) q (fun c _ le n m => by
    obtain ⟨v, h⟩ := lifts n m
    have o := ((Perp.map_iff (P.T c)).2 ((slow le (σ.below_lo θ K)).perp (σ.above_hi (θ + w) K))).of_iso (P.add _ (sub_add_cancel a c)) (.refl _)
      ((P.T a).map (σ.loι θ K) ≫ v ≫ (P.T c).map (σ.hiπ (θ + w) K))
    rw [Functor.map_comp_assoc, ← reassoc_of% h, ← Functor.map_comp, ← e, Functor.map_comp, reassoc_of% o, zero_comp]) m
  obtain ⟨v, h⟩ := (t.map (P.T b)).lift _ ((Category.assoc ..).trans k)
  obtain ⟨p', e⟩ := (σ.isTri θ K).desc _ z
  refine ⟨_, small, ?_⟩
  rw [← reassoc_of% h, ← Functor.map_comp, Category.assoc, ← e, ← Category.assoc, ← (σ.below_lo (θ + w) K).lift_ι (σ.loι _ K ≫ σ.hiπ θ K),
    Category.assoc, Functor.map_comp]
  exact (RankFn.right ..).trans ((RankFn.left ..).trans (RankFn.le_tgt ..))

theorem Sections.r_closure {J : Type} {β' size} {W : Twists σ J β' size} (last : W.T W.last = P.T 1) {C : W.Good M} (lt : θ < π / 2)
    (least : ∀ C' : W.Good M, C ≤ C' ↔ σ.loι θ K ≫ y ≫ C'.p = 0) (ha : 0 ≤ a) (hb : b ≤ 1) {s} (m : s ∈ S.sec a b) :
    (σ.rankFn 0).r ((P.T a).map C.ι ≫ s ≫ (P.T b).map C.p) = 0 := (RankFn.nonneg ..).antisymm' <| r_nonpos (bdd (b - 1)) fun ε pos => by
  have kill {Q} (p : M ⟶ Q) (h : σ.above (-(π / 2)) ((P.T 1).obj Q)) (z : (σ.loι θ K ≫ y) ≫ p = 0) : C.ι ≫ p = 0 := by
    obtain ⟨F, f, t⟩ := IsTri.cocone p
    obtain ⟨Z, g, o⟩ := IsTri.cone (σ.loι (π / 2) F ≫ f)
    obtain ⟨u, v, k, -, rfl⟩ := (σ.isTri (π / 2) F).exists_octahedron t o
    obtain ⟨x, e⟩ := t.lift _ z
    have z := Twists.Good.le_iff.1 <| (least ⟨_, g, o, σ.below_lo .., (k.map (W.T W.last)).isExt.above₂
      ((W.above_last (σ.above_hi ..)).mono (by linarith [two_le_pi])) (last ▸ h)⟩).2 <| by
        rw [← reassoc_of% e, ← ((σ.below_lo θ K).mono lt.le).lift_ι_assoc x, ← Category.assoc (σ.loι _ F), o.zero, comp_zero]
    rw [reassoc_of% z, zero_comp]
  obtain ⟨w, l, small⟩ := cont C.above ε pos
  obtain ⟨N, Q, i, p, t, lo, hi⟩ := W.exists_cut (-(π / 2) + w) C.quot
  rw [σ.mass_iso (Cuts.loIso ⟨(t.map (W.T W.last)).isExt, lo, hi⟩), last] at small
  rw [last] at hi
  obtain ⟨η, q, slow⟩ := fit.exists_raises l.1
  have k := S.eq_zero (f := C.ι) (g := C.p ≫ p) q (fun c u le n m => by
    have z := eq_zero_of_r (w := min w (π / 2 - θ)) ⟨lt_min l.1 (sub_pos.2 lt), inf_le_left.trans l.2⟩
      ((fit.positive ha (σ.below_lo θ K)).mono (by linarith [min_le_right w (π / 2 - θ)]))
      ((fit.positive.above hi (u.trans hb)).mono (by linarith [min_le_left w (π / 2 - θ)]))
      (S.r_lo fit cont bdd lifts (p := C.p ≫ p) (by rw [reassoc_of% (least C).1 le_rfl, zero_comp]) m)
    let e := P.add Q (sub_add_cancel c a)
    obtain ⟨x, h⟩ := (P.T a).map_surjective ((n ≫ (P.T c).map (C.p ≫ p)) ≫ e.inv)
    have iff {A} (f : A ⟶ M) : f ≫ x = 0 ↔ (P.T a).map f ≫ n ≫ (P.T c).map (C.p ≫ p) = 0 := by
      rw [← (P.T a).map_eq_zero_iff, Functor.map_comp, h, ← Category.assoc, Preadditive.IsIso.comp_right_eq_zero]
    refine (iff _).1 (kill x ?_ ((iff _).2 z))
    exact ((lowers_of_raises (b := c - a) (slow le) (by ring) hi).of_iso (P.add Q rfl ≪≫ (P.add Q (add_comm ..)).symm)).mono) m
  obtain ⟨v, e⟩ := (t.map (P.T b)).lift ((P.T a).map C.ι ≫ s ≫ (P.T b).map C.p) (by simpa using k)
  exact ⟨_, small, e ▸ (RankFn.left ..).trans ((RankFn.le_tgt ..).trans (RankFn.dim_iso _ (P.add N (add_sub_cancel 1 b))).ge)⟩

end Perfect
end FormsAsCovers.Labels
