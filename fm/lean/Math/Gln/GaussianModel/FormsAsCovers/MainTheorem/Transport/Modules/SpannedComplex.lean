import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.AmpleDegreeAxes
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Roof.Truncation

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language GenericFibreTheory.Rational Rate.Roof
open RamanujanBound.Descent (cone toCone tri_cone)
open FormsAsCovers.Tests.Mods (Covers covers_ofFn)
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {P X X' Y Z : 𝔸.Large R} {g a b c : G} {l : List (Form 𝒜)} {η : ℝ≥0∞}

theorem hrank_twist_times (w : X ⟶ Z) (x g c a j) : hrank ((𝔸.twist R c).map w ≫ times _ x g) a j = hrank (w ≫ Z.times x g) (a + c) j := by
  rw [← hrank_twist, Functor.map_comp, ← hrank_comp_iso _ ((𝔸.twistAdd R c g _ rfl).hom.app Z), ← hrank_comp_iso _ ((𝔸.twistAdd R g c _ (add_comm ..)).hom.app Z),
    Category.assoc, Category.assoc]
  exact congr(hrank (_ ≫ $((toTwist_twist ..).trans (twist_map_toTwist ..).symm)) a j)

theorem hrank_add_le_length_mul (no : Covers l X) (deg : ∀ y ∈ l, y.g = g) (z : ∀ k ≤ l.length, ∀ j > 0, X.hl (a - k • g) j = 0) (w : X ⟶ Z)
    (small : ∀ y ∈ l, hrank (w ≫ Z.times y.cen g) a 0 ≤ η) : hrank w (a + g) 0 ≤ l.length * η := by
  induction l generalizing X Z a with
  | nil => simp [no.isZero.eq_of_src w 0]
  | cons y l ih =>
    obtain ⟨rfl, deg⟩ := List.forall_mem_cons.1 deg
    obtain ⟨C, p, t⟩ := IsTri.cone (X.times y.cen y.g)
    obtain ⟨δ, t₁⟩ := t.rot
    obtain ⟨Z', v, t₂⟩ := IsTri.cone (X.times y.cen y.g ≫ (𝔸.twist R y.g).map w)
    obtain ⟨u, e⟩ := t.desc ((𝔸.twist R y.g).map w ≫ v) ((Category.assoc ..).symm.trans t₂.zero)
    have k := ih (a := a - y.g) (no.tail (fun _ k => Nil.ext t₁.isExt k.twist k.shift) (Nil.cone (n := 1) t (pow_one _) (one_smul ..))) deg (fun k m j p => le_zero_iff.1 <| by
      grw [cohomologyLength_le_add t₁.isExt, cohomologyLength_twist₂, cohomologyLength_shift₂, show a - y.g - k • y.g + y.g = a - k • y.g by abel, sub_sub, ← succ_nsmul', z k (m.trans (by simp)) j p]
      exact (zero_add _).trans_le (z _ (by simpa) _ (by omega)).le) u fun x m => by
        grw [hrank_le_comp_add' t₁ (u ≫ _), reassoc_of% e, comp_times v, ← Category.assoc, hrank_comp_le_left, hrank_twist_times, hrank_le_tgt δ, cohomologyLength_shift₂, sub_add_cancel,
          small x (.tail _ m)]
        exact (congrArg _ (by simpa using z 1 (by simp) 1 one_pos)).trans_le (add_zero _).le
    rw [sub_add_cancel] at k
    grw [← hrank_twist, hrank_le_comp_add t₂, ← e, hrank_comp_le_right p, k, ← comp_times, small y (.head _), List.length_cons, Nat.cast_succ, add_one_mul]

theorem hrank_earlier (no : Covers l X) (deg : ∀ y ∈ l, y.g = g) (z : ∀ k ≤ l.length + 1, ∀ j < 0, X.hl (a + k • g) j = 0) (w : Z ⟶ X)
    (small : ∀ y ∈ l, hrank (w ≫ X.times y.cen g) a 0 ≤ η) : hrank w a 0 ≤ l.length * η := by
  induction l generalizing X Z with
  | nil => simp [no.isZero.eq_of_tgt w 0]
  | cons y l ih =>
    obtain ⟨rfl, deg⟩ := List.forall_mem_cons.1 deg
    obtain ⟨C, p, t⟩ := IsTri.cocone (X.times y.cen y.g)
    obtain ⟨⟨δ, t₁⟩, _, t₀⟩ := And.intro t.inv t.rot
    obtain ⟨Z', v, t₂⟩ := IsTri.cocone (w ≫ X.times y.cen y.g)
    obtain ⟨u, e⟩ := t.lift (v ≫ w) ((Category.assoc ..).trans t₂.zero)
    have nil : Nil y C := (Nil.cone (y := y) (n := 1) t₀ (pow_one _) (one_smul ..)).shift (k := -1) |>.imp fun n k => by
      rw [← cancel_epi (shiftShiftNeg C (1 : ℤ)).hom, comp_times, k, zero_comp, comp_zero]
    have k := ih (no.tail (fun _ k => Nil.ext t₁.isExt k.twist.shift k) nil) deg (fun k m j p => le_zero_iff.1 <| by
      grw [cohomologyLength_le_add t₁.isExt, cohomologyLength_shift₂, cohomologyLength_twist₂, add_assoc, ← succ_nsmul, z (k + 1) (by simpa) _ (by omega)]
      exact (zero_add _).trans_le (z k (m.trans (by simp)) j p).le) u fun x m => by
        grw [hrank_le_comp_add (t₁.map (𝔸.twist R y.g)) (u ≫ _), Category.assoc, ← comp_times, reassoc_of% e, hrank_comp_le_right v, small x (.tail _ m), hrank_twist,
          hrank_le_src δ, cohomologyLength_shift₂, cohomologyLength_twist₂, add_assoc, ← two_nsmul, z 2 (by simp) _ (by simp), add_zero]
    grw [hrank_le_comp_add' t₂ w a, ← e, hrank_comp_le_left u, k, small y (.head _), List.length_cons, Nat.cast_succ, add_one_mul]

theorem serreQuotientRank_add_le {U V W : Serre.Quot (BigLength.null R)} {f : U ⟶ V} {p : V ⟶ W} (e : f ≫ p = 0) : serreQuotientRank f + serreQuotientRank p ≤ serreQuotientLength V := by
  refine le_of_le_of_eq (add_le_add ?_ le_rfl) (serreQuotientLength_add (shortExact_kernel (factorThruImage p))).symm
  rw [← kernel.lift_ι (factorThruImage p) f (zero_of_comp_mono (image.ι _) (by simpa using e)), serreQuotientRank_comp_mono]
  exact serreQuotientRank_le_tgt _

theorem hrank_add_hrank_le {z : Z ⟶ Y} {f : Y ⟶ X} {p : X ⟶ X'} (e : z ≫ f ≫ p = 0) (a j) : hrank (z ≫ f) a j + hrank (f ≫ p) a j ≤ hrank f a j := by
  replace e := (Row 𝔸 R a j).congr_map e
  rw [Functor.map_comp, Functor.map_comp, Functor.map_zero] at e
  rw [hrank_eq, hrank_eq, hrank_eq, Functor.map_comp, Functor.map_comp]
  generalize (Row 𝔸 R a j).map z = z, (Row 𝔸 R a j).map f = f, (Row 𝔸 R a j).map p = p at e
  conv_lhs => rw [← image.fac f, Category.assoc, serreQuotientRank_epi_comp (factorThruImage f), ← Category.assoc, serreQuotientRank_comp_mono]
  exact serreQuotientRank_add_le (by simpa using e)

structure IsNearAt (f : Y ⟶ X) (a : G) (η : ℝ≥0∞) : Prop where
  source : ∀ j < 0, Y.hl a j = 0
  target : ∀ j ≠ 0, X.hl a j = 0
  near : Y.hl a 0 + X.hl a 0 ≤ 2 * hrank f a 0 + η

variable [Module ℝ G] {A : Rich 𝔸}

variable (A) in
def IsWide (a b : G) (X : 𝔸.Large R) : Prop := ∀ ⦃c⦄, Dom A ((r + 3) • (b - a)) (c - a) → X.hl c 0 ≠ ∞ ∧ ∀ j ≠ 0, X.hl c j = 0

theorem IsWide.step (w : IsWide A a b X) (d : Dom A (b - a) (c - a)) (e : Dom A (b - a) g) {k : ℕ} (l : k ≤ r + 2) :
    X.hl (c + k • g) 0 ≠ ∞ ∧ ∀ j ≠ 0, X.hl (c + k • g) j = 0 := w (d.add ((e.smul k.cast_nonneg).of_le d.nef (Nat.cast_le.2 l))).congr

theorem IsWide.row (w : IsWide A a b X) (d : Dom A (b - a) (c - a)) : X.hl c 0 ≠ ∞ ∧ ∀ j ≠ 0, X.hl c j = 0 := by simpa using w.step d d (k := 0) (by simp)

variable (A) in
def IsHull (b : G) (f : Y ⟶ X) : Prop := ∀ ⦃c⦄, b - c ∈ A.nef → ∀ j ≤ 0, ∀ ⦃Z⦄ (z : Z ⟶ Y), hrank z c j ≤ hrank (z ≫ f) c j

variable (A) in
theorem exists_hull [Algebra ℚ R] (u : P ⟶ X) (fin : X.hl b 0 ≠ ∞) : ∃ (Y : _) (v : P ⟶ Y) (f : _), v ≫ f = u ∧ IsHull A b f ∧ hrank f b 0 = hrank u b 0 := by
  obtain ⟨Q, q, z, same⟩ := exists_kill (Γ := {c | b - c ∈ A.nef}) (b := b) (fun _ m n => A.good (add_mem m (nsmul_mem A.mem n))) (cone u)
  obtain ⟨Y, f, t⟩ := IsTri.cocone (toCone u ≫ q)
  obtain ⟨v, e⟩ := t.lift u (by rw [← Category.assoc, (tri_cone u).zero, zero_comp])
  obtain ⟨δ, t₁⟩ := t.inv
  refine ⟨Y, v, f, e, fun c m j l _ w => by grw [hrank_le_comp_add t₁ w, hrank_le_src δ, cohomologyLength_shift₂, z c m _ (by omega), add_zero], ?_⟩
  exact (ENNReal.add_left_inj (ne_top_of_le_ne_top fin (hrank_le_src (toCone u) b 0))).1 (by rw [← cohomologyLength_eq_hrank_add (tri_cone u), cohomologyLength_eq_hrank_add t, same])

theorem IsHull.near {f : Y ⟶ X} (h : IsHull A b f) (p : X ⟶ X') (x : IsWide A a b X) (x' : IsWide A a b X') (onto : X'.hl a 0 ≤ hrank (f ≫ p) a 0 + η)
    (small : hrank f b 0 ≤ X'.hl b 0 + η) (u : c - a ∈ A.nef) (v : b - c ∈ A.nef) : IsNearAt (f ≫ p) c ((r + 1) * (r + 3) * η) := by
  have n : b - a ∈ A.nef := by simpa using add_mem v u
  have d : Dom A (b - a) (c - a) := .of_nef u (by simpa)
  obtain ⟨⟨Q, q, t⟩, Z, z, t'⟩ := And.intro (IsTri.cone (f ≫ p)) (IsTri.cocone (f ≫ p))
  have later {c} (u : c - a ∈ A.nef) (d : Dom A (b - a) (c - a)) : hrank q c 0 ≤ (r + 1) * η := by
    obtain ⟨s, e, no⟩ := A.sections u
    have o : Dom A (b - a) (a - a) := (Dom.zero n).congr
    have := hrank_add_le_length_mul (a := a) (covers_ofFn no X') (List.forall_mem_ofFn_iff.2 e)
      (fun k l j p => by simpa only [smul_neg, ← sub_eq_add_neg] using (x'.step o d.neg (l.trans (by simp))).2 j p.ne') q fun _ _ => hrank_comp_le_left ..
    rw [add_sub_cancel, List.length_ofFn, Nat.cast_succ] at this
    exact this.trans (mul_le_mul' le_rfl (ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top (x'.row o).1 (hrank_le_tgt ..)) ((cohomologyLength_eq_hrank_add t a 0).ge.trans onto)))
  have last : hrank (z ≫ f) b 0 ≤ (r + 2) * η := ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top (x'.row (.refl n)).1 (hrank_le_tgt (f ≫ p) b 0)) <| by
    grw [hrank_add_hrank_le t'.zero, small, cohomologyLength_eq_hrank_add t, later n (.refl n)]; exact le_of_eq (by ring)
  obtain ⟨s, e, no⟩ := A.sections v
  have := hrank_earlier (a := c) (covers_ofFn no X) (List.forall_mem_ofFn_iff.2 e) (fun k l j p => (x.step d (.of_nef v (by simpa)) (l.trans (by simp))).2 j p.ne) (z ≫ f)
    (η := hrank (z ≫ f) (c + (b - c)) 0) fun _ _ => by grw [comp_times, hrank_comp_le_right (Z.times ..), hrank_twist]
  rw [add_sub_cancel, List.length_ofFn, Nat.cast_succ] at this
  refine ⟨fun j l => le_zero_iff.1 (((h v j l.le (𝟙 Y)).trans (hrank_le_tgt ..)).trans ((x.row d).2 j l.ne).le), (x'.row d).2, ?_⟩
  grw [cohomologyLength_eq_hrank_add t', cohomologyLength_eq_hrank_add t, h v 0 le_rfl z, this, last, later u d]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Transport
