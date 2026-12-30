import Gln.GaussianModel.SteinbergForms.Descent.Classes.CycleSections
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Lattice.HaarMeasure

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory SteinbergForms.Cycle

set_option linter.unusedSectionVars false

variable {Ω K K' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι ι' κ : Type} [MulAction G P] [Fintype ι] [Fintype ι'] [Fintype κ]
  {S : Variety Ω G P} {F : S.Ground} [Tensor K] [Complete K] [Tensor K'] [Complete K'] {j : PartialFieldEmb F.const K} {j' : PartialFieldEmb F.const K'} {σ : SitedFieldEmbedding K K'}
  {U V : Set Site} {M : Frame Ω G P} {v w : ℝ} {g : G} {e : G → ℝ} {y z : Cyc K F}

theorem Sheaf.poly_box_move (Y : Sheaf Ω G P ι) (Z : Sheaf Ω G P ι') (s) (π : _ → κ) (g) : (Y.box (Z.move s)).poly S π g = (Y.box Z).poly S π g := by
  have mm (Z : Sheaf Ω G P ι') (p q) : (Z.move p).move q = Z.move (q * p) := Sheaf.ext (funext fun _ => by simp) rfl (by simp [perm_mul])
  suffices ∀ (Z Z' : Sheaf Ω G P ι') (q U V) (h : Y.LiesOn U) (h' : Z.LiesOn Uᶜ) (k : Y.LiesOn V) (k' : Z'.LiesOn Vᶜ), Z.move q = Z' →
      (Y.mul Z' k k').poly S π g = (Y.mul Z h h').poly S π g from
    this _ _ ((Y.exists_apart (Z.move s)).choose.2 * s * (Y.exists_apart Z).choose.2⁻¹) _ _ _ _ _ _ (by simp only [mm, inv_mul_cancel_right])
  rintro Z _ q U V h h' k k' rfl
  classical
  obtain ⟨A, a, o⟩ := Y.exists_liesOn; obtain ⟨B, b, p⟩ := Z.exists_liesOn
  have r := k'.move q⁻¹; rw [mm, inv_mul_cancel, p.move_eq fun _ _ => rfl] at r
  obtain ⟨t, e⟩ := Site.exists_extend (f := fun x => if x ∈ U then x else q x)
    ((a.mono (Set.inter_subset_left (t := U ∩ V))).union (b.mono (Set.inter_subset_left (t := Uᶜ ∩ ⇑q⁻¹ '' Vᶜ)))) (by
      intro x m y n; simp only [Equiv.Perm.inv_def, Equiv.image_symm_eq_preimage] at m n; have := q.injective.eq_iff (a := x) (b := y); grind)
  have a : Y.move t = Y := (o.inter (h.inter k)).move_eq fun x m => by simp [e x (.inl m), m.2.1]
  have b : Z.move t = Z.move q := by
    rw [← mul_inv_cancel_left q t, ← mm, (p.inter (h'.inter r)).move_eq (s := q⁻¹ * t) fun x m => by simp [e x (.inr m), show x ∉ U from m.2.1]]
  rw [← poly_move (Y.mul Z h h') t]; congr 1; symm; ext1
  · ext1 (i | i); exacts [congr(($a).frame i), congr(($b).frame i)]
  · rfl
  have := congr(($a).space); have := congr(($a).rel); have := congr(($b).space); have := congr(($b).rel)
  clear a b; simp_all

namespace Cyc

@[simps] def move (y : Cyc K F) (s : Equiv.Perm Site) : Cyc K F := ⟨y.frame.move s, y.cell, perm s y.rel, F.move_mem y.mem s⟩

theorem sheaf_move (R : F.Over j) (s) : R.sheaf (y.move s) = (R.sheaf y).move s := by ext1 <;> simp [funext_iff, R.hom.frame_move y.mem]

def stop (y : Cyc K F) : Stop Ω G P Unit := ⟨⟨fun _ => y.frame, fun _ _ n => (n rfl).elim⟩, fun _ => y.cell⟩

theorem Copy.keeps (R : F.Over j') {C : SubField K} {σ : PartialFieldEmb C K'} (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : Ω.Sub ι⦄, F.const A → σ (j A) = j' A) {p : Mark K}
    (m : C p.sub) : Keeps (j := j) ⟨R, σ.toPartialRankEmbedding⟩ p := ⟨m, σ.on m p.on, fun _ a e => e ▸ h a⟩

variable (G) in
def width (v : ℝ) : ℝ := max v (Sheaf.exists_reach G (Unit ⊕ Unit) Unit (size G Unit v * size G Unit v)).choose

variable (F) in
structure Wide (M : Frame Ω G P) (w : ℝ) (U : Set Site) : Prop where
  mem : M ∈ F.frames
  le (a) : w ≤ M.width a
  off : Disjoint U M.sites

namespace IsBundle
variable (b : y.IsBundle j v)
include b

theorem mono (l : v ≤ w) : y.IsBundle j w := b.imp fun _ b => b.mono (.refl _) l

theorem move (s) : (y.move s).IsBundle j v := b.imp fun R b => sheaf_move R s ▸ b.move s

theorem fits : S.Fits y.frame y.cell := b.elim fun R b => (R.fits_iff y.mem).1 (b.fits ())

theorem fits_of (m : M ∈ F.frames) (l : ∀ a, v ≤ M.width a) : S.Fits M y.cell :=
  b.elim fun R b => (R.fits_iff m).1 (b.fits_of (R.hom.mem m) (by simpa [R.hom.width_eq m] using l) ())

theorem root (w : Wide F M (width G v) V) (l : U ⊆ V) : Root F M y.cell U := ⟨w.mem, b.fits_of w.mem fun a => le_of_max_le_left (w.le a), w.off.mono_left l⟩

theorem exists_valid : ∃ U, U.Countable ∧ y.Valid U :=
  let ⟨_, u, o⟩ := exists_on y.rel; ⟨_, u.union y.frame.countable, b.fits, Set.subset_union_right, On.inl o⟩

theorem exists_apart (u : U.Countable) : ∃ s V, V.Countable ∧ Disjoint U V ∧ (y.move s).Valid V := by
  obtain ⟨V, c, h⟩ := b.exists_valid
  obtain ⟨s, -, d⟩ := exists_perm_disjoint Set.countable_empty c u (Set.disjoint_empty U)
  exact ⟨s, _, c.image s, d, (b.move s).fits, Set.image_mono h.sites, On.image h.on s⟩

theorem map [IsRich K'] (h : Agrees j σ j') : (y.map σ).IsBundle j' v := by
  obtain ⟨R, b⟩ := b
  obtain ⟨T⟩ : Nonempty (R.ground.Over (σ.compPartialFieldEmb (R.emb.invOn.restrict R.const_eq.le))) := inferInstance
  have e {ι : Type} [Finite ι] (X : K.Sub ι) : T.hom.emb (R.emb X) = T.emb (σ X) :=
    (T.comm (R.const_eq.ge (R.emb.range_self X))).trans (congrArg (T.emb <| σ ·) (show R.emb.invOn (R.emb X) = X by simp))
  refine ⟨⟨T.N, T.Q, T.X, T.ground, T.emb, T.hom.comp R.hom R.like.bound_eq.le (one_mul _).symm, T.like.trans R.like, T.const_eq,
    fun a => by simp [R.comm a, e, h a]⟩, ?_⟩
  convert b.map T.hom T.like.bound_eq (fun i => by simpa [T.like.nhd_eq] using (b.fits i).small) using 1
  · ext1 <;> simp [funext_iff, e]
  · simp

variable [S.Smooth]

theorem eventually : ∀ᶠ c in faithful j, (c.R.sheaf (y.at' (c.σ y.rel))).IsBundle c.R.ground (size G Unit v) :=
  b.elim fun R b => eventually_isBundle (R := R) (T := y.stop) (m := fun _ => y.mem) b

theorem sheaf (R : F.Over j) : (R.sheaf y).IsBundle R.ground (size G Unit v) :=
  (exists_marks b.eventually).elim fun _ h => h _ fun _ => Copy.keeps R (σ := .refl ⊤) (fun _ _ _ _ => rfl) trivial

theorem box (c : z.IsBundle j v) (R : F.Over j) : ((R.sheaf y).box (R.sheaf z)).IsBundle R.ground (size G Unit v * size G Unit v) :=
  (b.sheaf R).box (c.sheaf R) one_le_size one_le_size

end IsBundle

def poly (R : F.Over j) (y z : Cyc K F) (g : G) : MvPolynomial (Unit × Fin 2) ℝ := ((R.sheaf y).box (R.sheaf z)).poly R.X (Sum.elim id id) (Sum.elim 1 fun _ => g)

theorem poly_move (R : F.Over j) (s) : poly R y (z.move s) g = poly R y z g := by rw [poly, sheaf_move, Sheaf.poly_box_move]; rfl

theorem sheaf_pair (R : F.Over j) : ((R.sheaf y).box (R.sheaf z)).pair R.X (.refl _) (fun _ => e) = ∫ g, e g * (poly R y z g).eval 0 := by
  rw [← (volume_preserving_funUnique Unit G).integral_comp', Sheaf.pair]; simp only [Finset.univ_unique, Finset.prod_singleton]; rfl

def number (j : PartialFieldEmb F.const K) (y z : Cyc K F) (M : Frame Ω G P) (g : G) : ℝ := (y.term j).pairing j M g (z.term j) / (y.frame.unit * z.frame.unit * M.unit)

theorem Valid.number_map {W} (a : y.Valid U) (b : z.Valid V) (σ : Local j j' W) (r : Root F M y.cell U) (s : Root F M z.cell V) (l : U ∪ V ∪ M.sites ⊆ W) :
    number j' (y.at' (σ.toPartialRankEmbedding y.rel)) (z.at' (σ.toPartialRankEmbedding z.rel)) M g = number j y z M g := by
  rw [number, ← (a.mono (by sites)).term_map σ, ← (b.mono (by sites)).term_map σ, a.term.pairing_map b.term σ r s (by sites) (by sites)]; rfl

variable (F) in
theorem poly_ext {p q : MvPolynomial (Unit × Fin 2) ℝ} (w) (u : U.Countable) (h : ∀ M, Wide F M w U → p.eval (M.width ·.2) = q.eval (M.width ·.2)) : p = q :=
  SteinbergForms.poly_ext w fun x l => by
    obtain ⟨M, m, e, d⟩ := F.exists_frame_off u (w := fun a => x ((), a)) fun _ => (l _).1
    simpa [e] using h M ⟨m, fun _ => e ▸ (l _).2, d.symm⟩

variable [S.Smooth]

namespace IsBundle
variable (b : y.IsBundle j v) (c : z.IsBundle j v)
include b c

theorem degreeOf_le (R : F.Over j) (k) : (poly R y z g).degreeOf k ≤ G.m := (b.box c R).degreeOf_le ..

theorem number_eq (R : F.Over j) (p : y.Valid U) (q : z.Valid V) (d : Disjoint U V) (w : Wide F M (width G v) (U ∪ V)) :
    number j y z M g = (poly R y z g).eval (M.width ·.2) := by
  have := ((b.sheaf R).isOver.represents (R.liesOn p)).pairing (M := R.tuple M) ((c.sheaf R).isOver.represents (R.liesOn q)) d (R.tuple_sites w.mem ▸ w.off)
    ((Sheaf.exists_reach G _ _ _).choose_spec (b.box c R) (Sum.elim id id) (Sum.elim 1 fun _ => g)).1 (fun _ => R.ground.subset (R.hom.mem w.mem))
    fun _ a => (le_of_max_le_right (w.le a)).trans (by simp [R.hom.width_eq w.mem])
  rw [R.sheaf_term, R.sheaf_term, R.term_pairing p.term (b.root w Set.subset_union_left) q.term (c.root w Set.subset_union_right)] at this
  erw [R.tuple_unit y.mem, R.tuple_unit z.mem] at this
  rw [number, div_mul_eq_div_div_swap, this, mul_div_cancel_left₀ _ (mul_pos y.frame.unit_pos z.frame.unit_pos).ne']; simp [R.hom.width_eq w.mem, poly]

theorem poly_map [IsRich K'] (h : Agrees j σ j') (R : F.Over j) (R' : F.Over j') : poly R' (y.map σ) (z.map σ) g = poly R y z g := by
  obtain ⟨U, u, p⟩ := b.exists_valid; obtain ⟨s, V, k, d, q⟩ := c.exists_apart u
  rw [← poly_move R s, ← poly_move R' s, show (z.map σ).move s = (z.move s).map σ by simp [Cyc.move, Cyc.map]]
  refine poly_ext F (width G v) (u.union k) fun M w => ?_
  rw [← b.number_eq (c.move s) R p q d w, ← (b.map h).number_eq ((c.move s).map h) R' (p.map σ) (q.map σ) d w]
  exact p.number_map q (h.local _) (b.root w Set.subset_union_left) (c.root w Set.subset_union_right) le_rfl

variable [IsRich K] [IsRich K']

theorem pair_eq_integral (R : F.Over j) : pair j e y z = ∫ g, e g * (poly R y z g).eval 0 :=
  (sheaf_pair _).trans (by congr! 4; exact b.poly_map c (σ := .id K) (fun _ _ _ _ => rfl) ..)

theorem pair_eq (R : F.Over j) : pair j e y z = ((R.sheaf y).box (R.sheaf z)).pair R.X (.refl _) fun _ => e := by rw [b.pair_eq_integral c R, sheaf_pair]

theorem pair_map (h : Agrees j σ j') : pair j' e (y.map σ) (z.map σ) = pair j e y z := by simp only [pair, sheaf_pair, b.poly_map c h (Classical.arbitrary _)]

end IsBundle

variable [IsRich K]

theorem pair_move (s) : pair j e y (z.move s) = pair j e y z := by simp only [pair, sheaf_pair, poly_move]

theorem poly_comm (R : F.Over j) : (poly R z y g⁻¹).eval 0 = (poly R y z g).eval 0 := by
  unfold poly; generalize R.sheaf y = Y; generalize R.sheaf z = Z
  obtain ⟨⟨U, p⟩, h, k⟩ := Y.exists_apart Z
  have h' : Y.LiesOn Uᶜᶜ := (compl_compl U).symm ▸ h
  have e (Y Z : Sheaf R.N G R.Q Unit) {U} (h : Y.LiesOn U) (k) (π : _ → Unit) (g) : (Y.box Z).poly R.X π g = (Y.mul Z h k).poly R.X π g := by
    obtain ⟨s, e⟩ := Sheaf.exists_move_mul h k; rw [← e, Sheaf.poly_move]
  have m : (Z.move p).move p⁻¹ = Z := Sheaf.ext (funext fun _ => by simp) rfl (by simp)
  have a := e _ (Y.move p⁻¹) (k.move p⁻¹) (Set.image_compl_eq p⁻¹.bijective ▸ h'.move p⁻¹)
  conv_lhs => rw [← Sheaf.poly_box_move _ _ p⁻¹, ← m, a]
  rw [← Sheaf.poly_box_move Y Z p, e _ _ h k, ← Sheaf.poly_move (Y.mul ..) p⁻¹, ← Sheaf.poly_mul_right (.move ..) _ _ fun _ => g⁻¹]
  refine .trans ?_ (Sheaf.euler_reindex _ (.sumComm ..) (.refl _) ..)
  rw [Sheaf.euler]; congr 2
  · ext1 <;> simp [funext_iff]; ac_rfl
  · ext (_ | _) <;> simp

theorem pair_comm (h : ∀ g, e g⁻¹ = e g) : pair j e z y = pair j e y z := by
  have := SteinbergRankThree.Haar.isInvInvariant (volume : Measure G)
  simp only [pair, sheaf_pair]; rw [← integral_inv_eq_self]; simp only [h, poly_comm]

end Cyc
end SteinbergForms
