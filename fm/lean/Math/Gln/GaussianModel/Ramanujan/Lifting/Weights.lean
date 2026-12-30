import Gln.GaussianModel.Ramanujan.Lifting.SpecialFibreLength
import Gln.GaussianModel.Ramanujan.Lifting.FrobeniusRootWeight
import Gln.GaussianModel.Ramanujan.Lifting.FlatLimitIntersection
import Gln.GaussianModel.Ramanujan.Pairing.OnFibre.Main
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Parameters

namespace RamanujanBound.Lift
open CategoryTheory Limits Variety Filter GrMod Pairing

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {P : Variety k} [P.Projective] [P.Integral] {Γ Ω : Type} [Group Γ]
  [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ] {π : P.Covering Γ} {O : π.Operators 𝒞} {B : P.Params}

theorem source {C : ℕ → LenCat k} (L : ∀ n, O.Start p (C n) (C (n + 1))) (hB : B.Regular) {h : P.G} (hh : P.Polarises h) :
    Source (glue fun n => (L n).module) B h := by
  refine ⟨hh, flat_glue _, (eventually_far.2 hh.ample.eventually).mono fun _ a n U => ?_, fun n U => ?_, -h, fun n U => ?_⟩ <;> rw [red_glue L U]
  exacts [(L n).good _ a, ((L n).deep _ hh.ample).regularSeq hh.ample hB, (L n).deep _ hh.ample]

theorem summand {D D' : LenCat k} (L : O.Start p D D') {V : π.Compact} {W A N} {r : (near L V).obj W ⟶ N} {i} (ir : i ≫ r = 𝟙 _)
    (ri : r ≫ i = (colour L V A).app W) {g} (good : ((L.sheaf.obj W).tensor V.V).el.Good g) :
    (under N).el.Good g ∧ len (N.obj g) = 𝒞.mass A * V.V.rootEuler p g * len W := by
  have := mono_of_mono_fac ir
  have := epi_of_epi_fac ir
  refine ⟨.retract ?_ (underMap i).el (underMap r).el fun m => ?_, ?_⟩
  · rw [show under ((near L V).obj W) = _ from under_module _]; exact good_sat.2 good.higher
  · simpa only [modMap_comp, modMap_id] using! congr(modMap (FreydMitchellEmbedding D') $(show underMap i ≫ underMap r = 𝟙 _ from hom_ext (GrMod.congr_app ir ·:)) m)
  · rw [← L.euler, Colouring.euler_of_good_tensor _ A good]; exact (rank_eq_len (r.app g) (i.app g) (GrMod.congr_app ri g)).symm

theorem killed_of_presents {D : LenCat k} {E F : P.Sheaf D} {q : E ⟶ F} (h : ∀ b, Presents q.el (B.ideal • ⊤) b) (v a b) : F.act a b (B.eqn v) = 0 := by
  obtain rfl | n := eq_or_ne a (b - (B.form v).deg); swap
  · exact F.act_of_ne (B.form v).mem (mt eq_sub_of_add_eq' n)
  have := Abelian.hasFiniteBiproducts (C := D)
  exact (exact_of_presents (s := B.form) (h _)).1.1 _ _ (by simpa using Limits.biproduct.ι _ v ≫= (exact_of_presents (s := B.form) (h b)).2.zero)

theorem killed_of_mono {𝒜 : P.Alg} {D : LenCat k} {M N : GrMod 𝒜.deg D} (i : M ⟶ N) [Mono i] {x} (h : ∀ a b, (under N).act a b x = 0) (a b) :
    (under M).act a b x = 0 := (cancel_mono (i.app b)).1 ((i.comm ..).trans ((_ ≫= h a b).trans (by simp)))

theorem on_fibre {C : ℕ → LenCat k} (L : ∀ n, O.Start p (C n) (C (n + 1))) {h : P.G} (H : Source (glue fun n => (L n).module) B h) : ∃ w : P.G → ℝ,
    (∀ᶠ g in far h, ∀ n W N (q : (L n).module.obj W ⟶ N), (∀ b, Presents (underMap (𝒜 := O.toAlg) q).el (B.ideal • ⊤) b) → (under N).el.Good g) ∧
    ∀ᶠ g in far h, ∀ n W N (q : (L n).module.obj W ⟶ N), (∀ b, Presents (underMap (𝒜 := O.toAlg) q).el (B.ideal • ⊤) b) → len (N.obj g) = w g * len W := by
  choose w hw using exists_len (fun i => B.form (order B i)) (P.rootSections p)
  have e (n W) : (glue fun n => (L n).module).map (Fam.val ((Tors.triv _).obj W)) = (L n).module.obj W := glue_val ..
  refine ⟨fun g => w (g - ∑ i, (B.form (order B i)).deg), H.good_quot.mono fun g good n W => ?_, (far_sub H.koszul (∑ i, (B.form (order B i)).deg)).mono
    fun g ex n W => ?_⟩ <;> rw [← e] <;> intro N q pres
  · exact good n _ _ _ pres
  · simpa only [sub_add_cancel] using hw (g - ∑ i, (B.form (order B i)).deg) (underMap (𝒜 := O.toAlg) q) (len W) ((L n).len_obj W)
      (fun i ne => ex n _ i (by simpa using ne)) (by rw [range_order fun v => (B.form v).val]; exact pres _)

variable (c : Coords P) {z : P.Point} (hz : z ∈ π.Z) (S : Sections k O.deg (eqns O.toAlg B)) (Z : Fin (c.r + 1) → ℝ) (φ : (𝒞 → ℝ) →ₗ[ℝ] ℝ)

def HasValues : Prop := ∀ {D : LenCat k} {N : GrMod O.deg D} {g w}, (∀ n : ℕ, (under N).el.Good (n • c.S.deg + g)) →
  (∀ v a b, (under N).act a b (B.eqn v) = 0) → (∀ {D' : LenCat k} {t} (F : LenFunctor k D D' t), c.cls O B.ideal hz ((N.twist g).map F.toFunctor) = t • w) →
  S.Weighs (N.twist g) (∑ n, Z n * len (N.obj (n.1 • c.S.deg + g)) + φ w)

namespace HasValues
variable {c hz S Z φ} [π.Smooth] (H : HasValues c hz S Z φ) (le : B.ideal ≤ z.ideal) (perfect : (P.cut B.ideal).Perfect (cutSheaf B.ideal z))
  {D D' : LenCat k} {W : D} {N : GrMod O.deg D'} {g : P.G}
include H le perfect

theorem fibre (add : Variety.IsAdditive π.Z fun V : P.Mod => V.rootEuler p 0) (L : O.Start p D D') {q : L.module.obj W ⟶ N} {w : P.G → ℝ}
    (pres : ∀ b, Presents (underMap (𝒜 := O.toAlg) q).el (B.ideal • ⊤) b) (good : ∀ n : ℕ, (under N).el.Good (n • c.S.deg + g))
    (lens : ∀ n : ℕ, len (N.obj (n • c.S.deg + g)) = w (n • c.S.deg + g) * len W) :
    S.Weighs (N.twist g) ((∑ n, Z n * w (n.1 • c.S.deg + g) + z.sheaf.rootEuler p g * φ 𝒞.mass) * len W) := by
  convert H good (killed_of_presents pres) fun F => (c.cls_label hz le perfect L F (add.mono (upper.Ici_subset hz)) (by simp [rootEuler_twist]) pres g).trans
    ((mul_smul ..).trans (mul_smul ..)) using 1
  simp only [lens, map_smul, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul]; ring

theorem colour (weight : IsWeight π.Z fun V : P.Mod => V.rootEuler p 0) (L : O.Start p D D') {T : π.Piece} {J : Ideal P.A} [P.Homog J]
    (base : P.zeros J ⊆ T.base) (sub : B.ideal ≤ J) {A : 𝒞} {r : (near L (T.cyclic J base)).obj W ⟶ N} {i} (ir : i ≫ r = 𝟙 _)
    (ri : r ≫ i = (colour L (T.cyclic J base) A).app W) (good : ∀ n : ℕ, ((L.sheaf.obj W).tensor (T.cyclic J base).V).el.Good (n • c.S.deg + g)) :
    S.Weighs (N.twist g) (((∑ n, Z n * (((P.O.quot J).twist g).twist (n.1 • c.S.deg)).rootEuler p 0) * 𝒞.mass A +
      φ (overlap A (crossOn (·.rootEuler p 0) le T (((P.cutMap B.ideal).pull (P.O.quot J)).twist g)))) * len W) := by
  have s (j : ℕ) := summand L (V := T.cyclic J base) ir ri (good j)
  obtain ⟨u, v⟩ := weight.onPiece hz T
  have o : IsOverlap p z T A fun V => overlap A (onPiece z (·.rootEuler p 0) T V) := ⟨u.map (overlap A), fun {y γ} l m g A' => by
    rw [v y γ l m _ (y.over.twist g), ← 𝒞.mass_smul (π.move z y), 𝒞.smul_inf]; simp [overlap, rootEuler_twist, mul_smul]⟩
  have := mono_of_mono_fac ir
  convert H (N := N) (fun j => (s j).1) (fun v => killed_of_mono i (near_act L (V := T.cyclic J base)
    (Quotient.ind fun x => (Submodule.Quotient.mk_eq_zero _).2 (J.mul_mem_right x (B.ideal_le.1 sub v))) W))
      fun F => (c.cls_colour hz perfect L F base sub o ir ri g).trans (mul_smul ..) using 1
  rw [weight.map_crossOn le perfect hz _ base, map_smul, add_mul, Finset.sum_mul, Finset.sum_mul]
  exact congrArg₂ _ (Finset.sum_congr rfl fun _ _ => by rw [(s _).2, rootEuler_twist, rootEuler_twist, zero_add]; ring) (mul_comm ..)

end HasValues

end RamanujanBound.Lift
