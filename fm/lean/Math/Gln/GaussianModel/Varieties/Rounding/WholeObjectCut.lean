import Gln.GaussianModel.Varieties.Rounding.Koszul
import Gln.GaussianModel.Varieties.Rounding.NearlyAdditiveWeight
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.RankInHeart

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Round
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing Filter Topology FormsAsCovers.Hall.Angles GaussianVarieties.Round.Graded

theorem eq_zero_of_rank {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    {σ : Stability D} {X Y : D} {f : X ⟶ Y} {α β : ℝ} (a : σ.below β X) (b : σ.above (α - Real.pi / 2) Y) (l : β < α + Real.pi / 2) (z : (σ.rankFn α).r f ≤ 0) : f = 0 := by
  obtain ⟨C, _, t⟩ := IsTri.cone f
  obtain ⟨I, p, i, rfl, h, t, _, t'⟩ := exists_image t a.mono b
  rw [(σ.rankFn α).comp_inj p (rank_of_above t (σ.above_hi ..)), rank_of_below t' (σ.below_lo ..), dim_rankFn, σ.rk_eq_proj h.mono] at z
  have : IsZero I := by_contra fun n => z.not_gt <|
    σ.proj_pos (b := max β α) ⟨h.1, t'.isExt.below₂ (a.mono (by simp)) ((σ.below_lo ..).mono (by linarith [le_max_right β α, Real.pi_pos]))⟩ n (max_lt l (by angles))
  rw [this.eq_of_tgt p 0, zero_comp]

variable {r n : ℕ} {R : Type} [Ring R] [BigLength R] {B : Graded r} {ι : Type} {tw : ι → ℚ} {π : CatCenter B.Space} {X Y Z G : B.Space → (toric r).Mod R}

variable (tw π X) in
structure Whole where
  map {P Q : B.Free tw} : (P ⟶ Q) →+ ((T (tw P.a)).obj (X P.V) ⟶ (T (tw Q.a)).obj (X Q.V))
  map_comp {P Q S : B.Free tw} (f : P ⟶ Q) (g : Q ⟶ S) : map (f ≫ g) = map f ≫ map g
  map_x {V a b} (f : (⟨V, a⟩ : B.Free tw) ⟶ ⟨V, b⟩) (m) : degree m + tw a = tw b → f.1 = B.x m V → map f = (line (X V)).act _ _ (.single m 1)
  scalar (V) : ∀ g ∈ B.deg V V 0, ∃ u : X V ⟶ X V, ∀ a (f : (⟨V, a⟩ : B.Free tw) ⟶ ⟨V, a⟩), f.1 = g → map f = (T _).map u
  kills (P : B.Free tw) (f : P ⟶ P) : f.1 = π.app P.V → map f = 0

def Commutes (E : Whole tw π X) (F : Whole tw π Y) (u : ∀ V, X V ⟶ Y V) : Prop :=
  ∀ {P Q : B.Free tw} (f : P ⟶ Q), E.map f ≫ (T _).map (u _) = (T _).map (u _) ≫ F.map f

abbrev wide (n : ℕ) : {a : ℚ // |a| < n} → ℚ := Subtype.val

variable [NeZero r] {s : Scale r}

variable (s n R) in
structure Angles extends Stability ((toric r).Mod R) where
  standard : Standard s toStability
  turns (a : {a : ℚ // |a| < n}) : toSlicing.Turns toSlicing (T (wide n a)).obj 0.1
  speed : ∃ c, ∀ a : ℚ, toSlicing.Turns toSlicing (T a).obj (c * |(a : ℝ)|)

theorem exists_mass_twist (s : Scale r) (a : ℚ) : ∃ C ≥ 0, ∀ {R : Type} [Ring R] [BigLength R] (σ : Angles n R s) X, σ.mass ((T a).obj X) ≤ C * σ.mass X := by
  obtain ⟨C, h⟩ := (toric r).exists_esize_twist_le a
  have := s.one_le_C
  refine ⟨s.C * (C * s.C), by positivity, fun {R} _ _ σ X => ?_⟩
  have l : ‖(T a).obj X‖ ≤ C * ‖X‖ := (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) X.2.ne) (h R X.obj)).trans (by simp [FinPart.norm_def])
  grw [σ.standard.mass_le, l, σ.standard.norm_le, mul_assoc, mul_assoc]

namespace Angles
variable (σ : Angles n R s) {A A' C W : (toric r).Mod R} {β γ : ℝ} {a b : {a : ℚ // |a| < n}}

theorem cancel_left {i : A ⟶ A'} {p : A' ⟶ C} (t : IsTri i p) (x : σ.below β W) (y : σ.above γ C) (l : β ≤ γ + 2.9) {u v : (T (wide n a)).obj W ⟶ (T (wide n b)).obj A}
    (e : u ≫ (T _).map i = v ≫ (T _).map i) : u = v :=
  (t.map (T _)).cancel_left (((σ.turns a).below x).perp (((σ.turns b).above y).shift (θ := β + 0.1) (-1) (by push_cast; linarith [Real.pi_gt_d2]))) e

theorem cancel_right {i : A ⟶ A'} {p : A' ⟶ C} (t : IsTri i p) (x : σ.below β A) (y : σ.above γ W) (l : β ≤ γ + 2.9) {u v : (T (wide n a)).obj C ⟶ (T (wide n b)).obj W}
    (e : (T _).map p ≫ u = (T _).map p ≫ v) : u = v :=
  (t.map (T _)).cancel_right ((((σ.turns a).below x).shift (θ := γ - 0.1) 1 (by push_cast; linarith [Real.pi_gt_d2])).perp ((σ.turns b).above y)) e

variable {E : Whole (wide n) π Y} {i : ∀ V, X V ⟶ Y V} {p : ∀ V, Y V ⟶ Z V}

theorem fibre {F : Whole (wide n) π Z} (h : Commutes E F p) (t : ∀ V, IsTri (i V) (p V)) (x : ∀ V, σ.below β (X V)) (z : ∀ V, σ.above γ (Z V)) (l : β ≤ γ + 2.9) :
    ∃ S : Whole (wide n) π X, Commutes S E i := by
  choose m e using fun (P Q : B.Free (wide n)) (f : P ⟶ Q) => ((t _).map (T _)).lift ((T _).map (i _) ≫ E.map f) (by rw [Category.assoc, h, ((t _).map _).zero_assoc, zero_comp])
  have ext {V W a b u v} := σ.cancel_left (a := a) (b := b) (u := u) (v := v) (t V) (x W) (z V) l
  refine ⟨⟨.mk' (m _ _) fun f g => ext (by rw [Preadditive.add_comp, e, e, e, map_add, Preadditive.comp_add]),
    fun f g => ext (by simp only [AddMonoidHom.mk'_apply]; rw [Category.assoc, e, e, reassoc_of% e, E.map_comp]),
    fun f m d k => ext (by rw [AddMonoidHom.mk'_apply, e, E.map_x f m d k, line_natural]), fun V g d => ?_,
    fun P f k => ext (by rw [AddMonoidHom.mk'_apply, e, E.kills P f k, comp_zero, zero_comp])⟩, fun f => e _ _ f⟩
  obtain ⟨u, k⟩ := E.scalar V g d
  obtain _ | ⟨⟨a⟩⟩ := isEmpty_or_nonempty {a : ℚ // |a| < n}; · exact ⟨0, isEmptyElim⟩
  obtain ⟨v, q⟩ := (T (wide n a)).map_surjective (m ⟨V, a⟩ ⟨V, a⟩ ⟨g, cast_mem d⟩)
  have : v ≫ i V = i V ≫ u := (T (wide n a)).map_injective (by rw [Functor.map_comp, q, e, k _ _ rfl, Functor.map_comp])
  exact ⟨v, fun a f c => ext (by rw [AddMonoidHom.mk'_apply, e, k a f c, ← Functor.map_comp, ← this, Functor.map_comp])⟩

theorem quotient (t : ∀ V, IsTri (i V) (p V)) (h : ∀ {P Q : B.Free (wide n)} (f : P ⟶ Q), (T _).map (i _) ≫ E.map f ≫ (T _).map (p _) = 0)
    (x : ∀ V, σ.below β (X V)) (z : ∀ V, σ.above γ (Z V)) (l : β ≤ γ + 2.9) : ∃ F : Whole (wide n) π Z, Commutes E F p := by
  choose m e using fun (P Q : B.Free (wide n)) (f : P ⟶ Q) => ((t _).map (T _)).desc _ (h f)
  have ext {V W a b u v} := σ.cancel_right (a := a) (b := b) (u := u) (v := v) (t V) (x V) (z W) l
  refine ⟨⟨.mk' (m _ _) fun f g => ext (by rw [Preadditive.comp_add, e, e, e, map_add, Preadditive.add_comp]),
    fun f g => ext (by simp only [AddMonoidHom.mk'_apply]; rw [e, reassoc_of% e, e, E.map_comp, Category.assoc]),
    fun f m d k => ext (by rw [AddMonoidHom.mk'_apply, e, E.map_x f m d k, line_natural]), fun V g d => ?_,
    fun P f k => ext (by rw [AddMonoidHom.mk'_apply, e, E.kills P f k, comp_zero, zero_comp])⟩, fun f => (e _ _ f).symm⟩
  obtain ⟨u, k⟩ := E.scalar V g d
  obtain _ | ⟨⟨a⟩⟩ := isEmpty_or_nonempty {a : ℚ // |a| < n}; · exact ⟨0, isEmptyElim⟩
  obtain ⟨v, q⟩ := (T (wide n a)).map_surjective (m ⟨V, a⟩ ⟨V, a⟩ ⟨g, cast_mem d⟩)
  have : p V ≫ v = u ≫ p V := (T (wide n a)).map_injective (by rw [Functor.map_comp, q, e ⟨V, a⟩ ⟨V, a⟩, k _ _ rfl, Functor.map_comp])
  exact ⟨v, fun a f c => ext (by rw [AddMonoidHom.mk'_apply, e, k a f c, ← Functor.map_comp, ← this, Functor.map_comp])⟩

theorem exists_perp : ∃ c > 0, ∀ {A C β γ}, σ.below β A → σ.above γ C → ∀ {a b : ℚ}, β + c * |(b - a : ℝ)| ≤ γ → Perp ((T a).obj A) ((T b).obj C) := by
  obtain ⟨c, h⟩ := σ.speed
  refine ⟨max c 1, by positivity, fun {A C β γ} x y a b l => ?_⟩
  grw [← le_max_left c 1] at l
  exact ((Perp.map_iff (T a)).2 (x.perp ((h (b - a)).above y))).of_iso (.refl _) (ObjectProperty.isoMk _ (((toric r).twistAdd R _ _ _ (sub_add_cancel b a)).app C.obj))

theorem cut (j : ∀ V, Y V ⟶ G V) (h : ∀ {P Q : B.Free (wide n)} (f : P ⟶ Q), ∃ g, (T _).map (j _) ≫ g = E.map f ≫ (T _).map (j _)) (atom : σ.meas (G B.unit) {γ} = 0)
    (t : ∀ V, IsTri (i V) (j V ≫ σ.hiπ γ _)) (x : ∀ V, σ.below β (X V)) (l : β ≤ γ + 2.9) :
    ∃ F : Whole (wide n) π fun V => σ.hi γ (G V), Commutes E F fun V => j V ≫ σ.hiπ γ _ := by
  obtain ⟨c, c0, perp⟩ := σ.exists_perp
  let o (δ) {P Q : B.Free (wide n)} (f : P ⟶ Q) := (T _).map (i _) ≫ E.map f ≫ (T _).map (j _ ≫ σ.hiπ δ _)
  have base {δ} {P Q : B.Free (wide n)} (f : P ⟶ Q) (l : γ + c * |(Q.a.1 - P.a.1 : ℝ)| ≤ δ) : o δ f = 0 := by
    obtain ⟨g, e⟩ := h f
    obtain ⟨v, k⟩ := ((σ.isTri γ _).map (T _)).desc (g ≫ (T _).map (σ.hiπ δ _)) (perp (σ.below_lo ..) (σ.above_hi ..) l _)
    simp only [o]; rw [Functor.map_comp, ← reassoc_of% e, ← k, ← Functor.map_comp_assoc _ (j _), ((t _).map _).zero_assoc, zero_comp]
  have add (δ) {P Q : B.Free (wide n)} (f g : P ⟶ Q) : o δ (f + g) = o δ f + o δ g := by simp only [o, map_add, Preadditive.add_comp, Preadditive.comp_add]
  have near {δ} (lt : γ < δ) {a b} (f : (⟨B.unit, a⟩ : B.Free (wide n)) ⟶ ⟨B.unit, b⟩) : o δ f = 0 := by
    obtain ⟨η, η0, small⟩ := exists_pos_rat_lt (lt_min (div_pos (sub_pos.2 lt) c0) (Rat.cast_pos.2 (sub_pos.2 a.2)))
    rw [lt_min_iff, lt_div_iff₀' c0, Rat.cast_lt] at small
    obtain ⟨g, z, e⟩ := (AddSubgroup.closure_le ((AddMonoidHom.mk' _ (add δ (P := ⟨B.unit, a⟩) (Q := ⟨B.unit, b⟩))).ker.map Graded.forget.mapAddHom)).2 (by
      rintro _ ⟨m, d, l, e, g, k, rfl⟩
      replace e : d + degree m = b - a := by rwa [NNRat.cast_sum] at e
      let Q : B.Free (wide n) := ⟨B.unit, a + d, by grw [abs_add_le]; linarith only [l, small.2]⟩
      let g' : ⟨B.unit, a⟩ ⟶ Q := ⟨g, cast_mem k (add_sub_cancel_left ..).symm⟩
      refine ⟨g' ≫ ⟨B.x m _, cast_mem (a := degree m) (B.x_mem ..) (by simp only [Q, wide]; linarith only [e])⟩, show _ ≫ E.map _ ≫ _ = 0 from ?_, rfl⟩
      rw [E.map_comp, E.map_x (a := Q.a) _ m (by simp only [Q, wide]; linarith only [e]) rfl, Category.assoc, ← line_natural,
        reassoc_of% (show _ ≫ _ = 0 from base (δ := δ) g' (by simp only [Q, Rat.cast_add, add_sub_cancel_left]; grw [← Rat.cast_abs, l]; linarith only [small.1])), zero_comp])
      (B.narrow _ η η0 _ f.2)
    exact Graded.hom_ext e ▸ z
  have unit {a b} (f : (⟨B.unit, a⟩ : B.Free (wide n)) ⟶ ⟨B.unit, b⟩) : o γ f = 0 := by
    obtain ⟨C, -, le⟩ := exists_mass_twist (n := n) s b
    refine eq_zero_of_rank (α := γ - 0.1 + Real.pi / 2) ((σ.turns a).below (x _)) ((σ.turns b).above (σ.above_hi ..)).mono (by linarith [Real.pi_gt_d2]) ?_
    refine (ge_of_tendsto ((σ.tendsto_mass_lo γ (σ.hi γ (G B.unit))).const_mul C) (eventually_nhdsWithin_of_forall fun δ lt => ?_)).trans
      (by simp [σ.meas_hi atom, Set.Iic_inter_Ioi])
    obtain ⟨v, e⟩ := ((σ.isTri δ _).map (T _)).lift (o γ f) <| by
      obtain ⟨v, e⟩ := (σ.isCut δ (G B.unit)).desc (σ.above_hi ..) (σ.hiπ γ _ ≫ σ.hiπ δ _)
      simpa only [o, Category.assoc, ← Functor.map_comp, e, zero_comp] using near lt f =≫ (T _).map v
    grw [← e, (σ.rankFn _).left, (σ.rankFn _).le_tgt, dim_rankFn, σ.rk_le_mass]; exact le σ _
  have comp {P Q S : B.Free (wide n)} {f : P ⟶ Q} {g : Q ⟶ S} (x : o γ f = 0) (y : o γ g = 0) : o γ (f ≫ g) = 0 := by
    obtain ⟨v, e⟩ := ((t _).map (T _)).desc _ y
    simpa only [o, E.map_comp, Category.assoc, e, zero_comp] using x =≫ v
  have retract {P : B.Free (wide n)} {p : (P ⟶ P) → Prop} (add : ∀ f g, p f → p g → p (f + g)) (base : ∀ (i : P ⟶ ⟨B.unit, P.a⟩) q, p (i ≫ q)) : p (𝟙 P) := by
    obtain ⟨f, e, h⟩ := retract_induction P.V (p := fun g => ∃ f : P ⟶ P, f.1 = g ∧ p f) (fun _ _ ⟨f, e, h⟩ ⟨g, e', h'⟩ => ⟨f + g, congr($e + $e'), add f g h h'⟩)
      fun i a q b => ⟨_, by rfl, base ⟨i, cast_mem a⟩ ⟨q, cast_mem b⟩⟩
    exact (Graded.hom_ext e : f = 𝟙 P) ▸ h
  refine σ.quotient t (fun {P Q} f => show o γ f = 0 from ?_) x (fun _ => σ.above_hi ..) l
  rw [← Category.id_comp f, ← Category.comp_id f]
  refine retract (p := fun g => o γ (g ≫ f ≫ 𝟙 _) = 0) (fun _ _ a b => by rw [Preadditive.add_comp, add, a, b, add_zero]) fun i q => ?_
  refine retract (p := fun g => o γ ((i ≫ q) ≫ f ≫ g) = 0) (fun _ _ a b => by rw [Preadditive.comp_add, Preadditive.comp_add, add, a, b, add_zero]) fun i' q' => ?_
  simpa only [Category.assoc] using comp (base i (by simp)) (comp (unit (q ≫ f ≫ i')) (base q' (by simp)))

end Angles
end GaussianVarieties.Round
