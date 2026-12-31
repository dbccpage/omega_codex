import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.RationalDegreeRing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.FunctorRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.SubspacesFromHeart

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Finset Real FormsAsCovers.Hall.Angles
open GaussianFoundations.Laurent (OpField)
open GenericFibreTheory.Rational (toQuot)
open FormsAsCovers.Rate.Roof (Row rowIso)
variable {G B S k : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField k] {r : ℕ} {K ε ν : ℝ}

structure HeartRankDatum (L : Line 𝒜 r) (k : Type) [OpField k] (K ε ν : ℝ) where
  F : GrMod L.grade (ModuleCat.{0} kᵐᵒᵖ) ⥤ GrMod L.grade (ModuleCat.{0} kᵐᵒᵖ)
  [additive : F.Additive]
  [derives : Derives L.axes L.axes F]
  τ : Stability (L.levels.divisible.setting kᵐᵒᵖ one_pos).D
  j : ℤ
  good : Regular.Good τ (Ordinary.ideal r) K
  finite (X : L.axes.Mod kᵐᵒᵖ) : isFin _ ((derive L.axes L.axes F).obj X.obj)
  computes : Ordinary.Computes τ 0 ε fun X : L.axes.Mod kᵐᵒᵖ => (((derive L.axes L.axes F).obj X.obj).hl 0 j).toReal / ν
  pos : 0 < ε ∧ 0 < ν

attribute [instance] HeartRankDatum.additive HeartRankDatum.derives

namespace HeartRankDatum
variable {L : Line 𝒜 r} (O : HeartRankDatum L k K ε ν)

abbrev D := derive L.axes L.axes O.F

theorem computes' : Ordinary.Computes (O.τ.rotate (O.j * π)) 0 ε fun X : L.axes.Mod kᵐᵒᵖ => ((O.D.obj X.obj).hl 0 0).toReal / ν := fun X J => by
  have e (i j : ℤ) : (O.D.obj (X⟦i⟧).obj).hl 0 j = (O.D.obj X.obj).hl 0 (j + i) := (cohomologyLength_congr₂ ((((isFin _).ι ⋙ O.D).commShiftIso i).app X) ..).trans (cohomologyLength_shift₂ ..)
  rw [Stability.mass_rotate]
  refine le_trans ?_ (O.computes X (J.map (addRightEmbedding (-O.j))))
  rw [sum_map]; refine (sum_congr rfl fun i _ => ?_).le
  rw [← Stability.rk_shift, ← neg_neg (O.j * π), Ordinary.rk_rotate, Stability.rk_shift]; simp [e, add_mul, add_comm]

theorem near {X Y : L.axes.Mod kᵐᵒᵖ} (f : X ⟶ Y) : letI τ := O.τ.rotate (O.j * π)
    |(hrank (O.D.map f.hom) 0 0).toReal / ν - (τ.rankFn 0).r f| ≤ 3 * ε * (τ.mass X + τ.mass Y) := by
  have fin {A B : L.axes.Mod kᵐᵒᵖ} (f : A ⟶ B) := ne_top_of_le_ne_top (cohomologyLength_ne_top₂ (O.finite A) 0 0) (hrank_le_src (O.D.map f.hom) 0 0)
  have id (A : L.axes.Mod kᵐᵒᵖ) : hrank (O.D.map (𝟙 A :).hom) 0 0 = (O.D.obj A.obj).hl 0 0 := congrArg (hrank · 0 0) (O.D.map_id _)
  have := O.pos.2
  refine near_rank (τ := O.τ.rotate (O.j * π)) (ρ := fun {A B : L.axes.Mod kᵐᵒᵖ} (f : A ⟶ B) => (hrank (O.D.map f.hom) 0 0).toReal / ν) (fun f => ?_) (fun e => ?_) (fun t => ?_)
    (by simpa only [id] using O.computes') f O.pos.1.le <;> rw [id]
  · rw [abs_of_nonneg (by positivity)]; gcongr; exacts [cohomologyLength_ne_top₂ (O.finite _) 0 0, hrank_le_src ..]
  · rw [id]; exact congr(($(cohomologyLength_congr₂ (O.D.mapIso ((isFin _).ι.mapIso e)) 0 0)).toReal / ν)
  · rw [← add_div, ← ENNReal.toReal_add (fin _) (fin _), cohomologyLength_eq_hrank_add ((FinPart.isTri_iff.1 t).map O.D) 0 0]

abbrev sight : Sight r k K (3 * ε) ν where
  s := L.levels.divisible.setting kᵐᵒᵖ one_pos
  τ := O.τ.rotate (O.j * π)
  ideal := ⟨_, Ordinary.good_rotate O.good _, fun v => by
    rw [_root_.smul_apply, smul_eq_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; simp⟩
  H := (isFin _).ι ⋙ O.D ⋙ Row L.axes _ 0 0
  additive := inferInstanceAs ((isFin _).ι ⋙ O.D ⋙ Row L.axes _ 0 0).Additive
  near f := (congrArg (|ENNReal.toReal · / _ - _|) (Rate.Roof.hrank_eq (O.D.map ((isFin _).ι.map f)) 0 0)).ge.trans (O.near f)

def unit : O.F ⋙ GrMod.eval _ _ 0 ⋙ toQuot _ ⟶ L.axes.of _ ⋙ O.D ⋙ Row L.axes _ 0 0 :=
  O.F.whiskerLeft (Functor.whiskerRight (L.axes.toH₀ _ 0) _ ≫ (HomologicalComplex.single _ (.up ℤ) 0).whiskerLeft (rowIso L.axes _ 0 0).hom) ≫
    Functor.whiskerRight (deriveOf L.axes L.axes O.F).inv (Row L.axes _ 0 0)

theorem isIso_unit {N} (h : L.axes.Good (O.F.obj N) 0) : IsIso (O.unit.app N) := by
  have := (good_iff.1 h).1
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (@IsIso.comp_isIso _ _ _ _ _ _ _ ((toQuot _).map_isIso ((L.axes.toH₀ _ 0).app (O.F.obj N))) ((rowIso L.axes _ 0 0).app _).isIso_hom)
    ((Row L.axes _ 0 0).mapIso ((deriveOf L.axes L.axes O.F).app N)).isIso_inv

def iso {N V} (h : L.axes.Good (O.F.obj N) 0) (fin) (e : V ≅ (O.F.obj N).obj 0) : (toQuot _).obj V ≅ O.sight.H.obj ⟨(L.axes.of _).obj N, fin⟩ :=
  (toQuot _).mapIso e ≪≫ @asIso _ _ _ _ (O.unit.app N) (O.isIso_unit h)

theorem iso_comm {N N' V V'} (h h' fin fin') (e : V ≅ (O.F.obj N).obj 0) (e' : V' ≅ (O.F.obj N').obj 0) (φ : N ⟶ N') {f : V ⟶ V'}
    (w : ∀ v, e'.hom (f v) = (O.F.map φ).app 0 (e.hom v)) :
    (toQuot _).map f ≫ (O.iso h' fin' e').hom = (O.iso h fin e).hom ≫ O.sight.H.map (ObjectProperty.homMk ((L.axes.of _).map φ)) := by
  replace w : f ≫ e'.hom = e.hom ≫ (O.F.map φ).app 0 := ModuleCat.hom_ext (LinearMap.ext w)
  simp only [iso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, w, Functor.map_comp_assoc]; exact _ ≫= O.unit.naturality φ

theorem pure {N} (h : L.axes.Good (O.F.obj N) 0) (fin) : Ordinary.Total (fun j => O.sight.τ.rk (j * π) ⟨(L.axes.of _).obj N, fin⟩)
    ((elen ((O.F.obj N).obj 0)).toReal / ν + ε * O.sight.τ.mass ⟨_, fin⟩) := fun J => by
  grw [← O.computes' ⟨_, fin⟩ J]
  have e (i : ℤ) := (cohomologyLength_congr₂ ((((isFin _).ι ⋙ O.D).commShiftIso i).app ⟨_, fin⟩) 0 0).trans <| (cohomologyLength_shift₂ ..).trans <|
    (cohomologyLength_congr₂ ((deriveOf L.axes L.axes O.F).app N) ..).trans (cohomologyLength_of_good₂ h _)
  have := O.pos.2
  refine le_trans ?_ (add_le_add (show ∑ j ∈ J, (if j = 0 then (elen ((O.F.obj N).obj 0)).toReal / ν else 0) ≤ _ by rw [sum_ite_eq']; split; rfl; positivity) le_rfl)
  rw [← sum_add_distrib]; refine sum_le_sum fun j _ => ?_
  grw [← neg_le_abs]; dsimp only; erw [e]; split <;> simp [*]

end HeartRankDatum

namespace Line
variable (L : Line 𝒜 r) {M : GrMod 𝒜 (ModuleCat.{0} kᵐᵒᵖ)} {a b s : G} {t t' : ℚ}

theorem eq_cen {y : Subring.center (Rees L.part)} {x : Subring.center B} (m : y.1 ∈ L.grade t) (e : Rees.val _ y.1 = x) : y = L.cen t x :=
  Subtype.ext (Rees.ext m (L.cen_mem ..) (e.trans (L.val_cen (e ▸ Rees.val_mem m)).symm))

def lift (u : Shifted M s) (h : a + s = b) : L.mod M a ⟶ L.mod M b := ⟨fun t => ModuleCat.ofHom (u.app (L.deg t + a) (L.deg t + b)),
  fun _ _ _ => ModuleCat.hom_ext (LinearMap.ext (u.comm (by rw [add_assoc, h]) (by rw [add_assoc, h]) _))⟩

def twist (h : a + L.deg t = b) : (L.mod M a).twist t ≅ L.mod M b := Axes.Hom.isoMk' (fun s => castIso M (by rw [← h, map_add]; abel)) fun p q x m =>
  Axes.Hom.cast_comm M _ _ (mod_act m (by abel)) (mod_act m (by abel)) rfl

theorem act_cast {c} (e : b = c) (x) : M.act a b x ≫ (castIso M e).hom = M.act a c x := by subst e; simp [castIso]

theorem times_twist {z : Subring.center B} (m : z.1 ∈ L.part t) (h : a + L.deg t = b) (e : a + s = b) :
    (toTwistF _ _ (L.cen t z) t).app (L.mod M a) ≫ (L.twist h).hom = L.lift (.central M s z) e := GrMod.hom_ext fun _ =>
  (mod_act (L.cen_mem ..) rfl =≫ _).trans ((act_cast (by rw [← h, map_add]; abel) _).trans (congrArg _ (L.val_cen m)))

theorem mul_twist {z : Subring.center B} {c} (m : z.1 ∈ L.part (t' - t)) (h : a + L.deg t = b) (h' : a + L.deg t' = c) (e : b + s = c) :
    (twistMultiplication _ _ (L.cen (t' - t) z) t t').app (L.mod M a) ≫ (L.twist h').hom = (L.twist h).hom ≫ L.lift (.central M s z) e := GrMod.hom_ext fun _ =>
  Axes.Hom.cast_comm M (by rw [← h, map_add]; abel) (by rw [← h', map_add]; abel) (mod_act (L.cen_mem ..) (by abel)) rfl (L.val_cen m)

def turn (h : a + L.deg t = b) : (L.axes.twist _ t).obj ((L.axes.of _).obj (L.mod M a)) ≅ (L.axes.of _).obj (L.mod M b) := (L.axes.twistOf _ t).app _ ≪≫ (L.axes.of _).mapIso (L.twist h)

theorem times_turn {z : Subring.center B} (m : z.1 ∈ L.part t) (h : a + L.deg t = b) (e : a + s = b) :
    (L.axes.toTwist _ (L.cen t z) t).app _ ≫ (L.turn h).hom = (L.axes.of _).map (L.lift (.central M s z) e) :=
  (toTwist_of_assoc ..).trans (((L.axes.of _).map_comp ..).symm.trans (congrArg _ (L.times_twist m h e)))

theorem mul_turn {z : Subring.center B} {c} (m : z.1 ∈ L.part (t' - t)) (h : a + L.deg t = b) (h' : a + L.deg t' = c) (e : b + s = c) :
    (L.axes.mul _ (L.cen (t' - t) z) t t').app _ ≫ (L.turn h').hom = (L.turn h).hom ≫ (L.axes.of _).map (L.lift (.central M s z) e) :=
  by with_unfolding_all exact
    ((CommSq.mk (deriveMap_of L.axes L.axes (twistMultiplication _ _ (L.cen (t' - t) z) t t') (L.mod M a))).vert_comp ((CommSq.mk (L.mul_twist m h h' e)).map (L.axes.of _))).w

variable {L}
theorem Good.isFin (g : L.Good M a t) (fin : ∀ a, elen (M.obj a) ≠ ⊤) : isFin _ ((L.axes.of _).obj (L.mod M a)) :=
  fin_of_good (g := t) fun _ => ⟨g _ (le_add_of_nonneg_right (nsmul_nonneg zero_le_one _)), fin _⟩

theorem Good.exists_poly (g : L.Good M a 0) (fin : ∀ a, elen (M.obj a) ≠ ⊤) : ∃ p : Polynomial ℝ, p.natDegree ≤ r ∧ ∀ t ≥ 0, (elen (M.obj (L.deg t + a))).toReal = p.eval (t : ℝ) :=
  (L.levels.divisible.exists_poly ⟨_, g.isFin fin⟩).imp fun p h => ⟨h.1, fun t l => by
    have e (j) : ((L.axes.of _).obj (L.mod M a)).hl (L.levels.divisible.deg t) j = _ := cohomologyLength_of_good₂ (g t l) j
    rw [← h.2, chi, finsum_eq_single _ 0 fun j ne => by rw [e]; simp [ne], e]; simp⟩

end Line

def Spanning (𝒜 : G → S) (deg : ℚ →+ G) {n : ℕ} (θ : ℚ) (z : Fin (n + 1) → Subring.center B) : Prop :=
  0 < θ ∧ (∀ i, (z i).1 ∈ 𝒜 (deg θ)) ∧ ∀ᶠ s in .atTop, ∀ y ∈ 𝒜 (deg s), ∃ c : _ → B, (∀ i, c i ∈ 𝒜 (deg (s - θ))) ∧ ∑ i, c i * z i = y

structure View (V : Sight r k K ε ν) {W : GrMod 𝒜 (ModuleCat.{0} kᵐᵒᵖ)} (Z : GradedSubmodules W) (Op : ∀ ⦃s⦄, Shifted W s → Prop) (deg : ℚ →+ G) (Δ : Set G) (own : Subring B) where
  ob : Δ → V.s.D
  iso (a : Δ) : (toQuot _).obj ((GradedSubmodules.quot Z).obj a) ≅ V.H.obj (ob a)
  keeps {s : G} {u : Shifted W s} {a b : G} : Op u → a + s = b → Z.1 a ≤ (Z.1 b).comap (u.app a b)
  lift {s : G} {u : Shifted W s} {a b : Δ} (op : Op u) (h : a + s = b) :
    ∃ f, (toQuot _).map (ModuleCat.ofHom (Submodule.mapQ _ _ _ (keeps op h))) ≫ (iso b).hom = (iso a).hom ≫ V.H.map f
  scalar (z : Subring.center B) (a b : Δ) : ob a ⟶ ob b
  scalar_eq (z : Subring.center B) (a b : Δ) : (toQuot _).map ((GradedSubmodules.quot Z).act a b z) ≫ (iso b).hom = (iso a).hom ≫ V.H.map (scalar z a b)
  twist {a b : Δ} {t : ℚ} : a + deg t = b → ((V.s.T t).obj (ob a) ≅ ob b)
  times (z : Subring.center B) (t : ℚ) : 𝟭 _ ⟶ V.s.T t
  times_eq {z : Subring.center B} {a b : Δ} {t : ℚ} (h : a + deg t = b) : z.1 ∈ 𝒜 (deg t) → (times z t).app (ob a) ≫ (twist h).hom = scalar z a b
  zero (X : V.s.D) : Epi ((times 1 0).app X)
  spans {t δ : ℚ} : 0 < t → 0 < δ → ∃ z : Fin ((freeRingMonomialData r).k t δ) → Subring.center B, (∀ i, (z i).1 ∈ 𝒜 (deg t) ∧ (z i).1 ∈ own) ∧ ∀ {X Q} (q : _ ⟶ Q),
    (∀ i, (times (z i) t).app X ≫ q = 0) → (∀ b ∈ Set.Icc (-δ) t, ∀ j ≥ (1 : ℤ), Perp (((V.s.T b).obj X)⟦j⟧) Q) → q = 0
  koszul {n : ℕ} {θ t : ℚ} {z : Fin (n + 1) → Subring.center B} {g : Finset (Fin (n + 1)) → ℚ} : Spanning 𝒜 deg θ z → (∀ T, g T = t + #T • θ) →
    ∃ δ : ∀ T U, V.s.T (g T) ⟶ V.s.T (g U), (∀ {T U} {a b c : Δ} (h : a + deg (g T) = b) (h' : a + deg (g U) = c),
      (δ T U).app (ob a) ≫ (twist h').hom = (twist h).hom ≫ scalar (Koszul.coef z U T) b c) ∧
        ∀ X, ∃ (C : _) (i : C ⟶ _) (p : _ ⟶ C), IsTri i p ∧ p ≫ i = biproduct.matrix (δ · · |>.app X)
  pure (a : Δ) : Ordinary.Total (fun j => V.τ.rk (j * π) (ob a)) ((elen ((GradedSubmodules.quot Z).obj a)).toReal / ν + ε * V.τ.mass (ob a))

end FormsAsCovers.Summit.Products.Spans
