import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Defs
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.Complex

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Rate.Fast
open CategoryTheory Limits Real Filter Topology Finset RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing GenericFibreTheory.Rational ZeroObject
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp nine coneCongr coneMap)
open FormsAsCovers.Shear (tw twAdd twZero sec move IsTest)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {W M N : GrMod 𝒜 (Spaces R)} {φ ψ χ : G → ℝ}

variable (W) in
def Within (φ : G → ℝ) (M : GrMod 𝒜 (Spaces R)) : Prop := ∃ (Z N : GrMod 𝒜 (Spaces R)) (p : Z ⟶ N) (i : M ⟶ N), Over W Z ∧
  ∀ a, len (N.obj a) - rank (p.app a) + (len (M.obj a) - rank (i.app a)) ≤ φ a

theorem sylvester {C : Type*} [Category C] [Abelian C] [SemiLength C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : rank f + rank g ≤ rank (f ≫ g) + len Y := by
  linarith [rank_sylvester f g]

theorem len_exact {T : ShortComplex (GrMod 𝒜 (Spaces R))} (h : T.Exact) (a) : len (T.X₂.obj a) = rank (T.f.app a) + rank (T.g.app a) :=
  len_of_exact ((GrMod.exact_iff _).1 h a)

theorem len_sum (M N : GrMod 𝒜 (Spaces R)) (a) : len ((M ⊞ N).obj a) = len (M.obj a) + len (N.obj a) :=
  isAdditive_len.comp (GrMod.eval 𝒜 _ a) _ (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact

theorem rank_sum {M' N' : GrMod 𝒜 (Spaces R)} (f : M ⟶ M') (g : N ⟶ N') (a) : rank (f.app a) + rank (g.app a) ≤ rank ((biprod.map f g).app a) := by
  let E := GrMod.eval 𝒜 (Spaces R) a
  change rank (E.map f) + rank (E.map g) ≤ rank (E.map _)
  rw [biprod.map_eq, E.map_add, rank_add_of_orthogonal (E.map (biprod.fst ≫ biprod.inl)) (E.map (biprod.snd ≫ biprod.inr))]
  · gcongr ?_ + ?_
    exacts [le_of_eq_of_le (by simp [← E.map_comp, -Functor.map_comp]) (rank_comp_comp_le (E.map biprod.inl) _ (E.map biprod.fst)),
      le_of_eq_of_le (by simp [← E.map_comp, -Functor.map_comp]) (rank_comp_comp_le (E.map biprod.inr) _ (E.map biprod.snd))]
  all_goals simp [← E.map_comp, -Functor.map_comp]

namespace Within

theorem nonneg (h : Within W φ M) (a) : 0 ≤ φ a := let ⟨_, _, p, i, _, k⟩ := h; by linarith [k a, rank_le_tgt (p.app a), rank_le_src (i.app a)]

theorem mono (h : Within W φ M) (l : ∀ a, φ a ≤ ψ a) : Within W ψ M := let ⟨Z, N, p, i, o, k⟩ := h; ⟨Z, N, p, i, o, fun a => (k a).trans (l a)⟩

theorem of_over (h : Over W M) : Within W 0 M := ⟨M, M, 𝟙 _, 𝟙 _, h, fun a => by simp⟩

theorem zero (h : IsZero M) : Within W 0 M := of_over (.sub 0 (h.mono _) .base)

theorem pull (h : Within W φ N) (f : M ⟶ N) (l : ∀ a, len (M.obj a) ≤ rank (f.app a) + ψ a) : Within W (φ + ψ) M := by
  obtain ⟨Z, _, p, i, o, k⟩ := h
  refine ⟨Z, _, p, f ≫ i, o, fun a => ?_⟩
  change _ + (_ - rank (f.app a ≫ i.app a)) ≤ φ a + ψ a
  linarith [k a, l a, sylvester (f.app a) (i.app a)]

theorem push (h : Within W φ M) (f : M ⟶ N) (l : ∀ a, len (N.obj a) ≤ rank (f.app a) + ψ a) : Within W (φ + ψ) N := by
  obtain ⟨Z, Y, p, i, o, k⟩ := h
  refine ⟨Z, _, p ≫ pushout.inl i f, pushout.inr i f, o, fun a => ?_⟩
  have s : IsPushout (i.app a) (f.app a) ((pushout.inl i f).app a) ((pushout.inr i f).app a) := (IsPushout.of_hasPushout i f).map (GrMod.eval 𝒜 _ a)
  have := isIso_cokernel_map_of_isPushout s.flip
  have c := len_congr (asIso (cokernel.map _ _ _ _ s.flip.w))
  have := Abelian.epi_kernel_map_of_isPushout s
  have e := len_le_of_epi (kernel.map _ _ _ _ s.w)
  simp only [len_kernel, len_cokernel] at c e
  change _ - rank (p.app a ≫ _) + _ ≤ φ a + ψ a
  linarith [k a, l a, sylvester (p.app a) ((pushout.inl i f).app a)]

theorem sub (h : Within W φ N) (f : M ⟶ N) [Mono f] : Within W φ M := by
  simpa using h.pull (ψ := 0) f fun a => ((add_zero _).trans (rank_of_mono ((GrMod.eval 𝒜 _ a).map f))).ge

theorem sum (h : Within W φ M) (k : Within W ψ N) : Within W (φ + ψ) (M ⊞ N) := by
  obtain ⟨⟨_, _, p, i, o, h⟩, _, _, q, j, o', k⟩ := And.intro h k
  refine ⟨_, _, biprod.map p q, biprod.map i j, o.sum o', fun a => ?_⟩
  rw [len_sum, len_sum, Pi.add_apply]; linarith [h a, k a, rank_sum p q a, rank_sum i j a]

theorem of_total {ι : Type*} [Fintype ι] {X : ι → GrMod 𝒜 (Spaces R)} {φ : ι → G → ℝ} (h : ∀ i, Within W (φ i) (X i)) {p : ∀ i, M ⟶ X i} {q : ∀ i, X i ⟶ M}
    (e : ∑ i, p i ≫ q i = 𝟙 M) : Within W (∑ i, φ i) M := by
  have (s : Finset ι) : ∃ (Y : _) (f : M ⟶ Y) (g : Y ⟶ M), Within W (∑ i ∈ s, φ i) Y ∧ f ≫ g = ∑ i ∈ s, p i ≫ q i := by
    induction s using cons_induction with
    | empty => exact ⟨0, 0, 0, zero (isZero_zero _), by simp⟩
    | cons i s n ih =>
      obtain ⟨Y, f, g, k, e⟩ := ih
      exact ⟨_, biprod.lift (p i) f, biprod.desc (q i) g, sum_cons (f := φ) n ▸ (h i).sum k, by simp [e]⟩
  obtain ⟨Y, f, g, k, t⟩ := this univ
  have := mono_of_mono_fac (t.trans e)
  exact k.sub f

theorem twist (h : Within W φ M) (g : G) : Within W (fun a => φ (a + g)) (M.twist g) :=
  let ⟨_, _, p, i, o, k⟩ := h; ⟨_, _, (GrMod.twistF 𝒜 _ g).map p, (GrMod.twistF 𝒜 _ g).map i, o.twist g, fun a => k (a + g)⟩

variable {X Y Z : 𝔸.Mod R} {j : ℤ}

theorem left (h : Within W φ (rows j X)) : IsExt X Y Z → Within W (φ + fun a => len ((rows j Z).obj a)) (rows j Y)
  | ⟨f, _, _, t⟩ => h.push ((Ordinary.spaces 𝔸 R [] j).map f) fun a =>
    (len_exact ((Ordinary.spaces 𝔸 R [] j).map_distinguished_exact _ t) a).trans_le (add_le_add le_rfl (rank_le_tgt _))

theorem right (h : Within W φ (rows j Z)) : IsExt X Y Z → Within W (φ + fun a => len ((rows j X).obj a)) (rows j Y)
  | ⟨_, g, _, t⟩ => h.pull ((Ordinary.spaces 𝔸 R [] j).map g) fun a =>
    ((len_exact ((Ordinary.spaces 𝔸 R [] j).map_distinguished_exact _ t) a).trans (add_comm ..)).trans_le (add_le_add le_rfl (rank_le_src _))

end Within

theorem near_iff [Module ℝ G] {Δ ε} : Near (𝔸 := 𝔸) W Δ ε M ↔ ∃ φ, Within W φ M ∧ ∀ a ∈ Δ, φ ((a : ℝ) • 𝔸.h) ≤ ε := by
  simp only [Near, len_kernel, len_cokernel]
  exact ⟨fun ⟨Z, N, p, i, o, h⟩ => ⟨_, ⟨Z, N, p, i, o, fun _ => le_rfl⟩, h⟩, fun ⟨_, ⟨Z, N, p, i, o, h⟩, k⟩ => ⟨Z, N, p, i, o, fun a m => (h _).trans (k a m)⟩⟩

variable {A A' : GrMod 𝒜 (ModuleCat.{0} R)}

def HasRows : ObjectProperty (GrMod 𝒜 (ModuleCat.{0} R)) := fun A => ∀ a, elen (A.obj a) ≠ ⊤

def toSpaces : (HasRows (𝒜 := 𝒜) (R := R)).FullSubcategory ⥤ GrMod 𝒜 (Spaces R) :=
  restrictMod _ (HasRows.ι ⋙ GrMod.mapCoefficientsFunctor 𝒜 (toQuot R)) fun A a => serreQuotientLength_obj.trans_ne (A.2 a)

instance : (toSpaces (𝒜 := 𝒜) (R := R)).Additive := ⟨GrMod.hom_ext fun _ => ObjectProperty.hom_ext _ (toQuot R).map_add⟩

theorem len_toSpaces (h : HasRows A) (a) : len ((toSpaces.obj ⟨A, h⟩).obj a) = (elen (A.obj a)).toReal := congrArg ENNReal.toReal serreQuotientLength_obj

theorem rank_toSpaces (h : HasRows A) (k : HasRows A') (f : A ⟶ A') (a) :
    rank ((toSpaces.map (X := ⟨A, h⟩) (Y := ⟨A', k⟩) ⟨f⟩).app a) = (erank (f.app a)).toReal := Language.Thick.rank_eq_erank _ _ (.refl _)

variable (W) in
def Close (φ : G → NNReal) (A : GrMod 𝒜 (ModuleCat.{0} R)) : Prop := ∃ h, Within W (φ ·) (toSpaces.obj ⟨A, h⟩)

namespace Close
variable {φ ψ : G → NNReal}

theorem mono (h : Close W φ A) (l : ∀ a, φ a ≤ ψ a) : Close W ψ A := h.imp fun _ h => h.mono l

theorem real {x y : ENNReal} {z : NNReal} (h : x ≤ y + z) (n : y ≠ ⊤) : x ≠ ⊤ ∧ x.toReal ≤ y.toReal + z :=
  ⟨ne_top_of_le_ne_top (by simpa) h, by simpa using ENNReal.toReal_le_add h n (by simp)⟩

theorem pull (h : Close W φ A') (f : A ⟶ A') (l : ∀ a, elen (A.obj a) ≤ erank (f.app a) + ψ a) : Close W (φ + ψ) A := by
  obtain ⟨n, h⟩ := h
  have k a := real (l a) (ne_top_of_le_ne_top (n a) (imageLength_le_tgt _))
  exact ⟨fun a => (k a).1, h.pull (ψ := (ψ ·)) (toSpaces.map ⟨f⟩) fun a => by rw [len_toSpaces, rank_toSpaces]; exact (k a).2⟩

theorem push (h : Close W φ A) (f : A ⟶ A') (l : ∀ a, elen (A'.obj a) ≤ erank (f.app a) + ψ a) : Close W (φ + ψ) A' := by
  obtain ⟨n, h⟩ := h
  have k a := real (l a) (ne_top_of_le_ne_top (n a) (imageLength_le_src _))
  exact ⟨fun a => (k a).1, h.push (ψ := (ψ ·)) (toSpaces.map ⟨f⟩) fun a => by rw [len_toSpaces, rank_toSpaces]; exact (k a).2⟩

theorem sub (h : Close W φ A') (f : A ⟶ A') [Mono f] : Close W φ A := by
  simpa using h.pull (ψ := 0) f fun a => le_add_right (imageLength_of_mono ((GrMod.eval 𝒜 _ a).map f)).ge

theorem quot (h : Close W φ A) (f : A ⟶ A') [Epi f] : Close W φ A' := by
  simpa using h.push (ψ := 0) f fun a => le_add_right (imageLength_of_epi ((GrMod.eval 𝒜 _ a).map f)).ge

theorem _root_.FormsAsCovers.Rate.Fast.elen_le_sum_of_sum_comp_eq_id {C : Type*} [Category C] [Preadditive C] (E : C ⥤ ModuleCat.{0} R) [E.Additive] {ι : Type*} [Fintype ι] {A : C} {X : ι → C}
    {p : ∀ i, A ⟶ X i} {q : ∀ i, X i ⟶ A} (e : ∑ i, p i ≫ q i = 𝟙 A) : elen (E.obj A) ≤ ∑ i, elen (E.obj (X i)) := by
  grw [← imageLength_id, ← E.map_id, ← e, E.map_sum, imageLength_sum_le]
  exact sum_le_sum fun i _ => by grw [E.map_comp, imageLength_comp_le_left, imageLength_le_tgt]

theorem of_total {ι : Type*} [Fintype ι] {X : ι → _} {φ : ι → G → NNReal} (h : ∀ i, Close W (φ i) (X i)) {p : ∀ i, A ⟶ X i} {q : ∀ i, X i ⟶ A}
    (e : ∑ i, p i ≫ q i = 𝟙 A) : Close W (fun a => ∑ i, φ i a) A := by
  choose n h using h
  have k : HasRows A := fun a => ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun i _ => n i a) (elen_le_sum_of_sum_comp_eq_id (GrMod.eval 𝒜 _ a) e)
  refine ⟨k, (Within.of_total h (p := fun i => toSpaces.map (X := ⟨A, k⟩) ⟨p i⟩) (q := fun i => toSpaces.map ⟨q i⟩) ?_).mono (by simp)⟩
  simp only [← Functor.map_comp, ← Functor.map_sum]
  exact (congrArg _ (HasRows.ι.map_injective (by rw [Functor.map_sum]; exact e))).trans (toSpaces.map_id _)

theorem zero (z : IsZero A) : Close W φ A :=
  (of_total (ι := Empty) (X := fun _ => A) (φ := 0) nofun (p := 0) (q := 0) (z.eq_of_src ..)).mono (by simp)

theorem sum (h : Close W φ A) (k : Close W ψ A') : Close W (φ + ψ) (A ⊞ A') :=
  (of_total (X := (cond · A A')) (φ := (cond · φ ψ)) (Bool.rec k h) (p := Bool.rec biprod.snd biprod.fst) (q := Bool.rec biprod.inr biprod.inl)
    ((Fintype.sum_bool _).trans biprod.total)).mono (by simp)

end Close
end FormsAsCovers.Rate.Fast
