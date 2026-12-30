import Gln.GaussianModel.Ramanujan.Pairing.Devissage
import Gln.GaussianModel.Ramanujan.Stability.Basic
import Gln.GaussianModel.Ramanujan.Stability.Heart
import Gln.GaussianModel.Ramanujan.Stability.Variation

noncomputable section
namespace RamanujanBound.Pairing
open CategoryTheory Limits Real Slicing

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D₀ : Type*} [Category D₀] [Preadditive D₀] [HasZeroObject D₀] [HasShift D₀ ℤ] [∀ n : ℤ, (shiftFunctor D₀ n).Additive] [Pretriangulated D₀]
  {ι : Type*} (τ : ι → CatCenter D)

inductive Koszul {X : D} : ∀ {Y : D}, (X ⟶ Y) → Prop
  | iso {Y : D} (e : X ⟶ Y) : IsIso e → Koszul e
  | cone (i : ι) {Y Z : D} {η : X ⟶ Y} {g : Y ⟶ Z} : Koszul η → IsTri ((τ i).app Y) g → Koszul (η ≫ g)

structure IsFibre (F : D₀ ⥤ D) (L : D → D₀) : Prop where
  killed (E) : Killed τ (F.obj E)
  isZero {E} : IsZero (F.obj E) → IsZero E
  isExt {A B C} : IsExt A B C → IsExt (L A) (L B) (L C)
  unit (X) : ∃ η : X ⟶ F.obj (L X), Koszul τ η
  counit (E) : ∃ (η : F.obj E ⟶ F.obj (L (F.obj E))) (c : L (F.obj E) ⟶ E), Koszul τ η ∧ η ≫ F.map c = 𝟙 _

def onSub (P : ObjectProperty D) : CatCenter D →* CatCenter P.FullSubcategory where
  toFun z := ⟨fun X => ObjectProperty.homMk (z.app X.obj), fun _ _ f => ObjectProperty.hom_ext _ (z.naturality f.hom)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable {τ}

theorem onSub_eq_zero {P : ObjectProperty D} {X : P.FullSubcategory} {z} : (onSub P z).app X = 0 ↔ z.app X.obj = 0 := ObjectProperty.hom_ext_iff

theorem killed_onSub {P : ObjectProperty D} {X : P.FullSubcategory} : Killed (onSub P ∘ τ) X ↔ Killed τ X.obj :=
  forall_congr' fun _ => onSub_eq_zero

theorem nilp_onSub {P : ObjectProperty D} {X : P.FullSubcategory} : Nilp (onSub P ∘ τ) X ↔ Nilp τ X.obj := by
  simp only [Nilp, Function.comp_apply, ← map_pow, onSub_eq_zero]

variable [IsTriangulated D] [IsTriangulated D₀] {σ : Stability D} {σ₀ : Stability D₀} {θ a b t ε : ℝ} {A B C X Y : D} {η : X ⟶ Y} {E : D₀}

theorem Koszul.below_cone (k : Koszul τ η) (h : σ.below b X) {Q : D} {q : Y ⟶ Q} (u : IsTri η q) : σ.below (b - π) Q := by
  induction k generalizing Q with
  | iso e i => exact .zero (u.isIso_left.1 i)
  | @cone i Y Z η g _ v ih =>
    obtain ⟨_, _, w⟩ := IsTri.cone η
    obtain ⟨_, v⟩ := v.rot
    obtain ⟨_, _, o, -⟩ := w.exists_octahedron v u
    exact o.isExt.below₂ (ih w) ((w.isExt.below₂ h (ih w).mono).shift 1)

theorem Koszul.split (k : Koszul τ η) (h : Killed τ X) : ∃ ρ, η ≫ ρ = 𝟙 X := by
  induction k with
  | iso e => exact ⟨inv e, by simp⟩
  | cone i _ v ih =>
    obtain ⟨ρ, e⟩ := ih
    obtain ⟨ρ', rfl⟩ := v.desc ρ (by rw [← CatCenter.naturality, h, comp_zero])
    exact ⟨ρ', by simpa⟩

theorem Koszul.below_fibre (k : Koszul τ η) (h : σ.below b X) {ρ} (e : η ≫ ρ = 𝟙 X) {f : A ⟶ Y} (u : IsTri f ρ) : σ.below (b - π) A := by
  obtain ⟨_, _, w⟩ := IsTri.cone η
  obtain ⟨_, _, z⟩ := IsTri.cone (η ≫ ρ)
  obtain ⟨_, v⟩ := u.rot
  obtain ⟨_, _, o, -⟩ := w.exists_octahedron v z
  exact (o.isExt.below₃ (θ := b - 2 * π) (k.below_cone h w) (.zero (z.isIso_left.1 (e ▸ inferInstance)))).of_shift

theorem Killed.lo (h : Killed τ X) (σ : Slicing D) (θ) : Killed τ (σ.lo θ X) := fun i =>
  (σ.below_lo θ X).hom_ext (by rw [← CatCenter.naturality, h]; simp)

theorem Killed.hi (h : Killed τ X) (σ : Slicing D) (θ) : Killed τ (σ.hi θ X) := fun i =>
  (σ.above_hi θ X).hom_ext (by rw [CatCenter.naturality, h]; simp)

theorem isZero_of_charge (h : σ.Between a b X) (z : σ.Z X = 0) (l : b ≤ a + π := by angles) : IsZero X :=
  by_contra fun n => by simpa [z] using (σ.proj_sector h n l).1

theorem isExt_hi (x : IsExt A B C) (z : σ.Z (σ.hi t B) = σ.Z (σ.hi t A) + σ.Z (σ.hi t C)) : IsExt (σ.hi t A) (σ.hi t B) (σ.hi t C) := by
  obtain ⟨f, g, x⟩ := x
  obtain ⟨K, _, k⟩ := IsTri.cone (σ.hiMap t f)
  obtain ⟨S, s, u⟩ := IsTri.cone (f ≫ σ.hiπ t B)
  obtain ⟨_, _, o, -⟩ := x.exists_octahedron (σ.isTri t B).rot.choose_spec u
  obtain ⟨_, _, o', -⟩ := (σ.isTri t A).rot.choose_spec.exists_octahedron k (s := s) (by rwa [π_hiMap])
  have e : σ.hi t C ≅ σ.hi t K := (o.isExt.of_rot.lo_of_below (σ.below_lo t B)).2.some ≪≫ (o'.isExt.lo_of_below ((σ.below_lo t A).shift 1)).2.some
  have : σ.above t K := isZero_lo.1 <| isZero_of_charge ((k.isExt.above₃ (θ := t - π) (σ.above_hi t A) (σ.above_hi t B).mono).between_lo t)
    (by linear_combination z + σ.additive.iso e - σ.additive k.isExt - σ.additive (σ.isExt t K))
  exact k.isExt.iso₃ (e ≪≫ this.hiIso).symm

namespace IsFibre

variable {F : D₀ ⥤ D} [F.CommShift ℤ] [F.IsTriangulated] {L : D → D₀} (h : IsFibre τ F L) (turns : σ₀.Turns σ.toSlicing F.obj ε)
  (small : ε ∈ Set.Icc 0 (π / 16)) (charge : ∀ E, σ.Z (F.obj E) = σ₀.Z E)
include h turns small

theorem below (k : σ.below θ (F.obj E)) : σ₀.below (θ + ε) E :=
  have := small.2
  isZero_hi.1 (h.isZero ((((σ₀.isExt _ E).map F).below₃ (turns.below (σ₀.below_lo ..)) k).isZero (turns.above (σ₀.above_hi ..))))

theorem above (k : σ.above θ (F.obj E)) : σ₀.above (θ - ε) E :=
  have := small.2
  isZero_lo.1 (h.isZero ((turns.below (σ₀.below_lo ..)).isZero (((σ₀.isExt _ E).map F).above₁ k (turns.above (σ₀.above_hi ..)))))

theorem top (k : Killed τ X) (x : σ.Between a b X) (l : b - π + ε ≤ t) (l' : t + ε ≤ a) : Nonempty (F.obj (σ₀.hi t (L X)) ≅ X) := by
  obtain ⟨_, _⟩ := small
  obtain ⟨η, c⟩ := h.unit X
  obtain ⟨ρ, e⟩ := c.split k
  obtain ⟨A, f, u⟩ := IsTri.cocone ρ
  have v := (σ₀.isTri t (L X)).map F
  have low := c.below_fibre x.below e u
  have low' := turns.below (σ₀.below_lo t (L X))
  have up := turns.above (σ₀.above_hi t (L X))
  obtain ⟨i, hi⟩ := v.desc ρ ((low'.perp x.above l') _)
  obtain ⟨j, hj⟩ := u.desc (F.map (σ₀.hiπ t _)) ((low.perp up (by angles)) _)
  exact ⟨i, j, v.cancel_right ((low'.shift (θ := t - ε) 1).perp up) (by simp [reassoc_of% hi, hj]),
    u.cancel_right ((low.shift (θ := a) 1).perp x.above) (by simp [reassoc_of% hj, hi])⟩

theorem top_obj (up : σ₀.above t E) (x : σ.below b (F.obj E)) (l : b - π + ε ≤ t) : Nonempty (σ₀.hi t (L (F.obj E)) ≅ E) := by
  obtain ⟨η, c, k, e⟩ := h.counit E
  obtain ⟨A, f, u⟩ := IsTri.cocone c
  exact ⟨Cuts.hiIso ⟨u.isExt, (h.below turns small (k.below_fibre x e (u.map F))).mono l, up⟩⟩

include charge

theorem narrow (x : σ₀.Between (θ - π / 16) (θ + π / 16) E) :
    (σ₀.below θ E → σ.below θ (F.obj E)) ∧ (σ₀.above θ E → σ.above θ (F.obj E)) := by
  have ⟨_, _⟩ := small
  have y : σ.Between (θ - π / 8) (θ + π / 8) (F.obj E) := (turns.between x).mono
  have key {X} (k : Killed τ X) (y : σ.Between (θ - π / 8) (θ + π / 8) X) :
      σ₀.Z (σ₀.hi (θ - π / 2) (L X)) = σ.Z X ∧ σ₀.Between (θ - π / 4) (θ + π / 4) (σ₀.hi (θ - π / 2) (L X)) := by
    obtain ⟨e⟩ := h.top turns small (t := θ - π / 2) k y (by angles) (by angles)
    exact ⟨by rw [← charge, σ.additive.iso e], (h.above turns small (y.above.of_iso e.symm)).mono, (h.below turns small (y.below.of_iso e.symm)).mono⟩
  obtain ⟨z₁, b₁⟩ := key ((h.killed E).lo _ θ) (y.lo θ)
  obtain ⟨z₃, b₃⟩ := key ((h.killed E).hi _ θ) (y.hi θ)
  have u := (isExt_hi (σ := σ₀) (t := θ - π / 2) (h.isExt (σ.isExt θ (F.obj E)))
    (by rw [z₁, z₃, (key (h.killed E) y).1, σ.additive (σ.isExt θ _)])).iso₂ (h.top_obj turns small x.above.mono y.below (by angles)).some
  refine ⟨fun k => isZero_hi.1 (by_contra fun n => ?_), fun k => isZero_lo.1 (isZero_of_charge (y.lo θ) ?_)⟩
  · have p := σ.proj_pos (θ := θ + π / 2) (b := θ + π / 8) (y.below.between_hi θ).mono n
    have q := σ₀.proj_nonneg (θ := θ + π / 2 - π) ⟨b₃.above.mono, (u.below₃ b₁.below k).mono⟩
    rw [Stability.proj_sub_pi, Stability.proj, z₃] at q
    exact p.not_ge (neg_nonneg.1 q)
  · refine z₁ ▸ σ₀.additive.zero (by_contra fun n => ?_)
    have p := σ₀.proj_pos (θ := θ + π / 2) ⟨(u.above₁ k b₃.above).mono, b₁.below⟩ n
    have q := σ.proj_nonneg (θ := θ + π / 2 - π) (y.above.between_lo θ).mono
    rw [Stability.proj_sub_pi, Stability.proj, ← z₁] at q
    exact p.not_ge (neg_nonneg.1 q)

theorem turns_zero : σ₀.Turns σ.toSlicing F.obj 0 :=
  ⟨.of_thin (fun _ _ _ x => x.map F) (w := π / 16) (by positivity) fun θ _ x => ((h.narrow turns small charge (θ := θ) x.mono).1 x.below).mono,
    .of_thin (fun _ _ _ x => x.map F) (w := π / 16) (by positivity) fun θ _ x => ((h.narrow turns small charge (θ := θ) x.mono).2 x.above).mono⟩

theorem exists_extension [Finite ι] {α₀ : D₀ → ℝ} (add : TriAdditive α₀) {c : ℝ} (pos : 0 ≤ c) (le : ∀ E, |α₀ E| ≤ c * σ.mass (F.obj E)) (θ : ℝ) :
    ∃ α : σ.Heart θ → ℝ, (∀ A X B, IsSES A X B → Nilp τ X.obj → α X = α A + α B) ∧ (∀ X, Nilp τ X.obj → |α X| ≤ 2 * c * σ.mass X.obj) ∧
      ∀ X E, (F.obj E ≅ X.obj) → α X = α₀ E := by
  replace turns := h.turns_zero turns small charge
  replace small : (0 : ℝ) ∈ Set.Icc 0 (π / 16) := ⟨le_rfl, by positivity⟩
  let τ' := onSub (σ.heart θ) ∘ τ
  let β (X : σ.Heart θ) := α₀ (σ₀.hi θ (L X.obj))
  have top {X : σ.Heart θ} (k : Killed τ' X) := (h.top turns small (t := θ) (killed_onSub.1 k) X.property (by angles) (by angles)).some
  have ses {A X B : σ.Heart θ} : IsSES A X B ↔ IsExt A.obj X.obj B.obj :=
    ⟨fun ⟨_, _, _, s⟩ => (Heart.shortExact_iff.1 s).isExt, fun ⟨f, g, t⟩ =>
      ⟨ObjectProperty.homMk f, ObjectProperty.homMk g, ObjectProperty.hom_ext _ t.zero, Heart.shortExact_iff.2 t⟩⟩
  have on : AdditiveOn (Killed τ') β := ⟨fun {A X B} e k => by
    have ⟨f, g, _, s⟩ := e
    have a : Killed τ' A := have := s.mono_f; k.of_mono f
    have b : Killed τ' B := have := s.epi_g; k.of_epi g
    refine ⟨a, b, add (isExt_hi (h.isExt (ses.1 e)) ?_)⟩
    simpa only [← charge, σ.additive.iso (top k), σ.additive.iso (top a), σ.additive.iso (top b)] using σ.additive (ses.1 e)⟩
  have bound {X : σ.Heart θ} (k : Killed τ' X) {φ} (x : σ.Between (φ - π / 3) (φ + π / 3) X.obj) : |β X| ≤ 2 * c * σ.proj φ X.obj := by
    grw [← σ.mass_mul_cos_le' x (by positivity) (by angles), cos_pi_div_three, le, σ.mass_iso (top k)]
    exact le_of_eq (by ring)
  have proj φ : IsAdditive fun X : σ.Heart θ => 2 * c * σ.proj φ X.obj :=
    IsAdditive.const_mul (ν := fun X : σ.Heart θ => σ.proj φ X.obj) (fun _ s => σ.proj_additive φ (Heart.shortExact_iff.1 s).isExt) _
  refine ⟨extend (Killed τ') β, fun A X B e n => (nilp_onSub.2 n).extend_add on e, fun X n => ?_, fun X E e => ?_⟩
  · have e : IsSES (⟨_, X.property.lo (θ + π / 2)⟩ : σ.Heart θ) X ⟨_, X.property.hi (θ + π / 2)⟩ := ses.2 (σ.isExt ..)
    replace n := nilp_onSub.2 n
    grw [n.extend_add on e, abs_add_le,
      (e.nilp_iff.1 n).1.le_of_quotients on (proj (θ + π / 4)) fun Q p _ k => bound k ⟨Q.property.above.mono, (Heart.below_of_epi p (σ.below_lo ..)).mono⟩,
      (e.nilp_iff.1 n).2.le_of_subobjects on (proj (θ + 3 * π / 4)) fun Q p _ k =>
        bound k ⟨(Heart.above_of_mono p (σ.above_hi ..)).mono, Q.property.below.mono⟩,
      σ.proj_le, σ.proj_le, σ.norm_Z_le, σ.norm_Z_le, ← mul_add, σ.mass_lo_add_hi]
  · let Y : σ.Heart θ := ⟨_, X.property.of_iso e.symm⟩
    have k : Killed τ' Y := killed_onSub.2 (h.killed E)
    have i : Y ≅ X := ObjectProperty.isoMk _ e
    have z := isSES_of_shortExact (shortExact_cokernel i.hom)
    have z' := z.congr (.refl _) i.symm (.refl _)
    rw [(Filt.of (k.of_epi i.hom)).extend_eq on, (on.out z (k.of_epi i.hom)).2.2, ← (on.out z' k).2.2]
    exact add.iso (h.top_obj turns small (h.above turns small Y.property.above).mono Y.property.below (by angles)).some

end IsFibre
end RamanujanBound.Pairing
