import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.Basic
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.AmpleDegreeAxes

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Hodge
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Finset Transport Grand.GradedComplexes ZeroObject
open FormsAsCovers.Rate.Fast (IsSemi)
open FormsAsCovers.Tests.Mods (Avoids avoidsClass)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {g h h' q q' : G} {δ c c' K : ℝ} {E X Y Z : 𝔸.Mod R} {μ t : 𝔸.Mod R → ℝ} {y : Form 𝒜}

theorem kills_sum (x : Kills y (𝟙 X.obj)) (k : Kills y (𝟙 Y.obj)) : Kills y (𝟙 (X ⊞ Y).obj) := by
  change (𝟙 (X ⊞ Y) : X ⊞ Y ⟶ _).hom ≫ _ = 0
  rw [← biprod.total]
  exact (Preadditive.add_comp ..).trans (congr($(x.src.left (biprod.fst : X ⊞ Y ⟶ X).hom) + $(k.src.left (biprod.snd : X ⊞ Y ⟶ Y).hom)).trans (add_zero _))

variable [Module ℝ G] {A : Rich 𝔸}

variable (A h) in
inductive IsGauge : (𝔸.Mod R → ℝ) → Prop
  | size : IsGauge (size h)
  | loss {δ : ℝ} {g : G} (s : B) : 0 ≤ δ → δ ≤ 1 → Dom A (δ • h) g → IsGauge fun X => loss h g s X + δ * size h X

theorem IsGauge.semi : IsGauge h A μ → IsSemi μ
  | .size => (isSize_size h).1
  | .loss s p _ _ => (isSize_loss h _ s).1.add ((isSize_size h).1.const_mul p)

structure Under (A : Rich 𝔸) (h : G) (c : ℝ) (X E : 𝔸.Mod R) : Prop where
  nonneg : 0 ≤ c
  le ⦃μ : 𝔸.Mod R → ℝ⦄ : IsGauge h A μ → μ X ≤ c * μ E

def changeCostConstant (r : ℕ) (K : ℝ) : ℝ := (2 + cost r 1) * cost r K * (K * cost r K)

namespace Under

theorem mono (u : Under A h c X E) (l : c ≤ c') : Under A h c' X E := ⟨u.1.trans l, fun _ m => by have := m.semi.nonneg E; grw [u.2 m, l]⟩

theorem trans (u : Under A h c X Y) (v : Under A h c' Y E) : Under A h (c * c') X E := ⟨mul_nonneg u.1 v.1, fun _ m => by have := u.1; grw [u.2 m, v.2 m, mul_assoc]⟩

theorem size (u : Under A h c X E) : size h X ≤ c * size h E := u.2 .size

theorem thin (u : Under A h c X E) (p : 0 ≤ δ) (l : δ ≤ 1) (d : Dom A (δ • h) g) (U) :
    thin U h g X + δ * Transport.size h X ≤ c * (thin U h g E + δ * Transport.size h E) := by
  have := u.1
  refine add_le_of_le_sub_right (thin_le_of (by grw [u.size, ← thin_nonneg]; linarith) fun s a b => le_sub_right_of_add_le ?_)
  grw [← loss_le_thin a b]; exact u.2 (.loss s p l d)

theorem change (u : Under A h c X E) (n : h ∈ A.nef) (n' : h' ∈ A.nef) (one : 1 ≤ K) (d : Dom A (K • h) h') (e : Dom A (K • h') h) :
    Under A h' (changeCostConstant r K * c) X E := by
  have := u.1; have := cost_twist_constant_pos r 1; have := cost_twist_constant_pos r K
  refine ⟨by unfold changeCostConstant; positivity, fun μ m => ?_⟩
  suffices ∃ ν, IsGauge h A ν ∧ μ X ≤ (2 + cost r 1) * cost r K * ν X ∧ ν E ≤ K * cost r K * μ E by
    obtain ⟨ν, k, a, b⟩ := this
    grw [a, u.2 k, b, changeCostConstant]; linarith
  have := size_nonneg h X; have := size_nonneg h' E
  obtain ⟨k, k0, rfl⟩ := exists_nonneg_add_of_le one
  cases m with
  | size => exact ⟨_, .size, by grw [size_le n d, ← sub_nonneg]; ring_nf; positivity, by grw [size_le n' e, ← sub_nonneg]; ring_nf; positivity⟩
  | @loss δ g s p l w =>
    have := loss_nonneg h g s X; have := loss_nonneg h' g s E
    obtain small | large := le_total (δ * (1 + k)) 1
    · refine ⟨_, .loss s (by positivity) small ((d.smul p).trans w).congr, ?_, ?_⟩ <;> dsimp only
      · grw [size_le n d, loss_le n d, ← sub_nonneg]; ring_nf; positivity
      · grw [size_le n' e, loss_le n' e, ← sub_nonneg]; ring_nf; positivity
    refine ⟨_, .size, ?_, ?_⟩ <;> dsimp only
    · grw [loss_le_size n' (w.of_le n' l), size_le n d, l]; linarith
    · grw [size_le n' e, ← loss_nonneg]; linarith [le_mul_of_one_le_left (show 0 ≤ cost r (1 + k) * Transport.size h' E by positivity) large]

end Under

structure Like (A : Rich 𝔸) (h q : G) (X E : 𝔸.Mod R) : Prop where
  under : ∃ c, Under A h c X E
  kills ⦃y : Form 𝒜⦄ : Dom A q y.g → Kills y (𝟙 E.obj) → Kills y (𝟙 X.obj)
  avoids ⦃y : Form 𝒜⦄ : y.g ∈ A.nef → Avoids y E.obj → Avoids y X.obj

namespace Like

theorem zero (z : IsZero X) : Like A h q X E := ⟨⟨0, le_rfl, fun _ m => by rw [m.semi.iso z.isoZero, m.semi.zero, zero_mul]⟩, fun _ _ _ => ((isFin _).ι.map_isZero z).eq_of_src ..,
  fun _ _ _ => have z := (isFin _).ι.map_isZero z; isIso_of_source_target_iso_zero _ z.isoZero ((𝔸.twist R _).map_isZero z).isoZero⟩

theorem iso (e : E ≅ X) : Like A h q X E := ⟨⟨1, zero_le_one, fun _ m => by rw [m.semi.iso e, one_mul]⟩, fun _ _ => Tests.Mods.kills_iso ((isFin _).ι.mapIso e),
  fun y _ => (NatTrans.isIso_app_iff_of_iso (𝔸.toTwist R y.cen y.g) ((isFin _).ι.mapIso e)).1⟩

theorem refl : Like A h q E E := iso (.refl _)

theorem trans : Like A h q X Y → Like A h q Y E → Like A h q X E | ⟨⟨_, u⟩, a, x⟩, ⟨⟨_, v⟩, b, y⟩ => ⟨⟨_, u.trans v⟩, fun _ d k => a d (b d k), fun _ d k => x d (y d k)⟩

theorem under_of (l : ∀ μ, IsSemi μ → μ Z ≤ μ X + μ Y) : Like A h q X E → Like A h q Y E → ∃ c, Under A h c Z E
  | ⟨⟨_, u⟩, _, _⟩, ⟨⟨_, v⟩, _, _⟩ => ⟨_, add_nonneg u.1 v.1, fun μ m => by grw [l μ m.semi, u.2 m, v.2 m, add_mul]⟩

theorem sum (x : Like A h q X E) (y : Like A h q Y E) : Like A h q (X ⊞ Y) E :=
  ⟨under_of (fun _ m => m.le_add (.biprod X Y)) x y, fun _ d k => kills_sum (x.2 d k) (y.2 d k), fun z d k => (avoidsClass z).fin.ext₂ (.biprod X Y) (x.3 d k) (y.3 d k)⟩

end Like

def AddsNear (A : Rich 𝔸) (h q : G) (E : 𝔸.Mod R) (t : 𝔸.Mod R → ℝ) : Prop :=
  ∀ ⦃X Y Z⦄, IsExt X Y Z → Like A h q X E → Like A h q Y E → Like A h q Z E → t Y = t X + t Z

theorem AddsNear.zero (a : AddsNear A h q E t) (z : IsZero X) : t X = 0 := by
  linarith [a ((IsExt.biprod X X).of_iso (.refl _) (isoBiprodZero z).symm (.refl _)) (.zero z) (.zero z) (.zero z)]

theorem AddsNear.iso (a : AddsNear A h q E t) (e : X ≅ E) : t X = t E := by
  have z := isZero_zero (𝔸.Mod R)
  linarith [a ((IsExt.biprod X 0).of_iso (.refl _) ((isoBiprodZero z).symm ≪≫ e) (.refl _)) (.iso e.symm) .refl (.zero z), a.zero z]

theorem exists_sum {ι : Type} (J : Finset ι) {X : ι → 𝔸.Mod R} (l : ∀ i, Like A h q (X i) E) : ∃ Y, Like A h q Y E ∧
    (∀ y, (∀ i, Kills y (𝟙 (X i).obj)) → Kills y (𝟙 Y.obj)) ∧ (∀ μ, IsSemi μ → μ Y ≤ ∑ i ∈ J, μ (X i)) ∧ ∀ t, AddsNear A h q E t → t Y = ∑ i ∈ J, t (X i) := by
  induction J using cons_induction with
  | empty => exact have z := isZero_zero (𝔸.Mod R); ⟨0, .zero z, fun _ _ => ((isFin _).ι.map_isZero z).eq_of_src .., fun _ m => m.zero.le, fun _ a => a.zero z⟩
  | cons i J _ ih =>
    obtain ⟨Y, like, k, le, e⟩ := ih
    exact ⟨_, (l i).sum like, fun y x => kills_sum (x i) (k y x), fun μ m => by grw [m.le_add (.biprod ..), le μ m, sum_cons],
      fun t a => by rw [a (.biprod ..) (l i) ((l i).sum like) like, e t a, sum_cons]⟩

end FormsAsCovers.Summit.Robustness.Hodge
