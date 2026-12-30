import Gln.GaussianModel.FormsAsCovers.Period.Local.CompletionTorsionComplexes
import Gln.GaussianModel.FormsAsCovers.Period.FibreIndependence
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Main

noncomputable section
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Period.Local
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests Mods Cox

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜']
  [Module ℝ G] [Module ℝ G'] {r : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r} {φ : Hom 𝔸' 𝔸} {R : Type} [Ring R] [BigLength R] {y y' : Axes.Form 𝒜'} {z z' : Axes.Form 𝒜} {N N' : 𝔸.Mod R}

variable (φ) in
abbrev image : 𝔸.Mod R ⥤ 𝔸'.Mod R := FinPart.map (φ.push R)

variable (φ) in
def Lifts (M : IsomorphismClass 𝔸' R) (N : 𝔸.Mod R) : Prop :=
  ob ((image φ).obj N) = M ∧ ∀ y z, Sends φ y z → Kills y (𝟙 ((φ.push R).obj N.obj)) → Kills z (𝟙 N.obj)

variable (φ) in
def inverse (M : IsomorphismClass 𝔸' R) : IsomorphismClass 𝔸 R := ob (@Classical.epsilon _ HasZeroObject.zero.nonempty (Lifts φ M))

theorem twist_image (g : G') : (ob ((image φ).obj N)).twist g = ob ((image φ).obj ((tw (φ.deg g)).obj N)) :=
  twist_isoClass.trans (ob_eq_ob_iff_nonempty_iso.2 ⟨ObjectProperty.isoMk _ ((φ.pushTwist R g _ rfl).app N.obj).symm⟩)

theorem Sends.res (h : Sends φ y z) : ob (res y ((image φ).obj N)) = ob ((image φ).obj (res z N)) := ob_eq_ob_iff_nonempty_iso.2 ⟨ObjectProperty.isoMk _ <|
  Descent.coneCongr (.refl _) ((φ.pushTwist R _ _ h.1).app N.obj) ((φ.push_toTwist R h.1 (x := y.cen) (y := z.cen) y.mem h.2 _).trans (Category.id_comp _).symm) ≪≫
    Descent.coneMap ..⟩

variable [Algebra ℚ R]

namespace Completes
variable (h : Completes φ y z)
include h

theorem lifts (n : Nil z N.obj) : Lifts φ (ob ((image φ).obj N)) N :=
  ⟨rfl, fun _ _ s => h.kills (h.isTorsion n) s ((nilClass z).ext₃ (Descent.ext_cone _) n n.twist)⟩

theorem inverse_image (n : Nil z N.obj) : inverse φ (ob ((image φ).obj N)) = ob N := by
  suffices ∀ N', Lifts φ (ob ((image φ).obj N)) N' → ob N' = ob N from this _ (Classical.epsilon_spec ⟨N, h.lifts n⟩)
  intro N' ⟨e, k⟩
  have i : (φ.push R).obj N'.obj ≅ (φ.push R).obj N.obj := (isFin _).ι.mapIso (ob_eq_ob_iff_nonempty_iso.1 e).some
  obtain ⟨f, e⟩ := h.full (h.isTorsion (nil_iff.2 ((nil_iff.1 (h.sends.nil n)).imp fun j o => k _ _ (h.sends.pow j) (kills_iso i.symm o)))) n i.hom
  exact ob_eq_ob_iff_nonempty_iso.2 ⟨ObjectProperty.isoMk _ (@asIso _ _ _ _ f (isIso_of_push φ (e ▸ i.isIso_hom)))⟩

theorem exists_image {M : 𝔸'.Mod R} (n : Nil y M.obj) : ∃ N : 𝔸.Mod R, Nil z N.obj ∧ ob ((image φ).obj N) = ob M := by
  obtain ⟨N, k, ⟨i⟩⟩ := h.exists_lift n
  exact ⟨⟨N, by simpa [isFin] using M.property.of_iso i.symm⟩, k, ob_eq_ob_iff_nonempty_iso.2 ⟨ObjectProperty.isoMk _ i⟩⟩

theorem ext {C} (a : Nil z N.obj) (b : Nil z N'.obj) (t : (ob ((image φ).obj N)).Ext (ob ((image φ).obj N')) C) : (ob N).Ext (ob N') (inverse φ C) := by
  induction C with | _ C =>
  obtain ⟨f, g, t⟩ := ext_ob_iff_isExt.1 t
  obtain ⟨u, e⟩ := h.full (h.isTorsion a) b f.hom
  obtain rfl : (image φ).map (ObjectProperty.homMk u) = f := ObjectProperty.hom_ext _ e
  obtain ⟨C', _, s⟩ := IsTri.cone (ObjectProperty.homMk u : N ⟶ N')
  rw [ob_eq_ob_iff_nonempty_iso.2 ⟨(t.cone_unique (s.map (image φ))).choose⟩, h.inverse_image ((nilClass z).fin.ext₃ s.isExt a b)]
  exact ext_ob_iff_isExt.2 s.isExt

end Completes

variable [NeZero r] {P P' : Type} {i : P → P'} {K : Cox 𝔸 P} {K' : Cox 𝔸' P'} {g : G'}

variable (φ i K K') in
structure IsRestriction : Prop where
  ord (g : G') : K.ord (φ.deg g) = K'.ord g ∘ i
  eqn {g : G'} : 0 ≤ K'.ord g → φ.ring (K'.eqn g) = K.eqn (φ.deg g)

theorem IsRestriction.nonneg (o : IsRestriction φ i K K') (p : 0 ≤ K'.ord g) : 0 ≤ K.ord (φ.deg g) := o.ord g ▸ fun _ => p _
theorem IsRestriction.sends (o : IsRestriction φ i K K') (p : 0 ≤ K'.ord g) : Sends φ (K'.form g) (K.form (φ.deg g)) := ⟨rfl, by simp [Cox.form, p, o.nonneg p, o.eqn p]⟩

structure Embeds (i : P → P') (T' : Sheaves P') (T : Sheaves P) (B : P' → ℝ) (ρ : T'.Ob → T.Ob) (χ : T.Ob → ℝ) (χ₀ : T'.Ob → ℝ) : Prop where
  restricts : Restricts i T' T B ρ
  kills {U M} : T'.LiesOn B M → T'.Kills U M → T.Kills (U ∘ i) (ρ M)
  cone {U M} : T'.Eff U → T'.LiesOn B M → ρ (T'.cone U M) = T.cone (U ∘ i) (ρ M)
  mass {M} : T'.LiesOn B M → T.mass (ρ M) = T'.mass M
  euler {M} : T'.LiesOn B M → χ (ρ M) = χ₀ M

def euler (M : IsomorphismClass 𝔸 R) : ℝ := M.out.obj.chi 0

theorem euler_ob_eq_chi : euler (ob N) = N.obj.chi 0 := finsum_congr fun _ => congrArg (_ * ENNReal.toReal ·) (cohomologyLength_congr₂ ((isFin _).ι.mapIso (outIso N)) ..)

theorem IsRestriction.embeds (o : IsRestriction φ i K K') (p : 0 ≤ K'.ord g) (h : Completes φ (K'.form g) (K.form (φ.deg g))) {n n'} (reg : RegularFrom 𝔸 n) (reg' : RegularFrom 𝔸' n') :
    Embeds i (K'.sheaves reg' R) (K.sheaves reg R) (K'.ord g) (inverse φ) euler euler := by
  have ex {M : IsomorphismClass 𝔸' R} (l : (K'.sheaves reg' R).LiesOn (K'.ord g) M) : ∃ N : 𝔸.Mod R, Nil (K.form (φ.deg g)) N.obj ∧ ob ((image φ).obj N) = M := by
    induction M with | _ M => exact h.exists_image ((K'.liesOn_ord p).1 l)
  have kills {U} {M : IsomorphismClass 𝔸' R} (l : (K'.sheaves reg' R).LiesOn (K'.ord g) M) (k : K'.Killed U M) : K.Killed (U ∘ i) (inverse φ M) := by
    obtain ⟨N, n, rfl⟩ := ex l
    obtain ⟨a, p, l, k⟩ := K'.killed_ob_iff.1 k
    rw [h.inverse_image n]
    exact K.killed_ob_iff.2 ⟨_, o.nonneg p, o.ord a ▸ fun _ => l _, (h.lifts n).2 _ _ (o.sends p) k⟩
  refine ⟨⟨fun d => ?_, fun t x c => ?_, fun l => Exists.imp fun _ => kills l, fun d l => ?_⟩, kills, fun d l => ?_, fun l => ?_, fun l => ?_⟩
  · obtain ⟨a, rfl⟩ := K'.mem_div.1 d; exact K.mem_div.2 ⟨_, o.ord a⟩
  · obtain ⟨⟨A, a, rfl⟩, M, m, rfl⟩ := And.intro (ex x) (ex ((Sheaves.thick_liesOn _).ext₂ t x c))
    change IsomorphismClass.Ext _ _ _
    rw [h.inverse_image a, h.inverse_image m]; exact h.ext a m t
  all_goals obtain ⟨N, n, rfl⟩ := ex l
  · obtain ⟨a, rfl⟩ := K'.mem_div.1 d
    change inverse φ (IsomorphismClass.twist _ _) = IsomorphismClass.twist _ _
    rw [← o.ord, deg_ord, deg_ord, twist_image, h.inverse_image n, h.inverse_image n.twist, twist_isoClass]
  · obtain ⟨a, p, rfl⟩ := K'.of_eff d
    change inverse φ (IsomorphismClass.cone _ _) = IsomorphismClass.cone _ _
    rw [← o.ord, deg_ord, deg_ord, cone_isoClass, (o.sends p).res, twist_image, h.inverse_image n, cone_isoClass, twist_isoClass, map_neg]
    exact h.inverse_image ((nilClass _).ext₃ (Descent.ext_cone _) n n.twist).twist
  · change IsomorphismClass.mass _ = IsomorphismClass.mass _
    rw [h.inverse_image n, mass_isoClass, mass_isoClass]; exact congrArg ENNReal.toReal (Hom.esize_push R φ _).symm
  · rw [h.inverse_image n, euler_ob_eq_chi, euler_ob_eq_chi]; exact finsum_congr fun _ => congrArg (_ * ENNReal.toReal ·) ((φ.cohomologyLength_push₂ ..).trans (by rw [map_zero]; rfl)).symm

end FormsAsCovers.Period.Local
