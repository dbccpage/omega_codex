import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.TwoFrameLabels

noncomputable section
namespace GaussianFoundations.Laurent
open Label
open Link (Comp)
variable {R R' R'' : Type} [OpField R] [OpField R'] [OpField R''] {ι κ : Type*} {G H K : Type}
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H]
  [Group K] [TopologicalSpace K] [MeasurableSpace K] [CGroup K] {a b c : Frame}
set_option linter.unusedSectionVars false

variable (R G) in
structure Cover extends Link R G where
  comp : Comp toLink toLink toLink

namespace Cover

instance : CoeFun (Cover R G) fun _ => Frame → Frame → Label R G := ⟨fun Y => Y.toLink.toFun⟩

variable {Y Y' Y'' : Cover R G} {Z Z' : Cover R H} {m n : Link R G} (φ : R →ₒ R') (π : G →ₜ* H)

theorem toLink_inj : Y.toLink = Y'.toLink ↔ Y = Y' := by cases Y; cases Y'; simp
@[ext] theorem ext (h : ∀ a b, a ⫫ b → Y a b = Y' a b) : Y = Y' := toLink_inj.1 (Link.ext h)
@[simp] theorem toLink_inv : Y.toLink⁻¹ = Y.toLink := Y.comp.div_right.inv.unique (by simpa using Y.comp.div_right)
@[simp] theorem inv_apply : (Y a b)⁻¹ = Y b a := congrArg (fun m : Link R G => m b a) Y.toLink_inv

def image (Y : Cover R G) (φ : R →ₒ R') : Cover R' G := ⟨_, Y.comp.image φ⟩

def push (Y : Cover R G) (π : G →ₜ* H) : Cover R H := ⟨_, Y.comp.push π⟩

def prod (Y : Cover R G) (Z : Cover R H) : Cover R (G × H) := ⟨_, Y.comp.prod Z.comp⟩

def reframe (Y : Cover R G) (f : Frame →[Sym] Frame) : Cover R G := ⟨_, Y.comp.reframe f f f⟩

instance instOne : One (Cover R G) := ⟨1, fun _ _ _ _ _ _ => by simp [isMul_iff]⟩

@[simp] theorem toLink_image : (Y.image φ).toLink = Y.toLink.image φ := rfl
@[simp] theorem toLink_push : (Y.push π).toLink = Y.toLink.push π := rfl
@[simp] theorem toLink_prod : (Y.prod Z).toLink = Y.toLink.prod Z.toLink := rfl
@[simp] theorem toLink_reframe {f} : (Y.reframe f).toLink = Y.toLink.reframe f f := rfl
@[simp] theorem toLink_one : (1 : Cover R G).toLink = 1 := rfl
@[simp] theorem image_id : Y.image (.id R) = Y := rfl
@[simp] theorem image_image (ψ : R' →ₒ R'') : (Y.image φ).image ψ = Y.image (ψ.comp φ) := rfl
@[simp] theorem image_one : (1 : Cover R G).image φ = 1 := by simp [← toLink_inj]
@[simp] theorem image_push : (Y.push π).image φ = (Y.image φ).push π := by simp [← toLink_inj]
@[simp] theorem image_prod : (Y.prod Z).image φ = (Y.image φ).prod (Z.image φ) := by simp [← toLink_inj]
@[simp] theorem push_one : (1 : Cover R G).push π = 1 := by simp [← toLink_inj]
@[simp] theorem push_id : Y.push (.id G) = Y := by simp [← toLink_inj]
@[simp] theorem push_push (ρ : H →ₜ* K) : (Y.push π).push ρ = Y.push (ρ.comp π) := by simp [← toLink_inj]
@[simp] theorem push_trivial : Y.push (1 : G →ₜ* H) = 1 := Cover.ext fun _ _ _ => map_const _ 1 (m := measurable_const)

structure IsIso (Y Y' : Cover R G) (m : Link R G) : Prop where
  left : Comp Y.toLink m m
  right : Comp m Y'.toLink m

theorem isIso (Y : Cover R G) : Y.IsIso Y Y.toLink := ⟨Y.comp, Y.comp⟩

namespace IsIso
variable (h : Y.IsIso Y' m)
include h

theorem inv : Y'.IsIso Y m⁻¹ := ⟨by simpa using h.right.inv, by simpa using h.left.inv⟩
theorem comp_inv : Comp m m⁻¹ Y.toLink := h.left.div_right
theorem inv_comp : Comp m⁻¹ m Y'.toLink := h.right.div_left

theorem comp (k : Y'.IsIso Y'' n) : Comp m n (m * n) := let ⟨_, r, _⟩ := h.right.exists_assoc k.left; r.eq ▸ r

theorem mul (k : Y'.IsIso Y'' n) : Y.IsIso Y'' (m * n) := ⟨(h.left.assoc (h.comp k)).1 (h.comp k), ((h.comp k).assoc k.right).2 (h.comp k)⟩

theorem mul_assoc {X p} (k : Y'.IsIso Y'' n) (l : Y''.IsIso X p) : m * n * p = m * (n * p) :=
  (((h.comp k).assoc (k.comp l)).2 (h.comp (k.mul l))).eq

theorem image (φ : R →ₒ R') : (Y.image φ).IsIso (Y'.image φ) (m.image φ) := ⟨h.left.image φ, h.right.image φ⟩
theorem push (π : G →ₜ* H) : (Y.push π).IsIso (Y'.push π) (m.push π) := ⟨h.left.push π, h.right.push π⟩
theorem prod {n} (k : Z.IsIso Z' n) : (Y.prod Z).IsIso (Y'.prod Z') (m.prod n) := ⟨h.left.prod k.left, h.right.prod k.right⟩

theorem commute_first (k : Y.IsIso Y'' n) (ab : a ⫫ b) (ac : a ⫫ c) (bc : b ⫫ c) : (m a b).Commute (n a c) :=
  inv_commute.1 (h.inv.comp k ab.symm bc ac).commute

theorem commute_second (k : Y''.IsIso Y' n) (ab : a ⫫ b) (ac : a ⫫ c) (bc : b ⫫ c) : (m a c).Commute (n b c) :=
  commute_inv.1 (h.comp k.inv ac ab bc.symm).commute

theorem commute (k : Y.IsIso Y' n) (ab : a ⫫ b) : (m a b).Commute (n a b) := by
  obtain ⟨c, f⟩ := Frame.exists_fresh (a, b); rw [apart_prod] at f
  rw [← (k.left f.1.symm ab f.2).eq]
  exact (h.commute_first Y.isIso ab f.1.symm f.2.symm).mul_right (h.commute_second k f.1.symm ab f.2)

end IsIso

theorem comp_of_isIso {X : ι → Cover R G} {m : ι → Link R G} (h : ∀ i, (X i).IsIso Y (m i)) (i j k) :
    Comp (m i * (m j)⁻¹) (m j * (m k)⁻¹) (m i * (m k)⁻¹) := by
  convert ((h i).mul (h j).inv).comp ((h j).mul (h k).inv) using 1
  rw [(h i).mul_assoc (h j).inv ((h j).mul (h k).inv), ← (h j).inv.mul_assoc (h j) (h k).inv, (h j).inv_comp.eq, (h k).inv.left.eq]

theorem exists_joint [Finite ι] (Y : Cover R G) {a : ι → Frame} (s : Pairwise (a · ⫫ a ·)) :
    ∃ P : Label R (ι → G), ∀ i j, i ≠ j → Y (a i) (a j) = P.map fun x => x i * (x j)⁻¹ := Link.exists_joint (fun _ _ _ => Y.comp) s

theorem IsIso.exists_joint [Finite ι] (h : Y.IsIso Y' m) (p : ι → Prop) [DecidablePred p] {a : ι → Frame} (s : Pairwise (a · ⫫ a ·)) :
    ∃ P : Label R (ι → G), ∀ i j, i ≠ j →
      (if p i then if p j then Y.toLink else m else if p j then m⁻¹ else Y'.toLink) (a i) (a j) = P.map fun x => x i * (x j)⁻¹ := by
  refine Link.exists_joint (fun i j k => ?_) s
  split_ifs <;> simp only [Cover.comp, h.left, h.right, h.inv.left, h.inv.right, h.comp_inv, h.inv_comp]

def Isomorphic (Y Y' : Cover R G) : Prop := ∃ m, Y.IsIso Y' m

@[inherit_doc] scoped[GaussianFoundations.Laurent] infix:50 " ≋ " => Cover.Isomorphic

theorem IsIso.iso (h : Y.IsIso Y' m) : Y ≋ Y' := ⟨m, h⟩

namespace Isomorphic

@[refl, simp] theorem refl (Y : Cover R G) : Y ≋ Y := Y.isIso.iso
@[symm] theorem symm : Y ≋ Y' → Y' ≋ Y := fun ⟨_, h⟩ => h.inv.iso
@[trans] theorem trans : Y ≋ Y' → Y' ≋ Y'' → Y ≋ Y'' := fun ⟨_, h⟩ ⟨_, k⟩ => (h.mul k).iso
@[gcongr] theorem image (h : Y ≋ Y') (φ : R →ₒ R') : Y.image φ ≋ Y'.image φ := let ⟨_, h⟩ := h; (h.image φ).iso
@[gcongr] theorem push (h : Y ≋ Y') (π : G →ₜ* H) : Y.push π ≋ Y'.push π := let ⟨_, h⟩ := h; (h.push π).iso
@[gcongr] theorem prod : Y ≋ Y' → Z ≋ Z' → Y.prod Z ≋ Y'.prod Z' := fun ⟨_, h⟩ ⟨_, k⟩ => (h.prod k).iso

end Isomorphic

instance : IsEquiv (Cover R G) (· ≋ ·) where
  refl := .refl
  trans _ _ _ := .trans
  symm _ _ := .symm

theorem isIso_reframe (Y : Cover R G) (f) : (Y.reframe f).IsIso Y (Y.toLink.reframe f (.id _)) :=
  ⟨Y.comp.reframe _ _ _, by simpa using Y.comp.reframe f (.id _) (.id _)⟩

theorem prod_push_fst : (Y.prod Z).push (.fst G H) ≋ Y := by
  convert (Y.isIso_reframe ⟨Frame.fst, by simp⟩).iso using 1
  refine Cover.ext fun a b h => ?_
  simpa [h] using! Commute.pair_fst (u := Y a.fst b.fst) (v := Z a.snd b.snd) (m := measurable_fst) (Apart.labels (by apart))

theorem prod_push_snd : (Y.prod Z).push (.snd G H) ≋ Z := by
  convert (Z.isIso_reframe ⟨Frame.snd, by simp⟩).iso using 1
  refine Cover.ext fun a b h => ?_
  simpa [h] using! Commute.pair_snd (u := Y a.fst b.fst) (v := Z a.snd b.snd) (m := measurable_snd) (Apart.labels (by apart))

theorem iso_prod_push (X : Cover R (G × H)) : X ≋ (X.push (.fst G H)).prod (X.push (.snd G H)) := by
  refine ⟨.of fun a b => ((X a b.fst).map Prod.fst).pair ((X a b.snd).map Prod.snd), fun a b c ab ac bc => ?_, fun a b c ab ac bc => ?_⟩
  · obtain ⟨P, e⟩ := X.exists_joint (a := ![a, b, c.fst, c.snd]) (by frames_apart)
    have := And.intro (e 0 1) (And.intro (e 0 2) (And.intro (e 0 3) (And.intro (e 1 2) (e 1 3))))
    simp at this; simp [ac, bc, this, isMul_iff, Prod.mul_def]
  · obtain ⟨P, e⟩ := X.exists_joint (a := ![a, b.fst, b.snd, c.fst, c.snd]) (by frames_apart)
    have := And.intro (e 0 1) (And.intro (e 0 2) (And.intro (e 0 3) (And.intro (e 0 4) (And.intro (e 1 3) (e 2 4)))))
    simp at this; simp [ab, ac, bc, this, isMul_iff]

theorem iso_iff_parts {X X' : Cover R (G × H)} : X ≋ X' ↔ X.push (.fst G H) ≋ X'.push (.fst G H) ∧ X.push (.snd G H) ≋ X'.push (.snd G H) :=
  ⟨fun h => ⟨h.push _, h.push _⟩, fun h => X.iso_prod_push.trans ((h.1.prod h.2).trans X'.iso_prod_push.symm)⟩

theorem iso_prod_iff {X : Cover R (G × H)} : X ≋ Y.prod Z ↔ X.push (.fst G H) ≋ Y ∧ X.push (.snd G H) ≋ Z :=
  ⟨fun h => ⟨(h.push _).trans prod_push_fst, (h.push _).trans prod_push_snd⟩, fun h => X.iso_prod_push.trans (h.1.prod h.2)⟩

variable {u u' : Frame →[Sym] Label R G}

def Solves (Y : Cover R G) (u : Frame →[Sym] Label R G) : Prop := ∀ ⦃a b⦄, a ⫫ b → Y a b = u a * (u b)⁻¹

def _root_.GaussianFoundations.Laurent.Link.ratio (u u' : Frame →[Sym] Label R G) : Link R G := .of fun a b => u a * (u' b)⁻¹

@[simp] theorem _root_.GaussianFoundations.Laurent.Link.ratio_apply (h : a ⫫ b) : Link.ratio u u' a b = u a * (u' b)⁻¹ := Link.of_apply h

theorem comp_ratio (u u' u'' : Frame →[Sym] Label R G) : Comp (.ratio u u') (.ratio u' u'') (.ratio u u'') := fun a b c ab ac bc => by
  obtain ⟨P, x, y, z⟩ := exists_triple (u := u a) (v := u' b) (w := u'' c) (Apart.labels (by apart)) (Apart.labels (by apart)) (Apart.labels (by apart))
  simp [ab, ac, bc, ← x, ← y, ← z, isMul_iff]

def ofSolution (u : Frame →[Sym] Label R G) : Cover R G := ⟨_, comp_ratio u u u⟩

theorem solves_iff : Y.Solves u ↔ Y.toLink = .ratio u u := by simp +contextual [Solves, Link.ext_iff]
theorem solves_ofSolution : (ofSolution u).Solves u := solves_iff.2 rfl

theorem Solves.isIso (h : Y.Solves u) (k : Y'.Solves u') : Y.IsIso Y' (.ratio u u') :=
  ⟨solves_iff.1 h ▸ comp_ratio _ _ _, solves_iff.1 k ▸ comp_ratio _ _ _⟩

theorem Solves.isMul (h : Y.Solves u) (ab : a ⫫ b) : IsMul (Y a b) (u b) (u a) := by
  simpa using IsMul.div_right ⟨Apart.labels (by apart), (h ab).symm⟩

theorem solves_one : (1 : Cover R G).Solves ⟨1, by simp⟩ := fun _ _ _ => (by simp : (1 : Label R G) = 1 * 1⁻¹)

theorem IsIso.exists_solution (h : Y.IsIso Y' m) (k : Y'.Solves u') : ∃ u, Y.Solves u ∧ m = .ratio u u' := by
  have i := k.isIso solves_one
  obtain ⟨n, j, e⟩ : ∃ n, Y.IsIso 1 n ∧ Comp m _ n := ⟨_, h.mul i, h.comp i⟩
  have s {a b c : Frame} (ab : a ⫫ b) (ac : a ⫫ c) : n a b = n a c := by
    obtain ⟨d, f⟩ := Frame.exists_fresh (a, b, c); simp only [apart_prod] at f
    exact (j.right f.1.symm ab f.2.1).eq.symm.trans (j.right f.1.symm ac f.2.2).eq
  obtain ⟨a, f⟩ := Frame.exists_fresh (default : Frame)
  obtain ⟨u, q⟩ := Frame.exists_hom (a := a) (x := n a default) fun g e => by simpa [e] using s (e ▸ f.smul g) f
  obtain rfl : n = .ratio u ⟨1, by simp⟩ := Link.ext_at f (by rw [Link.ratio_apply f, q]; exact (by simp : n a default = n a default * 1⁻¹))
  exact ⟨u, solves_iff.2 (j.comp_inv.unique (comp_ratio _ _ _).div_right), e.div_right.unique (comp_ratio _ _ _).div_right⟩

theorem iso_one_iff : Y ≋ 1 ↔ ∃ u, Y.Solves u :=
  ⟨fun ⟨_, h⟩ => (h.exists_solution solves_one).imp fun _ => And.left, fun ⟨_, h⟩ => (h.isIso solves_one).iso⟩

theorem Solves.exists_translate (h : Y.Solves u) (k : Y.Solves u') : ∃ t : G, ∀ a, u' a = (u a).map (· * t) := by
  have cm a : (u a).Commute (u' a) := by
    obtain ⟨b, f⟩ := Frame.exists_fresh a
    have := (h.isIso solves_one).commute (k.isIso solves_one) f.symm
    simp only [Link.ratio_apply f.symm] at this
    simpa using (show (u a * 1⁻¹).Commute (u' a * 1⁻¹) from this)
  have e {a b : Frame} (ab : a ⫫ b) : (u a)⁻¹ * u' a = (u b)⁻¹ * u' b := by
    have e := (h ab).symm.trans (k ab)
    obtain ⟨P, p, q⟩ := (Apart.labels (by apart : (u a).pair (u' a) ⫫ (u b).pair (u' b))).exists_pair
    obtain ⟨A, x, y⟩ := (cm a).exists_pair; obtain ⟨B, z, w⟩ := (cm b).exists_pair
    simp [← x, ← y, ← z, ← w] at p q
    simp only [← x, ← y, ← z, ← w, ← p, ← q, map_map, inv_map, map_mul_map, map_eq_map] at e ⊢
    filter_upwards [e] with t e
    simp [mul_inv_eq_iff_eq_mul.1 e, mul_assoc]
  have e a b : (u a)⁻¹ * u' a = (u b)⁻¹ * u' b := by
    obtain ⟨c, f⟩ := Frame.exists_fresh (a, b); rw [apart_prod] at f; exact (e f.1).symm.trans (e f.2)
  obtain ⟨t, q⟩ := Label.exists_const (u := (u default)⁻¹ * u' default) fun g => by simpa using e (g • default) default
  refine ⟨t, fun a => ?_⟩
  simpa [mul_const] using (IsMul.div_left ⟨inv_commute.2 (cm a), (e _ _).trans q⟩).eq.symm

end Cover
end GaussianFoundations.Laurent
