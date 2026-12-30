import Gln.GaussianModel.FormsAsCovers.Period.Local.InverseOfDirectImage

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Cox FormsAsCovers.Tests.Mods
open FormsAsCovers.Period.Local (image Sends twist_image)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G]

section
variable (y z : Form 𝒜) (M : IsomorphismClass 𝔸 R) {X Y Z : IsomorphismClass 𝔸 R}

@[simp] theorem twist_zero : M.twist 0 = M := by induction M with | _ M => exact twist_isoClass.trans (ob_eq_ob_iff_nonempty_iso.2 ⟨twZero M rfl⟩)

theorem ext_twist (g : G) (t : X.Ext Y Z) : (X.twist g).Ext (Y.twist g) (Z.twist g) := ext_ob_iff_isExt.2 (IsExt.map t _)

theorem ext_cone : (M.twist (-y.g)).Ext M (M.cone y) := by induction M with | _ M => simpa only [cone_isoClass, twist_isoClass, ext_ob_iff_isExt] using ext_res' y M

theorem cone_mul : ((M.cone y).twist (-z.g)).Ext (M.cone (y * z)) (M.cone z) := by
  simp only [IsomorphismClass.cone, twist_isoClass, ext_ob_iff_isExt]
  exact ((ext_res_mul ..).map _).of_iso (twAdd _ (neg_add y.g z.g).symm).symm (.refl _) (twAdd _ (by change _ + -(y.g + z.g) = _; abel))

theorem cone_comm : (M.cone y).cone z = (M.cone z).cone y := by
  induction M with | _ M =>
  simp only [cone_isoClass, IsomorphismClass.cone_twist, IsomorphismClass.twist_twist]
  exact congrArg₂ _ (add_comm ..) (ob_eq_ob_iff_nonempty_iso.2 ⟨ObjectProperty.isoMk _ (timesComm ..)⟩)

theorem cone_ext (t : X.Ext Y Z) : (X.cone y).Ext (Y.cone y) (Z.cone y) := by
  simp only [IsomorphismClass.cone, twist_isoClass, ext_ob_iff_isExt]
  exact (FinPart.isExt_iff.2 (ext_times _ (FinPart.isExt_iff.1 t))).map _

end

section
variable {B' S' : Type} [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G → S'} [GradedRing 𝒜'] {𝔸' : Axes 𝒜' r} (φ : Hom 𝔸' 𝔸) {X Y Z : IsomorphismClass 𝔸 R}

def low (M : IsomorphismClass 𝔸 R) : IsomorphismClass 𝔸' R := ob ((image φ).obj M.out)

theorem low_obj_eq_obj_image (M : 𝔸.Mod R) : low φ (ob M) = ob ((image φ).obj M) := ob_eq_ob_iff_nonempty_iso.2 ⟨(image φ).mapIso (outIso M)⟩

theorem low_ext (t : X.Ext Y Z) : (low φ X).Ext (low φ Y) (low φ Z) := ext_ob_iff_isExt.2 (IsExt.map t _)

theorem low_twist (g) : low φ (X.twist (φ.deg g)) = (low φ X).twist g := (low_obj_eq_obj_image ..).trans (twist_image g).symm

theorem low_cone {y z} (h : Sends φ y z) : low φ (X.cone z) = (low φ X).cone y := by
  induction X with | _ X => rw [cone_isoClass, ← h.1, ← map_neg, low_twist, low_obj_eq_obj_image, low_obj_eq_obj_image, cone_isoClass, h.res]

@[simp] theorem mass_low : (low φ X).mass = X.mass := mass_isoClass.trans (congrArg ENNReal.toReal (by simp))

end

variable (𝒜) in
structure Over where
  B' : Type
  [ring : Ring B']
  deg : G → AddSubgroup B'
  [graded : GradedRing deg]
  hom : B →+* B'
  mem {g : G} {x : B} : x ∈ 𝒜 g → hom x ∈ deg g
  central (y : Form 𝒜) (b : B') : Commute (hom y.x) b

attribute [instance] Over.ring Over.graded

namespace Over
variable (O : Over 𝒜) {P : Type}

@[simps] def form : Form 𝒜 →* Form O.deg where
  toFun y := ⟨y.g, O.hom y.x, O.mem y.mem, O.central y⟩
  map_one' := form_ext rfl (map_one O.hom)
  map_mul' _ _ := form_ext rfl (map_mul O.hom ..)

omit [Module ℝ G] in
theorem mem_span {s t x} {n : ℕ} (h : Set.MapsTo O.hom s t) (m : x ^ n ∈ Ideal.span s) : O.hom x ^ n ∈ Ideal.span t :=
  map_pow O.hom x n ▸ (Ideal.span_le (I := .comap O.hom (.span t))).2 (fun _ k => Ideal.subset_span (h k)) m

variable (𝔸) in
abbrev axes : Axes O.deg r :=
  ⟨𝔸.h, (O.hom <| 𝔸.x ·), (O.mem <| 𝔸.mem ·), (O.central <| 𝔸.form ·), fun g i => (𝔸.strong g i).imp fun _ => O.mem_span (Set.mapsTo_iUnion_iUnion fun _ _ => O.mem)⟩

variable (𝔸) in
abbrev map : Hom 𝔸 (O.axes 𝔸) := ⟨.id _, O.hom, fun _ _ => O.mem, rfl, fun _ => rfl⟩

def cox (K : Cox 𝔸 P) : Cox (O.axes 𝔸) P where
  nef := K.nef
  mem := K.mem
  absorbs := K.absorbs
  sections h := let ⟨s, e, z⟩ := K.sections h; ⟨(O.form <| s ·), e, fun i => (z i).imp fun _ => O.mem_span (Set.forall_mem_range.2 (⟨·, rfl⟩))⟩
  ord := K.ord
  injective := K.injective
  eqn g := O.hom (K.eqn g)
  eqn_mem h := O.mem (K.eqn_mem h)
  central h := O.central ⟨_, _, K.eqn_mem h, K.central h⟩
  eqn_zero := by rw [K.eqn_zero, map_one]
  eqn_add h k := by rw [K.eqn_add h k, map_mul]
  apart h i := (K.apart h i).imp fun _ => O.mem_span (by simp [Set.MapsTo])

theorem sends (K : Cox 𝔸 P) (g) : Sends (O.map 𝔸) (K.form g) ((O.cox K).form g) := ⟨rfl, by simp only [Cox.form, cox]; split <;> simp [*]⟩

theorem killed {K : Cox 𝔸 P} {D} {M : IsomorphismClass (O.axes 𝔸) R} : (O.cox K).Killed D M → K.Killed D (low (O.map 𝔸) M)
  | ⟨g, a, l, k⟩ => K.killed_ob_iff.2 ⟨g, a, l, (O.sends K g).kills k⟩

open DirectSum in
abbrev sub (s : Set O.B') (h : ∀ a ∈ s, (∃ g, a ∈ O.deg g) ∧ ∀ x, Commute a (O.hom x)) : Over 𝒜 where
  B' := Subring.centralizer s
  deg g := (O.deg g).comap (Subring.centralizer s).subtype.toAddMonoidHom
  graded := {
    one_mem := SetLike.one_mem_graded O.deg
    mul_mem _ _ _ _ a b := SetLike.mul_mem_graded (A := O.deg) a b
    toDecomposition := IsInternal.chooseDecomposition _ <| by
      classical
      let f g := (Subring.centralizer s).subtype.toAddMonoidHom.addSubgroupComap (O.deg g)
      have e x : (DirectSum.coeAddMonoidHom _ x).1 = (decompose O.deg).symm (DirectSum.map f x) := by
        induction x using DirectSum.induction_on with
        | add _ _ a b => rw [map_add, map_add, decompose_symm_add, ← a, ← b]; rfl
        | _ => simp [f]
      refine ⟨fun x y k => (map_injective f).2 (fun _ _ _ q => Subtype.ext (Subtype.ext congr(($q).1))) ((decompose O.deg).symm.injective (by rw [← e, ← e, k])), fun x => ?_⟩
      have m g : (decompose O.deg x.1 g).1 ∈ Subring.centralizer s := fun a k => by
        obtain ⟨i, m⟩ := (h a k).1
        rw [← coe_decompose_mul_add_of_left_mem O.deg m, x.2 a k, add_comm, coe_decompose_mul_add_of_right_mem O.deg m]
      exact ⟨∑ g ∈ (decompose O.deg x.1).support, .of _ g ⟨⟨_, m g⟩, (decompose O.deg x.1 g).2⟩, Subtype.ext (by simpa using sum_support_decompose O.deg x.1)⟩ }
  hom := O.hom.codRestrict _ fun x a m => (h a m).2 x
  mem := O.mem
  central y _ := Subtype.ext (O.central y _)

theorem exists_cone {M : (O.axes 𝔸).Mod R} {y z j : Form O.deg} {a b g} (e : g + z.g = y.g) (ma : a ∈ O.deg g) (mb : b ∈ O.deg (y.g - j.g))
    (c : ∀ x, Commute a (O.hom x) ∧ Commute b (O.hom x)) (ab : Commute a b) (eq : y.x = a * z.x + b * j.x) (k : Kills j (𝟙 M.obj)) :
    ∃ C, ((low (O.map 𝔸) (ob M)).twist (-g)).Ext (low (O.map 𝔸) (ob M)) C ∧
      (C.twist (-z.g)).Ext (low (O.map 𝔸) ((ob M).cone y)) (low (O.map 𝔸) ((ob M).cone z)) := by
  let O' := O.sub {a, b} (by rintro _ (rfl | rfl); exacts [⟨⟨_, ma⟩, (c · |>.1)⟩, ⟨⟨_, mb⟩, (c · |>.2)⟩])
  let := O'.graded
  let φ : Hom (O'.axes 𝔸) (O.axes 𝔸) := ⟨.id _, Subring.subtype _, fun _ _ => id, rfl, fun _ => rfl⟩
  let f (y : Form O.deg) : Form O'.deg := ⟨y.g, ⟨y.x, fun a _ => (y.central a).symm⟩, y.mem, fun _ => Subtype.ext (y.central _)⟩
  let a' : Form O'.deg := ⟨g, ⟨a, by rintro _ (rfl | rfl); exacts [rfl, ab.symm]⟩, ma, fun x => Subtype.ext (x.2 a (.inl rfl))⟩
  let b' : Form O'.deg := ⟨y.g - j.g, ⟨b, by rintro _ (rfl | rfl); exacts [ab, rfl]⟩, mb, fun x => Subtype.ext (x.2 b (.inr rfl))⟩
  have two (X : IsomorphismClass _ R) : low (O.map 𝔸) X = low (O'.map 𝔸) (low φ X) := .symm <| (low_obj_eq_obj_image ..).trans <|
    ob_eq_ob_iff_nonempty_iso.2 ⟨ObjectProperty.isoMk _ ((φ.pushComp R (O'.map 𝔸) (O.map 𝔸) (fun _ => rfl) fun _ => rfl).app _)⟩
  have same : (low φ (ob M)).cone (f y) = (low φ (ob M)).cone (a' * f z) := by
    have k : Kills (b' * f j) (𝟙 ((image φ).obj M).obj) := (Sends.kills (φ := φ) (y := f j) ⟨rfl, rfl⟩ k).of_dvd (dvd_mul_left ..)
    replace k := (Category.id_comp _).symm.trans k
    rw [show (b' * f j).g = y.g from sub_add_cancel ..] at k
    rw [low_obj_eq_obj_image, cone_isoClass, cone_isoClass]
    refine congrArg₂ _ (congrArg _ e.symm) (ob_eq_ob_iff_nonempty_iso.2 ⟨ObjectProperty.isoMk _ (eqToIso ?_)⟩)
    dsimp only [res]
    rw [show (a' * f z).g = y.g from e, show (f y).cen = (a' * f z).cen + (b' * f j).cen from Subtype.ext (Subtype.ext eq)]
    exact congrArg Descent.cone (.trans (by simp only [times, toTwist_add]; rfl) (add_eq_left.2 k))
  simp only [two, low_cone φ (y := f y) (z := y) ⟨rfl, rfl⟩, low_cone φ (y := f z) (z := z) ⟨rfl, rfl⟩, same, ← low_twist (O'.map 𝔸)]
  exact ⟨_, low_ext _ (ext_cone a' _), low_twist (O'.map 𝔸) (R := R) _ ▸ low_ext _ (cone_mul a' (f z) _)⟩

end Over
end FormsAsCovers.Summit.Fibres.Finer
