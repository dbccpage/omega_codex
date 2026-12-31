import Gln.GaussianModel.AllRanks.Complexes.Devissage
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Gluing

noncomputable section
namespace FormsAsCovers.Tests.Mods
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {y z w : Form 𝒜} {a b c : G}

section
variable {E F K : 𝔸.Large R} {f : E ⟶ F} {p : F ⟶ K}

theorem kills_tri (t : IsTri f p) (h : Kills y f) (k : Kills z p) : Kills (y * z) (𝟙 F) := by
  obtain ⟨v, e⟩ := (t.map (𝔸.twist R z.g)).lift (F.times z.cen z.g) ((comp_times p).symm.trans k)
  rw [mul_comm, kills_mul, Category.id_comp, ← e]
  exact (kills_twist.2 h).left v

theorem kills_ext (t : IsExt E F K) (h : Kills y (𝟙 E)) (k : Kills z (𝟙 K)) : Kills (y * z) (𝟙 F) :=
  let ⟨_, _, t⟩ := t; kills_tri t h.src k.tgt

theorem kills_iso (e : E ≅ F) (h : Kills y (𝟙 E)) : Kills y (𝟙 F) := e.inv_hom_id ▸ h.src.left e.inv

theorem kills_shift (n : ℤ) : Kills y (𝟙 (E⟦n⟧)) ↔ Kills y (𝟙 E) := by
  rw [kills_id, kills_id, times_shift, ← (shiftFunctor _ n).map_eq_zero_iff (f := E.times y.cen y.g)]
  exact Preadditive.IsIso.comp_right_eq_zero ..

theorem kills_twist_obj : Kills y (𝟙 ((𝔸.twist R a).obj E)) ↔ Kills y (𝟙 E) := by rw [← CategoryTheory.Functor.map_id, kills_twist]

theorem kills_cone (y : Form 𝒜) (E : 𝔸.Large R) : Kills (y * y) (𝟙 (cone (E.times y.cen y.g))) := by
  obtain ⟨d, t⟩ := tri_cone (E.times y.cen y.g)
  refine kills_tri (f := toCone _) (p := d) (isTri_of_mem (Pretriangulated.rot_of_distTriang _ t)) ?_ ?_
  · have : ((𝔸.twist R y.g).obj E).times y.cen y.g = (𝔸.twist R y.g).map (E.times y.cen y.g) :=
      (cancel_mono ((𝔸.twistAdd R y.g y.g _ rfl).hom.app E)).1 ((toTwist_twist ..).trans (twist_map_toTwist ..).symm)
    rw [Kills, comp_times, this, ← Functor.map_comp, (tri_cone _).zero, Functor.map_zero]
  · have : d ≫ (E.times y.cen y.g)⟦(1 : ℤ)⟧' = 0 := Pretriangulated.comp_distTriang_mor_zero₃₁ _ t
    rw [Kills, times_shift, reassoc_of% this, zero_comp]

theorem nilClass (y : Form 𝒜) : IsTriClass (Nil (𝔸 := 𝔸) (R := R) y) := ⟨fun h => ⟨0, h.eq_of_src ..⟩, fun _ h => h.shift, Nil.ext⟩

theorem nil_of_kills (h : Kills y (𝟙 E)) : Nil y E := nil_iff.2 ⟨1, by rwa [pow_one]⟩

theorem nil_of_pow {n : ℕ} (h : Nil (y ^ n) E) : Nil y E := let ⟨k, h⟩ := nil_iff.1 h; nil_iff.2 ⟨n * k, by rwa [pow_mul]⟩

theorem exists_factor (h : Kills y f) : ∃ (u : E ⟶ (cone (F.times y.cen y.g))⟦(-1 : ℤ)⟧) (v : _), u ≫ v = f :=
  let ⟨v, t⟩ := (tri_cone (F.times y.cen y.g)).inv; (t.lift f h).imp fun _ e => ⟨v, e⟩

def Avoids (y : Form 𝒜) (E : 𝔸.Large R) : Prop := IsIso (E.times y.cen y.g)

theorem avoids_iff : Avoids y E ↔ IsZero (cone (E.times y.cen y.g)) := (tri_cone _).isIso_left

def coneTwist (y : Form 𝒜) (a : G) (E : 𝔸.Large R) : cone (((𝔸.twist R a).obj E).times y.cen y.g) ≅ (𝔸.twist R a).obj (cone (E.times y.cen y.g)) :=
  (coneCongr (f' := (𝔸.mul R y.cen a (a + y.g)).app E) (.refl _) ((𝔸.twistAdd R a y.g _ rfl).app E) ((toTwist_twist ..).trans (Category.id_comp _).symm)).symm ≪≫
    coneCongr (.refl _) ((𝔸.twistAdd R y.g a _ (add_comm ..)).app E) ((twist_map_toTwist ..).trans (Category.id_comp _).symm) ≪≫ coneMap ..

theorem Avoids.twist (h : Avoids y E) (a : G) : Avoids y ((𝔸.twist R a).obj E) :=
  avoids_iff.2 ((Functor.map_isZero _ (avoids_iff.1 h)).of_iso (coneTwist y a E))

theorem avoids_one (E : 𝔸.Large R) : Avoids 1 E := by
  change IsIso ((𝔸.toTwist R 1 0).app E)
  rw [toTwist_eq, mul_of_one]; infer_instance

theorem Avoids.mul (h : Avoids y E) (k : Avoids z E) : Avoids (y * z) E := by
  obtain ⟨e, w⟩ := exists_times_mul y z E
  unfold Avoids at *
  rw [w]; infer_instance

theorem Avoids.pow (h : Avoids y E) (n : ℕ) : Avoids (y ^ n) E := by
  induction n with
  | zero => rw [pow_zero]; exact avoids_one E
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Avoids.eq_zero (h : Avoids y E) (k : Kills y f) : f = 0 := by
  have : IsIso _ := h
  rwa [Kills, comp_times, Preadditive.IsIso.comp_left_eq_zero, Functor.map_eq_zero_iff] at k

theorem Avoids.isZero (h : Avoids y E) (k : Nil y E) : IsZero E := let ⟨n, k⟩ := nil_iff.1 k; (IsZero.iff_id_eq_zero _).2 ((h.pow n).eq_zero k)

open Pretriangulated in
theorem avoidsClass (y : Form 𝒜) : IsTriClass (Avoids (𝔸 := 𝔸) (R := R) y) where
  zero h := h.isIso (Functor.map_isZero _ h) _
  shift n h := by unfold Avoids at *; rw [times_shift]; infer_instance
  ext₂ {E F K} := fun ⟨f, p, d, t⟩ h k => isIso₂_of_isIso₁₃ (T := .mk f p d) (T' := (𝔸.twist R y.g).mapTriangle.obj (.mk f p d))
    ⟨E.times y.cen y.g, F.times y.cen y.g, K.times y.cen y.g, comp_times f, comp_times p, by
      change d ≫ (E.times y.cen y.g)⟦(1 : ℤ)⟧' = K.times y.cen y.g ≫ (𝔸.twist R y.g).map d ≫ ((𝔸.twist R y.g).commShiftIso (1 : ℤ)).hom.app E
      rw [← comp_times_assoc, times_shift]; simp⟩ t (Functor.map_distinguished _ _ t) h k

theorem avoids_cone (h : 𝔸.NoZero {y.x, z.x}) (E : 𝔸.Large R) : Avoids z (cone (E.times y.cen y.g)) :=
  isIso_toTwist_cone (x := y.cen) (y := z.cen) (hx := y.mem) (hy := z.mem) (h := h) (t := tri_cone _)

theorem avoids_of_nil (h : 𝔸.NoZero {y.x, z.x}) (k : Nil z E) : Avoids y E := avoids_iff.2 ((avoids_cone h E).isZero (nil_cone' k _))

theorem kills_sq (h : 𝔸.NoZero {y.x, z.x}) (k : Kills (w * y) (𝟙 E)) (l : Kills (w * z) (𝟙 E)) : Kills (w * w) (𝟙 E) := by
  obtain ⟨u, v, e⟩ := exists_factor (kills_mul.1 k)
  rw [kills_mul, ← e]
  exact Kills.left (((avoidsClass z).shift _ (avoids_cone h _)).eq_zero (kills_mul.1 (kills_twist_obj.2 l).tgt)) u

def Covers (l : List (Form 𝒜)) (E : 𝔸.Large R) : Prop := ∀ F : 𝔸.Large R, (∀ z, Nil z E → Nil z F) → (∀ z ∈ l, Nil z F) → IsZero F

theorem covers_ofFn {n} {s : Fin n → Form 𝒜} (h : 𝔸.NoZero (.range fun i => (s i).x)) (E : 𝔸.Large R) : Covers (.ofFn s) E :=
  fun _ _ k => isZero_of_nil h (Set.forall_mem_range.2 fun i => ⟨s i, rfl, k _ (by simp)⟩)

theorem Covers.isZero (h : Covers [] E) : IsZero E := h E (fun _ => id) nofun

theorem Covers.tail {l} (h : Covers (y :: l) E) (k : ∀ z, Nil z E → Nil z F) (n : Nil y F) : Covers l F :=
  fun K a b => h K (fun z m => a z (k z m)) (List.forall_mem_cons.2 ⟨a y n, b⟩)

theorem Covers.kills {l} (h : Covers l E) (k : ∀ z ∈ l, ∃ n : ℕ, Kills (w * z ^ n) (𝟙 E)) : Kills (w ^ 3 ^ l.length) (𝟙 E) := by
  induction l generalizing E w with
  | nil => exact h.isZero.eq_of_src ..
  | cons y l ih =>
    obtain ⟨⟨n, e⟩, k⟩ := List.forall_mem_cons.1 k
    have := ih (E := cone (E.times (y ^ n).cen (y ^ n).g)) (w := w ^ 2) (h.tail (fun _ m => nil_cone' m _) (nil_of_pow (nil_cone _ E))) fun z m =>
      let ⟨j, e⟩ := k z m
      ⟨j * 2, by rw [pow_mul, ← mul_pow, sq]; exact kills_ext (ext_cone _).rot (kills_twist_obj.2 e) ((kills_shift _).2 e)⟩
    obtain ⟨u, v, e⟩ := exists_factor (kills_mul.1 e)
    refine Kills.of_dvd (y := w * (w ^ 2) ^ 3 ^ l.length) (kills_mul.2 (by rw [← e]; exact ((kills_shift _).2 (kills_iso (coneTwist ..).symm (kills_twist_obj.2 this))).src.left u)) ?_
    rw [← pow_mul, ← pow_succ']
    exact pow_dvd_pow _ (by have := Nat.one_le_pow l.length 3; simp only [List.length_cons]; omega)

end

abbrev tw (g : G) : 𝔸.Mod R ⥤ 𝔸.Mod R := FinPart.map (𝔸.twist R g)

def twAdd (M : 𝔸.Mod R) (h : a + b = c) : (tw b).obj ((tw a).obj M) ≅ (tw c).obj M := ObjectProperty.isoMk _ ((𝔸.twistAdd R a b c h).app M.obj)

def twZero (M : 𝔸.Mod R) (h : a = 0) : (tw a).obj M ≅ M := h ▸ ObjectProperty.isoMk _ ((𝔸.twistZero R).app M.obj)

abbrev res (y : Form 𝒜) (M : 𝔸.Mod R) : 𝔸.Mod R := ⟨cone (M.obj.times y.cen y.g), fin_cone M.property _⟩

theorem ext_res (y : Form 𝒜) (M : 𝔸.Mod R) : IsExt M ((tw y.g).obj M) (res y M) := FinPart.isExt_iff.2 (ext_cone _)

theorem ext_res_mul (y z : Form 𝒜) (M : 𝔸.Mod R) : IsExt (res y M) (res (y * z) M) ((tw y.g).obj (res z M)) :=
  let ⟨e, h⟩ := exists_times_mul y z M.obj
  FinPart.isExt_iff.2 ((ext_comp rfl).of_iso (.refl _) (coneCongr (.refl _) e (h.symm.trans (Category.id_comp _).symm)).symm (coneMap ..))

def Avoids.iso {M : 𝔸.Mod R} (h : Avoids y M.obj) : M ≅ (tw y.g).obj M := ObjectProperty.isoMk _ (@asIso _ _ _ _ _ h)

theorem _root_.FormsAsCovers.Tests.IsTriClass.fin {Q : 𝔸.Large R → Prop} (h : IsTriClass Q) : IsTriClass fun M : 𝔸.Mod R => Q M.obj :=
  ⟨fun z => h.zero (FinPart.isZero_iff.1 z), fun n a => h.iso (FinPart.shiftIso _ n).symm (h.shift n a), fun t => h.ext₂ (FinPart.isExt_iff.1 t)⟩

theorem overlap (y z : Form 𝒜) : Overlap (fun M : 𝔸.Mod R => Nil y M.obj) fun M => Nil z M.obj where
  left := (nilClass y).fin
  right := (nilClass z).fin
  factor {X Y} f h k := by
    obtain ⟨n, h⟩ := nil_iff.1 h
    obtain ⟨u, v, e⟩ := exists_factor (f := f.hom) h.src
    exact ⟨⟨_, isFin_shift.2 (fin_cone Y.property _)⟩, ObjectProperty.homMk u, ObjectProperty.homMk v, (nil_of_pow (nil_cone _ _)).shift,
      (nil_cone' k _).shift, ObjectProperty.hom_ext _ e⟩

end FormsAsCovers.Tests.Mods
