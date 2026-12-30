import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.SheafSlices
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Main

noncomputable section
namespace FormsAsCovers.Tests
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Real Mods
open RamanujanBound.Descent (cone toCone tri_cone)

namespace IsTriClass
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {Q : D → Prop} (h : IsTriClass Q)

def part (_ : IsTriClass Q) : ObjectProperty D := Q

instance : h.part.IsClosedUnderIsomorphisms := ⟨h.iso⟩

instance : h.part.IsTriangulated where
  exists_zero := (HasZeroObject.zero (C := D)).imp fun _ z => ⟨z, h.zero z⟩
  isStableUnderShiftBy n := ⟨fun _ => h.shift n⟩
  toIsTriangulatedClosed₂ := .mk' fun T t => h.ext₂ ⟨T.mor₁, T.mor₂, T.mor₃, t⟩

variable (σ : Stability D) (lo : ∀ θ X, Q X → Q (σ.lo θ X))

include lo in
theorem exists_cuts (θ) (X : h.part.FullSubcategory) : ∃ A B : h.part.FullSubcategory, σ.Cuts θ A.obj X.obj B.obj :=
  ⟨⟨_, lo θ _ X.2⟩, ⟨_, h.ext₃ (σ.isExt θ _) (lo θ _ X.2) X.2⟩, σ.cuts ..⟩

def stability : Stability h.part.FullSubcategory where
  below θ X := σ.below θ X.obj
  above θ X := σ.above θ X.obj
  below_iff {θ X} := ⟨fun a _ b => (Perp.map_iff h.part.ι).1 (a.perp b), fun k => σ.below_iff.2 fun B b f => by
    have := (Perp.map_iff h.part.ι).2 (k ⟨_, h.ext₃ (σ.isExt θ _) (lo θ _ X.2) X.2⟩ (σ.above_hi ..)) (σ.hiπ θ X.obj)
    rw [← b.π_desc f]; exact this ▸ zero_comp⟩
  above_iff {θ X} := ⟨fun a _ b => (Perp.map_iff h.part.ι).1 (b.perp a), fun k => σ.above_iff.2 fun B b f => by
    have := (Perp.map_iff h.part.ι).2 (k ⟨_, lo θ _ X.2⟩ (σ.below_lo ..)) (σ.loι θ X.obj)
    rw [← b.lift_ι f]; exact this ▸ comp_zero⟩
  below_mono := σ.below_mono
  below_shift_one := (Slicing.below_congr ((h.part.ι.commShiftIso (1 : ℤ)).app _)).trans σ.below_shift_one
  exists_cut θ X := let ⟨A, B, c⟩ := h.exists_cuts σ lo θ X; ⟨A, B, (isExt_map_iff h.part.ι).1 c.1, c.2, c.3⟩
  exists_below _ := σ.exists_below _
  exists_above _ := σ.exists_above _
  Z X := σ.Z X.obj
  additive := σ.additive.comp h.part.ι
  sector p q l n := σ.sector p q l (mt (IsZero.of_full_of_faithful_of_isZero h.part.ι _) n)

theorem mass_stability (X) : (h.stability σ lo).mass X = σ.mass X.obj := by
  simpa using ((h.stability σ lo).mass_map (τ := σ) (F := (·.obj)) (a := 0) (z := 1)
    (fun θ _ _ _ c => (add_zero θ).symm ▸ ⟨c.1.map h.part.ι, c.2, c.3⟩) (fun _ => (one_mul _).symm) X).symm

end IsTriClass

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {M : 𝔸.Mod R} {θ ε a b : ℝ}

theorem Mods.kills_image {y z : Form 𝒜} (ly : σ.above (θ - ε) ((tw y.g).obj (σ.hi θ (res y M))))
    (lz : σ.above (θ - ε) ((tw z.g).obj (σ.hi θ (res y M)))) (la : σ.above θ ((tw z.g).obj ((tw y.g).obj M))) (h₀ : 0 ≤ ε) (l : ε ≤ π)
    (hb : σ.below (θ + π - ε) M) (ha : σ.above (θ + ε) ((tw y.g).obj M)) (k : Kills (y * z) (𝟙 M.obj)) :
    ∃ I, IsExt I ((tw y.g).obj M) (σ.hi θ (res y M)) ∧ IsExt M I (σ.lo θ (res y M)) ∧ Kills y (𝟙 (σ.hi θ (res y M)).obj) ∧ Kills z (𝟙 I.obj) := by
  let f : M ⟶ (tw y.g).obj M := ObjectProperty.homMk (M.obj.times y.cen y.g)
  let g : (tw y.g).obj M ⟶ res y M := ObjectProperty.homMk (toCone _)
  obtain ⟨I, p, i, e, -, ti, _, tp⟩ := Slicing.exists_image (θ := θ) (f := f) (g := g) (FinPart.isTri_iff.2 (tri_cone _)) hb.mono ha.mono
  obtain ⟨j, tk⟩ := tp.inv
  have lo := (σ.below_lo θ (res y M)).shift (θ := θ + π) (-1)
  have bi : σ.below (θ + π - ε) I := tp.isExt.below₂ hb (σ.below_lo ..).mono
  replace e : p.hom ≫ i.hom = M.obj.times y.cen y.g := congrArg (·.hom) e
  rw [kills_mul, Category.id_comp, ← e] at k
  have kg : Kills y (toCone (M.obj.times y.cen y.g)) := by
    have : ((𝔸.twist R y.g).obj M.obj).times y.cen y.g = (𝔸.twist R y.g).map (M.obj.times y.cen y.g) :=
      (cancel_mono ((𝔸.twistAdd R y.g y.g _ rfl).hom.app _)).1 ((toTwist_twist ..).trans (twist_map_toTwist ..).symm)
    rw [Kills, comp_times, this, ← Functor.map_comp, (tri_cone _).zero, Functor.map_zero]
  exact ⟨I, ti.isExt, tp.isExt, kills_quot ti bi ly ((kg.right _).right _), kills_sub ti bi lz (kills_quot (V := (tw y.g).obj M) tk lo la k)⟩

namespace Cox
variable [NeZero r] [Module ℝ G] [Algebra ℚ R] {P : Type} {K : Cox 𝔸 P} {n₀ : ℕ} {reg : RegularFrom 𝔸 n₀} {g g' : G} {u Z : P → ℝ}

theorem twist_eq : (K.sheaves reg R).twist (K.ord g) (ob M) = ob ((tw g).obj M) := twist_isoClass.trans (by rw [deg_ord])

theorem cone_eq : (K.sheaves reg R).cone (K.ord g) (ob M) = ob (res (K.form g) ((tw (-g)).obj M)) := by
  change IsomorphismClass.cone _ _ = _
  rw [deg_ord, cone_isoClass, twist_isoClass]
  exact ob_eq_ob_iff_nonempty_iso.2 ⟨ObjectProperty.isoMk _ (coneTwist ..).symm⟩

variable (K reg σ Z) in
def TurnsOn (g : G) (ε : ℝ) : Prop := ∀ M, (K.sheaves reg R).LiesOn Z (ob M) → ∀ θ,
  (σ.below θ M → σ.below (θ + ε) ((tw g).obj M)) ∧ (σ.above θ M → σ.above (θ - ε) ((tw g).obj M))

omit [NeZero r] [Algebra ℚ R] in
theorem above_of_nef (m : IsMild σ) (n : -g ∈ K.nef) (a : σ.above θ M) : σ.above θ ((tw g).obj M) :=
  (lowers_of_raises (ε := 0) (fun _ _ b => (K.toAmple.below m n b).mono) a).mono

theorem turns_of_flat (m : IsMild σ) (f : (K.sheaves reg R).Flat Z (K.ord g)) : K.TurnsOn σ reg Z g 0 := fun M on θ => by
  obtain ⟨_, ⟨x, n, rfl⟩, e⟩ := f.2 1
  obtain ⟨_, ⟨y, n', rfl⟩, e'⟩ := f.2 (-1)
  replace e := (e _ on).trans (twist_eq (g := x))
  replace e' := e' _ ((Sheaves.thick_liesOn Z).twist (K.ord g) on)
  rw [one_smul, twist_eq] at e
  rw [neg_one_smul] at e'
  replace e' := (Sheaves.twist_add _ f.neg.1 f.1 _).trans e'
  rw [neg_add_cancel] at e'
  replace e' := ((Sheaves.twist_zero _ _).symm.trans e').trans (congrArg _ twist_eq)
  exact ⟨fun b => ((K.toAmple.below m n b).of_iso (ob_eq_ob_iff_nonempty_iso.1 e).some.symm).mono, fun a =>
    ((above_of_nef (K := K) (g := -y) m (by simpa) (a.of_iso (ob_eq_ob_iff_nonempty_iso.1 (e'.trans (twist_eq (g := y)))).some)).of_iso (twAdd _ rfl ≪≫ twZero _ (add_neg_cancel y))).mono⟩

theorem kills_sub (m : IsMild σ) (f : (K.sheaves reg R).Flat Z u) (p : 0 ≤ u) {X Y : 𝔸.Mod R} (t : IsExt X M Y) (on : (K.sheaves reg R).LiesOn Z (ob Y))
    (b : σ.below (θ + π) X) (a : σ.above θ Y) : K.Killed u (ob M) → K.Killed u (ob X) := by
  obtain ⟨g, p, rfl⟩ := K.of_eff ⟨f.div, p⟩
  obtain ⟨_, _, t⟩ := t
  simp only [K.killed_ord p]
  exact fun k => Mods.kills_sub t b ((turns_of_flat m f _ on _).2 a) k.tgt

variable (K) in
def IsLeg (u : P → ℝ) : Prop := -u ∈ K.nef.map K.ord ∧ -u ⊔ 0 ∈ K.nef.map K.ord ∧ u ∈ K.nef.map K.ord

theorem IsLeg.liesOn_lo (h : K.IsLeg u) (m : IsMild σ) (on : (K.sheaves reg R).LiesOn (u ⊔ 0) (ob M)) (θ) :
    (K.sheaves reg R).LiesOn (u ⊔ 0) (ob (σ.lo θ M)) := by
  obtain ⟨⟨g, n, e : K.ord g = _⟩, ⟨k, n', e' : K.ord k = _⟩, -⟩ := h
  have eq : u ⊔ 0 = K.ord (k - g) := by rw [map_sub, e, e', sup_sub, sup_comm]; simp
  have p : 0 ≤ K.ord (k - g) := eq ▸ le_sup_right
  obtain ⟨d, pd, small⟩ := K.toAmple.exists_small k
  have pk : 0 ≤ K.ord ((d : ℝ)⁻¹ • k) := by rw [map_smul, e']; exact smul_nonneg (by positivity) le_sup_right
  have av := (K.toAmple.avoids_cuts m (K := K.form ((d : ℝ)⁻¹ • k)) (K.nef.smul_mem (by positivity) n') small (σ.cuts θ M) (avoids_of_nil (K.noZero (g' := k - g) (by
    rw [← eq, map_smul, e']; ext p
    obtain l | l := le_total (u p) 0
    · simpa [l] using mul_nonpos_of_nonneg_of_nonpos (a := (d : ℝ)⁻¹) (by positivity) l
    · simp [l])) ((K.liesOn_ord p).1 (eq ▸ on)))).2
  refine on.imp fun j kj => ?_
  have pj : 0 ≤ K.ord ((j : ℝ) • (k - g)) := by rw [map_smul]; exact smul_nonneg j.cast_nonneg p
  rw [eq, ← map_smul] at kj ⊢
  refine (K.killed_ord pj).2 (Mods.kills_sub (a := θ) (σ.isTri θ M) (σ.below_lo ..) ?_ ((K.killed_ord pj).1 kj).tgt)
  refine (above_of_nef (K := K) (g := -((j : ℝ) • g)) m (by simpa using K.nef.smul_mem j.cast_nonneg n) ((σ.above_hi θ M).of_iso (av.pow (j * d)).iso)).of_iso (twAdd _ ?_)
  simp [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, pd.ne', sub_eq_add_neg]

variable (K reg R) in
theorem on (Z : P → ℝ) : IsTriClass fun M : 𝔸.Mod R => (K.sheaves reg R).LiesOn Z (ob M) where
  zero z := (Sheaves.thick_liesOn Z).zero (mass_isoClass.trans (FinPart.isNorm.zero z))
  shift n := .imp fun _ k => K.killed_ob_iff.2 <| (K.killed_ob_iff.1 k).imp fun _ h => ⟨h.1, h.2.1, kills_iso (FinPart.shiftIso ..).symm ((kills_shift n).2 h.2.2)⟩
  ext₂ t := (Sheaves.thick_liesOn Z).ext₂ (ext_ob_iff_isExt.2 t)

variable (lo : ∀ θ M, (K.sheaves reg R).LiesOn Z (ob M) → (K.sheaves reg R).LiesOn Z (ob (σ.lo θ M)))

abbrev stabilityOn : Stability (K.on R reg Z).part.FullSubcategory := (K.on R reg _).stability σ lo

theorem hasImage {X} (p : 0 ≤ K.ord g) (p' : 0 ≤ K.ord g') (t : K.TurnsOn σ reg Z g ε) (t' : K.TurnsOn σ reg Z g' ε)
    (n : K.TurnsOn σ reg Z (-g) ε) (h₀ : 0 ≤ ε) (l : ε ≤ π) (b : (stabilityOn lo).Between (θ + ε) (θ + π - 2 * ε) X)
    (k : K.Killed (K.ord g + K.ord g') (ob X.obj)) : HasImage (K.sheaves reg R) (stabilityOn lo) (ob ·.obj) θ (K.ord g) (K.ord g') X := by
  rw [← map_add, K.killed_ord (by simpa using add_nonneg p p'), K.form_add p p'] at k
  have i : (tw g).obj ((tw (-g)).obj X.obj) ≅ X.obj := twAdd _ rfl ≪≫ twZero _ (neg_add_cancel g)
  have Q := K.on R reg Z
  have a : (K.sheaves reg R).LiesOn Z (ob ((tw (-g)).obj X.obj)) := by rw [← twist_eq (K := K) (reg := reg)]; exact (Sheaves.thick_liesOn _).twist _ X.2
  have c : (K.sheaves reg R).LiesOn Z (ob (res (K.form g) ((tw (-g)).obj X.obj))) := Q.ext₃ (ext_res ..) a (Q.iso i.symm X.2)
  have hi := Q.ext₃ (σ.isExt θ _) (lo θ _ c) c
  have ab := Slicing.above.of_iso (σ := σ.toSlicing) b.1 i.symm
  obtain ⟨I, t₁, t₂, k₁, k₂⟩ := kills_image (θ := θ) (y := K.form g) (z := K.form g') ((t _ hi _).2 (σ.above_hi ..)) ((t' _ hi _).2 (σ.above_hi ..))
    ((t' _ (Q.iso i.symm X.2) _).2 ab).mono h₀ l ((n _ X.2 _).1 b.2).mono ab (kills_twist_obj.2 k)
  have ea := (twist_eq (K := K) (reg := reg) (g := -g) (M := X.obj)).symm
  have ec := (cone_eq (K := K) (reg := reg) (g := g) (M := X.obj)).symm
  rw [map_neg] at ea
  replace t₁ := t₁.iso₂ i
  generalize res (K.form g) ((tw (-g)).obj X.obj) = C at *
  have l := lo θ C c
  have F (A B C : (K.on R reg Z).part.FullSubcategory) : IsExt A.obj B.obj C.obj → IsExt A B C := (isExt_map_iff (K.on R reg Z).part.ι).1
  refine ⟨⟨I, Q.ext₂ t₂ a l⟩, ⟨σ.hi θ C, Q.ext₃ (σ.isExt θ C) l c⟩, ⟨σ.lo θ C, l⟩, ⟨(tw (-g)).obj X.obj, a⟩, ⟨C, c⟩, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  exacts [ea, ec, F _ _ _ t₁, F _ _ _ t₂, F _ _ _ (σ.isExt θ C), σ.below_lo θ C, σ.above_hi θ C, (K.killed_ord p).2 k₁, (K.killed_ord p').2 k₂]

variable (m : IsMild σ) {c : ℝ} (pos : 0 < c) (le : ∀ M, σ.mass M ≤ c * ‖M‖ ∧ ‖M‖ ≤ c * σ.mass M)

def angles : Angles (K.sheaves reg R) Z (stabilityOn lo) where
  q X := ob X.obj
  range {M} := ⟨fun h => ⟨⟨IsomorphismClass.out M, (congrArg _ (isoClass_out M)).mpr h⟩, isoClass_out M⟩, fun ⟨X, e⟩ => e ▸ X.2⟩
  ext_iff := ext_ob_iff_isExt.trans (isExt_map_iff (K.on R reg _).part.ι)
  c := c
  pos := pos
  mass_le X := by rw [IsTriClass.mass_stability]; exact mass_isoClass.trans_le (le _).2
  le_mass X := by rw [IsTriClass.mass_stability]; exact (le _).1.trans_eq (congrArg _ mass_isoClass.symm)
  turn {u X X'} f h θ := by
    obtain ⟨g, rfl⟩ := K.mem_div.1 f.div
    have i := (ob_eq_ob_iff_nonempty_iso.1 (h.trans twist_eq)).some.symm
    exact ⟨fun b => (((turns_of_flat m f _ X.2 _).1 b).of_iso i).mono, fun b => (((turns_of_flat m f _ X.2 _).2 b).of_iso i).mono⟩
  retract {D X C} d k h := by
    obtain ⟨g, p, rfl⟩ := K.of_eff d
    have k : Kills (K.form g) (𝟙 ((tw (-g)).obj X.obj).obj) := kills_twist_obj.2 ((K.killed_ord p).1 k)
    obtain ⟨v, hv⟩ := (tri_cone _).desc (𝟙 _) ((Category.comp_id _).trans (kills_id.1 k))
    let s : Retract ((tw g).obj ((tw (-g)).obj X.obj)) (res (K.form g) ((tw (-g)).obj X.obj)) :=
      ⟨ObjectProperty.homMk (toCone _), ObjectProperty.homMk v, ObjectProperty.hom_ext _ hv⟩
    let s := ((twAdd X.obj rfl ≪≫ twZero _ (neg_add_cancel g)).symm.retract.trans s).trans (ob_eq_ob_iff_nonempty_iso.1 (h.trans cone_eq)).some.symm.retract
    exact ⟨ObjectProperty.homMk s.i, ObjectProperty.homMk s.r, ObjectProperty.hom_ext _ s.retract⟩
  kills_lo {D X} f p k θ := kills_sub m f p (((stabilityOn lo).isExt θ X).map (K.on R reg _).part.ι) ((stabilityOn lo).hi θ X).2
    (((stabilityOn lo).below_lo θ X).mono (le_add_of_nonneg_right pi_pos.le)) ((stabilityOn lo).above_hi θ X) k

instance : (angles lo m pos le).HasImages where
  kills_sub {_ _ _ C _} f p t := kills_sub m f p (t.map (K.on R reg _).part.ι) C.2
  image f f' p p' b := by
    obtain ⟨g, rfl⟩ := K.mem_div.1 f.div
    obtain ⟨g', rfl⟩ := K.mem_div.1 f'.div
    exact hasImage lo p p' (turns_of_flat m f) (turns_of_flat m f') (turns_of_flat m (map_neg K.ord g ▸ f.neg)) le_rfl pi_pos.le b.mono

theorem hasAngles (lo : ∀ σ : Stability (𝔸.Mod R), IsMild σ → ∀ θ M, (K.sheaves reg R).LiesOn Z (ob M) → (K.sheaves reg R).LiesOn Z (ob (σ.lo θ M))) :
    (K.sheaves reg R).HasAngles Z := fun D D' d d' => by
  obtain ⟨g, p, rfl⟩ := K.of_eff d
  obtain ⟨g', p', rfl⟩ := K.of_eff d'
  obtain ⟨v, h⟩ := Grand.GradedComplexes.exists_standard r n₀
  choose w t using 𝔸.eventually_turns
  let s : Scale r := ⟨1 / 10, by simp, le_rfl, 0, v + w (-𝔸.h) + w g + w g' + w (-g) + w (g + g')⟩
  obtain ⟨σ, h⟩ := h s (by simp only [s]; omega) _ reg R
  have t (a) (l : w a ≤ v + w (-𝔸.h) + w g + w g' + w (-g) + w (g + g')) : σ.Turns σ.toSlicing (tw a).obj (1 / 10) := t a s l R σ h
  have := two_le_pi
  have m : IsMild σ := (t _ (by omega)).below.mono
  replace lo := lo σ m
  have on (a l) : K.TurnsOn σ reg Z a (1 / 10) := fun _ _ _ => ⟨((t a l).below ·), ((t a l).above ·)⟩
  refine ⟨_, _, _, _, _, _, _, inferInstance, _, angles lo m (one_pos.trans_le s.one_le_C) fun M => ⟨h.mass_le M, h.norm_le M⟩, fun {X} k θ => ?_,
    fun {X θ} b k => ⟨θ - 3 * π / 4, hasImage lo p p' (on _ (by omega)) (on _ (by omega)) (on _ (by omega)) (by simp) (by linarith) b.mono k⟩⟩
  have c := (stabilityOn lo).cuts θ X
  have q {M : 𝔸.Mod R} := K.killed_ord (M := M) (g := g + g') (by simpa using add_nonneg p p')
  rw [← map_add] at k ⊢
  exact (Kills.cuts (σ := σ) (y := K.form _) (t (g + g') (by omega)).above (by linarith) ⟨c.1.map (K.on R reg _).part.ι, c.2, c.3⟩ (q.1 k)).imp q.2 q.2

theorem IsLeg.hasAngles {u'} (h : K.IsLeg u) (h' : K.IsLeg u') (d : (u ⊔ 0) ⊓ (u' ⊔ 0) ∈ (K.sheaves reg R).Div) :
    (K.sheaves reg R).HasAngles ((u ⊔ 0) ⊓ (u' ⊔ 0)) := Cox.hasAngles fun _ m θ _ on =>
  have e {u} (h : K.IsLeg u) : (K.sheaves reg R).Eff (u ⊔ 0) :=
    ⟨by simpa [sup_add, sup_comm] using Sheaves.mem_div (T := K.sheaves reg R) (add_mem h.2.1 h.2.2), le_sup_right⟩
  (h.liesOn_lo m (on.mono fun _ _ => inf_le_left) θ).inf (h'.liesOn_lo m (on.mono fun _ _ => inf_le_right) θ) (e h) (e h') d

end Cox

end FormsAsCovers.Tests
