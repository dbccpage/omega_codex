import Gln.GaussianModel.QuaternionForms.Cone.StandardRepresentation.RelativePosition
import Gln.GaussianModel.QuaternionForms.Cone.Covers
import Gln.GaussianModel.QuaternionForms.Specialisation.Main

noncomputable section
namespace QuaternionForms.Half
open GaussianFoundations.Laurent.Label (mapOn imageOn exists_preimageOn)
open GaussianFoundations.Laurent Set Function Filter MeasureTheory
variable {A D E E' F F' R : Type} [VField A] [VComplete A] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling A D}
  [VField E] [VField E'] [VField F] [VField F'] [VComplete E] [VComplete E'] [VComplete F] [VComplete F'] [NRing R] {r r' : ℝ} {j : E →ₒ E'} {s t : S3}
set_option linter.unusedSectionVars false

scoped instance : HasConst (𝒪 E) := ⟨_, _, _, VField.serves E⟩

theorem frames_apart {X Y : Type} [MulAction 𝔖 X] [MulAction 𝔖 Y] (f : Frame →[𝔖] X) (g : Frame →[𝔖] Y) {a b : Frame} (p : a ⫫ b) : f a ⫫ g b :=
  ((p.of fun k e => by rw [← map_smul, e]).symm.of fun k e => by rw [← map_smul, e]).symm

section
variable {L L' : Type} [OpField L] [OpField L'] {u w : Frame →[𝔖] Label L S3}

def turn (u : Frame →[𝔖] Label L S3) (t : S3) : Frame →[𝔖] Label L S3 := mapOn u (· * t)

@[simp] theorem turn_turn : turn (turn u s) t = turn u (s * t) := DFunLike.ext _ _ fun _ => by simp [turn, mul_assoc]
@[simp] theorem turn_one : turn u 1 = u := DFunLike.ext _ _ fun _ => by simp [turn]
@[simp] theorem image_turn (φ : L →ₒ L') : imageOn (turn u t) φ = turn (imageOn u φ) t := DFunLike.ext _ _ fun _ => by simp [turn]
@[simp] theorem image_ratio (φ : L →ₒ L') : (Link.ratio u w).image φ = .ratio (imageOn u φ) (imageOn w φ) := Link.ext (by simp +contextual)

theorem ratio_turn : Link.ratio (turn u s) (turn w t) = .ratio u w ↔ s = t := by
  have key {a b : Frame} (p : a ⫫ b) : Link.ratio (turn u s) (turn w t) a b = Link.ratio u w a b ↔ s = t := by
    have c := (frames_apart u w p).labels
    obtain ⟨P, x, y⟩ : ∃ P : Label L (S3 × S3), P.map Prod.fst = u a ∧ P.map Prod.snd = w b := ⟨_, c.pair_fst, c.pair_snd⟩
    simp [p, turn, ← x, ← y, Label.map_eq_map, mul_assoc]
    simp [← mul_assoc, mul_inv_eq_one]
  exact ⟨fun e => let ⟨g, p⟩ := exists_apart_copy (default : Frame) (default : Frame); (key p).1 (by rw [e]), fun e => Link.ext fun _ _ p => (key p).2 e⟩

end

structure Lattices (A E : Type) [VField A] [VField E] where
  const : Const A →ᵣ 𝒪 E
  act : Frame →[𝔖] Act (𝒪 A) (𝒪 E)
  isLattice (a) : IsLattice const (act a)

namespace Lattices
variable (W : Ref S) (M N P : Lattices A E) {a b : Frame}

def map (h : Scales r j) : Lattices A E' := ⟨_, ⟨fun a => h.int.toAct.comp (M.act a), by simp⟩, fun a => (M.isLattice a).map h⟩

open Classical in
def link : Link E S3 := .of (fun a b => if h : ∃ l, W.Joins (M.act a) (N.act b) l then h.choose else 1) fun g a b _ => by
  split_ifs with h k k
  exacts [(h.choose_spec.smul g).unique (by simpa using k.choose_spec), (k ⟨_, by simpa using h.choose_spec.smul g⟩).elim,
    (h ⟨_, by simpa using k.choose_spec.smul g⁻¹⟩).elim, by simp]

variable {W M N P}

theorem link_eq (p : a ⫫ b) {l} (h : W.Joins (M.act a) (N.act b) l) : link W M N a b = l := by
  rw [link, Link.of_apply p, dite_eq_left ⟨l, h⟩]; exact (Exists.choose_spec ⟨l, h⟩).unique h

theorem joins (e : N.const = M.const) (p : a ⫫ b) : W.Joins (M.act a) (N.act b) (link W M N a b) ∧ (link W M N a b)⁻¹ = link W N M b a := by
  obtain ⟨l, h, i, -⟩ := W.exists_joins (ρ := ![M.act a, N.act b]) (Fin.forall_fin_two.2 ⟨M.isLattice a, e ▸ N.isLattice b⟩)
    (by simp [Pairwise, frames_apart, p, p.symm])
  rw [link_eq p (h 0 1), link_eq p.symm (h 1 0)]; exact ⟨h 0 1, i 0 1⟩

variable (W) in
theorem comp (e : N.const = M.const) (f : P.const = M.const) : Link.Comp (link W M N) (link W N P) (link W M P) := fun a b c p q r => by
  obtain ⟨l, h, -, m⟩ := W.exists_joins (e := M.const) (ρ := ![M.act a, N.act b, P.act c])
    (fun | 0 => M.isLattice a | 1 => e ▸ N.isLattice b | 2 => f ▸ P.isLattice c) (by simp [Pairwise, Fin.forall_fin_succ, frames_apart, p, q, r, p.symm, q.symm, r.symm])
  rw [link_eq p (h 0 1), link_eq q (h 0 2), link_eq r (h 1 2)]; exact m ..

theorem link_map (e : N.const = M.const) (h : Scales r j) : link W (M.map h) (N.map h) = (link W M N).image j := Link.ext fun a b p =>
  link_eq p ((joins e p).1.map (M.isLattice a) (e ▸ N.isLattice b) h)

variable (W M) in
def cover : Cover E S3 := ⟨link W M M, comp W rfl rfl⟩

variable (W) in
theorem isIso (e : N.const = M.const) : (cover W M).IsIso (cover W N) (link W M N) := ⟨comp W rfl e, comp W e e⟩

end Lattices

abbrev Framed (A E : Type) [VField A] [VField E] := Lattices A E × (Frame →[𝔖] Label E S3)

def Framed.map (X : Framed A E) (h : Scales r j) : Framed A E' := (X.1.map h, imageOn X.2 j)

structure Ref.Differ (W : Ref S) (X Y : Framed A E) (t : S3) : Prop where
  const : Y.1.const = X.1.const
  eq : Lattices.link W X.1 Y.1 = .ratio (turn X.2 t) Y.2

theorem _root_.GaussianFoundations.Laurent.Cover.IsIso.exists_turn {L : Type} [OpField L] {X Y : Cover L S3} {m u w} (i : X.IsIso Y m) (h : X.Solves u) (k : Y.Solves w) :
    ∃ t, m = .ratio (turn u t) w :=
  let ⟨_, s, e⟩ := i.exists_solution k; (h.exists_translate s).imp fun _ f => e.trans (congrArg (Link.ratio · w) (DFunLike.ext _ _ f))

theorem ext_int {φ ψ : F →ₒ E} (h : ∀ a : 𝒪 F, φ a = ψ a) : φ = ψ := by
  have : Special.ofHom φ = .ofHom ψ := Special.ext_entire fun a m => by simpa using h (Entire.toInt F (.mk a m))
  exact OpHom.ext fun a => by simpa using congrArg (· a) this

namespace Ref.Differ
variable {W : Ref S} {X Y Z : Framed A E}

theorem trans (h : W.Differ X Y s) (k : W.Differ Y Z t) : W.Differ X Z (s * t) :=
  ⟨k.const.trans h.const, (Lattices.comp W h.const (k.const.trans h.const)).unique (by
    rw [h.eq, k.eq, ← ratio_turn.2 (Eq.refl t), turn_turn]; exact Cover.comp_ratio ..)⟩

theorem unique (h : W.Differ X Y s) (k : W.Differ X Y t) : s = t :=
  inv_mul_eq_one.1 ((ratio_turn (u := turn X.2 s) (w := Y.2)).1 (by simpa using k.eq.symm.trans h.eq))

theorem map (h : W.Differ X Y t) (p : Scales r j) : W.Differ (X.map p) (Y.map p) t :=
  ⟨congrArg p.int.comp h.const, (Lattices.link_map h.const p).trans (by simp [h.eq, Framed.map])⟩

theorem exists_differ (h : W.Differ X X 1) (k : W.Differ Y Y 1) (e : Y.1.const = X.1.const) : ∃ t, W.Differ X Y t :=
  ((Lattices.isIso W e).exists_turn (Cover.solves_iff.2 (h.eq.trans (by rw [turn_one]))) (Cover.solves_iff.2 (k.eq.trans (by rw [turn_one])))).imp fun _ => mk e

theorem isConj [HasConst R] {X : Framed A F} {Y : Framed A F'} {σ : F →ₒ F} {τ : F' →ₒ F'} {a : Scales r σ} {b : Scales r' τ}
    (h : W.Differ X X 1) (k : W.Differ Y Y 1) (hs : W.Differ X (X.map a) s) (ht : W.Differ Y (Y.map b) t) (x : 𝒪 F →ᵣ R) (y : 𝒪 F' →ᵣ R) (φ : R →ᵣ R) {p : Pt R}
    (const : ∀ q, y (Y.1.const q) = x (X.1.const q)) (ex : ∀ q, φ (x q) = x (a.int q)) (ey : ∀ q, φ (y q) = y (b.int q)) (fix : p.comap φ = p)
    (gx : Good (.id F) (p.comap x)) (gy : Good (.id F') (p.comap y)) : IsConj s t := by
  have lift {E F : Type} [VField E] [VField F] {z : R →ᵣ 𝒪 E} (e : z.pt = p) {x : 𝒪 F →ᵣ R} (g : Good (.id F) (p.comap x)) :
      ∃ (r : ℝ) (j : F →ₒ E), Scales r j ∧ ∀ q : 𝒪 F, j q = z (x q) := by
    rw [Good, ← e, Point.depthAt_comap, Point.depthAt_pt] at g
    obtain ⟨j, e, k⟩ := (z.comp x).exists_opHom g.2
    have l := ENNReal.toReal_pos g.1 g.2
    exact ⟨_, j, ⟨l, fun a => (k _ l (ENNReal.ofReal_toReal g.2).symm a).1⟩, e⟩
  obtain ⟨E, _, _, z, e⟩ : ∃ (E : Type) (_ : VField E) (_ : VComplete E) (z : R →ᵣ 𝒪 E), z.pt = p :=
    ⟨_, _, inferInstance, (Completed.of _).int.comp p.hom, by simp⟩
  obtain ⟨_, _, _, serves⟩ := HasConst.out (R := R)
  obtain ⟨L, _, w, -, -, least⟩ := ConstSubfield.exists_least serves z fun ε l => by
    obtain ⟨r, j, s, e⟩ := lift e gx
    have := s.pos
    obtain ⟨a, w⟩ := exists_within (E := F) (s := ε / 3 / r) (s' := ε / 2 / r) (by gcongr; norm_num)
    lift a to 𝒪 F using le_v_of_le (r := 0) w.le (by positivity)
    exact ⟨x a, ε / 3, ε / 2, by linarith, by linarith, e a ▸ s.within_iff.2 w⟩
  obtain ⟨i, rfl⟩ := least E z rfl
  obtain ⟨i', f⟩ := least E ((i.int.comp w).comp φ) (show (i.int.comp w).pt.comap φ = _ by rwa [e])
  replace f (q) : i' (w q) = i (w (φ q)) := congr(𝒪.val ($f q))
  have same : ((Completed.of L).int.comp w).pt = p := by simpa using e
  obtain ⟨_, jx, sx, qx⟩ := lift same gx
  obtain ⟨_, jy, sy, qy⟩ := lift same gy
  obtain ⟨g, d⟩ := (h.map sx).exists_differ (k.map sy) (by ext q; simp [Framed.map, Lattices.map, qx, qy, const])
  have swap {F : Type} [VField F] [VComplete F] (X : Framed A F) {r r'} {σ : F →ₒ F} {j : F →ₒ Completed L} (a : Scales r σ) (s : Scales r' j)
      (e : ∀ q : 𝒪 F, Completed.lift i' (j q) = Completed.lift i (j (a.int q))) :
      (X.map s).map (Completed.lift i').scales = ((X.map a).map s).map (Completed.lift i).scales := by
    have {r r'} {j j' : F →ₒ E} (s : Scales r j) (s' : Scales r' j') (e : j = j') : X.map s = X.map s' := by subst e; rfl
    exact this ((Completed.lift i').scales.comp s) ((Completed.lift i).scales.comp (s.comp a)) (ext_int e)
  have d' := d.map (Completed.lift i').scales
  rw [swap X a sx fun q => by rw [qx, qx]; simp [f, ex], swap Y b sy fun q => by rw [qy, qy]; simp [f, ey]] at d'
  exact .symm (isConj_iff.2 ⟨g, mul_inv_eq_of_eq_mul (((d.map (Completed.lift i).scales).trans ((ht.map sy).map _)).unique (((hs.map sx).map _).trans d'))⟩)

theorem of_eq (h : W.Differ X X 1) (e : Y.1 = X.1) (f : Y.2 = turn X.2 t) : W.Differ X Y t := ⟨by rw [e], by rw [e, f, h.eq, turn_one, ratio_turn.2 rfl]⟩

end Ref.Differ

variable (A) in
def Framed.point : Framed A A := (⟨_, ⟨fun _ => (NHom.id _).toAct, by simp⟩, fun _ => .id A⟩, ⟨1, by simp⟩)

theorem Ref.differ_point (W : Ref S) (σ : D) (h : Scales r (S σ)) : W.Differ (.point A) (.map (.point A) h) (W.Y.rot σ)⁻¹ := by
  have e : (Framed.map (.point A) h).1.const = 𝒪.ofConst A := by ext q; exact S.const σ q.mem
  refine ⟨e, Link.ext fun a b p => ?_⟩
  rw [← (Lattices.joins (M := (Framed.map (.point A) h).1) (N := (Framed.point A).1) e.symm p.symm).2,
    Lattices.link_eq p.symm (.mk (τ := (NHom.id _).toAct) (x := S.move σ (.id A)) (y := .id A) (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)),
    Label.map_congr _ (m' := measurable_const) (((IsLattice.id A).ae_good (x := .id A) (.of_forall fun _ => rfl)).mono fun _ g => W.rel_move g σ)]
  rw [Link.ratio_apply p]
  change _ = (1 : Label A S3).map (· * (W.Y.rot σ)⁻¹) * ((1 : Label A S3).image (S σ))⁻¹
  rw [Label.image_one, Label.one_eq_map (label (NHom.id (𝒪 A)).toAct)]; simp

end QuaternionForms.Half
