import Gln.GaussianModel.Varieties.Heart.Sheaf.Twist
import Gln.GaussianModel.Varieties.Heart.Toric.Angles
import Gln.GaussianModel.Varieties.Heart.StabilityCondition.LeadingTerms

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Limits RamanujanBound GaussianCohomology GaussianCohomology.Cut Jets Submodule GaussianVarieties.Heart.Graded
open RamanujanBound.Axes (space)
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra Qbar R] {n : ℕ} [NeZero n] {M M' : X.Rep R}

instance : KeepsFin (push X R n) := (fun P : Polar X S.width => (⟨fun h => KeepsFin.fin (F := P.axes.toSpace.push R) (KeepsFin.fin h)⟩ : KeepsFin (P.toLarge R ⋙ _))) _
instance : (push X R n).Additive := (show ∀ P : Polar X S.width, (P.toLarge R ⋙ P.axes.toSpace.push R).Additive from fun _ => inferInstance) (polar X n)

def piece (M : X.Rep R) (g : X.G) : Submodule R M := { M.deg g with smul_mem' c _ := M.act_mem c }

instance (g) [Module.Finite R (M.Part g)] : Module.Finite R (piece M g) :=
  .of_surjective (M := M.Part g) (⟨⟨fun x => ⟨x.1, x.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : _ →ₗ[R] _) fun x => ⟨⟨x.1, x.2⟩, rfl⟩

def byForm (M : X.Rep R) (a : X.A) : Module.End R M := ⟨⟨(a • ·), smul_add a⟩, fun c m => ((M.act c).map_smul a m).symm⟩

@[simp] theorem byForm_apply (a m) : byForm M a m = a • m := rfl

def linear (f : M ⟶ M') : M →ₗ[R] M' := ⟨f.hom.toAddHom, f.2⟩

theorem exact_of_good {σ : Type} [Fintype σ] [LinearOrder σ] (s : X.System σ) {g} (h : ∀ p ≤ Fintype.card σ, M.Good (g + s.deg - p • s.deg)) :
    rows _ (piece M (g + s.deg)) ⊓ (kos (byForm M <| s.val ·)).ker ≤ (rows _ (piece M g)).map (kos (byForm M <| s.val ·)) := fun c ⟨m, z⟩ => by
  have same c : kos (byForm M <| s.val ·) c = Koszul.d (fun i => (s.form i).val) c := funext (kos_apply _ c)
  rw [show c = ∑ p ∈ Finset.Iic (Fintype.card σ), fun T => if T.card = p then c T else 0 by ext T; simp [T.card_le_univ]]
  refine sum_mem fun p l => ?_
  obtain ⟨b, w⟩ := Variety.Mod.koszulExact_of_good (M := M.toMod) (s := s.form) (p := p) (g := g + s.deg - p • s.deg) s.irr_le
    (fun T k => by convert h (p - T.card) (by simp at l; omega) using 1; simp [sub_nsmul _ k]; abel) (fun T => if T.card = p then c T else 0)
    { mem T := by split; exacts [by simpa [*] using! m T trivial, zero_mem _], zero _ n := ite_eq_right n } <| funext fun T => by
      refine .trans (b := if T.card = p + 1 then kos (byForm M <| s.val ·) c T else 0) ?_ (by simp [show _ = _ from z])
      rw [kos_apply, Koszul.d_apply, Finset.ite_sum_zero]
      exact Finset.sum_congr rfl fun j k => by simp only [← Finset.card_erase_add_one k, add_left_inj]; split <;> simp
  refine ⟨(M.proj g <| b ·), fun _ _ => M.proj_mem .., funext fun T => .trans ?_ (M.proj_of_mem (g := g + s.deg) (by split; exacts [m T trivial, zero_mem _]))⟩
  simp [← congrFun w T, kos_apply, Koszul.d_apply, M.proj_smul (s.mem _)]

theorem res_act {a b p} (m : p ∈ Axes.spaceDeg S.width (b - a)) (x : M.Part (a • (polar X n).deg)) :
    Variety.Rep.Part.val ((((polar X n).axes.toSpace.res R).obj ((parts X R).obj M)).act a b p x) = (polar X n).axes.toSpace.ring p • x.val := by
  rw [show (((polar X n).axes.toSpace.res R).obj _).act a b p = _ from GrMod.restrict_act _ _ (polar X n).axes.toSpace.mem _ m]
  exact toGr_act (map_sub (polar X n).axes.toSpace.deg b a ▸ (polar X n).axes.toSpace.mem _ _ m) x

variable (X n) in
structure Tilt where
  N : Idx
  tw : N → X.G
  ht : N → ℕ
  ξ : Fin (S.width + 1) → Matrix N N X.A
  comm (j l) : Commute (ξ j) (ξ l)
  mem (j a b) : ξ j a b ∈ X.deg ((polar X n).deg + tw b - tw a)
  diag (j) {a b} : ht b ≤ ht a → ξ j a b = if a = b then (polar X n).val j else 0

namespace Tilt
variable (T : Tilt X n)

def axial (M : X.Rep R) : Axial (Fin (S.width + 1)) R (T.N → M) where
  deg a := .pi .univ fun i => piece M (a • (polar X n).deg + T.tw i)
  axis j := .pi fun b => ∑ a, byForm M (T.ξ j a b) ∘ₗ .proj a
  axis_mem j g v m b _ := by
    rw [LinearMap.pi_apply, LinearMap.sum_apply]; exact sum_mem fun a _ => M.smul_mem' (T.mem j a b) (m a trivial) (by module)
  comm j l := LinearMap.ext fun v => funext fun b => by
    simp only [Module.End.mul_apply, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, byForm_apply, Finset.smul_sum, smul_smul]
    refine Finset.sum_comm.trans (.trans (Finset.sum_congr rfl fun a _ => ?_) Finset.sum_comm)
    simpa only [Matrix.mul_apply, Finset.sum_smul, mul_comm] using congr($(T.comm l j) a b • v a)

theorem axis_apply (j v b) : (T.axial M).axis j v b = ∑ a, T.ξ j a b • v a := by simp [axial]

variable (R) in
abbrev graded : X.Rep R ⥤ Graded R S.width where
  obj M := ⟨T.axial M⟩
  map f := homMk ((linear f).compLeft _) (fun m i t => f.mod.map_mem (m i t)) fun _ _ => funext fun _ => by simp [axis_apply, linear]

instance : (T.graded R).Additive where

theorem regular [Module.Projective R M] [∀ g, Module.Finite R (M.Part g)] {b : ℤ} (h : ∀ a ≥ b - S.width, ∀ i, M.Good (a • (polar X n).deg + T.tw i)) :
    ((T.graded R).obj M).Regular b := ⟨.of_equiv' DFinsupp.linearEquivFunOnFintype, fun _ => finite_rows _, fun a l => by
  have tri : Tri T.ht (LinearMap.proj · |>.compLeft _) (LinearMap.proj · |>.compLeft _) (kos (T.axial M).axis) (kos (byForm M <| (polar X n).val ·)) := fun w i z =>
    funext fun U => (congrFun (kos_apply ..) i).trans <| (Finset.sum_apply ..).trans <| .symm <| (kos_apply ..).trans <| Finset.sum_congr rfl fun j _ => congrArg (_ • ·) <| by
      rw [axis_apply, Fintype.sum_eq_single (f := fun a => T.ξ j a i • w (U.erase j) a) i fun a n => (lt_or_ge (T.ht a) (T.ht i)).elim (fun l => smul_eq_zero_of_right _ (congrFun (z a l) _)) fun l => by simp [T.diag j l, n]]
      simp [T.diag j le_rfl]
  refine (((leads_pi T.ht _).rows _).ker tri).le (((fills_pi T.ht _).rows _).map tri)
    (map_le_iff_le_comap.2 fun _ m => ⟨kos_rows (fun j _ => (T.axial M).axis_mem j) m, kos_kos (T.axial M).comm _⟩) (fun i => ?_) fun _ h => funext₂ fun U i => congrFun (h i) U
  simp only [show (a + 1) • (polar X n).deg + T.tw i = a • (polar X n).deg + T.tw i + (polar X n).deg by module]
  refine exact_of_good (polar X n).toSystem fun p k => ?_
  convert h (a + 1 - p) (by simp at k; omega) i using 1; module⟩

variable (R) in
abbrev strict := T.graded R ⋙ toGr R _

variable (R) in
structure Step (s : Finset T.N) where
  upper : ∀ a ∈ s, ∀ b ∉ s, T.ht b ≤ T.ht a
  deg (M : X.Rep R) : ℤ → Submodule R (T.N → M)
  mem {M : X.Rep R} {a v} : v ∈ deg M a ↔ v ∈ (T.axial M).deg a ∧ ∀ i ∉ s, v i = 0

namespace Step
variable {T} {s : Finset T.N} {i : T.N} (B : T.Step R s)

abbrev graded : X.Rep R ⥤ Graded R S.width where
  obj M := ⟨⟨B.deg M, (T.axial M).axis, fun j _ v m => B.mem.2 ⟨(T.axial M).axis_mem j (B.mem.1 m).1, fun b n => (T.axis_apply ..).trans (Finset.sum_eq_zero fun a _ => by
    by_cases k : a ∈ s; simp [T.diag j (B.upper a k b n), ne_of_mem_of_not_mem k n]; simp [(B.mem.1 m).2 a k])⟩, (T.axial M).comm⟩⟩
  map f := homMk ((linear f).compLeft _) (fun m => B.mem.2 ⟨lin_mem ((T.graded R).map f) (B.mem.1 m).1, fun i n => by simp [(B.mem.1 m).2 i n]⟩) (lin_axis ((T.graded R).map f))

def strict := B.graded ⋙ Graded.toGr R _

instance : B.strict.Additive where

theorem poly_apply (B : T.Step R (insert i s)) (min : ∀ j ∈ s, T.ht i ≤ T.ht j) (p) (v : T.N → M) (z : ∀ j ∉ insert i s, v j = 0) :
    ∀ j ∉ s, (B.graded.obj M).poly p v j = (polar X n).axes.toSpace.ring p • v j := by
  induction p using MvPolynomial.induction_on with
  | C => simp [Int.cast_smul_eq_zsmul]
  | add _ _ p q => exact fun j n => by rw [map_add, map_add, add_smul, ← p j n, ← q j n]; rfl
  | mul_X p l ih =>
    intro j n
    rw [mul_comm, map_mul, map_mul, poly_X, mul_smul, ← ih j n]
    refine (T.axis_apply ..).trans ((Fintype.sum_eq_single j fun a k => ?_).trans (by simp [T.diag l le_rfl]))
    by_cases m : a ∈ insert i s
    · simp [T.diag l (show T.ht j ≤ T.ht a by have := B.upper; grind), k]
    · simp [ih a (by grind), z a m]

def last (B : T.Step R (insert i s)) (min : ∀ j ∈ s, T.ht i ≤ T.ht j) (out : i ∉ s) : B.strict ⟶ twistF R (T.tw i) ⋙ parts X R ⋙ (polar X n).axes.toSpace.res R :=
  ⟨fun M => GrMod.homMk (fun _ => ModuleCat.ofHom ⟨⟨fun v => ⟨v.1 i, (B.mem.1 v.2).1 i trivial⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩) fun _ _ p m =>
    ModuleCat.hom_ext <| LinearMap.ext fun v => Variety.Rep.Part.ext <| (congrFun (gr_act _ m v) i).trans <|
      (B.poly_apply min p _ (B.mem.1 v.2).2 i out).trans (res_act (M := M.twist _) (n := n) m ⟨_, _⟩).symm, fun _ _ _ => rfl⟩

end Step

theorem isExt_of_parts {A B C : X.Rep R ⥤ GrMod (Axes.spaceDeg S.width) (ModuleCat.{0} R)} [A.Additive] [B.Additive] [C.Additive] (f : A ⟶ B) (g : B ⟶ C)
    (h : ∀ M a, Function.Exact ((f.app M).app a) ((g.app M).app a) ∧ Function.Injective ((f.app M).app a) ∧ Function.Surjective ((g.app M).app a)) (K) :
    IsExt (((space _).Q R).obj ((A.mapHomologicalComplex _).obj K)) (((space _).Q R).obj ((B.mapHomologicalComplex _).obj K)) (((space _).Q R).obj ((C.mapHomologicalComplex _).obj K)) :=
  ((space S.width).isTri_Q (R := R) (S := .mk ((f.mapHomologicalComplex _).app K) ((g.mapHomologicalComplex _).app K)
    (HomologicalComplex.hom_ext _ _ fun _ => GrMod.hom_ext fun a => ModuleCat.hom_ext (LinearMap.ext (h _ a).1.apply_apply_eq_zero)))
    (HomologicalComplex.shortExact_of_degreewise_shortExact _ fun _ => (GrMod.shortExact_iff _).2 fun a => ModuleCat.shortComplex_shortExact _ (h _ a).1 (h _ a).2.1 (h _ a).2.2)).isExt

theorem induction (E : Cx X R) {C : Finset T.N → (space S.width).Large R → Prop} (zero : ∀ A, IsZero A → C ∅ A)
    (ext : ∀ i s A B, i ∉ s → IsExt A B ((push X R n).obj ((Cx.twist X R (T.tw i)).obj E)) → C s A → C (insert i s) B) :
    C .univ (((space _).Q R).obj (((T.strict R).mapHomologicalComplex _).obj E.cx)) := by
  suffices all : ∀ (s) (B : T.Step R s), C s (((space _).Q R).obj ((B.strict.mapHomologicalComplex _).obj E.cx)) from all .univ ⟨by simp, (T.axial · |>.deg), by simp⟩
  intro s
  induction s using Finset.induction_on_min_value T.ht with
  | empty =>
    exact fun B => zero _ (Functor.map_isZero _ ((IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun _ => GrMod.hom_ext fun _ =>
      ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (funext fun i => (B.mem.1 v.2).2 i (by simp))))))
  | insert i s out min ih =>
    intro B
    let A : T.Step R s := ⟨fun a m b n => (eq_or_ne b i).elim (· ▸ min a m) fun k => B.upper a (by simp [m]) b (by simp [k, n]), (B.deg · · ⊓ (LinearMap.proj i).ker),
      by simp only [mem_inf, B.mem, LinearMap.mem_ker, LinearMap.proj_apply]; grind⟩
    let f : A.graded ⟶ B.graded := ⟨fun _ => homMk .id And.left fun _ _ => rfl, fun _ _ _ => rfl⟩
    refine ext i s _ _ out ((isExt_of_parts (A := A.strict) (B := B.strict) (Functor.whiskerRight f _) (B.last min out) (fun M a =>
      ⟨fun v => ⟨fun z => ⟨⟨v.1, v.2, congr($z.1)⟩, rfl⟩, fun ⟨u, k⟩ => k ▸ Variety.Rep.Part.ext u.2.2⟩, fun _ _ k => Subtype.ext congr($k.1), fun x =>
        ⟨⟨Pi.single i x.1, B.mem.2 ⟨fun j _ => ?_, by simp +contextual⟩⟩, Variety.Rep.Part.ext (Pi.single_eq_same (M := fun _ => M) ..)⟩⟩) E.cx).of_iso (.refl _) (.refl _)
      (((polar X n).axes.toSpace.model R).on (((polar X n).toLarge R).mapIso ((Cx.twistQ X R (T.tw i)).app E.cx) ≪≫ ((polar X n).toLargeQ R).app _)).symm) (ih A)
    rw [Pi.single_apply]; split_ifs with k; exacts [k ▸ x.2, zero_mem _]

variable (R)

def large : Cx X R ⥤ (space S.width).Large R := Derived.descend ((T.strict R).mapHomotopyCategory _ ⋙ (space _).LargeLocalisation R) fun K h =>
  T.induction ((Cx.Q X R).obj K) (C := fun _ => IsZero) (fun _ => id) fun _ _ _ _ _ ⟨_, _, _, t⟩ z => Pretriangulated.Triangle.isZero₂_of_isZero₁₃ _ t z
    ((push X R n).map_isZero ((Cx.twist X R _).map_isZero (Derived.isZero_Q_iff.2 h)))

instance : (T.large R).CommShift ℤ := by unfold large; infer_instance
instance : (T.large R).IsTriangulated := inferInstanceAs (Derived.descend ((T.strict R).mapHomotopyCategory _ ⋙ (space _).LargeLocalisation R) _).IsTriangulated

instance : KeepsFin (T.large R) := ⟨fun {E} h => T.induction E (C := fun _ => isFin _) (fun _ => (isFin _).prop_of_isZero) fun _ _ _ _ _ t k => t.fin₂ k (KeepsFin.fin (KeepsFin.fin h))⟩

theorem large_map {K L} (f : K ⟶ L) : (T.large R).map ((Cx.Q X R).map f) = ((space _).Q R).map (((T.strict R).mapHomologicalComplex _).map f) := Derived.descend_Qh ..

def largeOf : Cx.of X R ⋙ T.large R ≅ T.graded R ⋙ Graded.large R _ :=
  have e : Cx.Q X R ⋙ T.large R ≅ (T.strict R).mapHomologicalComplex _ ⋙ (space _).Q R :=
    NatIso.ofComponents (fun _ => .refl _) fun _ => (Category.comp_id _).trans ((T.large_map R _).trans (Category.id_comp _).symm)
  Functor.isoWhiskerLeft (HomologicalComplex.single _ _ 0) e ≪≫ Functor.isoWhiskerRight (HomologicalComplex.singleMapHomologicalComplex (T.strict R) _ 0) ((space _).Q R)

end Tilt
end GaussianVarieties.Heart
