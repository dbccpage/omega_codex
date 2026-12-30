import Gln.GaussianModel.Ramanujan.Pairing.SectionsOnSubscheme
import Gln.GaussianModel.Ramanujan.Variety.Points.LocalExactness
import Gln.GaussianModel.Ramanujan.Module.ProjectiveSpace

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Function Pairing Variety

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {k : Type} [CommRing k] {X : Variety k} [Algebra X.A B] {M N : GrMod 𝒜 (ModuleCat.{0} R)} {J : Ideal X.A} {g : G}

theorem Base.exists_pow (β : 𝔸.Base X) (P : G → B → Prop) (zero : ∀ g, P g 0) (add : ∀ g a b, P g a → P g b → P g (a + b))
    (mul : ∀ h, ∀ y ∈ 𝒜 h, ∀ g b, P g b → P (h + g) (y * b))
    (forms : ∀ y : X.Point, ∃ s : X.Form, s.val ∉ y.ideal ∧ P (β.deg s.deg) (algebraMap _ _ s.val)) : ∃ n : ℕ, ∀ i, P (n • 𝔸.h) (𝔸.x i ^ n) := by
  let I : Ideal B :=
    { carrier := {b | ∀ g, P g (GradedRing.proj 𝒜 g b)}
      zero_mem' := by simpa
      add_mem' a b g := by rw [map_add]; exact add _ _ _ (a g) (b g)
      smul_mem' y b h g := by
        induction y using DirectSum.Decomposition.inductionOn 𝒜 with
        | zero => simpa using zero g
        | add _ _ a b => rw [add_smul, map_add]; exact add _ _ _ a b
        | @homogeneous d y =>
          obtain ⟨g, rfl⟩ := add_left_surjective d g
          rw [GradedRing.proj_apply, smul_eq_mul, DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 y.2]
          exact mul d y y.2 _ _ (h g) }
  obtain ⟨m, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (J := X.core (I.comap (algebraMap X.A B))) (zeros_eq_empty_iff.1 <|
    Set.eq_empty_of_forall_notMem fun y l => let ⟨s, n, p⟩ := forms y; n <| l <| (mem_core s.mem).2 fun g => by
      obtain rfl | e := eq_or_ne (β.deg s.deg) g
      · rwa [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 (β.mem s.mem)]
      · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 (β.mem s.mem) e]; exact zero g) X.irr_fg
  have key i : ∀ᶠ n : ℕ in Filter.atTop, 𝔸.x i ^ n ∈ I := by
    obtain ⟨n, h⟩ := β.irr i
    have mem m : (𝔸.x i ^ n) ^ m ∈ X.irr ^ m • (⊤ : Submodule X.A B) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_succ, mul_smul]
        exact Submodule.smul_induction_on (p := fun b => b * _ ∈ _) ih (fun a ha b _ => smul_mul_assoc a b _ ▸
          Submodule.smul_mem_smul ha (Submodule.smul_top_le_comap_smul_top _ (LinearMap.mulLeft X.A b) h)) fun _ _ a b => by rw [add_mul]; exact add_mem a b
    refine Filter.eventually_atTop.2 ⟨n * m, fun _ l => pow_sub_mul_pow (𝔸.x i) l ▸ I.mul_mem_left _ ?_⟩
    rw [pow_mul]
    exact Submodule.smul_induction_on (p := (· ∈ I)) (mem m)
      (fun a h b _ => by rw [Algebra.smul_def, Algebra.commutes]; exact I.mul_mem_left _ (core_le (le h))) fun _ _ => add_mem
  refine (Filter.eventually_all.2 key).exists.imp fun n h i => ?_
  simpa [DirectSum.decompose_of_mem_same 𝒜 (SetLike.pow_mem_graded n (𝔸.mem i))] using h i (n • 𝔸.h)

variable (𝔸 M) in
theorem res_act {a b : ℤ} {x} (hx : x ∈ spaceDeg r (b - a)) : ((𝔸.toSpace.res R).obj M).act a b x = M.act _ _ (𝔸.toSpace.ring x) :=
  M.restrict_act _ _ 𝔸.toSpace.mem hx

variable (𝔸) in
def homOver (f : ∀ a, M.obj a ⟶ N.obj a) (h : ∀ a b, ∀ x ∈ 𝒜 (b - a), (∀ y, y * x = x * y) → M.act a b x ≫ f b = f a ≫ N.act a b x) :
    (𝔸.toSpace.res R).obj M ⟶ (𝔸.toSpace.res R).obj N :=
  GrMod.homMk (fun n => f (𝔸.toSpace.deg n)) fun a b x hx => (𝔸.res_act M hx =≫ _).trans <|
    (h _ _ (𝔸.toSpace.ring x) (map_sub 𝔸.toSpace.deg b a ▸ 𝔸.toSpace.mem _ x hx) (Subring.mem_center_iff.1 (Subtype.prop _))).trans
      (f _ ≫= 𝔸.res_act N hx).symm

variable (𝔸 M) in
abbrev Fracs := ∀ i, Tot (((𝔸.form i).away R).obj M)

namespace Fracs

variable (𝔸 M) in
def of : Tot M →ₗ[R] 𝔸.Fracs M := .pi fun i => Tot.map ((𝔸.form i).toAway M)

variable (𝔸) in
def map (f : M ⟶ N) : 𝔸.Fracs M →ₗ[R] 𝔸.Fracs N := .piMap fun i => Tot.map (((𝔸.form i).away R).map f)

@[simp] theorem of_smul (b : B) (t) : of 𝔸 M (b • t) = b • of 𝔸 M t := funext fun _ => Tot.map_smul ..
@[simp] theorem map_smul (f : M ⟶ N) (b : B) (u) : map 𝔸 f (b • u) = b • map 𝔸 f u := funext fun _ => Tot.map_smul ..
@[simp] theorem map_of (f : M ⟶ N) (t) : map 𝔸 f (of 𝔸 M t) = of 𝔸 N (Tot.map f t) := funext fun _ => Form.map_toAway ..

variable {u v : 𝔸.Fracs M}

def Glued (u : 𝔸.Fracs M) : Prop := ∀ i, ∃ n : ℕ, 𝔸.x i ^ n • u ∈ (of 𝔸 M).range

theorem smul_mem_range (b : B) : u ∈ (of 𝔸 M).range → b • u ∈ (of 𝔸 M).range := fun ⟨t, e⟩ => ⟨b • t, by simp [e]⟩

theorem Glued.of (t) : Glued (of 𝔸 M t) := fun _ => ⟨0, t, by simp⟩

theorem Glued.smul (h : Glued u) (b : B) : Glued (b • u) := fun i => (h i).imp fun n m => by
  rw [← mul_smul, (𝔸.central i b).pow_left n, mul_smul]; exact smul_mem_range b m

theorem Glued.add (h : Glued u) (h' : Glued v) : Glued (u + v) := fun i =>
  let ⟨m, a⟩ := h i
  let ⟨n, b⟩ := h' i
  ⟨m + n, smul_add (_ : B) u v ▸ add_mem (by rw [add_comm m, pow_add, mul_smul]; exact smul_mem_range _ a) (by rw [pow_add, mul_smul]; exact smul_mem_range _ b)⟩

theorem eq_of_forms (β : 𝔸.Base X) (h : ∀ y : X.Point, ∃ s : X.Form, s.val ∉ y.ideal ∧ s.val • u = s.val • v) : u = v :=
  let ⟨n, e⟩ := β.exists_pow (fun _ b => b • u = b • v) (by simp) (by simp +contextual [add_smul]) (by simp +contextual [mul_smul]) h
  funext fun i => (𝔸.form i).away_cancel n (congrFun (e i) i)

theorem smul_eq_zero (z : ∀ a ∈ J, a • u = 0) {b : B} (h : 𝔸.Vanishes J b) : b • u = 0 := funext fun i =>
  let ⟨n, m⟩ := h i
  have := Submodule.smul_induction_on (p := fun b : B => b • u = 0) m (fun a m b _ => by rw [smul_assoc, smul_comm, z a m, smul_zero])
    (by simp +contextual [add_smul])
  (𝔸.form i).away_cancel n (by simpa [mul_smul] using congrFun this i)

variable (𝔸 M J) in
def graded : Graded 𝒜 R (𝔸.Fracs M) where
  deg g :=
    { carrier := {u | (∀ i, u i ∈ (Tot.of _ g).range) ∧ (∀ a ∈ J, a • u = 0) ∧ Glued u}
      zero_mem' := ⟨fun _ => zero_mem _, by simp, by simpa using Glued.of (𝔸 := 𝔸) (M := M) 0⟩
      add_mem' a b := ⟨fun i => add_mem (a.1 i) (b.1 i), fun x m => by rw [smul_add, a.2.1 x m, b.2.1 x m, add_zero], a.2.2.add b.2.2⟩
      smul_mem' c _ a := ⟨fun i => Submodule.smul_mem _ c (a.1 i), fun x m => by rw [smul_comm, a.2.1 x m, smul_zero],
        fun i => (a.2.2 i).imp fun _ m => by rw [smul_comm]; exact Submodule.smul_mem _ c m⟩ }
  smul_mem hx a e := ⟨fun i => Tot.smul_mem hx (a.1 i) e, fun x m => by rw [smul_comm, a.2.1 x m, smul_zero], a.2.2.smul _⟩

theorem map_mem (f : M ⟶ N) (h : u ∈ (graded 𝔸 M J).deg g) : map 𝔸 f u ∈ (graded 𝔸 N J).deg g :=
  ⟨fun i => let ⟨m, e⟩ := h.1 i; ⟨_, (Tot.map_of _ m).symm.trans (congrArg (Tot.map _) e)⟩,
    fun a m => (map_smul f (algebraMap _ _ a) u).symm.trans ((congrArg _ (h.2.1 a m)).trans (map_zero _)),
    fun i => (h.2.2 i).imp fun _ ⟨t, e⟩ => ⟨Tot.map f t, by simpa using congr(map 𝔸 f $e)⟩⟩

variable (𝔸 R J) in
abbrev functor : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜 (ModuleCat.{0} R) where
  obj M := (graded 𝔸 M J).mod
  map f := Graded.hom _ _ (map 𝔸 f) (map_smul f) fun _ _ => map_mem f
  map_id M := by ext a u i; change Tot.map _ (u.1 i) = _; simp
  map_comp f g := by ext a u i; change Tot.map _ (u.1 i) = Tot.map _ (Tot.map _ (u.1 i)); simp

instance : (functor 𝔸 R J).Additive := ⟨by intros; ext a u i; change Tot.map _ (u.1 i) = Tot.map _ (u.1 i) + Tot.map _ (u.1 i); simp⟩

theorem of_mem (h : Kills J M) (m) : (of 𝔸 M ∘ₗ Tot.of M g) m ∈ (graded 𝔸 M J).deg g :=
  ⟨fun _ => ⟨_, (Tot.map_of _ m).symm⟩, 
    fun a z => (of_smul (𝔸 := 𝔸) (algebraMap _ _ a) (Tot.of M g m)).symm.trans ((congrArg _ (h a z _)).trans (map_zero _)), Glued.of (Tot.of M g m)⟩

theorem act_val {a b : G} {x : B} (hx : x ∈ 𝒜 (b - a)) (u) : ((graded 𝔸 M J).mod.act a b x u).1 = x • u.1 := by rw [GrMod.mk'_act hx]; rfl

def unit (h : Kills J M) : M ⟶ (functor 𝔸 R J).obj M :=
  GrMod.homMk (fun g => ModuleCat.ofHom ((of 𝔸 M ∘ₗ Tot.of M g).codRestrict _ (of_mem h))) fun _ _ _ hx =>
    ModuleCat.hom_ext <| LinearMap.ext fun m => Subtype.ext <|
      ((congrArg (of 𝔸 M) (Tot.of_act M hx m)).trans (of_smul ..)).trans (act_val hx ⟨_, of_mem h m⟩).symm

theorem unit_natural (h : Kills J M) (h' : Kills J N) (f : M ⟶ N) : unit h ≫ (functor 𝔸 R J).map f = f ≫ unit h' :=
  GrMod.hom_ext fun a => ModuleCat.hom_ext <| LinearMap.ext fun m => Subtype.ext <|
    (map_of (𝔸 := 𝔸) f (Tot.of M a m)).trans (congrArg _ (Tot.map_of f m))

theorem isoModSerre_unit [BigLength R] (h : Kills J M) : (𝔸.negligible R).isoModSerre (unit (𝔸 := 𝔸) h) := by
  refine ⟨negligible_of_torsion fun i => nilp_iff.2 fun t => ?_, negligible_of_torsion fun i a m => ?_⟩
  · induction t using Tot.induction with
    | add _ _ a b => exact (tors R _ _).add_mem a b
    | of a m =>
      have z : of 𝔸 M (Tot.of M a ((kernel.ι (unit h)).app a m)) = 0 :=
        congrArg (fun f : _ ⟶ (graded 𝔸 M J).mod => (f.app a m).1) (kernel.condition (unit h))
      exact ((𝔸.form i).toAway_eq_zero.1 (congrFun z i)).imp fun _ e => Tot.map_injective (kernel.ι _) (by simpa using e)
  obtain ⟨u, rfl⟩ := (ModuleCat.epi_iff_surjective ((cokernel.π (unit (𝔸 := 𝔸) h)).app a)).1 inferInstance m
  obtain ⟨n, t, e⟩ := u.2.2.2 i
  have x := SetLike.pow_mem_graded n (𝔸.mem i)
  have : ((functor 𝔸 R J).obj M).act a (n • 𝔸.h + a) (𝔸.x i ^ n) u = (unit h).app _ (Tot.part M _ t) := by
    refine Subtype.ext ((act_val (by simpa) u).trans <| funext fun j => (?_ : (𝔸.x i ^ n • u.1) j = Tot.map _ (Tot.of M _ _)))
    obtain ⟨m, w⟩ := Tot.smul_mem x (u.2.1 j) rfl
    rw [Tot.map_of, ← Tot.part_map, show Tot.map _ t = _ from congrFun e j, Pi.smul_apply, ← w, Tot.part_of]
  refine ⟨n, smul_of_eq_zero.1 ?_⟩
  rw [← Tot.map_of, ← Tot.map_smul, Tot.smul_of _ x rfl, this, ← Tot.map_of, ← LinearMap.comp_apply, ← Tot.map_comp, cokernel.condition]
  simp

end Fracs

namespace Base.ColourSections
open Fracs

variable {β : 𝔸.Base X} {𝔅 : Type} (e : β.ColourSections J 𝔅) (c : 𝔅)

theorem exists_act (u : (Fracs.graded 𝔸 M J).deg g) : ∃ w : (Fracs.graded 𝔸 M J).deg g, ∀ {s a}, e.Rep c s a → s.val • w.1 = a • u.1 := by
  obtain ⟨n, h⟩ := β.exists_pow (fun d b => ∃ w ∈ (Fracs.graded 𝔸 M J).deg (d + g), ∀ {s a}, e.Rep c s a → s.val • w = b • a • u.1)
    (fun _ => ⟨0, by simp⟩) (fun _ _ _ ⟨_, a, x⟩ ⟨_, b, y⟩ => ⟨_, add_mem a b, fun p => by rw [smul_add, x p, y p, add_smul]⟩)
    (fun _ y hy _ _ ⟨_, a, x⟩ => ⟨_, Graded.smul_mem _ hy a (add_assoc ..).symm, fun p => by rw [smul_comm, x p, mul_smul]⟩) fun y =>
      let ⟨t, b, n, q⟩ := e.exists_rep c y
      ⟨t, n, _, Graded.smul_mem _ (e.mem q) u.2 rfl, fun p => by
        simpa [sub_smul, sub_eq_zero] using Fracs.smul_eq_zero u.2.2.1 (e.agree q p)⟩
  choose v mem hv using h
  choose w hw using fun i => ((𝔸.form i).away_bij M n).2 (v i i)
  have acts {s a} (p : e.Rep c s a) : s.val • (w : 𝔸.Fracs M) = a • u.1 := funext fun i =>
    (𝔸.form i).away_cancel n ((smul_comm _ s.val (w i)).trans ((congrArg (s.val • ·) (hw i)).trans (congrFun (hv i p) i)))
  have eq i : 𝔸.x i ^ n • (w : 𝔸.Fracs M) = v i := eq_of_forms β fun y =>
    let ⟨s, _, n, p⟩ := e.exists_rep c y; ⟨s, n, by rw [smul_comm, acts p, hv i p]⟩
  refine ⟨⟨w, fun i => ?_, fun a m => eq_of_forms β fun y => ?_, fun i => ?_⟩, acts⟩
  · obtain ⟨m, z⟩ := (mem i).1 i
    refine ⟨Tot.part _ g (w i), (𝔸.form i).away_cancel n ?_⟩
    rw [← Tot.of_part_smul (SetLike.pow_mem_graded n (𝔸.mem i)) rfl, show _ • w i = _ from hw i, ← z, Tot.part_of]
  · obtain ⟨s, b, n, p⟩ := e.exists_rep c y
    exact ⟨s, n, by rw [smul_comm, acts p, smul_comm, u.2.2.1 a m]; simp⟩
  · obtain ⟨m, z⟩ := (mem i).2.2 i
    exact ⟨m + n, by rwa [pow_add, mul_smul, eq]⟩

theorem eq_of_rep {u v : (Fracs.graded 𝔸 M J).deg g} (h : ∀ {s a}, e.Rep c s a → s.val • u.1 = s.val • v.1) : u = v :=
  Subtype.ext (eq_of_forms β fun y => let ⟨s, _, n, p⟩ := e.exists_rep c y; ⟨s, n, h p⟩)

variable (M g) in
theorem exists_linear : ∃ f : Module.End R ((Fracs.graded 𝔸 M J).deg g), ∀ u {s a}, e.Rep c s a → s.val • (f u).1 = a • u.1 := by
  choose f h using e.exists_act (M := M) (g := g) c
  exact ⟨⟨⟨f, fun _ _ => e.eq_of_rep c fun p => by simp [h _ p]⟩, fun x _ => e.eq_of_rep c fun p => by simp [h _ p, smul_comm _ x]⟩, h⟩

variable (M g) in
def act : Module.End R ((Fracs.graded 𝔸 M J).deg g) := (e.exists_linear M g c).choose

variable {e c} in
theorem smul_act {s a} (p : e.Rep c s a) (u) : s.val • (e.act M g c u).1 = a • u.1 := (e.exists_linear M g c).choose_spec u p

theorem act_map (f : M ⟶ N) (u : (Fracs.graded 𝔸 M J).deg g) : e.act N g c ⟨_, map_mem f u.2⟩ = ⟨_, map_mem f (e.act M g c u).2⟩ :=
  e.eq_of_rep c fun {s a} p =>
    (smul_act p _).trans (((Fracs.map_smul f a _).symm.trans (congrArg _ (smul_act p u).symm)).trans (Fracs.map_smul f (algebraMap _ _ s.val) _))

variable (R) in
def op : Fracs.functor 𝔸 R J ⋙ 𝔸.toSpace.res R ⟶ Fracs.functor 𝔸 R J ⋙ 𝔸.toSpace.res R where
  app M := 𝔸.homOver (fun _ => ModuleCat.ofHom (e.act M _ c)) fun a b x hx z => by
    have m := act_val (𝔸 := 𝔸) (M := M) (J := J) hx
    refine ModuleCat.hom_ext <| LinearMap.ext fun u => e.eq_of_rep c fun {s a} p => (smul_act p _).trans ?_
    refine (congrArg _ (m u)).trans (.trans ?_ (congrArg _ (m (e.act M _ c u)).symm))
    rw [smul_comm s.val, smul_act p, ← mul_smul, z, mul_smul]
  naturality _ _ f := GrMod.hom_ext fun _ => ModuleCat.hom_ext <| LinearMap.ext (e.act_map c f)

end Base.ColourSections
end RamanujanBound.Axes
