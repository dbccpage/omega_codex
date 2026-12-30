import Gln.GaussianModel.Ramanujan.Pairing.OnFibre.Quotient
import Gln.GaussianModel.Ramanujan.Pairing.TorsionFunctor.Defs
import Gln.GaussianModel.Ramanujan.Module.Large.OrdinaryCohomology
import Gln.GaussianModel.Ramanujan.Sheaf.Regular
import Gln.GaussianModel.Ramanujan.Lifting.Quotient
import Gln.GaussianModel.Ramanujan.Lifting.LargeDegrees

noncomputable section
namespace RamanujanBound.Pairing.Value
open CategoryTheory Limits Function Variety GrMod
open Lift (under underMap)

variable {k : Type} [Field k] {P : Variety k} {𝒜 : P.Alg} {I J : Ideal P.A} {D : Type} [SmallCategory D] [Abelian D] {M N Q : GrMod 𝒜.deg D}

theorem liesOn_mono (h : LiesOn J N) (l : I ≤ J) : LiesOn I N := fun x m => h x (Submodule.smul_mono_left l m)

theorem liesOn_summand (h : LiesOn J M) {i : N ⟶ M} {r} (e : i ≫ r = 𝟙 _) : LiesOn J N := fun x m a b => by
  have : i.app b ≫ r.app b = 𝟙 _ := GrMod.congr_app e b
  rw [← Category.comp_id (N.act a b x), ← this, i.comm_assoc, h x m, zero_comp, comp_zero]

variable [P.Homog I] {R : Type} [Ring R] (U : D ⥤ ModuleCat.{0} R) [U.Additive] (h : LiesOn I M) (h' : LiesOn I N)

abbrev real : GrMod (cutAlg 𝒜 I).deg (ModuleCat.{0} R) := h.module.map U

def realMap (f : M ⟶ N) : real U h ⟶ real U h' := ⟨fun a => U.map (f.app a), fun a b => (toCut_surjective 𝒜 I).forall.2 fun x =>
  (U.map_comp ..).symm.trans ((U.congr_map ((h.act_toCut a b x =≫ _).trans ((f.comm a b x).trans (_ ≫= (h'.act_toCut a b x).symm)))).trans (U.map_comp ..))⟩

theorem real_smul {g a b : P.G} {x} (hx : x ∈ 𝒜.deg g) (e : g + a = b) (m) :
    toCut 𝒜 I x • Tot.of (real U h) a m = Tot.of (real U h) b (U.map (M.act a b x) m) :=
  (Tot.smul_of (real U h) (toCut_mem hx) e m).trans (congrArg (fun f => Tot.of (real U h) b (U.map f m)) (h.act_toCut a b x))

def toReal : (under M).mod U →ₛₗ[(P.cutMap I).ring] Tot (real U h) where
  __ := (under M).desc U fun a => (Tot.of (real U h) a).toAddMonoidHom
  map_smul' x m := by
    simp only [ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe]
    induction m using mod_induction with
    | add _ _ a b => simp only [smul_add, map_add, a, b]
    | of a m =>
      induction x using P.O.induction with
      | add _ _ a b => simp only [add_smul, map_add, a, b]
      | mem g x hx =>
        rw [(under M).smul_of U hx rfl, desc_of, desc_of, ← algebraMap_smul (cutAlg 𝒜 I).B, ← toCut_algebraMap]
        exact (real_smul U h (𝒜.algebraMap_mem hx) rfl m).symm

theorem toReal_of (a m) : toReal U h ((under M).of U a m) = Tot.of (real U h) a m := desc_of ..

theorem toReal_injective : Injective (toReal U h) :=
  have e (a : P.G) m : Tot.of (real U h) a (Tot.part (real U h) a (toReal U h m)) = toReal U h ((under M).of U a ((under M).part U a m)) := by
    induction m using mod_induction with
    | add _ _ a b => simp only [LinearMap.map_add, AddMonoidHom.map_add, a, b]
    | of b m =>
      rw [toReal_of, of_part, ((under M).mod U).proj_eq_ite ((under M).of_mem U m), apply_ite (toReal U h), toReal_of, map_zero]
      exact Tot.of_part_of (M := real U h) (a := b) (g := a) m
  fun s t w => part_ext _ U fun a => Tot.of_injective (real U h) a <|
    (toReal_of ..).symm.trans ((e a s).symm.trans (by rw [w]; exact (e a t).trans (toReal_of ..)))

theorem toReal_surjective : Surjective (toReal U h) :=
  Tot.induction (fun a m => ⟨_, toReal_of U h a m⟩) fun _ _ ⟨a, e⟩ ⟨b, e'⟩ => ⟨a + b, by rw [map_add, e, e']⟩

abbrev realLin (f : M ⟶ N) := lin (P.cut I) (realMap U h h' f)

theorem realLin_toReal (f : M ⟶ N) (m) : realLin U h h' f (toReal U h m) = toReal U h' (modMap U (underMap f) m) := by
  induction m using mod_induction with
  | add _ _ a b => simp only [map_add, a, b]
  | of a m => rw [modMap_of, toReal_of, toReal_of]; exact Tot.map_of ..

theorem realLin_comp (h'' : LiesOn I Q) (f : M ⟶ N) (g : N ⟶ Q) (t) : realLin U h' h'' g (realLin U h h' f t) = realLin U h h'' (f ≫ g) t := by
  obtain ⟨m, rfl⟩ := toReal_surjective U h t
  rw [realLin_toReal, realLin_toReal, realLin_toReal]
  exact congr(toReal U h'' ($(modMap_comp U (underMap f) (underMap g)) m)).symm

theorem realLin_retract {i : N ⟶ M} {r} (e : i ≫ r = 𝟙 _) (t) : realLin U h h' r (realLin U h' h i t) = t := by
  obtain ⟨m, rfl⟩ := toReal_surjective U h' t
  rw [realLin_comp, e, realLin_toReal]
  exact congr(toReal U h' ($(modMap_id U (E := under N)) m))

theorem kills_real [P.Homog J] (z : LiesOn J M) : Kills (J.map (P.cutMap I).ring) (real U h) := fun _ m => (toReal_surjective U h).forall.2 fun t => by
  obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 m
  suffices x • t = 0 from ((toReal U h).map_smulₛₗ x t).symm.trans (by rw [this, map_zero])
  induction t using mod_induction with
  | add _ _ a b => rw [smul_add, a, b, add_zero]
  | of a t =>
    have e b (x : P.A) : (under M).part U b (x • (under M).of U a t) = U.map ((under M).act a b x) t := by
      induction x using P.O.induction with
      | add _ _ a b => simp only [add_smul, map_add, a, b, U.map_add]; rfl
      | mem g x hx =>
        obtain rfl | n := eq_or_ne (g + a) b
        · rw [(under M).smul_of U hx rfl, part_of]
        · rw [(under M).smul_of U hx rfl, part_of_ne _ _ n, (under M).act_of_ne hx n, U.map_zero]; rfl
    refine part_ext _ U fun b => ?_
    rw [e, show (under M).act a b x = 0 from z _ (Algebra.algebraMap_eq_smul_one (A := 𝒜.B) x ▸ Submodule.smul_mem_smul hx trivial : algebraMap P.A _ x ∈ _) a b]
    simp

def fromPull (f : Q ⟶ N) := (P.cutMap I).descLin ((toReal U h').comp (modMap U (underMap f)).hom)

theorem fromPull_toPull (f : Q ⟶ N) (m) : fromPull U h' f ((P.cutMap I).toPull _ m) = toReal U h' (modMap U (underMap f) m) := Map.descLin_toPull ..

theorem realLin_fromPull (q : Q ⟶ M) (f : M ⟶ N) : realLin U h h' f ∘ₗ fromPull U h q = fromPull U h' (q ≫ f) :=
  LinearMap.ext <| ((P.cutMap I).toPull_surjective Ideal.Quotient.mk_surjective _).forall.2 fun m => by
    rw [LinearMap.comp_apply, fromPull_toPull, fromPull_toPull, realLin_toReal]
    exact congr(toReal U h' ($(modMap_comp U (underMap q) (underMap f)) m)).symm

variable [P.Projective]

theorem exists_form_large {H : P.G → Prop} (e : ∀ᶠ b in P.large, H b) (y : (P.cut I).Point) (g : P.G) :
    ∃ s : P.Form, (P.cutMap I).ring s.val ∉ y.ideal ∧ H (g + s.deg) :=
  let ⟨_, S, _, h⟩ := exists_system_large e g
  let ⟨i, n⟩ := S.avoids .univ ((P.cutMap I).pt y) trivial
  ⟨S.form i, mt ((P.cutMap I).mem_pt (S.mem i)).2 n, by simpa using h 1⟩

theorem isQuotient_fromPull [P.Homog J] (z : LiesOn J N) (f : Q ⟶ N) (e : ∀ᶠ b in P.large, Surjective (U.map (f.app b)) ∧
    ∀ m, U.map (f.app b) m = 0 → (under Q).of U b m ∈ J • (⊤ : Submodule P.A ((under Q).mod U))) :
    IsQuotient (J.map (P.cutMap I).ring) (fromPull U h' f) := by
  have add {T : Type} [AddCommGroup T] [Module (P.cut I).A T] (S : Submodule (P.cut I).A T) (y : (P.cut I).Point) (s t : T) :
      (∃ a ∉ y.ideal, a • s ∈ S) → (∃ a ∉ y.ideal, a • t ∈ S) → ∃ a ∉ y.ideal, a • (s + t) ∈ S := fun ⟨a, n, u⟩ ⟨b, n', v⟩ =>
    ⟨a * b, y.isPrime.mul_notMem n n', by rw [smul_add, mul_smul, mul_smul, smul_comm]; exact add_mem (S.smul_mem _ u) (S.smul_mem _ v)⟩
  refine ⟨kills_real U h' z, surjOn_iff.2 fun y _ t => ?_, fun y t w => ?_⟩
  · refine Tot.induction (Q := fun t => ∃ a ∉ y.ideal, a • t ∈ (fromPull U h' f).range) (fun a m => ?_) (add _ y) t
    change P.G at a
    obtain ⟨s, n, o, -⟩ := exists_form_large e y a
    obtain ⟨t, o⟩ := o (U.map ((under N).act a _ s.val) m)
    refine ⟨_, n, (P.cutMap I).toPull _ ((under Q).of U _ t), .trans ?_ (congrArg _ (toReal_of U h' a m))⟩
    rw [fromPull_toPull, ← LinearMap.map_smulₛₗ, modMap_of]
    exact congrArg _ ((congrArg _ o).trans ((under N).smul_of U s.mem (add_comm ..) m).symm)
  obtain ⟨t, rfl⟩ := ((P.cutMap I).toPull_surjective Ideal.Quotient.mk_surjective _) t
  replace w := toReal_injective U h' ((fromPull_toPull ..).symm.trans (w.trans (map_zero _).symm))
  rw [← ((under Q).mod U).sum_proj t, map_sum]
  refine Finset.sum_induction _ _ (add _ y) ⟨1, y.ideal.one_notMem, by simp⟩ fun a _ => ?_
  rw [← of_part]
  obtain ⟨s, n, -, o⟩ := exists_form_large e y a
  replace o := o (U.map ((under Q).act a _ s.val) ((under Q).part U a t)) <| ((under N).of_eq_zero U).1 <| (modMap_of U (underMap f) _).symm.trans <| by
    rw [← (under Q).smul_of U s.mem (add_comm ..), map_smul, modMap_of, ← part_modMap, w, map_zero, map_zero, smul_zero]
  refine ⟨_, n, ?_⟩
  rw [← LinearMap.map_smulₛₗ, (under Q).smul_of U s.mem (add_comm ..), ← Submodule.mem_comap]
  exact Submodule.smul_le.2 (fun x m _ _ => by
    rw [Submodule.mem_comap, LinearMap.map_smulₛₗ]; exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ m) trivial) o

variable [PreservesFiniteLimits U] [PreservesFiniteColimits U] (c : Coords P)

theorem good_real {g : P.G} (r : ((under M).mod U).Good g) : ((c.cut I).axes (cutAlg 𝒜 I)).Good ((real U h).twist g) 0 := by
  let φ : ((c.cut I).axes (cutAlg 𝒜 I)).Affine P := .ofSystem _ (.id _) ((toCut 𝒜 I).comp (algebraMap P.A _)) (fun _ _ m => toCut_mem (𝒜.algebraMap_mem m))
    c.S (fun i => c.polarises.mem_radical (c.S.mem i)) fun _ => toCut_algebraMap ..
  let E : φ.Elements (fun a : P.G => (a - g : P.G)) ((real U h).twist g) ((under M).mod U) :=
    { sub (a b : P.G) := (sub_sub_sub_cancel_right b a g).symm
      of a := (under M).of U (a - g + g)
      injective _ := of_injective ..
      mem_deg {a _} := Iff.trans (by rw [sub_add_cancel]) ((under M).mem_deg U (a := a - g + g))
      of_act {a b x} m n := (congrArg (fun f => (under M).of U (b - g + g) (U.map f n)) (h.act_toCut (a - g + g) (b - g + g) _)).trans
        ((under M).of_act U (a := a - g + g) (b := b - g + g) (x := x) (by simpa) n) }
  exact (congrArg (Axes.Good _ _) (sub_self g)).mp ((E.good_iff g).2 r)

theorem isFin_of_good [BigLength R] {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ}
    [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} {M : GrMod 𝒜 (ModuleCat.{0} R)} {b : G} (good : ∀ n : ℕ, 𝔸.Good (M.twist (n • 𝔸.h + b)) 0)
    (fin : ∀ a, elen (M.obj a) ≠ ⊤) (g : G) : isFin _ ((𝔸.of R).obj (M.twist g)) := by
  have e (n : ℕ) j : ((𝔸.twist R b).obj ((𝔸.of R).obj M)).hl (n • 𝔸.h) j = if j = 0 then elen (M.obj (0 + (n • 𝔸.h + b))) else 0 :=
    .trans (by simp) ((Axes.Large.cohomologyLength_congr₂ ((𝔸.twistOf R _).app M) 0 j).trans (Axes.Large.cohomologyLength_of_good₂ (good n) j))
  refine (KeepsFin.fin (F := 𝔸.twist R (g - b)) (E := (𝔸.twist R b).obj ((𝔸.of R).obj M)) ?_).of_iso
    ((𝔸.twistAdd R b _ g (add_sub_cancel ..)).app _ ≪≫ (𝔸.twistOf R g).app M)
  rw [isFin, Axes.Large.esize_eq 0 fun j l n _ => by rw [e, ite_eq_right (by simpa using l)]]
  exact ENNReal.sum_lt_top.2 fun n _ => by simpa only [e, tsum_ite_eq] using (fin _).lt_top

variable [BigLength R] {Γ Ω : Type} [Group Γ] {π : P.Covering Γ} [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ]
  {O : π.Operators 𝒞} {z : P.Point} (hz : z ∈ π.Z)

theorem has_real {M : GrMod O.deg D} (h : LiesOn I M) (o : LiesOn z.ideal M) [(under (𝒜 := O.toAlg) M).IsRegular] {ε : ∀ b, 𝒞 → (M.obj b ⟶ M.obj b)}
    (rules : ∀ b, SetRules (ε b)) (fin : ∀ W, elen (U.obj W) ≠ ⊤)
    (acts : ∀ {A s x} b, O.Rep (π.closure z hz 1) z.ideal A s x → M.act b (s.deg + b) x = ε b A ≫ M.act b _ (algebraMap P.A _ s.val)) :
    ∀ᶠ g : P.G in P.large, Has₀ (c.fibreColourSections O I hz) ((real U h).twist g) fun A => (erank (U.map (ε (0 + g) A))).toReal :=
  (isRegular_mod (E := under (𝒜 := O.toAlg) M) (𝟭 D) U).mono fun g good => by
    obtain ⟨θ, of, smul⟩ := exists_untwist (real U h) g
    have kills : Kills (z.ideal.map (P.cutMap I).ring) ((real U h).twist g) := fun a m t =>
      θ.injective ((smul (algebraMap _ _ a) t).trans ((kills_real U h o a m _).trans (map_zero _).symm))
    have zero := good_real U h c good
    refine ⟨⟨kills_single kills 0, ?_⟩, funext ((c.fibreColourSections O I hz).chi_single kills zero (fin _) ((rules (0 + g)).map U) fun A y => ?_)⟩
    · obtain ⟨n, good⟩ := (c.polarises.eventually_ray (isRegular_mod (E := under (𝒜 := O.toAlg) M) (𝟭 D) U) 0).exists
      generalize (0 : P.G) + n • c.S.deg = b at good
      refine isFin_of_good (b := b) (fun n => ?_) (fun _ => fin _) g
      exact (congrArg (fun a : P.G => Axes.Good _ ((real U h).twist a) 0) (add_comm ..)).mp (good_real U h c (good n))
    obtain ⟨_, _, n, s, x, rep, rfl, rfl⟩ := (c.fibreColourSections O I hz).exists_rep A y
    refine ⟨_, _, n, ⟨s, x, rep, rfl, rfl⟩, fun m => (congrArg _ (sub_eq_zero.2 (θ.injective ?_))).mpr .zero⟩
    refine (smul ..).trans (.trans ?_ (smul (algebraMap _ _ ((P.cutMap I).ring s.val)) _).symm)
    rw [of, of, ← toCut_algebraMap]
    refine (real_smul U h (a := 0 + g) rep.mem rfl m).trans (.trans ?_ (real_smul U h (a := 0 + g) (O.algebraMap_mem s.mem) rfl _).symm)
    rw [acts _ rep, U.map_comp]; rfl

end RamanujanBound.Pairing.Value
