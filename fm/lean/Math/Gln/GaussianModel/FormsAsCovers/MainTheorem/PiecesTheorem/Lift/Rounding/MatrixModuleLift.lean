import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Functor.ApproximateIsomorphism
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Matrices.SectionRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Matrices.Corners

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational Matrix Tests.Filtration
open GaussianFoundations.Laurent (OpField)
open QuaternionForms (Mx.rk Mx.lin)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Model.Over (oddCopy_mem)
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor)

attribute [local instance] Abelian.hasFiniteBiproducts

local notation "Cvx" => Grand.Limit.IsConvex

theorem exists_extend {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] {C : Set G} (O : C → ModuleCat.{0} R)
    (φ : ∀ (a b : C) x, x ∈ 𝒜 (b - a) → (O a ⟶ O b)) (add : ∀ a b x y m n, φ a b (x + y) (add_mem m n) = φ a b x m + φ a b y n)
    (mul : ∀ a b c x y m n k, φ a b x m ≫ φ b c y n = φ a c (y * x) k) :
    ∃ (V : GrMod 𝒜 (ModuleCat.{0} R)) (i : ∀ a : C, V.obj a ⟶ O a) (r : ∀ a : C, O a ⟶ V.obj a), (∀ a, i a ≫ r a = 𝟙 _) ∧
      ∀ (a b : C) x m, r a ≫ V.act a b x ≫ i b = φ a b x m := by
  have k {a b c x y} (m : x ∈ 𝒜 (b - a)) (n : y ∈ 𝒜 (c - b)) : y * x ∈ 𝒜 (c - a) := by simpa using SetLike.mul_mem_graded n m
  have unit (a) : (1 : B) ∈ 𝒜 (a - a) := by simpa using SetLike.one_mem_graded 𝒜
  let row (a : G) : Submodule R (∀ b : C, 𝒜 (b - a) →+ O b) := ⟨⟨⟨{f | ∀ b c x y n, φ b c y n (f b x) = f c ⟨y * x, k x.2 n⟩}, fun p q _ _ _ _ _ => (map_add ..).trans (congrArg₂ _ (p ..) (q ..))⟩,
    fun _ _ _ _ _ => map_zero _⟩, fun r _ p _ _ _ _ _ => (map_smul ..).trans (congrArg (r • ·) (p ..))⟩
  let step (a b x) (m : x ∈ 𝒜 (b - a)) : row a →ₗ[R] row b := ⟨⟨fun f => ⟨fun c => (f.1 c).comp (.mk' (fun y => ⟨y * x, k m y.2⟩) fun _ _ => Subtype.ext (add_mul ..)),
    fun _ _ _ _ _ => (f.2 ..).trans (congrArg _ (Subtype.ext (mul_assoc ..).symm))⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have ext {a} {f g : row a} (e : ∀ b x, f.1 b x = g.1 b x) : f = g := Subtype.ext (funext fun b => AddMonoidHom.ext (e b))
  refine ⟨.mk' (fun a => .of R (row a)) (fun a b x m => ModuleCat.ofHom (step a b x m)) (fun _ _ _ _ _ _ => ?_) (fun _ _ => ?_) fun _ _ _ _ _ _ _ _ => ?_,
    fun a => ModuleCat.ofHom (X := row a) ⟨⟨fun f => f.1 a ⟨1, unit a⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun a => ModuleCat.ofHom (Y := row a) ⟨⟨fun v => ⟨fun b => .mk' (fun x => φ a b x x.2 v)
      fun x y => congr($(add a b x y x.2 y.2) v), fun b c x y n => congr($(mul a b c x y x.2 n _) v)⟩, fun _ _ => ext fun _ _ => (φ ..).hom.map_add ..⟩,
      fun _ _ => ext fun _ _ => (φ ..).hom.map_smul ..⟩, fun _ => ?_, fun a b x m => ?_⟩
  all_goals try rw [GrMod.mk'_act m]
  all_goals refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
  · exact ext fun c _ => .trans (congrArg (f.1 c) (Subtype.ext (mul_add ..))) ((f.1 c).map_add ..)
  · exact ext fun c _ => congrArg (f.1 c) (Subtype.ext (mul_one _))
  · exact ext fun c _ => congrArg (f.1 c) (Subtype.ext (mul_assoc ..).symm)
  · exact ext fun _ _ => (f.2 ..).trans (congrArg _ (Subtype.ext (mul_one _)))
  change φ a b (1 * x) _ f = _; simp only [one_mul]

theorem exists_spread {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [BigLength R] {C : Set G}
    (O : C → Spaces R) (φ : ∀ (a b : C) x, x ∈ 𝒜 (b - a) → (O a ⟶ O b)) (add : ∀ a b x y m n, φ a b (x + y) (add_mem m n) = φ a b x m + φ a b y n)
    (mul : ∀ a b c x y m n k, φ a b x m ≫ φ b c y n = φ a c (y * x) k) : ∃ V : GrMod 𝒜 (ModuleCat.{0} R), (∀ a : C, elen (V.obj a) ≠ ⊤) ∧
      (∀ {α β : Type} [Fintype α] [Fintype β] (a : α → C) (b : β → C) (s : α → β → B) (m : ∀ i j, _),
        Grand.ParametrisedFamilies.gauge _ (Generic.matrix V (a · |>.1) (b · |>.1) s).range ⊥ = .ofReal (RamanujanBound.rank (biproduct.matrix fun i j => φ (a i) (b j) (s i j) (m i j)))) ∧
      ∀ (M : GrMod 𝒜 (Spaces R)) {W} (l : W ⊆ C) (u : ∀ a : W, O ⟨a, l a.2⟩ ⟶ M.obj a), (∀ (a b : W) x m, φ _ _ x m ≫ u b = u a ≫ M.act a b x) →
        ∃ v : Generic.Shadow V ((rowModuleFunctor _ _).obj M) W, ∀ a, Generic.error (v.app a) ≤ isoError (u a) := by
  let T := (isFinite R).ι ⋙ Transport.Frame.points R
  have rk {X Y} (f : X ⟶ Y) : erank (T.map f) = .ofReal (RamanujanBound.rank f) := Transport.Frame.erank_points _
  have size (X) : elen (T.obj X) = .ofReal (len X) := by simpa using rk (𝟙 X)
  obtain ⟨V, i, r, split, eq⟩ := exists_extend (𝒜 := 𝒜) (T.obj <| O ·) (fun a b x m => T.map (φ a b x m)) (fun _ _ _ _ m n => by rw [← T.map_add, add _ _ _ _ m n])
    fun _ _ _ _ _ _ _ k => by rw [← T.map_comp, mul (k := k)]
  have le (a : C) : elen (V.obj a) ≤ .ofReal (len (O a)) := have := mono_of_mono_fac (split a); size _ ▸ objectLength_le_of_mono (i a)
  refine ⟨V, fun a => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le a), fun {α β} _ _ a b s m => ?_, fun M W l u comm =>
    ⟨⟨fun a => i ⟨a, l a.2⟩ ≫ T.map (u a), fun a b x m => ?_⟩, fun a => ?_⟩⟩
  · have key {A A' : α → ModuleCat R} {B B' : β → _} {f : ∀ i j, A i ⟶ B j} {g : ∀ i j, A' i ⟶ B' j} (u : ∀ i, A' i ⟶ A i) (v : ∀ j, B j ⟶ B' j) (e : ∀ i j, u i ≫ f i j ≫ v j = g i j) :
        erank (biproduct.matrix g) ≤ erank (biproduct.matrix f) := (congrArg _ (biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by simp [e])).trans_le
      ((imageLength_comp_le_right (biproduct.map u) _).trans (imageLength_comp_le_left (biproduct.matrix f) (biproduct.map v)))
    refine (Generic.erank_matrix ..).symm.trans (((key (i <| a ·) (r <| b ·) fun x y => by rw [← eq]; simp [reassoc_of% split, split]).antisymm
      (key _ _ fun i j => eq (a i) (b j) _ (m i j))).trans ?_)
    rw [Generic.map_matrix T, imageLength_epi_comp, imageLength_comp_mono, rk]
  · have := i _ ≫= T.congr_map (comm a b x m)
    simp only [T.map_comp, ← eq, Category.assoc, reassoc_of% split] at this; exact this
  have m : (1 : B) ∈ 𝒜 (a - a) := by simpa using SetLike.one_mem_graded 𝒜
  have e := T.congr_map (comm a a 1 m)
  simp only [T.map_comp, ← eq, GrMod.act_one, Category.comp_id, Category.id_comp, Category.assoc] at e
  rw [Generic.error, (imageLength_comp_le_right (i ⟨a, l a.2⟩) (T.map (u a))).antisymm ((congrArg erank e).ge.trans (imageLength_comp_le_right ..)), rk, Transport.Frame.length_gradedPoints_obj, isoError_eq,
    ENNReal.toReal_ofReal (len_nonneg _), ENNReal.toReal_ofReal (RamanujanBound.rank_nonneg _)]
  linarith [ENNReal.toReal_le_of_le_ofReal (len_nonneg _) (le ⟨a, l a.2⟩)]

variable {P K L ι γ : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} [OpField K] [Algebra ℚ K] [Ring L] [BigLength L] [Fintype ι] [Fintype γ] {n : Deg H → ℕ}
  {z W h a b : Deg H} {s t : X.self.Ring} (Γ : Weak.Cone K X.self n) (f : K →+* K) (M : GrMod (X.self.all.deg H) (Spaces Kᵐᵒᵖ)) (top : Deg H)

theorem rank_pair {C : Type*} [Category C] [Abelian C] [SemiLength C] {A B U V Z : C} {i : A ⟶ Z} {j : B ⟶ Z} {π : Z ⟶ U ⊞ V} {f g} (x : i ≫ π = f ≫ biprod.inl) (y : j ≫ π = g ≫ biprod.inr) :
    RamanujanBound.rank f ≤ RamanujanBound.rank (π ≫ biprod.fst) ∧ RamanujanBound.rank g ≤ RamanujanBound.rank (π ≫ biprod.snd) ∧ RamanujanBound.rank f + RamanujanBound.rank g ≤ RamanujanBound.rank π := by
  have := rank_comp_le_right (biprod.desc i j) π
  rw [show _ ≫ π = biprod.map f g from biprod.hom_ext' _ _ (by simp [x]) (by simp [y])] at this
  exact ⟨by simpa [reassoc_of% x] using rank_comp_le_right i (π ≫ biprod.fst), by simpa [reassoc_of% y] using rank_comp_le_right j (π ≫ biprod.snd), by linarith [rank_biprod_map f g]⟩

theorem rank_onTuples (x : Matrix γ ι K) : RamanujanBound.rank (onTuples x) = Mx.rk x := by
  rw [onTuples, rank_blur]
  exact congrArg _ (show moduleLength _ (QuaternionForms.Mx.img x) = QuaternionForms.Rk (QuaternionForms.Mx.img x) ⊥ by rw [← gauge_eq]; simp)

structure Falls where
  down (a : Deg H) : tuples K (Fin (n a)) ⟶ M.obj a
  comm {a b g : Deg H} {s : X.self.Ring} : Cvx a.1 ∧ Cvx (top - a).1 → Cvx b.1 ∧ Cvx (top - b).1 → b - a = g → s ∈ X.self.all.sec g →
    down a ≫ M.act a b (X.self.all.of g s) = onTuples ((Γ.act a b s).map f) ≫ down b

variable {Γ f M top}

def Falls.IsClose (F : Falls Γ f M top) (a : Deg H) (e : ℝ) : Prop := len (M.obj a) ≤ RamanujanBound.rank (F.down a) + e ∧ Mx.rk (Γ.act a a 1) ≤ RamanujanBound.rank (F.down a) + e

namespace Fits

variable (k : Fits X z W h) (o : Opens z Γ) {T : Halves (X.self.all.deg H)} (true : T.IsTrue) (F : Falls Γ f M top)

local notation "lo" => low (Fits.support k)
local notation "hi" => high (Fits.support k)

variable (top) in
def under : Set (Deg H) := {a | Cvx a.1 ∧ ∀ g ∈ [lo, hi, lo - z], Cvx (top - (g + a)).1}

theorem under_rows (p : a ∈ k.under top) {g} (m : g ∈ [lo, hi, lo - z] := by simp) : Cvx (g + a).1 ∧ Cvx (top - (g + a)).1 :=
  ⟨.add ((by simpa only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] using k.rows : ∀ g ∈ [lo, hi, lo - z], Cvx g.1) g m) p.1, p.2 g m⟩

set_option maxHeartbeats 800000 in
def fall (p : a ∈ k.under top) (i : Inverts k.support (T.part M a)) :
    (onOps _ (blur _)).obj (matrices fun s => (k.symbols o a s).map f) ⟶ ops k.support (BinaryBiproduct.bicone ((T.part M a).obj _) ((T.part M a).obj _)) := by
  have l := k.under_rows (g := lo) p; have u := k.under_rows (g := hi) p; have c := k.under_rows (g := lo - z) p
  have act {g g' : Deg H} (l u x) : F.down (g + a) ≫ (T.part M a).act g g' x = onTuples ((Γ.act _ _ (X.self.oddCopy (letter (g' - g) x))).map f) ≫ F.down (g' + a) :=
    .trans (by rw [act_component, ← (true (letter_mem _ x)).1, letter, of_value (SetLike.coe_mem _)]; rfl) (F.comm l u (add_sub_add_right_eq_sub ..) (oddCopy_mem (letter_mem _ x)))
  refine ⟨biprod.lift (onTuples (fromCols 1 0) ≫ F.down (lo + a)) (onTuples (fromCols 0 1) ≫ F.down (hi + a)), fun y => ?_⟩
  change onTuples ((k.symbols o a y).map f) ≫ _ = _
  obtain _ | x | x := y
  · have one := F.comm u u (sub_self _) (X.self.all.one le_rfl)
    rw [of_one, GrMod.act_one, Category.comp_id] at one
    refine biprod.hom_ext _ _ ?_ (.trans ?_ ((onTuples (fromCols 0 1) ≫= one.symm).trans (by simp))) <;>
      simp [symbols, onTuples_mul_assoc, fromBlocks_map, fromCols_mul_fromBlocks, onTuples_zero]
  · refine biprod.hom_ext _ _ ?_ (.trans ?_ ((onTuples (fromCols 1 0) ≫= (act l u x).symm).trans (by simp))) <;>
      simp [symbols, onTuples_mul_assoc, fromBlocks_map, fromCols_mul_fromBlocks, onTuples_zero]
  rw [symbols]; split; swap
  · simp [fraction_zero ‹_›, onTuples_zero]
  rename_i m
  have frac := i.fraction m
  rw [show x.1.u = (X.self.all.cox H).form z from congrArg Far.Lift.Chart.u (Set.mem_singleton_iff.1 m)] at frac
  have mem : (1 : X.self.Ring) ∈ X.self.all.sec z := X.self.all.one o.1
  have eq : T.od ((X.self.all.cox H).form z).x = X.self.all.of z 1 := (congrArg _ (ite_eq_left o.1)).trans ((true mem).1.trans (congrArg _ (map_one _)))
  have down : F.down (lo + a) = onTuples (((o.2 (lo - z + a) (lo + a)).choose * Γ.act (lo + a) (lo + a) 1).map f) ≫ F.down _ ≫ (T.part M a).act (lo - z) lo ((X.self.all.cox H).form z).x := by
    change _ = _ ≫ _ ≫ M.act _ _ (T.od _)
    rw [eq, F.comm c l (by abel) mem, onTuples_mul_assoc, ← Matrix.map_mul, ← Matrix.mul_assoc, ((o.2 ..).choose_spec c.1 (by abel)).2,
      Γ.mul l.1 l.1 l.1 (X.self.all.one_mem_sub _) (X.self.all.one_mem_sub _), one_mul, ← F.comm l l (sub_self _) (X.self.all.one le_rfl), of_one, GrMod.act_one, Category.comp_id]
  replace down := down =≫ fraction k.support (T.part M a) x
  simp only [Category.assoc] at down
  rw [show (T.part M a).act (lo - z) lo ((X.self.all.cox H).form z).x ≫ fraction k.support _ x = (T.part M a).act _ _ (x.1.s x.2).x from frac, act c l _] at down
  refine biprod.hom_ext _ _ (.trans ?_ ((onTuples (fromCols 1 0) ≫= down.symm).trans (by simp))) ?_ <;>
    simp [onTuples_mul_assoc, fromBlocks_map, fromCols_mul_fromBlocks, onTuples_zero, Matrix.mul_assoc]

structure _root_.FormsAsCovers.Summit.Prime.Lift.Sketch (Γ : Weak.Cone K X.self n) (f : K →+* K) (k : Fits X z W h) {κ N ν} (Λ : Lifter (𝔸 := X.self.all.axes H) (R := Kᵐᵒᵖ) T κ h N ν L) where
  V : GrMod (X.self.all.deg H) (ModuleCat.{0} L)
  finite {a : Deg H} : Cvx a.1 → elen (V.obj a) ≠ ⊤
  cast {Q : (X.self.all.axes H).Mod Kᵐᵒᵖ} (has : κ.Has h Q) {top : Deg H} (F : Falls Γ f (coh 0 Q) top) :
    ∃ u : Generic.Shadow V ((rowModuleFunctor _ _).obj (First.module Λ (First.rowsOf has))) (k.under top), ∀ (a : k.under top) {e}, (∀ n ∈ Finset.Icc 1 N, Transport.Frame.irreg Q (n • h + a) ≤ e) →
      F.IsClose (low k.support + a) e → F.IsClose (high k.support + a) e → Generic.error (u.app a) ≤ 6 * e

theorem even_add (p : Cvx a.1) (q : Cvx b.1) (m : s ∈ _) (l : t ∈ _) {r} (e : r = s + t) (j : r ∈ _) : k.even o f p q j = k.even o f p q m + k.even o f p q l := by
  subst e
  have key {g : Deg H} (u : Cvx g.1) := Γ.add (a := g + a) (b := g + b) (u.add p) (u.add q) (even_mem (s := s) (by rwa [add_sub_add_left_eq_sub])) (even_mem (s := t) (by rwa [add_sub_add_left_eq_sub]))
  refine Ops.hom_ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun (v : _ → K) => .trans (congrArg (· *ᵥ v) ?_) (add_mulVec ..))))
  simp only [win, fromBlocks_add, add_zero, ← Matrix.map_add f f.map_add, ← key k.rows.1, ← key k.rows.2.1, Pi.add_apply, map_add]; rfl

theorem even_mul {c : Deg H} (p : Cvx a.1) (q : Cvx b.1) (w : Cvx c.1) (m : s ∈ _) (l : t ∈ _) {r} (e : r = t * s) (j : r ∈ _) : k.even o f p q m ≫ k.even o f q w l = k.even o f p w j := by
  subst e
  have key {g : Deg H} (u : Cvx g.1) := Γ.mul (a := g + a) (b := g + b) (c := g + c) (u.add p) (u.add q) (u.add w) (even_mem (s := s) (by rwa [add_sub_add_left_eq_sub]))
    (even_mem (s := t) (by rwa [add_sub_add_left_eq_sub]))
  refine Ops.hom_ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun (v : _ → K) => ?_)))
  change k.win _ *ᵥ k.win _ *ᵥ v = k.win _ *ᵥ v
  rw [mulVec_mulVec]
  simp only [win, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← Matrix.map_mul, key k.rows.1, key k.rows.2.1, Pi.mul_apply, _root_.map_mul]; rfl

set_option maxHeartbeats 400000 in
theorem even_fall {κ : Robustness.Ranks.Kind (X.self.all.deg H)} (unit) {M : (Away Kᵐᵒᵖ κ).FullSubcategory} (F : Falls Γ f M.obj top) (p : a ∈ k.under top) (q : b ∈ k.under top) (i j) {x}
    (m : x ∈ X.self.all.deg H (b - a)) : (onOps _ (blur _)).map (k.even o f p.1 q.1 (value_mem m)) ≫ k.fall o true F q j =
      k.fall o true F p i ≫ (pencils (D := k.support) _ unit).map (First.even T M m) := by
  have key {g} (n : g ∈ [lo, hi, lo - z]) := F.comm (k.under_rows p n) (k.under_rows q n) (add_sub_add_left_eq_sub ..) (even_mem (value_mem m))
  simp only [← (true (value_mem m)).2, of_value m] at key
  refine Ops.hom_ext (.trans ?_ (_ ≫= (pencilOf_hom unit (First.even T M m).hom).symm))
  change onTuples (k.win _) ≫ biprod.lift _ _ = biprod.lift _ _ ≫ biprod.map (M.obj.act _ _ _) (M.obj.act _ _ _)
  refine biprod.hom_ext _ _ ?_ ?_ <;> simp [key, win, onTuples_mul_assoc, fromCols_mul_fromBlocks]

set_option maxHeartbeats 600000 in
theorem fall_close (p : a ∈ k.under top) (i) {e} (l : F.IsClose (lo + a) e) (u : F.IsClose (hi + a) e) :
    (Inverts.pencil i (BinaryBiproduct.bicone ..)).IsClose (k.fall o true F p i) e ∧ len (M.obj (lo + a) ⊞ M.obj (hi + a)) ≤ RamanujanBound.rank (k.fall o true F p i).f + 2 * e := by
  have x : onTuples (fromRows 1 0) ≫ (k.fall o true F p i).f = F.down _ ≫ biprod.inl :=
    biprod.hom_ext _ _ (by simp [fall, onTuples_mul_assoc, fromCols_mul_fromRows, onTuples_one]) (by simp [fall, onTuples_mul_assoc, fromCols_mul_fromRows, onTuples_zero])
  have y : onTuples (fromRows 0 1) ≫ (k.fall o true F p i).f = F.down _ ≫ biprod.inr :=
    biprod.hom_ext _ _ (by simp [fall, onTuples_mul_assoc, fromCols_mul_fromRows, onTuples_zero]) (by simp [fall, onTuples_mul_assoc, fromCols_mul_fromRows, onTuples_one])
  generalize k.fall o true F p i = π at x y
  obtain ⟨first, second, both⟩ := rank_pair x y
  refine ⟨⟨l.1.trans (add_le_add_left first e), u.1.trans (add_le_add_left second e), .trans ?_ (u.2.trans (add_le_add_left second e))⟩, ?_⟩
  · refine ((rank_onTuples ((k.symbols o a .row).map f)).trans (Weak.Action.rk_map ..)).trans_le ?_
    rw [show k.symbols o a .row = fromRows 0 1 * (Γ.act (hi + a) (hi + a) 1 * fromCols (0 : Matrix _ (Fin (n (lo + a))) K) (1 : Matrix (Fin (n (hi + a))) _ K)) by ext (_ | _) (_ | _) <;> simp [symbols]]
    exact (QuaternionForms.Mx.rk_mul_le_right ..).trans (QuaternionForms.Mx.rk_mul_le_left ..)
  rw [len_biprod]; linarith only [both, l.1, u.1]

set_option maxHeartbeats 800000 in
include true in
theorem exists_sketch {κ ν} (Λ : Lifter (𝔸 := X.self.all.axes H) (R := Kᵐᵒᵖ) T κ h (Far.Lift.numbers d).N ν L) {unit} (Φ : _ ⥤ Spaces L) [Φ.Additive] (eq : Λ.Λ = pencils (D := k.support) _ unit ⋙ Φ)
    (close : ∀ {Q : (X.self.all.axes H).Mod Kᵐᵒᵖ} {a e Y Z} {p : Pencil k.support Y (T.part (coh 0 Q) a)} {π : Z ⟶ Y}, κ.Has h Q →
      (∀ n ∈ Finset.Icc 1 (Far.Lift.numbers d).N, Transport.Frame.irreg Q (n • h + a) ≤ e) → p.IsClose π e → len Y.obj ≤ RamanujanBound.rank π.f + 2 * e → isoError (Φ.map π) ≤ 6 * e) :
    ∃ S : Sketch Γ f k Λ, ∀ {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} {s : α → β → _} (p : ∀ i, Cvx (a i).1) (q : ∀ j, Cvx (b j).1) (m : ∀ i j, s i j ∈ _),
      Grand.ParametrisedFamilies.gauge _ (Generic.matrix S.V a b fun i j => X.self.all.of (b j - a i) (s i j)).range ⊥ =
        .ofReal (RamanujanBound.rank (biproduct.matrix fun i j => (onOps _ (blur _) ⋙ Φ).map (k.even o f (p i) (q j) (m i j)))) := by
  obtain ⟨V, fin, ranks, cast⟩ := exists_spread (𝒜 := X.self.all.deg H) (C := {a | Cvx a.1}) (fun a => (onOps _ (blur _) ⋙ Φ).obj (matrices fun s => (k.symbols o a s).map f))
    (fun a b _ m => (onOps _ (blur _) ⋙ Φ).map (k.even o f a.2 b.2 (value_mem m)))
    (fun a b _ _ m n => by rw [← Functor.map_add, k.even_add o a.2 b.2 (value_mem m) (value_mem n) (map_add ..)])
    fun a b c _ _ m n l => by rw [← Functor.map_comp, k.even_mul o a.2 b.2 c.2 (value_mem m) (value_mem n) (_root_.map_mul ..) (value_mem l)]
  refine ⟨⟨V, fun p => fin ⟨_, p⟩, fun {Q} has top F => ?_⟩, fun {α β} _ _ a b s p q m => (ranks (fun i => ⟨_, p i⟩) (fun j => ⟨_, q j⟩) _ fun _ _ => of_mem ..).trans
    (by simp only [value_of (m _ _)])⟩
  obtain ⟨G, x₁, x₂, x₃, x₄⟩ := Λ
  subst eq
  let Λ : Lifter T κ h (Far.Lift.numbers d).N ν L := ⟨pencils (D := k.support) _ unit ⋙ Φ, x₁, x₂, x₃, x₄⟩
  have i (a) : Inverts k.support (T.part (coh 0 Q) a) := (pencilOf unit ((First.part T a).obj (First.rowsOf has))).inverts
  refine (cast (First.module Λ (First.rowsOf has)) (W := k.under top) (fun _ => And.left) (fun a => Φ.map (k.fall o true F a.2 (i a))) fun a b x m => ?_).imp fun u l a e reg x y =>
    (l a).trans (close has reg (k.fall_close o true F a.2 (i a) x y).1 (k.fall_close o true F a.2 (i a) x y).2)
  rw [First.module_act Λ m]
  exact (Φ.map_comp ..).symm.trans ((Φ.congr_map (k.even_fall o true unit (M := First.rowsOf has) F a.2 b.2 _ _ m)).trans (Φ.map_comp ..))

end Fits

end FormsAsCovers.Summit.Prime.Lift
