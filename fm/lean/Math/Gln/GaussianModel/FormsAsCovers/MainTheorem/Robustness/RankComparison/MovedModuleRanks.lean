import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.TwistHallCondition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Rounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.RankEnvelope
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.RelationRestriction

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory Limits GaussianFoundations GaussianFoundations.Laurent Filter Values Tests.Filtration
open QuaternionForms hiding len
open RamanujanBound (GrMod Axes len rank isoError)
open Grand.Limit (Divisors)
open Products.Rough (HasLengths ex dm hom_act pre)
open Ranks (IsRank IsFit)
open Transport.Frame (rowModuleFunctor)
open Rate.Fast (toSpaces)

variable {P K ι : Type} [Divisors P] [OpField K] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {a b : Deg H} (m : Mover X)

variable (X H K) in
abbrev GradedRightModule := GrMod (X.self.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)

variable {M M' M'' : GradedRightModule K X H}

section

variable [HasLengths M] [HasLengths M'] [HasLengths M'']

theorem onSpaces_comp (f : M ⟶ M') (g : M' ⟶ M'') : onSpaces f ≫ onSpaces g = onSpaces (f ≫ g) := (toSpaces.map_comp ..).symm

theorem onSpaces_add (f g : M ⟶ M') : onSpaces f + onSpaces g = onSpaces (f + g) := toSpaces.map_add.symm

theorem onSpaces_id {f : M ⟶ M} (e : ∀ a v, f.app a v = v) : onSpaces f = 𝟙 _ := (congrArg onSpaces (show f = 𝟙 _ by ext; exact e ..)).trans (toSpaces.map_id _)

theorem onSpaces_zero {f : M ⟶ M'} (e : ∀ a v, f.app a v = 0) : onSpaces f = 0 := (congrArg onSpaces (show f = 0 by ext; exact e ..)).trans (toSpaces.map_zero ..)

theorem dim_range_of_injective {V W : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] {f : V →ₗ[Kᵐᵒᵖ] W} (i : Function.Injective f) : dm f.range = dm (⊤ : Submodule Kᵐᵒᵖ V) := by
  rw [← Submodule.map_top, Products.Rough.length_map_of_injective i]

omit [HasLengths M] in
theorem length_le_of_injective₂ (f : M.obj a →ₗ[Kᵐᵒᵖ] M'.obj a) (i : Function.Injective f) : dm (⊤ : Submodule Kᵐᵒᵖ (M.obj a)) ≤ dm (⊤ : Submodule Kᵐᵒᵖ (M'.obj a)) :=
  (dim_range_of_injective i).ge.trans (Products.Rough.dim_submodule_mono le_top)

theorem isoError_spaces (f : M ⟶ M') (i : Function.Bijective (f.app a).hom) : isoError ((onSpaces f).app a) ≤ 0 := by
  rw [RamanujanBound.isoError_eq, len_spaces, len_spaces, rank_onSpaces, ← dim_range_of_injective i.1, LinearMap.range_eq_top.2 i.2]; linarith

def IsShort {M M' M'' : GrMod (X.self.all.deg H) (GenericFibreTheory.Rational.Spaces Kᵐᵒᵖ)} (f : M ⟶ M') (g : M' ⟶ M'') : Prop :=
  ∀ a, rank (f.app a) = len (M.obj a) ∧ rank (g.app a) = len (M''.obj a) ∧ len (M'.obj a) = len (M.obj a) + len (M''.obj a)

theorem isShort_spaces (f : M ⟶ M') (g : M' ⟶ M'') (h : ∀ a, Function.Injective (f.app a).hom ∧ Function.Exact (f.app a).hom (g.app a).hom ∧ Function.Surjective (g.app a).hom) :
    IsShort (onSpaces f) (onSpaces g) := fun a => by
  have := Products.Rough.dim_map_eq_sub_dim_inf_ker (g.app a).hom ⊤
  simp only [Submodule.map_top, top_inf_eq, (h a).2.1.linearMap_ker_eq, len_spaces, rank_onSpaces, dim_range_of_injective (h a).1, LinearMap.range_eq_top.2 (h a).2.2, true_and] at this ⊢
  linarith

end

abbrev part (A : Products.GradedSubmodules M) : GradedRightModule K X H := (Arrow.mk (Products.GradedSubmodules.incl A)).left

instance [HasLengths M] (A : Products.GradedSubmodules M) : HasLengths (part A) := fun a => inferInstanceAs (Products.Rough.Finite' K (A.1 a))

def between {A : Products.GradedSubmodules M} {B : Products.GradedSubmodules M'} (f : M ⟶ M') (l : ∀ a, ∀ v ∈ A.1 a, f.app a v ∈ B.1 a) : part A ⟶ part B :=
  ⟨fun a => ModuleCat.ofHom ((f.app a).hom.restrict (l a)), fun _ _ x => by ext v; exact Subtype.ext (hom_act f x v.1)⟩

namespace Mover

abbrev reindexSites := ModuleCat.restrictScalars.{0} (MulSemiringAction.toRingHom 𝔖 K m.γ⁻¹).op

def into (V : ModuleCat Kᵐᵒᵖ) : V →ₛₗ[(m.values (K := K)).op] m.reindexSites.obj V := ⟨.id _, fun c v => congrArg (MulOpposite.op · • v) (inv_smul_smul m.γ c.unop).symm⟩

def out (V : ModuleCat Kᵐᵒᵖ) : m.reindexSites.obj V →ₛₗ[(MulSemiringAction.toRingHom 𝔖 K m.γ⁻¹).op] V := ⟨.id _, fun _ _ => rfl⟩

theorem rk_eq {V : ModuleCat Kᵐᵒᵖ} {U W : Submodule Kᵐᵒᵖ V} {U' W' : Submodule Kᵐᵒᵖ (m.reindexSites.obj V)} (u : ∀ v, m.into V v ∈ U' ↔ v ∈ U) (w : ∀ v, m.into V v ∈ W' ↔ v ∈ W) : Rk U' W' = Rk U W :=
  le_antisymm (Link.Rk_le_semilinear (m.out V) fun v i => ⟨(u v).1 i, (w v).2⟩) (Link.Rk_le_semilinear (m.into V) fun v i => ⟨(u v).2 i, (w v).1⟩)

variable (M) in
def obj : GradedRightModule K X H := .mk' (m.reindexSites.obj <| M.obj ·) (fun a b x _ => m.reindexSites.map (M.act a b (X.self.all.of (b - a) (m.ring (X.self.all.value x)))))
  (fun _ _ _ _ p q => by rw [map_add, map_add, of_add (m.mem (value_mem p)) (m.mem (value_mem q)), map_add]; rfl)
  (fun a _ => by rw [map_one, map_one, sub_self, show X.self.all.of (0 : Deg H) 1 = 1 from of_one, M.act_one]; rfl)
  fun _ _ _ _ _ p q _ => by rw [map_mul, map_mul, ← act_of M (m.mem (value_mem p)) (m.mem (value_mem q))]; rfl

theorem act_obj {s} (k : s ∈ X.self.all.sec ↑(b - a)) : (m.obj M).act a b (X.self.all.of (b - a) s) = m.reindexSites.map (M.act a b (X.self.all.of (b - a) (m.ring s))) := by
  unfold obj; rw [GrMod.mk'_act (of_mem ..), value_of k]

def map (f : M ⟶ M') : m.obj M ⟶ m.obj M' := GrMod.homMk (m.reindexSites.map <| f.app ·) fun _ _ _ k => by unfold obj; rw [GrMod.mk'_act k, GrMod.mk'_act k]; ext v; exact hom_act f _ v

theorem rk_top : Rk (⊤ : Submodule Kᵐᵒᵖ ((m.obj M).obj a)) ⊥ = Rk (⊤ : Submodule Kᵐᵒᵖ (M.obj a)) ⊥ := m.rk_eq (fun _ => .rfl) fun _ => .rfl

instance [HasLengths M] : HasLengths (m.obj M) := fun _ => ⟨m.rk_top.trans_ne (QuaternionForms.Rk.ne_top _ _)⟩

theorem of_rows {G : Weak.Degrees H} {n j} {R : Weak.Rows K G n X.self.all.sec} (h : R.IsRowMatrixModel M j) : ∃ j, (m.rows R).IsRowMatrixModel (m.obj M) j := by
  let e (a) : (m.obj M).obj a →ₗ[Kᵐᵒᵖ] Fin (n a) → K := ⟨(push m.values).toAddHom.comp (j a).toAddHom, fun c v => (congrArg (push m.values) ((j a).map_smul _ (m.out _ v))).trans
    (funext fun i => (smul_mul' m.γ (j a v i) _).trans (congrArg (m.γ • j a v i * ·) (smul_inv_smul m.γ c.unop)))⟩
  refine ⟨e, fun g => ?_, fun p q k v => by rw [act_obj m k]; exact (push_mulVec ..).symm.trans (congrArg _ (h.comm p q (m.mem k) v))⟩
  rw [rows_act, map_one]
  exact {
    ker := (m.rk_eq (U := (j _).ker) (W := ⊥) (fun v => smul_eq_zero_iff_eq m.γ (x := j _ v)) fun _ => .rfl).trans (h.shows g).ker
    fix v := (push_mulVec ..).symm.trans (congrArg _ ((h.shows g).fix v))
    dense := le_zero_iff.1 (le_trans (Link.Rk_le_semilinear (U' := Mx.img (R.act _ _ 1)) (V' := (j _).range) (push (MulSemiringAction.toRingHom 𝔖 K m.γ⁻¹)) fun w ⟨v, k⟩ =>
      ⟨⟨m.γ⁻¹ • v, (eq_inv_smul_iff (g := m.γ) (b := w)).2 ((push_mulVec m.values ..).trans ((congrArg _ (smul_inv_smul m.γ v)).trans k))⟩,
        .imp fun _ => (eq_inv_smul_iff (g := m.γ) (b := w)).1⟩) (h.shows g).dense.le) }

def moved : GrMod (X.self.all.deg H) (GenericFibreTheory.Rational.Spaces Kᵐᵒᵖ) ⥤ GrMod (X.self.all.deg H) (GenericFibreTheory.Rational.Spaces Kᵐᵒᵖ) where
  obj M := spaces (m.obj ((rowModuleFunctor _ _).obj M))
  map f := onSpaces (m.map ((rowModuleFunctor _ _).map f))
  map_id _ := onSpaces_id fun _ _ => by rw [CategoryTheory.Functor.map_id]; rfl
  map_comp _ _ := by rw [onSpaces_comp, Functor.map_comp]; rfl

instance : (m.moved (K := K) (H := H)).Additive := ⟨by intros; dsimp only [moved]; rw [onSpaces_add]; exact congrArg (onSpaces <| m.map ·) (rowModuleFunctor _ _).map_add⟩

theorem len_obj [HasLengths M] : len ((spaces (m.obj M)).obj a) = dm (⊤ : Submodule Kᵐᵒᵖ (M.obj a)) := len_spaces.trans (congrArg ENNReal.toReal m.rk_top)

theorem rank_map [HasLengths M] [HasLengths M'] (f : M ⟶ M') : rank ((onSpaces (m.map f)).app a) = dm (f.app a).hom.range :=
  (rank_onSpaces _).trans (congrArg ENNReal.toReal (m.rk_eq (fun _ => .rfl) fun _ => .rfl))

theorem len_moved (M) : len (((m.moved (K := K)).obj M).obj a) = len (M.obj a) := m.len_obj.trans (Products.Rough.length_top_rowModule ..)

theorem rank_moved {M M'} (f : M ⟶ M') : rank (((m.moved (K := K)).map f).app a) = rank (f.app a) :=
  (m.rank_map _).trans ((congrArg ENNReal.toReal ((Sub.erank_eq _).symm.trans (Transport.Frame.erank_points (f.app a)))).trans (ENNReal.toReal_ofReal (RamanujanBound.rank_nonneg _)))

end Mover

variable {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → Summit.Near.EvenSiteBaseChange X.self} {h : ∀ i, Deg (H i)} {am : ∀ i, Transport.IsAmple (X.self.all.rich (H i)) (h i)}
  {κ : ∀ i, Ranks.Kind (X.self.all.deg (H i))} {N : ℕ} {σ : Ground H 𝕋 → ℝ} (r : IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (κ i)) N σ) (unit : ∀ i, (κ i).unit = ∅)
include r unit

local notation "Fit" => IsFit 𝒰 (L := fun i => stage (𝕋 i) (am i) (κ i)) N

omit r in
theorem fit_of_length_le {M M' : Ground H 𝕋} (u : Fit M) (l : ∀ᶠ i in 𝒰, ∀ a, len ((M' i).obj a) ≤ len ((M i).obj a)) : Fit M' :=
  u.imp fun _ k => (k.and l).mono fun i k n m => ⟨(k.2 _).trans (k.1 n m).1, fun _ y => ((unit i).le y).elim⟩

theorem rank_short {M M' M'' : Ground H 𝕋} (f : ∀ i, M i ⟶ M' i) (g : ∀ i, M' i ⟶ M'' i) (z : ∀ i, f i ≫ g i = 0) (u : Fit M') (s : ∀ᶠ i in 𝒰, IsShort (f i) (g i)) : σ M' ≤ σ M + σ M'' := by
  have t i := RamanujanBound.shortExact_kernel (factorThruImage (g i))
  have im := fit_of_length_le (M' := fun i => Limits.image (g i)) unit u (.of_forall fun i a => by simp [Ranks.len_short (t i) a])
  let j (i) := kernel.lift (factorThruImage (g i)) (f i) (zero_of_comp_mono (image.ι _) (by simp [z]))
  rw [rank_congr r j (fit_of_length_le unit u (s.mono fun _ s a => by simp [(s a).2.2])) (fit_of_length_le unit u (.of_forall fun i a => by simp [Ranks.len_short (t i) a])),
    ← rank_congr r (image.ι <| g ·) im (fit_of_length_le unit u (s.mono fun _ s a => by simp [(s a).2.2]))]
  · exact r.ext (.of_forall t) u im
  all_goals refine s.mono fun i s n _ => ?_; rw [RamanujanBound.isoError_eq]; generalize n • (stage (𝕋 i) (am i) (κ i)).h = a
  · rw [RamanujanBound.rank_of_mono, Ranks.len_image_obj]; linarith [(s a).2.1]
  have := RamanujanBound.rank_comp_le_left ((j i).app a) (GrMod.Hom.app (kernel.ι (factorThruImage (g i))) a)
  rw [← GrMod.comp_app, kernel.lift_ι] at this
  linarith [s a, Ranks.len_short (t i) a, Ranks.len_image_obj (g i) a]

theorem Mover.isRank : IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (κ i)) N fun M => σ (m.moved.obj <| M ·) := by
  have fit {M} (f : Fit M) : Fit (m.moved.obj <| M ·) := isFit_of_le unit f f fun _ _ => (m.len_moved _).trans_le (by simp)
  refine ⟨fun {T} t u _ => ?_, fun {M M'} u v => ?_, fun f u v l => r.near (m.moved.map <| f ·) (fit u) (fit v) (by simpa only [RamanujanBound.isoError_eq, len_moved, rank_moved] using l)⟩
  · refine rank_short r unit _ _ (fun i => ((T i).map m.moved).zero) (fit u) (t.mono fun i t a => ?_)
    have s := Ranks.shortExact_app t a
    simp only [ShortComplex.map, len_moved, rank_moved]
    exact ⟨(RamanujanBound.mono_iff_rank _).1 s.mono_f, (RamanujanBound.epi_iff_rank _).1 s.epi_g, Ranks.len_short t a⟩
  have _ i := preservesBinaryBiproducts_of_preservesBiproducts (m.moved (K := (𝕋 i).base.C) (H := H i))
  exact (rank_congr r (fun i => (m.moved.mapBiprod (M i) (M' i)).hom) (fit (isFit_of_le unit u v fun _ _ => (Ranks.len_sum ..).le))
    (isFit_of_le unit (fit u) (fit v) fun _ _ => (Ranks.len_sum ..).le) (.of_forall fun _ _ _ => (RamanujanBound.isoError_of_isIso _).le)).trans (r.sum (fit u) (fit v))

set_option maxHeartbeats 800000 in
theorem rank_triangular {M M' : ∀ i, GradedRightModule (𝕋 i).base.C X (H i)} [∀ i, HasLengths (M i)] [∀ i, HasLengths (M' i)] (j : ∀ i a, (M i).obj a ≃ₗ[(𝕋 i).base.Cᵐᵒᵖ] (M' i).obj a) {n}
    (e : ℕ → ∀ i, M' i ⟶ M' i) (flag : ∀ i a, IsFlag n fun k => (((e k i).app a).hom : Module.End ..)) (fit : Fit (spaces <| M' ·))
    (same : ∀ k i a b x v, (e k i).app a (j i a v) = 0 → (e (k + 1) i).app b (j i b ((M i).act a b x v)) = (e (k + 1) i).app b ((M' i).act a b x (j i a v))) :
    σ (spaces <| M ·) ≤ σ (spaces <| M' ·) := by
  have mul (i a) := (flag i a).apply
  let A (k i) : Products.GradedSubmodules (M i) := ⟨fun a => ((e k i).app a).hom.ker.comap (j i a).1, fun a b x v (z : (e k i).app a (j i a v) = 0) => by
    simpa [mul, hom_act, z] using congrArg ((e k i).app b) (same k i a b x v z)⟩
  let B (k i) := pre (e k i) ⊥
  let D (k i) := B k i ⊓ pre (e (k + 1) i - 𝟙 _) ⊥
  have b (S : ∀ i, Products.GradedSubmodules (M' i)) : Fit (fun i => spaces (part (S i))) := isFit_of_le unit fit fit fun _ _ =>
    le_add_of_le_of_nonneg (by rw [len_spaces, len_spaces]; exact length_le_of_injective₂ _ (Submodule.injective_subtype _)) (by simp)
  have a (S : ∀ i, Products.GradedSubmodules (M i)) : Fit (fun i => spaces (part (S i))) := isFit_of_le unit fit fit fun i a =>
    le_add_of_le_of_nonneg (by rw [len_spaces, len_spaces]; exact length_le_of_injective₂ ((j i a).1 ∘ₗ Submodule.subtype _) ((j i a).injective.comp Subtype.val_injective)) (by simp)
  have all : Fit (spaces <| M ·) := isFit_of_le unit fit fit fun i a => le_add_of_le_of_nonneg (by rw [len_spaces, len_spaces]; exact length_le_of_injective₂ (j i a).1 (j i a).injective) (by simp)
  have step (k) : σ (fun i => spaces (part (A k i))) - σ (fun i => spaces (part (B k i))) ≤ σ (fun i => spaces (part (A (k + 1) i))) - σ fun i => spaces (part (B (k + 1) i)) := by
    have down {i a v} (z : (e (k + 1) i).app a v = 0) : (e k i).app a v = 0 := by simpa [mul] using congrArg ((e k i).app a) z
    let f (i) : (part (A (k + 1) i)) ⟶ (part (A k i)) := between (𝟙 _) fun _ _ => down
    let g (i) : (part (A k i)) ⟶ (part (D k i)) := ⟨fun a => ModuleCat.ofHom ((((e (k + 1) i).app a).hom ∘ₗ (j i a).1).restrict fun v z =>
      ⟨(mul ..).trans (by simpa using! z), sub_eq_zero.2 ((mul ..).trans (by simp))⟩), fun a b x => by ext v; exact Subtype.ext ((same k i a b x v.1 v.2).trans (hom_act ..))⟩
    have z (i a v) : (f i ≫ g i).app a v = 0 := Subtype.ext v.2
    have ext := rank_short r unit _ _ (fun i => (onSpaces_comp (f i) (g i)).trans (onSpaces_zero (z i))) (a _) (.of_forall fun i => isShort_spaces _ _ fun a =>
      ⟨fun _ _ e => Subtype.ext congr($e.1), fun v => ⟨fun e => ⟨⟨v.1, congr($e.1)⟩, rfl⟩, fun ⟨_, e⟩ => e ▸ z ..⟩, fun v =>
        ⟨⟨(j i a).symm v.1, by simpa [A] using! v.2.1⟩, Subtype.ext ((congrArg _ ((j i a).apply_symm_apply _)).trans (sub_eq_zero.1 v.2.2))⟩⟩)
    let p (i) : (part (B k i)) ⟶ (part (B (k + 1) i)) := between (𝟙 (M' i) - e (k + 1) i) fun a v _ => show (e (k + 1) i).app a (v - (e (k + 1) i).app a v) = 0 by simp [mul]
    let q (i) : (part (B k i)) ⟶ (part (D k i)) := between (e (k + 1) i) fun a v z => ⟨(mul ..).trans (by simpa using! z), sub_eq_zero.2 ((mul ..).trans (by simp))⟩
    have sum := Subs.rank_sum r (b (B (k + 1))) (b (D k)) (b (B k)) fun i => ⟨biprod.lift (onSpaces (p i)) (onSpaces (q i)),
      biprod.desc (onSpaces (between (𝟙 _) fun _ _ => down)) (onSpaces (between (𝟙 _) fun _ _ => And.left)), by
        rw [biprod.lift_desc, onSpaces_comp, onSpaces_comp, onSpaces_add]; exact onSpaces_id fun _ _ => Subtype.ext (sub_add_cancel ..), by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
          simp only [Category.assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_fst, biprod.lift_snd, Category.comp_id, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd] <;>
          refine (onSpaces_comp _ _).trans ?_
        exacts [onSpaces_id (M := part (B (k + 1) i)) fun _ v => Subtype.ext (sub_eq_self.2 v.2), onSpaces_zero fun _ v => Subtype.ext v.2,
          onSpaces_zero fun _ v => Subtype.ext (sub_eq_zero.2 (sub_eq_zero.1 v.2.2).symm), onSpaces_id fun _ v => Subtype.ext (sub_eq_zero.1 v.2.2)]⟩
    linarith only [ext, sum]
  have chain := monotone_nat_of_le_succ step n.zero_le
  have zero (i a v) : (e 0 i).app a v = 0 := LinearMap.congr_fun (flag i a).zero v
  have last (i a v) : (e n i).app a v = v := LinearMap.congr_fun (flag i a).last v
  rwa [rank_congr r (fun i => onSpaces (M := part (A 0 i)) (Products.GradedSubmodules.incl (A 0 i))) (a _) all (.of_forall fun _ _ _ => isoError_spaces _ ⟨Subtype.val_injective, fun v => ⟨⟨v, zero ..⟩, rfl⟩⟩),
    rank_congr r (fun i => onSpaces (M := part (B 0 i)) (Products.GradedSubmodules.incl (B 0 i))) (b _) fit (.of_forall fun _ _ _ => isoError_spaces _ ⟨Subtype.val_injective, fun v => ⟨⟨v, zero ..⟩, rfl⟩⟩),
    rank_congr r (fun i => onSpaces 0) (a (A n)) (b (B n)) (.of_forall fun i _ _ => isoError_spaces _ ⟨(injective_iff_map_eq_zero _).2 fun v _ =>
      Subtype.ext ((j i _).map_eq_zero_iff.1 ((last ..).symm.trans v.2)), fun v => ⟨0, Subtype.ext (Eq.trans (Eq.symm v.2) (last ..))⟩⟩), sub_self, sub_nonpos] at chain

end FormsAsCovers.Summit.Robustness.Compare
