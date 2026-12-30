import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.NearlyRegularQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.KoszulHomology
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.GaugedSpaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.EvenSites

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Filter Finset
open GenericFibreTheory.Rational hiding pre
open GaussianFoundations.Laurent (OpField)
open Grand.Limit (Divisors)
open Products.Rough (ex dm Finite' HasLengths pre ex_map ex_eq ex_of_le ex_mono ex_triangle ex_nonneg)
open Ranks (Stage IsRank IsFit len_short len_sum)

section
variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K]
  {M M' M'' : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {A C : Products.GradedSubmodules M} {A' C' : Products.GradedSubmodules M'} {A'' C'' : Products.GradedSubmodules M''} {a : G}

variable (M M') in
abbrev pair : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ) where
  obj a := .of _ (M.obj a × M'.obj a)
  act a b := .mk' (fun x => ModuleCat.ofHom ((M.act a b x).hom.prodMap (M'.act a b x).hom)) fun _ _ => by simp only [map_add]; rfl
  act_of_ne m h := by ext <;> simp [M.act_of_ne m h, M'.act_of_ne m h]
  act_one _ := by ext <;> simp
  act_mul c y m h := by ext <;> simp [M.act_mul c y m h, M'.act_mul c y m h]

def first : pair M M' ⟶ M := ⟨fun _ => ModuleCat.ofHom (.fst ..), fun _ _ _ => rfl⟩

def second : pair M M' ⟶ M' := ⟨fun _ => ModuleCat.ofHom (.snd ..), fun _ _ _ => rfl⟩

def toPair (f : M'' ⟶ M) (g : M'' ⟶ M') : M'' ⟶ pair M M' := ⟨fun a => ModuleCat.ofHom (.prod (f.app a).hom (g.app a).hom), fun _ _ x =>
  ModuleCat.hom_ext (LinearMap.ext fun v => Prod.ext (Products.Rough.hom_act f x v) (Products.Rough.hom_act g x v))⟩

def stepMap (f : M ⟶ M') (top : A ≤ pre f A') (bot : C ≤ pre f C') : Products.GradedSubmodules.step C A ⟶ Products.GradedSubmodules.step C' A' :=
  ⟨fun a => ModuleCat.ofHom ((Submodule.mapQ _ _ (f.app a).hom (bot a)).restrict fun _ ⟨_, m, e⟩ => ⟨_, top a m, e ▸ rfl⟩), fun a b x => by
    ext ⟨_, v, -, rfl⟩; exact congrArg (C'.1 b).mkQ (Products.Rough.hom_act f x v)⟩

variable [HasLengths M] [HasLengths M'] [HasLengths M'']

variable (A C) in
def sp : GrMod 𝒜 (Spaces Kᵐᵒᵖ) := Rate.Fast.toSpaces.obj ⟨Products.GradedSubmodules.step C A, fun _ => QuaternionForms.Rk.ne_top _ _⟩

omit [HasLengths M] in
theorem dm_map_mkQ (U : Submodule Kᵐᵒᵖ (M.obj a)) : dm (U.map (C.1 a).mkQ) = ex U (C.1 a) := by rw [dm, ex_map, Submodule.comap_bot, Submodule.ker_mkQ]

theorem len_sp_obj_eq_ex : len ((sp A C).obj a) = ex (A.1 a) (C.1 a) := (Rate.Fast.len_toSpaces ..).trans ((Products.Rough.length_top_subtype _).trans (dm_map_mkQ _))

def spMap (f : M ⟶ M') (top : A ≤ pre f A') (bot : C ≤ pre f C') : sp A C ⟶ sp A' C' := Rate.Fast.toSpaces.map ⟨stepMap f top bot⟩

variable {f : M ⟶ M'} {top : A ≤ pre f A'} {bot : C ≤ pre f C'}

theorem rank_spMap : rank ((spMap f top bot).app a) = ex ((A.1 a).map (f.app a).hom) (C'.1 a) := by
  refine (Rate.Fast.rank_toSpaces ..).trans (.trans ?_ (dm_map_mkQ _))
  rw [Sub.erank_eq]
  refine (Products.Rough.length_map_of_injective (Submodule.injective_subtype _) _).symm.trans (congrArg dm (le_antisymm ?_ ?_))
  · rintro _ ⟨_, ⟨⟨_, v, m, rfl⟩, rfl⟩, rfl⟩; exact ⟨_, ⟨v, m, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨_, ⟨⟨_, v, m, rfl⟩, rfl⟩, rfl⟩

theorem spMap_zero {g : M' ⟶ M''} {t : A' ≤ pre g A''} {b : C' ≤ pre g C''} (z : A ≤ pre f (pre g C'')) : spMap f top bot ≫ spMap g t b = 0 := GrMod.hom_ext fun a =>
  ObjectProperty.hom_ext _ <| ((toQuot _).map_comp ..).symm.trans <| .trans (congrArg _ (by ext ⟨_, v, m, rfl⟩; exact Subtype.ext ((Submodule.Quotient.mk_eq_zero (C''.1 a)).2 (z a m)))) ((toQuot _).map_zero ..)

theorem spMap_id {g : M' ⟶ M} {t : A' ≤ pre g A} {b : C' ≤ pre g C} (e : f ≫ g = 𝟙 _) : spMap f top bot ≫ spMap g t b = 𝟙 _ := GrMod.hom_ext fun a =>
  ObjectProperty.hom_ext _ <| ((toQuot _).map_comp ..).symm.trans <| .trans (congrArg _ (by ext ⟨_, v, m, rfl⟩; exact Subtype.ext (congrArg (fun u : M ⟶ M => (C.1 a).mkQ (u.app a v)) e))) ((toQuot _).map_id _)

end

section
variable {ι : Type} {𝒰 : Ultrafilter ι} {r N : ℕ} {L : ι → Stage r} {σ : (∀ i, (L i).Mod) → ℝ} {M M' M'' : ∀ i, (L i).Mod} {ε : ℝ} (h : IsRank 𝒰 N σ)
include h

theorem eventually_near (f : ∀ i, M i ⟶ M' i) (u : IsFit 𝒰 N M) (v : IsFit 𝒰 N M') (p : 0 < ε) :
    ∀ᶠ i in 𝒰, |σ M - σ M'| ≤ N * ∑ n ∈ Icc 1 N, isoError ((f i).app (n • (L i).h)) + ε := by
  obtain rfl | z := N.eq_zero_or_pos
  · exact .of_forall fun _ => (h.near (η := 0) f u v (by simp)).trans (by simpa using p.le)
  refine (𝒰.em _).resolve_right fun k => (h.near f u v (k.mono fun i k => (le_div_iff₀' (Nat.cast_pos.2 z)).2 (le_sub_iff_add_le.2 (le_of_not_ge k)))).not_gt ?_
  rw [mul_div_cancel₀ _ (by positivity)]; linarith

theorem rank_congr (f : ∀ i, M i ⟶ M' i) (u : IsFit 𝒰 N M) (v : IsFit 𝒰 N M') (l : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, isoError ((f i).app (n • (L i).h)) ≤ 0) : σ M = σ M' := by
  simpa [sub_eq_zero] using h.near f u v (l.mono fun _ => sum_nonpos)

variable (unit : ∀ i, (L i).κ.unit = ∅)
include unit

omit h in
theorem isFit_of_le (u : IsFit 𝒰 N M) (v : IsFit 𝒰 N M') (l : ∀ i a, len ((M'' i).obj a) ≤ len ((M i).obj a) + len ((M' i).obj a)) : IsFit 𝒰 N M'' :=
  let ⟨_, u⟩ := u; let ⟨_, v⟩ := v
  ⟨_, (u.and v).mono fun i k n m => ⟨(l i _).trans (add_le_add (k.1 n m).1 (k.2 n m).1), fun _ m => (unit i ▸ m).elim⟩⟩

theorem rank_le_add (f : ∀ i, M' i ⟶ M i) (g : ∀ i, M i ⟶ M'' i) (z : ∀ i, f i ≫ g i = 0) (u : IsFit 𝒰 N M) (x : ∀ i a, rank ((f i).app a) = len ((M' i).obj a))
    (y : ∀ i a, rank ((g i).app a) = len ((M'' i).obj a)) (e : ∀ i a, len ((M i).obj a) = len ((M' i).obj a) + len ((M'' i).obj a)) : σ M ≤ σ M' + σ M'' := by
  have t i := shortExact_kernel (factorThruImage (g i))
  have im i a := (Ranks.len_image_obj (g i) a).trans (y i a)
  have ker i a : len ((kernel (factorThruImage (g i))).obj a) = len ((M' i).obj a) := by linarith only [len_short (t i) a, im i a, e i a]
  have fit {T : ∀ i, (L i).Mod} (l : ∀ i a, len ((T i).obj a) ∈ [len ((M' i).obj a), len ((M'' i).obj a)]) : IsFit 𝒰 N T := isFit_of_le unit u u fun i a => by
    have := len_nonneg ((M' i).obj a); have := len_nonneg ((M'' i).obj a); have := l i a; have := e i a; grind
  rw [rank_congr h (fun i => kernel.lift (factorThruImage (g i)) (f i) (zero_of_comp_mono (image.ι _) (by simp [z]))) (fit (by simp)) (fit (by simp [ker])),
    ← rank_congr h (fun i => image.ι (g i)) (fit (by simp [im])) (fit (by simp))]
  · exact h.ext (.of_forall t) u (fit (by simp [im]))
  all_goals refine .of_forall fun i n _ => ?_
  · rw [isoError_eq, rank_of_mono, im]; linarith
  · rw [isoError_eq, ← rank_comp_mono _ ((kernel.ι (factorThruImage (g i))).app _), ← GrMod.comp_app, kernel.lift_ι, x, ker]; linarith

end

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d}

abbrev own {Y : X.Over} {H} {h : Deg H} (am : IsAmple (Y.all.rich H) h) (κ : Ranks.Kind (Y.all.deg H)) : Stage d := ⟨⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩, Frame.moves Y H, h, am, κ⟩

structure ModuleRankFunction (𝒰 : Ultrafilter ι) (Y : ι → X.Over) (H : ι → (convex P).Convex) where
  {h : ∀ i, Deg (H i)}
  am (i : ι) : IsAmple ((Y i).all.rich (H i)) (h i)
  κ (i : ι) : Ranks.Kind ((Y i).all.deg (H i))
  N : ℕ
  σ : (∀ i, (own (am i) (κ i)).Mod) → ℝ
  rank : IsRank 𝒰 N σ
  unit (i : ι) : (κ i).unit = ∅

namespace ModuleRankFunction
variable {𝒰 : Ultrafilter ι} {Y : ι → X.Over} {H : ι → (convex P).Convex} (μ : ModuleRankFunction 𝒰 Y H)

abbrev start (i : ι) := (d + 1) • μ.h i

abbrev row (i : ι) (n : ℕ) := n • μ.h i + μ.start i

def total (i : ι) (f : Deg (H i) → ℝ) : ℝ := ∑ n ∈ Icc 1 μ.N, f (μ.row i n)

structure Mod where
  M (i : ι) : (Y i).Mod (H i)
  [finite : ∀ i, HasLengths (M i)]
  bounded : ∃ m, ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 μ.N, dm (⊤ : Submodule (Y i).Cᵐᵒᵖ ((M i).obj (μ.row i n))) ≤ m

attribute [instance] Mod.finite

namespace Mod
variable {μ} (E F : μ.Mod)

abbrev prod : μ.Mod := ⟨fun i => pair (E.M i) (F.M i), let ⟨_, u⟩ := E.bounded; let ⟨_, v⟩ := F.bounded
  ⟨_, (u.and v).mono fun i k n m => le_trans (by
    rw [dm, ← Submodule.prod_top, ← Submodule.prod_bot]; exact (congrArg ENNReal.toReal (QuaternionForms.Rk.prod ..)).trans_le ENNReal.toReal_add_le) (add_le_add (k.1 n m) (k.2 n m))⟩⟩

abbrev Part := ∀ i, Products.GradedSubmodules (E.M i)

variable {E F} (A C : E.Part) (A' C' : F.Part) {ε : ℝ}

def mod (i : ι) : (own (μ.am i) (μ.κ i)).Mod := (GrMod.twistF _ _ (μ.start i)).obj (sp (A i) (C i))

def value : ℝ := μ.σ (mod A C)

def length (i : ι) : ℝ := μ.total i fun a => ex ((A i).1 a) ((C i).1 a)

theorem len_mod (i a) : len ((mod A C i).obj a) = ex ((A i).1 (a + μ.start i)) ((C i).1 _) := len_sp_obj_eq_ex

theorem isFit : IsFit 𝒰 μ.N (mod A C) := E.bounded.imp fun _ k => k.mono fun i k n m =>
  ⟨(len_mod ..).trans_le ((ex_mono le_top bot_le).trans (k n m)), fun _ m => (μ.unit i ▸ m).elim⟩

variable {A C A' C'}

def arrow (f : ∀ i, E.M i ⟶ F.M i) (top : ∀ i, A i ≤ pre (f i) (A' i)) (bot : ∀ i, C i ≤ pre (f i) (C' i)) (i) : mod A C i ⟶ mod A' C' i :=
  (GrMod.twistF _ _ _).map (spMap (f i) (top i) (bot i))

section
variable {f : ∀ i, E.M i ⟶ F.M i} {top : ∀ i, A i ≤ pre (f i) (A' i)} {bot : ∀ i, C i ≤ pre (f i) (C' i)} {i : ι}

theorem rank_arrow (a : Deg (H i)) : RamanujanBound.rank ((arrow f top bot i).app a) = ex ((A i).1 (a + μ.start i)) ((pre (f i) (C' i)).1 (a + μ.start i)) :=
  (rank_spMap (f := f i) (top := top i) (bot := bot i) (a := a + μ.start i)).trans (ex_map ..)

theorem error_arrow (a : Deg (H i)) : isoError ((arrow f top bot i).app a) = letI b := a + μ.start i
    ex ((A i).1 b) ((C i).1 b) + ex ((A' i).1 b) ((C' i).1 b) - 2 * ex ((A i).1 b) ((pre (f i) (C' i)).1 b) := by rw [isoError_eq, len_mod, len_mod, rank_arrow]

theorem arrow_zero {G : μ.Mod} {B D : G.Part} {g : ∀ i, F.M i ⟶ G.M i} {t : ∀ i, A' i ≤ pre (g i) (B i)} {b : ∀ i, C' i ≤ pre (g i) (D i)} (z : A i ≤ pre (f i) (pre (g i) (D i))) :
    arrow f top bot i ≫ arrow g t b i = 0 := (GrMod.twistF _ _ (μ.start i)).congr_map (spMap_zero (top := top i) (bot := bot i) (t := t i) (b := b i) z)

theorem arrow_id {g : ∀ i, F.M i ⟶ E.M i} {t : ∀ i, A' i ≤ pre (g i) (A i)} {b : ∀ i, C' i ≤ pre (g i) (C i)} (e : f i ≫ g i = 𝟙 _) : arrow f top bot i ≫ arrow g t b i = 𝟙 _ :=
  (GrMod.twistF _ _ (μ.start i)).congr_map (spMap_id (top := top i) (bot := bot i) (t := t i) (b := b i) e)

end

theorem near (f : ∀ i, E.M i ⟶ F.M i) (top : ∀ i, A i ≤ pre (f i) (A' i)) (bot : ∀ i, C i ≤ pre (f i) (C' i)) (p : 0 < ε) :
    ∀ᶠ i in 𝒰, |value A C - value A' C'| ≤ μ.N * (length A C i + length A' C' i - 2 * length A (fun i => pre (f i) (C' i)) i) + ε := by
  refine (eventually_near μ.rank (arrow f top bot) (isFit ..) (isFit ..) p).mono fun i l => l.trans_eq ?_
  rw [sum_congr rfl fun n _ => error_arrow (f := f) (top := top) (bot := bot) (i := i) (n • μ.h i)]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]; rfl

theorem chain {B} (l : C ≤ B) (k : B ≤ A) : value A C ≤ value B C + value A B :=
  rank_le_add μ.rank μ.unit (arrow (A := B) (C := C) (A' := A) (C' := C) (fun _ => 𝟙 _) k fun _ => le_rfl) (arrow (A' := A) (C' := B) (fun _ => 𝟙 _) (fun _ => le_rfl) l)
    (fun _ => arrow_zero (by exact le_rfl)) (isFit ..) (fun i a => (rank_arrow a).trans (len_mod B C i a).symm) (fun i a => (rank_arrow a).trans (len_mod A B i a).symm) fun i a => by
      rw [len_mod, len_mod, len_mod, ex_of_le (l i _), ex_of_le (k i _), ex_of_le (l.trans k i _)]; ring

theorem congr {B D : E.Part} (e : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 μ.N, (A i).1 (μ.row i n) = (B i).1 _ ∧ (C i).1 (μ.row i n) = (D i).1 _) : value A C = value B D := by
  have key {A C B D : E.Part} (l : A ≤ B) (k : C ≤ D) (e : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 μ.N, (A i).1 (μ.row i n) = (B i).1 _ ∧ (C i).1 (μ.row i n) = (D i).1 _) : value A C = value B D :=
    rank_congr μ.rank (arrow (fun _ => 𝟙 _) (fun i => show _ ≤ pre (𝟙 _) (B i) from l i) fun i => show _ ≤ pre (𝟙 _) (D i) from k i) (isFit ..) (isFit ..) <| e.mono fun i e n m =>
      (error_arrow _).trans_le (show ex ((A i).1 (μ.row i n)) ((C i).1 _) + ex ((B i).1 (μ.row i n)) ((D i).1 _) - 2 * ex ((A i).1 (μ.row i n)) ((D i).1 _) ≤ 0 by
        rw [(e n m).1, (e n m).2]; linarith only)
  exact (key (A := A ⊓ B) (C := C ⊓ D) inf_le_left inf_le_left (e.mono fun _ e n m => (e n m).imp (inf_of_le_left ·.le) (inf_of_le_left ·.le))).symm.trans
    (key inf_le_right inf_le_right (e.mono fun _ e n m => (e n m).imp (inf_of_le_right ·.ge) (inf_of_le_right ·.ge)))

theorem value_prod : value (E := E.prod F) (fun i => pre first (A i) ⊓ pre second (A' i)) (fun i => pre first (C i) ⊓ pre second (C' i)) = value A C + value A' C' := by
  let S (A : E.Part) (A' : F.Part) : (E.prod F).Part := fun i => pre first (A i) ⊓ pre second (A' i)
  let f i := biprod.lift (arrow (A := S A A') (C := S C C') (A' := A) (C' := C) (fun _ => first) (fun _ => inf_le_left) (fun _ => inf_le_left) i)
    (arrow (A := S A A') (C := S C C') (A' := A') (C' := C') (fun _ => second) (fun _ => inf_le_right) (fun _ => inf_le_right) i)
  refine (rank_congr μ.rank f (isFit ..) (isFit_of_le μ.unit (isFit A C) (isFit A' C') fun _ _ => (len_sum ..).le) (.of_forall fun i n _ => ?_)).trans (μ.rank.sum (isFit ..) (isFit ..))
  have : Epi (f i) := epi_of_epi_fac (h := 𝟙 _) (f := biprod.desc
      (arrow (A' := S A A') (C' := S C C') (fun _ => toPair (𝟙 _) 0) (fun _ _ _ m => ⟨m, zero_mem ((A' _).1 _)⟩) (fun _ _ _ m => ⟨m, zero_mem ((C' _).1 _)⟩) i)
      (arrow (A' := S A A') (C' := S C C') (fun _ => toPair 0 (𝟙 _)) (fun _ _ _ m => ⟨zero_mem ((A _).1 _), m⟩) (fun _ _ _ m => ⟨zero_mem ((C _).1 _), m⟩) i)) <| by
    refine biprod.hom_ext' _ _ (biprod.hom_ext _ _ ?_ ?_) (biprod.hom_ext _ _ ?_ ?_) <;>
      simp only [f, biprod.inl_desc_assoc, biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, biprod.lift_snd, Category.id_comp, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd]
    exacts [arrow_id (by rfl), arrow_zero (by exact fun _ _ _ => zero_mem ((C' i).1 _)), arrow_zero (by exact fun _ _ _ => zero_mem ((C i).1 _)), arrow_id (by rfl)]
  have a : ex ((S A A' i).1 (μ.row i n)) ((S C C' i).1 _) ≤ ex ((A i).1 (μ.row i n)) ((C i).1 _) + ex ((A' i).1 (μ.row i n)) ((C' i).1 _) :=
    (congrArg ENNReal.toReal (QuaternionForms.Rk.prod ..)).trans_le ENNReal.toReal_add_le
  rw [isoError_eq, rank_of_epi, len_sum, len_mod, len_mod, len_mod]; linarith only [a]

variable (A C) in
theorem value_le (p : 0 < ε) : ∀ᶠ i in 𝒰, value A C ≤ 3 * μ.N * length A C i + ε := by
  filter_upwards [eventually_near μ.rank (fun i => (biprod.fst : mod A C i ⊞ mod A C i ⟶ _)) (isFit_of_le μ.unit (isFit A C) (isFit A C) fun _ _ => (len_sum ..).le) (isFit ..) p] with i l
  simp only [μ.rank.sum (isFit A C) (isFit A C), isoError_eq, rank_of_epi, len_sum, len_mod, two_mul, add_sub_cancel_left] at l
  rw [sum_congr rfl fun n _ => len_mod A C i (n • μ.h i)] at l
  have : 0 ≤ μ.N * length A C i := mul_nonneg μ.N.cast_nonneg (by unfold length total; exact sum_nonneg fun _ _ => ex_nonneg ..)
  linarith only [this, show value A C ≤ μ.N * length A C i + ε from le_of_abs_le l]

variable (A C C') in
theorem le_of_rel (T : (E.prod F).Part) (p : 0 < ε) : ∀ᶠ i in 𝒰, value A C + μ.N * length A C i ≤ value ⊤ C' + μ.N * length ⊤ C' i +
    2 * μ.N * μ.total i (fun a => ex ((A i).1 a) (((T i).1 a).map (.fst ..)) + ex ((T i ⊓ pre second (C' i)).1 a) ((pre first (C i)).1 a)) + ε := by
  let S : (E.prod F).Part := fun i => T i ⊓ pre first (A i)
  let S' : (E.prod F).Part := fun i => pre second (C' i) ⊓ pre first (C i)
  filter_upwards [near (A := S) (C := S') (A' := A) (C' := C) (fun _ => first) (fun _ => inf_le_right) (fun _ => inf_le_right) (half_pos p),
    near (A := S) (C := S') (A' := ⊤) (C' := C') (fun _ => second) (fun _ _ => le_top) (fun _ => inf_le_left) (half_pos p)] with i u v
  suffices length A C i + length S S' i ≤ length S (fun i => pre first (C i)) i + length S (fun i => pre second (C' i)) i + μ.total i _ by
    linarith only [abs_le.1 u, abs_le.1 v, mul_le_mul_of_nonneg_left (show _ ≤ _ + μ.total i (fun a => ex ((A i).1 a) (((T i).1 a).map (.fst ..)) +
      ex ((T i ⊓ pre second (C' i)).1 a) ((pre first (C i)).1 a)) from this) μ.N.cast_nonneg]
  simp only [length, total, ← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  generalize μ.row i n = a
  have h₁ := ex_triangle ((A i).1 a) (((S i).1 a).map (.fst ..)) ((C i).1 a)
  have h₂ : ex ((A i).1 a) (((S i).1 a).map (.fst ..)) = ex ((A i).1 a) (((T i).1 a).map (.fst ..)) :=
    (congrArg _ Submodule.map_inf_eq_map_inf_comap.symm).trans (QuaternionForms.Rk.real_inf_self ..)
  have h₃ : ex ((S i).1 a) ((S' i).1 a) = ex ((S i).1 a) ((pre second (C' i)).1 a) + ex ((S i).1 a ⊓ (pre second (C' i)).1 a) ((pre first (C i)).1 a) := by
    rw [ex_eq _ ((S' i).1 a), ex_eq _ ((pre second (C' i)).1 a), ex_eq _ ((pre first (C i)).1 a), inf_assoc]; exact (sub_add_sub_cancel ..).symm
  have h₄ : ex ((S i).1 a ⊓ (pre second (C' i)).1 a) ((pre first (C i)).1 a) ≤ ex ((T i ⊓ pre second (C' i)).1 a) ((pre first (C i)).1 a) := ex_mono (inf_le_inf_right _ inf_le_left) le_rfl
  linarith only [h₁, h₂, h₃, h₄, show ex (((S i).1 a).map (.fst ..)) ((C i).1 a) = ex ((S i).1 a) ((pre first (C i)).1 a) from ex_map ..]

end Mod

end ModuleRankFunction

end FormsAsCovers.Summit.Robustness.Values
