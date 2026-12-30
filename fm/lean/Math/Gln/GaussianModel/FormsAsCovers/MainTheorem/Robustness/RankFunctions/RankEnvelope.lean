import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Relations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ComplexRows

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Filter Finset
open Grand.Limit (Divisors)
open Summit.Near (EvenSiteBaseChange)
open Products.Rough (ex dm Finite' HasLengths pre ex_of_le ex_mono ex_triangle ex_nonneg length_top_rowModule length_range_rowModule_map dim_range_eq_sub_dim_ker)
open Ranks (IsRank IsFit len_short len_sum)
open Transport.Frame (rowModuleFunctor)
open ModuleRankFunction.Mod (length)
open Weak (ample)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over}

section
variable {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {h a : Deg H}

theorem rk_empty {K α : Type} [GaussianFoundations.Laurent.OpField K] [Fintype α] (x : Matrix (Fin 0) α K) : QuaternionForms.Mx.rk x = 0 := by simp [Subsingleton.elim x 0]

instance : Inhabited (Space H 𝕋) := ⟨{
  n _ := 0
  R := ⟨fun _ _ _ => 0, by simp, by simp, by simp, Y.all.one_mem_sub⟩
  smul _ _ := Subsingleton.elim ..
  const _ _ := Subsingleton.elim ..
  upper _ p := by simp [Weak.Rows.dim, Weak.Rows.Kernels, p.le]
  lower _ p := by simp [Weak.Rows.dim, Weak.Rows.Kernels, p.le]
  gen _ p := .of_forall fun _ => ⟨0, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨0, by simp [Weak.Rows.dim, rk_empty, p.le]⟩⟩ }⟩

instance {K : Type} [GaussianFoundations.Laurent.OpField K] {n M} {R : Weak.Rows K (ample H) n Y.all.sec} : Inhabited (Rel M R) := ⟨⊥, by simp +contextual, by simp +contextual⟩

theorem exists_join {A B : Space H 𝕋} {M M' S : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} (Z : Rel M A.R) (Z' : Rel M' B.R) (e : S ≅ M ⊞ M') :
    ∃ T : Rel S (A.sum B).R, T.image ⊤ = (fun a => both (Z.image ⊤ a) (Z'.image ⊤ a)) ∧ T.image ⊥ = fun a => both (Z.image ⊥ a) (Z'.image ⊥ a) := by
  obtain ⟨f, g, u, v, e⟩ : ∃ (f : S ⟶ M) (g : S ⟶ M') (u : M ⟶ S) (v : M' ⟶ S), u ≫ f = 𝟙 _ ∧ u ≫ g = 0 ∧ v ≫ f = 0 ∧ v ≫ g = 𝟙 _ :=
    ⟨e.hom ≫ biprod.fst, e.hom ≫ biprod.snd, biprod.inl ≫ e.inv, biprod.inr ≫ e.inv, by simp⟩
  have mem a x w : (x, w) ∈ (Space.join (Z.comap f) (Z'.comap g)).row a ↔ (f.app a x, left w) ∈ Z.row a ∧ (g.app a x, right w) ∈ Z'.row a := .rfl
  refine ⟨Space.join (Z.comap f) (Z'.comap g), ?_, ?_⟩ <;> ext a w <;> simp only [mem_both, mem_fwd, mem]
  · refine ⟨fun ⟨_, _, r⟩ => ⟨⟨_, trivial, r.1⟩, _, trivial, r.2⟩, fun ⟨⟨x, _, r⟩, y, _, t⟩ => ⟨u.app a x + v.app a y, trivial, ?_⟩⟩
    simp only [map_add, ← ModuleCat.comp_apply, ← GrMod.comp_app, e]
    simpa using And.intro r t
  · simp only [Products.GradedSubmodules.bot_apply, Submodule.mem_bot, exists_eq_left, map_zero]

theorem ex_pair {E F : Y.Mod H} (_ : HasLengths E) (_ : HasLengths F) (A C : Products.GradedSubmodules E) (A' C' : Products.GradedSubmodules F) :
    ex ((pre first A ⊓ pre second A').1 a) ((pre first C ⊓ pre second C').1 a) = ex (A.1 a) (C.1 a) + ex (A'.1 a) (C'.1 a) :=
  (congrArg ENNReal.toReal (QuaternionForms.Rk.prod (A.1 a) (C.1 a) (A'.1 a) (C'.1 a))).trans (ENNReal.toReal_add (QuaternionForms.Rk.ne_top _ _) (QuaternionForms.Rk.ne_top _ _))

theorem ample_of (am : IsAmple (Y.all.rich H) h) : ample H h := am

theorem ample_nsmul (am : IsAmple (Y.all.rich H) h) {n : ℕ} (p : 0 < n) : ample H (n • h) := Nat.cast_smul_eq_nsmul ℝ n h ▸ ample_of (am.smul (Nat.cast_pos.2 p))

theorem RowwiseApproximation.abs_le [Fact (X.IsBig H)] {N η M n} {F : 𝕋.base.flat.Mod H} (_ : HasLengths F) {S : Products.GradedSubmodules F} {A : Space H 𝕋} {Z : Rel M A.R} {R} (t : RowwiseApproximation h N η M S Z R n a) :
    |ex ⊤ (S.1 a) - dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a))| ≤ 2 * η := by
  have h₁ : ex (bwd (R.row a) (A.cl (Z.image ⊤) a)) (bwd _ (A.cl (Z.image ⊥) a)) ≤ _ := excess_relationPreimage_le
  have h₂ : ex (R.image ⊤ a) (A.cl (Z.image ⊥) a) ≤ ex ⊤ (S.1 a) := le_trans (ex_mono le_rfl fun x m => by
    obtain ⟨v, m, r⟩ := mem_fwd.1 m
    obtain ⟨y, m, s⟩ := mem_relationPreimage_iff.1 (t.bot.ge m)
    exact (Submodule.sub_mem_iff_left _ m).1 (t.single (mem_fwd.2 ⟨v - v, sub_self v, sub_mem r s⟩))) ex_fwd_le
  rw [t.top, t.bot] at h₁
  rw [_root_.abs_le]
  constructor <;> linarith only [h₁, h₂, _root_.abs_le.1 t.new, t.onto, ex_triangle (A.cl (Z.image ⊤) a) (R.image ⊤ a) (A.cl (Z.image ⊥) a)]

open Space in
theorem RowwiseApproximation.rel_le [Fact (X.IsBig H)] {N η M n} {E F : 𝕋.base.flat.Mod H} (e : HasLengths E) (f : HasLengths F) [HasLengths M] {S : Products.GradedSubmodules F} {A B : Space H 𝕋} {Z' : Rel M B.R} {R'}
    (t : RowwiseApproximation h N η M S Z' R' n a) (R : Rel E A.rows) (Z : Rel M A.R) (g : ample H a) (low : d + 1 ≤ n) (high : n < N) {x}
    (eq : dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj ((d + 1) • h))) + dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj (N • h))) -
      (ex (Z.image ⊤ ((d + 1) • h)) (Z.image ⊥ _) + ex (Z.image ⊤ (N • h)) (Z.image ⊥ _)) + η = x) : letI T := (Space.prod R R').pull ((A.sum B).cl (graph Z Z'))
    ex ((R.pull (A.cl (Z.image ⊤))).1 a) ((T.1 a).map (.fst ..)) + ex ((T ⊓ pre second S).1 a) ((pre first (R.pull (A.cl (Z.image ⊥)))).1 a) +
      ex (B.cl (Z'.image ⊤) a) (B.cl (Z'.image ⊥) a) ≤ ex (A.cl (Z.image ⊤) a) (A.cl (Z.image ⊥) a) + (η + (d + 2) ^ N * x) := by
  have l := Space.rel_le R R' Z Z' e f g t.single
  rw [t.bot] at l
  have p : (0 : ℝ) ≤ (d + 2) ^ N := by positivity
  refine le_trans l ?_
  subst eq
  linarith only [t.onto, t.quot (V := over₁ Z Z') ((snd A B).keeps_map (Rel.keeps ..)) low, mul_le_mul_of_nonneg_left (over_le Z Z' ((d + 1) • h)).1 p, mul_le_mul_of_nonneg_left (over_le Z Z' (N • h)).2 p,
    t.sub (V := over₀ Z Z') ((snd A B).keeps_map ((fst A B).keeps_part (Rel.keeps ..) (Z.keeps ⊥))) ⟨high, le_rfl⟩]

end

abbrev last (d N : ℕ) : ℕ := N + (d + 2)

def reward (d N : ℕ) : ℕ := 4 * N ^ 2 * (d + 2) ^ last d N

variable {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange Y} (μ : ModuleRankFunction 𝒰 (fun i => (𝕋 i).base.flat) H) {ε e η : ℝ} {i : ι}

variable (𝕋 H) in
abbrev Ground := ∀ i, GrMod (Y.all.deg (H i)) (GenericFibreTheory.Rational.Spaces (𝕋 i).base.Cᵐᵒᵖ)

instance (E : μ.Mod) : HasLengths (K := (𝕋 i).base.flat.C) (𝒜 := (𝕋 i).base.flat.all.deg (H i)) (E.M i) := E.finite i

namespace ModuleRankFunction

def two (i : ι) (f : Deg (H i) → ℝ) : ℝ := f (μ.start i) + f (last d μ.N • μ.h i)

def base (i : ι) (f : Deg (H i) → ℝ) : ℝ := 3 * μ.N * μ.total i f - reward d μ.N * μ.two i f

variable {μ} {f g : Deg (H i) → ℝ}

theorem ample_row {n} : ample (H i) (μ.row i n) := by rw [row, ← add_smul]; exact ample_nsmul (μ.am i) (by omega)

theorem total_eq {k} (e : ∀ a, k a = f a + g a) : μ.total i k = μ.total i f + μ.total i g := by simp only [total, e, sum_add_distrib]

theorem two_eq {k} (e : ∀ a, k a = f a + g a) : μ.two i k = μ.two i f + μ.two i g := by simp only [two, e]; ring

theorem base_add : μ.base i (fun a => f a + g a) = μ.base i f + μ.base i g := by simp only [base, total, two, sum_add_distrib]; ring

theorem sums_le (l : ∀ n ∈ Icc 1 (last d μ.N), f (n • μ.h i) ≤ g (n • μ.h i) + e) : μ.N * μ.total i f ≤ μ.N * (μ.total i g + μ.N * e) ∧
    reward d μ.N * μ.two i f ≤ reward d μ.N * (μ.two i g + 2 * e) := by
  constructor <;> gcongr
  · refine (sum_le_sum (g := fun n => g (μ.row i n) + e) fun n m => ?_).trans_eq (by simp [sum_add_distrib, total])
    rw [row, ← add_smul]; exact l _ (by grind)
  · unfold two; linarith only [l (d + 1) (by grind), l (last d μ.N) (by grind)]

theorem base_le (l : ∀ n ∈ Icc 1 (last d μ.N), |f (n • μ.h i) - g (n • μ.h i)| ≤ e) : μ.base i f ≤ μ.base i g + (3 * μ.N ^ 2 + 2 * reward d μ.N) * e := by
  unfold base
  linarith only [(sums_le fun n m => sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (l n m)).1).1, (sums_le fun n m => sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (l n m)).2).2]

theorem two_le (l : ∀ n ∈ Icc 1 (last d μ.N), f (n • μ.h i) ≤ e) : reward d μ.N * μ.two i f ≤ 2 * reward d μ.N * e :=
  (sums_le (g := 0) (e := e) (by simpa using l)).2.trans_eq (by simp [two]; ring)

end ModuleRankFunction

variable [∀ i, Fact (X.IsBig (H i))]

attribute [local irreducible] Space.cl Space.rows Rel.pull ModuleRankFunction.Mod.value

structure Probe (M : Ground H 𝕋) where
  A (i : ι) : Space (H i) (𝕋 i)
  E : μ.Mod
  R (i : ι) : Rel (E.M i) (A i).rows
  Z (i : ι) : Rel ((rowModuleFunctor _ _).obj (M i)) (A i).R

variable {μ} {M M' M'' : Ground H 𝕋}

instance : Nonempty (Probe μ M) :=
  have z i a : IsZero ((⊥_ ((𝕋 i).base.flat.Mod (H i))).obj a) := (GrMod.eval _ _ a).map_isZero (.of_iso (isZero_zero _) HasZeroObject.zeroIsoInitial.symm)
  ⟨default, @ModuleRankFunction.Mod.mk _ _ _ _ _ _ _ _ μ _ (fun i a => ⟨(BigLength.elength_zero (z i a)).trans_ne ENNReal.zero_ne_top⟩)
    ⟨0, .of_forall fun i _ _ => (congrArg ENNReal.toReal (BigLength.elength_zero (z i _))).le⟩, default, default⟩

namespace Probe
variable (p : Probe μ M)

abbrev part (U : ∀ i, (p.A i).Fam) : p.E.Part := fun i => (p.R i).pull ((p.A i).cl (U i))

def val (U V : ∀ i, (p.A i).Fam) (i : ι) : ℝ := ModuleRankFunction.Mod.value (p.part U) (p.part V) + μ.N * length (p.part U) (p.part V) i -
  4 * μ.N * μ.total i (fun a => ex ((p.A i).cl (U i) a) ((p.A i).cl (V i) a)) + reward d μ.N * μ.two i fun a => ex (U i a) (V i a)

variable (S S' : ∀ i, Products.GradedSubmodules ((rowModuleFunctor _ _).obj (M i)))

def on : ι → ℝ := p.val (fun i => (p.Z i).image (S i)) fun i => (p.Z i).image (S' i)

def subquotientValue (i : ι) : ℝ := p.on ⊤ ⊥ i + μ.base i fun a => len ((M i).obj a)

variable {S S'} in
theorem chain {T} (l : S' ≤ T) (k : T ≤ S) (i) : p.on S S' i ≤ p.on T S' i + p.on S T i := by
  replace l i : (p.Z i).image (S' i) ≤ (p.Z i).image (T i) := fun a => fwd_mono (l i a)
  replace k i : (p.Z i).image (T i) ≤ (p.Z i).image (S i) := fun a => fwd_mono (k i a)
  have l' i : p.part (fun i => (p.Z i).image (S' i)) i ≤ p.part (fun i => (p.Z i).image (T i)) i := (p.R i).pull_mono fun _ => Space.cl_mono (l i)
  have k' i : p.part (fun i => (p.Z i).image (T i)) i ≤ p.part (fun i => (p.Z i).image (S i)) i := (p.R i).pull_mono fun _ => Space.cl_mono (k i)
  have key {K V : Type} [GaussianFoundations.Laurent.OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [Finite' K V] {A B C : Submodule Kᵐᵒᵖ V} (l : C ≤ B) (k : B ≤ A) : ex A C = ex B C + ex A B := by
    rw [ex_of_le l, ex_of_le k, ex_of_le (l.trans k)]; ring
  have h₁ : length (p.part fun i => (p.Z i).image (S i)) (p.part fun i => (p.Z i).image (S' i)) i = length (p.part fun i => (p.Z i).image (T i)) (p.part fun i => (p.Z i).image (S' i)) i +
      length (p.part fun i => (p.Z i).image (S i)) (p.part fun i => (p.Z i).image (T i)) i := μ.total_eq fun a => have := p.E.finite i a; key (l' i a) (k' i a)
  rw [on, val, h₁, μ.total_eq fun a => key (Space.cl_mono (a := a) (l i)) (Space.cl_mono (k i)), μ.two_eq fun a => key (l i a) (k i a), on, on, val, val]
  linarith only [ModuleRankFunction.Mod.chain (A := p.part fun i => (p.Z i).image (S i)) (B := p.part fun i => (p.Z i).image (T i)) (C := p.part fun i => (p.Z i).image (S' i)) l' k']

theorem on_le (pos : 0 < ε) : ∀ᶠ i in 𝒰, p.on S S' i ≤ reward d μ.N * μ.two i (fun a => ex ((S i).1 a) ((S' i).1 a)) + ε := by
  filter_upwards [ModuleRankFunction.Mod.value_le (p.part fun i => (p.Z i).image (S i)) (p.part fun i => (p.Z i).image (S' i)) pos] with i l
  have h : length (p.part fun i => (p.Z i).image (S i)) (p.part fun i => (p.Z i).image (S' i)) i ≤
      μ.total i fun a => ex ((p.A i).cl ((p.Z i).image (S i)) a) ((p.A i).cl ((p.Z i).image (S' i)) a) := by
    unfold length ModuleRankFunction.total
    refine sum_le_sum fun n _ => ?_
    simp only [Rel.pull_eq _ (Space.keeps_cl (Rel.keeps ..)).1 μ.ample_row]; exact excess_relationPreimage_le
  have k : μ.two i (fun a => ex ((p.Z i).image (S i) a) ((p.Z i).image (S' i) a)) ≤ μ.two i fun a => ex ((S i).1 a) ((S' i).1 a) := add_le_add ex_fwd_le ex_fwd_le
  grw [on, val, l, k, h]; linarith only

abbrev comap (f : ∀ i, M' i ⟶ M i) : Probe μ M' := { p with Z i := (p.Z i).comap ((rowModuleFunctor _ _).map (f i)) }

abbrev map (f : ∀ i, M i ⟶ M' i) : Probe μ M' := { p with Z i := (p.Z i).map ((rowModuleFunctor _ _).map (f i)) }

theorem on_eq {U V : ∀ i, (p.A i).Fam} (u : ∀ i, (p.Z i).image ⊤ = U i) (v : ∀ i, (p.Z i).image ⊥ = V i) : p.on ⊤ ⊥ = p.val U V := congrArg₂ p.val (funext u) (funext v)

theorem on_comap (f : ∀ i, M' i ⟶ M i) : (p.comap f).on ⊤ ⊥ = p.on (fun i => Products.GradedSubmodules.map ((rowModuleFunctor _ _).map (f i)) ⊤) ⊥ :=
  congrArg₂ p.val (funext fun _ => Rel.image_comap ..) (funext fun _ => (Rel.image_comap ..).trans (congrArg _ (Products.Rough.gc _).l_bot))

theorem on_map (f : ∀ i, M i ⟶ M' i) : (p.map f).on ⊤ ⊥ = p.on ⊤ fun i => pre ((rowModuleFunctor _ _).map (f i)) ⊥ :=
  congrArg₂ p.val (funext fun _ => Rel.image_map ..) (funext fun _ => Rel.image_map ..)

set_option maxHeartbeats 800000 in
theorem val_sum (q : Probe μ M') (Z : ∀ i, Rel ((rowModuleFunctor _ _).obj (M'' i)) ((p.A i).sum (q.A i)).R) (U U' : ∀ i, (p.A i).Fam) (V V' : ∀ i, (q.A i).Fam) (i) :
    val ⟨fun i => (p.A i).sum (q.A i), p.E.prod q.E, fun i => Space.prod (p.R i) (q.R i), Z⟩ (fun i a => both (U i a) (V i a)) (fun i a => both (U' i a) (V' i a)) i = p.val U U' i + q.val V V' i := by
  let s : Probe μ M'' := ⟨fun i => (p.A i).sum (q.A i), p.E.prod q.E, fun i => Space.prod (p.R i) (q.R i), Z⟩
  have part U V : s.part (fun i a => both (U i a) (V i a)) = fun i => pre first (p.part U i) ⊓ pre second (q.part V i) := funext fun _ => Space.pull_both ..
  change s.val _ _ i = _
  rw [val, part, part, ModuleRankFunction.Mod.value_prod]
  have h₁ : length (E := p.E.prod q.E) (fun i => pre first (p.part U i) ⊓ pre second (q.part V i)) (fun i => pre first (p.part U' i) ⊓ pre second (q.part V' i)) i =
      length (p.part U) (p.part U') i + length (q.part V) (q.part V') i := μ.total_eq fun _ => ex_pair (p.E.finite i) (q.E.finite i) ..
  have h₂ : μ.total i (fun a => ex ((s.A i).cl (fun a => both (U i a) (V i a)) a) ((s.A i).cl (fun a => both (U' i a) (V' i a)) a)) = _ :=
    μ.total_eq fun a => (congrArg₂ ex Space.cl_both Space.cl_both).trans (ex_both ((p.A i).cl (U i) a) ((p.A i).cl (U' i) a) ((q.A i).cl (V i) a) ((q.A i).cl (V' i) a))
  rw [h₁, h₂, μ.two_eq fun a => ex_both (U i a) (U' i a) (V i a) (V' i a), val, val]; ring

set_option maxHeartbeats 800000 in
theorem exists_sum (q : Probe μ M') : ∃ s : Probe μ fun i => M i ⊞ M' i, ∀ i, s.on ⊤ ⊥ i = p.on ⊤ ⊥ i + q.on ⊤ ⊥ i := by
  have _ i := preservesBinaryBiproducts_of_preservesBiproducts (rowModuleFunctor (𝕋 i).base.Cᵐᵒᵖ (Y.all.deg (H i)))
  choose Z top bot using fun i => exists_join (p.Z i) (q.Z i) ((rowModuleFunctor _ _).mapBiprod (M i) (M' i))
  refine ⟨⟨fun i => (p.A i).sum (q.A i), p.E.prod q.E, fun i => Space.prod (p.R i) (q.R i), Z⟩, fun i => ?_⟩
  rw [on_eq _ top bot, p.on_eq (fun _ => rfl) fun _ => rfl, q.on_eq (fun _ => rfl) fun _ => rfl, p.val_sum]

end Probe

namespace ModuleRankFunction

variable (μ) in
def ground (M : Ground H 𝕋) : ℝ := sSup {x | ∃ p : Probe μ M, ∀ᶠ i in 𝒰, x ≤ p.subquotientValue i}

variable (μ) in
def Fits (M : Ground H 𝕋) : Prop := ∃ m, ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 (last d μ.N), len ((M i).obj (n • μ.h i)) ≤ m

theorem le_ground (b : μ.Fits M) {x} (p : Probe μ M) (l : ∀ᶠ i in 𝒰, x ≤ p.subquotientValue i) : x ≤ μ.ground M := by
  obtain ⟨m, b⟩ := b
  refine le_csSup ⟨(3 * μ.N ^ 2 + 4 * reward d μ.N) * m + 1, fun x ⟨p, l⟩ => ?_⟩ ⟨p, l⟩
  obtain ⟨i, l, b, u⟩ := (l.and (b.and (p.on_le ⊤ ⊥ one_pos))).exists
  rw [Probe.subquotientValue] at l
  linarith only [l, u, two_le (μ := μ) (f := fun a => ex ((⊤ : ∀ i, Products.GradedSubmodules ((rowModuleFunctor _ _).obj (M i))) i |>.1 a) ((⊥ : ∀ i, Products.GradedSubmodules ((rowModuleFunctor _ _).obj (M i))) i |>.1 a))
    fun n m => (length_top_rowModule ..).trans_le (b n m), base_le (μ := μ) (f := fun a => len ((M i).obj a)) (g := 0) (e := m) (by simpa [abs_of_nonneg (len_nonneg _)] using b),
    show μ.base i 0 = 0 by simp [base, total, two]]

theorem upper (b : μ.Fits M) (p : Probe μ M) (pos : 0 < ε) : ∀ᶠ i in 𝒰, p.subquotientValue i ≤ μ.ground M + ε :=
  (𝒰.em _).resolve_right fun k => (lt_add_of_pos_right _ pos).not_ge (le_ground b p (k.mono fun _ => le_of_not_ge))

theorem ground_le (b : μ.Fits M) {x} (c : ℝ) (l : ∀ (p : Probe μ M), ∀ ε > 0, ∀ᶠ i in 𝒰, p.subquotientValue i ≤ x + c * ε) : μ.ground M ≤ x := by
  refine csSup_le ?_ fun y ⟨p, k⟩ => le_of_forall_pos_le_add fun ε pos => ?_
  · obtain ⟨⟨m, b⟩, ⟨p⟩⟩ := And.intro b (inferInstance : Nonempty (Probe μ M))
    refine ⟨-((3 * μ.N ^ 2 + 2 * reward d μ.N) * m), p.map fun _ => 0, b.mono fun i b => ?_⟩
    rw [Probe.subquotientValue, p.on_map, show (fun i => pre ((rowModuleFunctor _ _).map (0 : M i ⟶ M i)) ⊥) = ⊤ from funext fun i => top_unique fun _ _ _ => by rw [Functor.map_zero]; exact rfl]
    linarith only [p.chain (T := ⊤) le_rfl le_rfl i, base_le (μ := μ) (g := fun a => len ((M i).obj a)) (f := 0) (e := m) (by simpa [abs_of_nonneg (len_nonneg _)] using b),
      show μ.base i 0 = 0 by simp [base, total, two]]
  obtain ⟨δ, z, lt⟩ := exists_pos_mul_lt pos c
  obtain ⟨i, k, l⟩ := (k.and (l p δ z)).exists
  linarith only [k, l, lt]

theorem ground_near (f : ∀ i, M i ⟶ M' i) (u : μ.Fits M) (v : μ.Fits M') (l : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 (last d μ.N), isoError ((f i).app (n • μ.h i)) ≤ e) :
    |μ.ground M - μ.ground M'| ≤ (3 * μ.N ^ 2 + 4 * reward d μ.N) * e := by
  refine abs_sub_le_iff.2 ⟨sub_le_iff_le_add.2 (ground_le u 2 fun p ε pos => ?_), sub_le_iff_le_add.2 (ground_le v 2 fun p ε pos => ?_)⟩
  · filter_upwards [l, upper v (p.map f) pos, p.on_le (fun i => pre ((rowModuleFunctor _ _).map (f i)) ⊥) ⊥ pos] with i l top small
    rw [Probe.subquotientValue, p.on_map] at top
    grw [two_le (e := e) fun n m => by
      have := dim_range_eq_sub_dim_ker (((rowModuleFunctor _ _).map (f i)).app (n • μ.h i)).hom
      rw [length_range_rowModule_map, length_top_rowModule] at this
      exact (show dm (((rowModuleFunctor _ _).map (f i)).app (n • μ.h i)).hom.ker ≤ e by linarith only [this, l n m, isoError_eq ((f i).app (n • μ.h i)), rank_le_tgt ((f i).app (n • μ.h i))])] at small
    rw [Probe.subquotientValue]
    linarith only [top, small, p.chain (T := fun i => pre ((rowModuleFunctor _ _).map (f i)) ⊥) bot_le le_top i,
      base_le (f := fun a => len ((M i).obj a)) (g := fun a => len ((M' i).obj a)) fun n m => (abs_len_sub_le _).trans (l n m)]
  · filter_upwards [l, upper u (p.comap f) pos, p.on_le ⊤ (fun i => Products.GradedSubmodules.map ((rowModuleFunctor _ _).map (f i)) ⊤) pos] with i l top small
    rw [Probe.subquotientValue, p.on_comap] at top
    grw [two_le (e := e) fun n m => by
      have := ex_of_le (le_top (a := (((rowModuleFunctor _ _).map (f i)).app (n • μ.h i)).hom.range))
      rw [length_range_rowModule_map, length_top_rowModule, ← Submodule.map_top] at this
      exact this.trans_le (by linarith only [l n m, isoError_eq ((f i).app (n • μ.h i)), rank_le_src ((f i).app (n • μ.h i))])] at small
    rw [Probe.subquotientValue]
    linarith only [top, small, p.chain (T := fun i => Products.GradedSubmodules.map ((rowModuleFunctor _ _).map (f i)) ⊤) bot_le le_top i,
      base_le (g := fun a => len ((M i).obj a)) (f := fun a => len ((M' i).obj a)) fun n m => (abs_sub_comm ..).trans_le ((abs_len_sub_le _).trans (l n m))]

theorem ground_ext {T : ∀ i, ShortComplex (GrMod (Y.all.deg (H i)) (GenericFibreTheory.Rational.Spaces (𝕋 i).base.Cᵐᵒᵖ))} (t : ∀ᶠ i in 𝒰, (T i).ShortExact) (b : μ.Fits (T · |>.X₂)) :
    μ.ground (T · |>.X₂) ≤ μ.ground (T · |>.X₁) + μ.ground (T · |>.X₃) := ground_le b 3 fun p ε pos => by
  have u : μ.Fits (T · |>.X₁) := b.imp fun _ k => (k.and t).mono fun i k n m => (le_add_of_nonneg_right (len_nonneg _)).trans (len_short k.2 _ ▸ k.1 n m)
  have v : μ.Fits (T · |>.X₃) := b.imp fun _ k => (k.and t).mono fun i k n m => (le_add_of_nonneg_left (len_nonneg _)).trans (len_short k.2 _ ▸ k.1 n m)
  let S i := pre ((rowModuleFunctor _ _).map (T i).g) ⊥
  let S' i := Products.GradedSubmodules.map ((rowModuleFunctor _ _).map (T i).f) ⊤
  have l : S' ≤ S := fun i => (Products.Rough.gc _ _ _).2 fun a v _ => by
    have := (rowModuleFunctor _ _).congr_map (T i).zero
    rw [Functor.map_comp, Functor.map_zero] at this; exact congr($(this).app a v)
  filter_upwards [t, upper u (p.comap (T · |>.f)) pos, upper v (p.map (T · |>.g)) pos, p.on_le S S' pos] with i t u v small
  have := t.mono_f; have := t.epi_g
  grw [two_le (e := 0) fun n m => by
    have := dim_range_eq_sub_dim_ker (((rowModuleFunctor _ _).map (T i).g).app (n • μ.h i)).hom
    have k := length_range_rowModule_map (T i).f (n • μ.h i)
    rw [length_range_rowModule_map, length_top_rowModule, rank_of_epi, len_short t] at this
    rw [rank_of_mono, ← Submodule.map_top] at k
    exact (ex_of_le (l i _)).trans_le (sub_nonpos.2 (le_of_le_of_eq (show dm (((rowModuleFunctor _ _).map (T i).g).app (n • μ.h i)).hom.ker ≤ len ((T i).X₁.obj (n • μ.h i)) by linarith only [this]) k.symm))] at small
  rw [Probe.subquotientValue, p.on_comap] at u
  rw [Probe.subquotientValue, p.on_map] at v
  simp only [Probe.subquotientValue, len_short t, base_add]
  linarith only [u, v, small, p.chain (T := S) bot_le le_top i, p.chain bot_le l i]

variable (μ) in
theorem isRank (am : ∀ i, IsAmple (Y.all.rich (H i)) (μ.h i)) (κ : ∀ i, Ranks.Kind (Y.all.deg (H i))) {N : ℕ} (le : last d μ.N ≤ N) (big : 3 * μ.N ^ 2 + 4 * reward d μ.N ≤ (N : ℝ)) :
    IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (κ i)) N μ.ground := by
  have sub := Icc_subset_Icc_right (a := 1) le
  have fit {M} (m : IsFit 𝒰 (L := fun i => stage (𝕋 i) (am i) (κ i)) N M) : μ.Fits M := m.imp fun _ k => k.mono fun _ k n m => (k n (sub m)).1
  refine ⟨fun {T} t m _ => ground_ext t (fit m), fun {M M'} u v => ?_, fun {M M' η} f u v l => ?_⟩
  · have m : μ.Fits fun i => M i ⊞ M' i := let ⟨_, u⟩ := fit u; let ⟨_, v⟩ := fit v
      ⟨_, (u.and v).mono fun i k n m => (len_sum ..).trans_le (add_le_add (k.1 n m) (k.2 n m))⟩
    refine (ground_ext (.of_forall fun i => (ShortComplex.Splitting.ofHasBinaryBiproduct (M i) (M' i)).shortExact) m).antisymm ?_
    refine le_sub_iff_add_le.1 (ground_le (fit u) 1 fun p ε pos => (𝒰.em _).resolve_right fun k => ?_)
    refine (sub_lt_self _ pos).not_ge (ground_le (fit v) 1 fun q δ z => ?_)
    obtain ⟨s, e⟩ := p.exists_sum q
    filter_upwards [k, upper m s z] with i k l
    simp only [Probe.subquotientValue, e, len_sum, base_add] at k l ⊢
    linarith only [not_le.1 k, l]
  exact (ground_near f (fit u) (fit v) (l.mono fun i l n m => (single_le_sum (f := fun n : ℕ => isoError ((f i).app (n • μ.h i)))
    (fun _ _ => isoError_nonneg _) (sub m)).trans l)).trans (mul_le_mul_of_nonneg_right big ((sum_nonneg fun _ _ => isoError_nonneg _).trans l.exists.choose_spec))

set_option maxHeartbeats 1600000 in
theorem ground_linked {E : μ.Mod} {S : E.Part} (b : μ.Fits M) (link : ∀ᶠ i in 𝒰, Linked (μ.h i) (last d μ.N) η ((rowModuleFunctor _ _).obj (M i)) (S i)) :
    |μ.ground M - Mod.value ⊤ S| ≤ (10 * μ.N ^ 2 + 2 * reward d μ.N) * η := by
  obtain ⟨A, Z, R, tie⟩ : ∃ (A : ∀ i, Space (H i) (𝕋 i)) (Z : ∀ i, Rel _ (A i).R) (R : ∀ i, Rel _ (A i).rows),
      ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 (last d μ.N), RowwiseApproximation (μ.h i) (last d μ.N) η ((rowModuleFunctor _ _).obj (M i)) (S i) (Z i) (R i) n (n • μ.h i) := by
    choose! A Z R h using fun i (h : Linked (μ.h i) (last d μ.N) η ((rowModuleFunctor _ _).obj (M i)) (S i)) => h
    exact ⟨A, Z, R, link.mono fun i l n m => h i l n (mem_Icc.1 m)⟩
  have inner := tie.mono fun i t n (m : n ∈ Icc 1 μ.N) => add_smul n (d + 1) (μ.h i) ▸ t (n + (d + 1)) (by rw [mem_Icc] at m ⊢; unfold last; omega)
  let q : Probe μ M := ⟨A, E, R, Z⟩
  have η0 : 0 ≤ η := (abs_nonneg _).trans (tie.exists.choose_spec 1 (by simp [last]; omega)).new
  have N0 := μ.N.cast_nonneg (α := ℝ); have : 0 ≤ reward d μ.N * η := by positivity
  have lens : ∀ᶠ i in 𝒰, letI m := μ.total i fun a => len ((M i).obj a)
      |μ.N * length ⊤ S i - 4 * μ.N * μ.total i (fun a => ex ((A i).cl ((Z i).image ⊤) a) ((A i).cl ((Z i).image ⊥) a)) + 3 * μ.N * m| ≤ 6 * μ.N ^ 2 * η := tie.mono fun i t => by
    have both {f : Deg (H i) → ℝ} {e} (l : ∀ n ∈ Icc 1 (last d μ.N), |f (n • μ.h i) - dm (⊤ : Submodule (𝕋 i).base.Cᵐᵒᵖ (((rowModuleFunctor _ _).obj (M i)).obj (n • μ.h i)))| ≤ e) :=
      And.intro (sums_le (f := f) (g := fun a => len ((M i).obj a)) fun n m => sub_le_iff_le_add'.1 (length_top_rowModule (M i) _ ▸ (abs_sub_le_iff.1 (l n m)).1)).1
        (sums_le (g := f) (f := fun a => len ((M i).obj a)) fun n m => sub_le_iff_le_add'.1 (length_top_rowModule (M i) _ ▸ (abs_sub_le_iff.1 (l n m)).2)).1
    have u := both (f := fun a => ex (((⊤ : E.Part) i).1 a) ((S i).1 a)) fun n m => (t n m).abs_le (E.finite i)
    have v := both (f := fun a => ex ((A i).cl ((Z i).image ⊤) a) ((A i).cl ((Z i).image ⊥) a)) fun n m => (t n m).new
    rw [abs_le, length]; constructor <;> linarith only [u, v]
  refine abs_sub_le_iff.2 ⟨sub_le_iff_le_add.2 (ground_le b 1 fun p ε pos => ?_), sub_le_comm.1 (le_ground b q ?_)⟩; swap
  · have e : Mod.value (q.part fun i => (Z i).image ⊤) (q.part fun i => (Z i).image ⊥) = Mod.value ⊤ S := Mod.congr <| inner.mono fun i t n m =>
      ⟨(Rel.pull_eq _ (Space.keeps_cl (Rel.keeps ..)).1 μ.ample_row).trans (t n m).top, (Rel.pull_eq _ (Space.keeps_cl (Rel.keeps ..)).1 μ.ample_row).trans (t n m).bot⟩
    filter_upwards [tie, inner, lens] with i t inner lens
    have k : length (q.part fun i => (Z i).image ⊤) (q.part fun i => (Z i).image ⊥) i = length ⊤ S i := sum_congr rfl fun n m => congrArg₂ ex
      ((Rel.pull_eq _ (Space.keeps_cl (Rel.keeps ..)).1 μ.ample_row).trans (inner n m).top) ((Rel.pull_eq _ (Space.keeps_cl (Rel.keeps ..)).1 μ.ample_row).trans (inner n m).bot)
    change _ ≤ q.val (fun i => (Z i).image ⊤) (fun i => (Z i).image ⊥) i + _
    rw [Probe.val, e, k, base]
    linarith only [abs_le.1 lens, mul_nonneg (sq_nonneg (μ.N : ℝ)) η0,
      (sums_le (f := fun a => len ((M i).obj a)) (g := fun a => ex ((Z i).image ⊤ a) ((Z i).image ⊥ a)) fun n m => length_top_rowModule (M i) _ ▸ (t n m).old).2]
  filter_upwards [inner, lens, Mod.le_of_rel (p.part fun i => (p.Z i).image ⊤) (p.part fun i => (p.Z i).image ⊥) S
    (fun i => (Space.prod (p.R i) (R i)).pull (((p.A i).sum (A i)).cl (Space.graph (p.Z i) (Z i)))) pos] with i t lens main
  set x := μ.two i (fun a => len ((M i).obj a)) - μ.two i (fun a => ex ((p.Z i).image ⊤ a) ((p.Z i).image ⊥ a)) + η with hx
  generalize hy : μ.total i _ = y at main
  have y0 : 0 ≤ y := hy ▸ sum_nonneg fun _ _ => add_nonneg (ex_nonneg ..) (ex_nonneg ..)
  have key : y + μ.total i (fun a => ex ((A i).cl ((Z i).image ⊤) a) ((A i).cl ((Z i).image ⊥) a)) ≤
      μ.total i (fun a => ex ((p.A i).cl ((p.Z i).image ⊤) a) ((p.A i).cl ((p.Z i).image ⊥) a)) + ∑ _ ∈ Icc 1 μ.N, (η + (d + 2) ^ last d μ.N * x) := by
    simp only [← hy, total, ← sum_add_distrib]
    refine sum_le_sum fun n m => ?_
    exact (t n m).rel_le (p.E.finite i) (E.finite i) (p.R i) (p.Z i) μ.ample_row le_add_self (Nat.add_lt_add_of_le_of_lt (mem_Icc.1 m).2 (lt_add_one _))
      (by rw [length_top_rowModule, length_top_rowModule]; rfl)
  rw [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul] at key
  change p.val (fun i => (p.Z i).image ⊤) (fun i => (p.Z i).image ⊥) i + _ ≤ _
  rw [Probe.val, base]
  rw [reward] at this ⊢; push_cast at this ⊢
  generalize ((d : ℝ) + 2) ^ last d μ.N = C at key this ⊢
  rw [hx] at key
  linarith only [main, abs_le.1 lens, mul_le_mul_of_nonneg_left key N0, mul_nonneg N0 y0, this, hx]

end ModuleRankFunction

end FormsAsCovers.Summit.Robustness.Values
