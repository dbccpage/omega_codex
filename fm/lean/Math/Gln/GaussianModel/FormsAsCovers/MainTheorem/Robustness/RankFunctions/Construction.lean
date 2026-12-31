import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Rounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.FinitelyManyRays
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.RankEnvelope

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset Filter Topology Transport
open Transport.Frame (rowModuleFunctor tiny tiny_spec chi_shift IsSharp Case)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw twAdd)
open Language.Thick (coh)
open Summit.Near (EvenSiteBaseChange)
open Products.Rough (HasLengths ex dm ex_mono constants isSharp_sharp submoduleKoszulLength)
open Ranks (IsRank IsFit)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {N K : ℕ} {η : ℝ}

theorem isRank_twist {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange Y} {h : ∀ i, Deg (H i)} {am : ∀ i, IsAmple (Y.all.rich (H i)) (h i)} {σ}
    (rank : IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (kind Y (H i) ∅)) N σ) (κ : ∀ i, Ranks.Kind (Y.all.deg (H i))) (k : ℕ) (le : N + k ≤ K) :
    IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (κ i)) K fun M => σ fun i => (M i).twist (k • h i) := by
  let T i := GrMod.twistF (Y.all.deg (H i)) (GenericFibreTheory.Rational.Spaces (𝕋 i).base.Cᵐᵒᵖ) (k • h i)
  have mem {n} (m : n ∈ Icc 1 N) : n + k ∈ Icc 1 K := by rw [mem_Icc] at m ⊢; omega
  have fit {M} (m : IsFit 𝒰 (L := fun i => stage (𝕋 i) (am i) (κ i)) K M) : IsFit 𝒰 (L := fun i => stage (𝕋 i) (am i) (kind Y (H i) ∅)) N fun i => (T i).obj (M i) :=
    m.imp fun _ l => l.mono fun i l n m => ⟨(congrArg (len <| (M i).obj ·) (add_smul n k (h i))).ge.trans (l _ (mem m)).1, nofun⟩
  refine ⟨fun {S} t u v => rank.ext (T := fun i => (S i).map (T i)) (t.mono fun i t => t.map_of_exact (T i)) (fit u) (fit v), fun {M M'} u v => ?_,
    fun f u v l => (rank.near (fun i => (T i).map (f i)) (fit u) (fit v) (l.mono fun i => le_trans ?_)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_self_add.trans le)) ((sum_nonneg fun _ _ => isoError_nonneg _).trans l.exists.choose_spec))⟩
  · have _ i := preservesBinaryBiproducts_of_preservesBiproducts (T i)
    exact (rank_congr rank (fun i => ((T i).mapBiprod (M i) (M' i)).hom) (isFit_of_le (fun _ => rfl) (fit u) (fit v) fun i _ => (Ranks.len_sum (M i) (M' i) _).le)
      (isFit_of_le (fun _ => rfl) (fit u) (fit v) fun _ _ => (Ranks.len_sum ..).le) (.of_forall fun _ _ _ => (isoError_of_isIso _).le)).trans (rank.sum (fit u) (fit v))
  refine le_of_eq_of_le ?_ (sum_le_sum_of_subset_of_nonneg (s := (Icc 1 N).image (· + k)) (image_subset_iff.2 fun _ => mem) fun _ _ _ => isoError_nonneg _)
  rw [sum_image (add_left_injective k).injOn]
  exact sum_congr rfl fun n _ => congrArg (isoError <| (f i).app ·) (add_smul n k (h i)).symm

section
variable {H : (convex P).Convex} {h : Deg H}

theorem thick_of_tame {E : Y.Cx H} {m} (t : Products.Rough.IsTame h 1 m E) (am : IsAmple (Y.all.rich H) h) : IsThick E := (isThick_iff am).2 <|
  squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (mem_of_superset (Ioc_mem_nhdsGT one_pos) fun θ i => (le_add_of_nonneg_right (mul_nonneg i.1.le (size_nonneg ..))).trans (t θ i))
    ((Products.Rough.tendsto_rpow (by simp) m).mono_left nhdsWithin_le_nhds)

theorem tame_tw {E : Y.Cx H} {m c g} (t : Products.Rough.IsTame h 1 m E) (nef : h ∈ (Y.all.rich H).nef) (dom : Dom (Y.all.rich H) ((c : ℝ) • h) g) :
    Products.Rough.IsTame h 1 (cost d c * m) ((tw _ _ g).obj E) := fun x i =>
  (gauge_tw nef dom i.1.le E).trans ((mul_le_mul_of_nonneg_left (t x i) (cost_twist_constant_pos ..).le).trans_eq (mul_assoc ..).symm)

theorem isSlim_free {r : ℝ} (pos : 0 < r) (c : IsConvex h.1) : Products.Rough.IsSlim (Free.sheaf Y pos H).M h 1 (r * X.vol h) := by
  have ker a v {x : ℝ} (p : 0 ≤ x) : Summit.Model.Over.Kernels (Free.module Y pos H) a v x := fun s m u => le_add_of_le_of_nonneg (le_of_eq <| Eq.symm <|
    (congrArg dm (Submodule.map_top _).symm).trans <| Products.Rough.length_map_of_injective (fun x y e => Subtype.ext ((u.map Y.flat.fn).smul_left_cancel.1 <|
      (Free.mul_module (Summit.Model.Over.mem_step m a) x).symm.trans ((congrArg Subtype.val e).trans (Free.mul_module (Summit.Model.Over.mem_step m a) y)))) ⊤) p
  exact ⟨⟨(Free.sheaf Y pos H).plain, (Free.sheaf Y pos H).regular, fun _ p => ⟨1, one_pos, ker _ _ p.le⟩⟩, by simp,
    fun x m => ker _ _ (mul_nonneg (ENNReal.toReal_nonneg.trans_eq (Free.dim_module (Y := Y) (pos := pos) c)) (Real.rpow_nonneg m.1.le _)), (Free.dim_module c).le⟩

theorem gradedPoints_obj_twist {R : Type} [Ring R] [BigLength R] (M : GrMod (Y.all.deg H) (GenericFibreTheory.Rational.Spaces R)) (g) : (rowModuleFunctor _ _).obj (M.twist g) = ((rowModuleFunctor _ _).obj M).twist g := rfl

theorem Linked.ex_le [Fact (X.IsBig H)] {𝕋 : EvenSiteBaseChange Y} {M : GrMod (Y.all.deg H) (GenericFibreTheory.Rational.Spaces 𝕋.base.Cᵐᵒᵖ)} (E : 𝕋.base.flat.Sheaf H) {S : Products.GradedSubmodules E.M} {n a b}
    (l : Linked h N η ((((rowModuleFunctor _ _).obj M).twist a).twist b) S) (m : n ∈ Set.Icc 1 N) : ex ⊤ (S.1 (n • h)) ≤ len (M.obj (n • h + b + a)) + 2 * η :=
  let ⟨_, _, _, t⟩ := l; Products.Rough.length_top_rowModule M (n • h + b + a) ▸ sub_le_iff_le_add'.1 (le_of_abs_le ((t n m).abs_le (hasLengths_flat E)))

def IsConverted [Fact (X.IsBig H)] {𝕋 : EvenSiteBaseChange Y} (Γ : Bed H 𝕋) (h : Deg H) (D : Set (P → ℝ)) (K : ℕ) (η : ℝ) (M : GrMod (Y.all.deg H) (GenericFibreTheory.Rational.Spaces 𝕋.base.Cᵐᵒᵖ)) (Q : 𝕋.base.flat.Cx H) : Prop :=
  ∃ (E : 𝕋.base.flat.Sheaf H) (S : Products.GradedSubmodules E.M) (Q₀ : 𝕋.base.flat.Cx H), Q = (tw _ _ (-((2 * d + 3) • h))).obj Q₀ ∧ IsThick Q₀ ∧ (kind _ H D).Has h Q₀ ∧
    letI M := (((rowModuleFunctor _ _).obj M).twist ((d + 1) • h)).twist (1 • h)
    (∃ ε ≤ η, Converts h K ε M S ∧ (Γ.IsFree → LinksFreely h K ε M S)) ∧ 
    ∃ ε ≤ η, letI M' := (Products.GradedSubmodules.quot S).twist ((d + 1) • h); IsClose h K ε M' Q₀ ∧ IsFull h K (2 * ε) M' Q₀

set_option maxHeartbeats 1000000 in
theorem exists_level [NeZero d] {C₀} (k : Framing d C₀) (K : ℕ) : ∃ C₁ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ B, ∀ η > 0, ∃ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ m,
    ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H h} {𝕋 : EvenSiteBaseChange Y} [Fact (X.IsBig H.1)] {z} {σ : Stability (𝕋.base.flat.Cx H)} {Γ : Bed H 𝕋} {D M},
    IsSharp (𝕋.base.flat.all.rich H) h C₀ z σ →    (∃ δ > (0 : ℝ), δ • H.1 ≤ h.1) → (∀ x ∈ Set.Icc (1 : ℝ) N, Γ.R.dim (x • h) ≤ B ∧ Hall Γ.R (x • h) (θ • h) ω) → Covers Γ D h N η M →
    ∃ (E : 𝕋.base.flat.Sheaf H) (S : Products.GradedSubmodules E.M) (Q : 𝕋.base.flat.Cx H), (kind _ H D).Has h Q ∧ Products.Rough.IsTame h 1 m Q ∧
      IsTestObject C₀ h σ ((tw _ _ (k.o • h)).obj Q) ∧
      letI M := (((rowModuleFunctor _ _).obj M).twist ((d + 1) • h)).twist (1 • h)
      Converts h (last d K) (C₁ * η) M S ∧ (Γ.IsFree → LinksFreely h (last d K) (C₁ * η) M S) ∧
      letI M' := (Products.GradedSubmodules.quot S).twist ((d + 1) • h); IsClose h K (C * η) M' Q ∧ IsFull h K (2 * (C * η)) M' Q := by
  obtain ⟨n, close, n0⟩ := ((exists_full k K).and (eventually_gt_atTop 0)).exists
  obtain ⟨R, eq⟩ : ∃ R, last d K + n + margin d + 1 = R := ⟨_, rfl⟩
  obtain ⟨c, c0, tame⟩ := Products.Rough.exists_tame d le_rfl
  have : 0 ≤ conversionConstantCost d := by unfold conversionConstantCost; positivity
  refine ⟨2 * (d + 2) ^ R, by positivity, n * (conversionConstantCost d * (2 * (d + 2) ^ R)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (R + (d + 2))] with N large B η pos
  obtain ⟨ω, ω0, main⟩ := exists_converts d R B (η := (d + 2) ^ R * η) (by positivity)
  refine ⟨ω, ω0, ?_⟩
  filter_upwards [main, Ioc_mem_nhdsGT one_pos] with θ ⟨ρ, ρ0, main⟩ ⟨θ0, θ1⟩
  refine ⟨2 * n * (cost d (d + 1 : ℕ) * (c * ρ)), fun {P _ X Y H h 𝕋} big z σ Γ D M sharp eff hall cover => ?_⟩
  have am := sharp.ample
  obtain ⟨⟨M', ι, f, of, onto⟩, 𝔸, rfl, reg⟩ := And.intro cover.onto cover.flaw
  simp only [← Products.Rough.koszulDefect_top_rowModule] at reg
  have nef : IsConvex 𝔸.h.1 := am.nef
  have top : (d + 2 : ℝ) ≤ N := mod_cast le_of_add_le_right large
  obtain ⟨r, r0, S, rfl, link⟩ := main Γ (e₀ := (d + 1) • 𝔸.h) (Γ.good (ample_nsmul am d.succ_pos)) (convex_nsmul nef _) (ample_of am) eff
    (fun x m => by convert hall (x + (d + 1)) ⟨by linarith [m.1], by linarith [m.2]⟩ using 3 <;> module) f of (last d K + n) {(1 • 𝔸.h, 𝔸.h)}
  obtain ⟨link, free⟩ := link (mem_singleton_self _) ⟨ample_of am, by simpa using convex_nsmul nef 0, ⟨𝔸, rfl, fun j ⟨_, _⟩ => by
      refine ((Products.Rough.submoduleKoszulLength_twist (Z := ⊤)).trans (Products.Rough.submoduleKoszulLength_twist (Z := ⊤))).trans_le (le_trans ?_ (le_mul_of_one_le_left pos.le (one_le_pow₀ (by linarith))))
      convert reg (j + (d + 2)) ⟨by omega, by omega⟩ using 2; module⟩,
    fun j ⟨_, _⟩ => ⟨(excess_generated_le_pow_mul 𝔸 (Products.GradedSubmodules.map f (Products.GradedSubmodules.gen (a := (d + 1) • 𝔸.h) ⊤)) ((ex_mono le_rfl (by
        rintro _ ⟨v, rfl⟩; exact ⟨v, Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (sub_self ((d + 1) • 𝔸.h) ▸ SetLike.one_mem_graded _) ⟨v, trivial, by simp⟩), rfl⟩)).trans
          (ENNReal.toReal_le_of_le_ofReal pos.le (onto (d + 1) ⟨by omega, by omega⟩))) reg (n := j + 1) (by omega) (by module)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) pos.le),
      Products.Rough.convex_of (convex_nsmul nef (R - (j + 1))) (by rw [sub_nsmul _ (show j + 1 ≤ R by omega)]; module)⟩⟩
  generalize e : 1 • 𝔸.h + ((θ / 2) • 𝔸.h - 𝔸.h) = g at link free
  have cg : IsConvex g.1 := Products.Rough.convex_of (Products.Rough.convex_smul nef (half_pos θ0).le) (by rw [← e]; module)
  let E := (Free.sheaf 𝕋.base r0 H).twist g cg
  have t := tame (h := 𝔸.h) cg (isSlim_free (Y := 𝕋.base) r0 nef) am nef (by simpa using convex_nsmul nef 0)
    (Products.Rough.convex_of (Products.Rough.convex_smul nef (show 0 ≤ 1 - θ / 2 by linarith only [θ1])) (by rw [← e]; module))
  replace t := (tame_tw t am.nef (dom_nsmul am.nef (d + 1)).1).iso (Products.Rough.complexTwistIso E (convex_nsmul nef (d + 1)))
  obtain ⟨Q, full, has, probe, below, near, -⟩ := close sharp (E.twist _ (convex_nsmul nef (d + 1))) (M := (Products.GradedSubmodules.quot (Products.Rough.twist S g)).twist ((d + 1) • 𝔸.h))
    ((GrMod.twistF _ _ _).map (Products.GradedSubmodules.proj _)) (D := D) (η := conversionConstantCost d * (2 * ((d + 2) ^ R * η))) (fun _ => Submodule.mkQ_surjective _) (thick_of_tame t am)
    (small_of_le (Y := 𝕋.base.flat) cover.small nef (inv_anti₀ (Nat.cast_pos.2 n0) (Nat.cast_le.2 (by omega)))) (by positivity) fun j m => by
      have mem : j + (d + 1) ∈ Set.Icc 1 (last d K + n) := by rw [mem_Icc] at m; unfold last; constructor <;> omega
      refine ⟨(Products.Rough.submoduleKoszulLength_twist (Z := ⊤)).trans_le (add_smul j (d + 1) 𝔸.h ▸ link.flaw am.axes rfl _ mem), fun y i => ?_⟩
      have old {a b v} (p : (j + (d + 1) + (d + 2)) • 𝔸.h = a) (q : a + y = b) (e : y = v) : ((rowModuleFunctor _ _).obj M).act a b (Y.all.of v 1) = 0 := by
        subst p q e
        exact (Functor.congr_map (ObjectProperty.ι _ ⋙ Transport.Frame.points _) (cover.kills i _ ⟨by omega, by have := mem.2; omega⟩)).trans (Functor.map_zero ..)
      have new {a b} (p : (j + (d + 1)) • 𝔸.h = a) (q : a + y = b) x : E.M.act a b (𝕋.base.flat.all.of y 1) x ∈ (Products.Rough.twist S g).1 b := by
        subst p q
        have := link.kills (b := (j + (d + 1)) • 𝔸.h + y) (by
          convert (Weak.ample H).add (v := (1 : ℝ) • 𝔸.h + y) (ample_nsmul am (n := j + d) (by have := mem_Icc.1 m; omega)) (((cover.small.dom i).of_le (A := Y.all.rich H) nef (Nat.cast_inv_le_one N)).1) using 1; module)
          _ mem (le_add_of_nonneg_right (cover.small _ i).1) (old (by module) (by module) (add_sub_cancel_left ..).symm) x
        rwa [add_sub_cancel_left] at this
      exact ModuleCat.hom_ext (LinearMap.ext ((Submodule.mkQ_surjective _).forall.2 fun x => (Submodule.Quotient.mk_eq_zero _).2 (new (by module) (by module) x)))
  refine ⟨E, Products.Rough.twist S g, Q, has, fun x m => by grw [below x ⟨m.1.le, m.2⟩, t x m, ← mul_assoc], probe, ?_, ?_, by simpa only [mul_assoc] using! And.intro near full⟩ <;> rw [mul_assoc]
  exacts [link.mono le_self_add, (free · |>.mono le_self_add)]

end

namespace ModuleRankFunction
variable {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange Y} [∀ i, Fact (X.IsBig (H i))] (μ : ModuleRankFunction 𝒰 (fun i => (𝕋 i).base.flat) H)

def final (M : Ground H 𝕋) : ℝ := μ.ground fun i => ((M i).twist ((d + 1) • μ.h i)).twist (1 • μ.h i)

def Reads (C : ℝ) (o : ℕ) (σ : ∀ i, Stability ((𝕋 i).base.flat.Cx (H i))) (t : ∀ i, Test (H i)) : Prop := ∀ {Q e ε}, Ranks.IsDeep 𝒰 (L := fun i => own (μ.am i) (μ.κ i)) Q →
  (∀ᶠ i in 𝒰, IsTestObject C (μ.h i) (σ i) ((tw _ _ (o • μ.h i)).obj (Q i)) ∧ ∀ n ∈ Icc 1 μ.N, Transport.Frame.irreg (Q i) (n • μ.h i) ≤ e) → 0 < ε →
    ∀ᶠ i in 𝒰, |μ.σ (fun i => coh 0 (Q i)) - value (Y := (𝕋 i).base.flat) (t i) ((tw _ _ (-((2 * d + 3) • μ.h i))).obj (Q i))| ≤ μ.N * e + ε

theorem isRank_final (am : ∀ i, IsAmple (Y.all.rich (H i)) (μ.h i)) (κ : ∀ i, Ranks.Kind (Y.all.deg (H i))) (le : last d μ.N + (3 * μ.N ^ 2 + 4 * reward d μ.N) + 1 + (d + 1) ≤ N) :
    IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (κ i)) N μ.final :=
  isRank_twist (isRank_twist (μ.isRank am (fun i => kind Y (H i) ∅) (N := last d μ.N + (3 * μ.N ^ 2 + 4 * reward d μ.N)) le_self_add (mod_cast le_add_self))
    (fun i => kind Y (H i) ∅) 1 le_rfl) κ (d + 1) le

set_option maxHeartbeats 800000 in
theorem final_near {C o σ t m e ε} (rows : μ.Reads C o σ t) {E : ∀ i, (𝕋 i).base.flat.Sheaf (H i)} {S : ∀ i, Products.GradedSubmodules (E i).M} {M : Ground H 𝕋} {Q : ∀ i, (𝕋 i).base.flat.Cx (H i)}
    (deep : Ranks.IsDeep 𝒰 (L := fun i => own (μ.am i) (μ.κ i)) Q) (pos : 0 < ε)
    (k : ∀ᶠ i in 𝒰, Linked (μ.h i) (last d μ.N) η ((((rowModuleFunctor _ _).obj (M i)).twist ((d + 1) • μ.h i)).twist (1 • μ.h i)) (S i) ∧
      IsClose (μ.h i) μ.N e ((Products.GradedSubmodules.quot (S i)).twist ((d + 1) • μ.h i)) (Q i) ∧ IsTestObject C (μ.h i) (σ i) ((tw _ _ (o • μ.h i)).obj (Q i)) ∧
      ∀ j ≤ last d μ.N, len ((M i).obj (j • μ.h i + 1 • μ.h i + (d + 1) • μ.h i)) ≤ m) :
    ∀ᶠ i in 𝒰, |μ.final M - value (t i) ((tw _ _ (-((2 * d + 3) • μ.h i))).obj (Q i))| ≤ (10 * μ.N ^ 2 + 2 * reward d μ.N) * η + (2 * μ.N ^ 2 * e + (μ.N * e + ε)) := by
  let F : μ.Mod := @ModuleRankFunction.Mod.mk _ _ _ _ _ _ _ _ μ (fun i => Products.GradedSubmodules.quot (S i)) (fun i => hasLengths_quot (M := (E i).M)) ⟨m + 2 * η, k.mono fun i k j l => by
    rw [mem_Icc] at l
    have := (k.1.ex_le (E i) (n := j + (d + 1)) ⟨by omega, by unfold last; omega⟩).trans (add_le_add_left (k.2.2.2 _ (by unfold last; omega)) _)
    rw [add_smul] at this
    exact (congrArg ENNReal.toReal (QuaternionForms.Rk.top_bot_quotient _)).trans_le this⟩
  have h₁ := ModuleRankFunction.ground_linked (μ := μ) (E := F) (S := ⊥) (M := fun i => ((M i).twist ((d + 1) • μ.h i)).twist (1 • μ.h i)) (η := η)
    ⟨m, k.mono fun i k j l => k.2.2.2 j (mem_Icc.1 l).2⟩ (k.mono fun i k => by rw [gradedPoints_obj_twist, gradedPoints_obj_twist]; exact k.1.quot)
  have h₂ := rank_close μ (M := fun i => (F.M i).twist ((d + 1) • μ.h i)) (η := e) deep (ModuleRankFunction.Mod.isFit (E := F) ⊤ ⊥) (fun i => (GrMod.twistF _ _ _).map (ofWhole (F.M i)))
    (fun i _ => isIso_ofWhole (M := F.M i) _) (k.mono fun _ k => k.2.1)
  filter_upwards [rows deep (e := e) (k.mono fun i k => ⟨k.2.2.1, fun j l => let ⟨_, _, _, c⟩ := k.2.1; (c j l).2.2⟩) pos] with i h₃
  exact (abs_sub_le ..).trans (add_le_add h₁ ((abs_sub_le ..).trans (add_le_add h₂ h₃)))

end ModuleRankFunction

end FormsAsCovers.Summit.Robustness.Values
