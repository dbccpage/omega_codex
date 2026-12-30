import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ValuationExtension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.BundleMaps

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Transport GenericFibreTheory.Rational
open Transport.Frame (rowModuleFunctor rowsOf irreg)
open Robustness.Ranks (cohMap side hasSum_side)
open Language.Thick (coh len_coh)
open FormsAsCovers.Shear (tw)
open Hall.Angles.Regular (pow powMap)
open FormsAsCovers.Hall.Angles.Ordinary (powIso)
open Hall.Angles.Ordinary (Datum centralSectionMatrices action)
open scoped NNReal

variable {G B S K V : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r c k m n : ℕ} {𝔸 𝔹 : Axes 𝒜 r}
  {M N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {β : Budget G} {ν μ : ℝ≥0} {a g : G} [AddCommGroup V] [Module ℝ V] {p q : G → V} {X Y Z : 𝔹.Mod Kᵐᵒᵖ}

theorem Budget.BoundedOnLevel.rescale {f} (h : (β.scale (k * ν)).BoundedOnLevel n f) (l : k ≤ c) : (β.scale ν).BoundedOnLevel (n + c) f := fun a m => (h a (β.anti (by omega) m)).trans <| by
  have := β.nonneg
  simp only [Budget.scale]; push_cast
  grw [show (k : ℝ) ≤ 2 ^ c from mod_cast l.trans Nat.lt_two_pow_self.le]; exact le_of_eq (by ring)

theorem exists_into [HasLengths N] (f : M ⟶ N) (Z : GradedSubmodules N) (h : ∀ a v, f.app a v ∈ Z.1 a) :
    ∃ g : M ⟶ GradedSubmodules.mod Z, (∀ a v, (g.app a v).1 = f.app a v) ∧ ∀ a, cokerLen g a ≤ ex (Z.1 a) (f.app a).hom.range :=
  ⟨⟨fun a => ModuleCat.ofHom ((f.app a).hom.codRestrict _ (h a)), fun _ _ x => ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (hom_act f x v))⟩, fun _ _ => rfl, fun a =>
    (ex_mono (U' := (Z.1 a).comap (Z.1 a).subtype) (A' := (f.app a).hom.range.comap (Z.1 a).subtype) (fun v _ => v.2) fun _ m => LinearMap.mem_range.2
      ((LinearMap.mem_range.1 (Submodule.mem_comap.1 m)).imp fun _ e => Subtype.ext e)).trans (ex_comap_le ..)⟩

theorem len_coh_shift (X : 𝔹.Mod Kᵐᵒᵖ) (o j : ℤ) (a) : RamanujanBound.len ((coh j (X⟦o⟧)).obj a) = RamanujanBound.len ((coh (j + o) X).obj a) := by simp [len_coh, Transport.Frame.homologyLength_shift]

theorem hasSum_irreg (X : 𝔹.Mod Kᵐᵒᵖ) (a) : HasSum (Set.indicator {0}ᶜ fun j => RamanujanBound.len ((coh j X).obj a)) (irreg X a) := by
  rw [Robustness.Ranks.irreg_eq, ← Set.Iio_union_Ioi, Set.indicator_union_of_disjoint (s := Set.Iio (0 : ℤ)) (t := Set.Ioi 0) (Set.disjoint_left.2 fun _ h => lt_asymm (α := ℤ) h)]; exact (hasSum_side ..).add (hasSum_side ..)

theorem irreg_shift (X : 𝔹.Mod Kᵐᵒᵖ) (o : ℤ) (a) : irreg (X⟦o⟧) a = side {o}ᶜ X a :=
  (hasSum_irreg ..).unique (by convert (Equiv.addRight o).hasSum_iff.2 (hasSum_side {o}ᶜ X a) using 1; ext j; simp [Set.indicator, len_coh_shift])

theorem irreg_congr (e : X ≅ Y) (a) : irreg X a = irreg Y a := by
  simp only [Robustness.Ranks.irreg_eq, side, show X.obj.hl a = Y.obj.hl a from funext (Large.cohomologyLength_congr₂ ((isFin _).ι.mapIso e) a)]

theorem irreg_twist (X : 𝔹.Mod Kᵐᵒᵖ) (g a) : irreg ((tw 𝔹 _ g).obj X) a = irreg X (a + g) := by simp [Robustness.Ranks.irreg_eq, side]

theorem irreg_pow (X : 𝔹.Mod Kᵐᵒᵖ) (a) : ∀ k, irreg (pow X k) a ≤ k * irreg X a
  | 0 => (Robustness.Ranks.irreg_le_row ..).trans (by simp [pow, Tests.Mods.row_zero (isZero_zero _)])
  | k + 1 => (Robustness.Ranks.irreg_ext (.biprod (pow X k) X) a).trans (by push_cast; linarith [irreg_pow X a k])

theorem additive_chi (a) : TriAdditive fun X : 𝔹.Mod Kᵐᵒᵖ => X.obj.chi a := fun X _ Z t => Large.chi_add (FinPart.isExt_iff.1 t) X.2 Z.2 _

theorem len_coh_le (t : IsExt X Y Z) (j a) : RamanujanBound.len ((coh j Y).obj a) ≤ RamanujanBound.len ((coh j X).obj a) + RamanujanBound.len ((coh j Z).obj a) := by
  simpa [side, len_coh] using Robustness.Ranks.side_ext t {j} a

theorem irreg_cone {f : X ⟶ Y} {q : Y ⟶ Z} (t : IsTri f q) (a) :
    irreg Z a ≤ irreg Y a + irreg X a + kerLen ((rows K 𝔹).map f) a ∧ irreg (Z⟦(-1 : ℤ)⟧) a ≤ irreg Y a + irreg X a + cokerLen ((rows K 𝔹).map f) a := by
  have sum := (hasSum_irreg Y a).add ((Equiv.addRight 1).hasSum_iff.2 (hasSum_irreg X a))
  have le j := len_coh_shift X 1 j a ▸ len_coh_le t.isExt.rot j a
  have := length_range_rowModule_map (cohMap f) a
  constructor
  · refine hasSum_le (fun j => ?_) (hasSum_irreg Z a) (sum.add (hasSum_ite_eq (-1) _))
    rcases eq_or_ne j 0 with rfl | h; simp
    rcases eq_or_ne j (-1) with rfl | k; swap; simpa [h, k, add_eq_zero_iff_eq_neg] using le j
    have ⟨_, d⟩ := t
    have u := Robustness.Ranks.ker_le (X := Z⟦(-1 : ℤ)⟧) (q := f) ⟨_, Pretriangulated.inv_rot_of_distTriang _ d⟩ a
    have w := Robustness.Ranks.len_tri (X := Z⟦(-1 : ℤ)⟧) (q := f) ⟨_, Pretriangulated.inv_rot_of_distTriang _ d⟩ a
    rw [Robustness.Ranks.len_shift] at u
    have : RamanujanBound.len ((coh (-1) Z).obj a) ≤ RamanujanBound.len ((coh (-1) Y).obj a) + kerLen ((rows K 𝔹).map f) a := by
      linarith [dim_range_eq_sub_dim_ker (((rows K 𝔹).map f).app a).hom, length_top_rowModule (coh 0 X) a]
    simpa using this
  · rw [irreg_shift]
    refine hasSum_le (fun j => ?_) (hasSum_side _ Z a) (sum.add (hasSum_ite_eq 0 _))
    rcases eq_or_ne j (-1) with rfl | k; simp
    rcases eq_or_ne j 0 with rfl | h; swap; simpa [h, k, add_eq_zero_iff_eq_neg] using le j
    have : RamanujanBound.len ((coh 0 Z).obj a) ≤ RamanujanBound.len ((coh 1 X).obj a) + cokerLen ((rows K 𝔹).map f) a := by
      linarith [Robustness.Ranks.coker_le t a, Robustness.Ranks.len_tri t a, ex_of_le (le_top : (((rows K 𝔹).map f).app a).hom.range ≤ ⊤), length_top_rowModule (coh 0 Y) a]
    simpa using this

variable (V) in
def twisting (h : G) : Polynomial ℝ →ₐ[ℝ] Module.End ℝ (G → V) := Polynomial.aeval (LinearMap.funLeft ℝ V (· + h))

theorem twisting_pow (h : G) (k : ℕ) (p) : twisting V h (.X ^ k) p = fun o => p (o + k • h) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => rw [pow_succ, map_mul, Module.End.mul_apply, ih]; simp [twisting, succ_nsmul, add_assoc]

def stepPoly (d : Datum) (t : ℕ) : Polynomial ℝ := (if d.a < d.b then 1 else -1 : ℝ) • ((d.b : ℝ) • .X ^ t - (d.a : ℝ) • 1)

namespace Valued

variable {v : Valued 𝔸 M β c V} [HasLengths M] [HasLengths N]

theorem Gives.rescale (h : v.Gives n (k * ν) N p) (l : k ≤ c) : v.Gives (n + c) ν N p :=
  have le : 2 ^ n * (k * ν) ≤ 2 ^ (n + c) * ν := by grw [show (k : ℝ≥0) ≤ 2 ^ c from mod_cast l.trans Nat.lt_two_pow_self.le]; exact le_of_eq (by ring)
  h.imp fun _ ⟨h, z⟩ => ⟨⟨h.card.trans le, h.src.rescale l, h.tgt.rescale l, h.ker.rescale l, h.coker.rescale l⟩, fun o m => v.mono (z o (β.anti (by omega) m)) le⟩

set_option maxHeartbeats 600000 in
open Robustness.Hodge (Idx delta) in
theorem Gives.koszul (h : v.Gives n ν N p) (big : 2 ^ (r + 1) ≤ c) :
    v.Nil (n + (r + 2) * (35 * c) + 55 * c) ν (twisting V 𝔸.h ((1 - .X) ^ (r + 1)) p) := by
  let T (j : ℕ) := power (N.twist (j • 𝔸.h)) (Idx r j)
  let D (j : ℕ) : T j ⟶ T (j + 1) := ⟨fun a => ModuleCat.ofHom (delta 𝔸 N j (j + 1 : ℕ) (a + j • 𝔸.h) (a + (j + 1) • 𝔸.h)),
    fun a b x => ModuleCat.hom_ext (LinearMap.ext fun v => by
      have := Robustness.Hodge.times_delta (𝔸 := 𝔸) (M := N) (p := j) (q := (j + 1 : ℕ)) (s := x) (show a + j • 𝔸.h + 𝔸.h = a + (j + 1) • 𝔸.h by module)
        (show b + j • 𝔸.h + 𝔸.h = b + (j + 1) • 𝔸.h by module) v
      exact this.symm)⟩
  have le (j : ℕ) (a) : ex ((D j).app a).hom.ker (Robustness.Hodge.bounds 𝔸 N j (a + j • 𝔸.h)) ≤ submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : GradedSubmodules N) a := by
    obtain _ | ⟨⟨U, e⟩⟩ := isEmpty_or_nonempty (Idx r j)
    · exact (Rk.real_eq_zero (Subsingleton.elim ..).le).trans_le (submoduleKoszulLength_nonneg 𝔸.mem ..)
    refine ENNReal.toReal_le_of_le_ofReal (submoduleKoszulLength_nonneg 𝔸.mem ..) ?_
    grw [submoduleKoszulLength_top_eq_sum_homology, ← single_le_sum_of_canonicallyOrdered (i := j) (mem_range.2 (by have := card_finset_fin_le U; omega)), Robustness.Hodge.homol, Transport.Frame.gauge_eq,
      Robustness.Hodge.cycles_eq (q := (j + 1 : ℕ)) (c := a + (j + 1) • 𝔸.h) rfl (by module)]; rfl
  have main (j) : j ≤ r + 2 → v.Gives (n + (r + 2) * (21 * c) + 50 * c + j * (14 * c)) ν (GradedSubmodules.mod (pre (D j) ⊥))
      (-(-1 : ℝ) ^ j • twisting V 𝔸.h (∑ i ∈ range j, ((-1) ^ i * (r + 1).choose i : ℝ) • .X ^ i) p) := by
    induction j with intro l
    | zero =>
      have : IsEmpty (Idx r ((0 : ℕ) - 1)) := ⟨fun U => by have := U.2; omega⟩
      refine (Gives.small (N := GradedSubmodules.mod (pre (D 0) ⊥)) (h.reg.of_le fun a => ?_)).cast (by simp)
      refine (length_top_subtype ((D 0).app a).hom.ker).trans_le (le_trans (ex_mono le_rfl ?_) (le 0 a))
      rintro _ ⟨x, rfl⟩; rw [Subsingleton.elim x 0, map_zero]; rfl
    | succ j ih =>
      have e : Idx r j ≃ Fin ((r + 1).choose j) := Fintype.equivFinOfCardEq (by simp [Idx])
      have mid := (((h.twists j).pow _).rescale ((Nat.choose_le_two_pow (r + 1) j).trans big)).congr (N' := T j) (tuple fun U => entry (e U)) fun _ => e.bijective.comp_right
      obtain ⟨g, eq, coker⟩ := exists_into (D j) (pre (D (j + 1)) ⊥) fun a x => by
        have := Robustness.Hodge.delta_delta (𝔸 := 𝔸) (M := N) (o := j) (p := (j + 1 : ℕ)) (q := (j + 1 + 1 : ℕ)) rfl rfl (show a + j • 𝔸.h + 𝔸.h = a + (j + 1) • 𝔸.h by module)
          (show a + (j + 1) • 𝔸.h + 𝔸.h = a + (j + 1 + 1) • 𝔸.h by module) x
        exact this
      refine ((mid.mono (by nlinarith [Nat.zero_le (j * c)])).quot (f := GradedSubmodules.incl (pre (D j) ⊥)) (g := g) ⟨fun _ v => Subtype.ext ((eq ..).trans v.2), le_ker fun _ => Subtype.val_injective,
        .zero fun _ _ => (Rk.real_eq_zero fun v z => LinearMap.mem_range.2 ⟨⟨v, (eq ..).symm.trans (congrArg Subtype.val z)⟩, rfl⟩).le, h.reg.mono.of_le fun a => ?_⟩ (ih (by omega))).cast ?_ (by linarith)
      · have := le (j + 1) a
        rw [Robustness.Hodge.bounds_eq (o := j) (a := a + j • 𝔸.h) (by simp) (by module)] at this
        exact (coker a).trans this
      · rw [sum_range_succ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, twisting_pow, pow_succ]
        obtain e | e := neg_one_pow_eq_or ℝ j <;> rw [e] <;> module
  have : IsEmpty (Idx r (r + 2 : ℕ)) := ⟨fun U => by have := U.2; have := card_finset_fin_le U.1; omega⟩
  have last := ((main _ le_rfl).unique (Gives.zero (n := n) inferInstance).mono).mono (m := n + (r + 2) * (35 * c) + 55 * c) (by linarith)
  rw [show ∑ i ∈ range (r + 2), ((-1) ^ i * (r + 1).choose i : ℝ) • (.X ^ i : Polynomial ℝ) = (1 - .X) ^ (r + 1) by
    rw [← neg_add_eq_sub, add_pow]; exact sum_congr rfl fun i _ => by rw [neg_pow (.X : Polynomial ℝ)]; simp [Algebra.smul_def]; ring] at last
  obtain e | e := neg_one_pow_eq_or ℝ (r + 2) <;> rw [e] at last
  exacts [by simpa using last.neg, by simpa using last]

variable (v) in
structure Rates (n : ℕ) (ν : ℝ≥0) (X : 𝔹.Mod Kᵐᵒᵖ) (p : G → V) : Prop where
  near : (β.scale ν).BoundedOnLevel n (irreg X)
  gives : v.Gives n ν (rowsOf X) p

theorem short_of_tri {f : X ⟶ Y} {q : Y ⟶ Z} (t : IsTri f q) (x : β.BoundedOnLevel n (irreg X)) (z : β.BoundedOnLevel n (irreg Z)) : Short β n ((rows K 𝔹).map f) ((rows K 𝔹).map q) :=
  ⟨fun a => (rows_tri t a).1, z.of_le fun a => (rows_tri t a).2.1, .zero fun a _ => (rows_tri t a).2.2.1.le, x.of_le fun a => (rows_tri t a).2.2.2⟩

namespace Rates

theorem mono (h : v.Rates n ν X p) (l : n ≤ m := by omega) : v.Rates m ν X p := ⟨h.1.mono, h.2.mono⟩

theorem iso (h : v.Rates n ν X p) (e : X ≅ Y) : v.Rates (n + 15 * c) ν Y p := ⟨h.1.mono.of_le fun a => (irreg_congr e a).ge, h.2.iso ((rows K 𝔹).mapIso e)⟩

protected theorem pow (h : v.Rates n ν X p) (k : ℕ) : v.Rates (n + 19 * c) (k * ν) (pow X k) ((k : ℝ) • p) := by
  obtain ⟨i, π, e, sum⟩ := exists_summands X k
  let F := rows K 𝔹
  have all (a x) : ∑ j, ((F ⋙ GrMod.eval 𝒜 _ a).map (i j)).hom (((F ⋙ GrMod.eval 𝒜 _ a).map (π j)).hom x) = x := by
    simpa only [Functor.map_sum, Functor.map_comp, CategoryTheory.Functor.map_id, ModuleCat.hom_sum, LinearMap.sum_apply] using! congr(((F ⋙ GrMod.eval 𝒜 _ a).map $sum).hom x)
  refine ⟨(h.1.mul k fun a => irreg_pow X a k).mono, ((h.2.pow k).pull (tuple fun j => F.map (π j))
    (le_ker fun a x y z => (all a x).symm.trans ((sum_congr rfl fun j _ => congrArg _ (congrFun z j)).trans (all a y)))
    (le_coker fun a x => ⟨∑ j, ((F ⋙ GrMod.eval 𝒜 _ a).map (i j)).hom (x j), funext fun l => (map_sum ((F ⋙ GrMod.eval 𝒜 _ a).map (π l)).hom ..).trans ?_⟩)).mono⟩
  simp only [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, e]
  rw [Fintype.sum_eq_single l fun j n => by rw [ite_eq_right n, Functor.map_zero]; rfl, ite_eq_left rfl, CategoryTheory.Functor.map_id]; rfl

theorem many (h : v.Rates n ν X p) (m : ℕ) (l : k ≤ c) : v.Rates (n + 19 * c + c) (m * ν) (pow X (m * k)) ((m * k : ℝ) • p) := by
  have := h.pow (m * k)
  rw [Nat.cast_mul, Nat.cast_mul, mul_comm (m : ℝ≥0), mul_assoc] at this; exact ⟨this.1.rescale l, this.2.rescale l⟩

protected theorem twist (h : v.Rates n ν X p) (l : k ≤ c) : v.Rates (n + c * (21 * c) + 30 * c) ν ((tw 𝔹 _ (k • 𝔸.h)).obj X) (twisting V 𝔸.h (.X ^ k) p) :=
  ⟨(h.1.boundedOnLevel_shift v.ok k).of_le fun _ => (irreg_twist ..).le,
    ((h.2.twists k).iso (N' := rowsOf _) ((rowModuleFunctor _ 𝒜).mapIso (Rate.Fast.rows_tw 0 (k • 𝔸.h) X).some.symm)).cast (twisting_pow ..).symm (by nlinarith)⟩

theorem quot (h : v.Rates n ν Y p) (k : v.Rates n ν X q) (z : (β.scale ν).BoundedOnLevel n (irreg Z)) : IsExt X Y Z → v.Rates (n + 14 * c) ν Z (p - q)
  | ⟨_, _, t⟩ => ⟨z.mono, h.2.quot (short_of_tri t k.1 z) k.2⟩

theorem sub (h : v.Rates n ν Y p) (k : v.Rates n ν Z q) (z : (β.scale ν).BoundedOnLevel n (irreg X)) : IsExt X Y Z → v.Rates (n + 14 * c) ν X (p - q)
  | ⟨_, _, t⟩ => ⟨z.mono, h.2.sub (short_of_tri t z k.1) k.2⟩

variable [Module ℝ G] [Algebra ℚ Kᵐᵒᵖ] {A : Language.Rich 𝔹}

structure _root_.FormsAsCovers.Summit.Products.Rough.Fits (r c L : ℕ) (d : Datum) (t : ℕ) : Prop where
  eq : d.η * L = t
  le : t ≤ c ∧ seedReach r d * t ≤ c ∧ d.a ≤ c ∧ d.b ≤ c ∧ min d.a d.b * (2 ^ (r + 1) * (r + 2)) ≤ c ∧ d.η * d.b ≤ c

set_option maxHeartbeats 400000 in
theorem step {L t d} {x : Arrow (centralSectionMatrices A.divisible).𝒞} (h : v.Rates n ν X p) (deg : 𝔹.h = L • 𝔸.h) (fit : Fits r c L d t) (full : IsFull K A d m x.hom) :
    letI o : ℤ := if d.a < d.b then 0 else -1; letI Z : 𝔹.Mod Kᵐᵒᵖ := (action A.divisible Kᵐᵒᵖ).cone X x
      v.Rates (n + c * (21 * c) + 100 * c) (m * ν) (Z⟦o⟧) ((m : ℝ) • twisting V 𝔸.h (stepPoly d t) p) ∧ (Z⟦o⟧).obj.chi = (m : ℝ) • twisting ℝ 𝔸.h (stepPoly d t) X.obj.chi := by
  have := v.big
  obtain ⟨l₁, l₂, l₃, l₄, l₅, -⟩ := fit.le
  have e : A.divisible.deg (1 * d.η) = t • 𝔸.h := by
    rw [Language.Rich.deg_eq, deg, one_mul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, show (d.η * L : ℝ) = t from mod_cast fit.eq]
  let α := action A.divisible Kᵐᵒᵖ
  obtain ⟨U, W, Z, f, q, hZ, tri, ⟨u⟩, ⟨w⟩, rank⟩ : ∃ (U W Z : 𝔹.Mod Kᵐᵒᵖ) (f : U ⟶ W) (q : W ⟶ Z), α.cone X x = Z ∧ IsTri f q ∧ Nonempty (U ≅ pow X (m * d.a)) ∧
      Nonempty (W ≅ pow ((tw 𝔹 _ (t • 𝔸.h)).obj X) (m * d.b)) ∧ ∀ a, RamanujanBound.rank ((cohMap ((α.on X).map x.hom)).app a) = dm (((rows K 𝔹).map f).app a).hom.range :=
    ⟨_, _, _, (α.on X).map x.hom, _, rfl, (IsTri.cone _).choose_spec.choose_spec, ⟨(α.on X).mapIso full.left.some ≪≫ powMap (α.on X) .. ≪≫ powIso (α.unit X) _⟩,
      e ▸ ⟨(α.on X).mapIso full.right.some ≪≫ powMap (α.on X) .. ≪≫ powIso (α.twist d.η X) _⟩, fun a => (length_range_rowModule_map ..).symm⟩
  rw [hZ]
  have left := ((h.many m l₃).iso u.symm).mono (m := n + c * (21 * c) + 65 * c)
  have right := (((h.twist l₁).many m l₄).iso w.symm).mono (m := n + c * (21 * c) + 65 * c)
  have both := right.1.add (n := n + c * (21 * c) + 65 * c + 1) left.1 fun _ => le_rfl
  have size {U X : 𝔹.Mod Kᵐᵒᵖ} {k} (e : U ≅ pow X k) (a) : rowLen (rowsOf U) a ≤ k * RamanujanBound.len ((coh 0 X).obj a) := by
    refine ((length_top_rowModule ..).trans (len_congr ((Robustness.Ranks.At 𝔹 _ a).mapIso e))).trans_le ?_
    clear e; induction k with
    | zero => simpa [pow] using (Robustness.Ranks.len_eq_zero (Large.isZero_iff.1 (FinPart.isZero_iff.1 (isZero_zero (𝔹.Mod Kᵐᵒᵖ))) a 0)).le
    | succ k ih => exact (len_coh_le (.biprod (pow X k) X) 0 a).trans (by push_cast; linarith)
  have gap : (β.scale (m * ν)).BoundedOnLevel (n + c + c) fun a =>
      (m * min d.a d.b : ℕ) * RamanujanBound.len ((coh 0 X).obj (if d.a < d.b then a else a + t • 𝔸.h)) - dm (((rows K 𝔹).map f).app a).hom.range := .rescale (fun a mem => by
    have := full.rank (X := X) (c := a) e fun j l => (congrArg _ (by module)).trans_le
      (h.1.shift (n := n + c) v.ok (j * t) (by grw [Int.natAbs_mul, l, Int.natAbs_natCast, l₂]) a mem)
    rw [rank] at this; simp only [Budget.scale] at this ⊢; push_cast at this ⊢; linarith only [this]) l₅
  have chi := additive_chi (𝔹 := 𝔹) (K := K)
  have many (X : 𝔹.Mod Kᵐᵒᵖ) (k a) : (pow X k).obj.chi a = k * X.obj.chi a := Hall.Angles.Regular.additive_pow (s := A.divisible.setting Kᵐᵒᵖ one_pos) (chi a) X k
  have diff (a) : W.obj.chi a - U.obj.chi a = m * (d.b * X.obj.chi (a + t • 𝔸.h) - d.a * X.obj.chi a) := by
    rw [(chi a).iso u, (chi a).iso w, many, many]; simp [Large.chi]; ring
  by_cases l : d.a < d.b
  · have z := (shiftFunctorZero (𝔹.Mod Kᵐᵒᵖ) ℤ).app Z
    rw [ite_eq_left l]; refine ⟨?_, funext fun a => ?_⟩
    · convert ((right.mono.quot left.mono (both.add (n := n + c * (21 * c) + 66 * c) gap fun a => (irreg_cone tri a).1.trans (add_le_add le_rfl ?_)) tri.isExt).iso
        z.symm).mono (m := n + c * (21 * c) + 100 * c) using 1
      · simp only [stepPoly, ite_eq_left l, map_smul, map_sub, map_one, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply]; module
      · rw [ite_eq_left l, min_eq_left l.le]; linarith only [size u a, dim_range_eq_sub_dim_ker (((rows K 𝔹).map f).app a).hom]
    · refine (((chi a).iso z).trans (eq_sub_of_add_eq' (chi a tri.isExt).symm)).trans ((diff a).trans ?_); simp [-map_pow, stepPoly, l, twisting_pow]
  · rw [ite_eq_right l]; refine ⟨?_, funext fun a => ?_⟩
    · convert (left.mono.sub right.mono (both.add (n := n + c * (21 * c) + 66 * c) gap fun a => (irreg_cone tri a).2.trans (add_le_add le_rfl ?_))
        tri.isExt.inv).mono (m := n + c * (21 * c) + 100 * c) using 1
      · simp only [stepPoly, ite_eq_right l, map_smul, map_sub, map_one, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply]; module
      · have k := size w a
        rw [len_congr (Robustness.Ranks.exists_twist X rfl).choose] at k
        rw [ite_eq_right l, min_eq_right (not_lt.1 l)]; linarith only [k, ex_of_le (le_top : (((rows K 𝔹).map f).app a).hom.range ≤ ⊤)]
    · refine (eq_sub_of_add_eq (chi a tri.isExt.inv).symm).trans ?_
      rw [← neg_sub, diff]; simp [-map_pow, stepPoly, l, twisting_pow]; ring

open scoped Pointwise in
theorem steps {L l steps O T} {t : Datum → ℕ} (made : (seeds K A steps).Made l O T) (deg : 𝔹.h = L • 𝔸.h) (fit : ∀ d ∈ steps, Fits r c L d (t d)) :
    ∃ μ : ℝ≥0, 0 ≤ T ∧ T ≤ c ^ l * μ ∧ ∃ P ∈ ((fun d => stepPoly d (t d)) '' {d | d ∈ steps}) ^ l, ∃ o : ℤ, ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {β} {v : Valued 𝔸 M β c V} {n ν p}
      {X : 𝔹.Mod Kᵐᵒᵖ}, v.Rates n ν X p → v.Rates (n + 15 * c + l * (c * (21 * c) + 115 * c)) (μ * ν) ((Ordinary.apply O X)⟦o⟧) ((μ : ℝ) • twisting V 𝔸.h P p) ∧
        ((Ordinary.apply O X)⟦o⟧).obj.chi = (μ : ℝ) • twisting ℝ 𝔸.h P X.obj.chi := by
  have chi {X Y : 𝔹.Mod Kᵐᵒᵖ} (e : X ≅ Y) : Y.obj.chi = X.obj.chi := funext fun a =>
    ((additive_chi a).iso e).symm
  induction made with
  | nil =>
    refine ⟨1, zero_le_one, by simp, 1, by simp, 0, fun {V _ _ β v n ν p X} h => ?_⟩
    have z := ((shiftFunctorZero (𝔹.Mod Kᵐᵒᵖ) ℤ).app X).symm
    exact ⟨by simpa using! h.iso z, by simpa using! chi z⟩
  | @cons l O T d m x made ok full ih =>
    obtain ⟨μ, T0, le, P, mem, o, ih⟩ := ih
    have η0 := d.pos.1
    refine ⟨μ * m, by positivity, ?_, P * stepPoly d (t d), by rw [pow_succ]; exact Set.mul_mem_mul mem ⟨d, ok.1, rfl⟩,
      (if d.a < d.b then 0 else -1) + o, fun {V _ _ β v n ν p X} h => ?_⟩
    · grw [le, show (d.η * d.b : ℝ) ≤ c from mod_cast (fit d ok.1).le.2.2.2.2.2]; exact le_of_eq (by push_cast; ring)
    obtain ⟨h, e⟩ := h.step deg (fit d ok.1) full
    obtain ⟨h, e'⟩ := ih h
    generalize (if d.a < d.b then 0 else -1 : ℤ) = j at *
    have i : (Ordinary.apply O ((shiftFunctor (𝔹.Mod Kᵐᵒᵖ) j).obj ((action A.divisible Kᵐᵒᵖ).cone X x)))⟦o⟧ ≅ (Ordinary.apply (x :: O) X)⟦j + o⟧ :=
      (shiftFunctor _ o).mapIso ((action A.divisible Kᵐᵒᵖ).shift O _ j).some ≪≫ ((shiftFunctorAdd (𝔹.Mod Kᵐᵒᵖ) j o).app _).symm
    refine ⟨?_, by rw [chi i, e', e]; simp [mul_smul]⟩
    convert (h.iso i).mono (m := n + 15 * c + (l + 1) * (c * (21 * c) + 115 * c)) (by linarith) using 1
    exacts [mul_assoc .., by simp [mul_smul]]

end Rates

end Valued

end FormsAsCovers.Summit.Products.Rough
