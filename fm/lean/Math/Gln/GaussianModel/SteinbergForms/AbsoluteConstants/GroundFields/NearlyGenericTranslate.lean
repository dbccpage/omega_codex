import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.Defs
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Points.LimitAtInfinity
import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Constants

noncomputable section
namespace SteinbergForms.GroundFieldExtension
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Constants SteinbergRankThree.Constants.Points Lin.Sub Filter Topology

variable {L k K : Lin} [World L] [HasCopies L] [Tensor k] [Complete k] [Tensor K] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z}
  (𝓔 : Enlargement N k K) {ι : Type} [Finite ι] {A : L.Sub ι} {ε u : ℝ}

structure Pair where
  Ω : Lin
  [tensor : Tensor Ω]
  old : Maass.PPoint N.field Ω
  const : SitedFieldEmbedding k Ω
  base {ι : Type} [Finite ι] {X : L.Sub ι} : Neutral X → old X = const (𝓔.base X)

attribute [instance] Pair.tensor

variable (N) in
abbrev CoverTest := {t : RankTest L // N.field t.2.2.2}

namespace Pair
variable {𝓔} {I : Type} (x : I → Pair 𝓔)
omit [HasCopies L]

theorem hasLim (a : N.field A) : HasLim fun i => (x i).old A := .of_imp (K := fun _ => L) (fun _ => A) fun i _ => (x i).old.on a

theorem exists_point_eq_ultralimit (𝒰 : Ultrafilter I) : ∃ ξ : Maass.PPoint N.field (FieldUltraproduct 𝒰 fun i => (x i).Ω),
    ∀ {ι : Type} [Finite ι] {A : L.Sub ι}, N.field A → ξ A = ulim 𝒰 fun i => (x i).old A :=
  ⟨.ofLin (.ulim 𝒰 fun i => (x i).old.toPoint), fun a => by simp [a]⟩

def Keeps (x : Pair 𝓔) (s : Finset (CoverTest N)) (η : ℝ) : Prop := ∀ t ∈ s, rk (t.1.2.2.2.map t.1.2.2.1) - η ≤ rk ((x.old t.1.2.2.2).map t.1.2.2.1)

end Pair

theorem exists_near_of_emb (a : N.field A) (X : k.Sub ι) (e : 0 < ε) (sign : |u| = 1) : ∃ n, ∀ z : Fin (n + 1) → Z, Points.Spread z →
    ∀ {Ω : Lin} [Tensor Ω] (ξ : PartialFieldEmb N.field Ω) (j : SitedFieldEmbedding k Ω), (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Neutral X → ξ X = j (𝓔.base X)) →
      ∃ i, u * (exc (ξ (N.act (z i) A)) (j X) - exc (𝓔.old A) (𝓔.const X)) < ε := by
  obtain ⟨S, s, o⟩ := exists_on X
  obtain ⟨T, n, w, m, Γ, -, d, neutral, h⟩ := exists_presents (ε := ε / 3) N a s (by positivity)
  refine ⟨n, fun z spread Ω _ ξ j base => ?_⟩
  have x := (h ξ z spread).elim fun _ h => h.abs_sum_le (On.compl (j.on o) d.symm)
  have y := (h 𝓔.old z spread).elim fun _ h => h.abs_sum_le (On.compl (𝓔.const.on o) d.symm)
  simp only [base neutral, 𝓔.eq_const_base neutral, ← Lax.map_right, ← Hom.map_inf, Emb.rk_eq, 𝓔.rk_act_inf _ a] at x y
  have k := (abs_sub _ _).trans (add_le_add y x)
  simp only [← Finset.sum_sub_distrib, sub_sub_sub_cancel_right] at k
  refine (Finset.exists_lt_of_sum_lt (s := .univ) (g := fun _ => ε) ?_).imp fun _ => And.right
  simp only [excess_eq_rank_sub_rank_inf₂, ξ.rk_eq (N.act.mem _ a), (N.act _).rk_eq a, 𝓔.old.rk_eq a, sub_sub_sub_cancel_left, ← Finset.mul_sum]
  refine (le_abs_self _).trans_lt ?_
  grw [abs_mul, sign, one_mul, k, ← mul_add, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  gcongr; linarith

theorem exists_near_of_keeps (a : N.field A) (X : k.Sub ι) (e : 0 < ε) (sign : |u| = 1) : ∃ n, ∀ z : Fin (n + 1) → Z, Points.Spread z →
    ∃ s, ∃ η > 0, ∀ x : Pair 𝓔, x.Keeps s η → ∃ i, u * (exc (x.old (N.act (z i) A)) (x.const X) - exc (𝓔.old A) (𝓔.const X)) < ε := by
  refine (exists_near_of_emb 𝓔 a X e sign).imp fun n h z spread => ?_
  classical
  by_contra! bad
  choose x keeps bad using fun p : Finset (CoverTest N) × ℕ => bad p.1 (1 / (p.2 + 1)) Nat.one_div_pos_of_nat
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (atTop : Filter (Finset (CoverTest N) × ℕ))
  obtain ⟨ξ, val⟩ := Pair.exists_point_eq_ultralimit x 𝒰
  have ranks {α β : Type} [Finite α] [Finite β] (f : GaussianFoundations.Mat α β) {X} (m : N.field X) : rk (X.map f) ≤ rk ((ξ X).map f) := by
    obtain ⟨g, e⟩ : ∃ g : GaussianFoundations.Mat _ _, ∀ {M : Lin} (Y : M.Sub α), (Y.reindex (Finite.equivFin α)).map g = (Y.map f).reindex (Finite.equivFin β) :=
      ⟨((GaussianFoundations.Mat.pull (Finite.equivFin β).symm).comp f).comp (.pull (Finite.equivFin α)), fun Y => by simp only [reindex_eq_map]; ext; simp⟩
    let t : CoverTest N := ⟨⟨_, _, g, X.reindex (Finite.equivFin α)⟩, Class.reindex _ m⟩
    have := Pair.hasLim x m
    refine le_of_forall_sub_le fun η p => ?_
    obtain ⟨n, l⟩ := exists_nat_one_div_lt p
    rw [val m, ← ultralimit_map₂]
    refine le_rk_ultralimit (le ((eventually_ge_atTop ({t}, n)).mono fun p h => le_trans (sub_le_sub_left ((Nat.one_div_le_one_div h.2).trans l.le) _) ?_))
    simpa [t, e, m] using keeps p t (h.1 (Finset.mem_singleton_self t))
  obtain ⟨i, l⟩ := h z spread (ξ.toPartialFieldEmb fun _ _ X Y x y => by simpa [x, y, ← Lin.Sub.sup_eq_map] using ranks (.fst + .snd) (Class.prod _ x y))
    (.ulim 𝒰 fun p => (x p).const) fun _ _ X n => by simp [val (N.act.constants_le n), Pair.base _ n]
  have := Pair.hasLim x (N.act.mem (z i) a)
  rw [PPoint.toPartialFieldEmb_apply, val (N.act.mem _ a), SitedFieldEmbedding.ultralimit_apply] at l
  exact l.not_ge (ge_of_tendsto' (((tendsto_exc_ultralimit ..).sub_const _).const_mul _) (bad · i))

theorem exists_near_of_valued (a : N.field A) (X : k.Sub ι) (e : 0 < ε) : ∃ n, ∀ z : Fin (n + 1) → Z, Points.Spread z →
    ∃ s : Finset (CoverTest N), ∃ η > 0, ∀ θ₀ > 0, ∀ᶠ θ in atTop, ∀ (x : Pair 𝓔) (_ : ValuedField x.Ω), IsTrivialValuationOn x.const → ∀ c > 0,
      (∀ t ∈ s, rk (t.1.2.2.2.map t.1.2.2.1) - η ≤ test (θ₀ * c) t.1.2.2.1 (x.old t.1.2.2.2)) →
        ∃ i, exc (𝓔.old A) (𝓔.const X) - ε < excMod (θ * c) (x.old (N.act (z i) A)) (x.const X) := by
  refine (exists_near_of_keeps (u := -1) 𝓔 a X e (by simp)).imp fun n h z spread => (h z spread).imp fun s => .imp fun η => .imp_right fun h θ₀ p => ?_
  rw [eventually_atTop]
  by_contra! bad
  choose θ big x valued u c pos keeps bad using fun m : ℕ => bad m
  obtain ⟨V, -⟩ := exists_valuedProd (hyperfilter ℕ) (fun m => (x m).Ω) (.of_forall pos)
  obtain ⟨ξ, val⟩ := Pair.exists_point_eq_ultralimit x (hyperfilter ℕ)
  replace u := Eventually.of_forall (f := (hyperfilter ℕ).1) fun m => Tests.TrivialAlong.scale (t := Tests.of _) (u m) (pos m)
  obtain ⟨ξ, val⟩ : ∃ ξ : Maass.PPoint N.field V.K, ∀ {ι : Type} [Finite ι] {A : L.Sub ι}, N.field A → ξ A = V.lim fun m => (x m).old A :=
    ⟨(V.point.toPPoint ⊤).comp ξ fun _ _ _ _ => trivial, fun a => congrArg (V.point ·) (val a)⟩
  obtain ⟨i, l⟩ := h ⟨V.K, ξ, V.base _ u, fun n => by simp [val (N.act.constants_le n), Pair.base _ n, V.base_apply]⟩ fun t m => by
    dsimp only; rw [val t.2]; exact (V.le_test_lim (.of_forall (keeps · t m)) p).trans (test_le_rk_map _ _ p)
  dsimp only at l
  rw [val (N.act.mem _ a), V.base_apply, neg_one_mul, neg_sub, sub_lt_comm] at l
  obtain ⟨t, q, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_excMod_atTop ..).eventually_const_lt l)).exists
  refine l.not_ge (le_of_tendsto (V.tendsto_excMod_lim (.of_forall pos) _ _ q) (Nat.hyperfilter_le_atTop ?_))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop t] with m l
  exact (excMod_le_excMod (mul_pos q (pos m)) (mul_le_mul_of_nonneg_right (l.trans (big m)) (pos m).le) le_rfl le_rfl).trans (bad m i)

end SteinbergForms.GroundFieldExtension
