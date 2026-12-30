import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.SubquotientRules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Pairs.TwoQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.AgreementViaThirdModule

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Rays

open CategoryTheory CategoryTheory.Limits RamanujanBound RamanujanBound.Axes Transport Generic QuaternionForms Filter
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Rate.Fast (HasRows)
open Transport.Frame (rowModuleFunctor gauge_eq)
open Robustness.Values (Bed IsUniform stage)
open Robustness.Ranks (IsRank)

variable {P ι κ : Type} [Divisors P] {d n : ℕ} {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {η δ m r s : ℝ}

section

variable {K : Type} [GaussianFoundations.Laurent.OpField K] {H : (convex P).Convex} {Q Z M : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {h a : Deg H}

theorem elength_eq_rank_top_bot (A : ModuleCat.{0} Kᵐᵒᵖ) : elen A = Rk (⊤ : Submodule Kᵐᵒᵖ A) ⊥ := (elen_eq_top_bot _).trans (gauge_eq ..)

theorem error_eq {A B : ModuleCat.{0} Kᵐᵒᵖ} (f : A ⟶ B) (fin : elen A ≠ ⊤) : error f = (elen B).toReal - (elen A).toReal + 2 * (Rk f.hom.ker ⊥).toReal := by
  have sum := (Rk.range_add_ker f.hom).trans (elength_eq_rank_top_bot A).symm
  rw [← sum, ENNReal.add_ne_top] at fin
  rw [error, ← sum, ENNReal.toReal_add fin.1 fin.2, erank_gauge, gauge_eq]; ring

theorem error_of_off {A B : ModuleCat.{0} Kᵐᵒᵖ} {f : A ⟶ B} (fin : elen A ≠ ⊤) (pos : 0 ≤ η) (l : Robustness.Exact.off Rk f.hom ≤ .ofReal η) : error f ≤ η := by
  have sum := (Rk.range_add_ker f.hom).trans (elength_eq_rank_top_bot A).symm
  have few := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top l)
  have rank := (ENNReal.add_ne_top.1 (sum ▸ fin)).1
  replace l := (ENNReal.toReal_add few.1 few.2).ge.trans (ENNReal.toReal_le_of_le_ofReal pos l)
  rw [error_eq f fin, ← sum, elength_eq_rank_top_bot, ← Rk.add_of_le (le_top (a := f.hom.range)) bot_le, ENNReal.toReal_add few.2 rank, ENNReal.toReal_add rank few.1]
  linarith only [l]

theorem casts_bare {k} (c : Casts Q M k h n η) (l : η ≤ δ) : Casts Q M (bare 𝕐 H) h n δ :=
  have sub : window (bare 𝕐 H) h n ⊆ window k h n := fun _ => .imp fun _ => .imp_right (.imp_right fun ⟨_, m, _⟩ => m.elim)
  let ⟨f, small⟩ := c.near; ⟨(c.finite <| sub ·), f.mono sub, fun k i => (small k i).trans l⟩

theorem casts_twist {T u} (f : Shadow Q M T) (pos : 0 ≤ η) (k : ∀ j ∈ Finset.Icc 1 n, elen (Q.obj (j • h + u)) ≠ ⊤ ∧ ∃ m, Robustness.Exact.off Rk (f.app ⟨j • h + u, m⟩).hom ≤ .ofReal η) :
    Casts (Q.twist u) (M.twist u) (bare 𝕐 H) h n η := by
  have all : ∀ a ∈ window (bare 𝕐 H) h n, elen (Q.obj (a + u)) ≠ ⊤ ∧ a + u ∈ T := by rintro _ ⟨j, m, rfl | ⟨_, ⟨⟩, -⟩⟩; exact (k j m).imp_right (·.1)
  exact ⟨(all _ · |>.1), ⟨fun a => f.app ⟨a + u, (all a a.2).2⟩, fun a b _ m => f.comm ⟨a + u, _⟩ ⟨b + u, _⟩ (by rwa [add_sub_add_right_eq_sub])⟩, fun j m => error_of_off (k j m).1 pos (k j m).2.2⟩

theorem casts_spaces [Algebra ℚ Kᵐᵒᵖ] (c : Casts Q M (bare 𝕐 H) h n η) (fin : HasRows M) : Casts Q ((rowModuleFunctor _ _).obj (spaces fin)) (bare 𝕐 H) h n η := by
  have : Products.Rough.HasLengths M := fun a => ⟨(elength_eq_rank_top_bot (M.obj a)).symm.trans_ne (fin a)⟩
  obtain ⟨u, null⟩ := Robustness.Exact.exists_points (N := M) (Iso.refl (spaces fin))
  exact add_zero η ▸ c.comp (hasRows_rowModule _) ⟨fun _ => fin _, .of u, fun _ _ => error_of_off (fin _) le_rfl ((null _).trans_le zero_le)⟩

set_option maxHeartbeats 800000 in
theorem casts_pi [Fintype κ] [DecidableEq κ] {Q N : κ → GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {η : κ → ℝ} (k : ∀ l, Casts (Q l) (N l) (bare 𝕐 H) h n (η l)) (f : ∀ l, N l ⟶ M)
    (size : ∀ a, (elen (M.obj a)).toReal = ∑ l, (elen ((N l).obj a)).toReal) (split : ∀ l, ∃ p, f l ≫ p = 𝟙 _ ∧ ∀ j ≠ l, f j ≫ p = 0) :
    Casts (Strong.piMod Q) M (bare 𝕐 H) h n (∑ l, η l) := by
  choose g small using (k · |>.near)
  have long a : elen ((Strong.piMod Q).obj a) = ∑ l, elen ((Q l).obj a) := by simp only [elength_eq_rank_top_bot]; rw [← Rk.pi, Submodule.pi_top, Submodule.pi_univ_bot]
  have fin {a} (m : a ∈ window (bare 𝕐 H) h n) := (long a).trans_ne (ENNReal.sum_ne_top.2 fun l _ => (k l).finite m)
  obtain ⟨F, val⟩ : ∃ F : ∀ a : window (bare 𝕐 H) h n, (Strong.piMod Q).obj a ⟶ M.obj a, ∀ a v, (F a).hom v = ∑ l, ((f l).app a).hom (((g l).app a).hom (v l)) :=
    ⟨fun a => ModuleCat.ofHom (∑ l, ((f l).app a).hom ∘ₗ ((g l).app a).hom ∘ₗ .proj l), fun _ _ => LinearMap.sum_apply ..⟩
  refine ⟨fin, ⟨F, fun a b s m => ModuleCat.hom_ext (LinearMap.ext fun v => ?_)⟩, fun j m => le_trans ?_ (Finset.sum_le_sum fun l _ => small l j m)⟩
  · simp only [ModuleCat.hom_comp, LinearMap.comp_apply, val, map_sum]
    refine Finset.sum_congr rfl fun l _ => .trans (congrArg _ ((congrArg ((g l).app b).hom (Pairs.pi_act (M := Q) m v l)).trans congr($((g l).comm a b m) (v l))))
      (Products.Rough.hom_act (f l) s _)
  generalize (rung m : window (bare 𝕐 H) h n) = a
  have few l : Rk ((g l).app a).hom.ker ⊥ ≠ ⊤ := ne_top_of_le_ne_top ((elength_eq_rank_top_bot ((Q l).obj a)).symm.trans_ne ((k l).finite a.2)) (Rk.mono_left le_top)
  have : Rk (F a).hom.ker ⊥ ≤ ∑ l, Rk ((g l).app a).hom.ker ⊥ := by
    rw [← Rk.pi, Submodule.pi_univ_bot]
    refine Rk.mono_left fun v (z : _ = _) l _ => ?_
    obtain ⟨p, one, zero⟩ := split l
    have := congrArg (p.app a).hom z
    rw [val, map_sum, map_zero, Fintype.sum_eq_single l fun j ne => by exact congr((($(zero j ne)).app a).hom (((g j).app a).hom (v j)))] at this
    exact congr((($one).app a).hom (((g l).app a).hom (v l))).symm.trans this
  replace this := (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun l _ => few l) this).trans_eq (ENNReal.toReal_sum fun l _ => few l)
  simp only [error_eq _ (fin a.2), fun l => error_eq ((g l).app a) ((k l).finite a.2), Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [size, long, ENNReal.toReal_sum fun l _ => (k l).finite a.2]; linarith only [this]

end

variable {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → Summit.Near.EvenSiteBaseChange 𝕐} {h e W : ∀ i, Deg (H i)} {am : ∀ i, IsAmple (𝕐.all.rich (H i)) (h i)}
  {ρ ρ' : Robustness.Values.Ground H 𝕋 → ℝ} {Q Z : ∀ i, GrMod (𝕐.all.deg (H i)) (ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ)}

variable (𝒰 n ρ h Q r η) in
def Reads : Prop := ∃ (M : Robustness.Values.Ground H 𝕋) (m : ℝ), ρ M = r ∧
  ∀ᶠ i in 𝒰, Casts (Q i) ((rowModuleFunctor _ _).obj (M i)) (bare 𝕐 (H i)) (h i) n η ∧ ∀ k ∈ Finset.Icc 1 n, len ((M i).obj (k • h i)) ≤ m

theorem Reads.back (k : Reads n η r 𝒰 h ρ Q) (c : ∀ᶠ i in 𝒰, Casts (Z i) (Q i) (bare 𝕐 (H i)) (h i) n δ) : Reads n (δ + η) r 𝒰 h ρ Z :=
  k.imp fun _ => .imp fun _ => .imp_right fun k => (c.and k).mono fun _ l => l.2.imp_left (l.1.comp (hasRows_rowModule _))

variable (rank : IsRank 𝒰 (L := fun i => stage (h := h i) (𝕋 i) (am i) (bare 𝕐 (H i))) n ρ)
include rank

theorem Reads.unique [NeZero d] (k : Reads n η r 𝒰 h ρ Q) (l : Reads n δ s 𝒰 h ρ Q) {ε} (p : η ≤ ε) (q : δ ≤ ε) : |r - s| ≤ 2 * (n * (n * ε)) := by
  obtain ⟨M, _, rfl, k⟩ := k
  obtain ⟨N, m, rfl, l⟩ := l
  have same i a := len_congr ((GrMod.eval _ _ a).mapIso (pointRowsModuleIso (N i)))
  have := rank.near (η := 0) (M' := fun i => spaces (hasRows_rowModule (N i))) (fun i => (pointRowsModuleIso (N i)).hom) ⟨m, l.mono fun _ l k i => ⟨l.2 k i, nofun⟩⟩
    ⟨m, l.mono fun _ l k i => ⟨(same ..).ge.trans (l.2 k i), nofun⟩⟩ (.of_forall fun i => (Finset.sum_eq_zero fun k _ =>
      have : IsIso ((pointRowsModuleIso (N i)).hom.app (k • h i)) := ((GrMod.eval _ _ (k • h i)).mapIso (pointRowsModuleIso (N i))).isIso_hom; isoError_of_isIso _).le)
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at this
  rw [this]
  exact rank_casts (m := m) rank _ ((k.and l).mono fun i c => ⟨c.1.1, casts_bare c.2.1 q, fun k j => (same ..).ge.trans (c.2.2 k (Finset.mem_Icc.2 j))⟩) p

set_option maxHeartbeats 800000 in
theorem reads_sum [Fintype κ] [DecidableEq κ] {Q : κ → ∀ i, GrMod (𝕐.all.deg (H i)) (ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ)} {η r : κ → ℝ} (k : ∀ l, Reads n (η l) (r l) 𝒰 h ρ (Q l)) :
    Reads n (∑ l, η l) (∑ l, r l) 𝒰 h ρ fun i => Strong.piMod (Q · i) := by
  choose M m val k using k
  have key (T : Finset κ) : ∃ (N : Robustness.Values.Ground H 𝕋) (f : ∀ l i, M l i ⟶ N i), ρ N = ∑ l ∈ T, r l ∧ (∀ i a, len ((N i).obj a) = ∑ l ∈ T, len ((M l i).obj a)) ∧
      (∀ l ∉ T, ∀ i, f l i = 0) ∧ ∀ l ∈ T, ∀ i, ∃ p, f l i ≫ p = 𝟙 _ ∧ ∀ j ≠ l, f j i ≫ p = 0 := by
    induction T using Finset.induction with
    | empty =>
      obtain ⟨N, z⟩ : ∃ N : Robustness.Values.Ground H 𝕋, ∀ i, IsZero (N i) := Classical.skolem.1 fun i => HasZeroObject.zero
      have none i a : len ((N i).obj a) = 0 := len_of_isZero ((GrMod.eval _ _ a).map_isZero (z i))
      have two i a : len ((N i ⊞ N i).obj a) = 0 := len_of_isZero ((GrMod.eval _ _ a).map_isZero ((biprod_isZero_iff ..).2 ⟨z i, z i⟩))
      have fit : Robustness.Ranks.IsFit 𝒰 (L := fun i => stage (𝕋 i) (am i) (bare 𝕐 (H i))) n N := ⟨0, .of_forall fun _ _ _ => ⟨(none ..).le, nofun⟩⟩
      have := rank.near (η := 0) (M' := fun i => N i ⊞ N i) (fun _ => 0) fit ⟨0, .of_forall fun _ _ _ => ⟨(two ..).le, nofun⟩⟩ (.of_forall fun i => Finset.sum_nonpos fun k _ =>
        (isoError_eq _).trans_le (sub_nonpos.2 ((add_nonpos (none ..).le (two ..).le).trans (mul_nonneg zero_le_two (RamanujanBound.rank_nonneg _)))))
      rw [rank.sum fit fit] at this
      exact ⟨N, fun _ _ => 0, by simpa using this, none, fun _ _ _ => rfl, by simp⟩
    | insert l T new ih =>
      obtain ⟨N, f, eq, size, out, split⟩ := ih
      refine ⟨fun i => M l i ⊞ N i, Function.update (fun j i => f j i ≫ biprod.inr) l fun _ => biprod.inl, ?_, fun i a => ?_, fun j m i => ?_, fun j m i => ?_⟩
      · rw [Finset.sum_insert new, ← eq, ← val]
        exact rank.sum ⟨_, (k l).mono fun _ k j i => ⟨k.2 j i, nofun⟩⟩ ⟨_, (eventually_all.2 k).mono fun _ k j i => ⟨(size ..).trans_le (Finset.sum_le_sum fun l _ => (k l).2 j i), nofun⟩⟩
      · have := preservesBinaryBiproducts_of_preservesBiproducts (GrMod.eval (𝕐.all.deg (H i)) (GenericFibreTheory.Rational.Spaces (𝕋 i).base.Cᵐᵒᵖ) a)
        rw [Finset.sum_insert new, ← size]; exact (len_congr ((GrMod.eval _ _ a).mapBiprod (M l i) (N i))).trans (len_biprod ..)
      · rw [Finset.mem_insert, not_or] at m; rw [Function.update_of_ne m.1, out j m.2, zero_comp]
      obtain rfl | ne := eq_or_ne j l
      · exact ⟨biprod.fst, by rw [Function.update_self, biprod.inl_fst], fun _ ne => by rw [Function.update_of_ne ne, Category.assoc, biprod.inr_fst, comp_zero]⟩
      obtain ⟨p, one, zero⟩ := split j (Finset.mem_of_mem_insert_of_ne m ne) i
      refine ⟨biprod.snd ≫ p, by rw [Function.update_of_ne ne, Category.assoc, biprod.inr_snd_assoc, one], fun t far => ?_⟩
      obtain rfl | ne := eq_or_ne t l
      · rw [Function.update_self, biprod.inl_snd_assoc, zero_comp]
      rw [Function.update_of_ne ne, Category.assoc, biprod.inr_snd_assoc, zero t far]
  obtain ⟨N, f, eq, size, -, split⟩ := key .univ
  clear key
  refine ⟨N, ∑ l, m l, eq, (eventually_all.2 k).mono fun i k => ⟨?_, fun j m => (size ..).trans_le (Finset.sum_le_sum fun l _ => (k l).2 j m)⟩⟩
  refine casts_pi (k · |>.1) (fun l => (rowModuleFunctor _ _).map (f l i)) (fun a => ?_) fun l => ?_
  · have long (M) := (congrArg ENNReal.toReal (Frame.length_gradedPoints_obj (R := (𝕋 i).base.Cᵐᵒᵖ) (𝒜 := 𝕐.all.deg (H i)) M a)).trans (ENNReal.toReal_ofReal (RamanujanBound.len_nonneg _))
    exact (long _).trans ((size i a).trans (Finset.sum_congr rfl fun _ _ => (long _).symm))
  obtain ⟨p, one, zero⟩ := split l (Finset.mem_univ l) i
  exact ⟨(rowModuleFunctor _ _).map p, by rw [← Functor.map_comp, one, CategoryTheory.Functor.map_id], fun j ne => by rw [← Functor.map_comp, zero j ne, Functor.map_zero]⟩

end FormsAsCovers.Summit.Prime.Rays
