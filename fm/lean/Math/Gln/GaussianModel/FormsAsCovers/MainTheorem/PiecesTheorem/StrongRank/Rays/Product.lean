import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.CoveredModuleConversion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.ConversionSeveralLines

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Rays

open CategoryTheory QuaternionForms RamanujanBound Filter Topology Robustness Robustness.Link Robustness.Values Finset
open Grand.Limit (Divisors IsConvex)
open Products.Rough (HasLengths ex_mono)
open Transport (IsAmple AreSmall)
open Transport.Frame (rowModuleFunctor)
open Summit.Near (EvenSiteBaseChange)
open Ranks (IsRank)
open Prime.StrongRankDescent hiding exists_true
open Products.Rough (convex_of convex_add convex_smul shift)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over}

section
open GaussianFoundations.Laurent (UltraPower)
open Diagonal.PartialClassEmbedding (ground groundMap ground_mem)
variable {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} (T : PolarisedCircleProduct Y H H') {M : Y.Mod H} {c : Deg H'}

theorem apply_twist (g a b f) : Link.apply (M.twist g) a b f = Link.apply M (a + g) (b + g) f := by
  rw [Link.apply, Link.apply, Summit.Model.Over.Sheaf.mul_twist, add_sub_add_right_eq_sub]

theorem exists_rows (t : ∀ a, tame M a = ⊤) {g a b : Deg H} {f f'} (e : a + g = b) (k : f = f') :
    ∃ i : ↥(tame (M.twist g) a ⊓ (Link.apply (M.twist g) a a f).eqLocus .id) ≃ₗ[Y.Cᵐᵒᵖ] ↥(tame M b ⊓ (Link.apply M b b f').eqLocus .id), ∀ v, (i v).1 ≍ v.1 := by
  subst e k
  have key (U V : Submodule Y.Cᵐᵒᵖ (M.obj (a + g))) (e : U = V) : ∃ i : U ≃ₗ[Y.Cᵐᵒᵖ] V, ∀ v, (i v).1 ≍ v.1 := by subst e; exact ⟨.refl .., fun _ => .rfl⟩
  exact key _ _ (congrArg₂ (· ⊓ LinearMap.eqLocus · .id) ((tame_twist t g a).trans (t _).symm) (apply_twist g a a f))

theorem apply_heq {g a b a' b' : Deg H} {f v} {v' : M.obj a'} {w : M.obj b'} (p : a + g = a') (q : b + g = b') (x : v' ≍ v) (y : w ≍ Link.apply (M.twist g) a b f v) :
    w = Link.apply M a' b' f v' := by subst p q; rw [eq_of_heq x, eq_of_heq y, apply_twist]

set_option maxHeartbeats 800000 in
theorem long_twist (t : ∀ a, tame M a = ⊤) (flat : slopes c = 0) : Nonempty (T.long (M.twist (T.mid c)) ≅ (T.long M).twist c) := by
  have mid a := (map_add T.mid a c).symm
  choose i e using fun a => exists_rows (f := Y.embed (T.proj T.L (slopes a))) (f' := Y.embed (T.proj T.L (slopes (a + c)))) t (mid a) (by rw [map_add slopes, flat, add_zero])
  let j a : (T.long (M.twist (T.mid c))).obj a ≅ (T.long M).obj (a + c) := (i a).toModuleIso
  let u : T.long (M.twist (T.mid c)) ⟶ (T.long M).twist c := GrMod.homMk (j · |>.hom) fun a b x m => by
    change _ = _ ≫ (T.long M).act (a + c) (b + c) x
    rw [GrMod.mk'_act m, GrMod.mk'_act (show x ∈ Y.line.all.deg H' (b + c - (a + c)) by rwa [add_sub_add_right_eq_sub])]
    exact ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (apply_heq (mid a) (mid b) (e a v) (e b _)))
  exact ⟨GrMod.isoMk j u.comm⟩

theorem lined_twist (t : ∀ a, tame M a = ⊤) (flat : slopes c = 0) : Nonempty ((lined T).obj (M.twist (T.mid c)) ≅ ((lined T).obj M).twist c) := by
  have key {A B : Y.line.Mod H'} (e : A ≅ B.twist c) : (groundMap Y.line H').res (turn A) ≅ ((groundMap Y.line H').res (turn B)).twist c := by
    let j a : ((groundMap Y.line H').res (turn A)).obj a ≅ (((groundMap Y.line H').res (turn B)).twist c).obj a := (ModuleCat.restrictScalars _).mapIso ((GrMod.eval _ _ a).mapIso e)
    refine GrMod.isoMk j (GrMod.homMk (fun a => (j a).hom) fun a b x m => ?_).comm
    have p := (groundMap Y.line H').res_act (turn A) (Tests.Filtration.value_mem m)
    have q := (groundMap Y.line H').res_act (a := a + c) (b := b + c) (turn B) ((add_sub_add_right_eq_sub b a c).symm ▸ Tests.Filtration.value_mem m)
    rw [← map_sub] at p q; rw [add_sub_add_right_eq_sub] at q; rw [Tests.Filtration.of_value m] at p q
    refine (congrArg (· ≫ _) p).trans (.trans ?_ (congrArg (_ ≫ ·) q).symm)
    generalize Y.line.all.of _ _ = y
    exact ModuleCat.hom_ext (LinearMap.ext fun v => Products.Rough.hom_act (a := a) (b := b) e.hom y v)
  exact (long_twist T t flat).map key

theorem lined_kills {a b W : Deg H'} (pos : 0 ≤ W.1) (e : a + W = b) (zero : Summit.Model.Over.mul M (T.mid a) (T.mid b) 1 = 0) : ((lined T).obj M).act a b (X.line.self.all.of W 1) = 0 := by
  obtain rfl := eq_sub_of_add_eq' e
  refine ((groundMap Y.line H').res_act _ (X.line.self.all.one pos)).trans (ModuleCat.hom_ext (LinearMap.ext fun v => T.incl_injective ?_))
  exact (T.incl_mul (ground_mem Y.line (X.line.self.all.one pos)) (Y.all.one fun _ => pos _) (by simp only [map_one]) v).trans congr($zero _)

set_option maxHeartbeats 1600000 in
theorem exists_axes (d : ℕ) : ∃ n : ℕ, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H H'} {h : Deg H} {p : Deg H'} {N K J : ℕ} {ε η m} (s : SmallSlopeLinePolarisation h p N ε) (T : ShiftRepresentation Y)
    {M : Y.Mod H} [HasLengths M], 2 * J + n < K → K ≤ N → 0 ≤ η → 0 ≤ ε * m → IsAmple (X.line.self.all.rich H') p → (∀ a, Summit.Model.Over.IsOver M a ∧ tame M a = ⊤) →
    (∃ y : Fin (d + 1) → Subring.center Y.Ring, (∀ i, (y i).1 ∈ Y.all.sec h) ∧ ∀ i ∈ Icc 1 K, Link.rowKoszulLength M y h (i • h) ≤ .ofReal η ∧ Summit.Model.dim M (i • h) ≤ m) →
    ∃ 𝔸 : Axes (X.line.self.all.deg H') (d + 1), 𝔸.h = p ∧ ∀ i ∈ Set.Icc 1 J, Ranks.koszulHomologyLength₃ 𝔸 (Values.spaces ((lined (s.toCircleProduct T)).obj M)) (i • p) ≤ n * (η + ε * m) := by
  refine (exists_koszulLength_times_le (d + 1) (d + 1)).imp fun n reg P _ X Y H H' h p N K J ε η m s T M _ low high η0 ε0 am plain rows => ?_
  obtain ⟨y, chart, old⟩ := Diagonal.PartialClassEmbedding.exists_ground Y.line s.nef
  choose _ z mem e using old
  obtain ⟨x, deg, good⟩ := rows
  let w i : Subring.center X.line.self.Ring := ⟨z i, Subring.mem_center_iff.2 fun t => (UltraPower.map _ Y.line.change.hom).injective.comp_left (by
    change ground Y.line _ = ground Y.line _; rw [map_mul, map_mul, e, Subring.mem_center_iff.1 (y i).2])⟩
  refine ⟨Values.axesOf am w, rfl, fun i ⟨a, b⟩ => (Values.flaw_spaces_le_flaw_top ..).trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_)⟩
  rw [← Prime.StrongRankDescent.kos_eq, ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast, ENNReal.ofReal_add η0 ε0]
  refine le_of_eq_of_le ?_ (reg s T high plain deg (Products.Spans.divides_of_isChart _ chart) good i a (by omega))
  refine congrArg (fun D : Module.End _ _ => Rk D.ker D.range) (LinearMap.ext fun v => funext fun U =>
    (Products.Whole.diff_apply ..).trans (.trans (sum_congr rfl fun j o => congrArg _ ?_) (Products.Whole.diff_apply (M := (s.toCircleProduct T).times M) ..).symm))
  have key {a b} (k : b - a = p) : ((lined (s.toCircleProduct T)).obj M).act a b (X.line.self.all.of p (z j)) = ((s.toCircleProduct T).times M).act a b (Y.line.all.of p (y j)) := by
    have := (groundMap Y.line H').res_act (a := a) (b := b) ((s.toCircleProduct T).times M) (k.symm ▸ mem j)
    rw [← map_sub, k] at this; rwa [← e]
  exact congr($(key (a := i • p + #(U.erase j) • p) (b := i • p + #U • p) (by rw [← card_erase_add_one o]; module)) (v (U.erase j)))
end

end FormsAsCovers.Summit.Prime.Rays
