import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.UniformFamilyLetters
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.MovedModuleRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.SubspaceFamilyImage

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations.Laurent RamanujanBound RamanujanBound.Axes Filter Topology Transport Values Tests.Filtration
open QuaternionForms (Rk)
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg Below IsSharp rowModuleFunctor gauge_eq)
open Summit.Near (EvenSiteBaseChange)
open Summit.Model.Over (mul)
open FormsAsCovers.Shear (tw)
open Weak (ample)
open Products.Rough (ex dm HasLengths submoduleKoszulLength hom_act convex_of convex_smul)
open scoped ENNReal
open Diagonal (Native)
open Grand.Variety (ev emb)
open scoped NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P K V : Type} [Divisors P] [OpField K] [Algebra ℚ Kᵐᵒᵖ] [AddCommGroup V] [Module Kᵐᵒᵖ V] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {a b e h : Deg H}
  {φ : X.self.all.Alg H →+* Module.End Kᵐᵒᵖ V} {y : X.self.Fn →+* Module.End Kᵐᵒᵖ V} {m : Mover X} {G N N' : Sub (X.self.all.deg H) φ} {c η θ : ℝ}

variable (y) in
abbrev native : Native X := ⟨Kᵐᵒᵖ, V, y⟩

variable (φ y m) in
def Gives : Prop := ∀ ⦃g : Deg H⦄ ⦃s⦄, s ∈ X.self.all.sec g → φ (X.self.all.of g (m.ring s)) = y (X.self.fn s)

theorem Gives.trans (k : Gives φ y m) (θ : Twister X) : Gives φ (y.comp θ.fn) (m.trans θ.mover) := fun _ s i => (k (θ.mem i)).trans (congrArg y (θ.comm s))

abbrev scalar (𝔸 : Axes (X.self.all.deg H) d) (i) := X.self.fn (X.self.all.value (𝔸.x i))

theorem generate [NeZero d] (am : IsAmple (X.self.all.rich H) h) : Generate h (scalar am.axes) := by
  refine ⟨fun i => (UltraPower.mk_surjective _).forall.2 fun s => Commute.map (Subring.mem_center_iff.1 (scalars am.axes i).2 s).symm X.self.fn, fun i => ⟨_, value_mem (am.axes.mem i), rfl⟩, ?_⟩
  rintro _ ⟨s, k, rfl⟩
  obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (mem_span (𝔸' := am.axes) (A := X.self.all.rich H) am.nef (by rw [am.axes_h, sub_self]; exact zero_mem _) (of_mem ((d + 1) • h) s))
  let p (i) := DirectSum.decompose (X.self.all.deg H) (c i) ((d : ℝ) • h)
  refine ⟨fun i => X.self.fn (X.self.all.value (p i).1), fun i => ⟨_, value_mem (p i).2, rfl⟩, ?_⟩
  simp only [p, scalar, ← map_mul, ← map_sum, ← DirectSum.coe_decompose_mul_add_of_right_mem _ (am.axes.mem _)]
  simp only [← GradedRing.proj_apply, ← map_sum, e]
  rw [GradedRing.proj_apply, show (d : ℝ) • h + am.axes.h = (d + 1) • h by rw [am.axes_h]; module, DirectSum.decompose_of_mem_same (X.self.all.deg H) (of_mem ..), value_of k]; rfl

theorem homol_rows {𝔸 : Axes (X.self.all.deg H) d} (q : ℕ) :
    Hodge.homol 𝔸 (G.mod N) q (c • 𝔸.h + q • 𝔸.h) = (rowsFrom (A := native y) (G.row <| · • 𝔸.h) (N.row <| · • 𝔸.h) c).homology (φ <| 𝔸.x ·) q q := by
  simp only [homol_mod, Ray.homology, rowsFrom, Nat.cast_nonneg, show (0 : ℤ) ≤ q + 1 by lia, ite_true]
  refine congrArg₂ _ (congrArg₂ (fun a b => closed _ _ (G.row a) (N.row b)) (by module) (by module)) (congrArg₂ (fun x b => x ⊔ all (N.row b)) ?_ (by module))
  split; · exact congrArg (fun a => (all (G.row a)).map _) (by module)
  have : IsEmpty (Hodge.Idx d (q - 1)) := ⟨fun T => by have := T.2; omega⟩
  exact congrArg _ (Subsingleton.elim ..)

omit [Algebra ℚ Kᵐᵒᵖ] in
theorem homology_shift {A : Native X} {G N : ℝ → A.Sub} {x : Fin (d + 1) → _} (k q : ℕ) : (rowsFrom G N c).homology x q (k + q) = (rowsFrom G N (c + k)).homology x q q := by
  simp only [Ray.homology, rowsFrom, Nat.cast_nonneg, show (0 : ℤ) ≤ q + 1 ∧ (0 : ℤ) ≤ k + q ∧ (0 : ℤ) ≤ k + q + 1 by lia, ite_true]
  refine congrArg₂ _ (by simp [add_assoc]) (congrArg₂ (fun x b => x ⊔ all (N b)) ?_ (by simp [add_assoc]))
  obtain _ | q := q; swap; · simp [add_assoc, add_sub_assoc, show (0 : ℤ) ≤ k + q by lia]
  have : IsEmpty (Hodge.Idx d ((0 : ℕ) - 1)) := ⟨fun T => by have := T.2; omega⟩
  exact congrArg _ (Subsingleton.elim ..)

theorem hasLengths_mod (fin : G.IsFinite) : HasLengths (G.mod N) := fun a => ⟨fin.hasRows N a⟩

namespace Gives

variable (k : Gives φ y m) (am : IsAmple (X.self.all.rich H) h) (fin : G.IsFinite)
include k

theorem axes (fix : ∀ s : Subring.center X.self.Ring, m.ring s = s) : (y <| scalar am.axes ·) = (φ <| am.axes.x ·) := funext fun i => by
  obtain ⟨s, p, e⟩ := exists_of (am.axes.mem i)
  rw [← k (value_mem (am.axes.mem i)), fix (scalars am.axes i)]; dsimp only; rw [← e, value_of p]

include fin in
theorem regular {n : ℕ} (fix : ∀ s : Subring.center X.self.Ring, m.ring s = s) (l : ∀ j ≤ n, Ranks.koszulHomologyLength₃ am.axes (G.sp N) ((c + j) • h) ≤ η) :
    (rowsFrom (A := native y) (G.row <| · • h) (N.row <| · • h) c).IsRegular n (y <| scalar am.axes ·) (.ofReal η) := fun j o q _ => by
  have := (Hodge.homology_le_koszulDefect q).trans (ENNReal.ofReal_le_ofReal (l j o))
  rw [Inner.homology_subquotient_eq_mod fin] at this
  refine (homology_shift (A := native y) j q).trans_le ?_
  rw [k.axes am fix]
  exact (homol_rows (𝔸 := am.axes) q).ge.trans this

set_option maxHeartbeats 800000 in
theorem irregularity_lattice_quotient_le [HasLengths (G.mod N)] (pos : 0 ≤ η) (reg : (rowsFrom (A := native y) (G.row <| · • h) (N.row <| · • h) c).IsRegular 0 (y <| scalar am.axes ·) (.ofReal η)) :
    submoduleKoszulLength am.axes.cen h (⊤ : Products.GradedSubmodules (m.obj (G.mod N))) (c • h) ≤ (d + 2) * η := by
  let ψ := y.comp (X.self.fn.comp (X.self.all.value (H := H)))
  let S (G : Sub (X.self.all.deg H) φ) : Sub (X.self.all.deg H) ψ := ⟨G.row, fun a b x i => show _ ≤ Submodule.comap (y _) _ from k (value_mem i) ▸ G.stable (of_mem ..)⟩
  have delta (p q : ℤ) (a b : Deg H) (v : Hodge.Idx d p → (m.obj (G.mod N)).obj a) : Hodge.delta am.axes (m.obj (G.mod N)) p q a b v = Hodge.delta am.axes ((S G).mod (S N)) p q a b v := funext fun U => by
    rw [Hodge.delta_apply, Hodge.delta_apply (M := (S G).mod (S N)) v U]; refine Finset.sum_congr rfl fun T _ => ?_
    have i := Hodge.coef_mem (𝔸 := am.axes) U.1 T.1
    by_cases e : a + am.axes.h = b; swap; · rw [GrMod.act_of_ne _ i (add_comm a _ ▸ e), GrMod.act_of_ne _ i (add_comm a _ ▸ e)]; rfl
    rw [eq_sub_of_add_eq' e] at i
    obtain ⟨w, e⟩ := Sub.cls_surjective (A := G) (C := N) a (v T)
    unfold Mover.obj; rw [← e, GrMod.mk'_act i]
    refine (act_cls (of_mem ..) w).trans (.trans ?_ (act_cls (A := S G) (C := S N) i w).symm)
    exact congrArg (Sub.cls (A := G) (C := N) b) (Subtype.ext (LinearMap.congr_fun (k (value_mem i)) w.1))
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  refine (Products.Rough.submoduleKoszulLength_top_eq_sum_homology (𝔸 := am.axes) ..).trans_le ((Finset.sum_le_card_nsmul _ _ (.ofReal η) fun q l => ?_).trans_eq (by rw [← ENNReal.ofReal_nsmul]; simp))
  refine le_trans ?_ ((homol_rows (y := y) (G := S G) (N := S N) (𝔸 := am.axes) (c := c) q).trans_le (by simpa using! reg 0 le_rfl q (Finset.mem_range_succ_iff.1 l)))
  rw [Hodge.homol, Hodge.homol, gauge_eq, gauge_eq]
  let j (a) : (Hodge.Idx d q → (m.obj (G.mod N)).obj a) →ₛₗ[(MulSemiringAction.toRingHom _ K m.γ⁻¹).op] Hodge.Idx d q → (G.mod N).obj a :=
    ⟨⟨fun v T => m.out _ (v T), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact Link.Rk_le_semilinear (j _) fun v z => ⟨(delta _ _ _ _ v).symm.trans z, .imp fun w => (delta _ _ _ _ w).trans⟩

end Gives

variable (m G N a) in
def shadow (Z : Submodule Kᵐᵒᵖ V) : Submodule Kᵐᵒᵖ ((m.obj (G.mod N)).obj a) :=
  { ((Z.comap (G.row a).subtype).map (Sub.cls (C := N) a)).toAddSubmonoid with smul_mem' _ _ := ((Z.comap (G.row a).subtype).map (Sub.cls (C := N) a)).smul_mem _ }

variable {Z Z' : Submodule Kᵐᵒᵖ V}

theorem mem_shadow (v : G.row a) : m.into _ (Sub.cls (C := N) a v) ∈ shadow a m G N Z ↔ v.1 ∈ Z ⊓ G.row a ⊔ N.row a := by
  refine ⟨fun ⟨w, i, (e : Sub.cls a w = Sub.cls a v)⟩ => Submodule.mem_sup.2 ⟨w, ⟨i, w.2⟩, _, Sub.cls_eq_zero.1 ((map_sub _ v w).trans (sub_eq_zero.2 e.symm)), add_sub_cancel ..⟩, fun i => ?_⟩
  obtain ⟨w, i, u, j, e⟩ := Submodule.mem_sup.1 i
  exact ⟨⟨w, i.2⟩, i.1, (sub_eq_zero.1 ((map_sub (Sub.cls (C := N) a) v _).symm.trans (Sub.cls_eq_zero.2 (by simpa [← e])))).symm⟩

theorem Gives.act (k : Gives φ y m) {s} (i : s ∈ X.self.all.sec ↑(b - a)) (v : G.row a) :
    ∃ w, (m.obj (G.mod N)).act a b (X.self.all.of (b - a) s) (m.into _ (Sub.cls a v)) = m.into _ (Sub.cls (C := N) b w) ∧ w.1 = y (X.self.fn s) v :=
  ⟨⟨_, G.stable (of_mem (b - a) (m.ring s)) v.2⟩, by rw [m.act_obj i]; exact act_cls (of_mem ..) v, congr($(k i) v.1)⟩

theorem Gives.maps (k : Gives φ y m) (S : Sub (X.self.all.deg H) φ) {s} (i : s ∈ X.self.all.sec e) (l : 0 ≤ (b - a - e).1) : S.row a ≤ (S.row b).comap (y (X.self.fn s)) :=
  k (g := b - a) (X.self.sec_le (sub_nonneg.1 l) i) ▸ S.stable (of_mem ..)

theorem Gives.row_le (k : Gives φ y m) (S : Sub (X.self.all.deg H) φ) (l : 0 ≤ (b - a).1) : S.row a ≤ S.row b := by
  simpa only [map_one] using! k.maps S (e := 0) (X.self.all.one le_rfl) (by rwa [sub_zero])

theorem Gives.full (k : Gives φ y m) (S : Sub (X.self.all.deg H) φ) (a) : (native y).Full (S.row a) := (UltraPower.mk_surjective _).forall.2 fun z =>
  X.self.fn_const z ▸ k.maps S (Summit.Model.Over.const_mem_sub z a) (by rw [sub_self (a - a)]; rfl)

theorem Gives.climbs (k : Gives φ y m) (up : 0 ≤ h.1) (S : Sub (X.self.all.deg H) φ) : Climbs (native y) h (S.row <| · • h) := by
  rintro t a b _ ⟨s, i, rfl⟩ - l
  exact k.maps S (e := t • h) i (by rw [show b • h - a • h - t • h = (b - a - t) • h by module]; exact smul_nonneg (by linarith) up)

theorem Gives.kills (k : Gives φ y m) (p : 0 ≤ e.1) (l : G.row a ≤ N.row (a + e)) : (m.obj (G.mod N)).act a (a + e) (X.self.all.of e 1) = 0 :=
  ModuleCat.hom_ext <| LinearMap.ext <| (Sub.cls_surjective (A := G) (C := N) _).forall.2 fun v => by
    obtain ⟨w, e, f⟩ := k.act (N := N) (Summit.Model.Over.mem_step (X.self.all.one p) a) v
    rw [add_sub_cancel_left] at e
    exact e.trans (Sub.cls_eq_zero.2 (by rw [f, map_one, map_one]; exact l v.2))

theorem Gives.mono (k : Gives φ y m) (l : a.1 ≤ b.1) (le : Z ≤ Z') : shadow a m G N Z ≤ (shadow b m G N Z').comap ((m.obj (G.mod N)).act a b (X.self.all.of (b - a) 1)).hom := by
  rintro _ ⟨v, i, rfl⟩
  obtain ⟨w, e, f⟩ := k.act (N := N) (X.self.all.one (sub_nonneg.2 l)) v
  exact ⟨w, le (show w.1 ∈ Z by rwa [f, map_one, map_one]), e.symm⟩

set_option maxHeartbeats 800000 in
theorem Gives.takes (k : Gives φ y m) {f δ Γ} {x : ℝ≥0} {r} (sub : N ≤ G) (full : ∀ W ∈ [Z ⊔ N.row (a + e), Z' ⊔ N.row (b + e), Γ], (native y).Full W) (le : Z' ⊔ G.row (b + e) ≤ Γ)
    (bound : 𝔤 Γ ⊥ ≤ x) (h : Within (native y) r δ ((Z ⊔ N.row (a + e)).map (y f)) (Z' ⊔ N.row (b + e))) :
    Takes (M := (m.obj (G.mod N)).twist e) (a := a) (b := b) θ (δ + .ofReal (r + θ) * x) f (shadow _ m G N Z) (shadow _ m G N Z') := fun γ c σ q den num near => by
  obtain ⟨_, ⟨u, rfl⟩, -, conj⟩ := Grand.Variety.Serves.out (K := X.self.C) γ ∅ (fun _ => f) Set.countable_empty nofun
  replace h : Within (native y) r δ ((G.row (c + e) ⊓ (Z ⊔ N.row (a + e)).comap (y (X.self.fn σ))).map (y (γ • f * X.self.fn σ))) (Z' ⊔ N.row (b + e)) := by
    refine (h.map (emb X.self.C _ u.1)).mono ?_ (QuaternionForms.Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 (full _ (.tail _ (.head _)) u)))
    rintro _ ⟨v, i, rfl⟩
    refine ⟨_, ⟨_, full (Z ⊔ N.row (a + e)) (.head _) u⁻¹.1 (Submodule.mem_comap.1 i.2), rfl⟩, ?_⟩
    simp only [← Module.End.mul_apply, ← map_mul y, ← mul_assoc]
    rw [show emb X.self.C _ u.1 * f = γ • f * emb X.self.C _ u.1 from conj 0, mul_assoc (γ • f), ← map_mul, u.mul_inv, map_one, mul_one]
  have drop := (h.near ((norm_sub_rev ..).trans_le near)).gauge_le (full Γ (by simp)) bound
  rw [QuaternionForms.Gauge.eq_zero (X := _ ⊔ _) (Y := Γ) _ ((sup_le_sup_left (sub _) _).trans le), QuaternionForms.Gauge.eq_zero (Y := Γ) _ (Submodule.map_le_iff_le_comap.2 fun v i =>
    le (Submodule.mem_sup_right (k (mem_shift num e) ▸ G.stable (of_mem ..) i.1))), zero_add, zero_add, gauge_eq, Rk.map_left] at drop
  refine le_trans (Link.Rk_le_semilinear (m.out _) ((Sub.cls_surjective (A := G) (C := N) _).forall.2 fun v i => ?_))
    ((Rk.map_le (Sub.cls (A := G) (C := N) (c + e)) ..).trans ((Rk.comap_le (Submodule.subtype _) ..).trans drop))
  have iff {a s Z} (i : s ∈ X.self.all.sec ↑(a - c)) (v) : ((m.obj (G.mod N)).twist e).act c a (X.self.all.of (a - c) s) (m.into _ (Sub.cls (c + e) v)) ∈ shadow _ m G N Z ↔
      y (X.self.fn s) v ∈ Z ⊔ N.row (a + e) := by
    obtain ⟨w, p, q⟩ := k.act (N := N) (mem_shift i e) v
    rw [add_sub_add_right_eq_sub] at p
    refine (iff_of_eq (congrArg (· ∈ shadow _ m G N Z) p)).trans ((mem_shadow w).trans ?_)
    rw [sup_comm, ← sup_inf_assoc_of_le _ (sub _), sup_comm, ← q]; exact and_iff_left w.2
  exact ⟨⟨v, ⟨v.2, (iff den v).1 i⟩, rfl⟩, fun ⟨w, i, (e : Sub.cls _ w = Sub.cls _ v)⟩ => e ▸ (iff num w).2 i⟩

def project (l : N ≤ N') : G.mod N ⟶ G.mod N' := GrMod.homMk (fun a => ModuleCat.ofHom (Submodule.factor (Submodule.comap_mono (l a)))) fun _ _ _ i => by
  unfold Sub.mod; rw [GrMod.mk'_act i, GrMod.mk'_act i]; ext; rfl

theorem project_onto (l : N ≤ N') (a) : Function.Surjective ((m.map (project (G := G) l)).app a) := (Sub.cls_surjective (A := G) (C := N') a).forall.2 fun v => ⟨Sub.cls (C := N) a v, rfl⟩

theorem ties_top_project_of_ties {N : Bool → Sub (X.self.all.deg H) φ} {δ} (l : ∀ k, N' ≤ N k) (sub : ∀ k, N k ≤ G) (h : IsNearIsoToQuotients (G.row a) Z (N · |>.row a) δ) :
    IsNearIsoToQuotients ⊤ (shadow a m G N' Z) (fun k => ((m.map (project (G := G) (l k))).app a).hom.ker) δ := fun k => by
  simp only [IsNearIsoToQuotients, gauge_eq] at h ⊢
  have down {A B} (i : Rk A B ≤ δ) := (Rk.map_le (Sub.cls (A := G) (C := N') a) ..).trans ((Rk.comap_le (G.row a).subtype A B).trans i)
  refine ⟨(down (h k).1).trans' (Link.Rk_le_semilinear (m.out _) ((Sub.cls_surjective (A := G) (C := N') _).forall.2 fun v _ => ⟨⟨v, v.2, rfl⟩, ?_⟩)), fun j =>
    le_trans (Link.Rk_le_semilinear (m.out _) ?_) (down ((h k).2 j))⟩
  · rintro ⟨w, i, e⟩
    obtain ⟨s, p, n, q, f⟩ := Submodule.mem_sup.1 i
    exact Submodule.mem_sup.2 ⟨_, ⟨⟨⟨s, p.2⟩, p.1, rfl⟩, trivial⟩, m.into _ (Sub.cls a ⟨n, sub k a q⟩), (Sub.cls_eq_zero (C := N k)).2 q,
      (map_add (Sub.cls (C := N') a) ..).symm.trans ((congrArg _ (Subtype.ext f)).trans e)⟩
  rintro _ ⟨⟨v, i, rfl⟩, z⟩
  exact ⟨⟨v, ⟨i, (Sub.cls_eq_zero (C := N k)).1 z⟩, rfl⟩, fun ⟨w, i, (e : Sub.cls _ w = Sub.cls _ v)⟩ => e ▸ (Sub.cls_eq_zero (C := N j)).2 i⟩

end FormsAsCovers.Summit.Robustness.Compare
