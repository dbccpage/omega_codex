import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.SumWithFreeSheaf
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.RegularModuleRows

noncomputable section

namespace FormsAsCovers.Summit.Products.Bridges

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Products.Lat
open Summit.Model (dim reach)
open Summit.Model.Over (mul)
open Roofs (Cv)

variable {P κ : Type} [Divisors P] {d n₀ R : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M F : Y.Mod H} {N A : GradedSubmodules M} {b f r s v w : Deg H} {j j' δ η : ℝ}

structure IsUnder (F : Y.Mod H) (N : GradedSubmodules M) (a : Deg H) (j : ℝ) : Prop where
  flows {z} {f w : Deg H} : Divides Y z f w → Cv f → Flows z f (2 • f + a) N
  coker {v b b' r : Deg H} {x : Subring.center Y.Ring} : x.1 ∈ Y.all.sec v → IsUnit x.1 → b + v = b' → b' + a = r →
    xs (N.1 r) (((times v x).map N).1 r) ≤ j * (dim F b' - dim F b)

namespace IsUnder

variable [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)] {a : Deg H}

theorem map (h : IsUnder F N a j) (u : Shifted M s) : IsUnder F (u.map N) (a + s) j :=
  ⟨fun k c => add_assoc _ a s ▸ (h.flows k c).map u, fun m k p q => (relLength_mono₂ le_rfl (map_times u _ N _)).trans
    ((relLength_map_le₂ ..).trans (h.coker m k p (by rw [← q]; abel)))⟩

theorem sup {α : Type} {N : α → GradedSubmodules M} (h : ∀ l, IsUnder F (N l) a 1) (t : Finset α) : IsUnder F (t.sup N) a t.card := by
  induction t using Finset.cons_induction with
  | empty => exact ⟨fun _ _ => .bot, fun _ _ _ _ => (relLength_eq_zero_of_le bot_le).trans_le (by simp)⟩
  | cons l t _ k =>
    rw [Finset.sup_cons, Finset.card_cons]
    refine ⟨fun x c => ((h l).flows x c).sup (k.flows x c), fun m u p q => (relLength_sup_le₂ ..).trans ?_⟩
    exact (add_le_add ((relLength_mono₂ le_rfl ((Shifted.gc _).monotone_l le_sup_left _)).trans ((h l).coker m u p q))
      ((relLength_mono₂ le_rfl ((Shifted.gc _).monotone_l le_sup_right _)).trans (k.coker m u p q))).trans_eq (by push_cast; ring)

end IsUnder

structure Path (Y : X.Over) (k : ℕ) (b f v b' : Deg H) : Prop where
  divides : ∃ (z : Fin 2 → _) (w : Deg H), Divides Y z f w
  step : Cv f
  le : Cv (b - f)
  last : Cv v
  eq : b + k • f + v = b'

theorem IsUnder.stretch [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)] {a b' k} (h : IsUnder F N a j) (p : Path Y k b f v b') (A : GradedSubmodules M) (e : b + a = s) (e' : b' + a = r) :
    xs (N.1 r) (A.1 r) ≤ j * (dim F b' - dim F (b + k • f)) + (k + 1) * xs (N.1 s) (A.1 s) := by
  obtain ⟨x, m, u⟩ := Y.exists_central p.last
  obtain ⟨z, w, dv⟩ := p.divides
  refine (relLength_triangle₂ _ (((times v x).map N).1 r) _).trans (add_le_add (h.coker m u p.eq e') ?_)
  rw [Shifted.map_apply _ (show s + k • f + v = r by rw [← e, ← e', ← p.eq]; abel), relLength_map_left]
  exact (relLength_mono₂ le_rfl (A.2 ..)).trans ((h.flows dv p.step).excess_le_mul_along_pencil (A := A.1) (fun _ _ _ => A.2 ..) (p.le.is (by rw [← e]; module)) k rfl p.step)

namespace Site

variable {a : κ → Deg H} (S : Site n₀ M a) {i : κ} {φ : X.E n₀} {b' e : Deg H} {k : ℕ}

theorem isUnder {ρ} (h : S.F.IsFree ρ) (i) : IsUnder S.F.M (S.roof i) (a i) 1 := ⟨fun k c => (flows_top k S.isRegular c).map _, fun {v b b' r x} m u p q => by
  subst p q
  have inj := h.injective (a := b) (b := b + v) ((add_sub_cancel_left b v).symm ▸ m) u
  rw [Model.Over.mul, add_sub_cancel_left] at inj
  have index := relLength_index (S.F.M.act b (b + v) (S.Y'.all.of v x)).hom
  rw [LinearMap.ker_eq_bot.2 inj, relLength_eq_zero_of_le le_rfl, zero_add] at index
  rw [Shifted.map_apply (times v x) (add_right_comm b (a i) v), roof_eq_map_range_pi, roof_eq_map_range_pi, ← LinearMap.range_comp, ← Submodule.map_top, relLength_map_left, one_mul]
  refine (relLength_mono₂ le_rfl ?_).trans_eq (eq_sub_of_add_eq index.symm)
  rintro _ ⟨w, rfl⟩
  exact ⟨_, ⟨_, ⟨w, rfl⟩, rfl⟩, Prod.ext (funext fun c => congr($((S.u i c).comm b (b + v) _) w).symm) (map_zero (S.F.M.act _ _ _).hom)⟩⟩

def moves (R : ℕ) (φ : X.E n₀) (e : Deg H) (i : κ) : GradedSubmodules S.mod :=
  Finset.univ.sup fun l : Fin (R + 1) => (times e (unit _ ((R + l.1) • φ))).map ((still (S.const l)).map (S.roof i))

structure IsGraph (R : ℕ) (φ : X.E n₀) (e : Deg H) (i : κ) (r : Deg H) (δ : ℝ) : Prop where
  fills (c) : xs ((S.port c).app r).hom.range (((S.roof i).1 r).map ((S.port c).app r).hom) ≤ δ
  graph (c) : xs ((S.roof i).1 r ⊓ ((S.port c).app r).hom.ker) ⊥ ≤ δ
  sum : xs ((S.moves R φ e i).1 (r + e)) ⊥ ≤ xs ((S.roof i).1 r) ⊥ + δ

variable {E : Y'.Sheaf H} (C : Products.Copy n₀ M E.M) (G : Roof E.M a R)

abbrev of : Site n₀ M a := ⟨Y', E, G.F, C, G.Λ, G.u⟩

theorem moves_le (le : ∀ l ≤ R, ∀ p, X.val n₀ p (l • φ) ≤ (R • w).1 p) (eq : (R • w).1 ≤ ↑(e - R • w)) :
    xs (((of C G).moves R φ e i).1 (b + a i + e)) ⊥ ≤ xs (G.sum i φ w b) ⊥ := by
  refine (relLength_mono₂ ?_ (Submodule.map_bot _).le).trans
    (relLength_map_le₂ (.inl _ _ (G.F.M.obj _) ∘ₗ (mul E.M (b + a i + R • w) (b + a i + e) (unit Y' (R • φ))).hom.compLeft Bool) _ ⊥)
  refine Finset.sup_induction (p := fun N : GradedSubmodules (of C G).mod => N.1 _ ≤ _) bot_le (fun _ p _ q => sup_le p q) fun l _ => ?_
  rw [Shifted.map_apply _ rfl, still_map, roof_eq_map_range_pi]
  rintro _ ⟨_, ⟨_, ⟨v, m, rfl⟩, rfl⟩, rfl⟩
  refine ⟨_, Submodule.mem_iSup_of_mem l ⟨v, m, rfl⟩, Prod.ext (funext fun c => ?_) (map_zero (G.F.M.act _ _ _).hom).symm⟩
  have comm := congr(($(((of C G).const l).comm (b + a i) (b + a i + R • w) (Y'.all.of (b + a i + R • w - (b + a i)) (unit Y' (l.1 • φ)))) (v, 0)).1 c)
  refine (congrArg (mul E.M _ _ _) comm).trans ((Model.Over.mul_mul (unit_mem _ (by simpa using le l l.is_le))
    (unit_mem _ (by rw [add_sub_add_left_eq_sub]; exact fun p => (le R le_rfl p).trans (eq p))) _).trans ?_)
  rw [← Subring.coe_mul, ← unit_add, ← add_smul, Model.Over.mul, add_sub_cancel_left]; rfl

variable (p : Path Y' k b f v b') (z : 0 ≤ δ) (small : (k + 1) * η ≤ δ) (tame : (R + 1) * (dim G.F.M b' - dim G.F.M (b + k • f)) ≤ δ)
include p z small tame

theorem isGraph (h : G.IsGraph i φ w b η) (le : ∀ l ≤ R, ∀ p, X.val n₀ p (l • φ) ≤ (R • w).1 p) (eq : (R • w).1 ≤ ↑(e - R • w)) (c : Cv (a i - d • v)) (row : b' + a i = r)
    (linear : (k + 1) * dim E.M (b + a i) ≤ dim E.M r + δ) : (of C G).IsGraph R φ e i r ((d + 4) * δ) := by
  let S := of C G
  have under := S.isUnder G.free i
  have k0 := k.cast_add_one_pos (α := ℝ)
  have fills c' : xs ((S.port c').app r).hom.range (((S.roof i).1 r).map ((S.port c').app r).hom) ≤ (d + 1) * δ := by
    obtain ⟨z, w, dv⟩ := p.divides
    let N := (still (S.port c')).comap ((still (S.port c')).map (S.roof i))
    have e r : xs ((S.port c').app r).hom.range (((S.roof i).1 r).map ((S.port c').app r).hom) = xs ⊤ (N.1 r) := by
      rw [Shifted.comap_apply _ (add_zero r), still_map, still_app, ← relLength_map_left, Submodule.map_top]
    have one := relLength_top_le_pow_mul S.isRegular (fun a b x _ => N.2 a b x) one_pos (a := b + a i + k • f) (b := r) (((c.add p.le).add (p.step.nsmul (k + 1))).is (by rw [← row, ← p.eq]; module))
      (p.last.is (by rw [← row, ← p.eq]; module))
    have two := (flows_top dv S.isRegular p.step).excess_le_mul_along_pencil (A := N.1) (b := b + a i) (fun _ _ _ => N.2 ..) ((c.add p.le).add (p.last.nsmul d)).is k rfl p.step
    have three : xs ⊤ (N.1 (b + a i)) ≤ η := by
      rw [← e, relLength_of_le₂ LinearMap.map_le_range, excess_range_summandInclusion, roof_eq_map_range_pi]
      refine sub_le_comm.1 ((sub_le_iff_le_add.2 (h.fills c')).trans ((relLength_mono₂ ?_ (Submodule.map_bot _).le).trans
        (relLength_map_le₂ (.proj (φ := fun _ => E.M.obj (b + a i)) c' ∘ₗ .fst _ _ (G.F.M.obj _)) _ ⊥)))
      rintro _ ⟨v, m, rfl⟩; exact ⟨_, ⟨_, ⟨v, m, rfl⟩, S.summandInclusion_apply ..⟩, Pi.single_eq_same ..⟩
    rw [e]; grw [one, pow_one, ← small, ← three]; gcongr; exact two
  have size : xs ((S.roof i).1 r) ⊥ ≤ dim E.M r + 3 * δ := (under.stretch p ⊥ rfl row).trans <| by
    rw [roof_eq_map_range_pi, GradedSubmodules.bot_apply, relLength_map_bot_of_injective LinearMap.inl_injective]
    have : dim G.F.M b' - dim G.F.M (b + k • f) ≤ δ := by nlinarith [R.cast_nonneg (α := ℝ)]
    exact (add_le_add ((one_mul _).trans_le this) (mul_le_mul_of_nonneg_left h.row k0.le)).trans (by linarith)
  have side c := (relLength_of_le₂ LinearMap.map_le_range).symm.trans_le (fills c)
  replace side c : dim E.M r - _ ≤ _ := (congrArg₂ (· - ·) (S.excess_range_summandInclusion c r) ((relLength_map_left ..).trans (relLength_eq_sub_inf ((S.roof i).1 r) ((S.port c).app r).hom.ker))).symm.trans_le (side c)
  refine ⟨fun c => (fills c).trans (by linarith), fun c => by linarith [side c], ?_⟩
  refine ((IsUnder.sup (fun _ => (under.map _).map _) _).stretch p ⊥ (s := b + a i + e) (by abel) (by rw [← row]; abel)).trans ?_
  have := mul_le_mul_of_nonneg_left ((moves_le C G le eq).trans h.sum) k0.le
  refine (add_le_add (by simpa using tame) this).trans ?_
  linarith [side true, relLength_nonneg ((S.roof i).1 r ⊓ ((S.port true).app r).hom.ker) ⊥]

set_option maxHeartbeats 1000000 in
theorem leak_excess_map_generatorImage_le {i' b₁} (u : Shifted M s) (h : G.roofQuotientLengthLeak i (C.hom u.toHom) i' b b₁ ≤ η) (eq : b + a i + s = b₁ + a i') (row : b' + a i + s = r) :
    xs ((((of C G).copy.hom u).map ((of C G).roof i)).1 r) (((of C G).roof i').1 r) ≤ (d + 4) * δ := by
  refine ((((of C G).isUnder G.free i).map ((of C G).copy.hom u)).stretch p ((of C G).roof i') ((add_assoc ..).symm.trans eq) ((add_assoc ..).symm.trans row)).trans ?_
  have : dim G.F.M b' - dim G.F.M (b + k • f) ≤ δ := by nlinarith [R.cast_nonneg (α := ℝ)]
  refine (add_le_add ((one_mul _).trans_le this) (mul_le_mul_of_nonneg_left (le_trans ?_ h) k.cast_add_one_pos.le)).trans (by nlinarith [d.cast_nonneg (α := ℝ)])
  rw [Shifted.map_apply _ eq, roof_eq_map_range_pi, roof_eq_map_range_pi]
  refine (relLength_mono₂ ?_ le_rfl).trans (relLength_map_le₂ (.inl _ _ (G.F.M.obj (b₁ + a i'))) _ (G.row i' b₁))
  rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
  refine ⟨_, ⟨v, m, rfl⟩, ?_⟩
  rw [via, Model.Over.mul, sub_eq_zero.2 eq.symm, Tests.Filtration.of_one]; rfl

end Site

end FormsAsCovers.Summit.Products.Bridges
