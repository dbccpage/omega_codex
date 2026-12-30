import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Summands.TorsionFree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Modules.RoundingApproximation

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Pairs

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Summit.Prime.Strong
open Robustness.Compare (hit sectionAction_sectionAction sectionAction_comm socle rk_iInf HasSmallDefect IsGuided)
open Robustness.Link (gauge_le kos)
open Robustness.Covers (Cvx)
open Robustness.Exact (off)
open Summit.Model.Over (mem_step)

variable {P K : Type} [Limit.Divisors P] [OpField K] {d n : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {a b u : Deg H}

section

variable {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (Y X : Generic.Part V)

def toMod : Y.row a →ₗ[Kᵐᵒᵖ] (Y.mod X).obj a := (X.row a).mkQ.submoduleMap (Y.row a)

theorem toMod_onto : Function.Surjective (toMod (a := a) Y X) := LinearMap.submoduleMap_surjective _ _

theorem toMod_zero {v} : toMod Y X v = 0 ↔ v.1 ∈ X.row a := Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero _)

theorem act_toMod (s v) : hit (Y.mod X) a b s (toMod Y X v) = toMod Y X ⟨hit V a b s v, Y.keeps (Tests.Filtration.of_mem ..) v.2⟩ := by
  rw [hit, Generic.Part.act_mod (Tests.Filtration.of_mem ..)]; rfl

theorem rk_common {ι : Type} (z : ι → 𝕐.Ring) : Rk (Y.row a ⊓ ⨅ i, (X.row b).comap (hit V a b (z i))) (X.row a) ≤ Rk (⨅ i, (hit (Y.mod X) a b (z i)).ker) ⊥ := by
  rw [← Submodule.map_comap_subtype, Rk.map_left]
  exact gauge_le Rk (toMod Y X) fun v m => ⟨(Submodule.mem_iInf _).2 fun i => (act_toMod ..).trans ((toMod_zero Y X).2 ((Submodule.mem_iInf _).1 (Submodule.mem_comap.1 m) i)), (toMod_zero Y X).1⟩

variable (V u) in
def IsInverted (y : Subring.center 𝕐.Ring) : Prop := Cvx u ∧ y.1 ∈ 𝕐.all.sec u ∧ ∀ ⦃a b⦄, Cvx a → a + u = b → off Rk (hit V a b y) = 0

theorem IsInverted.common {y h} {z : Fin n → 𝕐.Ring} (k : IsInverted u V y) (cv : Cvx a ∧ Cvx h) (mem : ∀ i, z i ∈ 𝕐.all.sec (h : Deg H)) :
    Rk (⨅ i, (hit V (a + u) (a + u + h) (z i)).ker) ⊥ ≤ Rk (⨅ i, (hit V a (a + h) (z i)).ker) ⊥ := (Robustness.Compare.common_move mem y (mem_step k.2.1 a)).trans_eq <| by
  rw [(add_eq_zero.1 (k.2.2 cv.1 rfl)).2, (add_eq_zero.1 (k.2.2 (cv.1.add cv.2) (add_right_comm ..))).1]; simp

theorem IsInverted.fills {y w} {z : Fin (d + 1) → _} (k : IsInverted (d • u) V y) (l : IsInverted ((d + 1) • u) V w) (cv : Cvx a ∧ Cvx u) (div : Products.Lat.Divides 𝕐 z u (d • u.1)) :
    Rk ⊤ (⨆ i, (hit V a (a + u) (z i)).range) = 0 := by
  obtain ⟨t, m, e⟩ := div.2 (show Cvx (0 : Deg H) from .zero) w (𝕐.sec_le (le_of_eq (by push_cast; module)) l.2.1)
  replace m i : t i ∈ 𝕐.all.sec ↑(a + d • u - a) := 𝕐.sec_le (le_of_eq (by push_cast; module)) (m i)
  have deg i : (z i).1 ∈ 𝕐.all.sec ↑(a + u + d • u - (a + d • u)) := by simpa using div.1 i
  refine le_zero_iff.1 ((Robustness.Exact.gauge_le_map Rk (hit V (a + u) (a + u + d • u) y) le_top le_top).trans (add_nonpos ((Rk.mono_left le_top).trans
    ((Rk.triangle _ (⨆ i, (hit V (a + d • u) _ (z i)).range) _).trans (add_nonpos ?_ ?_))) (by simpa using (add_eq_zero.1 (k.2.2 (cv.1.add cv.2) rfl)).1)))
  · refine (Rk.anti_right ?_).trans (add_eq_zero.1 (l.2.2 cv.1 (by module))).2.le
    rintro _ ⟨v, rfl⟩
    rw [show w.1 = ∑ i, z i * t i by rw [e], Robustness.Compare.sectionAction_sum fun i => 𝕐.all.mul_mem_sub (m i) (deg i)]
    exact Submodule.sum_mem_iSup fun i => ⟨_, sectionAction_sectionAction (m i) (deg i) v⟩
  refine (Rk.iSup_le_sum ..).trans (Finset.sum_nonpos fun i _ => ?_)
  rw [← Submodule.map_top, Rk.map_left]
  refine (Rk.anti_right ?_).trans (add_eq_zero.1 (k.2.2 cv.1 rfl)).2.le
  rintro _ ⟨v, rfl⟩; exact ⟨_, Submodule.mem_iSup_of_mem i ⟨v, rfl⟩, sectionAction_comm y (mem_step k.2.1 a) (mem_step (div.1 i) a) (by abel) v⟩

end

variable {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} {χ : Change 𝕐.C 𝕐.Fn 𝕋.base.C 𝕋.base.Fn}

structure Leaf.IsTorsionReduced (T : Leaf H 𝕋 χ) (𝒯 : Set (Deg H)) (𝓞 : AddSubmonoid (Deg H)) (h : Deg H) (n : ℕ) (η : ENNReal) : Prop where
  calm : HasSmallDefect (T.Y.mod (T.torsion 𝒯)) h n η
  fill {b : Deg H} {y : Fin (d + 1) → _} : Weak.ample H b → Cvx (n • h - b) → Products.Lat.Divides 𝕐 y b (d • b.1) → Rk ⊤ (⨆ i, (hit (T.Y.mod (T.torsion 𝒯)) 0 b (y i)).range) ≤ η
  poles : ∀ u ∈ 𝓞, ∃ y, IsInverted u (T.Y.mod (T.torsion 𝒯)) y
  few : ∀ u ∈ 𝓞, ∀ j ≤ n, Rk ((T.torsion 𝒯).row (j • h + u)) (T.X.row _) ≤ η

set_option maxHeartbeats 800000 in
variable (d n) in
theorem exists_pow_dvd_ramDeg : ∃ N C : ℕ, n ≤ N ∧ ∀ {P : Type} [Limit.Divisors P] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H} {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} {χ} (T : Leaf H 𝕋 χ) {𝓞 : AddSubmonoid (Deg H)} {h η}
    {z : Fin (d + 1) → 𝕐.Ring}, Weak.ample H h → IsGuided (T.Y.mod T.X) h ((d + 2) * n) η → (∀ u ∈ 𝓞, ∃ y, IsInverted u (T.Y.mod T.X) y) → (∀ i, z i ∈ 𝕐.all.sec h) →
    (∀ j < N, Rk (⨅ i, (hit (T.Y.mod T.X) (j • h) (j • h + h) (z i)).ker) ⊥ ≤ η) → T.IsTorsionReduced ((N • h + ·) '' 𝓞) 𝓞 h n (C * η) := by
  obtain ⟨C, calm⟩ := Robustness.Compare.exists_rank_top_iSup_range_le d
  obtain ⟨k, wide⟩ : ∃ k, (d + 2) * n = k := ⟨_, rfl⟩
  obtain ⟨N, eq⟩ : ∃ N, 2 * k + 3 + (d + 1) * ((d + 1) * (k + 1)) = N := ⟨_, rfl⟩
  refine ⟨N, C * (2 * (d + 2) ^ N + 1) + (d + 2) ^ N, by have : n ≤ (d + 2) * n := Nat.le_mul_of_pos_left n (d + 1).succ_pos; omega,
    fun {P _ 𝕏 𝕐 H 𝕋 χ} T 𝓞 h η z am guide poles mem ray => ?_⟩
  have ch : Cvx h := Weak.isConvex_of_ample am; have nat (j : ℕ) : Cvx (j • h) := Products.Rough.convex_nsmul ch j
  have cv {u} (m : u ∈ 𝓞) := (poles u m).choose_spec.1
  have top {u} (m : u ∈ 𝓞) : Weak.ample H (N • h + u) := add_sub_cancel h (N • h + u) ▸ (Weak.ample H).add am
    (show Cvx (N • h + u - h) from ((cv m).add (ch.smul (x := N - 1) (by norm_num; omega))).congr)
  set X := T.torsion ((N • h + ·) '' 𝓞)
  have few {u} (m : u ∈ 𝓞) (i) : ∀ j, j + i = N → Rk (X.row (j • h + u)) (T.X.row _) ≤ (d + 2) ^ i * η := by
    induction i with
    | zero =>
      rintro j (rfl : j = N)
      exact (Rk.eq_zero fun v k => by simpa [hit, Tests.Filtration.of_one, RamanujanBound.GrMod.act_one] using (Leaf.mem_torsion.1 k).2 _ ⟨u, m, rfl⟩ (top m) 1 (𝕐.all.one_mem_sub _)).trans_le bot_le
    | succ i ih =>
      intro j e
      replace ih := ih (j + 1) (by omega); rw [succ_nsmul, add_right_comm] at ih
      have first := rk_iInf (U := X.row (j • h + u)) (U' := T.X.row (j • h + u + h)) (hit T.V _ _ <| z ·) fun _ =>
        (Rk.mono_left (Submodule.map_le_iff_le_comap.2 (X.keeps (Tests.Filtration.of_mem ..)))).trans ih
      refine (Rk.triangle ..).trans ((add_le_add (((Rk.mono_left (le_inf (show X.row (j • h + u) ≤ T.Y.row _ from inf_le_left) le_rfl)).trans (Rk.inf_inf ..)).trans
        (add_le_of_nonpos_of_le (Rk.self _).le first))
        ((rk_common T.Y T.X z).trans (((poles u m).choose_spec.common ⟨nat j, ch⟩ mem).trans (ray j (by omega))))).trans ?_)
      exact (add_le_add le_rfl (le_mul_of_one_le_left' (one_le_pow₀ (n := i) (le_add_left one_le_two : 1 ≤ (d + 2 : ENNReal))))).trans_eq (by push_cast; ring)
  replace few {u} (m : u ∈ 𝓞) j (l : j ≤ N) := (few m _ j (Nat.add_sub_cancel' l)).trans (mul_le_mul_left (pow_le_pow_right₀ (le_add_left one_le_two) (N.sub_le j)) η)
  obtain ⟨f, val⟩ : ∃ f : ∀ a, (T.Y.mod T.X).obj a →ₗ[𝕋.base.Cᵐᵒᵖ] (T.Y.mod X).obj a, ∀ a v, f a (toMod _ _ v) = toMod _ _ v :=
    ⟨fun a => (Submodule.factor (T.le_torsion _ a)).restrict (by rintro _ ⟨v, m, rfl⟩; exact ⟨v, m, rfl⟩), fun _ _ => rfl⟩
  have onto a : (f a).range = ⊤ := LinearMap.range_eq_top.2 ((toMod_onto _ _).forall.2 fun v => ⟨_, val a v⟩)
  have comm {a b} s : ∀ v, f b (hit _ a b s v) = hit _ a b s (f a v) := (toMod_onto _ _).forall.2 fun v => by rw [act_toMod, val, val, act_toMod]
  have near j (l : j ≤ 2 * k + 3) : off Rk (f (j • h)) ≤ (d + 2) ^ N * η := by
    have := few 𝓞.zero_mem j (by omega); rw [add_zero] at this
    rw [off, onto, Rk.self, add_zero, ← Submodule.map_comap_eq_of_surjective (toMod_onto _ _) (f _).ker, Rk.map_left]
    exact le_trans (gauge_le Rk (Submodule.subtype _) fun v m => ⟨(toMod_zero _ X).1 ((val _ v).symm.trans m), (toMod_zero _ _).2⟩) this
  obtain ⟨flat, fill⟩ := calm (W := T.Y.mod X) am wide (Robustness.Compare.IsGuided.trans (wide ▸ guide) fun i p j q => (Robustness.Compare.mimics_of_square comm (near i p) (near j q)).2) fun a _ high =>
    bot_unique <| (toMod_onto _ _).forall.2 fun v m => (toMod_zero _ _).2 <| Leaf.mem_torsion.2 ⟨v.2, by
      rintro _ ⟨u, i, rfl⟩ g s sec
      obtain ⟨y, div⟩ := Robustness.Compare.exists_divides 𝕐 (nat ((d + 1) * (k + 1)))
      have := (Submodule.mem_iInf _).1 (Robustness.Compare.le_socle (h := N • h + u - a) div (((high.add (cv i)).add (nat (k + 3))).congr (by rw [← eq]; module)) rfl
        ((Robustness.Compare.socle_le div.1).1 m)) ⟨s, sec⟩
      rw [LinearMap.mem_ker, act_toMod, toMod_zero] at this
      replace this := (Leaf.mem_torsion.1 this).2 _ ⟨u, i, rfl⟩ g 1 (by rw [add_sub_cancel]; exact 𝕐.all.one_mem_sub _)
      rwa [sectionAction_sectionAction (mem_step sec a) (by rw [add_sub_cancel]; exact 𝕐.all.one_mem_sub _), one_mul] at this⟩
  have most : C * ((d + 2) ^ N * η + (d + 2) ^ N * η + η) + (d + 2) ^ N * η = (C * (2 * (d + 2) ^ N + 1) + (d + 2) ^ N : ℕ) * η := by push_cast; ring
  refine ⟨fun _ _ _ p q r s t => (flat p q r s t).trans (le_self_add.trans most.le), fun p q r => (fill p ((q.add (nat ((d + 1) * n))).congr (by rw [← wide]; module)) r).trans (le_self_add.trans most.le),
    fun u m => (poles u m).imp fun y p => ⟨p.1, p.2.1, fun a b ca e => add_eq_zero.2 ⟨Rk.eq_zero ((toMod_onto _ _).forall.2 fun v k => ?_), le_zero_iff.1 ?_⟩⟩,
    fun u m j l => (few m j (by have : n ≤ (d + 2) * n := Nat.le_mul_of_pos_left n (d + 1).succ_pos; omega)).trans (le_add_self.trans most.le)⟩
  · subst e; rw [LinearMap.mem_ker, act_toMod, toMod_zero] at k
    refine (toMod_zero _ _).2 (Leaf.mem_torsion.2 ⟨v.2, ?_⟩)
    rintro _ ⟨w, i, rfl⟩ g s sec
    have null := (rk_common (a := N • h + w) (b := N • h + w + u) T.Y T.X fun _ : Unit => y.1).trans_eq (c := 0)
      (by rw [iInf_const]; exact (add_eq_zero.1 (p.2.2 ((nat N).add (cv i)) rfl)).1)
    refine (Submodule.map_le_map_iff_of_injective (T.inj g) ..).1 (saturated_iff_fg.2 (T.odd g T.X (by simp)).1 (le_zero_iff.1 ((Rk.map_le ..).trans null)))
      ⟨T.Y.keeps (Tests.Filtration.of_mem ..) v.2, (Submodule.mem_iInf _).2 fun _ => ?_⟩
    rw [Submodule.mem_comap, sectionAction_comm y (mem_step p.2.1 a) sec (by beta_reduce; abel)]
    exact (Leaf.mem_torsion.1 k).2 _ ⟨_, add_mem i m, (add_assoc ..).symm⟩ ((Weak.ample H).add g p.1) s (by rwa [add_sub_add_right_eq_sub])
  rw [← onto, ← Submodule.map_top, Rk.map_left]
  exact (Rk.anti_right (by rintro _ ⟨v, rfl⟩; exact ⟨_, (comm _ v).symm⟩)).trans (add_eq_zero.1 (p.2.2 ca e)).2.le

end FormsAsCovers.Summit.Prime.Pairs
