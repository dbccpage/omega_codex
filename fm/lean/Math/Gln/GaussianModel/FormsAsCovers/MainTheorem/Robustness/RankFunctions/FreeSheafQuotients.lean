import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.GoverningRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.RankStability

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport Set
open Transport.Frame (rowModuleFunctor)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Summit.Near (EvenSiteBaseChange)
open Products.Rough (HasLengths ex dm ex_mono constants sharp isSharp_sharp submoduleKoszulLength hilbert shift IsSlim convex_of convex_add convex_smul)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {N K : ℕ} {η : ℝ}

open QuaternionForms GaussianFoundations.Laurent
open Products.Rough (IsNear hom_act)
open Summit.Model.Over (mul Kernels)

section
variable {H : (convex P).Convex} {h b W : Deg H} {δ : ℝ}

variable (K h b W) in
structure IsQuotient (F : Y.Sheaf H) (S : Products.GradedSubmodules (F.M.twist b)) : Prop where
  nonneg : 0 ≤ h.1 ∧ 0 ≤ W.1
  start : IsConvex (b + h).1 ∧ IsConvex (b + h - W).1
  size : ∃ r > 0, ∀ {g : Deg H}, IsConvex g.1 → Summit.Model.dim F.M g = r * X.vol g
  free ⦃a c : Deg H⦄ ⦃s⦄ : s ∈ Y.all.sec ↑(c - a) → IsUnit s → Function.Injective (mul F.M a c s).hom
  kills : ∀ n ∈ Icc 1 K, (mul F.M (n • h + (b - W)) (n • h + b) 1).hom.range ≤ S.1 (n • h)

theorem IsQuotient.exists_cut {F : Y.Sheaf H} {S} (q : IsQuotient K h b W F S) (_ : IsConvex h.1) : ∃ (E : Y.Mod H) (_ : HasLengths E) (π : F.M.twist b ⟶ E), Products.Rough.IsSheaf (E.twist h) ∧
    Summit.Model.Over.Kills E W ∧ (∀ a, Function.Surjective (π.app a)) ∧ ∀ a, IsConvex (a - h).1 → (π.app a).hom.ker ≤ (mul (F.M.twist b) (a - W) a 1).hom.range := by
  obtain ⟨r, r0, size⟩ := q.size
  obtain ⟨E, π, kills, onto, each⟩ := exists_divided F r0 (q.free · isUnit_one) size (fun {a v} _ m u => le_add_of_le_of_nonneg
    (Compare.dim_range_of_injective (q.free (Summit.Model.Over.mem_step m a) u)).ge le_rfl) q.start.2 q.start.1 (sub_le_self _ q.nonneg.2)
  rw [← twist_eq F.M (show -h + (b + h) = b by abel)]
  refine ⟨E.M.twist (-h), inferInstance, (GrMod.twistF _ _ _).map π, by rw [twist_eq _ (add_neg_cancel h), twist_zero]; exact Products.Rough.isSheaf_of E,
    kills_twist (sub_sub_cancel (b + h) W ▸ kills) _, fun _ => onto _, fun a c => (each (a + -h) c).1.trans_eq ?_⟩
  rw [Summit.Model.Over.Sheaf.mul_twist, Summit.Model.Over.Sheaf.mul_twist]
  exact congrArg (fun x => (mul F.M x (a + -h + (b + h)) 1).hom.range) (by abel)

set_option maxHeartbeats 800000 in
theorem IsQuotient.exists_sheaf [NeZero d] {F : Y.Sheaf H} {S} (q : IsQuotient K h b W F S) (am : IsAmple (Y.all.rich H) h) (le : N + (d + 2) ≤ K)
    (near : ∀ (𝔸) [Same (Y.all.axes H) 𝔸], 𝔸.h = h → ∀ n ≤ N, Ranks.koszulHomologyLength₃ 𝔸 (spaces (Products.GradedSubmodules.quot S)) (n • h + h) ≤ δ) :
    ∃ (E : Y.Mod H) (_ : HasLengths E) (Z : Products.GradedSubmodules E) (u : spaces (Products.GradedSubmodules.quot S) ⟶ spaces (Products.GradedSubmodules.quot Z)), (∀ n ∈ Icc 1 K, isoError (u.app (n • h)) ≤ 0) ∧
      Summit.Model.Over.Kills E W ∧ (Products.Rough.IsSheaf (E.twist h) ∧ IsNear (Products.GradedSubmodules.mod (Products.Rough.twist Z h)) h ((· • h) '' Iic N) δ) ∧
      ∀ j ≤ N, Within (Unique.own (E.twist (j • h))) (Unique.own (F.M.twist (K • h + b))) := by
  obtain ⟨E, _, π, sheaf, kills, onto, each⟩ := q.exists_cut am.nef
  have ker n (m : n ∈ Icc 1 K) : (π.app (n • h)).hom.ker ≤ S.1 _ := (each _ (convex_of (convex_nsmul am.nef (n - 1)) (by rw [sub_nsmul _ m.1]; module))).trans <| by
    rw [Summit.Model.Over.Sheaf.mul_twist]; exact (congrArg (fun a => (mul F.M a (n • h + b) 1).hom.range) (by abel)).trans_le (q.kills n m)
  let u : Products.GradedSubmodules.quot S ⟶ Products.GradedSubmodules.quot (Products.GradedSubmodules.map π S) := ⟨fun a => ModuleCat.ofHom (Submodule.mapQ _ _ (π.app a).hom (Submodule.le_comap_map ..)), fun a b x =>
    ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg ((Products.GradedSubmodules.map π S).1 b).mkQ (hom_act π x v)))⟩
  refine ⟨E, inferInstance, _, onSpaces u, fun n l => isoError_null u (Gauge.eq_zero _ fun v m => ?_) (Gauge.eq_zero _ fun v _ =>
      ((Submodule.mkQ_surjective _).comp (onto _) v).elim fun w e => ⟨(S.1 _).mkQ w, e⟩), kills,
    ⟨sheaf, (sheaf.isNear_quot am (forall_mem_image.2 fun n _ => convex_nsmul am.nef n)).1 fun 𝔸 _ e a m => ?_⟩, fun j l => ?_⟩
  · obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
    exact (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.comap_map_eq_self (ker n l)).le ((Submodule.Quotient.mk_eq_zero ((Products.GradedSubmodules.map π S).1 _)).1 m))
  · obtain ⟨n, (l : n ≤ N), rfl⟩ := m
    subst e
    rw [Products.Rough.fault_eq]
    exact (Products.Rough.submoduleKoszulLength_twist (M := Products.GradedSubmodules.quot (Products.GradedSubmodules.map π S)) (Z := ⊤)).trans_le ((flaw_quot_map_le (a := n • 𝔸.h + 𝔸.h) π onto 𝔸 fun k _ => by
      rw [← succ_nsmul, ← add_smul]; exact ker _ ⟨by omega, by omega⟩).trans ((defect_spaces_eq_defect_top ..).ge.trans (near 𝔸 rfl n l)))
  obtain ⟨z, mem, unit⟩ := Y.exists_central (convex_nsmul am.nef (K - j))
  have step a : a + (K • h + b) - (a + j • h + b) = (K - j) • h := by rw [sub_nsmul _ (by omega)]; module
  have m a : Y.all.of ((K - j) • h) z ∈ Y.all.deg H (a + (K • h + b) - (a + j • h + b)) := step a ▸ Tests.Filtration.of_mem ..
  let f : (F.M.twist b).twist (j • h) ⟶ F.M.twist (K • h + b) := ⟨fun _ => F.M.act _ _ (Y.all.of ((K - j) • h) z), fun a c s =>
    (F.M.act_comp' (m c) _ s).trans ((congrArg _ (Subring.mem_center_iff.1 (Y.all.cen ((K - j) • h) z).2 s).symm).trans (F.M.act_comp (m a) _ s).symm)⟩
  let p : (F.M.twist b).twist (j • h) ⟶ E.twist (j • h) := (GrMod.twistF _ _ _).map π
  have x a := (mono_iff_rank ((onSpaces f).app a)).2 ((rank_onSpaces _).trans ((Compare.dim_range_of_injective (by
    have := q.free ((step a).symm ▸ mem) unit; rwa [Summit.Model.Over.mul, step] at this)).trans len_spaces.symm))
  have y a := (epi_iff_rank ((onSpaces p).app a)).2 ((rank_onSpaces _).trans ((congrArg dm (LinearMap.range_eq_top.2 (onto _))).trans len_spaces.symm))
  exact within_iff.2 ⟨_, onSpaces f, onSpaces p, ⟨fun _ _ e => GrMod.hom_ext fun a => (cancel_mono ((onSpaces f).app a)).1 (congrArg (·.app a) e)⟩,
    ⟨fun _ _ e => GrMod.hom_ext fun a => (cancel_epi ((onSpaces p).app a)).1 (congrArg (·.app a) e)⟩⟩

theorem exists_if {p : Prop} {T} {q : ∀ (E : Y.Mod H) (_ : HasLengths E) (Z : Products.GradedSubmodules E), (T ⟶ spaces (Products.GradedSubmodules.quot Z)) → Prop} (F : Y.Sheaf H) (k : p → ∃ E f Z u, q E f Z u) :
    ∃ E f Z u, p → q E f Z u := (em p).elim (fun x => let ⟨E, f, Z, u, y⟩ := k x; ⟨E, f, Z, u, fun _ => y⟩) fun n => ⟨F.M, inferInstance, ⊥, 0, (absurd · n)⟩

end

set_option maxHeartbeats 800000 in
theorem exists_both (d N : ℕ) [NeZero d] : ∃ (K : ℕ) (x : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange X.self}
    {h b W : ∀ i, Deg (H i)} {am t c c' σ τ σ' τ' δ m} {J J' : Site ↪ Site} {γ} {F : ∀ i, (𝕋 i).base.Sheaf (H i)} {S : ∀ i, Products.GradedSubmodules ((F i).M.twist (b i))}
    {M : ∀ i, GrMod (X.self.all.deg (H i)) (ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ)} [∀ i, HasLengths (M i)], (∀ i, Grounds J γ (Products.GradedSubmodules.quot (S i)) (M i)) →
    Governs (𝕋 := 𝕋) (h := h) N 𝒰 am (fun i => {(W i).1}) t c σ τ → Governs (𝕋 := 𝕋) N 𝒰 am (fun i => {(W i).1}) t c' σ' τ' → Disjoint (range J) (range J') → 0 < δ →
    (∀ k, ∃ B, ∀ᶠ i in 𝒰, IsOddFreeCover K J γ (h i) B (Products.power ((F i).M.twist (K • h i + b i)) (Fin k))) →
    (∀ᶠ i in 𝒰, IsQuotient K (h i) (b i) (W i) (F i) (S i) ∧ ∀ n ∈ Icc 1 K, len ((spaces (M i)).obj (n • h i)) ≤ m ∧ Ranks.koszulHomologyLength₃ (am i).axes (spaces (M i)) (n • h i) ≤ δ) →
    |σ (spaces <| M ·) - σ' (spaces <| M ·)| ≤ x * δ := by
  obtain ⟨K, x, main⟩ := exists_same d N
  obtain ⟨L, eq⟩ : ∃ L, K + (d + 2) + N + ((d + 2) * (d + 1 + 2) + (d + 1)) = L := ⟨_, rfl⟩
  refine ⟨L, x * (Hodge.flawCostConstant d (d + 1) + 1), fun {P ι _ X 𝒰 H 𝕋 h b W am t c c' σ τ σ' τ' δ m J J' γ F S M _} ground g g' apart pos beds good => ?_⟩
  have mem {n} (l : n ∈ Finset.Icc 1 N) : n ∈ Icc 1 L := (Finset.mem_Icc.1 l).imp_right (by omega)
  obtain ⟨U, all : ∀ᶠ i in 𝒰, i ∈ U, each⟩ := good.exists_mem
  choose E _ Z u spec using fun i => exists_if (F i) fun u : i ∈ U => (each i u).1.exists_sheaf (N := K) (δ := (Hodge.flawCostConstant d (d + 1) + 1) * δ) (am i) (by omega) fun 𝔸 _ e n l => by
    obtain ⟨𝔹, -, x : 𝔹.h = h i, y⟩ := exists_image (Diagonal.PartialClassEmbedding.isProper_ground (𝕋 i).base (H i)) (am i).axes (am i)
    refine (defect_le_of_change_axes (e.trans x.symm) (x ▸ (am i).nef) pos.le fun k _ => ?_).trans (by linarith only [pos])
    rw [← (ground i).flaw_spaces_eq_of_groundMap (𝔸 := (am i).axes) x y, x, ← succ_nsmul, ← add_smul]; exact ((each i u).2 _ ⟨by omega, by omega⟩).2
  choose null kills spec using spec
  replace good := all
  choose v iso using fun i => (exists_null (Products.GradedSubmodules.quot (S i))).elim (ground i).exists_iso
  let w i := (renumber X γ).moved.map ((gradedRestrictionFunctor (Diagonal.PartialClassEmbedding.groundMap (𝕋 i).base (H i))).map ((gradedRestrictionFunctor (onSites (𝕋 i).base (H i) J)).map (u i)))
  have zero : ∀ᶠ i in 𝒰, ∀ n ∈ Finset.Icc 1 N, isoError ((v i ≫ w i).app (n • h i)) ≤ 0 := good.mono fun i k n l => (isoError_comp_le ..).trans (add_nonpos (iso ..) (by
    rw [isoError_eq, Compare.Mover.rank_moved, Compare.Mover.len_moved, Compare.Mover.len_moved]; exact (isoError_eq _).ge.trans (null i k n (mem l))))
  have same {σ} (r : Ranks.IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (kind _ (H i) ∅)) N σ) := rank_congr r (fun i => v i ≫ w i)
    ⟨m, good.mono fun i k n l => ⟨((each i k).2 n (mem l)).1, fun _ => False.elim⟩⟩ ⟨m, (good.and zero).mono fun i k n l =>
      ⟨(eq_of_abs_sub_nonpos ((abs_len_sub_le _).trans (k.2 n l))).ge.trans ((each i k.1).2 n (mem l)).1, fun _ => False.elim⟩⟩ zero
  rw [same g.1, same g'.1, mul_assoc]
  exact main (Z := Z) (F := fun i => (F i).M.twist (L • h i + b i)) g g' apart (by positivity) (fun k => (beds k).imp fun _ l => l.mono fun i ⟨M, j, Γ, u, a, b, bdd, odd⟩ =>
    ⟨M, j, Γ, u, a, b, fun x m => bdd x ⟨m.1, m.2.trans (Nat.cast_le.2 (by omega))⟩, odd⟩) (good.mono fun i q => ⟨(each i q).1.nonneg.1, fun _ e => e ▸ ⟨(each i q).1.nonneg.2, kills i q⟩, spec i q⟩)

end FormsAsCovers.Summit.Robustness.Values
