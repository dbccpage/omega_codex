import Gln.GaussianModel.Ramanujan.Variety.Koszul.Defs
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Duality.Defs
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Duality.AmpleDivisors
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.SerreTheorems

namespace RamanujanBound.Variety
open CategoryTheory Function Filter

variable {k : Type} [Field k] {X : Variety k} {M N P : X.Mod} {h g : X.G} {x : X.Point}

namespace Mod

abbrev spanRay (M : X.Mod) (h g : X.G) : Submodule X.A M := M.spanDeg (.range fun n : ℕ => g + n • h)

theorem null_spanRay (M : X.Mod) (hh : X.Ample h) (g : X.G) : X.Null (M ⧸ M.spanRay h g) := by
  refine (M.quot (M.spanRay h g)).null_iff.2 (Set.eq_empty_of_forall_notMem fun x => notMem_supp_of_deg _ ?_)
  rintro d _ ⟨m, hm, rfl⟩
  obtain ⟨n, a, ha, hx⟩ := (hh x (g - d)).exists
  exact ⟨a, hx, (Submodule.Quotient.mk_eq_zero _).2 (mem_spanDeg (g := g + n • h) (M.smul_mem' ha hm) ⟨n, rfl⟩)⟩

theorem fg_spanDeg_of_fg {B : Set X.G} (hB : B.Finite) (H : ∀ g, (M.deg g).FG) : (M.spanDeg B).FG := by
  have := hB.to_subtype
  convert Submodule.fg_iSup (fun b : B => .span X.A (M.deg b : Set M)) fun b => (H b).span using 1
  rw [← Submodule.span_iUnion, spanDeg]
  congr 1; ext; simp

theorem fg_spanRay_of_exact [IsNoetherianRing X.A] (H : ∀ g, (M.deg g).FG) (t : X.Form) {r : ℕ} (hr : 0 < r) (ht : t.deg = r • h)
    {u : M →ₗ[X.A] N} (hu : M.Shifts N u) (E : ∀ m, u m = 0 → ∃ m', t.val • m' = m) (hN : ∀ g, (N.spanRay h g).FG) : (M.spanRay h g).FG := by
  obtain ⟨e, he⟩ := hu
  let S (n : ℕ) := M.spanDeg ((fun n : ℕ => g + n • h) '' .Iic n)
  have mono : Monotone S := fun _ _ l => spanDeg_mono (Set.image_mono (Set.Iic_subset_Iic.2 l))
  have le (n) : S n ≤ M.spanRay h g := spanDeg_mono (Set.image_subset_range ..)
  have mem {n l : ℕ} {m : M} (hm : m ∈ M.deg (g + n • h)) (hl : n ≤ l) : m ∈ S l := mem_spanDeg hm ⟨n, hl, rfl⟩
  have fg : (⨆ n, (S n).map u).FG := (hN (g + e)).of_le <| iSup_le fun n => Submodule.map_le_iff_le_comap.2 <| (le n).trans <|
    spanDeg_le.2 <| Set.forall_mem_range.2 fun l m hm => mem_spanDeg (he _ m hm) ⟨l, add_right_comm ..⟩
  obtain ⟨l, hl⟩ := fg.stabilizes_of_iSup_eq ⟨fun n => (S n).map u, fun _ _ l => Submodule.map_mono (mono l)⟩ rfl
  suffices M.spanRay h g ≤ S (l + r) from (le _).antisymm this ▸ fg_spanDeg_of_fg ((Set.finite_Iic _).image _) H
  refine spanDeg_le.2 (Set.forall_mem_range.2 fun n => ?_)
  induction n using Nat.strong_induction_on with | _ n ih
  intro m hm
  obtain lt | ge := le_total n r
  · exact mem hm (by omega)
  obtain ⟨n, rfl⟩ := exists_add_of_le ge
  obtain ⟨s, hs, eq⟩ := hl.le (Submodule.mem_iSup_of_mem _ (Submodule.mem_map_of_mem (mem hm le_rfl)))
  obtain ⟨m', hm'⟩ := E (m - s) (by simp [eq])
  rw [← M.proj_of_mem hm, ← eq_sub_iff_add_eq.1 hm', map_add, M.proj_smul t.mem, show g + (r + n) • h - t.deg = g + n • h by rw [ht]; module]
  exact add_mem (Submodule.smul_mem _ _ (ih n (by omega) _ (M.proj_mem ..))) (M.proj_mem_of_mem (mono (l.le_add_right r) hs) _)

theorem Shifts.mapH {u : M →ₗ[X.A] N} (hu : M.Shifts N u) (i : ℕ) : (M.H i).Shifts (N.H i) (X.mapH i u) := hu.imp fun _ he _ _ => mapH_mem he

theorem Shifts.δ {u : M →ₗ[X.A] N} {v : N →ₗ[X.A] P} (hu : M.Shifts N u) (hv : N.Shifts P v) (E : X.ShortExact u v) (i : ℕ) :
    (P.H i).Shifts (M.H (i + 1)) (E.δ i) := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  refine ⟨-(a + b), fun g c hc => ShortExact.δ_mem (f := ofHom M (N.twist a) u ha)
    (g := ofHom (N.twist a) (P.twist (a + b)) v fun g n hn => by simpa only [add_assoc] using hb _ n hn) E ?_⟩
  change c ∈ (P.twist (a + b)).cohomologyDegreePart i _
  rwa [cohomologyDegreePart_twist, neg_add_cancel_right]

noncomputable abbrev dualCohomology (M : X.Mod) (i : ℕ) : X.Mod := (M.H i).kDual

theorem dual_mapCohomology_lsmul (M : X.Mod) (t : X.Form) (i : ℕ) : ((M.shifts_lsmul t).mapH i).dual = LinearMap.lsmul X.A _ t.val := by
  ext f c
  exact congrArg f.lin (mapH_lsmul t.val c)

end Mod

variable [X.Projective]

theorem Coherent.fg_spanRay_dualCohomology (hM : X.Coherent M) (hh : X.Ample h) (i : ℕ) (g : X.G) : ((M.dualCohomology i).spanRay h g).FG := by
  induction i using Nat.strong_induction_on generalizing M g with | _ i ih
  obtain ⟨r, hr, t, ht, E⟩ := ((eventually_gt_atTop 0).and (hM.eventually_shortExact_mul hh)).exists
  have fg (g) : ((M.dualCohomology i).deg g).FG := Mod.fg_kDual (hM.finite_H i _)
  obtain _ | i := i
  · have s := ((M.shifts_lsmul t).mapH 0).surjective E.injective
    rw [M.dual_mapCohomology_lsmul] at s
    exact Mod.fg_spanRay_of_exact (N := X.O) fg t hr ht ⟨0, zero_mem _⟩ (fun f _ => s f) fun _ => IsNoetherian.noetherian _
  · have s := (E.delta i).shifts.exact ((M.shifts_lsmul t).mapH _) (E.exact₁ i)
    rw [M.dual_mapCohomology_lsmul] at s
    exact Mod.fg_spanRay_of_exact fg t hr ht (E.delta i).shifts.shifts_dual (fun f => (s f).1)
      (ih i i.lt_succ_self (M := Mod.coker (M.mul t)) (hM.quot _))

theorem Coherent.coherent_dualCohomology (hM : X.Coherent M) (i : ℕ) : X.Coherent (M.dualCohomology i) :=
  X.exists_ample.elim fun _ hh => ⟨_, hM.fg_spanRay_dualCohomology hh i 0, Mod.null_spanRay _ hh 0⟩

end RamanujanBound.Variety
