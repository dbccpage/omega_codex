import Gln.GaussianModel.Ramanujan.Variety.GradedModule.DirectImage
import Gln.GaussianModel.Ramanujan.Variety.Points.ProjectivityCriteria
import Gln.GaussianModel.Ramanujan.Variety.Points.Support

namespace RamanujanBound.Chern
open Function CategoryTheory Variety Filter
open MvPolynomial (eval₂Hom)
variable {k : Type} [CommRing k] {X Y : Variety k} {ι : Type} {f : Map Y X} {w : Y.G →+ ℤ} {t : ι → Y.Form}

theorem exists_homog_sum (M : Y.Mod) [Module.Finite Y.A M] : ∃ (n : ℕ) (d : Fin n → Y.G) (v : Fin n → M),
    ∀ g, ∀ m ∈ M.deg g, ∃ b : Fin n → Y.A, (∀ j, b j ∈ Y.deg (g + d j)) ∧ m = ∑ j, b j • v j := by
  obtain ⟨n, d, u, s⟩ := M.exists_finite_free
  refine ⟨n, d, fun j => u (.single j 1), fun g m h => ?_⟩
  obtain ⟨z, hz, rfl⟩ := Mod.exists_preimage u h (s m)
  exact ⟨z, Mod.mem_free.1 hz, by simp only [← map_smul, ← map_sum, Finsupp.smul_single_one, Finsupp.univ_sum_single]⟩

variable (H : f.RelProj w t)
include H

theorem eventually_mem_supp {M : Y.Mod} {y : Y.Point} (h : y ∈ Y.supp M) : ∃ N, ∀ δ, N ≤ w δ → f.pt y ∈ X.supp (f.push (M.twist δ)) := by
  obtain ⟨g, m, hm, n⟩ : ∃ g, ∃ m ∈ M.deg g, ∀ a ∉ y.ideal, a • m ≠ 0 := by
    contrapose! h
    exact M.notMem_supp_of_deg h
  obtain ⟨i, hi⟩ := H.exists_notMem y
  refine ⟨w g, fun δ l => ?_⟩
  obtain ⟨j, hj⟩ := Int.le.dest l
  obtain ⟨c, hc⟩ := (H.exact (j • (t i).deg + g - δ)).1 (by simp [H.weight, ← hj, add_comm])
  let z := f.toPush (M.twist δ) c ⟨(t i).val ^ j • m, M.smul_mem' (Y.pow_mem (t i).mem j) hm (by simp [hc])⟩
  have : (f.push (M.twist δ)).Homog (.span X.A {z}) := Mod.homog_span _ fun _ e => ⟨c, e ▸ f.toPush_mem _ _⟩
  have le : (⊥ : Submodule X.A (f.push (M.twist δ))).colon (Submodule.span X.A {z}) ≤ (f.pt y).ideal :=
    f.le_pt.2 <| Ideal.map_le_iff_le_comap.2 fun a ha => by_contra fun na => n _ (y.isPrime.mul_notMem na (y.ideal.primeCompl.pow_mem hi j)) <| by
      have := congrArg (f.fromPush _) (show a • z = 0 from Submodule.mem_colon.1 ha z (Submodule.mem_span_singleton_self z))
      rwa [map_smulₛₗ, Map.fromPush_toPush, map_zero, smul_smul] at this
  exact Module.mem_support_iff'.2 ⟨z, fun a na e => na (le (by simpa using e))⟩

variable (onto : Surjective (eval₂Hom f.ring fun i => (t i).val))
include onto

theorem mem_span_pow {g : Y.G} {b : Y.A} (h : b ∈ Y.deg g) :
    letI := f.ring.toAlgebra; b ∈ Submodule.span X.A (.range fun i => (t i).val) ^ (w g).toNat := by
  let _ := f.ring.toAlgebra
  suffices (w g < 0 → Y.O.proj g b = 0) ∧ Y.O.proj g b ∈ Submodule.span X.A (.range fun i => (t i).val) ^ (w g).toNat from Y.O.proj_of_mem h ▸ this.2
  clear h
  obtain ⟨q, rfl⟩ := onto b
  induction q using MvPolynomial.induction_on generalizing g with
  | C a =>
    rw [MvPolynomial.eval₂Hom_C]
    induction a using X.O.induction with
    | add a b h h' => simp only [map_add]; exact ⟨fun l => by rw [h.1 l, h'.1 l, add_zero], add_mem h.2 h'.2⟩
    | mem l a h =>
      rw [Y.O.proj_eq_ite (f.map_mem h)]
      split_ifs with e
      · simpa [← e, H.exact.apply_apply_eq_zero] using ⟨a, rfl⟩
      · simp
  | add a b h h' => simp only [map_add]; exact ⟨fun l => by rw [h.1 l, h'.1 l, add_zero], add_mem h.2 h'.2⟩
  | mul_X q i h =>
    rw [mul_comm, map_mul, MvPolynomial.eval₂Hom_X', ← smul_eq_mul, Y.O.proj_smul (t i).mem]
    obtain ⟨z, m⟩ := @h (g - (t i).deg)
    rw [map_sub, H.weight] at z m
    by_cases l : w g - 1 < 0
    · rw [z l]; simp
    · rw [show (w g).toNat = (w g - 1).toNat + 1 by omega, pow_succ']
      exact ⟨by omega, Submodule.mul_mem_mul (Submodule.subset_span ⟨i, rfl⟩) m⟩

variable (M : Y.Mod) [Module.Finite Y.A M]

theorem finite_push [Finite ι] [IsNoetherianRing X.A] : Module.Finite X.A (f.push M) := by
  let _ := f.ring.toAlgebra
  let _ := Module.compHom M f.ring
  have : IsScalarTower X.A Y.A M := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨n, d, v, h⟩ := exists_homog_sum M
  let S : Submodule X.A M :=
    ⨆ j, (Submodule.span X.A (.range fun i => (t i).val) ^ (w (d j)).toNat).map ((LinearMap.toSpanSingleton Y.A M (v j)).restrictScalars X.A)
  have : Module.Finite X.A S := .of_fg (Submodule.fg_iSup _ fun j => ((Submodule.fg_span (Set.finite_range _)).pow _).map _)
  let u : f.push M →ₗ[X.A] M := ⟨(f.fromPush M).toAddHom, (f.fromPush M).map_smulₛₗ⟩
  refine .of_injective (u.codRestrict S fun z => ?_) fun _ _ e => f.fromPush_injective M H.injective congr(($e).1)
  induction z using (f.push M).induction with
  | add _ _ a b => simpa using add_mem a b
  | mem g z hz =>
    obtain ⟨b, hb, e⟩ := h _ (u z) (f.fromPush_mem hz)
    exact e ▸ sum_mem fun j _ => Submodule.mem_iSup_of_mem j ⟨b j, by simpa [H.exact.apply_apply_eq_zero] using mem_span_pow H onto (hb j), rfl⟩

theorem eventually_null [IsNoetherianRing Y.A] (null : Y.Null M) : ∃ N, ∀ δ, N ≤ w δ → X.Null (f.push (M.twist δ)) := by
  let _ := f.ring.toAlgebra
  let T := Set.range fun i => (t i).val
  obtain ⟨N, hN⟩ : ∃ N, (X.irr.map f.ring * .span T) ^ N ≤ Module.annihilator Y.A M := by
    obtain ⟨a, ha⟩ := null.exists_pow
    obtain ⟨b, hb⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (Ideal.le_radical.trans H.irr.ge) (IsNoetherian.noetherian _)
    exact ⟨b * a, (pow_mul ..).trans_le ((Ideal.pow_right_mono hb a).trans ha)⟩
  have pow (n : ℕ) : Submodule.span X.A T ^ n ≤ (Ideal.span T ^ n).restrictScalars X.A := by
    rw [Submodule.span_pow, Ideal.span, Submodule.span_pow]
    exact Submodule.span_le_restrictScalars ..
  obtain ⟨n, d, v, h⟩ := exists_homog_sum M
  obtain ⟨B, hB⟩ := Finite.exists_le fun j => N - w (d j)
  refine ⟨B, fun δ l => Mod.induction _ (fun g z hz a ha => ⟨N, f.fromPush_injective _ H.injective ?_⟩) fun _ _ => add_mem⟩
  obtain ⟨b, hb, e⟩ := h (f.deg g + δ) (f.fromPush (M.twist δ) z) (f.fromPush_mem (N := M.twist δ) hz)
  rw [map_smulₛₗ, map_zero, e, Finset.smul_sum]
  refine Finset.sum_eq_zero fun j _ => (smul_smul ..).trans (Module.mem_annihilator.1 (hN ?_) _)
  rw [mul_pow, map_pow]
  refine Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ ha) N) (Ideal.pow_le_pow_right ?_ (pow _ (mem_span_pow H onto (hb j))))
  have := hB j
  simp only [map_add, H.exact.apply_apply_eq_zero]
  omega

end RamanujanBound.Chern
