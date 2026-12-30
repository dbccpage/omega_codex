import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.GenericInjectivity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GradedSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.AmpleDegreeAxes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Matrices
import Mathlib.LinearAlgebra.Vandermonde

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Filter
open Summit.Model (IsExactAt koszul koszul_apply)
open scoped ENNReal

variable {G B S R K τ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [OpField K] {r : ℕ}
  (𝔸 : Axes 𝒜 r) {a g : G} {t : τ → Subring.center B}

def pencil (c : Subring.center B) : Subring.center B := ∑ i : Fin (r + 1), c ^ i.1 * 𝔸.cen i

theorem pencil_mem {c : Subring.center B} (m : c.1 ∈ 𝒜 0) : (pencil 𝔸 c).1 ∈ 𝒜 𝔸.h := by
  rw [pencil]; push_cast
  exact sum_mem fun i _ => by simpa using! SetLike.mul_mem_graded (SetLike.pow_mem_graded i m) (𝔸.mem i)

theorem exists_pencil_sum (unit : Pairwise fun u v => IsUnit (t u - t v)) {u : Fin (r + 1) → τ} (inj : u.Injective) (i) :
    ∃ c : _ → B, ∑ j, c j * pencil 𝔸 (t (u j)) = 𝔸.x i := by
  obtain ⟨A, e⟩ := ((Matrix.vandermonde (t ∘ u)).isUnit_iff_isUnit_det.2 (by
    rw [Matrix.det_vandermonde]
    exact IsUnit.prod_iff.2 fun _ _ => IsUnit.prod_iff.2 fun _ m => unit (inj.ne (mem_Ioi.1 m).ne'))).exists_left_inv
  have : ∑ j, A i j * pencil 𝔸 (t (u j)) = 𝔸.cen i := congrFun ((A.mulVec_mulVec 𝔸.cen (.vandermonde (t ∘ u))).trans (e ▸ Matrix.one_mulVec _)) i
  exact ⟨(A i ·), by simpa using! congrArg Subtype.val this⟩

abbrev multiples (M : GrMod 𝒜 (ModuleCat.{0} R)) (h : G) (z : Subring.center B) : GradedSubmodules M := (Shifted.central M h z).map ⊤

theorem multiples_apply {M : GrMod 𝒜 (ModuleCat.{0} R)} {b h} (e : a + h = b) (z) : (multiples M h z).1 b = (M.act a b z).hom.range :=
  (Shifted.map_apply _ e _).trans (Submodule.map_top _)

variable {𝔸}

theorem exact_quot {M : GrMod 𝒜 (ModuleCat.{0} R)} {z : Subring.center B} (h : IsExactAt 𝔸 M a) (k : IsExactAt 𝔸 M (a + 𝔸.h))
    (inj : ∀ n : ℕ, Function.Injective (M.act (a + n • 𝔸.h) (a + 𝔸.h + n • 𝔸.h) z)) : IsExactAt 𝔸 (GradedSubmodules.quot (multiples M 𝔸.h z)) (a + 𝔸.h) := by
  let N := multiples M 𝔸.h z
  let x := LinearMap.piMap fun T : Finset (Fin (r + 1)) => (M.act (a + #T • 𝔸.h) (a + 𝔸.h + #T • 𝔸.h) z).hom
  let π := LinearMap.piMap fun T : Finset (Fin (r + 1)) => (N.1 (a + 𝔸.h + #T • 𝔸.h)).mkQ
  have onto : Function.Surjective π := .piMap fun _ => Submodule.mkQ_surjective _
  have into : Function.Injective x := .piMap fun _ => inj _
  have ex v : π v = 0 ↔ ∃ w, x w = v := by
    simp only [funext_iff, Classical.skolem.symm, x, π, LinearMap.coe_piMap, Pi.map_apply]
    refine .trans (forall_congr' fun T => (Submodule.Quotient.mk_eq_zero _).trans ?_) (Classical.skolem (p := fun T w => M.act (a + #T • 𝔸.h) _ z w = v T))
    rw [multiples_apply (add_right_comm a _ _)]; rfl
  have dx v : koszul 𝔸 M _ (x v) = x (koszul 𝔸 M _ v) := funext fun T => by
    simp only [koszul_apply, x, LinearMap.coe_piMap, Pi.map_apply, map_sum, map_zsmul]
    exact sum_congr rfl fun i _ => congrArg _ ((Shifted.central M 𝔸.h z).comm (add_right_comm ..) (add_right_comm ..) ..).symm
  have dπ v : koszul 𝔸 (GradedSubmodules.quot N) (a + 𝔸.h + #· • 𝔸.h) (π v) = π (koszul 𝔸 M _ v) := funext fun T => by
    rw [koszul_apply]; simp only [koszul_apply, π, LinearMap.coe_piMap, Pi.map_apply, map_sum, map_zsmul]; rfl
  refine fun v => ⟨fun c => ?_, by rintro ⟨v, rfl⟩; exact Model.koszul_koszul v⟩
  obtain ⟨v, rfl⟩ := onto v
  obtain ⟨w, e⟩ := (ex _).1 ((dπ v).symm.trans c)
  obtain ⟨w, rfl⟩ := (h w).1 (into (by rw [← dx, e, Model.koszul_koszul, map_zero]))
  obtain ⟨b, f⟩ := (k (v - x w)).1 (by rw [map_sub, dx, e, sub_self])
  exact ⟨π b, by rw [dπ, f, map_sub, (ex _).2 ⟨w, rfl⟩, sub_zero]⟩

theorem exists_sequence {κ : Type} [Countable κ] {g : κ → G} [Uncountable τ] (mem : ∀ u, (t u).1 ∈ 𝒜 0) (unit : Pairwise fun u v => IsUnit (t u - t v)) (j : ℕ) {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)}
    (lat : ∀ a, IsLat K (M.obj a)) (h : ∀ q (n : ℕ), IsExactAt 𝔸 M (g q + n • 𝔸.h)) :
    ∃ u : ℕ → τ, ∀ q (n : ℕ) b, g q + (n + j) • 𝔸.h = b →
      (Rk ⊤ (⨆ i < j, (multiples M 𝔸.h (pencil 𝔸 (t (u i)))).1 b)).toReal = (fwdDiff 𝔸.h)^[j] (fun a => (Rk (⊤ : Submodule Kᵐᵒᵖ (M.obj a)) ⊥).toReal) (g q + n • 𝔸.h) := by
  have := CardinalInterFilter.toCountableInterFilter (cocountable (α := τ)) Cardinal.aleph0_lt_aleph_one
  have many {s : Set τ} (m : s ∈ cocountable) : s.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => Set.not_countable_univ (by simpa [e] using mem_cocountable.1 m)
  induction j generalizing M g with
  | zero => simp
  | succ j ih =>
    have fin {a} (X Y : Submodule Kᵐᵒᵖ (M.obj a)) : Rk X Y ≠ ∞ := ne_top_of_le_ne_top (Rk_ne_top (lat a).fg_top Y) (Rk.mono_left le_top)
    have next q (n : ℕ) : g q + n • 𝔸.h + 𝔸.h = g q + (n + 1) • 𝔸.h := by module
    obtain ⟨c, inj⟩ := many (eventually_countable_forall.2 fun q => eventually_injective Rk (V := fun n : ℕ => M.obj (g q + n • 𝔸.h)) (r := r + 1)
      (f := fun u _ => (M.act _ _ (pencil 𝔸 (t u))).hom) (fun _ => fin _ _) (fun _ _ z => Model.eq_zero_of_null (f := .id) z bot_le)
      (fun u _ n => (Shifted.central M 𝔸.h _).comm (next ..) (next ..) _) fun s e n v z => (h q n).injective rfl (next q n) fun i => by
        obtain ⟨c, k⟩ := exists_pencil_sum 𝔸 unit (Subtype.val_injective.comp (s.equivFinOfCardEq e).symm.injective) i
        simp [← k, M.act_mul _ _ (pencil_mem 𝔸 (mem _)) ((add_comm ..).trans (next q n)), z])
    replace inj q (n : ℕ) {a b} (e : g q + n • 𝔸.h = a) (f : g q + (n + 1) • 𝔸.h = b) : Function.Injective (M.act a b (pencil 𝔸 (t c))) := by subst e f; exact inj q n
    let N := multiples M 𝔸.h (pencil 𝔸 (t c))
    obtain ⟨u, len⟩ := ih (M := GradedSubmodules.quot N) (g := (g · + 𝔸.h))
      (fun a => Saturated.isLat (multiples_apply (M := M) (sub_add_cancel a 𝔸.h) _ ▸ Model.saturated_range _))
      (fun q n => add_right_comm (g q) .. ▸ exact_quot (h q n) (next q n ▸ h q _) fun k => inj q (n + k) (by module) (by module))
    refine ⟨(Nat.casesOn · c u), fun q n b e => ?_⟩
    refine .trans (congrArg _ ?_) ((len q n b (by rw [← e]; module)).trans ?_)
    · have each z : (multiples (GradedSubmodules.quot N) 𝔸.h z).1 b = ((multiples M 𝔸.h z).1 b).map (N.1 b).mkQ := by
        rw [multiples_apply (sub_add_cancel b 𝔸.h) z, multiples_apply (sub_add_cancel b 𝔸.h) z]; exact Submodule.range_mapQ _ _ _ (N.2 ..)
      simp only [each, ← Submodule.map_iSup]
      rw [Nat.iSup_lt_succ', ← Rk.comap_eq (N.1 b).mkQ_surjective, Submodule.comap_map_mkQ]; rfl
    · rw [Function.iterate_succ_apply, fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
      refine sum_congr rfl fun k _ => congrArg _ ?_
      rw [show g q + 𝔸.h + n • 𝔸.h + k • 𝔸.h = g q + n • 𝔸.h + k • 𝔸.h + 𝔸.h by module, fwdDiff, eq_sub_iff_add_eq,
        ← Rk.map_eq (inj q (n + k) (a := g q + n • 𝔸.h + k • 𝔸.h) (b := g q + n • 𝔸.h + k • 𝔸.h + 𝔸.h) (by module) (by module)), Rk.top_bot_quotient,
        multiples_apply rfl, Submodule.map_top, Submodule.map_bot, ← ENNReal.toReal_add (fin _ _) (fin _ _), Rk.add_of_le le_top bot_le]

end FormsAsCovers.Summit.Products.First
