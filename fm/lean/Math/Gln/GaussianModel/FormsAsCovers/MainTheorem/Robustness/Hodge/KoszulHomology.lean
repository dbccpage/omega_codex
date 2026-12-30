import Gln.GaussianModel.FormsAsCovers.Sheaf.Irregularity.KoszulLength
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Algebra

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Hodge
open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Pairing Finset Function Grand
open FormsAsCovers.Sheaf (kos kos_apply KoszulIndex)
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  (𝔸 : Axes 𝒜 r) {R : Type} [Ring R] (M : GrMod 𝒜 (ModuleCat.{0} R)) {a a' b b' c : G} {p q o : ℤ} {s t : B}

abbrev Idx (r : ℕ) (p : ℤ) := {T : KoszulIndex r // (#T : ℤ) = p}

abbrev part (p : ℤ) (a : G) : (KoszulIndex r → M.obj a) →ₗ[R] Idx r p → M.obj a := LinearMap.funLeft _ _ Subtype.val

def delta (p q : ℤ) (a b : G) : (Idx r p → M.obj a) →ₗ[R] Idx r q → M.obj b := Summit.Model.block M (fun _ => a) (fun _ => b) fun U T => (Koszul.coef 𝔸.cen U.1 T.1).1

variable (r) in
abbrev times (p : ℤ) (a b : G) (s : B) := (M.act a b s).hom.compLeft (Idx r p)

def bounds (p : ℤ) (b : G) := (delta 𝔸 M (p - 1) p (b - 𝔸.h) b).range

def cycles (p : ℤ) (b : G) := (delta 𝔸 M p (p + 1) b (b + 𝔸.h)).ker

def homol [BigLength R] (p : ℤ) (b : G) : ℝ≥0∞ := ParametrisedFamilies.gauge R (cycles 𝔸 M p b) (bounds 𝔸 M p b)

variable {𝔸 M}

theorem bounds_eq (i : o + 1 = p) (e : a + 𝔸.h = b) : bounds 𝔸 M p b = (delta 𝔸 M o p a b).range := by
  obtain rfl := eq_sub_of_add_eq i; obtain rfl := eq_sub_of_add_eq e; rfl

theorem cycles_eq (i : p + 1 = q) (e : b + 𝔸.h = c) : cycles 𝔸 M p b = (delta 𝔸 M p q b c).ker := by subst i e; rfl

theorem part_surjective (p a) : Surjective (part (r := r) M p a) := LinearMap.funLeft_surjective_of_injective _ _ _ Subtype.val_injective

theorem act_act {g} (m : s ∈ 𝒜 g) (e : a + g = b) (v) : M.act b c t (M.act a b s v) = M.act a c (t * s) v :=
  congr($(M.act_comp (show s ∈ 𝒜 (b - a) by simpa [← e]) c t) v)

theorem delta_apply (v U) : delta 𝔸 M p q a b v U = ∑ T : Idx r p, M.act a b (Koszul.coef 𝔸.cen U.1 T.1).1 (v T) := Summit.Model.block_apply ..

theorem coef_mem (U T) : (Koszul.coef 𝔸.cen U T).1 ∈ 𝒜 𝔸.h := by
  rw [Koszul.coef, AddSubmonoidClass.coe_finsetSum]
  exact sum_mem fun i _ => by split; exacts [zsmul_mem (𝔸.mem i) _, zero_mem _]

theorem of_kos (e : a + 𝔸.h = b) (v T) : Tot.of M b (kos 𝔸 M a b v T) = Koszul.d 𝔸.cen (Tot.of M a <| v ·) T := by
  rw [kos_apply, map_sum]
  exact sum_congr rfl fun i _ => by rw [map_zsmul, Tot.of_act M (by simpa [← e] using 𝔸.mem i)]; rfl

theorem delta_part (i : p + 1 = q) (e : a + 𝔸.h = b) (v) : delta 𝔸 M p q a b (part M p a v) = part M q b (kos 𝔸 M a b v) := funext fun U => Tot.of_injective M b <| by
  rw [LinearMap.funLeft_apply, of_kos e, Koszul.d_eq_sum, delta_apply, map_sum]
  refine Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun T n => ?_) fun T => Tot.of_act M (by simpa [← e] using coef_mem ..) _
  rw [Koszul.coef_eq_zero _ fun k => n ⟨⟨T, by have := U.2; omega⟩, rfl⟩, zero_smul]

theorem delta_delta (i : o + 1 = p) (j : p + 1 = q) (e : a + 𝔸.h = b) (f : b + 𝔸.h = c) (v) : delta 𝔸 M p q b c (delta 𝔸 M o p a b v) = 0 := by
  obtain ⟨v, rfl⟩ := part_surjective _ _ v
  rw [delta_part i e, delta_part j f]
  exact funext fun U => Tot.of_injective M c (by simp [of_kos f, of_kos e])

theorem times_delta (e : a + 𝔸.h = b) (f : a' + 𝔸.h = b') (v) : times r M q b b' s (delta 𝔸 M p q a b v) = delta 𝔸 M p q a' b' (times r M p a a' s v) := funext fun U => by
  simp only [LinearMap.compLeft_apply, comp_apply, delta_apply, map_sum]
  refine sum_congr rfl fun T _ => (act_act (coef_mem ..) e _).trans ?_
  rw [Subring.mem_center_iff.1 (Subtype.prop _)]
  exact congr($(M.act_comp' (show (Koszul.coef 𝔸.cen U.1 T.1).1 ∈ 𝒜 (b' - a') by simpa [← f] using coef_mem ..) a s) (v T)).symm

theorem times_mem {v} (m : v ∈ bounds 𝔸 M p a) : times r M p a b s v ∈ bounds 𝔸 M p b :=
  let ⟨_, e⟩ := m; ⟨_, e ▸ (times_delta (sub_add_cancel ..) (sub_add_cancel ..) _).symm⟩

theorem times_mem_of_span {v} (z : v ∈ cycles 𝔸 M p a) (m : s ∈ Ideal.span (.range 𝔸.x)) : times r M p a b s v ∈ bounds 𝔸 M p b := by
  have this (i) : times r M p a (a + 𝔸.h) (𝔸.x i) v ∈ bounds 𝔸 M p _ := by
    obtain ⟨v, rfl⟩ := part_surjective _ _ v
    rw [cycles, LinearMap.mem_ker, delta_part rfl rfl] at z
    rw [bounds_eq (sub_add_cancel ..) rfl]
    refine ⟨_, (delta_part (sub_add_cancel ..) rfl (Koszul.contract i v)).trans (funext fun U => Tot.of_injective M _ ?_)⟩
    refine (of_kos rfl ..).trans (.trans ?_ ((Koszul.d_contract 𝔸.cen i (Tot.of M a <| v ·) U).trans (Tot.of_act M (by simpa using 𝔸.mem i) _).symm))
    have k : Koszul.contract i (Koszul.d 𝔸.cen (Tot.of M a <| v ·)) U = 0 := ite_eq_left_iff.2 fun n => by
      rw [← of_kos rfl, show kos 𝔸 M a _ v _ = 0 from congrFun z ⟨insert i U, by simp [n, U.2]⟩]; simp
    rw [k, add_zero]
    exact congrArg (Koszul.d 𝔸.cen · U.1) (funext fun T => by unfold Koszul.contract; split <;> simp)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  convert Submodule.sum_mem _ fun i (_ : i ∈ univ) => times_mem (b := b) (s := c i) (this i)
  ext; simp [act_act (𝔸.mem _) rfl]

theorem homol_twist [BigLength R] (g : G) : homol 𝔸 (M.twist g) p b = homol 𝔸 M p (b + g) := by
  rw [eq_comm, homol, cycles_eq rfl (add_right_comm ..), bounds_eq (a := b - 𝔸.h + g) (sub_add_cancel ..) (by abel)]; rfl

end FormsAsCovers.Summit.Robustness.Hodge
