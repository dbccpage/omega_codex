import Gln.GaussianModel.RankTwo.FatPointMass.HullUnderReduction
import Gln.GaussianModel.RankTwo.FatPointMass.HammingVanishing
import Gln.GaussianModel.RankTwo.Points.Values.SystemLattices

noncomputable section
namespace RankTwoForms.Mass
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset ValuedField Points

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {C ρ : ℕ} {δ θ Λ M : ℝ} {α τ : Type} (P : Layout S.sites α) (m : α → Member) {t : Finset α}

theorem Layout.kernel_eq {L : Lin} [Sited L] (Y : Member → L.Sub Unit) : kernel (fun a : t => P.p a) (m ·) Y = P.ker t fun a => Y (m a) :=
  sup_attach t fun a => perm (P.p a) (Y (m a))

theorem Layout.disjoint_on (t : Finset α) : Pairwise fun a b : t => Disjoint (P.p a '' S.sites) (P.p b '' S.sites) :=
  P.disjoint.comp_of_injective Subtype.val_injective

namespace Cluster
variable (c : Cluster S C ρ δ)

theorem values_ker (t) : c.Q.Values c.w (fnOver S c.f (P.ker t fun a => S.member (m a))) (c.ker P m t) := by
  unfold ker Layout.ker
  induction t using Finset.cons_induction with
  | empty => simpa [fnOver] using c.Q.values_bot c.w
  | cons a t _ ih => simpa [fnOver, Sample.Values] using ((c.Q.values_member c.w (m a)).copy (P.p a)).sup ih

theorem hull_top (t) (l : 0 ≤ Λ) : c.w.hull Λ ⊤ (c.ker P m t) = (1 / 2) ^ #t * (S.prod (t.val.map m)).hull S.const Λ := by
  have e := rawHull_fnOver S c.f S.const.top (P.ker t fun a => S.member (m a)) l
  rw [hull_eq_rawHull (c.generic.share_eq (c.values_ker P m t)), ← P.sys_ker, Sys.hull_sys, ← e, excess_of_ge₂ le_top, P.rk_ker (fun _ => S.on_member _) (by simp)]
  simp [fnOver, field]

def dev (θ : ℝ) (m : Member) (y z : c.Q.P) : ℝ := dist (redMod θ (c.Q.value z m)) (redMod θ (c.Q.value y m))

theorem small_ker (p : 0 < θ) (t y z) : Small θ (∑ a ∈ t, 2 * c.dev θ (m a) y z) (c.ker P m t y) (c.ker P m t z) := by
  refine small_finsetSup P.disjoint (fun _ => On.image (c.Q.on_value ..) _) (fun _ => On.image (c.Q.on_value ..) _) p (fun a => ?_) t
  have := excess_le_dist₂ (redMod θ (c.Q.value y (m a))) (redMod θ (c.Q.value z (m a)))
  rw [dist_comm] at this
  simp [Small, dev, c.Q.rk_value]; linarith

theorem drop (p : 0 < θ) (l : 0 ≤ Λ) (M0 : 0 ≤ M) (t) (I : c.Q.P → _) : letI B := fun z => redMod θ (c.ker P m t z)
    (c.w fun y => c.w.hull Λ (I y) B) + (c.w fun y => (c.v y).hull M ⊤ B) ≤
      (1 / 2) ^ #t * (S.prod (t.val.map m)).hull S.const (Λ + M) + M * c.w fun y => (c.v y).share B (I y) := by
  rw [← c.hull_top P m t (by positivity), ← sub_le_iff_le_add]
  refine (c.w.le_hull fun J => ?_).trans (c.w.hull_spec_le (redMod θ).toSpec ..)
  have e := c.share _ (fun a : t => m a) J (P.disjoint_on t) p
  simp only [P.kernel_eq] at e
  set B := fun z => redMod θ (c.ker P m t z)
  have this (y) : c.w.hull Λ (I y) B + (c.v y).hull M ⊤ B ≤ exc ⊤ J + Λ * c.w.share B J + M * ((c.v y).share B (I y) + (c.v y).share B J) := by
    grw [c.w.hull_le _ _ _ J, (c.v y).hull_le _ _ _ (I y ⊔ J), Weight.share_sup_le, excess_of_ge₂ le_top, excess_of_ge₂ le_top, exc]; linarith
  have b (I : c.Q.P → _) : Bdd fun y => (c.v y).share B (I y) := by unfold Weight.share; fun_prop
  have := c.w.mono this (.add (by fun_prop) (.of_mem fun _ => hull_mem _ M0 ..)) ((Bdd.const _).add ((Bdd.const _).mul ((b _).add (b _))))
  simp only [Weight.map_add, Weight.const_mul, Weight.const, Weight.IsMean.mass_eq, e] at this
  rw [Lax.map_top]; linarith

theorem hull_union [DecidableEq α] (p : 0 < θ) (M0 : 0 ≤ M) {u} (d : Disjoint t u) :
    (c.w fun y => (c.v y).hull M ⊤ fun z => redMod θ (c.ker P m (t ∪ u) z)) ≤ (c.w fun y => (c.v y).hull M ⊤ fun z => redMod θ (c.ker P m t z)) * (1 / 2) ^ #u +
      M * ((∑ a ∈ u, 2 * c.w fun y => c.v y (c.dev θ (m a) y)) * (1 / 2) ^ #(t ∪ u)) := by
  have this (y) := hull_sup_le_small (c.v y) (P.countable S.countable t) (P.countable S.countable u) (P.disjoint_support d) (c.on_ker P m t) (c.on_ker P m u)
    (c.on_ker P m u y) p M0 (sub_pos.1 (by rw [c.rk_ker]; positivity)) (c.small_ker P m p u y) (by unfold dev; fun_prop) (r := (1 / 2) ^ #(t ∪ u))
    fun z => by rw [← P.ker_union, c.rk_ker]
  simp only [c.rk_ker, ← P.ker_union] at this
  simpa only [Weight.map_add, Weight.const_mul, Weight.mul_const, Weight.map_sum] using c.w.mono this (.of_mem fun _ => hull_mem _ M0 ..)
    (((Bdd.of_mem fun _ => hull_mem _ M0 ..).mul (.const _)).add (by unfold dev; fun_prop))

def _root_.RankTwoForms.Mass.ballIdeal {L : Lin} {n : ℕ} (r : ℕ) (Z : Option (Fin n) → L.Sub Unit) : L.Sub Unit := atLeast univ (fun i => Z (some i)) r ⊔ Z none

theorem small_ball {n r : ℕ} {u : Option (Fin n) → Finset α} (d : Pairwise fun i j => Disjoint (u i) (u j)) (l : ∀ i, u i ⊆ t) (p : 0 < θ) (r0 : 0 < r) (y z) :
    Small θ ((∑ i, ∑ a ∈ u (some i), 2 * c.dev (θ / r) (m a) y z) / r + ∑ a ∈ u none, 2 * c.dev θ (m a) y z)
      (ballIdeal r fun i => c.ker P m (u i) y) (c.ker P m t z) := by
  classical
  have dj {i j} (n : i ≠ j) := P.disjoint_support (d n)
  have h := small_atLeast (fun i j n => dj (Option.some_injective _ |>.ne n)) (fun _ => c.on_ker P m _ y) (fun _ => c.on_ker P m _ z)
    (d := θ / r) (by positivity) (fun _ => c.small_ker P m (by positivity) _ y z) univ r0
  rw [mul_div_cancel₀ _ (by positivity)] at h
  have off (x) (i) (_ : i ∈ univ) : On (P.support (u none))ᶜ (c.ker P m (u (some i)) x) := On.compl (c.on_ker ..) (dj (by simp))
  have all (x i) : On (P.support (t \ univ.biUnion u))ᶜ (c.ker P m (u i) x) :=
    On.compl (c.on_ker ..) (P.disjoint_support (sdiff_disjoint.mono_right (subset_biUnion_of_mem u (mem_univ i))))
  have e : c.ker P m t z = (univ.sup fun i => c.ker P m (u (some i)) z) ⊔ c.ker P m (u none) z ⊔ c.ker P m (t \ univ.biUnion u) z := by
    simp only [ker, Layout.ker, ← sup_biUnion, ← sup_union]
    congr 1; ext a
    have := fun i => @l i a
    simp only [mem_union, mem_biUnion, mem_sdiff, mem_univ, true_and, Option.exists, Option.forall] at this ⊢; clear * - this; grind
  have k := h.sup (c.small_ker P m p (u none) y z) p (Class.atLeast _ (off y)) (Class.finsetSup _ (off z))
    (by rw [compl_compl]; exact c.on_ker ..) (by rw [compl_compl]; exact c.on_ker ..)
  rw [e]
  exact k.extend p (Class.sup _ (Class.atLeast _ fun i _ => all y (some i)) (all y none)) (Class.sup _ (Class.finsetSup _ fun i _ => all z (some i)) (all z none))
    (by rw [compl_compl]; exact c.on_ker ..)

end Cluster

namespace Clusters
variable (h : Clusters S C ρ δ)

def dev (θ : ℝ) (m : Member) : ℝ := h.ν fun c => c.w fun y => c.v y (c.dev θ m y)

theorem bounded_cluster_deviation (θ m) : Bdd fun c : Cluster S C ρ δ => c.w fun y => c.v y (c.dev θ m y) :=
  .of_mem fun c => c.w.mem_Icc fun y => (c.v y).mem_Icc (b := 1) fun z => ⟨dist_nonneg, (dist_eq_rk ..).trans_le ((sub_le_self _ (rk_nonneg _)).trans (rk_le_one _))⟩

theorem bdd_hull (l : 0 ≤ M) (v : ∀ c : Cluster S C ρ δ, c.Q.P → Weight c.Q.P) (I B : ∀ c : Cluster S C ρ δ, c.Q.P → (c.K.Red θ).Sub Unit) :
    Bdd fun c : Cluster S C ρ δ => c.w fun y => (v c y).hull M (I c y) (B c) := .of_mem fun c => c.w.mem_Icc fun _ => hull_mem _ l ..

variable [Fintype α]

theorem le_hull [DecidableEq α] {u} {D : ℝ} (d : Disjoint t u) (p : 0 < θ) (l : 1 ≤ Λ) (M0 : 0 < M) (θD : θ ≤ D) (deg : ∑ a ∈ t ∪ u, (m a).scale 0 ≤ D)
    (few : C * ρ * D * M ≤ δ ^ C * θ * Λ) :
    (1 / 2) ^ #t * M * ((S.prod ((t ∪ u).val.map m)).hull S.const Λ / Λ - 4 * (C * Real.log ρ / (ρ * θ)) * Member.weight ((t ∪ u).val.map m) - δ -
      ∑ a ∈ u, 2 * h.dev θ (m a)) ≤ h.ν fun c => c.w fun y => (c.v y).hull M ⊤ fun z => redMod θ (c.ker P m t z) := by
  have := h.isMean
  have l0 : 0 ≤ Λ := by positivity
  have a := h.hull_le P m (t := t ∪ u) (u := Empty.elim) (by simp [Pairwise]) (by simp) {∅} l p
  have b (c : Cluster S C ρ δ) := c.bezout _ (fun a : ↥(t ∪ u) => m a) ⊤ (P.disjoint_on _) p θD ((sum_coe_sort _ fun a => (m a).scale 0).trans_le deg) M0 few
  simp only [P.kernel_eq, Fintype.card_coe] at b
  have b := h.ν.mono b (.div_const (.of_mem fun _ => hull_mem _ l0 ..) _) (((bdd_hull M0.le ..).div_const _).add (.const _))
  have e := h.ν.mono (fun c => c.hull_union P m p M0.le d) (bdd_hull M0.le ..)
    (((bdd_hull M0.le ..).mul (.const _)).add ((Bdd.const _).mul ((Bdd.sum _ fun _ => (Bdd.const _).mul (bounded_cluster_deviation ..)).mul (.const _))))
  simp only [ideal, sup_singleton, inf_empty, Cluster.hull_top _ _ _ _ l0, Lax.map_top, Weight.const, Weight.IsMean.mass_eq, one_mul, Weight.map_add,
    Weight.const_mul, Weight.mul_const, Weight.div_const, Weight.map_sum] at a b e
  grw [← sub_le_iff_le_add.2 a, e, card_union_of_disjoint d, pow_add] at b
  have := mul_le_mul_of_nonneg_right (sub_nonneg.2 b) (show 0 ≤ M / (1 / 2) ^ #u by positivity)
  rw [zero_mul] at this
  refine sub_nonneg.1 (this.trans_eq ?_)
  unfold dev; field_simp; ring

theorem drop {n r : ℕ} {u : Option (Fin n) → Finset α} (d : Pairwise fun i j => Disjoint (u i) (u j)) (sub : ∀ i, u i ⊆ t) (p : 0 < θ) (r0 : 0 < r)
    (l : 1 ≤ Λ) (M0 : 0 ≤ M) :
    (h.ν fun c => c.w fun y => c.w.hull Λ (ballIdeal r fun i => c.ker P m (u i) y) (c.ker P m t)) +
      (h.ν fun c => c.w fun y => (c.v y).hull M ⊤ fun z => redMod θ (c.ker P m t z)) ≤
      (1 / 2) ^ #t * ((S.prod (t.val.map m)).hull S.const (Λ + M) + Λ * (4 * (C * Real.log ρ / (ρ * θ)) * Member.weight (t.val.map m)) +
        M * ((∑ i, ∑ a ∈ u (some i), 2 * h.dev (θ / r) (m a)) / r + ∑ a ∈ u none, 2 * h.dev θ (m a))) := by
  have := h.isMean
  have l0 : 0 ≤ Λ := by positivity
  have a := h.hull_le P m d sub (insert {none} ((univ.map .some).powersetCard r)) l p
  have e {L : Lin} (Z : Option (Fin n) → L.Sub Unit) : ideal (insert {none} ((univ.map .some).powersetCard r)) Z = ballIdeal r Z := by
    rw [ideal, sup_insert, ← atLeast, atLeast_map, inf_singleton, sup_comm]; rfl
  have s (c : Cluster S C ρ δ) := c.w.mono (fun y => (c.v y).mono (c.small_ball P m d sub p r0 y) (by fun_prop) (by unfold Cluster.dev; fun_prop))
    (by fun_prop) (by unfold Cluster.dev; fun_prop)
  simp only [Cluster.rk_ker, Weight.map_add, Weight.const_mul, Weight.mul_const, Weight.div_const, Weight.map_sum] at s
  have bd (θ) (t : Finset α) := Bdd.sum t fun a => (Bdd.const 2).mul (bounded_cluster_deviation (S := S) (C := C) (ρ := ρ) (δ := δ) θ (m a))
  have b := h.ν.mono (fun c => (c.drop P m p l0 M0 t _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (s c) M0))) ((bdd_hull l0 ..).add (bdd_hull M0 ..))
    ((Bdd.const _).add ((Bdd.const _).mul ((((Bdd.sum _ fun _ => bd ..).div_const _).add (bd ..)).mul (.const _))))
  simp only [e, Weight.const, Weight.IsMean.mass_eq, one_mul, Weight.map_add, Weight.const_mul, Weight.mul_const, Weight.div_const, Weight.map_sum] at a b
  unfold dev; linarith

end Clusters
end RankTwoForms.Mass
