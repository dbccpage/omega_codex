import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.Model

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal
open Function Set Filter
open scoped Topology
open Rees

variable [Datum] {P Q : Type} [Leaf P] [Leaf Q] {𝕜 : Coef} {Y : Set P}

theorem IsFn.exists_mapsTo {φ : P → Q} (h : IsFn 𝕜 φ) (R) : ∃ R', MapsTo φ (region P R) (region Q R') := by
  have k := (isFn_iff.1 h).1
  have d := domain_region (P := P) 𝕜 R
  have ev (C : ℝ≥0) := (tendsto_pow_atTop_atTop_of_one_lt one_lt_ell).eventually_ge_atTop C
  choose B b using fun i => d.exists_le (k i).nefOn
  let W := {a | ‖a‖ = 1 ∧ affine a ∈ walls (P := Q)}
  have K : IsCompact (closure W) := (isCompact_sphere 0 1).closure_of_subset fun _ h => mem_sphere_zero_iff_norm.2 h.1
  have H := K.mem_prod_nhdsSet_of_forall (l := (atTop : Filter ℕ)) (s := {x | ∀ z ∈ region P R, ‖(affine x.2 (coord (φ z)))⁻¹‖₊ ≤ ℓ ^ x.1}) fun a m => by
    have fn : IsFn 𝕜 fun z => affine a (coord (φ z)) := (isFn_algebraMap _).add (.sum fun i _ => (k i).smul _)
    obtain ⟨c, p, l⟩ := d.exists_pos fn.nefOn fun z _ => (inv_pos.2 (height_pos (φ z))).trans_le <|
      le_on_closure (g := fun a => ‖affine a (coord (φ z))‖₊) (fun a m => inv_le_of_inv_le₀ (nnnorm_pos.2 (wall_ne_zero m.2 _))
        ((nnnorm_inv _).ge.trans (le_height (.inr ⟨_, m.2, rfl⟩) _))) continuousOn_const (by unfold affine; fun_prop) m
    have t : Continuous fun x : ℚ_[ℓ] × (Var Q → ℚ_[ℓ]) => ‖x.1 - a.1‖₊ + ∑ i, ‖x.2 i - a.2 i‖₊ * B i := by fun_prop
    refine ((ev c⁻¹).prod_mk ((t.tendsto' a 0 (by simp)).eventually_lt_const p)).mono fun x ⟨big, near⟩ z m => ?_
    have s : ‖affine x.2 (coord (φ z)) - affine a (coord (φ z))‖₊ < c := near.trans_le' <| by
      simp only [affine, add_sub_add_comm, ← Finset.sum_sub_distrib, ← sub_smul, ← map_sub]
      grw [nnnorm_add_le, nnnorm_sum_le, nnnorm_algebraMap']; simp only [nnnorm_smul]; gcongr with i; exact b i z m
    have e := IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm (s.trans_le (l z m)).ne
    rw [sub_add_cancel] at e
    rw [nnnorm_inv, e]; exact (inv_anti₀ p (le_sup_of_le_right (l z m))).trans big
  refine ((eventually_all.2 fun i => ev (B i)).and (Eventually.curry H)).exists.imp fun n ⟨l, H⟩ z m => ⟨fun i => (b i z m).trans (l i), fun w k => ?_⟩
  obtain ⟨a, o, e⟩ := Leaf.isWall w k
  obtain rfl : w = affine a := funext e
  exact H.self_of_nhdsSet a (subset_closure ⟨o, k⟩) z m

theorem Domain.inter_preimage (d : Domain 𝕜 Y) {Z : Set Q} (e : Domain 𝕜 Z) {φ : P → Q} (h : IsFn 𝕜 φ) : Domain 𝕜 (Y ∩ φ ⁻¹' Z) := by
  classical
  obtain ⟨⟨R, s, k, rfl⟩, A, M⟩ := And.intro d e.exists_isModel
  obtain ⟨t, e⟩ := M.fg
  have l := Algebra.adjoin_le_iff.1 (e.trans_le M.le)
  have E z : z ∈ Z ↔ ∀ g ∈ t, ‖g z‖₊ ≤ 1 := ⟨fun m g n => (l n).2 z m, fun b => by
    have l : A ≤ Integral 𝕜 {z} := e ▸ Algebra.adjoin_le fun g m => ⟨(l m).1, forall_eq.2 (b g m)⟩
    obtain ⟨y, m, e : ∀ a : A, a.1 z = _⟩ := M.point ((Pi.evalAlgHom _ _ z).comp A.val) fun a => (l a.2).2 z rfl
    convert m; refine coord_injective (funext fun i => ?_)
    obtain ⟨u, a, p, c⟩ := M.exists_mul_mem (isFn_coord i)
    exact mul_left_cancel₀ (p y m) ((congrArg (· * _) (e ⟨u, a⟩)).symm.trans (e ⟨_, c⟩))⟩
  exact ⟨R, s ∪ t.image (· ∘ φ), Finset.forall_mem_union.2 ⟨k, Finset.forall_mem_image.2 fun g m => (l m).1.comp h⟩, Set.ext fun z => by
    simp only [Finset.forall_mem_union, Finset.forall_mem_image]; exact (and_congr_right' (E _)).trans and_assoc⟩

end SteinbergRankThree.Half
