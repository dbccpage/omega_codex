import Gln.GaussianModel.SteinbergForms.Definite.ClassCount.WallRemoval
import Gln.GaussianModel.SteinbergForms.Unitary.Forms

noncomputable section
namespace SteinbergForms.Definite.Count
open Minors SteinbergForms.Unitary Finset TensorProduct Module Function

variable {m q n : ℕ} {J N : Type} [AddCommGroup N] [Module ℝ N] {e : J → Fin (m + 1) → End ℝ N} {x : N ⊗[ℝ] Forms m J} {S : Set (J × Fin (m + 1))}
  (P : Submodule ℝ N)

theorem eq_zero_of_slices [Finite J] (h : ∀ μ, slice μ x = 0) : x = 0 := by
  suffices ∑ i, slice ((finBasis ℝ _).coord i) x ⊗ₜ finBasis ℝ _ i = x by simpa [h] using this.symm
  clear h
  induction x using TensorProduct.inductionOn <;> simp [smul_tmul, -tmul_smul, ← tmul_sum, add_tmul, sum_add_distrib, *]

def divisible (S : Set (J × Fin (m + 1))) : Submodule ℝ (N ⊗[ℝ] Forms m J) := (P.subtype.rTensor _).range ⊓ ⨅ s ∉ S, (wedge (coord s)).ker

theorem mem_divisible : x ∈ divisible P S ↔ (∃ y, P.subtype.rTensor _ y = x) ∧ ∀ s ∉ S, wedge (coord s) x = 0 := by
  simp only [divisible, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.mem_range]

variable [DecidableEq J]

theorem isKoszul : IsKoszul (divisible (m := m) (J := J) P) (wedge <| coord ·) where
  mono _ _ s := inf_le_inf_left _ (biInf_mono fun _ => mt (@s _))
  into {s S x} := by
    simp only [mem_divisible]
    refine fun ⟨⟨y, e⟩, h⟩ => ⟨⟨wedge (coord s) y, by rw [rTensor_wedge, e]⟩, fun t o => ?_⟩
    obtain rfl | k := eq_or_ne t s
    · linear_combination (norm := module) (2⁻¹ : ℝ) • wedge_wedge (coord t) (coord t) x
    · rw [wedge_wedge, h t (·.elim k o), map_zero, neg_zero]
  ker {s S x} o := by
    simp only [mem_divisible]
    exact fun h => ⟨fun z => ⟨h.1, fun t o => (eq_or_ne t s).elim (· ▸ z) fun k => h.2 t (·.elim k o)⟩, (·.2 s o)⟩
  onto {s S v} sub o x h := by
    obtain ⟨⟨y, e⟩, h⟩ := (mem_divisible P).1 h
    obtain ⟨φ, val⟩ : ∃ φ : Dual ℝ _, ∀ t ∉ S, φ (coord t) = if t = s then 1 else 0 :=
      ⟨evalAt (.corner (update v s.1 s.2)) - evalAt (.corner v), fun (j, k) o => by
        have : k ≠ v j := fun e => o (sub (by simp [hull, e]))
        obtain rfl | z := eq_or_ne j s.1 <;> simp [Pos.corner, Prod.ext_iff, apply_ite (Rat.cast (K := ℝ)), *]⟩
    have k (t o) := sub_eq_zero.1 ((con_wedge (coord t) φ x).symm.trans (by rw [h t o, map_zero]))
    refine ⟨con φ x, (mem_divisible P).2 ⟨⟨con φ y, by rw [rTensor_con, e]⟩, fun t o => ?_⟩, by simp [← k s o, val s o]⟩
    obtain ⟨a, b⟩ := not_or.1 o
    rw [← k t b, val t b, ite_eq_right a, zero_smul]

variable (v : J → Fin (m + 1)) (j : J)

theorem isClifford : IsClifford (fun k => wedge (N := N) (coord (j, k))) fun k => con (evalAt (.corner (update v j k))) where
  cc _ _ := LinearMap.ext fun _ => add_eq_zero_iff_eq_neg.2 (wedge_wedge ..)
  dd _ _ := LinearMap.ext fun _ => add_eq_zero_iff_eq_neg.2 (con_con ..)
  dc k l := LinearMap.ext fun _ => by
    have : evalAt (.corner (update v j k)) (coord (j, l)) = if k = l then 1 else 0 := by by_cases e : l = k <;> simp [Pos.corner, e, eq_comm (a := k)]
    split <;> simp_all [con_wedge, -evalAt_apply]

theorem mem_walls_iff {S} : x ∈ walls q (fun k => (e j k).rTensor _) (fun k => wedge (coord (j, k))) (fun k => con (evalAt (.corner (update v j k)))) S ↔
    ∀ k ∉ S, x ∈ wall q (j, k) e := by
  have t (k) : tangent q (j, k) = evalAt (.corner (update v j k)) -
      (q + 1 : ℝ)⁻¹ • ((q : ℝ) • evalAt (.corner (update v j (k - 1))) + evalAt (.corner (update v j (k + 1)))) :=
    affine_ext (by simp; field_simp; ring) fun s => by
      by_cases h : s.1 = j <;> simp [tangent_coord, h, Pos.corner, foot, -Simplex.vertex_val] <;> field_simp; ring
  simp only [mem_walls, mem_wall, normal, t, map_sub con, map_smul con, map_add con, End.mul_apply]

variable [Fintype J]

theorem finrank_divisible [FiniteDimensional ℝ N] : finrank ℝ (divisible P (hull [v])) ≤ 2 * finrank ℝ P := by
  let A : Finset (J × Fin (m + 1)) := {s | v s.1 ≠ s.2}
  have : FiniteDimensional ℝ (affine J (Fin (m + 1))) := .span_of_finite _ (Set.finite_range _)
  have dim : finrank ℝ (affine J (Fin (m + 1))) ≤ #A + 1 := by
    refine (finrank_le_of_span_eq_top (v := fun s : Option A => s.elim (affineOne _ _) (coord ·.1)) ?_).trans (by simp)
    generalize e : Submodule.span ℝ (_ : Set (affine J (Fin (m + 1)))) = W
    have one : affineOne _ _ ∈ W := e ▸ Submodule.subset_span ⟨none, rfl⟩
    have off (s) (k : v s.1 ≠ s.2) : coord s ∈ W := e ▸ Submodule.subset_span ⟨some ⟨s, by simpa [A]⟩, rfl⟩
    rw [← W.ker_mkQ, LinearMap.ker_eq_top]
    refine affine_ext (by simpa) fun (j, k) => (Submodule.Quotient.mk_eq_zero _).2 ?_
    obtain z | rfl := ne_or_eq (v j) k
    · exact off _ z
    rw [← sum_coord j, ← add_sum_erase _ _ (mem_univ (v j))] at one
    exact (W.add_mem_iff_left (sum_mem fun k z => off _ (ne_of_mem_erase z).symm)).1 one
  refine Nat.le_of_mul_le_mul_left (((isKoszul P).finrank_le .rfl A (by simp [A, hull])).trans <|
    (Submodule.finrank_mono inf_le_left).trans <| (LinearMap.finrank_range_le _).trans ?_) (by positivity)
  grw [finrank_tensorProduct, finrank_eq_card_basis (finBasis ℝ (affine J (Fin (m + 1)))).ExteriorAlgebra, Fintype.card_finset, Fintype.card_fin,
    Nat.pow_le_pow_right two_pos dim]
  exact le_of_eq (by ring)

theorem mem_wall_iff [NeZero m] {s : J × _} (h : (e s.1 s.2).rTensor _ x = 0) : x ∈ wall q s e ↔ wedge (coord s) x = 0 := by
  have one : tangent q s (coord s) = 1 := by simp [tangent_coord, foot, eq_sub_iff_add_eq, NeZero.ne m]
  simp only [mem_wall, h, zero_add]
  refine ⟨fun z => ?_, fun z => ?_⟩
  · have := wedge_wedge (coord s) (coord s) (con (tangent q s) x)
    simp only [z] at this
    linear_combination (norm := module) (2⁻¹ : ℝ) • this
  simpa only [map_zero, con_wedge, one, one_smul, sub_eq_zero, eq_comm (a := x)] using congrArg (con (tangent q s)) z

theorem divisible_iff [NeZero m] (harm : ∀ x ∈ P, ∀ j k, e j k x = 0) (y S) :
    P.subtype.rTensor _ y ∈ divisible P S ↔ P.subtype.rTensor _ y ∈ balanced q e S := by
  rw [mem_divisible, mem_balanced, and_iff_right ⟨y, rfl⟩]
  refine forall₂_congr fun s _ => (mem_wall_iff ?_).symm
  rw [← LinearMap.rTensor_comp_apply, show e s.1 s.2 ∘ₗ P.subtype = 0 from LinearMap.ext fun x => harm _ x.2 .., LinearMap.rTensor_zero, LinearMap.zero_apply]

variable (h : ∀ j, IsHecke q (e j)) (comm : ∀ {i j} k l, i ≠ j → Commute (e i k) (e j l))
include h comm

theorem exactAt_balanced {H : End ℝ N} (central : ∀ k, Commute (e j k) H) (harm : ∀ x, (∀ k, e j k x = 0) → H x = x) :
    ExactAt (fun S : Set (J → _) => balanced q e {s | ∃ v ∈ S, v s.1 = s.2} ⊓ (H.rTensor _).ker) n := by
  obtain ⟨U, mem⟩ : ∃ U : Set ({i // i ≠ j} → Fin (m + 1)) → Submodule ℝ (N ⊗[ℝ] Forms m J),
      ∀ σ x, x ∈ U σ ↔ H.rTensor _ x = 0 ∧ ∀ i k, (∀ a ∈ σ, a i ≠ k) → x ∈ wall q (i.1, k) e :=
    ⟨fun σ => (H.rTensor _).ker ⊓ ⨅ (i) (k) (_ : ∀ a ∈ σ, a i ≠ k), wall q (i.1, k) e, fun _ _ => by
      simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]⟩
  refine (ExactAt.prod (f := fun v (i : {i // i ≠ j}) => v i.1) (g := (· j)) (fun a k i => if z : i = j then k else a ⟨i, z⟩)
    (fun _ _ => funext fun i => by simp [i.2]) (by simp) (V := fun σ τ => (⨅ k ∉ τ, wall q (j, k) e) ⊓ U σ)
    (fun a b => inf_le_inf (biInf_mono fun _ => mt (@b _)) fun x p => (mem ..).2 (((mem ..).1 p).imp_right fun p i k z => p i k fun _ o => z _ (a o)))
    fun σ ⟨a, o⟩ n _ => ?_).congr fun S x => ?_
  · let v (i) := if z : i = j then 0 else a ⟨i, z⟩
    refine (exactAt_on ((h j).of_separating (f := fun k => (e j k).rTensor _) (fun i => slice ((finBasis ℝ _).coord i)) (fun _ _ _ => slice_rTensor ..)
      fun x z => ?_) (isClifford v j) (U := U σ) (fun _ _ _ => rTensor_wedge ..) (fun _ _ _ => rTensor_con ..) ?_ ?_ ?_ ?_).congr
        fun _ _ => by simp only [Submodule.mem_inf, Submodule.mem_iInf, mem_walls_iff]
    · suffices ∑ i, slice ((finBasis ℝ _).coord i) x ⊗ₜ finBasis ℝ _ i = x by simpa [z] using this.symm
      clear * -
      induction x using TensorProduct.inductionOn <;> simp [smul_tmul, -tmul_smul, ← tmul_sum, add_tmul, sum_add_distrib, *]
    all_goals simp only [mem]
    · exact fun k x p => ⟨by rw [← rTensor_comm _ (central k), p.1, map_zero], fun i l z => rTensor_mem_wall (comm l k i.2) (p.2 i l z)⟩
    · exact fun k x p => ⟨by rw [rTensor_wedge, p.1, map_zero], fun i l z => wedge_mem_wall i.2.symm (p.2 i l z)⟩
    · exact fun k x p => ⟨by rw [rTensor_con, p.1, map_zero], fun i l z => con_mem_wall (by simp [Pos.corner, v, i.2, (z a o).symm]) (p.2 i l z)⟩
    · exact fun x p k => eq_zero_of_slices fun _ => (harm _ (by simp [← slice_rTensor, k])).symm.trans (by simp [← slice_rTensor, p.1])
  simp only [Submodule.mem_inf, Submodule.mem_iInf, mem, mem_balanced, LinearMap.mem_ker, Set.forall_mem_image]
  refine ⟨fun ⟨a, b, c⟩ => ⟨fun (i, k) o => ?_, b⟩, fun ⟨a, b⟩ => ⟨fun k => a (j, k), b, fun i k z => a _ fun ⟨_, o, e⟩ => z o e⟩⟩
  obtain rfl | z := eq_or_ne i j
  exacts [a k o, c ⟨i, z⟩ k fun v p e => o ⟨v, p, e⟩]

theorem exists_projector (T : Finset J) : ∃ H : End ℝ N, (∀ j k, Commute (e j k) H) ∧ (∀ j ∈ T, ∀ k x, e j k (H x) = 0) ∧
    ∀ z, Lies (balanced q e) z → (∀ l, l.length = n + 1 → delta z l = 0) → ∃ w, Lies (balanced q e) w ∧ ∀ l, l.length = n → delta w l = z l - H.rTensor _ (z l) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨.id, fun _ _ => .one_right _, by simp, fun _ _ _ => ⟨0, ⟨rfl, fun _ => zero_mem _⟩, by simp⟩⟩
  | insert j T _ ih =>
    obtain ⟨G, c, o, ih⟩ := ih
    obtain ⟨H, kill, fix, com⟩ := (h j).exists_harmonic
    have central (i k) : Commute (e i k) H := by
      obtain rfl | z := eq_or_ne i j
      exacts [LinearMap.ext fun x => (kill k x).1.trans (kill k x).2.symm, com _ (comm k · z)]
    refine ⟨H * G, fun i k => (central i k).mul_right (c i k), (forall_mem_insert ..).2 ⟨fun _ _ => (kill ..).1,
      fun i t k x => congr($((central i k).eq) (G x)).trans (by simp [o i t])⟩, fun z p d => ?_⟩
    obtain ⟨w, a, s⟩ := ih z p d
    obtain ⟨u, b, t⟩ := exactAt_balanced (n := n) j h comm (central j) fix ((G - H * G).rTensor _ <| z ·) ⟨by simp [p.1], fun l =>
      ⟨mem_balanced.2 fun s o => rTensor_mem_wall ((c ..).sub_right ((central ..).mul_right (c ..))) (mem_balanced.1 (p.2 l) s o),
        eq_zero_of_slices fun μ => by simp only [slice_rTensor]; simp [fix (H _) (kill · _ |>.1)]⟩⟩ fun l t => by rw [← map_delta, d l t, map_zero]
    exact ⟨w + u, ⟨by simp [a.1, b.1], fun l => add_mem (a.2 l) (b.2 l).1⟩, fun l k => by simp [s l k, t l k]⟩

theorem classBound_balanced [NeZero m] [FiniteDimensional ℝ N] (harm : ∀ x, x ∈ P ↔ ∀ j k, e j k x = 0) :
    CohomologyDimLeOnFace (balanced q e) .univ ((m + 1) ^ Fintype.card J * (2 * finrank ℝ P)) := fun n => by
  classical
  obtain ⟨Φ, le, few⟩ := (isKoszul (m := m) (J := J) P).cohomologyDimLeOnFace_univ (fun v => finrank_divisible P v) n
  obtain ⟨H, central, kill, same⟩ := exists_projector (n := n) h comm univ
  have iff := divisible_iff (q := q) P (harm · |>.1)
  refine ⟨Φ.image (· ∘ₗ (H.rTensor _).compLeft _), card_image_le.trans (by simpa using le), fun z p d zero => ?_⟩
  obtain ⟨w, a, s⟩ := same z p (d · · (by simp))
  obtain ⟨u, b, t⟩ := few (H.rTensor _ <| z ·) ⟨by simp [p.1], fun l => by
    have k := iff ((H.codRestrict P fun x => (harm _).2 (kill · (mem_univ _) · x)).rTensor _ (z l)) (hull l)
    rw [← LinearMap.rTensor_comp_apply] at k
    exact k.2 (mem_balanced.2 fun s o => rTensor_mem_wall (central ..) (mem_balanced.1 (p.2 l) s o))⟩
    (fun l t s => by rw [← map_delta, d l t s, map_zero]) (forall_mem_image.1 zero)
  refine ⟨w + u, ⟨by simp [a.1, b.1], fun l => add_mem (a.2 l) ?_⟩, fun l k r => by simp [s l k, t l k r]⟩
  obtain ⟨y, e⟩ := (b.2 l).1
  exact e ▸ (iff ..).1 (e ▸ b.2 l)

end SteinbergForms.Definite.Count
