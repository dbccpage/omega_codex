import Gln.GaussianModel.SteinbergForms.Sheets.Lines.ReadingConditions
import Gln.GaussianModel.SteinbergForms.Sheets.Lines.Forms
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.Main

noncomputable section
namespace SteinbergForms.Sheets.Lines
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Lin.Sub
open SteinbergRankThree.Half (Cl)
open Fintype (card)

variable [SteinbergRankThree.Datum] {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor Ω] [ValuedField Ω] {ε δ κ r : ℝ} {α β ι R : Type}
  [Fintype α] [Fintype β] [Fintype ι] [Ring R] {𝒦 : Ultrafilter ℕ} {P : Power K 𝒦} (F : Fibre P)

def evalAt (k : ℕ) (z : Cl) : Form K →+* Bop K := ⟨⟨⟨fun a => (a k).1 z, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

theorem norm_evalAt {k z} (h : z ∈ disc k) (a : Form K) : ‖evalAt k z a‖ ≤ 1 := norm_le_one_iff.2 ((holo_le_terms (a k).2).1 ⟨z, h⟩)

def freeze (j : ℕ) : Form K →+* Form K := ⟨⟨⟨fun a => stage (fun k => evalAt k (level (k - j) .unity) a) fun k =>
  norm_evalAt (norm_root_sub (isPrimitiveRoot_level _).1 (k.sub_le j) 4) a, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

theorem val_const {c : Bop K} (h) : val (F.value (.const c h)) = P.diag.onMap (val c) := val_limOp _ fun _ => rfl

theorem rank_value {a : Form K} (h : ∀ᶠ k in atTop, ∀ z, ‖z‖ ≤ 1 → (evalAt k z a).rank ≤ ε) : (F.value a).rank ≤ ε :=
  rank_limOp_le _ _ (((P.tendsto_fst.mono_right P.free).eventually h).mono fun _ h => h _ (level_mem_integers ..))

theorem rk_ker_le (A : Matrix α β (Form K)) (j) : rk (toMap (A.map F.value)).ker ≤ rk (toMap (A.map (F.value.comp (freeze j)))).ker := by
  suffices rk (toMap (A.map (F.value.comp (freeze j)))).range ≤ rk (toMap (A.map F.value)).range by
    linarith [(toMap (A.map F.value)).rk_ker_add_range, (toMap (A.map (F.value.comp (freeze j)))).rk_ker_add_range]
  refine le_of_tendsto (Zeros.tendsto_matLen _) ((eventually_gt_atTop 0).mono fun θ p => le_of_forall_lt_imp_le_of_dense fun r l => F.le_rank A p ?_)
  filter_upwards [eventually_uiter.1 ((tendsto_matLen_limOp P.V (A.map (F.sample.comp (freeze j))) p).eventually_const_le l)] with k h
  exact ⟨_, norm_root_sub (isPrimitiveRoot_level _).1 (k.sub_le j) 2, (le_div_iff₀ p).1 h.exists.choose_spec⟩

theorem le_rk_ker {A : Matrix α β (Form K)} (s : ∀ u v, Steady fun k => (A u v k).1)
    (h : ∃ᶠ j in atTop, ∀ᶠ k in atTop, ∀ ζ, IsPrimitiveRoot ζ (ℓ ^ (k - j)) → r ≤ rk (toMap (A.map (evalAt k ζ))).ker) : r ≤ rk (toMap (A.map F.value)).ker := by
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p (card (α × β))
  obtain ⟨c, s, c0⟩ := ((eventually_all.2 fun u => eventually_all.2 fun v => s u v δ q).and self_mem_nhdsWithin).exists
  have pos := one_pos.trans one_lt
  suffices rk (toMap (A.map F.value)).range ≤ Nat.card β - r + ε by linarith [(toMap (A.map F.value)).rk_ker_add_range]
  refine F.rank_le A c0 (h.mono fun j h => ((h.and (eventually_ge_atTop j)).filter_mono P.free).mono fun k ⟨h, le⟩ => (eventually_gt_atTop 0).mono fun θ θ0 ζ z prim near => ?_)
  have hz : ‖z‖ ≤ 1 := by
    simpa using Zeros.add_le (near.trans (Real.rpow_le_one_of_one_le_of_nonpos one_lt.le (neg_nonpos.2 (by positivity)))) (root_mem prim.1)
  refine (Close.matLen_le (N := A.map (evalAt k ζ)) (fun u v => (s u v j k le ζ z prim.1 hz).mono le_rfl ?_) θ0.le).trans ?_
  · grw [near, ← Real.rpow_mul pos.le, neg_mul, div_mul_cancel₀ _ (by positivity)]
  have := (div_le_iff₀ θ0).1 (Zeros.matLen_div_le (M := A.map (evalAt k ζ)) (fun _ _ => norm_evalAt (norm_root_sub prim.1 (k.sub_le j) 4) _) θ0)
  nlinarith [h ζ prim, (toMap (A.map (evalAt k ζ))).rk_ker_add_range]

variable (R) in
structure Problem where
  {Λ N : Type}
  [finite : Fintype Λ]
  [finite' : Fintype N]
  cond : Λ → R
  read : N → R

attribute [instance] Problem.finite Problem.finite'

namespace Problem
section
omit [SteinbergRankThree.Datum] [Ring R]
variable (s : Problem R) (χ : R → Bop Ω)

def count : ℝ := card s.N * rk (kernel (χ <| s.cond ·))
def value : Ω.Sub Unit := (Lin.Map.cotuple fun m => val (χ (s.read m))).image ((kernel (χ <| s.cond ·)).right s.N)

theorem mem_value {y} : y ∈ s.value χ ↔ ∃ x : s.N → Ω.M, (∀ m k, (val (χ (s.cond k)) fun _ => x m) = 0) ∧ ∑ m, val (χ (s.read m)) (fun _ => x m) () = y () := by
  simp only [value, Lin.Map.mem_image, mem_right, mem_kernel, Lin.Map.cotuple_apply]
  exact ⟨fun ⟨x, a, b⟩ => ⟨(x ⟨·, ()⟩), a, congrFun b ()⟩, fun ⟨x, a, b⟩ => ⟨(x ·.1), a, funext fun _ => b⟩⟩

theorem excess_sum_le {X Z : Ω.Sub Unit} (Y : α → Ω.Sub Unit) (k : ∀ V, (∀ m, Y m ≤ V) → X ≤ V) (h : ∀ m, exc (Y m) Z ≤ ε) : exc X Z ≤ card α * ε := by
  have this (s : Finset α) : exc (s.sup Y) Z ≤ s.card * ε := by
    induction s using Finset.cons_induction with
    | empty => simp [excess_eq_rank_sub_rank_inf₂]
    | cons k s _ i => grw [Finset.sup_cons, excess_sup_le₂, i, h, Finset.card_cons]; push_cast; linarith
  exact (excess_mono₃ (k _ fun m => Finset.le_sup (Finset.mem_univ m)) le_rfl).trans (this _)

theorem excess_value_le₃ {Z} (h : ∀ m, exc ((val (χ (s.read m))).image (kernel (χ <| s.cond ·))) Z ≤ ε) : exc (s.value χ) Z ≤ card s.N * ε :=
  excess_sum_le _ (fun V l y m => by
    obtain ⟨x, a, b⟩ := (s.mem_value χ).1 m
    convert sum_mem (t := .univ) fun m _ => l m (Lin.Map.mem_image.2 ⟨_, mem_kernel.2 (a m), rfl⟩)
    exact funext fun _ => b.symm.trans (Finset.sum_apply ..).symm) h

theorem excess_range_value_le {x : s.N → Bop Ω} {y : Bop Ω} (h : ∀ m, exc (val (x m)).range (kernel (χ <| s.cond ·)) ≤ ε) (k : (∑ m, χ (s.read m) * x m - y).rank ≤ δ) :
    exc (val y).range (s.value χ) ≤ δ + card s.N * ε := by
  classical
  refine (excess_triangle₄ ..).trans (add_le_add ((excess_image_le_rank_sub ..).trans ((rank_sub_comm ..).trans_le k))
    (excess_sum_le (fun m => (val (χ (s.read m))).image (val (x m)).range) (fun V l => Lin.Map.image_le_iff.2 fun v _ => ?_) fun m =>
      (excess_mono₃ le_rfl (Lin.Map.image_le_iff.2 fun v h => ?_)).trans ((Lin.Map.excess_image_le₄ ..).trans (h m))))
  · simp only [Lin.Map.mem_preimage, _root_.map_sum, Lin.Map.sum_apply]; exact sum_mem fun m _ => l m (by simp)
  · refine Lin.Map.mem_preimage.2 ((s.mem_value χ).2 ⟨fun n => if n = m then v () else 0, fun n k => ?_, ?_⟩)
    · dsimp only; split; exacts [mem_kernel.1 h k, map_zero _]
    · rw [Fintype.sum_eq_single m fun _ n => by simp [n]]; simp

end

theorem exists_matrices (s : α → Problem R) {p : R → Prop} (z : p 0) (a : ∀ x k, p ((s x).cond k)) (b : ∀ x m, p ((s x).read m)) :
    ∃ (β γ : Type) (_ : Fintype β) (_ : Fintype γ) (A : Matrix γ β R) (B : Matrix (α × Unit) β R), (∀ u v, p (A u v)) ∧ (∀ u v, p (B u v)) ∧
      ∀ {Ω : Lin} [Tensor Ω] [ValuedField Ω] (χ : R →+* Bop Ω), rk (toMap (A.map χ)).ker = ∑ x, (s x).count χ ∧
        (toMap (B.map χ)).image (toMap (A.map χ)).ker = .pi fun x => (s x).value χ := by
  classical
  let A : Matrix (Σ b : Σ x, (s x).N, (s b.1).Λ) (Σ x, (s x).N) R := .of fun u v => if v = u.1 then (s _).cond u.2 else 0
  let B : Matrix (α × Unit) (Σ x, (s x).N) R := .of fun u v => if v.1 = u.1 then (s _).read v.2 else 0
  refine ⟨_, _, inferInstance, inferInstance, A, B, fun _ _ => iteInduction (fun _ => a ..) fun _ => z, fun _ _ => iteInduction (fun _ => b ..) fun _ => z, fun χ => ?_⟩
  have hA (x u) : toMap (A.map χ) x u = val (χ ((s _).cond u.2)) (fun _ => x u.1) () := by
    rw [toMap_apply, Fintype.sum_eq_single u.1 fun _ n => by simp [A, n]]; simp [A]
  have hB (x u) : toMap (B.map χ) x u = ∑ m, val (χ ((s u.1).read m)) (fun _ => x ⟨_, m⟩) () := by
    rw [toMap_apply, Fintype.sum_sigma, Fintype.sum_eq_single u.1 fun _ n => by simp [B, n]]; simp [B]
  have e : (toMap (A.map χ)).ker = (Lin.Sub.pi fun b : Σ x, (s x).N => kernel (χ <| (s b.1).cond ·)).reindex (.prodPUnit _) := by
    ext x; simp [funext_iff, hA, Sigma.forall, Unique.forall_iff]
  rw [e]
  refine ⟨by rw [rk_reindex, rk_pi, Fintype.sum_sigma]; exact Finset.sum_congr rfl fun x _ => (Finset.sum_const (rk (kernel (χ <| (s x).cond ·)))).trans (nsmul_eq_mul ..), Lin.Sub.ext fun y => ?_⟩
  simp only [Lin.Sub.mem_pi, mem_value, Lin.Map.mem_image, mem_reindex, mem_kernel]
  refine ⟨fun ⟨x, a, b⟩ u => ⟨(x ⟨u, ·⟩), (a ⟨u, ·⟩), (hB x (u, ())).symm.trans (congrFun b _)⟩, fun h => ?_⟩
  choose x a b using h
  exact ⟨fun v => x v.1 v.2, fun v => a v.1 v.2, funext fun u => (hB ..).trans (b _)⟩

structure Follows (s : Problem (Form K)) (ε : ℝ) (Z : ℕ → K.Sub Unit) : Prop where
  pos : 0 < ε
  cond (x) : Steady fun k => (s.cond x k).1
  read (x) : Steady fun k => (s.read x k).1
  bounds : ∃ r, ∀ j, (∀ᶠ k in atTop, ∀ ζ, IsPrimitiveRoot ζ (ℓ ^ (k - j)) → r - ε ≤ s.count (evalAt k ζ) ∧ exc (s.value (evalAt k ζ)) (Z j) ≤ ε) ∧
    ∀ {𝒦} {P : Power K 𝒦} (F : Fibre P), s.count (F.value.comp (freeze j)) ≤ r + ε ∧ exc (P.diag (Z j)) (s.value (F.value.comp (freeze j))) ≤ ε

theorem eventually_rk {s : α → Problem (Form K)} {Z : α → ℕ → K.Sub Unit} (h : ∀ a, (s a).Follows ε (Z a)) (l : card α * ε < δ) (Y : K.Sub (α × Unit)) :
    ∀ᶠ j in atTop, |rk (.pi (fun a => (s a).value F.value) ⊓ P.diag Y) - rk (.pi (Z · j) ⊓ Y)| ≤ 4 * δ := by
  obtain ⟨β, γ, _, _, A, B, sA, sB, e⟩ := exists_matrices s (p := fun a => Steady fun k => (a k).1) .zero (h · |>.cond) (h · |>.read)
  choose r k using fun a => (h a).bounds
  have pi {L : Lin} [Ranked L] {X Y : α → L.Sub Unit} (h : ∀ a, exc (X a) (Y a) ≤ ε) (V : L.Sub _) : exc (.pi X) V ≤ card α * ε + exc (.pi Y) V := by
    have : Lin.Sub.pi X ⊓ .pi Y = .pi fun a => X a ⊓ Y a := by ext; simp [forall_and]
    grw [excess_triangle₄ _ (.pi Y), excess_eq_rank_sub_rank_inf₂ (Lin.Sub.pi X), this]
    simpa [excess_eq_rank_sub_rank_inf₂] using Finset.sum_le_sum (s := .univ) fun a _ => h a
  suffices ∀ Y, ∀ᶠ j in atTop, |∑ a, (s a).count F.value - exc (.pi fun a => (s a).value F.value) (P.diag Y) - (∑ a, r a - exc (.pi (Z · j)) Y)| ≤ 2 * δ by
    filter_upwards [this Y, this ⊥] with j a b
    rw [Lax.map_bot, excess_bot₂, excess_bot₂] at b; rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂] at a; rw [abs_le] at *
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  intro Y
  obtain ⟨p, mem, fix, act⟩ := exists_proj_act (ball 0) Y
  obtain ⟨Q, n, q⟩ := exists_matrix (f := 1 - p) ((act_sub_le ..).trans (by simp [act]))
  obtain rfl : (toMap Q).ker = Y := by ext x; simpa [q, sub_eq_zero] using ⟨fun h => h ▸ mem x, fun h => (fix x h).symm⟩
  let Q' := Matrix.of fun u v => Form.const (Q u v) (n u v)
  have stack {Ω : Lin} [Tensor Ω] [ValuedField Ω] (χ : Form K →+* Bop Ω) :
      rk (toMap ((A.fromRows (Q' * B)).map χ)).ker = ∑ a, (s a).count χ - exc (.pi fun a => (s a).value χ) (toMap (Q'.map χ)).ker := by
    rw [← (e χ).1, ← (e χ).2, ← Lin.Map.rk_image, ← Lin.Map.image_comp, ← toMap_mul, ← Matrix.map_mul, Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, sub_sub_cancel]
    congr 1; ext; simp [funext_iff, toMap_apply, -Matrix.map_mul]
  have diag : (toMap (Q'.map F.value)).ker = P.diag (toMap Q).ker := by ext; simp [funext_iff, toMap_apply, onMap_toMap_apply, Q', val_const]
  rw [← diag, ← stack]
  set κ := rk (toMap ((A.fromRows (Q' * B)).map F.value)).ker
  have : ∀ᶠ j in atTop, -(2 * δ) ≤ κ - (∑ a, r a - exc (.pi (Z · j)) (toMap Q).ker) := by
    by_contra! f
    suffices κ + (δ - card α * ε) ≤ κ by linarith
    refine le_rk_ker F (Sum.forall.2 ⟨sA, fun u v => ?_⟩) (f.mono fun j f => (eventually_all.2 fun a => (k a j).1).mono fun i k ζ p => ?_)
    · convert Steady.sum fun w => (sB w v).mul fun _ => n u w using 3 with k z
      exact _root_.map_sum (evalAt k z) ..
    have a := pi (fun a => (k a ζ p).2) (toMap Q).ker
    have b := Finset.sum_le_sum (s := .univ) fun a _ => (k a ζ p).1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at b
    rw [stack, show Q'.map (evalAt i ζ) = Q from rfl]; linarith
  refine this.mono fun j h => abs_le.2 ⟨h, ?_⟩
  have a := pi (fun a => ((k a j).2 F).2) (P.diag (toMap Q).ker)
  have b := Finset.sum_le_sum (s := .univ) fun a _ => ((k a j).2 F).1
  have c : κ ≤ _ := rk_ker_le F _ j
  rw [← Lax.map_pi, Emb.excess_hom_eq] at a
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at b
  rw [stack, show Q'.map (F.value.comp (freeze j)) = Q'.map F.value from rfl, diag] at c; linarith

end Problem
end SteinbergForms.Sheets.Lines
