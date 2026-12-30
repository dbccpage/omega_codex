import Gln.GaussianModel.SteinbergForms.Descent.Shadows.TestSequences
import Gln.GaussianModel.SteinbergForms.Descent.Kernels.Relabelling
import Gln.GaussianModel.SteinbergForms.Descent.Kernels.KunnethProduct

namespace SteinbergForms.Descent.Shadow
open GaussianFoundations Lin.Sub Finset Kernel

variable {Ω : Lin} [Tensor Ω] {I Λ : Type} [DecidableEq I] {K : Kernel Ω I Λ} {G : Cx Ω (Finset I)} {S J : Finset I} {k : I}

theorem h_const (n j) : (const Λ G S : Kernel Ω I Λ).h n j = G.h n S := by
  let F := ((const Λ G S : Kernel Ω I Λ).spaces Unit).twist j
  let f : Mat (G.degrees × G.ι) G.ι := .of fun x i => ∑ m, x (m, i)
  have z {n x} (h : x ∈ F.sub n ()) (m : G.degrees) (i) (e : m.1 ≠ n) : x (m, i) = 0 := mem_within.1 h.2 _ e
  have e {n x} (h : x ∈ F.sub n ()) : f.app x = G.at' x n := by
    refine (Mat.of_app ..).trans (funext fun i => ?_); unfold Cx.at'; split_ifs with c
    · exact Fintype.sum_eq_single (⟨n, c⟩ : G.degrees) fun m k => z h m i fun e => k (Subtype.ext e)
    · exact Fintype.sum_eq_zero _ fun m => z h m i (ne_of_mem_of_not_mem m.2 c)
  have k {n x} (h : x ∈ F.sub n ()) : G.at' x n ∈ G.sub n S := by unfold Cx.at'; split; exacts [Lin.Sub.mem_pi.1 h.1.1 ⟨n, ‹_›⟩, zero_mem _]
  refine h_eq_of_bijective (A := F) f (fun {n x} h => ?_) (fun n => le_antisymm (map_le_iff.2 fun x h => mem_comap.2 (e h ▸ k h)) fun x h => ?_)
    (fun {n x} h o => funext fun (m, i) => ?_) n
  · rw [e h, e (F.d_mem h), show F.d.app x = _ from G.ambient_differential_apply x, Cx.at'.eq_1 G _ (n + 1)]
    split; exacts [by simp only [add_sub_cancel_right], G.eq_zero_of_notMem (G.d_mem (k h)) ‹_›]
  · have m : (fun p => if p.1.1 = n then x p.2 else 0) ∈ F.sub n () :=
      ⟨⟨Lin.Sub.mem_pi.2 fun m => by by_cases e : m.1 = n <;> simp [e, h], mem_within.2 (by simp)⟩, mem_within.2 fun _ e => ite_eq_right e⟩
    refine ⟨_, m, (e m).trans ?_⟩
    unfold Cx.at'; split; exacts [by simp, (G.eq_zero_of_notMem h ‹_›).symm]
  · by_cases c : m.1 = n
    exacts [by simpa [Cx.at', ← c] using congrFun ((e h).symm.trans o) i, z h _ _ c]

theorem hasSum_value (c : K.coins = ∅) (i : ∀ n, Indep (G.sub n S) K.sub) (n j) :
    HasSum (fun a => G.h (n - a) S * K.h a j) (((value K G).twist j).h n S) := by
  have e : (K.eval G S).sub = ((const Λ G S).mul K).sub := by
    have z a : K.corner a = ∅ := subset_empty.1 (c ▸ K.corner_subset a)
    ext x; rw [mem_eval]; simp [c, z, and_comm]
  have := hasSum_h_mul (K := const Λ G S) (K' := K) ((Apart _).pi fun n => i n) n j
  simp only [h_const] at this
  convert this using 1
  refine (K.h_eval G S n j).symm.trans ?_
  rw [Product.h_eq, Product.h_eq]; simp only [] at e ⊢; rw [e]

omit [Tensor Ω] in
theorem test_mem {P : Class Ω} {s : I → Form Ω Λ} (h : P K.sub) : ∀ l : List I, (∀ k ∈ l, P (s k).sub) → P (K.test s l).sub
  | [], _ => h
  | k :: l, m => have := test_mem h l fun k h => m k (.tail _ h); P.prod (P.tens this (m k (.head _))) this

namespace Datum
variable (D : Datum Ω I Λ)

omit [Tensor Ω] in
theorem test_insert (m : k ∉ J) : Nonempty ((D.test (insert k J)).Iso ((D.test J).cone (D.s k) {k})) := D.K.test_perm D.s (toList_insert m)

omit [Tensor Ω] in
@[simp] theorem test_empty : D.test ∅ = D.K := by simp [test]

theorem table_eq_zero {T} (m : k ∉ J) (h : ¬(k ∈ T ↔ k ∈ S)) (j n) : D.table J j S T n = 0 := ite_eq_right (by grind)

theorem table_insert (m : k ∉ J) (s : k ∉ S) (j T n) : D.table (insert k J) j S T n =
    if k ∈ T then D.table J j (insert k S) T n else rk (D.s k).sub * D.table J (j - (D.s k).width) S T (n + 1) := by
  unfold table; by_cases t : k ∈ T
  · simp only [t, ite_true, insert_sdiff_of_mem _ t, show T \ insert k J = S ↔ T \ J = insert k S by simp only [Finset.ext_iff]; exact forall_congr' fun _ => by grind]
  · have z : k ∉ J \ T := by simp [m]
    simp [t, insert_sdiff_of_notMem _ t, sdiff_insert_of_notMem t, prod_insert z, sum_insert z, card_insert_of_notMem z, mul_assoc, sub_sub, add_assoc,
      add_comm (1 : ℤ)]

variable {D} [DecidableEq Λ] {C : CoinSiteAssignment Ω I} {line : I → Λ} (h : D.Sound C line J)
include h

theorem Sound.of_subset {J'} (l : J' ⊆ J) : D.Sound C line J' :=
  ⟨h.coins, h.countable, h.on_kernel, fun k m => h.form k (l m), fun k m => h.rk_eq k (l m), fun k m => h.generic k (l m), fun k m => h.apart k (l m),
    fun k m => h.subset k (l m), fun k m => h.off k (l m), h.pairwise.subset l⟩

theorem Sound.test_coins (J') : (D.test J').coins = J' := by simp [test, h.coins]

theorem Sound.test_off {J'} (l : J' ⊆ J) (m : k ∈ J) (n : k ∉ J') : On (C.sites k ∪ C.spare k ∪ D.Q k)ᶜ (D.test J').sub :=
  test_mem (by sites [h.on_kernel, h.apart k m, h.off k m]) _ fun i a => by
    rw [mem_toList] at a
    have ne := ne_of_mem_of_not_mem a n
    have : Disjoint (D.Q i) (D.Q k) := h.pairwise (l a) m ne
    sites [(h.generic i (l a)).on_sites, C.pairwise ne, h.apart k m, h.apart i (l a), h.subset k m, h.subset i (l a)]

end Datum
end SteinbergForms.Descent.Shadow
