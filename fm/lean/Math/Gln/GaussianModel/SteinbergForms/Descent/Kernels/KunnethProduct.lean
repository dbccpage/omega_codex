import Gln.GaussianModel.SteinbergForms.Descent.Kernels.RankConvexity

noncomputable section
namespace SteinbergForms.Descent.Kernel
open GaussianFoundations Lin.Sub

variable {Ω : Lin} [Tensor Ω] {I Λ κ κ' : Type} [DecidableEq I] [Finite κ] [Finite κ']

namespace Product
variable (deg : κ → ℤ) (X : Ω.Sub κ) (f : Mat κ κ)

def Graded : Prop := ∀ c : ℤ → ℤ, ∀ x ∈ X, (fun a => c (deg a) • x a) ∈ X

variable (Ω) in
def Raises : Prop := ∀ (c : ℤ → ℤ) (x : κ → Ω.M) b, f.app (fun a => c (deg a) • x a) b = c (deg b - 1) • f.app x b

def piece (n : ℤ) : Ω.Sub κ := X ⊓ within (deg · = n)

variable {deg X f} (g : Graded deg X) (r : Raises Ω deg f)
include g

theorem Graded.tens (deg' : κ' → ℤ) {Y : Ω.Sub κ'} (i : Indep Y X) (n) :
    HasSum (fun a => rk (piece deg' Y (n - a)) * rk (piece deg X a)) (rk (piece (fun p => deg' p.1 + deg p.2) (Y.tens X) n)) := by
  have := Fintype.ofFinite κ
  let s := Finset.univ.image deg
  let f : Mat (κ' × κ) (s × κ' × κ) := .of fun x p => if deg p.2.2 = p.1 then x p.2 else 0
  have m (b) : deg b ∈ s := by simp [s]
  have e : (piece (fun p => deg' p.1 + deg p.2) (Y.tens X) n).map f = Lin.Sub.pi fun a : s => (piece deg' Y (n - a)).tens (piece deg X a) := by
    refine le_antisymm (map_le_iff.2 fun x h => ?_) fun x h => Lin.Sub.mem_map.2 ⟨fun p => ∑ a, x (a, p), ?_, ?_⟩
    · simp only [piece, mem_inf, mem_tens, mem_within, Lin.Sub.mem_comap, Lin.Sub.mem_pi, f, Mat.of_app] at h ⊢
      refine fun a => ⟨fun b => ⟨?_, fun i _ => ite_eq_right_iff.2 fun _ => h.2 _ (by simp only; omega)⟩,
        fun i => ⟨by simpa using g (fun m => if m = a then 1 else 0) _ (h.1.2 i), by simp +contextual⟩⟩
      by_cases e : deg b = a <;> simp [e, h.1.1]
    · rw [← Finset.sum_fn]
      refine sum_mem fun a _ => ?_
      obtain ⟨p, q⟩ := mem_tens.1 (Lin.Sub.mem_pi.1 h a)
      refine ⟨mem_tens.2 ⟨fun b => (p b).1, fun i => (q i).1⟩, mem_within.2 fun (i, b) z => ?_⟩
      by_cases e : deg b = a; exacts [mem_within.1 (p b).2 i (by simp only at z; omega), mem_within.1 (q i).2 b e]
    · ext ⟨a, i, b⟩
      have z (a) := mem_within.1 ((mem_tens.1 (Lin.Sub.mem_pi.1 h a)).2 i).2 b
      simp only [f, Mat.of_app]; split_ifs with e
      exacts [Fintype.sum_eq_single a fun c k => z c (by grind), (z a e).symm]
  rw [← rk_map_eq (f := f) fun x _ z => funext fun p => by simpa [f] using congrFun z (⟨_, m p.2⟩, p), e, rk_pi]
  have k (a b) : Indep (piece deg' Y a) (piece deg X b) := by unfold piece within; indep
  simp only [rk_tens (k _ _)]
  rw [s.sum_coe_sort fun a => rk (piece deg' Y (n - a)) * rk (piece deg X a)]
  exact hasSum_sum_of_ne_finset_zero fun a z => mul_eq_zero_of_right _ <| rk_eq_zero.2 <| le_bot_iff.1 fun x h =>
    mem_bot.2 (funext fun b => mem_within.1 h.2 b (ne_of_mem_of_not_mem (m b) z))

include r

theorem Graded.ker : Graded deg (X ⊓ ker f) := fun c x h => ⟨g c x h.1, by
  have : f.app x = 0 := by simpa using h.2
  simp [funext_iff, r c, this]⟩

theorem Graded.map : Graded deg (X.map f) := by
  rintro c _ ⟨x, h, rfl⟩; exact ⟨_, g (fun n => c (n + 1)) x h, funext fun b => by simpa using r (fun n => c (n + 1)) x b⟩

theorem Graded.map_piece (n) : (piece deg X n).map f = piece deg (X.map f) (n + 1) := by
  replace r := r fun m => if m = n then 1 else 0
  replace g := g fun m => if m = n then 1 else 0
  simp only [ite_smul, one_smul, zero_smul, sub_eq_iff_eq_add] at r g
  have e {n} {x : κ → Ω.M} (h : x ∈ (within (deg · = n) : Ω.Sub κ)) (a) : (if deg a = n then x a else 0) = x a := by have := mem_within.1 h a; grind
  refine le_antisymm (map_le_iff.2 fun x h => ⟨⟨x, h.1, rfl⟩, mem_within.2 fun b z => by simpa [e h.2, z] using r x b⟩) ?_
  rintro _ ⟨⟨x, h, rfl⟩, k⟩; exact ⟨_, ⟨g x h, mem_within.2 (by simp +contextual)⟩, funext fun b => (r x b).trans (e k b)⟩

theorem Graded.rk_eq (n) : rk (piece deg X n) = rk (piece deg (X ⊓ Lin.Sub.ker f) n) + rk (piece deg (X.map f) (n + 1)) := by
  rw [← g.map_piece r, ← rk_exact f, piece, piece, inf_right_comm]

omit g r

theorem graded (K : Kernel Ω I Λ) (j) : Graded K.deg (K.twist j).sub := fun c _ => smul_mem (K.twist j) fun n _ => c n

theorem raises (K : Kernel Ω I Λ) : Raises Ω K.deg K.d := K.amb.d_smul

theorem h_eq (K : Kernel Ω I Λ) (n j) : K.h n j = rk (piece K.deg ((K.twist j).sub ⊓ ker K.d) n) - rk (piece K.deg ((K.twist j).sub.map K.d) n) := by
  have := (graded K j).map_piece (raises K) (n - 1)
  rw [sub_add_cancel] at this
  rw [← this, h, Cx.h_eq, piece, inf_right_comm]; rfl

end Product

open Product

theorem Product.hasSum {K K' : Kernel Ω I Λ} {X Y} (g : Graded (Ω := Ω) K.deg X) (g' : Graded K'.deg Y) (i : Indep X Y) (G : Graded (K.mul K').deg (X.tens Y))
    (dm : ∀ {x}, x ∈ X.tens Y → (K.mul K').d.app x ∈ X.tens Y) (n) :
    HasSum (fun a => (rk (piece K.deg (X ⊓ ker K.d) (n - a)) - rk (piece K.deg (X.map K.d) (n - a))) *
      (rk (piece K'.deg (Y ⊓ ker K'.d) a) - rk (piece K'.deg (Y.map K'.d) a)))
      (rk (piece (K.mul K').deg (X.tens Y ⊓ ker (K.mul K').d) n) - rk (piece (K.mul K').deg ((X.tens Y).map (K.mul K').d) n)) := by
  have a : X.tens Y ⊓ ker (K.mul K').d ⊓ ker (K'.d.right K.κ) = (X ⊓ ker K.d).tens (Y ⊓ ker K'.d) := by
    have (b) (x : Ω.M) : K'.sign b • x = 0 ↔ x = 0 := smul_eq_zero_iff_eq (K'.deg b).negOnePow
    ext; simp [funext_iff]; aesop
  have b : (X.tens Y ⊓ ker (K.mul K').d).map (K'.d.right K.κ) = (X.map K.d).tens (Y.map K'.d) := by
    refine le_antisymm (map_le_iff.2 fun x h => mem_tens.2 ⟨fun b => ⟨_, neg_mem (zsmul_mem ((mem_tens.1 h.1).1 b) (K'.sign b)), funext fun i => ?_⟩,
      fun i => ⟨_, (mem_tens.1 h.1).2 i, by simp⟩⟩) ?_
    · rw [map_neg, map_zsmul]; simpa [neg_eq_iff_add_eq_zero, -zsmul_eq_mul] using congrFun (mem_bot.1 (Lin.Sub.mem_comap.1 h.2)) (i, b)
    rw [tens_map (by indep), map_tens i]
    rintro _ ⟨_, ⟨x, h, rfl⟩, rfl⟩
    refine Lin.Sub.mem_map.2 ⟨_, ⟨dm (x := fun p => K'.sign p.2 • x p) (mem_tens.2 ⟨fun b => zsmul_mem ((mem_tens.1 h).1 b) (K'.sign b),
      fun i => g' (·.negOnePow) _ ((mem_tens.1 h).2 i)⟩), mem_bot.2 ((K.mul K').dd _)⟩, ?_⟩
    ext; simp [app_smul, Mat.app_fun_add, Test.sign, smul_smul]
  have z (n) := (G.ker (raises (K.mul K'))).rk_eq (f := K'.d.right K.κ)
    (fun c x p => by simpa [add_sub_assoc] using raises K' (fun m => c (K.deg p.1 + m)) (fun b => x (p.1, b)) p.2) n
  have c := G.rk_eq (raises (K.mul K')) (n - 1)
  simp only at a b z c
  simp only [z, a, b, sub_add_cancel] at c ⊢
  have zz := (g'.ker (raises K')).tens K.deg (Y := X ⊓ ker K.d) (by indep)
  have bz := (g'.ker (raises K')).tens K.deg (Y := X.map K.d) (by indep)
  have zb := (g'.map (raises K')).tens K.deg (Y := X ⊓ ker K.d) (by indep)
  have bb := (g'.map (raises K')).tens K.deg (Y := X.map K.d) (by indep)
  have := (g'.tens K.deg i (n - 1)).unique <| (((zz (n - 1)).add (bz n)).add ((Equiv.addRight 1).hasSum_iff.2 ((zb n).add (bb (n + 1))))).congr_fun fun a => by
    simp only [g.rk_eq (raises K), g'.rk_eq (raises K'), Function.comp, Equiv.coe_addRight]; ring_nf
  convert ((zz n).add (bb n)).sub ((zb n).add (bz n)) using 1
  · ext; ring
  · linarith

theorem hasSum_h_mul {K K' : Kernel Ω I Λ} (i : Indep K.sub K'.sub) (n j) : HasSum (fun a => K.h (n - a) j * K'.h a j) ((K.mul K').h n j) := by
  have e : (K.twist j).sub.tens (K'.twist j).sub = ((K.mul K').twist j).sub := by ext; simp only [mem_inf, mem_tens, mem_within]; grind
  have := Product.hasSum (graded K j) (graded K' j) (by simp only [within]; indep)
  rw [e] at this
  simp only [h_eq]; exact this (graded (K.mul K') j) ((K.mul K').twist j).d_mem n

theorem h_mul {K K' : Kernel Ω I Λ} (i : Indep K.sub K'.sub) (n j) : (K.mul K').h n j = ∑ᶠ a, K.h (n - a) j * K'.h a j := by
  rw [← (hasSum_h_mul i n j).tsum_eq, tsum_eq_finsum]; exact (Cx.finite_h _ ()).subset (Function.support_mul_subset_right ..)

end SteinbergForms.Descent.Kernel
