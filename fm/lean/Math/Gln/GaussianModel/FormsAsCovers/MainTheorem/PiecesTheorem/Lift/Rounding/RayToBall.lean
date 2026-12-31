import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.SubquotientRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.NearlyRegularInterior
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.DirectSumPolynomials

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Split

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Filter Finset GenericFibreTheory.Rational
open Language.Thick (coh)
open Products.Rough (koszulDefect_top_rowModule)
open Grand.Limit (Divisors)

set_option maxHeartbeats 800000 in
theorem exists_isEven (d K : ℕ) [NeZero d] : ∃ (o N : ℕ) (C : ℝ), ∀ {P R : Type} [Divisors P] [GaussianFoundations.Laurent.OpField R] [Algebra ℚ Rᵐᵒᵖ] {X : Summit.Model P d} {Y : X.Over} {H}
    (𝔸) [Same (Y.all.axes H) 𝔸] {F : (Y.all.axes H).Mod Rᵐᵒᵖ} {J} (p : coh 0 F ⟶ J) [Epi p] {η}, letI A := Y.all.rich H
    IsAmple A 𝔸.h → Robustness.Ranks.Clean A (N • 𝔸.h) 0 F.obj → (∀ c, Dom A ((N : ℝ) • 𝔸.h) c → Transport.Frame.irreg F c = 0) → 0 ≤ η →
      (∀ n ∈ Icc 1 N, Robustness.Ranks.koszulHomologyLength₃ 𝔸 J (n • 𝔸.h) ≤ η) → IsEven A (J.twist (o • 𝔸.h)) {c | Dom A ((K : ℝ) • 𝔸.h) c} (C * η) := by
  obtain ⟨B, pass⟩ := (eventually_isFlat d (K + (d + 1))).exists
  obtain ⟨L, hL⟩ : ∃ L, L = K + B * K + B := ⟨_, rfl⟩
  obtain ⟨o, q, D, spread⟩ := Products.First.exists_defect_le_near_ray d L
  refine ⟨o, o + q + L + d + 2, B * |D|, fun {P R} _ _ _ X Y H 𝔸 _ F J p _ η am clean reg pos ray 𝔹 _ nef dom c m => ?_⟩
  have line {x y : ℝ} (l : |x| ≤ y) : Dom (Y.all.rich H) (y • 𝔸.h) (x • 𝔸.h) := .of_abs am.nef l
  have zero {n : ℕ} {a} (l : n ≤ o + q) (m : Dom (Y.all.rich H) ((L : ℝ) • 𝔸.h) a) : Robustness.Ranks.koszulHomologyLength₃ 𝔸 (coh 0 F) (n • 𝔸.h + a) ≤ 0 :=
    (Robustness.Ranks.defect_coh_le_of_irreg_le fun k _ => (reg _ (Products.Rough.dom_trans am.nef (line (Nat.abs_cast (n + k)).le) m (by norm_cast; omega))).le).trans (mul_zero _).le
  have short (c) := Robustness.Ranks.koszulHomologyLength_shortExact_le (𝔸 := 𝔸) (c := c) (T := .mk _ _ (kernel.condition p)) ⟨ShortComplex.exact_kernel p⟩
  have off {a} (m : Dom (Y.all.rich H) ((L : ℝ) • 𝔸.h) a) : Robustness.Ranks.koszulHomologyLength₃ 𝔸 J (o • 𝔸.h + a) ≤ |D| * η := by
    refine (short _).2.1.trans ((add_le_add (zero (by omega) m) (spread ⟨Y.all.rich H, ⟨Rᵐᵒᵖ⟩⟩ 𝔸 am (kernel.ι p) (fun _ => rank_of_mono _)
      (clean.mono (Robustness.Ranks.nef_sub am.nef (by omega))) (fun n k => ?_) pos m)).trans (by grw [zero_add, ← le_abs_self D]))
    rw [mem_Icc] at k
    exact (short _).2.2.trans ((add_le_add (ray n (mem_Icc.2 (by omega))) (add_zero (n • 𝔸.h) ▸ zero (by omega) (zero_smul ℝ 𝔸.h ▸ line (by simp)))).trans (add_zero _).le)
  have le : (K : ℝ) • 𝔸.h - 𝔹.h ∈ (Y.all.rich H).nef := dom.2
  have key := pass (M := (Transport.Frame.rowModuleFunctor _ _).obj J) (Z := ⊤) (h := 𝔹.h) (a := c + o • 𝔸.h) (ι := Unit) (e := fun _ => 𝔸.h) (fun _ => 𝔸.cen) (δ := |D| * η) (by simp; omega) (by omega)
    (fun _ => 𝔸.mem) nef (nef_of (b := (K + (d + 1)) • ∑ _ : Unit, 𝔸.h - 𝔹.h) (add_mem le (nsmul_mem am.nef (d + 1))) (by rw [Fintype.sum_unique]; module)) (by positivity) (fun j l n k _ => by
      rw [koszulDefect_top_rowModule, Fintype.sum_unique]
      refine (congrArg _ (by abel)).trans_le (off (a := c + j • 𝔹.h + n default • 𝔸.h) (Products.Rough.dom_trans am.nef (Products.Rough.dom_trans am.nef m (y := B * K)
        ((Dom.of_abs (x := j) (y := B) nef (mod_cast l)).mono (nef_of (nsmul_mem le B))) le_rfl rfl) (line (x := n default) (y := B) (mod_cast k _)) (by simp [hL])))) 𝔹 rfl
  rwa [koszulDefect_top_rowModule, ← mul_assoc, ← Robustness.Hodge.koszulHomologyLength_twist] at key

end FormsAsCovers.Summit.Prime.Split
