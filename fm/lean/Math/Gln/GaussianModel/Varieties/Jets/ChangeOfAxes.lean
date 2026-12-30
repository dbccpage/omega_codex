import Gln.GaussianModel.Varieties.Jets.TwoOutOfThree

noncomputable section
namespace GaussianVarieties.Jets
open Finset RamanujanBound RamanujanBound.Koszul Function
open Fintype (card)

structure GradedSubspaceAction {A G : Type} [CommRing A] [AddCommGroup G] (forms : G → Set A) (Λ M : Type) [Ring Λ] [BigLength Λ] [AddCommGroup M] [Module Λ M] where
  deg : G → Submodule Λ M
  act : A →+* Module.End Λ M
  act_mem {g h a m} : a ∈ forms h → m ∈ deg g → act a m ∈ deg (g + h)
  finite (g) : moduleLength Λ (deg g) ≠ ⊤

namespace GradedSubspaceAction
variable {σ τ υ A G Λ M : Type} [CommRing A] [AddCommGroup G] {forms : G → Set A} [Ring Λ] [BigLength Λ] [AddCommGroup M] [Module Λ M]
  (P : GradedSubspaceAction forms Λ M) {g u v : G} {ε : ℝ}

def Raises (u : G) (a : A) : Prop := ∀ g, ∀ m ∈ P.deg g, P.act a m ∈ P.deg (g + u)

theorem raises {a} (h : a ∈ forms u) : P.Raises u a := fun _ _ => P.act_mem h

variable {P} in
theorem Raises.mem {a m g'} (h : P.Raises u a) (hm : m ∈ P.deg g) (e : g + u = g') : P.act a m ∈ P.deg g' := e ▸ h g m hm

variable {P} in
theorem Raises.mul {a b} (h : P.Raises u a) (k : P.Raises v b) : P.Raises (u + v) (a * b) := fun g m hm => by
  rw [map_mul]; exact h.mem (k g m hm) (by abel)

theorem commute (a b) : Commute (P.act a) (P.act b) := (Commute.all a b).map _

theorem comm (a b m) : P.act a (P.act b m) = P.act b (P.act a m) := LinearMap.congr_fun (P.commute a b) m

@[simps] def axial {x : σ → A} (h : ∀ j, P.Raises u (x j)) (g : G) : Axial σ Λ M :=
  ⟨fun q => P.deg (g + q • u), fun j => P.act (x j), fun j _ _ m => (h j).mem m (by module), fun _ _ => P.commute ..⟩

variable [LinearOrder σ] [LinearOrder τ] [LinearOrder υ]

def defect (x : σ → A) (w : σ → G) (g : G) : ℝ := rlen Λ (strand P.deg w g) - 2 * rlen Λ ((strand P.deg w g).map (kos fun j => P.act (x j)))

theorem defect_axial {x : σ → A} (h : ∀ j, P.Raises u (x j)) (q) : (P.axial h g).defect q = P.defect x (fun _ => u) (g + q • u) := by
  have : (P.axial h g).chains q = strand P.deg (fun _ => u) (g + q • u) := by simp [Axial.chains, strand, add_smul, add_assoc]
  rw [Axial.defect, this]; rfl

variable [Fintype σ] [Fintype τ] [Fintype υ]

theorem defect_eq {x : σ → A} {w : σ → G} (h : ∀ j, P.Raises (w j) (x j)) :
    0 ≤ P.defect x w g ∧ hom (kos fun j => P.act (x j)) (strand P.deg w g) = .ofReal (P.defect x w g) := by
  have := gap_eq (A := strand P.deg w g) (kos fun j => P.act (x j)) (Axial.mlen_pi_ne_top_of_forall fun _ => P.finite _)
    (B := (strand P.deg w g).map (kos fun j => P.act (x j))) <| Submodule.map_le_iff_le_comap.2 fun c m => ⟨fun T _ => by
      rw [kos_apply]
      exact Submodule.sum_mem _ fun j k => zsmul_mem ((h j).mem (m _ trivial) (by rw [add_assoc, sum_erase_add _ _ k])) _, kos_kos (fun _ _ => P.commute ..) c⟩
  rw [defect, two_mul, ← sub_sub, ← this.2]
  exact ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal this.1).symm⟩

theorem defect_le {x : σ → A} {z : τ → A} {w : τ → G} {c : ℕ} (hx : ∀ j, P.Raises u (x j)) (hz : ∀ i, P.Raises (w i) (z i))
    (dvd : ∀ j, ∃ i b, P.Raises (c • u - w i) b ∧ x j ^ c = z i * b)
    (small : ∀ T : Finset τ, ∀ q ≤ card σ * c, P.defect x (fun _ => u) (g + ∑ i ∈ T, w i + q • u) ≤ ε) :
    P.defect z w g ≤ loss σ c * (2 ^ card τ * ε) := by
  have pos : 0 ≤ ε := (P.defect_eq hx).1.trans (small ∅ 0 (by simp))
  let Q : Axial σ Λ (Finset τ → M) := ⟨fun q => strand P.deg w (g + q • u), fun j => (P.act (x j)).compLeft _,
    fun j _ _ m T t => (hx j).mem (m T t) (by module), fun _ _ => LinearMap.ext fun _ => funext fun _ => P.comm ..⟩
  have fin : Q.Finite := fun _ => Axial.mlen_pi_ne_top_of_forall fun _ => P.finite _
  have := Axial.homology_le (g := 0) (c := c) (ε := 2 ^ card τ * ε) (M := fun _ => Finset τ → M) (fun _ => Q) (fun _ => fin) (fun _ => kos fun i => P.act (z i))
    (fun _ => ⟨fun m T _ => ?_, fun j m => (kos_comp (f := P.act (x j)) (fun _ => P.comm _ _) m).symm⟩) (fun _ => kos_kos fun _ _ => P.commute ..)
    (fun j => ?_) fun _ _ q l => ?_
  · rw [show Q.deg 0 = strand P.deg w g by simp [Q]] at this
    rw [defect]; linarith
  · rw [kos_apply]
    exact Submodule.sum_mem _ fun j k => zsmul_mem ((hz j).mem (m _ trivial) (by rw [add_assoc, sum_erase_add _ _ k, add_zero])) _
  · obtain ⟨i, b, hb, e⟩ := dvd j
    let := Module.compHom M P.act
    have s (a : A) (m : M) : a • m = P.act a m := rfl
    let h : Module.End Λ (Finset τ → M) := .pi fun T => if i ∈ T then 0 else sign i T • P.act b ∘ₗ .proj (insert i T)
    have hh (m) : h m = contract i (b • m) := by ext T; by_cases k : i ∈ T <;> simp [h, contract, k, s]
    have hd (m) : kos (fun i => P.act (z i)) m = d z m := funext fun _ => kos_apply ..
    refine ⟨fun _ => h, fun _ => ⟨fun m T _ => ?_, fun j m => funext fun T => ?_⟩, fun _ _ m => funext fun T => ?_⟩
    · rw [hh, contract]
      split
      · exact Submodule.zero_mem _
      · exact zsmul_mem (hb.mem (m _ trivial) (by rw [sum_insert ‹_›]; module)) _
    · by_cases k : i ∈ T <;> simp [h, k, Q, P.comm b]
    · have p (n : ℕ) : (Q.axis j ^ n) m = x j ^ n • m := by induction n <;> simp [pow_succ', mul_smul, -smul_eq_mul, ‹_ = _›]; rfl
      rw [hh, hh, hd, hd, ← (d z).map_smul, Pi.add_apply, add_comm, d_contract, p, e, mul_smul]; rfl
  · rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), Axial.ofReal_defect fin, Axial.homOf_one]
    let t : (Finset σ → Finset τ → M) →ₗ[Λ] Finset τ → Finset σ → M := ⟨⟨swap, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let C (T : Finset τ) := strand P.deg (fun _ : σ => u) (g + ∑ i ∈ T, w i + q • u)
    let κ := kos fun j => P.act (x j)
    have e (c U T) : kos Q.axis c U T = κ (c · T) U := by simp [κ, Q, kos_apply]
    have k (T : Finset τ) (U : Finset σ) : P.deg (g + ∑ i ∈ T, w i + q • u + ∑ _ ∈ U, u) = P.deg (g + (0 + q + #U : ℤ) • u + ∑ i ∈ T, w i) :=
      congrArg _ (by rw [sum_const]; module)
    refine le_trans (le_trans (gap_le le_rfl ?_) ((gap_comap t _).trans_le (gap_le ?_ le_rfl))) <|
      (gap_pi (A := fun T => C T ⊓ κ.ker) (B := fun T => (C T).map κ)).trans <|
      (sum_le_sum fun T _ => (P.defect_eq hx).2.trans_le (ENNReal.ofReal_le_ofReal (small T q l))).trans (by simp)
    · intro c m
      choose b hb q using fun T => m T trivial
      exact ⟨swap b, fun U t T _ => (k T U).le (hb T U t), funext₂ fun U T => (e ..).trans (congrFun (q T) U)⟩
    · rintro _ ⟨c, ⟨m, z⟩, rfl⟩ T t
      exact ⟨fun U u => (k T U).ge (m U u T t), funext fun U => (e ..).symm.trans (congrFun₂ z U T)⟩

theorem defect_segre {x : σ → A} {y : τ → A} (hx : ∀ j, P.Raises u (x j)) (hy : ∀ j, P.Raises v (y j)) {s : υ → σ × τ} (onto : Surjective s)
    (small : ∀ p ≤ card υ + card σ, ∀ q ≤ card υ + card τ,
      P.defect x (fun _ => u) (g + p • u + q • v) ≤ ε ∧ P.defect y (fun _ => v) (g + p • u + q • v) ≤ ε) :
    P.defect (fun i => x (s i).1 * y (s i).2) (fun _ => u + v) g ≤ 4 ^ card υ * (loss σ 1 + loss τ 1) * ε := by
  have pos : 0 ≤ ε := (P.defect_eq hx).1.trans (small 0 (by simp) 0 (by simp)).1
  have one (u : G) : P.Raises (1 • u - u) 1 := by simp [Raises]
  let z (B Y : Finset υ) (i) := if i ∈ B then x (s i).1 * y (s i).2 else if i ∈ Y then y (s i).2 else x (s i).1
  let w (B Y : Finset υ) (i) := if i ∈ B then u + v else if i ∈ Y then v else u
  have hz (B Y i) : P.Raises (w B Y i) (z B Y i) := by unfold w z; split_ifs; exacts [(hx _).mul (hy _), hy _, hx _]
  have l₁ := loss_pos (σ := σ) 1
  have l₂ := loss_pos (σ := τ) 1
  suffices ∀ B Y, Disjoint B Y → P.defect (z B Y) (w B Y) (g + #Y • u) ≤ 2 ^ #B * ((loss σ 1 + loss τ 1) * (2 ^ card υ * ε)) by
    refine (le_of_eq_of_le (by simp [z, w]) (this univ ∅ (by simp))).trans_eq ?_
    rw [card_univ, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  intro B
  induction B using Finset.induction with
  | empty =>
    intro Y _
    have box (T : Finset υ) : ∃ p ≤ card υ, ∃ q ≤ card υ, g + #Y • u + ∑ i ∈ T, w ∅ Y i = g + p • u + q • v :=
      ⟨#(T ∪ Y), card_le_univ _, #(T ∩ Y), card_le_univ _, by
        simp only [w, notMem_empty, ite_false, sum_ite, sum_const, filter_mem_eq_inter, ← sdiff_eq_filter, ← card_sdiff_add_card]; module⟩
    rw [card_empty, pow_zero, one_mul]
    by_cases! h : ∀ j, ∃ i ∉ Y, (s i).1 = j
    · refine (P.defect_le (c := 1) (ε := ε) hx (hz _ _) (fun j => ?_) fun T n l => ?_).trans (by gcongr; linarith)
      · obtain ⟨i, n, rfl⟩ := h j
        exact ⟨i, 1, by simpa [w, n] using one u, by simp [z, n]⟩
      · obtain ⟨p, _, q, _, e⟩ := box T
        exact le_of_eq_of_le (congrArg _ (by rw [e]; module)) (small (p + n) (by omega) q (by omega)).1
    · obtain ⟨j, h⟩ := h
      refine (P.defect_le (c := 1) (ε := ε) hy (hz _ _) (fun k => ?_) fun T n l => ?_).trans (by gcongr; linarith)
      · obtain ⟨i, e⟩ := onto (j, k)
        have n : i ∈ Y := by_contra fun n => h i n (by rw [e])
        exact ⟨i, 1, by simpa [w, n] using one u, by simp [z, n, e]⟩
      · obtain ⟨p, _, q, _, e⟩ := box T
        exact le_of_eq_of_le (congrArg _ (by rw [e]; module)) (small p (by omega) (q + n) (by omega)).2
  | insert j B n ih =>
    intro Y d
    obtain ⟨m, d⟩ := disjoint_insert_left.1 d
    have := hom_mul P.deg (z := fun i => P.act (z B Y i)) (fun _ _ => P.commute ..) (fun _ => P.commute ..) (fun _ => P.commute ..) (P.commute ..)
      (hx (s j).1) (hy (s j).2) (w B Y) j (g + #Y • u)
    have e (B' Y' a c g) (h : ∀ i, z B' Y' i = update (z B Y) j a i ∧ w B' Y' i = update (w B Y) j c i) :
        hom (kos (update (fun i => P.act (z B Y i)) j (P.act a))) (strand P.deg (update (w B Y) j c) g) = .ofReal (P.defect (z B' Y') (w B' Y') g) := by
      rw [← (P.defect_eq (hz B' Y')).2, funext fun i => (h i).2]
      simp only [(h _).1, apply_update fun _ => P.act]
    rw [← map_mul, e (insert j B) Y, e B (insert j Y), e B Y, ← ENNReal.ofReal_add (P.defect_eq (hz _ _)).1 (P.defect_eq (hz _ _)).1,
      ENNReal.ofReal_le_ofReal_iff (add_nonneg (P.defect_eq (hz _ _)).1 (P.defect_eq (hz _ _)).1)] at this
    · have k := ih (insert j Y) (disjoint_insert_right.2 ⟨n, d⟩)
      rw [card_insert_of_notMem m, succ_nsmul, ← add_assoc] at k
      rw [card_insert_of_notMem n]
      linear_combination this + k + ih Y d
    all_goals intro i; by_cases h : i = j <;> simp [z, w, h, n, m]

end GradedSubspaceAction
end GaussianVarieties.Jets
