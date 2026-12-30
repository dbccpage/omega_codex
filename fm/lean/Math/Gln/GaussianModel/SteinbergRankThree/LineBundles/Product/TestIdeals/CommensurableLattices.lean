import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.SaturatedSums

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass Lam Curves Filter

variable [Datum] {K : Lin} [Tensor K] [RankTwoForms.ValuedField K] {V V' I : Type} [AddCommGroup V] [Module (Bop K)ᵐᵒᵖ V] [AddCommGroup V'] [Module (Bop K)ᵐᵒᵖ V']

theorem mem_span_iff_eventually {N : Submodule (UnitBallSubring₆ K) V} {x} : x ∈ Submodule.span (Bop K)ᵐᵒᵖ (N : Set V) ↔ ∀ᶠ t in atTop, mulPower K V t x ∈ N := by
  rw [mem_span_iff_deep]
  refine ⟨fun ⟨s, m⟩ => (eventually_ge_atTop (-s)).mono fun t l => deep_le (neg_le_iff_add_nonneg.1 l) (deep_deep t s N ▸ ⟨x, m, rfl⟩), fun h => ?_⟩
  obtain ⟨t, m⟩ := h.exists
  obtain ⟨y, m, e⟩ : mulPower K V t x ∈ deep t (deep (-t) N) := by simpa
  exact ⟨_, mulPower_injective t e ▸ m⟩

namespace Pieces
section

variable {M : Weights} {φ : M.S →+* Module.End (UnitBallSubring₆ K) V} {A B C : Pieces φ}

def Within (A B : Pieces φ) : Prop := ∃ t, ∀ a, deep t (A.obj a) ≤ B.obj a

theorem Within.of_le (h : A ≤ B) : A.Within B := ⟨0, fun a => (deep_zero _).trans_le (h a)⟩
theorem Within.trans : A.Within B → B.Within C → A.Within C := fun ⟨t, h⟩ ⟨s, k⟩ => ⟨s + t, fun a => by grw [← deep_deep, h, k]⟩
theorem Within.exists_nat : A.Within B → ∃ n : ℕ, ∀ a, deep n (A.obj a) ≤ B.obj a := fun ⟨t, h⟩ => ⟨_, fun a => (deep_mono (Nat.le_ceil t) le_rfl).trans (h a)⟩

@[reducible] def span (A : Pieces φ) : Pieces φ := ⟨fun a => (Submodule.span (Bop K)ᵐᵒᵖ (A.obj a : Set V)).restrictScalars _, fun k m =>
  mem_span_iff_eventually.2 ((mem_span_iff_eventually.1 m).mono fun _ m => Set.mem_of_eq_of_mem (integral_linear_map_smul_operator (φ _) _ _).symm (A.act_mem k m))⟩

theorem Within.span_le : A.Within B → A.span ≤ B.span := fun ⟨_, h⟩ a => Submodule.span_le.2 fun _ m => mem_span_iff_deep.2 ⟨_, deep_le_iff.1 (h a) m⟩

theorem Exact.span (h : A.Exact) : A.span.Exact := fun a μ _ s n x m e => by
  obtain ⟨t, m⟩ := (eventually_all.2 fun S => mem_span_iff_eventually.1 (m S)).exists
  have c (u : (Bop K)ᵐᵒᵖ) (x) : kos (fun c => φ (s c)) (u • x) = u • kos (fun c => φ (s c)) x := funext fun S => by
    simp only [kos, Pi.smul_apply, integral_linear_map_smul_operator, Finset.smul_sum, smul_comm u]
  obtain ⟨y, k, d⟩ := h a μ s n (MulOpposite.op (Bop.power K t).1 • x) m (by rw [c, e, smul_zero])
  exact ⟨MulOpposite.op (Bop.power K t)⁻¹.1 • y, fun S => Submodule.smul_mem (.span (Bop K)ᵐᵒᵖ _) _ (Submodule.subset_span (k S)),
    by rw [c, d, smul_smul, ← MulOpposite.op_mul, Units.mul_inv]; exact one_smul ..⟩

theorem Exact.mem (h : A.Exact) (k : B.Exact) (l : B ≤ A) {a μ : M.nef} {n} {s : Fin n → M.S} (e : M.IsNet μ s) {x} (m : x ∈ A.obj a)
    (u : ∀ c, φ (s c) x ∈ B.obj (a + μ)) : x ∈ B.obj a := by
  simpa using (h a μ s e).mem (k a μ s e) (fun _ _ m => l _ m) (fun _ _ => (Commute.all ..).map φ) (x := x) (by simpa) (by simpa)

end

variable [TatePeriod] [Fintype I] {φ : (weights I).S →+* Module.End (UnitBallSubring₆ K) V} {φ' : (weights I).S →+* Module.End (UnitBallSubring₆ K) V'} {A B : Pieces φ} {e : ℕ}
  (ρ : State (weights I) (UnitBallSubring₆ K) e)

namespace Lattices

variable (h : A.Lattices)
include h

theorem map {f} (i : A.Intertwines φ' f) (k : ∀ a, ∀ x ∈ A.obj a, f x = 0 → x = 0) : (A.map i).Lattices :=
  ⟨h.toFlat.map i k, fun a => (h.isLat a).map f, fun n a => (map_deep f ..).symm.trans (congrArg _ (h.deep n a))⟩

theorem rank_map {f} (i : A.Intertwines φ' f) (k : ∀ a, ∀ x ∈ A.obj a, f x = 0 → x = 0) : (A.map i).rank ρ = A.rank ρ :=
  h.size_map i k ρ (constant_nonneg 1) (zero_sub_negConstWeight 1)

theorem inf_span (s : A.Saturates B) (k : B.Lattices) : A ⊓ B.span ≤ B := fun a x m => by
  obtain ⟨n, u⟩ := (mem_span_iff_eventually.1 m.2).natCast_atTop.exists
  obtain ⟨y, m, e⟩ := (k.deep n a).ge (s.inf_le (constant_nonneg n) ((sub_add_cancel_right ..).trans (neg_neg _)) ⟨(h.deep n a).le ⟨x, m.1, rfl⟩, u⟩)
  exact mulPower_injective _ e ▸ m

theorem good_modulo (k : B.Exact) (l : B ≤ A) (w : A.Within B) : (A.modulo B).Good := by
  obtain ⟨n, w⟩ := w.exists_nat
  obtain ⟨f, g⟩ := h.near (constant_nonneg n) (zero_sub_negConstWeight n)
  simp only [← h.deep, zero_add] at f g
  refine (presents_modulo ..).good h.exact k l ⟨fun a => ne_top_of_le_ne_top (f a) (relLength_mono le_rfl (w a)), fun a μ m k =>
    (g a μ m k).imp fun _ l => l.mono fun _ => (realLength_mono le_rfl (w _) (f _)).trans⟩ ⟨n, fun a b e => ?_⟩
  obtain rfl : a = uniformizerPowWeight I (n • 3) + b := Subtype.ext <| by
    rw [map_nsmul] at e ⊢; exact (sub_sub_cancel b.1 a).symm.trans (by rw [e, sub_eq_neg_add, ← smul_neg]; rfl)
  exact (h.deep ..).ge.trans ((deep_mono (Nat.cast_le.2 (Nat.le_mul_of_pos_right _ three_pos)) le_rfl).trans (w b))

theorem rank_le_of_le (k : B.Lattices) (l : A ≤ B) (w : B.Within A) : A.rank ρ ≤ B.rank ρ := by
  obtain ⟨n, u⟩ := w.exists_nat
  have (m : ℕ) : m * A.rank ρ ≤ (m + n : ℕ) * B.rank ρ := by
    have p (C : Pieces φ) n : Presents (C.mod.quot (uniformizerPowWeight I n) 0) C (C.shift (uniformizerPowWeight I n)) := by
      convert C.presents_quot (constant_nonneg n) (zero_sub_negConstWeight n) using 1; ext : 2; simp
    have g {C : Pieces φ} (c : C.Lattices) n := c.mod.good (constant_nonneg n) (zero_sub_negConstWeight n)
    have s : (A.shift (uniformizerPowWeight I m)).Lattices := by
      convert h.map (φ' := φ) (f := mulPower K V m) (fun _ _ _ _ => (integral_linear_map_smul_operator ..).symm) fun _ _ _ => (map_eq_zero_iff _ (mulPower_injective _)).1 using 1
      exact Pieces.ext (funext fun a => (h.deep m a).symm)
    have a : A.shift (uniformizerPowWeight I m) ≤ A := fun a => (h.deep m a).ge.trans (deep_le m.cast_nonneg)
    have b : B.shift (uniformizerPowWeight I (m + n)) ≤ A.shift (uniformizerPowWeight I m) := fun a => by
      change B.obj _ ≤ A.obj _; grw [← h.deep, ← k.deep, Nat.cast_add, ← deep_deep, u]
    have x := k.good_modulo h.exact l w
    have y := k.good_modulo s.exact (a.trans l) (w.trans ⟨m, fun a => (h.deep m a).le⟩)
    have z := s.good_modulo (k.exact.shift _) b ((Within.of_le (a.trans l)).trans ⟨_, fun a => (k.deep _ a).le⟩)
    have := (p A m).size_add (presents_modulo B _) (presents_modulo ..) a l ρ (g h m) y x
    have := (presents_modulo ..).size_add (p B _) (presents_modulo ..) b (a.trans l) ρ z (g k _) y
    rw [rank, rank, ← h.size_mod_quot_uniformizerPowWeight, ← k.size_mod_quot_uniformizerPowWeight]
    linarith [ρ.size_nonneg x, ρ.size_nonneg z]
  refine le_of_not_gt fun c => ?_
  obtain ⟨m, l⟩ := exists_lt_nsmul (sub_pos.2 c) (n * B.rank ρ)
  have := this m
  rw [nsmul_eq_mul] at l; push_cast at this; linarith

theorem rank_le (k : B.Lattices) (l : A.Within B) (w : B.Within A) : A.rank ρ ≤ B.rank ρ := by
  obtain ⟨t, l⟩ := l
  have i : A.Intertwines φ (mulPower K V t) := fun _ _ _ _ => (integral_linear_map_smul_operator ..).symm
  have j a x (_ : x ∈ A.obj a) := (map_eq_zero_iff (x := x) _ (mulPower_injective (K := K) t)).1
  exact (h.rank_map ρ i j).ge.trans ((h.map i j).rank_le_of_le ρ k l (w.trans ⟨t, fun _ => le_rfl⟩))

theorem rank_eq (k : B.Lattices) (l : A.Within B) (w : B.Within A) : A.rank ρ = B.rank ρ := (h.rank_le ρ k l w).antisymm (k.rank_le ρ h w l)

end Lattices
end Pieces
end SteinbergRankThree.Bundles
