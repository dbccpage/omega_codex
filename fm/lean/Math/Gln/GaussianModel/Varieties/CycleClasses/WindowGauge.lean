import Gln.GaussianModel.Varieties.CycleClasses.KernelPairing
import Gln.GaussianModel.Varieties.CycleClasses.Tests

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

noncomputable section

namespace GaussianVarieties.Class
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function CategoryTheory Family
open Fintype (card)
open scoped GaussianVarieties.Class.Scalars GaussianCohomology.ClassSpace GaussianCohomology.CorrespondenceSpace

variable {F R : Type} {I : Type*} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {s : Stages S I}
  {o o' b : Order I} {A M E : Family X R I} {N : I → ℝ} {y : I → ClassSpace X R} {m : ℕ}

theorem defect_box (P : I → Pairing Qbar R R R) {m : ℤ} (h : ∀ a b, |a| ≤ m + margin R X → |b| ≤ m + margin R X → o fun i =>
    defect (A i) (s.axes X i).form (a • (s.axes X i).deg) * dim (M i) (b • (s.axes X i).deg) +
      defect (M i) (s.axes X i).form (b • (s.axes X i).deg) * dim (A i) (a • (s.axes X i).deg)) (q : ℤ) (l : |q| ≤ m) :
    o fun i => defect ((P i).box (A i) (M i)) (s.axes₂ X i).form (0 + q • (s.axes₂ X i).deg) := by
  obtain ⟨C, C0, H⟩ := (exists_defect_box X X R).choose_spec
  unfold margin at h
  generalize (exists_defect_box X X R).choose = n at h H
  have p (A M : X.Rep R) (z : Fin (S.width + 1) → _) (a b) := mul_nonneg (defect_nonneg A z a) (dim_nonneg M b)
  obtain ⟨ε, small, le⟩ := o.window (.Icc (-n : ℤ) n ×ˢ .Icc (-n : ℤ) n) (fun _ _ => add_nonneg (p ..) (p ..)) fun a m =>
    h (q + a.1) (q + a.2) (by simp at m; grind) (by simp at m; grind)
  simp only [zero_add]
  refine o.le (o.mul C0 small) fun i => H (boxes ..) _ (q • (s.axes X i).deg) (q • (s.axes X i).deg) _ fun a b x y => ?_
  have := le i (a, b) (by simp only [Finset.mem_product, Finset.mem_Icc, ← abs_le, x, y, and_self])
  simp only [add_smul] at this
  exact ⟨(le_add_of_nonneg_right (p ..)).trans this, (le_add_of_nonneg_left (p ..)).trans this⟩

def Usual (X : Variety Qbar) [X.Projective] (P : Pairing Qbar R R R) : Prop := ∀ x y : ClassSpace X R, ClassSpace.box P x y = x ⊠ y

variable (γ : Germs F R)

variable (X) in
structure Probe (n : ℤ) where
  P : Pairing Qbar R R R
  usual : Usual X P.symm
  A : Family X R ℕ
  w : ℕ → ℝ
  pos (i) : 0 < w i
  dim_le (j : ℤ) : ∃ C ≥ 0, ∀ i, dim (A i) (j • (axesAt X γ id i).deg) ≤ S.volAt (γ.n i) * (w i * C)
  tendsto (j : ℤ) : |j| ≤ n → Tendsto (fun i => defect (A i) (axesAt X γ id i).form (j • (axesAt X γ id i).deg) / w i / S.volAt (γ.n i)) γ.filter (𝓝 0)

namespace Probe
variable {γ} {n : ℤ} (p : Probe X γ n) {f : I → ℕ}

theorem times {g : I → ℝ} (h : o g) (g0 : ∀ i, 0 ≤ g i) (j : ℤ) :
    (o.times (p.w ∘ f)).times ((γ.stages S).comap f).vol fun i => g i * dim (p.A (f i)) (j • (axesAt X γ f i).deg) :=
  have ⟨_, C0, l⟩ := p.dim_le j
  ⟨_, ⟨_, o.mul C0 h, fun _ => le_rfl⟩, fun i => (mul_le_mul_of_nonneg_left (l (f i)) (g0 i)).trans_eq (by rw [← γ.vol_stages]; dsimp [Stages.vol]; ring)⟩

theorem defect_box {m} (l : m + margin R X ≤ n) (k : Absorbs γ o b f) {g} (r : M.RegularFrom o (g - n) (axesAt X γ f)) (s : M.SmallFrom b (g - n) (axesAt X γ f)) :
    ∀ q, |q| ≤ m → (o.times (p.w ∘ f)).times ((γ.stages S).comap f).vol fun i =>
      defect (p.P.box (p.A (f i)) (M.twist (axesAt X γ f) g i)) (((γ.stages S).comap f).axes₂ X i).form (0 + q • (((γ.stages S).comap f).axes₂ X i).deg) :=
  Class.defect_box (A := ⟨fun i => p.A (f i)⟩) (M := M.twist (axesAt X γ f) g) (fun _ => p.P) fun a c x y => Order.add _
    ⟨_, ⟨_, k (p.tendsto a (x.trans l)) (fun i => div_nonneg (div_nonneg (defect_nonneg ..) (p.pos i).le) (γ.volAt_pos S i).le) (s (c + g) (by grind)), fun _ => le_rfl⟩, fun i => by
      have := p.pos (f i); have := γ.volAt_pos S (f i)
      beta_reduce
      rw [dim_twist, ← add_smul, show ((γ.stages S).comap f).vol i = _ from γ.vol_stages (f i)]
      exact le_of_eq (by dsimp only [Function.comp_apply, axesAt, Stages.axes, id]; field)⟩
    (p.times (by simpa [add_smul] using r (c + g) (by grind)) (fun _ => defect_nonneg ..) a)

theorem gauge {N : ℕ → ℝ} (K : Kernel X (γ.stages S) N) (l : K.radius 3 + margin R X ≤ n) (l' : 0 ≤ K.tw 1 + n) :
    Gauge γ fun i M => pair p.P (K.cx i) (p.A i) (M.twist (n • (axesAt X γ id i).deg)) / (N i * p.w i) := by
  have div {o : Order (Case R X)} {u : _ → ℝ} (h : (o.times (p.w ∘ Case.stage)).times (N ∘ Case.stage) (|u ·|)) : o fun c => |u c / (N c.stage * p.w c.stage)| :=
    o.le ((o.times_iff fun _ => p.pos _).1 ((Order.times_iff _ fun _ => K.pos _).1 h)) fun _ => by rw [abs_div, abs_of_pos (mul_pos (K.pos _) (p.pos _)), div_div]
  refine ⟨fun o s => div (Order.le _ ((K.comap Case.stage).times 1 (p.times (s _ l') (fun _ => dim_nonneg ..) (K.tw 1)) fun _ => mul_nonneg (dim_nonneg ..) (dim_nonneg ..))
    fun c => (pair_le ..).trans_eq (congrArg _ (by rw [mul_comm, dim_twist, add_smul]; rfl))), fun o b k a _ s => ⟨?_, Order.le _ (Order.zero _) fun c => ?_⟩⟩
  · simp only [← add_div, ← sub_div]
    exact div (Order.le _ ((K.comap Case.stage).small_ker_toTerm (p := 0) (M := ⟨fun c => p.P.box (p.A c.stage) (c.A.twist (n • (axesAt X γ id c.stage).deg))⟩)
      (p.defect_box (M := ⟨Case.A⟩) l k (fun j l => a j (by omega)) fun j l => b.le (s j (by omega)) fun c => (le_add_of_nonneg_right (dim_nonneg ..)).trans (c.seq.dim _).ge))
      fun c => (c.seq.twist.boxRight p.P).abs_dim_syzygy_sub_add_le 0)
  · rw [← mul_div_assoc, ← pair_pow]; exact abs_nonpos_iff.2 (sub_self _)

end Probe

end GaussianVarieties.Class
