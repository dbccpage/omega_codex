import Gln.GaussianModel.SteinbergForms.Crossing.Sections.DistributiveLattice
import Gln.GaussianModel.SteinbergForms.Crossing.Depth.DirectSums
import Gln.GaussianModel.SteinbergForms.Crossing.Gauge.MeanOfNumbers
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations RankTwoForms ValuedField Filter Topology Asymptotics Lifting Piece Lin.Sub
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [NeZero n] {A : Nets (Fin 2) n} {S : Unit → A.Parts} {σ τ : (Fin 2 → ℕ) → Type} [∀ a, Finite (σ a)] [∀ a, Finite (τ a)]
  {R : Lifting.Rep K A.degrees σ} {R' : Lifting.Rep K A.degrees τ} {c : K.Map Unit Unit} {Λ : Type} {l : Filter Λ} {u v w : Λ → ℝ}
set_option linter.unusedSectionVars false

variable (R) in
abbrev copies (k : ℕ) : Lifting.Rep K A.degrees fun a => Fin k × σ a :=
  ⟨fun a b s => (R.act a b s).right _, fun h k => by ext; simp [R.act_add h k], fun h k => by ext; simp [R.act_mul h k]⟩

variable (R R') in
abbrev both : Lifting.Rep K A.degrees fun a => σ a ⊕ τ a :=
  ⟨fun a b s => (R.act a b s).prod (R'.act a b s), fun h k => by ext _ (_ | _) <;> simp [R.act_add h k, R'.act_add h k],
    fun h k => by ext _ (_ | _) <;> simp [R.act_mul h k, R'.act_mul h k]⟩

theorem stable_copies {V} (h : R.Stable V) (k) : (copies R k).Stable fun a => (V a).right _ :=
  ⟨fun s m => mem_right.2 fun i => by simpa using h.mem s (mem_right.1 m i), fun m => funext fun i => by simpa using congrFun (h.one (mem_right.1 m i.1)) i.2⟩

variable (R S c) in
structure Scalar : Prop where
  small : ∃ δ > 0, ∀ (ι : Type) [Finite ι] (M : K.Mod ι), (diag ι c).act M ≤ twist δ M
  on : On ∅ c.graph
  eq (a) : R.act a a (S ()).ϖ = (diag _ c).comp (R.act a a 1)
  integral {a b s} : s ∈ A.hom a b → (R.act a b s).act (ball 0) ≤ ball 0

namespace Scalar
variable (h : Scalar S R c)
include h

theorem adic : R.IsAdic S := ⟨⟨fun _ => h.small.imp fun _ k => ⟨k.1, fun a M => by rw [h.eq, act_comp]; exact k.2 ..⟩⟩, h.integral⟩

theorem copies (k) : Scalar S (copies R k) c := ⟨h.small, h.on, fun a => by ext; simp [h.eq, diag_apply], fun m => by
  rw [← ball_right, ← ball_right, Lin.Map.act, GaussianFoundations.Hom.onMap_right, Lin.Map.image_right]; gcongr; exact h.integral m⟩

theorem both (k : Scalar S R' c) : Scalar S (both R R') c := ⟨h.small, h.on, fun a => by ext _ (_ | _) <;> simp [h.eq, k.eq, diag_apply], fun m => by
  rw [← ball_prod, ← ball_prod, Lin.Map.act, GaussianFoundations.Hom.onMap_prod, Lin.Map.image_prod]; gcongr; exacts [h.integral m, k.integral m]⟩
end Scalar

abbrev comp {M N Q : Piece K S} (ψ : N.Hom Q) (φ : M.Hom N) : M.Hom Q := ⟨fun a => (ψ.app a).comp (φ.app a),
  fun a _ _ x s m => (congrArg (ψ.app _) (φ.comm s m)).trans (ψ.comm s (φ.le a (mem_image.2 ⟨x, m, rfl⟩))),
    fun a => (Lin.Map.image_comp ..).trans_le ((Lin.Map.image_mono _ (φ.le a)).trans (ψ.le a))⟩

variable {M N P Q Q' : Λ → Piece K S}

theorem like_comp (φ : ∀ j, (M j).Hom (Q j)) (p : ∀ j, (P j).Hom (M j)) (h : ∀ a, Below l u (M · |>.V a) fun j => (p j).image.V a ⊔ (φ j).kernel.V a) :
    Like (S := fun _ => S) l u (fun j => (comp (φ j) (p j)).image) fun j => (φ j).image :=
  like_of_near (M := fun j => (φ j).image) _ fun a => .of_abs_le (h a) fun j => by
    rw [abs_dist, dist_eq_excess_add_excess, Lin.Map.image_comp, excess_eq_zero₂.2 (Lin.Map.image_mono _ ((p j).le a)), zero_add]
    exact (excess_mono₃ le_rfl ((Lin.Map.image_sup ..).trans_le (sup_le le_rfl ((image_le_iff.2 inf_le_right).trans bot_le)))).trans (Lin.Map.excess_image_le₄ ..)

variable (l u v M N) in
structure Scaled : Prop where
  rank (a) : Tendsto (fun j => rk ((M j).V a) / u j - rk ((N j).V a) / v j) l (𝓝 0)
  regular {W ν} {F : Nets.Functional S ν W} : Regular (S := fun _ => S) l u M → F.IsLong → Regular (S := fun _ => S) l v N
  number {W ν} {F : Nets.Functional S ν W} : Regular (S := fun _ => S) l u M → F.IsLong → Tendsto (fun j => (M j).number F / u j - (N j).number F / v j) l (𝓝 0)

theorem Scaled.trans (h : Scaled l u v M N) (k : Scaled l v w N P) : Scaled l u w M P :=
  ⟨fun a => by simpa using (h.rank a).add (k.rank a), fun r long => k.regular (h.regular r long) long,
    fun r long => by simpa using (h.number r long).add (k.number (h.regular r long) long)⟩

theorem Scaled.of_like (h : Like (S := fun _ => S) l u M N) : Scaled l u u M N :=
  ⟨fun a => by simpa only [sub_div] using (h.rank a).tendsto_div_nhds_zero, fun r _ => h.symm.regular r,
    fun {_ _ F} r long => by simpa only [sub_div] using (h.number (F := fun _ => F) (h.symm.regular r) fun _ => long).tendsto_div_nhds_zero⟩

theorem scaled_copies (M : Λ → Piece K S) (k : Λ → ℕ) (adic : ∀ j, (copies (M j).R (k j)).IsAdic S) (pos : ∀ j, 0 < u j) :
    Scaled l (fun j => u j / k j) u M fun j => ⟨adic j, stable_copies (M j).stable (k j)⟩ := by
  let N (j) : Piece K S := ⟨adic j, stable_copies (M j).stable (k j)⟩
  let e (j) (i : Fin (k j)) (a) : Mat ((M j).σ a) (Fin (k j) × (M j).σ a) := .of fun v p => if p.1 = i then v p.2 else 0
  let φ (j i) : (M j).Hom (N j) := ⟨fun a => .ofMat (e j i a), fun _ _ _ _ _ _ => funext fun p => by by_cases h : p.1 = i <;> simp [N, e, h, ← Pi.zero_def],
    fun a => image_le_iff.2 fun x m => mem_preimage.2 (mem_right.2 fun p => by by_cases h : p = i <;> simp [e, h, m, ← Pi.zero_def])⟩
  have all (j) : span (φ j) = N j := by
    have : (span (φ j)).V = (N j).V := funext fun a => le_antisymm (Finset.sup_le (s := .univ) fun i _ => (φ j i).le a) fun x m => by
      rw [show x = ∑ i, (φ j i).app a (fun p => x (i, p)) by ext; simp [φ, e]]
      exact sum_mem fun i k => Finset.le_sup (f := fun i => ((φ j i).app a).image ((M j).V a)) k (mem_image.2 ⟨_, mem_right.1 m i, rfl⟩)
    simp only [Piece.span, N]; congr 1
  have free (j s a i) (h : i ∉ s) : (M j).V a ⊓ ((φ j i).app a).preimage ((span (φ j) s).V a) = ⊥ := bot_unique fun x m => by
    have : (span (φ j) s).V a ≤ (⊥ : K.Sub ((M j).σ a)).comap (.pull (i, ·)) :=
      Finset.sup_le fun p m => image_le_iff.2 fun _ _ => by simp [φ, e, (ne_of_mem_of_not_mem m h).symm, ← Pi.zero_def]
    simpa [φ, e] using this (mem_preimage.1 m.2)
  have small (r : Regular (S := fun _ => S) l (fun j => u j / k j) M) (W) : Tendsto (fun j => k j * (M j).defect W / u j) l (𝓝 0) :=
    (r W).tendsto_div_nhds_zero.congr fun j => by rw [div_div_eq_mul_div, mul_comm]
  refine ⟨fun a => by simp [div_div_eq_mul_div, mul_comm, tendsto_const_nhds], fun {V _ F} r long W => ?_, fun {W _ F} r long => ?_⟩
  · obtain ⟨C, h⟩ := exists_copies (n := n) (W := V)
    exact ((isLittleO_iff_tendsto fun j e => ((pos j).ne' e).elim).2 (small r W)).of_abs_le fun j => (abs_of_nonneg (defect_nonneg ..)).trans_le
      (by simpa only [all, Fintype.card_fin] using (h (φ j) long (fun _ _ => (act_ofMat ..).trans_le (map_ball_le ..)) (free j)).1 W)
  obtain ⟨C, h⟩ := exists_copies (n := n) (W := W)
  refine squeeze_zero_norm (fun j => ?_) (mul_zero (C : ℝ) ▸ (small r C).const_mul (C : ℝ))
  have := (h (φ j) long (fun _ _ => (act_ofMat ..).trans_le (map_ball_le ..)) (free j)).2
  rw [all, Fintype.card_fin] at this
  rw [div_div_eq_mul_div, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos (pos j), abs_sub_comm, mul_comm, ← mul_div_assoc, mul_left_comm]
  exact div_le_div_of_nonneg_right this (pos j).le

theorem exists_kernel_eq_right_and_scaled (h : ∀ j, Scalar S (M j).R c) (φ : ∀ j, (M j).Hom (Q j)) (k : Λ → ℕ) (pos : ∀ j, 0 < u j) :
    ∃ (P : Λ → Piece K S) (ψ : ∀ j, Piece.Hom ⟨((h j).copies (k j)).adic, stable_copies (M j).stable (k j)⟩ (P j)),
      (∀ j a, (ψ j).kernel.V a = ((φ j).kernel.V a).right _) ∧ Scaled l (fun j => u j / k j) u (φ · |>.image) (ψ · |>.image) := by
  choose R π adic comm eq ker using fun j => (φ j).kernel.exists_quot
  let P (j) : Piece K S := ⟨adic j, (M j).stable.image ((comm j).mono le_top)⟩
  have s (j) : Scalar S (R j) c := ⟨(h j).small, (h j).on, fun a => by
    rw [eq, eq, ← Lin.Map.comp_assoc, ← Filling.diag_comm (On.indep_compl (h j).on (by simpa using on_univ _)).symm, Lin.Map.comp_assoc]; exact congrArg _ ((h j).eq a), (adic j).integral⟩
  refine ⟨fun j => ⟨((s j).copies (k j)).adic, stable_copies (P j).stable (k j)⟩, fun j => ⟨fun a => (π j a).right _,
    fun a b t x m _ => funext fun p => by simpa using congrFun (comm j (x := fun q => x (p.1, q)) m (by simp)) p.2, fun a => (Lin.Map.image_right ..).le⟩, fun j a => ?_,
    (Scaled.of_like (like_of_kernels (P := P) φ (fun j => ⟨π j, (comm j).mono le_top, fun _ => le_rfl⟩) fun a => ?_)).trans
      ((scaled_copies P k (fun j => ((s j).copies _).adic) pos).trans (.of_like (.symm (like_of_near _ fun a => by simp [Lin.Map.image_right, P]))))⟩
  · have e : (M j).V a ⊓ (π j a).ker = (φ j).kernel.V a := (congrArg _ (ker j a).1).trans (inf_eq_right.2 inf_le_left)
    rw [← e]; ext; simp [forall_and, funext_iff]
  · exact (isLittleO_zero ..).congr_left fun j => (dist_eq_zero.2 ((congrArg _ (ker j a).1).trans (inf_eq_right.2 inf_le_left)).symm).symm

end SteinbergForms.Sections
