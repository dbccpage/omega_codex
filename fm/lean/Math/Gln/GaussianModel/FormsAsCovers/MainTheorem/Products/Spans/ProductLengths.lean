import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.BundleTensorProduct

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory RamanujanBound Fintype

structure Weights where
  α : Type
  [finite : Fintype α]
  w : α → ℝ
  k : α → ℕ

attribute [instance] Weights.finite

namespace Weights
variable (φ ψ : Weights) {q : ℕ} {c c' N N' : ℝ}

def sum (f : ℕ → ℝ) : ℝ := ∑ i, φ.w i * f (φ.k i)
def one : Weights := ⟨Unit, 1, 0⟩
def step (a b : ℝ) (t : ℕ) : Weights := ⟨Bool, (cond · a b), (cond · 0 t)⟩
def comp : Weights := ⟨ψ.α × φ.α, fun i => ψ.w i.1 * φ.w i.2, fun i => ψ.k i.1 + φ.k i.2⟩

@[simp] theorem sum_one (f) : one.sum f = f 0 := by simp [sum, one]
@[simp] theorem sum_step (a b t f) : (step a b t).sum f = a * f 0 + b * f t := by simp [sum, step]
theorem sum_comp (f) : (φ.comp ψ).sum f = ψ.sum fun i => φ.sum fun j => f (i + j) := by simp [sum, comp, sum_prod_type, Finset.mul_sum, mul_assoc]

structure HasBoundedMoments₂ (q : ℕ) (c N : ℝ) : Prop where
  nonneg : 0 ≤ N
  upper (j : ℕ) : |φ.sum fun k => (k / q) ^ j| ≤ c ^ j * (c * N)
  lower : N ≤ c * φ.sum fun _ => 1

variable {φ ψ} in
theorem HasBoundedMoments₂.comp (h : φ.HasBoundedMoments₂ q c N) (k : ψ.HasBoundedMoments₂ q c' N') (u : 2 ≤ c) (v : 2 ≤ c') : (φ.comp ψ).HasBoundedMoments₂ q (c' * c) (N' * N) := by
  obtain ⟨_, upper, lower⟩ := h; obtain ⟨_, upper', lower'⟩ := k
  refine ⟨by positivity, fun j => ?_, (mul_le_mul lower' lower ‹_› (le_trans ‹_› lower')).trans_eq (by rw [sum_comp]; simp only [sum, ← Finset.sum_mul]; ring)⟩
  have : (φ.comp ψ).sum (fun k => (k / q) ^ j) = ∑ m ∈ .range (j + 1), ψ.sum (fun k => (k / q) ^ m) * φ.sum (fun k => (k / q) ^ (j - m)) * j.choose m := by
    rw [sum_comp]; simp only [sum, sum_mul_sum]; simp only [Finset.mul_sum]; simp only [← sum_prod_type', Finset.sum_mul]
    rw [Finset.sum_comm]; exact sum_congr _ _ fun i => by simp only [Nat.cast_add, add_div, add_pow, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  grw [this, Finset.abs_sum_le_sum_abs, ← pow_le_pow_left₀ (by positivity) (show c' + c ≤ c' * c by nlinarith) j, add_pow, Finset.sum_mul]
  exact Finset.sum_le_sum fun m _ => by rw [abs_mul, abs_mul, Nat.abs_cast]; grw [upper, upper']; linarith

end Weights

variable {G B S R α β μ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [BigLength R]
  {r t A W W' : ℕ} {C : AddSubmonoid G} [Fintype α] [Fintype β] [Fintype μ] {z : Coords 𝒜 C r} {F F' : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜 (ModuleCat.{0} R)} {φ ψ : Weights}

theorem elength_pi (V : ModuleCat.{0} R) : elen (ModuleCat.of R (α → V)) = card α * elen V := by
  simpa [objectLength_biproduct] using (objectLength_congr (ModuleCat.biproductIsoPi fun _ : α => V)).symm

theorem exactLength_shortExact {U V X : ModuleCat.{0} R} {f : U →ₗ[R] V} {g : V →ₗ[R] X} (a : Function.Injective f) (b : Function.Exact f g) (c : Function.Surjective g) : elen V = elen U + elen X :=
  BigLength.elength_add _ (ModuleCat.shortComplex_shortExact (.moduleCatMk f g b.linearMap_comp_eq_zero) b a c)

structure Counts (z : Coords 𝒜 C r) (F : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜 (ModuleCat.{0} R)) (W : ℕ) (φ : Weights) : Prop where
  finite {M : GrMod 𝒜 (ModuleCat.{0} R)} : (∀ a, elen (M.obj a) ≠ ⊤) → ∀ a, elen ((F.obj M).obj a) ≠ ⊤
  eq {M : GrMod 𝒜 (ModuleCat.{0} R)} {a b : G} : (∀ a, elen (M.obj a) ≠ ⊤) → z.From M a → b - (a + (3 * (r + 1) * W) • z.h) ∈ C →
    (elen ((F.obj M).obj b)).toReal = φ.sum fun k => (elen (M.obj (b + k • z.h))).toReal

theorem Counts.id : Counts (R := R) z (𝟭 _) W .one := ⟨_root_.id, fun _ _ _ => by simp⟩

theorem Counts.comp {c : _ → _ → Matrix μ μ _} (L : Local z F W c) (h : Counts z F W φ) (k : Counts z F' W' ψ) : Counts z (F ⋙ F') (W + W') (φ.comp ψ) :=
  ⟨fun f => k.finite (h.finite f), fun f reg m => (k.eq (h.finite f) (L.regular reg reg) (z.up m 0)).trans <| by
    rw [Weights.sum_comp]; congr 1 with i; rw [h.eq f reg (z.up m (3 * (r + 1) * W' + i))]; simp only [add_smul, add_assoc]⟩

variable [DecidableEq α] [DecidableEq β] {x : Matrix β α (Pol r)}

theorem Splitting.counts_ker (P : Splitting μ x t W W) (pos : 0 < W) : Counts z (z.matrixKernelFunctor R x (t • z.h)) W (.step (card α) (-card β) t) := by
  have fin {M : GrMod 𝒜 (ModuleCat.{0} R)} (f : ∀ a, elen (M.obj a) ≠ ⊤) (a) : elen (((z.matrixKernelFunctor R x (t • z.h)).obj M).obj a) ≠ ⊤ :=
    (ENNReal.add_ne_top.1 ((exactLength_shortExact (U := ((z.matrixKernelFunctor R x (t • z.h)).obj M).obj a) (V := .of R (α → M.obj a)) (X := .of R _) Subtype.val_injective (LinearMap.exact_subtype_mkQ _)
      (Submodule.mkQ_surjective _)).symm.trans_ne ((elength_pi (α := α) (M.obj a)).trans_ne (ENNReal.mul_ne_top (by simp) (f a))))).1
  refine ⟨fin, fun {M a b} f h m => ?_⟩
  obtain ⟨V, e⟩ := Nat.exists_eq_add_one.2 pos
  have := congrArg ENNReal.toReal <| exactLength_shortExact (U := ((z.matrixKernelFunctor R x (t • z.h)).obj M).obj b) Subtype.val_injective (LinearMap.exact_subtype_ker_map ((z.mat M x (t • z.h)).app b (b + t • z.h))) <|
    Coords.From.onto (M := power M β) (fun _ m => (h m).power) (D := W + W) (z.up m ((r + 1) * V + 1 + t) (by rw [e]; module)) (LinearMap.range _) fun i c _ w =>
      ⟨(z.mat M (P.γ i) 0).app c b w, by rw [z.mat_mat' P.hx rfl, P.right, z.mat_scalar]⟩
  rw [elength_pi, elength_pi, ENNReal.toReal_add (fin f b) (ENNReal.mul_ne_top (by simp) (f _))] at this
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Weights.sum_step, zero_smul, add_zero] at this ⊢; linarith

theorem Splitting.counts_coker (P : Splitting μ x t A W') : Counts z (z.cokerF R x.transpose (t • z.h) ⋙ GrMod.twistF 𝒜 _ (t • z.h)) W (.step (-card β) (card α) t) := by
  have fin {M : GrMod 𝒜 (ModuleCat.{0} R)} (f : ∀ a, elen (M.obj a) ≠ ⊤) (a) : elen (((z.cokerF R x.transpose (t • z.h)).obj M).obj a) ≠ ⊤ :=
    (ENNReal.add_ne_top.1 ((exactLength_shortExact (X := ((z.cokerF R x.transpose (t • z.h)).obj M).obj a) (V := .of R (α → M.obj a)) (U := .of R _) Subtype.val_injective (LinearMap.exact_subtype_mkQ _)
      (Submodule.mkQ_surjective _)).symm.trans_ne ((elength_pi (α := α) (M.obj a)).trans_ne (ENNReal.mul_ne_top (by simp) (f a))))).2
  refine ⟨fun f _ => fin f _, fun {M a b} f h m => ?_⟩
  have := congrArg ENNReal.toReal <| exactLength_shortExact (X := ((z.cokerF R x.transpose (t • z.h)).obj M).obj (b + t • z.h)) (f := (z.mat M x.transpose (t • z.h)).app b (b + t • z.h))
    ((injective_iff_map_eq_zero _).2 fun v o => Coords.From.injective (M := power M β) (fun _ m => (h m).power) (z.up m (3 * (r + 1) * W)) (P.kills R z _ o))
    (LinearMap.exact_iff.2 ((Submodule.ker_mkQ _).trans (Slide.range_apply _ rfl))) (Submodule.mkQ_surjective _)
  rw [elength_pi, elength_pi, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (f _)) (fin f _)] at this
  change (elen (((z.cokerF R x.transpose (t • z.h)).obj M).obj (b + t • z.h))).toReal = _
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Weights.sum_step, zero_smul, add_zero] at this ⊢; linarith

end FormsAsCovers.Summit.Products.Spans
