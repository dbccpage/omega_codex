import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.LimitValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.MixedRelation

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Middle
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Submodule FormsAsCovers.Summit.Robustness.Bridge
open Grand.Variety (Consts)
open QuaternionForms (Gauge)
open Set (Icc)
open scoped ENNReal NNReal Grand.Volume

section
variable {R Λ β : Type} [Blur.Sections R] [Ring Λ] {A : β → Ambient R Λ} (U W : ∀ b, Submodule Λ (A b).V)

theorem im_sum (x) : (Ambient.sum A).im x (pi .univ U) = pi .univ fun b => (A b).im x (U b) := SetLike.coe_injective (Set.piMap_image_univ_pi (fun b => (A b).act x) (U · ))

theorem comap_sum (x) : (pi .univ U).comap ((Ambient.sum A).act x) = pi .univ fun b => (U b).comap ((A b).act x) := rfl

theorem inf_sum : pi .univ U ⊓ pi .univ W = pi .univ fun b => U b ⊓ W b := SetLike.coe_injective Set.pi_inter_distrib.symm

theorem sup_sum [Finite β] : pi .univ U ⊔ pi .univ W = pi .univ fun b => U b ⊔ W b := by classical simp only [← iSup_map_single, Submodule.map_sup, iSup_sup_eq]

theorem defect_sum [Fintype β] (G : Gauge Λ) (x y t) : G ((Ambient.sum A).im x ((Ambient.sum A).Γ t ⊓ (pi .univ U).comap ((Ambient.sum A).act y))) (pi .univ W) =
    ∑ b, G ((A b).im x ((A b).Γ t ⊓ (U b).comap ((A b).act y))) (W b) := by rw [comap_sum, inf_sum, im_sum, G.pi]

theorem coker_sum [Fintype β] (G : Gauge Λ) (y t) : G ((Ambient.sum A).Γ t) ((Ambient.sum A).Γ t ⊓ (pi .univ U).comap ((Ambient.sum A).act y) ⊔ pi .univ W) =
    ∑ b, G ((A b).Γ t) ((A b).Γ t ⊓ (U b).comap ((A b).act y) ⊔ W b) := by rw [comap_sum, inf_sum, sup_sum, G.pi]

theorem total_sum [Fintype β] (G : Gauge Λ) (y t) : G ((Ambient.sum A).Γ t) (pi .univ W ⊔ (Ambient.sum A).Γ t ⊓ (pi .univ U).comap ((Ambient.sum A).act y)) =
    ∑ b, G ((A b).Γ t) (W b ⊔ (A b).Γ t ⊓ (U b).comap ((A b).act y)) := by rw [comap_sum, inf_sum, sup_sum, G.pi]

theorem single_sum [Fintype β] (U' : ∀ b, Submodule Λ (A b).V) (G : Gauge Λ) (y t) :
    G (pi .univ W ⊓ ((Ambient.sum A).Γ t ⊓ (pi .univ U).comap ((Ambient.sum A).act y))) ((Ambient.sum A).Γ t ⊓ (pi .univ U').comap ((Ambient.sum A).act y)) =
    ∑ b, G (W b ⊓ ((A b).Γ t ⊓ (U b).comap ((A b).act y))) ((A b).Γ t ⊓ (U' b).comap ((A b).act y)) := by rw [comap_sum, comap_sum, inf_sum, inf_sum, inf_sum, G.pi]

theorem down_stable {A : Ambient R Λ} {G Y 𝒢 m Z t} (V : A.Values t) (h : A.IsThick G Y 𝒢 m Z) (x) : ∀ ξ ∈ V.down (Z t), V.const x ξ ∈ V.down (Z t) := by
  rintro _ ⟨ξ, i, rfl⟩; exact ⟨_, h.1.1.2 (a := t) (b := t) (by simpa [sections] using Blur.const_mem x.2) ξ.1 i, (V.comm x ξ).symm⟩

theorem down_sum {t} (V : ∀ b, (A b).Values t) (b) : ∀ ξ ∈ (Ambient.Values.sum V).down (pi .univ U), ξ b ∈ (V b).down (U b) := by
  rintro _ ⟨ξ, m, rfl⟩; exact ⟨_, m b trivial, rfl⟩

theorem rest_times {k} (P : Formal R k) (M) (G : Gauge Λ) (κ A π t) : P.rest M (times G κ) A π t = κ * P.rest M G A π t := rfl

theorem len_mono {K : Type} [OpField K] {d} [NeZero d] (X : Blur.True.Polarised K Unit d) {a b : ℚ} (l : a ≤ b) : X.geometry.G (X.geometry.Γ a) ⊥ ≤ X.geometry.G (X.geometry.Γ b) ⊥ := by
  have := X.tower.v_pos; rw [Models.len_Γ, Models.len_Γ]; gcongr

variable {K : Type} [OpField K] {d k : ℕ} {X : Blur.True.Polarised K Unit d} {M : Presentation X.Lim Λ k} {G : Gauge Λ} {𝓓 : Finset ℚ} {u : ℚ} (κ : ℝ≥0)

theorem mass_times (P : Formal X.Lim k) : P.mass M (times G κ) 𝓓 = κ * P.mass M G 𝓓 := by simp only [Formal.mass, len_times, Finset.mul_sum]

theorem taut_times {σ} (h : IsTaut M G 𝓓 u σ) : IsTaut M (times G κ) 𝓓 u (κ * σ ·) := fun _ _ f a b => by
  simp only [mass_times, ← mul_sub, abs_mul, κ.abs_eq]; linear_combination (κ : ℝ) * h f a b

theorem bracket_times {σ} (h : IsBracket M G 𝓓 u σ) (pos : κ ≠ 0) : IsBracket M (times G κ) 𝓓 u fun i P => κ * σ i P :=
  ⟨fun a i => by linear_combination (κ : ℝ) * h.ext a i, fun a b e i => by rw [h.prod a b e, mul_add],
    fun f a b i => by simp only [mass_times]; linear_combination (κ : ℝ) * h.near f a b i,
    fun f a b z i => by simp only [mass_times]; linear_combination (κ : ℝ) * h.quot f a b (by simpa [len_times, pos] using z) i⟩
end

theorem scale_le {ν : ℕ} {μ δ ε : ℝ} {r : ℝ≥0} {x y : ℝ≥0∞} (pμ : 0 < μ) (pos : 0 < ν) (small : 4 * δ ≤ ε) (h : .ofReal μ * ((ν : ℝ≥0) * x) ≤ r * (.ofReal μ * (y + 4 * .ofReal δ))) :
    x ≤ .ofReal (r / ν) * (y + .ofReal ε) := by
  rw [mul_left_comm (r : ℝ≥0∞), ENNReal.mul_le_mul_iff_right (by simpa) ENNReal.ofReal_ne_top] at h
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast, ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (by simp), mul_comm x]
  grw [← small, ENNReal.ofReal_mul zero_le_four, ENNReal.ofReal_ofNat, ← ENNReal.coe_natCast ν, h]

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {P : Type} [Divisors P] {d N k l l' ν j : ℕ}
  {X : Summit.Model P d} [Consts (Legs c) X.self.Fn] {far : Bool} {E : Scene c X N far} {p : Range c} {K : ℝ≥0} {η₀ η δ : ℝ} {𝓐 : Finset (Op (Sht (matrices Ω) n))} {s : Scheme.Size k l l' p.𝓓}
  (Y : ShortPresentation p K η₀ 𝓐 s ν η) (D : Input E p.T p.m) (μ : ScaledLengthModel c.M.X) (C : Chart c.R j) {a t w τ : ℚ}
set_option maxHeartbeats 800000

structure ShortPresentation.Serves : Prop where
  has : Y.In p.T p.τ μ
  scale : (j + 1 : ℝ) * μ.ν = ν
  pos : 0 ≤ p.δ ∧ ∀ a ∈ p.𝓑, 0 ≤ a
  works ⦃Λ : Type⦄ [Ring Λ] ⦃G : Gauge Λ⦄ ⦃A⦄ : Ambient.IsShort A G c.Y p.M → Works p η₀ 𝓐 Y.toScheme μ C A G

namespace ShortPresentation.Serves
variable {Y μ C} (h : Y.Serves μ C) (few : N ≤ p.N)
include few

theorem sum_le {f : E.window → ℝ≥0} (l : ∀ b, f b ≤ p.m) : ∑ b, f b ≤ p.M :=
  le_add_right ((Finset.sum_le_card_nsmul _ _ _ fun b _ => l b).trans (by grw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, E.card, few]))

theorem short : (Ambient.sum fun b : E.window => D.ambient b).IsShort E.T.G c.Y p.M := ⟨_, sum_le few fun b => D.small b.1, .sum fun b => D.free b.1⟩

include h

theorem charted : (Input.Built.total D Y.slow).Charted E.T.G (times E.T.G ν) p.w p.τ p.𝓑 p.δ p.M s μ C :=
  ⟨Y.size, h.has, short D few, fun i => thick_mono (.sum fun b => D.thick i b.1) (sum_le few fun _ => le_rfl) subset_rfl, fun _ _ => by
    rw [← mul_assoc, ← Nat.cast_add_one, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul μ.pos.le, mul_comm μ.ν, Nat.cast_add_one, h.scale]; simp, (h.works (short D few)).mimics, h.pos⟩

theorem isSlow (pT : 0 ≤ p.T) (le : p.T + p.w ≤ w) (i) :
    IsSlow c (times E.T.G ν) w (ν * (p.M * (c.Y.G (c.Y.Γ p.w) ⊥).toNNReal)) η (((Input.Built.total D Y.slow).present s).side i) :=
  Scheme.Input.isSlow _ s Y.slow pT (by linarith) le ((h.charted D few).size_le.trans (by
    rw [← mul_assoc, ← Nat.cast_add_one, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul μ.pos.le, mul_comm μ.ν, Nat.cast_add_one, h.scale, ENNReal.coe_mul, ENNReal.coe_mul,
      ENNReal.coe_toNNReal (c.Y.finite _)]
    exact mul_le_mul' (by simp) (mul_le_mul_right (len_mono c.M.X Y.slow.le) _))) i

theorem isInner {i K u} (given : D.IsInner i K w τ u a) (pu : 0 ≤ u) (ma : a ∈ p.𝓑) (mu : u + a ∈ p.𝓑) (lo : p.w + u ≤ w) (hi : τ + a ≤ p.τ) (small : 8 * p.δ ≤ 1 ∧ 16 * p.δ ≤ w) :
    letI M := ((Input.Built.total D Y.slow).present s).side i; Robustness.IsInner c M (times E.T.G ν) K w τ u (interior c M a) :=
  (h.charted D few).isInner i pu ma mu lo hi fun t m => by
    obtain ⟨x, y, z⟩ := given t m
    have := h.pos.1
    replace z := ENNReal.toReal_le_of_le_ofReal (by linarith) z
    simp only [im_sum, sup_sum, Gauge.pi]
    exact ⟨(add_le_add x le_rfl).trans (by linarith only [small.1]), fun t' m => (add_le_add (y t' m) le_rfl).trans ((add_assoc ..).trans_le (add_le_add le_rfl (by linarith only [small.2]))),
      (add_le_add z le_rfl).trans (by linarith only [small.2, this])⟩

abbrev _root_.FormsAsCovers.Summit.Robustness.Chart.Shared.ratio (z : C.Shared Y.toScheme p.F) (x : Letter c.R) : Ratio c := ⟨x.src, x.tgt, C.e, shared (z.g x • C.den x), shared (z.h x • C.num x),
  (C.mem x).imp (shared_mem <| Blur.Image.copy_mem _ ·) (shared_mem <| Blur.Image.copy_mem _ ·)⟩

theorem mixes {v} {i : ℕ} {z : C.Shared Y.toScheme p.F} (given : D.IsLinked a (z.ratio '' p.F) p.𝓓 δ) (pδ : 0 ≤ δ) (scale : (i + 1) * μ.ν = v) (window : ↑p.𝓓 ⊆ Icc p.w p.τ)
    (ma : a ∈ p.𝓑) (high : ∀ t ∈ p.𝓓, t + a ≤ p.τ) (mem : ∀ x ∈ p.F, x ∈ μ.𝓡.letters ∧ x.src ∈ p.𝓓 ∧ x.tgt ∈ p.𝓓) :
    ((Input.Built.total D Y.slow).present s).MixesInside (times E.T.G ν) a (c.Θ a) p.F v (δ + 4 * p.δ) := by
  refine (h.charted D few).mixes z (fun t => pi_mono fun b _ => D.lim_mono (W := D.row t) (D.le t b · |>.2)) ma high (h.works (short D few)).lifts scale window pδ fun x m => ?_
  obtain ⟨has, src, tgt⟩ := mem x m
  have key := given.defect _ ⟨x, m, rfl⟩
  dsimp only at key
  refine ⟨⟨has, src, tgt⟩, (defect_sum (A := fun b : E.window => D.ambient b) (fun b => D.lim (D.Rel x.src) b) (fun b => D.lim (D.Rel x.tgt) b) E.T.G
    (shared (z.h x • C.num x)) (shared (z.g x • C.den x)) (x.src - C.e)).trans_le key, fun i => ?_⟩
  have one := given.total i _ src; have two := given.single i _ tgt
  exact ⟨(total_sum (A := fun b : E.window => D.ambient b) (fun b => D.lim (D.Z i (x.src + a)) b) (fun b => D.lim (D.Rel x.src) b) E.T.G (c.Θ a) x.src).trans_le one,
    (single_sum (A := fun b : E.window => D.ambient b) (fun b => D.lim (D.Z i (x.tgt + a)) b) (fun b => D.lim (D.Rel x.tgt) b) (fun b => D.lim (D.Z (!i) (x.tgt + a)) b) E.T.G (c.Θ a)
      x.tgt).trans_le two⟩

theorem rests (B : D.Built Y.slow s) (pν : 0 < ν) {i} {ι : Type} [Fintype ι] {A R : Set (Row c.R (s.K + 1) ι)} (gen : Rows A) (rel : Rows R) (ca : AreConst A) (cr : AreConst R)
    (ma : a ∈ p.𝓑) (mt : t ∈ p.𝓓) (lo : p.w ≤ t) (hi : t + a ≤ p.τ) (top : 1 ≤ p.τ) (small : 4 * p.δ ≤ δ) {r : ℝ≥0}
    (given : letI M := ((Input.Built.total D Y.slow).present s).side i; ∀ U : Submodule _ M.W, (∀ c, ∀ ξ ∈ U, M.const c ξ ∈ U) →
      (Formal.mk 0 A R).rest M (times E.T.G ν) U μ.π 1 ≤ r * (interior c M a).rest M (times E.T.G ν) U μ.π t) :
    B.sheet.LengthBoundedModThick (E.terms.lift ⟨0, A, R⟩) i a t (r / ν) δ := fun U le thick => by
  classical
  have sum := thick_mono (Ambient.IsThick.sum fun b : E.window => thick b) (sum_le few fun _ => le_rfl) subset_rfl
  have stable := down_stable (Input.Built.total D Y.slow).toValues sum
  have one := rest_flat (M := ((Input.Built.total D Y.slow).present s).side i) ca cr (h.charted D few).finite (top.trans h.has.top) stable
  have two := given _ stable
  have three := ((h.charted D few).rest_le i sum ma mt lo hi).trans (mul_le_mul_right (add_le_add_left (coker_sum (A := fun b : E.window => D.ambient b) ..).le _) _)
  have four := rest_sum (G := E.T.G) (t := 1) (A := (Input.Built.total D Y.slow).down (pi .univ fun b : E.window => D.lim (U Y.ω) b))
    (B := fun b : E.window => (D.input Y.slow b).down (D.lim (U Y.ω) b)) (Scheme.Input.isSum (E.index 0) (fun b : E.window => D.input Y.slow b) s i) ⟨0, A, R⟩
    (down_sum (fun b : E.window => D.lim (U Y.ω) b) fun b : E.window => (D.input Y.slow b).toValues) flat
  rw [rest_times] at one
  refine (Finset.sum_congr rfl fun (b : E.window) _ => B.len_rest gen rel ca cr (U := U Y.ω) (le b) i).trans_le (four.trans ?_)
  exact scale_le μ.pos pν small (one.trans (two.trans (mul_le_mul_right three _)))
end ShortPresentation.Serves
end FormsAsCovers.Summit.Robustness.Middle
