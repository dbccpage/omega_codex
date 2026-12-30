import Gln.GaussianModel.SteinbergForms.Descent.Shadows.KernelFunctor
import Gln.GaussianModel.SteinbergForms.Descent.Shadows.RankLimits

noncomputable section
namespace SteinbergForms.Descent.Shadow
open GaussianFoundations Filter Topology NNReal

variable {Ω : ℕ → Lin} [∀ i, Tensor (Ω i)] {I Λ : Type} [DecidableEq I]

variable (Ω I) in
structure Scene where
  𝒰 : Ultrafilter ℕ
  P (i : ℕ) : Finset I → Class (Ω i)
  u : ℕ → ℝ≥0

variable {X : Scene Ω I}

variable (X) in
structure Obj where
  cx (i : ℕ) : Cx (Ω i) (Finset I)
  isIn (i) : (cx i).In (X.P i)
  bounded : ∃ M, ∀ᶠ i in X.𝒰, ∀ n S, X.u i * (cx i).h n S ≤ M

namespace Obj
variable {A E Q : Obj X}

def Hom (A E : Obj X) : Type := ∀ i, (A.cx i).Hom (E.cx i)

def shift (E : Obj X) (m : ℤ) : Obj X :=
  ⟨fun i => (E.cx i).shift m, fun i => (E.isIn i).shift m, E.bounded.imp fun _ h => h.mono fun _ h _ _ => by simpa using h ..⟩

namespace Hom
variable (f : A.Hom E)

def comp (g : E.Hom Q) (f : A.Hom E) : A.Hom Q := fun i => (g i).comp (f i)

def cone : Obj X := ⟨fun i => (f i).cone, fun i => (A.isIn i).cone (E.isIn i) _,
  let ⟨M, a⟩ := A.bounded; let ⟨N, e⟩ := E.bounded; ⟨N + M, (a.and e).mono fun i h n S => by grw [(f i).h_cone_le, mul_add, h.1, h.2]⟩⟩

def inr : E.Hom f.cone := fun i => (f i).inr

def ofFibre : (f.cone.shift (-1)).Hom A := fun i => (f i).ofFibre

end Hom
end Obj

variable (Λ) in
structure Probe (X : Scene Ω I) where
  K (i : ℕ) : Kernel (Ω i) I Λ
  c : ℕ → ℝ≥0
  j : ℕ → Λ → ℤ
  S : Finset I

namespace Probe
variable (p : Probe Λ X) (n : ℤ) {A E Q : Obj X} (f : A.Hom E) (g : E.Hom Q)

def h (E : Obj X) : ℝ := limUnder X.𝒰 fun i => p.c i * ((value (p.K i) (E.cx i)).twist (p.j i)).h n p.S

def rank : ℝ := limUnder X.𝒰 fun i => p.c i * ((onMap (p.K i) (f i)).twist (p.j i)).rank n p.S

def Tame : Prop := ∀ n (E : Obj X), Tendsto (fun i => p.c i * ((value (p.K i) (E.cx i)).twist (p.j i)).h n p.S) X.𝒰 (𝓝 (p.h n E))

structure Good : Prop where
  tame : p.Tame
  gap (n : ℤ) (E : Obj X) {δ : ℝ} : 0 < δ → ∃ (Q : Obj X) (q : E.Hom Q), p.h n Q ≤ δ ∧ p.h n q.cone ≤ δ

variable {p}

namespace Tame
variable (t : p.Tame) (n : ℤ) (f : A.Hom E) (g : E.Hom Q)
include t

theorem rank : Tendsto (fun i => p.c i * ((onMap (p.K i) (f i)).twist (p.j i)).rank n p.S) X.𝒰 (𝓝 (p.rank n f)) :=
  tendsto_of_le (t n E) (fun i => mul_nonneg (p.c i).2 (Cx.Hom.rank_nonneg ..)) fun _ => by grw [Cx.Hom.rank_le_target]

theorem rank_nonneg : 0 ≤ p.rank n f := ge_of_tendsto' (t.rank n f) fun i => mul_nonneg (p.c i).2 (Cx.Hom.rank_nonneg ..)

theorem h_nonneg (E) : 0 ≤ p.h n E := ge_of_tendsto' (t n E) fun i => mul_nonneg (p.c i).2 (Cx.h_nonneg ..)

theorem le_source : p.rank n f ≤ p.h n A := le_of_tendsto_of_tendsto' (t.rank n f) (t n A) fun _ => by grw [Cx.Hom.rank_le_source]

theorem le_target : p.rank n f ≤ p.h n E := le_of_tendsto_of_tendsto' (t.rank n f) (t n E) fun _ => by grw [Cx.Hom.rank_le_target]

theorem comp_le : p.rank n (g.comp f) ≤ p.rank n g :=
  le_of_tendsto_of_tendsto' (t.rank ..) (t.rank ..) fun _ => by grw [Obj.Hom.comp, rank_comp, Cx.Hom.rank_comp_le_left]

theorem comp_le' : p.rank n (g.comp f) ≤ p.rank n f :=
  le_of_tendsto_of_tendsto' (t.rank ..) (t.rank ..) fun _ => by grw [Obj.Hom.comp, rank_comp, Cx.Hom.rank_comp_le_right]

theorem le_comp : p.rank n f + p.rank n g ≤ p.h n E + p.rank n (g.comp f) :=
  le_of_tendsto_of_tendsto' ((t.rank ..).add (t.rank ..)) ((t ..).add (t.rank ..)) fun _ => by
    grw [← mul_add, ← mul_add, Obj.Hom.comp, rank_comp, rank_add_le]

theorem h_cone : p.h n f.cone = p.h n E - p.rank n f + (p.h (n + 1) A - p.rank (n + 1) f) :=
  tendsto_nhds_unique (t ..) ((((t ..).sub (t.rank ..)).add ((t ..).sub (t.rank ..))).congr fun i => by
    simp only [← mul_sub, ← mul_add]; exact congrArg _ (h_value_cone ..).symm)

theorem rank_inr : p.rank n f.inr = p.h n E - p.rank n f :=
  tendsto_nhds_unique (t.rank ..) (((t ..).sub (t.rank ..)).congr fun i => by rw [← mul_sub]; exact congrArg _ (Shadow.rank_inr ..).symm)

theorem rank_ofFibre : p.rank n f.ofFibre = p.h n A - p.rank n f :=
  tendsto_nhds_unique (t.rank ..) (((t ..).sub (t.rank ..)).congr fun i => by rw [← mul_sub]; exact congrArg _ (Shadow.rank_ofFibre ..).symm)

end Tame

variable (p) in
theorem h_shift (E : Obj X) (m) : p.h n (E.shift m) = p.h (n + m) E := by simp only [h, Obj.shift, h_value_shift]

theorem Good.exists_onto (h : p.Good) (n) (E : Obj X) {δ : ℝ} (d : 0 < δ) :
    ∃ (A : Obj X) (a : A.Hom E), p.h (n + 1) A ≤ δ ∧ p.h n E ≤ p.rank n a + δ :=
  let ⟨_, q, a, b⟩ := h.gap n E d; ⟨_, q.ofFibre, by simpa [h_shift], by linarith [h.tame.rank_ofFibre n q, h.tame.le_target n q]⟩

theorem Good.rank_eq {Λ' m} {q : Probe Λ' X} (h : p.Good) (t : q.Tame) (e : ∀ E, p.h n E = q.h m E) :
    p.rank n f = q.rank m f := eq_of_forall_dist_le fun δ d => by
  obtain ⟨Q, g, a, b⟩ := h.gap n A (δ := δ / 2) (by positivity)
  have key {Λ n} {p : Probe Λ X} (t : p.Tame) (a : p.h n Q ≤ δ / 2) (b : p.h n g.cone ≤ δ / 2) :
      p.rank n f + p.h n (f.comp g.ofFibre).cone - p.h n E ∈ Set.Icc 0 δ := by
    have c := t.h_cone n (f.comp g.ofFibre)
    have s := t.le_source (n + 1) (f.comp g.ofFibre)
    rw [h_shift, add_neg_cancel_right] at c s
    constructor <;> linarith [t.comp_le n g.ofFibre f, t.le_comp n g.ofFibre f, t.rank_ofFibre n g, t.le_target n g, t.rank_nonneg (n + 1) (f.comp g.ofFibre)]
  obtain ⟨_, _⟩ := key h.tame a b
  obtain ⟨x, y⟩ := key t (e _ ▸ a) (e _ ▸ b)
  simp only [← e] at x y
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

structure Glued (p p₀ p₁ : Probe Λ X) (μ : ℝ) (R : ℤ → Obj X → ℝ) : Prop where
  tame : p.Tame
  h_eq (n : ℤ) (E : Obj X) : p.h n E = p₁.h n E - R n E + (μ * p₀.h (n + 1) E - R (n + 1) E)
  nonneg (n : ℤ) (E : Obj X) : 0 ≤ R n E
  le (n : ℤ) (E : Obj X) : R n E ≤ μ * p₀.h n E ∧ R n E ≤ p₁.h n E
  natural (n : ℤ) {A E : Obj X} (f : A.Hom E) : R n E ≤ μ * (p₀.h n E - p₀.rank n f) + p₁.rank n f ∧
    R n E ≤ μ * (p₀.h n E - p₀.rank n f) + R n A ∧ R n A ≤ R n E + (p₁.h n A - p₁.rank n f)
  hall (n : ℤ) (E : Obj X) {δ : ℝ} : 0 < δ → ∃ (A : Obj X) (f : A.Hom E), μ * (p₀.h n E - p₀.rank n f) + p₁.rank n f ≤ R n E + δ

theorem Glued.good {p₀ p₁ : Probe Λ X} {μ R} (h : Glued p p₀ p₁ μ R) (g₀ : p₀.Good) (g₁ : p₁.Good) (μ0 : 0 ≤ μ) (μ1 : μ ≤ 1)
    (face : ∀ {A E : Obj X} (f : A.Hom E), ∃ (D : Obj X) (d : D.Hom E), ∀ n, p₀.h n D = 0 ∧ p₁.h n D = p₁.h n A ∧ p₁.rank n d = p₁.rank n f) :
    p.Good := by
  refine ⟨h.tame, fun n G ε e => ?_⟩
  obtain ⟨δ, pos, rfl⟩ : ∃ δ > 0, 6 * δ = ε := ⟨ε / 6, by positivity, by ring⟩
  have small := mul_le_of_le_one_left pos.le μ1
  have s := g₀.tame; have t := g₁.tame
  obtain ⟨B, b, low, best⟩ : ∃ (B : Obj X) (b : B.Hom G), p₀.h (n + 1 + 1) B ≤ δ ∧
      μ * (p₀.h (n + 1) G - p₀.rank (n + 1) b) + p₁.rank (n + 1) b ≤ R (n + 1) G + 2 * δ := by
    obtain ⟨B, b, k⟩ := h.hall (n + 1) G pos
    obtain ⟨A, a, x, y⟩ := g₀.exists_onto (n + 1) B pos
    exact ⟨A, b.comp a, x, by linear_combination k + t.comp_le (n + 1) a b + μ * (s.le_comp (n + 1) a b + y) + small⟩
  obtain ⟨_, f, x, y⟩ := g₁.exists_onto n b.cone pos
  obtain ⟨D, d, e⟩ := face f
  rw [← (e _).2.1] at x; rw [← (e _).2.2] at y
  have z m : p₀.rank m d = 0 := le_antisymm ((e m).1 ▸ s.le_source m d) (s.rank_nonneg m d)
  have q₀ m : p₀.rank m (d.inr.comp b.inr) = p₀.h m G - p₀.rank m b := by
    linarith [s.le_comp m b.inr d.inr, s.comp_le' m b.inr d.inr, s.rank_inr m b, s.rank_inr m d, z m]
  have q₁ : p₁.h (n + 1) G ≤ p₁.rank (n + 1) (d.inr.comp b.inr) + p₁.rank (n + 1) b + δ := by
    linarith [t.le_comp (n + 1) b.inr d.inr, t.rank_inr (n + 1) b, t.rank_inr (n + 1) d, t.le_source (n + 1) d]
  have h₀ : p₀.h (n + 1) d.cone = p₀.h (n + 1) b.cone := by simp [s.h_cone _ d, z, e]
  have h₁ : p₁.h n d.cone ≤ 2 * δ := by linarith [t.h_cone n d, t.rank_nonneg (n + 1) d]
  rw [s.h_cone _ b] at h₀
  generalize d.inr.comp b.inr = q at q₀ q₁
  refine ⟨_, q, ?_, ?_⟩
  · rw [h.h_eq, h₀]
    linear_combination h₁ + h.nonneg n d.cone + (h.natural (n + 1) q).2.2 + q₁ + best + μ * (low + s.rank_nonneg (n + 1 + 1) b) + small
  have c := h.h_eq (n + 1) (q.cone.shift (-1))
  have k := (h.natural (n + 1) q.ofFibre).2.1
  simp only [h_shift, add_neg_cancel_right, s.h_cone _ q, t.h_cone _ q, s.rank_ofFibre, q₀, h₀] at c k
  linear_combination c + h₁ + t.rank_nonneg n q + q₁ + k + best + h.nonneg (n + 1 + 1) (q.cone.shift (-1)) + μ * low + small

end Probe
end SteinbergForms.Descent.Shadow
