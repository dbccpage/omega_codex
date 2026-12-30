import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Atlas
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties

noncomputable section
namespace RamanujanBound.Variety.Placing
variable {k Φ ι : Type} [Field k] {X : Variety k} {R : Subalgebra k (Φ → k)} (U : X.Placing R) (w₀ : Φ)

class Covers : Prop where
  atlas : U.IsAtlas
  onto (x) : IsMax x → ∃ w, U.pt w = x

theorem sum_mem {f : Φ → ι → k} {s : Finset ι} (h : ∀ i, (f · i) ∈ R) : (fun w => ∑ i ∈ s, f w i) ∈ R :=
  Finset.sum_fn s (fun i w => f w i) ▸ R.sum_mem fun i _ => h i

theorem det_mem [Fintype ι] [DecidableEq ι] {M : Φ → Matrix ι ι k} (h : ∀ i j, (M · i j) ∈ R) : (fun w => (M w).det) ∈ R := by
  convert (Matrix.of fun i j => (⟨_, h i j⟩ : R)).det.2 with w
  exact (((Pi.evalAlgHom k (fun _ => k) w).comp R.val).map_det (.of fun i j => ⟨_, h i j⟩)).symm

def near : Filter Φ where
  sets := {S | ∃ s : X.Form, U.val w₀ s.val ≠ 0 ∧ ∀ w, U.val w s.val ≠ 0 → w ∈ S}
  univ_sets := ⟨1, by simp⟩
  sets_of_superset := fun ⟨s, n, h⟩ l => ⟨s, n, fun w e => l (h w e)⟩
  inter_sets := fun ⟨s, n, h⟩ ⟨t, n', h'⟩ => ⟨s * t, by simp_all⟩

def Ratio (K : Ideal X.A) (g : X.G) (φ : Φ → k) : Prop :=
  ∃ s : X.Form, U.val w₀ s.val ≠ 0 ∧ ∃ f ∈ X.deg (s.deg + g), f ∈ K ∧ ∀ w, U.val w f = U.val w s.val * φ w

structure Slice (σ : Φ → Φ) : Prop where
  self : σ w₀ = w₀
  pt : ∀ᶠ w in U.near w₀, U.pt (σ w) = U.pt w
  ratio {φ} : φ ∈ R → U.Ratio w₀ ⊤ 0 fun w => φ (σ w)

variable {U w₀} {K K' : Ideal X.A} {g g' l : X.G} {φ ψ : Φ → k} {a : X.A} {σ : Φ → Φ}

theorem mem_iff (h : a ∈ X.deg g) : a ∈ (U.pt w₀).ideal ↔ U.val w₀ a = 0 := U.mem_pt w₀ ⟨g, a, h⟩
@[simp] theorem scale_ne (w w' g) : U.scale w w' g ≠ 0 := ((U.scale w w').val_isUnit g).ne_zero
theorem val_move {w w'} (h : a ∈ X.deg g) (e : U.pt w = U.pt w') : U.val w' a = U.scale w w' g * U.val w a := U.val_scale ⟨g, a, h⟩ e

namespace Ratio
theorem val (h : a ∈ X.deg g) (m : a ∈ K) : U.Ratio w₀ K g (U.val · a) := ⟨1, by simp, a, by simpa, m, by simp⟩
theorem zero : U.Ratio w₀ K g fun _ => 0 := by simpa using val (U := U) (w₀ := w₀) (X.deg g).zero_mem K.zero_mem

theorem mono : U.Ratio w₀ K g φ → K ≤ K' → U.Ratio w₀ K' g φ := fun ⟨s, n, f, d, m, e⟩ l => ⟨s, n, f, d, l m, e⟩

theorem add : U.Ratio w₀ K g φ → U.Ratio w₀ K g ψ → U.Ratio w₀ K g fun w => φ w + ψ w := fun ⟨s, n, f, d, m, e⟩ ⟨t, n', f', d', m', e'⟩ =>
  ⟨s * t, by simp [n, n'], t.val * f + s.val * f', add_mem (X.mul_mem t.mem d (by rw [Form.deg_mul]; abel)) (X.mul_mem s.mem d' (add_assoc ..).symm),
    add_mem (K.mul_mem_left _ m) (K.mul_mem_left _ m'), fun w => by simp [e, e']; ring⟩

theorem sum {φ : ι → Φ → k} (h : ∀ i, U.Ratio w₀ K g (φ i)) (s : Finset ι) : U.Ratio w₀ K g fun w => ∑ i ∈ s, φ i w :=
  Finset.sum_fn s φ ▸ Finset.sum_induction _ _ (fun _ _ => add) zero fun i _ => h i

theorem mul : U.Ratio w₀ K g φ → U.Ratio w₀ K' g' ψ → U.Ratio w₀ (K * K') (g + g') fun w => φ w * ψ w := fun ⟨s, n, f, d, m, e⟩ ⟨t, n', f', d', m', e'⟩ =>
  ⟨s * t, by simp [n, n'], f * f', X.mul_mem d d' (by rw [Form.deg_mul]; abel), Ideal.mul_mem_mul m m', fun w => by simp [e, e']; ring⟩

theorem smul (h : U.Ratio w₀ ⊤ g φ) (h' : U.Ratio w₀ K g' ψ) (e : g + g' = l := by simp) : U.Ratio w₀ K l fun w => φ w * ψ w := by
  simpa [e] using h.mul h'

theorem congr : U.Ratio w₀ K g φ → (∀ᶠ w in U.near w₀, φ w = ψ w) → U.Ratio w₀ K g ψ := fun ⟨s, n, f, d, m, e⟩ ⟨t, n', h⟩ =>
  ⟨t * s, by simp [n, n'], t.val * f, X.mul_mem t.mem d (add_assoc ..).symm, K.mul_mem_left _ m, fun w => by
    by_cases z : U.val w t.val = 0
    · simp [z]
    · simp [e, show φ w = ψ w from h w z, mul_assoc]⟩

theorem ne : U.Ratio w₀ K g φ → φ w₀ ≠ 0 → ∀ᶠ w in U.near w₀, φ w ≠ 0 := fun ⟨s, n, f, d, _, e⟩ z => ⟨⟨_, f, d⟩, by simp [e, n, z]⟩

theorem inv : U.Ratio w₀ K g φ → φ w₀ ≠ 0 → U.Ratio w₀ ⊤ (-g) fun w => (φ w)⁻¹ := fun ⟨s, n, f, d, _, e⟩ z =>
  ⟨⟨_, f * f, X.mul_mem d d rfl⟩, by simp [e, n, z], s.val * f, X.mul_mem s.mem d (by dsimp only; abel), trivial, fun w => by simp only [map_mul, e]; grind⟩

theorem of_zero : U.Ratio w₀ K g φ → φ w₀ = 0 → U.Ratio w₀ (U.pt w₀).ideal g φ := fun ⟨s, n, f, d, _, e⟩ z =>
  ⟨s, n, f, d, (mem_iff d).2 (by simp [e, z]), e⟩

theorem common [Fintype ι] {g : ι → X.G} {φ : ι → Φ → k} {P : Φ → Prop} (h : ∀ i, U.Ratio w₀ K (g i) (φ i)) (p : ∀ᶠ w in U.near w₀, P w) :
    ∃ (s : X.Form) (f : ι → X.A), U.val w₀ s.val ≠ 0 ∧ (∀ w, U.val w s.val ≠ 0 → P w) ∧ (∀ i, f i ∈ X.deg (s.deg + g i)) ∧
      ∀ i w, U.val w (f i) = U.val w s.val * φ i w := by
  choose s n f d _ e using h
  obtain ⟨t, z, p⟩ := p
  choose u hu using fun i => (Finset.dvd_prod_of_mem s (Finset.mem_univ i)).mul_left t
  refine ⟨t * ∏ i, s i, fun i => (u i).val * f i, by simp [z, Finset.prod_eq_zero_iff, n], fun w h => p w fun z => h (by simp [z]), fun i => ?_, fun i w => ?_⟩
  · exact X.mul_mem (u i).mem (d i) (by rw [hu i, Form.deg_mul]; abel)
  · rw [hu i]; simp [e]; ring
end Ratio

variable (U w₀) in
theorem exists_slice [h : U.Covers] : ∃ σ, U.Slice w₀ σ := by
  obtain ⟨s, σ, h, n, e⟩ := h.atlas w₀
  refine ⟨σ, e, ⟨s, n, fun _ => h.pt⟩, fun m => ?_⟩
  obtain ⟨i, f, d, e⟩ := h.regular m
  refine ((Ratio.val d Submodule.mem_top).smul ((Ratio.val (X.pow_mem s.mem i) Submodule.mem_top).inv (by simp [n]))).congr ⟨s, n, fun w z => ?_⟩
  simp [← e w z, z]

variable [X.Projective]

namespace Slice
variable (h : U.Slice w₀ σ)
include h

theorem scale (g : X.G) : U.Ratio w₀ ⊤ g fun w => U.scale (σ w) w g := by
  have key {g} : g ∈ (U.pt w₀).cone → U.Ratio w₀ ⊤ g fun w => U.scale (σ w) w g := by
    rintro ⟨a, d, n⟩
    rw [mem_iff d, ← h.self] at n
    have r := h.ratio (U.regular a)
    refine ((Ratio.val d Submodule.mem_top).smul (r.inv n)).congr ?_
    filter_upwards [h.pt, r.ne n] with w e n
    simp [val_move d e, n]
  obtain ⟨l, a, b⟩ := (U.pt w₀).exists_add_mem_cone g
  simpa [AddChar.map_add_eq_mul] using (key b).mul ((key a).inv (scale_ne _ _ _))

theorem ratio_iff (d : a ∈ X.deg g) : U.Ratio w₀ K 0 (fun w => U.val (σ w) a) ↔ U.Ratio w₀ K g (U.val · a) :=
  ⟨fun r => ((h.scale g).smul r).congr (h.pt.mono fun _ e => (val_move d e).symm),
    fun r => (((h.scale g).inv (scale_ne _ _ _)).smul r).congr (h.pt.mono fun _ e => by simp [val_move d e])⟩
end Slice

variable [c : U.Covers]

omit [X.Projective] in
variable (U) in
theorem exists_le (x : X.Point) : ∃ w, x ≤ U.pt w := by
  obtain ⟨y, l, m⟩ := x.exists_isMax
  obtain ⟨w, rfl⟩ := c.onto y m
  exact ⟨w, l⟩

variable [X.Integral]

theorem killed (d : a ∈ X.deg g) (z : ∀ᶠ w in U.near w₀, U.val w a = 0) : ∃ b ∉ (U.pt w₀).ideal, b * a = 0 := by
  obtain ⟨s, n, z⟩ := z
  refine (mem_generic_iff _).1 ((X.generic.isPrime.mem_or_mem (x := s.val) ?_).resolve_left fun m => n ((U.mem_pt _ s).1 (generic_le _ m)))
  by_contra h
  obtain ⟨y, -, m, h⟩ := Point.exists_isMax_notMem h
  obtain ⟨w, rfl⟩ := c.onto y m
  rw [mem_iff (X.mul_mem s.mem d rfl), map_mul, mul_eq_zero, not_or] at h
  exact h.2 (z w h.1)

theorem Ratio.mem (d : a ∈ X.deg g) : U.Ratio w₀ K g (U.val · a) → ∃ b ∉ (U.pt w₀).ideal, b * a ∈ K := by
  rintro ⟨s, n, f, d', m, e⟩
  obtain ⟨b, hb, z⟩ := killed (U := U) (w₀ := w₀) (sub_mem (X.mul_mem s.mem d rfl) d') (by simp [e])
  exact ⟨b * s.val, (U.pt w₀).isPrime.mul_notMem hb (mt (U.mem_pt _ s).1 n), by convert K.mul_mem_left b m using 1; linear_combination z⟩
end RamanujanBound.Variety.Placing
