import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.CornerMeasure

noncomputable section
namespace SteinbergRankThree.Bundles
open Half Lam Set Filter MeasureTheory Topology Function
open scoped MatrixGroups

variable [Datum] {P Λ H : Type} [Leaf P] [Group Λ] [MulAction Λ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Λ H] [IsLamination P Λ H]
  {p : Polarisation P Λ} {x : Map P Λ H Hs Γ G} {A : Set (H × P)} {B : (H → P → ℝ) → Line P Λ H → Line P Λ H → ℝ} {μ ν ω : Line P Λ H}

theorem typeHat_mem (k z) : typeHat k z ∈ Icc 0 1 :=
  ⟨(Vertex.affine_const 0 z).ge.trans (Vertex.affine_mono (fun _ => by positivity) z),
    (Vertex.affine_mono (fun _ => by dsimp only; split <;> simp) z).trans_eq (Vertex.affine_const 1 z)⟩

theorem centreHat_nonneg (z) : 0 ≤ centreHat z := by simp [centreHat, (typeHat_mem ..).1]
theorem centreHat_le_one (z) : centreHat z ≤ 1 := inf_le_of_right_le (typeHat_mem ..).2

def cornerDegree : ℝ := if exists_corner_mean.choose = 0 then 1 else exists_corner_mean.choose

theorem cornerDegree_ne_zero : cornerDegree ≠ 0 := by unfold cornerDegree; split; exacts [one_ne_zero, ‹_›]

def cornerHat (k : Fin 4) (_ : G) : Hs → ℝ := ![typeHat 1, typeHat 2, typeHat 0 - centreHat, typeHat 1 - centreHat] k

theorem isVertical_cornerHat (k) : IsVertical Γ (cornerHat k) := by
  have v := isVertical_typeHat
  have c := ((v 0).inf (v 1)).inf (v 2)
  fin_cases k; exacts [v 1, v 2, (v 0).sub c, (v 1).sub c]

theorem exists_corner_line : ∃ (n : ℕ) (ξ : Line Hs Γ G), ξ ∈ powers G polarisation ∧ (∀ γ z, ξ.factor γ z = polarisation.factor γ z ^ n) ∧
    ∀ k, (ξ - vert Γ (cornerHat k)).Nef :=
  let ⟨ξ, a, b⟩ := exists_nef_add fun k => (tame_vert polarisation (cornerHat k)).neg
  a.2.imp fun _ e => ⟨ξ, a, e, by simpa only [sub_eq_add_neg]⟩

def cornerBound : ℝ := |cornerDegree| * (12 * exists_corner_line.choose ^ 2)

namespace IsTopForm
variable (h : IsTopForm p A B)
include h

theorem degree_eq {n : ℕ} (o : ω.Tame p) (e : ∀ γ z, μ.factor γ z = ω.factor γ z ^ n) (t : ν.Tame p) : B 1 μ ν = n * B 1 ω ν := by
  have one : IsVertical Λ (1 : H → P → ℝ) := .one
  have z {δ} (d : IsVertical Λ δ) (l : 0 ≤ δ) : B δ (vert Λ 1) ν = 0 := h.trivial d l
    ⟨⟨vert Λ 1, Unit, fun _ => univ, fun _ _ => (ℓ : Cl)⁻¹, fun _ => .univ, fun _ => .inv .ell, by simp [one], fun _ => ⟨.refl _, by simp⟩,
      fun _ _ _ _ => toFinite _, by simp⟩, .one .zero (by simp), tame_vert .., tame_vert .., by simp, by simp [Sect.supp, one], by simp⟩ t
  have f : ∀ γ z, (μ - n • ω).factor γ z = 1 := by simp [e]
  have d := Line.isVertical f
  rw [← sub_add_cancel μ (n • ω), ← Line.vert_log f, h.add_line one (tame_vert ..) (o.nsmul n) t, h.swap one d t]
  generalize (μ - n • ω).log = δ at d
  rw [← posPart_sub_negPart δ, h.sub (δ := δ⁺) (ε := δ⁻) (d.sup .zero) (d.neg.sup .zero) (tame_vert ..) t,
    z (δ := δ⁺) (d.sup .zero) (posPart_nonneg _), z (δ := δ⁻) (d.neg.sup .zero) (negPart_nonneg _), sub_self, zero_add, ← nsmul_eq_mul]
  exact (AddMonoidHom.mk' (fun μ : Line.tame H p => B 1 μ ν) fun a b => h.add_line one a.2 b.2 t).map_nsmul n ⟨ω, o⟩

variable (t : (x.line (polarisation.line G)).Tame p)
include t

theorem exists_linear_corner :
    ∃ L, NormLe A L (12 * exists_corner_line.choose ^ 2 * B 1 (x.line (polarisation.line G)) (x.line (polarisation.line G))) ∧ ∀ δ, IsVertical Λ δ →
      L δ = cornerForm B (fun _ z => typeHat 0 (x.leaf z)) (fun _ z => typeHat 1 (x.leaf z)) (fun _ z => typeHat 2 (x.leaf z)) δ := by
  obtain ⟨ξ, a, e, n⟩ := exists_corner_line.choose_spec
  generalize exists_corner_line.choose = N at *
  have u : (x.line ξ).NefFor p := ⟨x.nef a.1, x.tame t (tame_of_mem_powers a)⟩
  have v (k) : (x.line ξ - vert Λ fun g z => cornerHat k (x.base g) (x.leaf z)).NefFor p :=
    ⟨by simpa only [map_sub, x.line_vert (isVertical_cornerHat k)] using x.nef (n k), u.2.sub (tame_vert ..)⟩
  choose L l k using fun i j => h.exists_linear_of_sub u (v i) (v j)
  have b (i j) : NormLe A (L i j) (4 * N ^ 2 * B 1 (x.line (polarisation.line G)) (x.line (polarisation.line G))) := by
    convert l i j using 1
    rw [h.degree_eq (μ := _ + _) (n := N + N) t (by simp [e, pow_add]) (u.add (v j)).2, h.comm (δ := 1) .one t (u.add (v j)).2,
      h.degree_eq (μ := _ + _) (n := N + N) t (by simp [e, pow_add]) t]
    push_cast; ring
  refine ⟨L 0 1 + L 2 1 + L 2 3, ?_, fun δ d => ?_⟩
  · convert ((b 0 1).add (b 2 1)).add (b 2 3) using 1; ring
  · simp only [LinearMap.add_apply, k _ _ δ d]; rfl

theorem sum_near {F : AllPlacesGroup₂ → ℝ} {φ : G → Hs → ℝ} (co : Continuous F) (pe : Γ.Periodic F)
    (f : ∀ (g) (s : SL(3, ℚ_[ℓ])) (z), s⁻¹ • z ∈ chamber → φ g z = centreHat z * F (g, s)) {α : Type} (J : Finset α) (c : α → ℝ)
    (a : α → Fin 3 → H → P → ℝ) (v : ∀ j k, IsVertical Λ (a j k) ∧ 0 ≤ a j k)
    (e : ∀ j ∈ J, ∀ p ∈ A, (∀ k, 0 < a j k p.1 p.2) → ∀ k, a j k p.1 p.2 = typeHat k (x.leaf p.2)) {ε} (o : 0 ≤ ε)
    (near : ∀ p ∈ A, |∑ j ∈ J, c j * (a j 0 ⊓ a j 1 ⊓ a j 2) p.1 p.2 - φ (x.base p.1) (x.leaf p.2)| ≤ ε) :
    let m := B 1 (x.line (polarisation.line G)) (x.line (polarisation.line G))
    |cornerDegree * ∑ j ∈ J, c j * B (a j 0) (vert Λ (a j 1)) (vert Λ (a j 2)) - m * ∫ y, F y ∂Γ.prob| ≤ cornerBound * m * ε := by
  intro m
  obtain ⟨L, b, q⟩ := h.exists_linear_corner t
  have mean (F : AllPlacesGroup₂ → ℝ) (φ : G → Hs → ℝ) (co pe f) : exists_corner_mean.choose * L (fun g z => φ (x.base g) (x.leaf z)) = m * ∫ y, F y ∂Γ.prob :=
    exists_corner_mean.choose_spec _ (L ∘ₗ ⟨⟨fun φ g z => φ (x.base g) (x.leaf z), fun _ _ => rfl⟩, fun _ _ => rfl⟩) _ (h.map x t)
      (fun φ M o l => b _ M o fun p _ => l (x.pt p) ⟨⟩) (fun δ d => by
        have Y (k) := x.line_vert (isVertical_cornerHat k)
        simp only [cornerForm]; erw [Y 0, Y 1, Y 2, Y 3]; exact q _ (x.isVertical d)) F φ co pe f
  have e₁ : cornerDegree * L (fun g z => φ (x.base g) (x.leaf z)) = m * ∫ y, F y ∂Γ.prob := by
    unfold cornerDegree; split_ifs with z; swap
    · exact mean F φ co pe f
    have n := mean 1 (fun _ => centreHat) continuous_one (fun _ _ => rfl) (by simp)
    rw [z] at n; replace n : m = 0 := by simpa using n.symm
    replace b (φ M o l) : L φ = 0 := abs_nonpos_iff.1 ((b φ M o l).trans_eq (by change _ * m * _ = _; simp [n]))
    have := b (∑ j ∈ J, c j • (a j 0 ⊓ a j 1 ⊓ a j 2) - fun g z => φ (x.base g) (x.leaf z)) ε o fun p i => by simpa using near p i
    have k (j) : L (a j 0 ⊓ a j 1 ⊓ a j 2) = 0 := let ⟨M, l⟩ := (((v j 0).1.inf (v j 1).1).inf (v j 2).1).exists_le; b _ M M.cast_nonneg fun _ _ => l ..
    simpa [n, k] using this
  have e₂ : ∑ j ∈ J, c j * B (a j 0) (vert Λ (a j 1)) (vert Λ (a j 2)) = L (∑ j ∈ J, c j • (a j 0 ⊓ a j 1 ⊓ a j 2)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j i => ?_
    rw [map_smul, q (a j 0 ⊓ a j 1 ⊓ a j 2) (((v j 0).1.inf (v j 1).1).inf (v j 2).1),
      h.eq_cornerForm (fun k => (v j k).1) (fun k => x.isVertical (isVertical_typeHat k)) (fun k => (v j k).2) (e j i)]; rfl
  rw [← e₁, e₂, ← mul_sub, ← map_sub, abs_mul, cornerBound, mul_assoc |_|, mul_assoc |_|]
  exact mul_le_mul_of_nonneg_left (b _ ε o fun p i => by simpa using near p i) (abs_nonneg _)

end IsTopForm
end SteinbergRankThree.Bundles
