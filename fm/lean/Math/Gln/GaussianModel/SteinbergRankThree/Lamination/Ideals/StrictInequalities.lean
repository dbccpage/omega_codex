import Gln.GaussianModel.SteinbergRankThree.Surface.Profile

namespace SteinbergRankThree.Lam.Ideals

open Maass Filter Topology

theorem eventually_lt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set Y} (c : IsCompact S) {f g : X → Y → ℝ} {x}
    (l : ∀ y ∈ S, f x y < g x y) (a : Continuous fun p : X × Y => f p.1 p.2 := by fun_prop)
    (b : Continuous fun p : X × Y => g p.1 p.2 := by fun_prop) : ∀ᶠ x in 𝓝 x, ∀ y ∈ S, f x y < g x y :=
  c.eventually_forall_of_forall_eventually fun y m => (isOpen_lt a b).mem_nhds (l y m)

variable {G : HaarGroup} {ψ φ χ : Profile G} {O S : Set G} {t : ℝ}

theorem exists_bump (c : IsCompact S) (n : O ∈ 𝓝ˢ S) (p : 0 ≤ t) : ∃ χ : Profile G, tsupport χ ⊆ O ∧ (∀ u ∈ S, χ u = t) ∧ χ.peak ≤ t := by
  obtain ⟨χ, -, s, e, l⟩ := (⊥ : Level G).exists_cutoff c (by rintro _ m _ (rfl : _ = 1); simpa) n
  exact ⟨t • χ, (χ.tsupport_smul_subset _).trans s, fun u m => by simp [e u m, p], by simpa [p] using mul_le_of_le_one_right p (Divisor.peak_le.2 l)⟩

theorem margin_triangle (H : ∀ u ∈ tsupport ψ, ∀ v ∈ tsupport φ, ψ u + φ v < χ (v * u)) :
    ∀ᶠ η : ℝ in 𝓝 0, ∀ u ∈ tsupport ψ ×ˢ tsupport φ, (ψ u.1 + η + (φ u.2 + η)) * (1 + η) < χ.lower (3 * η) (u.2 * u.1) := by
  simp only [Divisor.lower_apply]
  exact eventually_lt (IsCompact.prod ψ.hasCompactSupport φ.hasCompactSupport) fun u m => by simpa using H _ m.1 _ m.2

theorem margin_mul_le (H : ∀ u ∈ tsupport χ, χ u < ψ u + φ u) : ∃ η > 0, ∀ᶠ x : G × G in 𝓝 (1, 1),
    ∀ u ∈ tsupport χ, (χ u + η) * (1 + η) < ψ.lower (3 * η) u + φ.lower (3 * η) (x.2 * (u * x.1⁻¹)) :=
  (Eventually.curry_nhds (x := 0) (y := (1, 1)) (eventually_lt (f := fun (x : ℝ × G × G) u => (χ u + x.1) * (1 + x.1))
    (g := fun x u => (ψ u - 3 * x.1 ⊔ 0) ⊔ 0 + (φ (x.2.2 * (u * x.2.1⁻¹)) - 3 * x.1 ⊔ 0) ⊔ 0) χ.hasCompactSupport fun u m => by simpa using H u m)).exists_gt

theorem margin_le_mul (o : IsOpen O) (l : tsupport ψ ⊆ O) (p : 0 ≤ t) :
    ∃ χ : Profile G, tsupport χ ⊆ O ∧ ∀ᶠ x : G × G in 𝓝 (1, 1), ∀ u ∈ tsupport ψ, t < χ.lower (3 * 1) u ⊓ χ.lower (3 * 1) (x.2⁻¹ * (u * x.1)) := by
  obtain ⟨χ, c, e, -⟩ := exists_bump (t := t + 4) ψ.hasCompactSupport (o.mem_nhdsSet.2 l) (by positivity)
  exact ⟨χ, c, eventually_lt ψ.hasCompactSupport fun u m => by norm_num [e u m, add_sub_assoc]⟩

end SteinbergRankThree.Lam.Ideals
