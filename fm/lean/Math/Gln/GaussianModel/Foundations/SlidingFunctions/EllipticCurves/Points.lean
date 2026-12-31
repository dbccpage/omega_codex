import Gln.GaussianModel.Foundations.Motives.EllipticExample.Primes
import Gln.GaussianModel.Foundations.Motives.EllipticExample.Degree

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField WeierstrassCurve Affine Motives Motives.Example

variable {R K k : Type*} [CommRing R] [Field K] [Field k] [DecidableEq K]

theorem exists_change {W W' : Affine K} [W.IsElliptic] (c : VariableChange K) (e : W' = c • W) : ∃ φ : W'.Point →+ W.Point,
    ∀ x y h, ∃ h', φ (.some x y h) = .some (c.u ^ 2 * x + c.r) (c.u ^ 3 * y + c.s * c.u ^ 2 * x + c.t) h' := by
  obtain ⟨u, r, s, t⟩ := c
  have a₁ : W.a₁ = u * W'.a₁ - 2 * s := by simp [e, variableChange_def]
  have a₂ : W.a₂ = u ^ 2 * W'.a₂ + s * W.a₁ - 3 * r + s ^ 2 := by simp [e, variableChange_def]; ring
  have a₃ : W.a₃ = u ^ 3 * W'.a₃ - r * W.a₁ - 2 * t := by simp [e, variableChange_def]; ring
  have a₄ : W.a₄ = u ^ 4 * W'.a₄ + s * W.a₃ - 2 * r * W.a₂ + (t + r * s) * W.a₁ - 3 * r ^ 2 + 2 * s * t := by simp [e, variableChange_def]; ring
  have a₆ : W.a₆ = u ^ 6 * W'.a₆ - r * W.a₄ - r ^ 2 * W.a₂ - r ^ 3 + t * W.a₃ + t ^ 2 + r * t * W.a₁ := by simp [e, variableChange_def]; ring
  clear e
  dsimp only
  generalize (u : K) = u at *
  have on {x y} (h : W'.Nonsingular x y) : W.Nonsingular (u ^ 2 * x + r) (u ^ 3 * y + s * u ^ 2 * x + t) := by
    rw [← equation_iff_nonsingular, equation_iff, a₆, a₄, a₃, a₂, a₁]
    linear_combination u ^ 6 * (equation_iff ..).1 h.1
  let φ : W'.Point → W.Point := fun | .zero => 0 | .some _ _ h => .some _ _ (on h)
  refine ⟨.mk' φ ?_, fun _ _ h => ⟨on h, rfl⟩⟩
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) <;> try rfl
  change _ = Point.some _ _ (on h₁) + .some _ _ (on h₂)
  by_cases h : x₁ = x₂ ∧ y₁ = W'.negY x₂ y₂
  · rw [Point.add_of_Y_eq h.1 h.2, Point.add_of_Y_eq (by rw [h.1]) (by rw [h.1, h.2, negY, negY, a₃, a₁]; ring)]
  have hs := (isSlope_iff h₁ h₂).2 ⟨h, rfl⟩
  obtain ⟨g, gL⟩ := (isSlope_iff (L := u * W'.slope x₁ x₂ y₁ y₂ + s) (on h₁) (on h₂)).1 ⟨by linear_combination u ^ 3 * hs.1, by
    have := hs.2
    rw [negY] at this
    rw [negY, a₄, a₃, a₂, a₁]
    linear_combination u ^ 4 * this + u ^ 3 * s * hs.1⟩
  rw [Point.add_some h, Point.add_some g]
  simp only [φ, Point.some.injEq, gL, addY, negAddY, addX, negY, a₃, a₂, a₁]
  constructor <;> ring

theorem torsion_integral {i : R →+* K} {f : R →+* k} (H : IsPlace i f) (W : Affine R) {E : Affine K} (e : W.map i = E) {x y h} {n : ℕ}
    (hn : (n : k) ≠ 0) (z : n • (.some x y h : E.Point) = 0) : x ∈ Set.range i := by
  subst e
  by_contra hx
  obtain ⟨t, ht, ft⟩ := H.total x hx
  have t0 := right_ne_zero_of_mul_eq_one ht
  have one : (Point.some x y h).xRep 1 = i t * (Point.some x y h).xRep 0 := by simp [← ht, mul_comm]
  generalize Point.some x y h = P at z one
  have (n : ℕ) : ∃ c, f c = n ^ 2 ∧ (n • P).xRep 1 = i t * i c * (n • P).xRep 0 := by
    induction n using Nat.twoStepInduction with
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨1, by simpa using one⟩
    | more n hb hc =>
      obtain ⟨b, fb, hb⟩ := hb
      obtain ⟨c, fc, hc⟩ := hc
      have ne {Q : (W.map i).Point} {a} (h : Q.xRep 1 = a * Q.xRep 0) : Q.xRep 0 ≠ 0 := by have := xRep_ne Q; grind
      have n₁ := ne hc
      have n₂ := ne one
      obtain ⟨g, g0, hA, hB, -⟩ := sum_and_difference ((n + 1) • P) P (s := 1) (m := i t + i t * i c) (w := i t * i t * i c)
        (inv_ne_zero n₁) (inv_ne_zero n₂) (by field_simp) (by rw [one, hc]; field_simp) (by rw [one, hc]; field_simp)
      rw [← succ_nsmul, show (n + 1) • P - P = n • P by module] at hA hB
      let A := 1 - t * (t * c * (W.b₄ + W.b₆ * (t + t * c) + W.b₈ * (t * t * c)))
      let B := 2 * (1 + c) + t * (c * (W.b₂ + W.b₄ * (t + t * c) + W.b₆ * (t * t * c)))
      have fA : f A = 1 := by simp [A, ft]
      have A0 : i A ≠ 0 := fun e => by simp [(map_eq_zero_iff i H.injective).1 e] at fA
      replace hA : i A = _ := .trans (by simp [A]; ring) hA
      replace hB : i t * i B = _ := .trans (by simp [B, map_ofNat]; ring) hB
      obtain ⟨d, hd⟩ := H.of_linear (div_mul_cancel₀ (i B) A0) (by simp [fA])
      rw [eq_div_iff A0] at hd
      have fd : f d = 2 * (1 + f c) := by simpa [fA, B, ft, map_ofNat] using congrArg f (H.injective ((map_mul ..).trans hd))
      refine ⟨d - b, by rw [map_sub, fd, fc, fb]; push_cast; ring, mul_left_cancel₀ (mul_ne_zero g0 (ne hb)) ?_⟩
      rw [← hd, hA, hb] at hB
      rw [map_sub]
      linear_combination -hB
  obtain ⟨c, fc, hc⟩ := this n
  obtain rfl : c = 0 := by simpa [z, t0, map_eq_zero_iff i H.injective] using hc
  exact pow_ne_zero 2 hn (by rw [← fc, map_zero])

theorem exists_place {p : ℕ} (𝔭 : Ideal (𝓞 Qbar)) [𝔭.IsPrime] (hp : p.Prime) (m : (p : 𝓞 Qbar) ∈ 𝔭) :
    ∃ (R k : Type) (_ : CommRing R) (_ : Field k) (_ : IsAlgClosed k) (i : R →+* Qbar) (f : R →+* k) (j : 𝓞 Qbar →+* R),
    IsPlace i f ∧ (∀ x, i (j x) = x) ∧ (∀ x, f (j x) = 0 ↔ x ∈ 𝔭) ∧
    ∀ (σ : GalQ) (n : ℕ), (∀ x, σ • x - x ^ n ∈ 𝔭) → ∀ a, ∃ b, σ (i a) = i b ∧ f a ^ n = f b := by
  let R := Localization.AtPrime 𝔭
  let j := algebraMap (𝓞 Qbar) R
  have ne (d : 𝔭.primeCompl) : (d.1 : Qbar) ≠ 0 := fun e => d.2 (by simp_all)
  obtain ⟨i, hi⟩ : ∃ i : R →+* Qbar, ∀ x, i (j x) = x :=
    ⟨IsLocalization.lift (M := 𝔭.primeCompl) (g := algebraMap _ Qbar) fun d => (ne d).isUnit, IsLocalization.lift_eq _⟩
  obtain ⟨k, _, _, f, hf⟩ : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (f : R →+* k), ∀ x, f (j x) = 0 ↔ x ∈ 𝔭 :=
    ⟨AlgebraicClosure 𝔭.ResidueField, inferInstance, inferInstance, (algebraMap 𝔭.ResidueField _).comp (IsLocalRing.residue R),
      fun x => (map_eq_zero (algebraMap 𝔭.ResidueField _)).trans Ideal.algebraMap_residueField_eq_zero⟩
  have frac {x : Qbar} {n d : 𝓞 Qbar} (hd : d ∉ 𝔭) (e : x * d = n) : ∃ a, i a = x ∧ a * j d = j n := by
    have := IsLocalization.mk'_spec R n (⟨d, hd⟩ : 𝔭.primeCompl)
    exact ⟨_, mul_right_cancel₀ (ne ⟨d, hd⟩) (by rw [e, ← hi, ← hi, ← map_mul]; exact congrArg i this), this⟩
  have H : IsPlace i f := by
    refine ⟨(injective_iff_map_eq_zero i).2 fun a e => ?_, fun x hx => ?_⟩
    · obtain ⟨⟨n, d⟩, h : a * j d = j n⟩ := IsLocalization.surj 𝔭.primeCompl a
      obtain rfl : n = 0 := by simpa [hi, e] using (congrArg i h).symm
      exact (IsLocalization.map_units R d).mul_left_eq_zero.1 (h.trans (map_zero j))
    have no {n d : 𝓞 Qbar} (hd : d ∉ 𝔭) : x * d ≠ n := fun e => hx ((frac hd e).imp fun _ => And.left)
    obtain ⟨n, d, hd, h⟩ := exists_fraction 𝔭 hp m x
    replace h := h.resolve_left (no hd)
    have x0 : x ≠ 0 := left_ne_zero_of_mul (h ▸ ne ⟨d, hd⟩)
    obtain ⟨a, ha, e⟩ := frac (x := x⁻¹) (n := n) hd (by rw [← h, inv_mul_cancel_left₀ x0])
    refine ⟨a, by rw [ha, mul_inv_cancel₀ x0], ?_⟩
    have := (hf n).2 (by_contra (no · h))
    rwa [← e, map_mul, mul_eq_zero_iff_right ((hf d).not.2 hd)] at this
  refine ⟨R, k, _, _, ‹_›, i, f, j, H, hi, hf, fun σ e hσ a => ?_⟩
  have fσ (x : 𝓞 Qbar) : f (j (σ • x)) = f (j x) ^ e := by simpa only [map_sub, map_pow, sub_eq_zero] using (hf _).2 (hσ x)
  obtain ⟨⟨n, d⟩, h : a * j d = j n⟩ := IsLocalization.surj 𝔭.primeCompl a
  have hd : f (j (σ • d.1)) ≠ 0 := fσ _ ▸ pow_ne_zero _ ((hf _).not.2 d.2)
  obtain ⟨b, hb, h'⟩ := frac (x := σ (i a)) (n := σ • n) ((hf _).not.1 hd) (by
    change σ (i a) * σ d.1 = σ n
    rw [← hi, ← hi, ← h, map_mul, map_mul])
  exact ⟨b, hb.symm, mul_right_cancel₀ hd (by rw [← map_mul f b, h', fσ, fσ, ← h, map_mul, mul_pow])⟩

end GaussianFoundations.SlidingFunctions.Elliptic
