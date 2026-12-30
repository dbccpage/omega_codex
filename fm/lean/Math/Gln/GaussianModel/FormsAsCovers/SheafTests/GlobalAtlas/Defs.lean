import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.StandardLatticeFrames

noncomputable section
namespace FormsAsCovers.Tests.Global
open Grand Grand.𝔸 Grand.Limit FormsAsCovers.Tube NumberField
open scoped Matrix.Norms.Operator
variable {n : ℕ} {P Q : Type} [Divisors P]

def space (S : Set P) : Space S where
  Convex :=
    { carrier := {u | ∃ v : P → ℝ, IsConvex v ∧ u = v ∘ Subtype.val}
      zero_mem' := ⟨0, Divisors.unit_mem (zero_mem _), rfl⟩
      add_mem' := by rintro _ _ ⟨u, a, rfl⟩ ⟨v, b, rfl⟩; exact ⟨_, Divisors.add_mem a b, rfl⟩
      smul_mem' := by rintro c _ ⟨u, a, rfl⟩; exact ⟨_, Divisors.smul_mem c.2 a, rfl⟩ }
  sup_mem := by rintro _ _ ⟨u, a, rfl⟩ ⟨v, b, rfl⟩; exact ⟨_, Divisors.sup_mem a b, rfl⟩

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

def Frame.toGL : Frame n →* GL (Fin n) 𝔸 := (MulAut.conj (ratGL (coords n).mat)).toMonoidHom.comp adelic

variable (n) in
def frames : Subgroup (Frame n) := (linearGL n).comap Frame.toGL

theorem view_toGL (c : Chain n) (x : Frame n) : view c (Frame.toGL x) = look (view c 1) x := by simp [view, look, Frame.toGL, mul_smul]

def move (h : Frame n) (g : Flat.Label n) : Frame n := h * (Flat.frame g, 1)

structure IsChart {Y : Space Q} (c : Q → Chain n) (τ : Q → ℝ → ℝ) (N : ℕ) (δ ε : ℝ) (h : Frame n) (π : Patch Y (frank n) (Flat.Label n)) : Prop where
  frame {p} : 0 < π.e p → (Flat.frame (π.label p)).1 = (Matrix.of (π.label p)).transpose
  near {p} : 0 < π.e p → ‖(Flat.frame (π.label p)).1 - 1‖ ≤ ε
  linear {p} : 0 < π.e p → (Flat.frame (π.label p), 1) ∈ frames n
  stays {p} : 0 < π.e p → Stays (look (c p) (move h (π.label p)))
  accurate {p} : 0 < π.e p → Accurate (look (c p) (move h (π.label p))) N
  le {p} : 0 < π.e p → π.e p ≤ duration (look (c p) (move h (π.label p))) - (c p).zp N
  a {p} : 0 < π.e p → ∀ i, π.a i p = min (π.e p) (left (look (c p) (move h (π.label p))) i)
  b {p} : 0 < π.e p → ∀ i, π.b i p = min (π.e p) (right (look (c p) (move h (π.label p))) i)
  main {p} : 0 < π.e p → π.main p = τ p (-Real.log |(move h (π.label p)).1.1.det|) - duration (look (c p) (move h (π.label p)))
  core {p} {g : GL (Fin n) ℝ} : ‖g.1 - 1‖ ≤ δ → Stays (look (c p) (h * (g, 1))) → Accurate (look (c p) (h * (g, 1))) N →
    (c p).zp N < duration (look (c p) (h * (g, 1))) → Flat.frame (π.label p) = g ∧ π.e p = duration (look (c p) (h * (g, 1))) - (c p).zp N

structure Charts (S : Set P) (c : P → Chain n) (τ : P → ℝ → ℝ) (N : ℕ) where
  δ : ℝ
  ε : ℝ
  pos : 0 < δ
  small : ε ≤ 20⁻¹
  units : Flat.IsUnits c
  patch : frames n → Patch (space S) (frank n) (Flat.Label n)
  isChart (h : frames n) : IsChart (fun p : S => view (c p) 1) (τ ·) N δ ε h (patch h)
  convex (h : frames n) (i) : (space S).ConvexOn {p | 0 < (patch h).e p} fun p => left (look (view (c p) 1) (move h.1 ((patch h).label p))) i
  bounded : ∃ M ≥ 0, ∃ m : ℕ, ∀ h : frames n, ∃ H : P → ℝ, IsConvex H ∧ SizeLE H (M * size h.1.1 ^ m) ∧ (patch h).Bounded (H ∘ Subtype.val)

end FormsAsCovers.Tests.Global
