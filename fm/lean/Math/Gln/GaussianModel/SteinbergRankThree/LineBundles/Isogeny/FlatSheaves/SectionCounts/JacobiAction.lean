import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SectionCounts.ScalarSections
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.Ulrich.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.TateCurve.ComplexPoints
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Counts
open Matrix
open scoped UpperHalfPlane
variable {S ι : Type} [Ring S] [Algebra ℂ S] [HasDim S] [Fintype ι] [DecidableEq ι] {τ : Bool → ℍ} {b m : ℕ}

def rotations (τ : ℍ) : Submonoid ℂ where
  carrier := {ε | ε ∈ turns τ ∧ ∀ z, ∃ u, (jacobi τ z).turn ε = (jacobi τ (ε * z)).scale u}
  one_mem' := ⟨one_mem _, fun _ => ⟨1, by ext <;> simp⟩⟩
  mul_mem' {ε δ} h k := ⟨mul_mem h.1 k.1, fun z => by
    obtain ⟨u, a⟩ := k.2 z
    obtain ⟨v, c⟩ := h.2 (δ * z)
    use u * v
    simp only [Pt.ext_iff, Pt.turn, Pt.scale, mul_assoc] at a c ⊢
    grind⟩

theorem mem_rotations {τ : ℍ} {ε : ℂ} {u : ℂ → ℂ} (h : ε ∈ turns τ) (e : ∀ z, jacobi τ (ε * z) = ((jacobi τ z).turn ε).scale (.exp (u z))) :
    ε ∈ rotations τ := ⟨h, fun z => ⟨(.exp (u z))⁻¹, by ext <;> simp [e]⟩⟩

omit [Fintype ι] [DecidableEq ι] in
theorem pencil_mem_rotations (e : τ true = .I) (p : Pencil ι) : .I ^ p.n ∈ rotations (τ p.flavour) := by
  cases f : p.flavour
  · obtain ⟨k, h⟩ := (p.even f).two_dvd
    rw [h, pow_mul, Complex.I_sq]
    exact pow_mem (mem_rotations (by simpa using int_mem_turns (τ := τ false) (-1)) fun z => (neg_one_mul z).symm ▸ jacobi_neg _ z) _
  · exact e ▸ pow_mem (mem_rotations (I_mem_turns rfl) jacobi_I_mul) _

theorem segre_factors (e : τ true = .I) (ρ : ℕ) (p : Pencil ι) : ∃ (a : ι → ℂ) (g : Fin 2 → (ι → ℂ) → ℂ),
    (∀ c, IsScalar (τ p.flavour) ((2 * ρ ^ 2 : ℂ) • p.form) a (g c)) ∧ ∀ x r, ∃ u, ∀ c,
      (jacobi (τ p.flavour) (ρ * x p.a)).segre ((jacobi (τ p.flavour) (ρ * x p.b)).turn (.I ^ p.n)) r c = u * g c x := by
  obtain ⟨t, k⟩ := pencil_mem_rotations e p
  let v : ι → ℂ := Pi.single p.a 1 - Pi.single p.b (Complex.I ^ p.n)
  have h i : v i ∈ turns (τ p.flavour) := by
    obtain rfl | n := eq_or_ne i p.a
    · simp [v, p.ne]
    obtain rfl | n' := eq_or_ne i p.b
    · simpa [v, n] using mul_mem (int_mem_turns (-1)) t
    · simpa [v, n, n'] using int_mem_turns (τ := τ p.flavour) 0
  refine ⟨(ρ * ((1 + τ p.flavour) / 2) : ℂ) • star v, fun c x => (jacobi (τ p.flavour) (ρ * v ⬝ᵥ x)).x c, fun c => ?_, fun x r => ?_⟩
  · convert isScalar_dot h (Sec.scale (jacobi_x_mem _ c) ρ) using 2 <;> simp [mul_comm, Pencil.form, form, v]
  obtain ⟨u, k⟩ := k (ρ * x p.b)
  have s (P Q : Pt ℂ) c : P.segre (Q.scale u) r c = u ^ 2 * P.segre Q r c := by
    fin_cases r <;> fin_cases c <;> simp [Pt.segre] <;> ring
  have d : ρ * v ⬝ᵥ x = ρ * x p.a - .I ^ p.n * (ρ * x p.b) := by simp [v]; ring
  simp only [k, s, jacobi_segre, d, ← mul_assoc]
  exact ⟨_, fun _ => rfl⟩

def near (b ρ : ℕ) (H : Twist ι) : Twist ι := (b : ℂ) • 1 + (2 * ρ ^ 2 : ℂ) • H

def diagonals (γ : Bool → ι → ℤ) : Twist ι := fun f => diagonal fun i => γ f i

def Sharp.graded (W : Sharp S ι τ b) (ρ : ℕ) (γ : Bool → ι → ℤ) : Submodule S ((Bool → ι → ℂ) → W.M) :=
  W.F.sections (near b ρ (diagonals γ)) fun f j => γ f j * ρ * (1 + τ f) / 2

theorem Sharp.graded_add (W : Sharp S ι τ b) (ρ : ℕ) (γ f j) (n : ℤ) {d c} (hd : d = 2 * n) (hc : c = (n * (1 + τ f) / 2 : ℂ)) : ∃ K a,
    (∀ g ∈ Sec (τ f) d c, IsScalar (τ f) K a fun x => g (ρ * x j)) ∧ W.graded ρ (γ + Pi.single f (Pi.single j n)) =
      W.F.sections (near b ρ (diagonals γ) + Pi.single f K) ((fun f j => (γ f j * ρ * (1 + τ f) / 2 : ℂ)) + Pi.single f a) := by
  have h i : (Pi.single j 1 : ι → ℂ) i ∈ turns (τ f) := by simpa [Pi.single_apply] using int_mem_turns (τ := τ f) (if i = j then 1 else 0)
  refine ⟨(ρ ^ 2 * d : ℂ) • form (Pi.single j 1), (ρ * c) • Pi.single j 1, fun g p => by simpa using isScalar_dot h (Sec.scale p ρ), ?_⟩
  subst hd hc
  unfold graded
  congr 1 <;> funext f' <;> obtain rfl | z := eq_or_ne f' f
  · ext i k
    simp [near, diagonals, form, diagonal_apply, vecMulVec_apply, Pi.single_apply]
    grind
  · simp [near, diagonals, z]
  · ext i
    simp [Pi.single_apply]
    grind
  · simp [z]

abbrev Sharp.stage (e : τ true = .I) (W : Sharp S ι τ b) (ρ : ℕ) {κ : ℝ} (h : 0 < κ) : Ulrich.Stage S ι (parameter (τ false)) where
  X := Bool → ι → ℂ
  M := W.M
  P f j x := jacobi (τ f) (ρ * x f j)
  lies f j x := by
    cases f
    · exact jacobi_lies _ _
    · simpa [e, parameter_I] using jacobi_lies .I (ρ * x true j)
  ne_zero f j x := Fin.exists_fin_two.1 (jacobi_ne_zero _ _)
  W := W.graded ρ
  small _ := inferInstanceAs (FinDim (W.F.sections _ _))
  mem_iff f j γ Φ := by
    obtain ⟨K, a, p, k⟩ := W.graded_add ρ γ f j 1 (d := 2) (c := (1 + τ f) / 2) rfl (by simp)
    exact k ▸ Sheaf.mem_sections_iff (p _ (jacobi_x_mem _ 0)) (p _ (jacobi_x_mem _ 1)) fun _ => Fin.exists_fin_two.1 (jacobi_ne_zero _ _)
  η_mem f j γ Φ m := by
    obtain ⟨K, a, p, k⟩ := W.graded_add ρ γ f j 2 (d := 4) (c := 1 + τ f) rfl (by simp)
    exact k ▸ Sheaf.smul_mem_sections (p _ (jacobi_η_mem _)) m
  κ := κ
  κ_pos := h

def withPencils (γ : Bool → ι → ℤ) (p : Fin m → Pencil ι) : Twist ι := diagonals γ + ∑ j, Pi.single (p j).flavour (p j).form

theorem Sharp.segre_le (e : τ true = .I) (W : Sharp S ι τ b) (ρ : ℕ) {κ : ℝ} (h : 0 < κ) (γ) (p : Fin m → Pencil ι) : ∃ c,
    realDim ((Submodule.pi .univ fun _ => (W.stage e ρ h).W γ).map ((W.stage e ρ h).segre p)) ≤ realDim (W.F.sections (near b ρ (withPencils γ p)) c) := by
  choose a g k u hu using fun j => segre_factors e ρ (p j)
  have mem {A c Φ} (z : Φ ∈ W.F.sections A c) (r : Fin m → Fin 2) (s : Finset (Fin m)) : (fun x => (∏ j ∈ s, g j (r j) (x (p j).flavour)) • Φ x) ∈
      W.F.sections (A + (2 * ρ ^ 2 : ℂ) • ∑ j ∈ s, (Pi.single (p j).flavour (p j).form : Twist ι))
        (c + ∑ j ∈ s, Pi.single (p j).flavour (a j)) := by
    induction s using Finset.cons_induction with
    | empty => simpa using z
    | cons j s _ ih =>
      simpa only [Finset.sum_cons, Finset.prod_cons, mul_smul, smul_add, Pi.single_smul, add_comm, add_left_comm, add_assoc]
        using Sheaf.smul_mem_sections (k j (r j)) ih
  let out : ((Bool → ι → ℂ) → W.M) →ₗ[S] (Fin m → Fin 2) → (Bool → ι → ℂ) → W.M :=
    .pi fun r => .pi fun x => (∏ j, u j (x (p j).flavour) (r j)) • .proj x
  use (fun f j => (γ f j * ρ * (1 + τ f) / 2 : ℂ)) + ∑ j, Pi.single (p j).flavour (a j)
  refine le_trans ?_ (realDim_map_le out _)
  apply realDim_mono
  rintro _ ⟨Φ, z, rfl⟩
  rw [near, withPencils, smul_add, ← add_assoc]
  refine ⟨_, sum_mem fun r (_ : r ∈ Finset.univ) => mem (z r trivial) r .univ, ?_⟩
  ext r x
  simp [out, Ulrich.Stage.segre, Ulrich.segreTensorMatrix, hu, Finset.prod_mul_distrib, mul_smul]
