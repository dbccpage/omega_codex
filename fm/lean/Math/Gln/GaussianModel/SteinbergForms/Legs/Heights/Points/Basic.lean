import Gln.GaussianModel.SteinbergForms.Legs.Heights.Points.DegreeOnePrimes
import Gln.GaussianModel.SteinbergForms.Legs.Ordinary.PolarisedVarietyCongruences
import Gln.GaussianModel.SteinbergForms.Legs.Points.Basic
import Gln.GaussianModel.SteinbergForms.Legs.Points.HeightsAndCongruences
import Gln.GaussianModel.SteinbergForms.Legs.Points.FlagIdeals
import Gln.GaussianModel.SteinbergForms.Legs.Points.CommonSize

noncomputable section
namespace SteinbergForms.Legs.Heights
open NumberField Abelian CM Matrix Filter Theta GaussianFoundations Maass
open Fintype (card)
open scoped Classical

variable [Datum] {α : Type} [Finite α] {s : Set Col} {g h k : (Full D)ˣ} {a : α → D × ℝ} {w u δ C : ℝ} {N : ℕ} {x : Problem D Ix α}

theorem ideal_eq {A A' : Torus D Ix} {y : Polarised A} {z : Polarised A'} {r : ℝ} (l : r ≤ 1) (a : y.weight = z.weight) (b : ∀ k, z.weight k = if k.1 = column then r else 1)
    {c} (e : ∀ k l, l.1 = column → y.frame k l = c * z.frame k l) (ν) : y.ideal ν = z.ideal ν := by
  have u := (isUnit_iff_isUnit_det _).1 (isUnit_frame z)
  ext f
  simpa using pull_mem_ideal (f := f) (ν := ν) a isUnit_one ((one_mul _).trans (z.frame.mul_nonsing_inv_cancel_left _ u).symm) fun i j h => by
    have k : j.1 = column := by rw [b, b] at h; grind
    simp only [mul_apply, e _ j k, mul_left_comm _ c, ← Finset.mul_sum]
    rw [← mul_apply, nonsing_inv_mul _ u, one_apply_ne (ne_of_apply_ne _ h.ne'), mul_zero]

theorem eventually_mul_multiples (l r : Full D) (z : N ≠ 0) : ∀ᶠ q in divisible, ∀ y ∈ Adelic.multiples D ∅ q, l * y * r ∈ Adelic.multiples D ∅ N := by
  obtain ⟨a, p, x⟩ := exists_smul_multiples l
  obtain ⟨b, q, y⟩ := exists_smul_multiples r
  filter_upwards [eventually_dvd (N := a * b * N) (by positivity)] with _ d t m
  rw [← smul_mem_multiples (mul_ne_zero p q), ← smul_mul_smul_comm, ← smul_mul_assoc]
  simpa only [one_mul, mul_one] using Addr.mul_mem_multiples (Addr.mul_mem_multiples x (Addr.multiples_le d.2 m)) y

structure Fine (g : (Full D)ˣ) (a : α → D × ℝ) (N : ℕ) : Prop where
  pos : 0 < N
  order (j) : N • (a j).1 ∈ lattice 1
  lattice : ∀ y ∈ Adelic.multiples D ∅ N, ∀ x ∈ integers, x * (g⁻¹.1 * y * g) ∈ integers
  site (j) : ∀ y ∈ Adelic.multiples D ∅ N, Alg.of FullAdeleRing (a j).1 * (g⁻¹.1 * y * g) ∈ integers

theorem exists_fine (g) (a : α → D × ℝ) : ∃ N, Fine g a N := by
  obtain ⟨l, z, h⟩ := exists_mul_multiples
  obtain ⟨r, y, k⟩ := exists_multiples_le
  choose o p m using fun j => exists_smul_lattice 1 (a j).1
  obtain ⟨N, ⟨pos, -⟩, one, two, three⟩ := ((eventually_dvd one_pos).and ((eventually_all.2 fun j => eventually_dvd (p j).bot_lt).and
    ((eventually_mul_multiples g⁻¹.1 g z).and (eventually_all.2 fun j => eventually_mul_multiples (Alg.of FullAdeleRing (a j).1 * g⁻¹.1) g y)))).exists
  exact ⟨N, pos, fun j => (one j).2.elim fun c e => by rw [e, mul_nsmul]; exact nsmul_mem (m j) c, fun y m x i => (h x i _ (two y m)).1,
    fun j y m => by simpa only [mul_assoc] using k (three j y m)⟩

def long : Finset Ix := {column} ×ˢ .univ

@[simp] theorem mem_long {i} : i ∈ long ↔ i.1 = column := by simp only [long, Finset.mem_product]; simp
@[simp] theorem card_long : long.card = n := by simp [long]

structure At (s : Set Col) (g : (Full D)ˣ) (a : α → D × ℝ) (w u δ : ℝ) (x : Problem D Ix α) : Prop where
  w_pos : 0 < w
  u_pos : 0 < u
  fits : g ∈ fits s
  torus : x.A = point s
  lattice : x.Λ = lattice g
  site (j) : Alg.of FullAdeleRing (x.site j) * g.1 - Alg.of FullAdeleRing (a j).1 ∈ integers
  weight (i) : x.weight i = if i.1 = column then (modulus g)⁻¹ else 1
  order (j) : x.order j = (a j).2 / u
  above : Above δ (w • polar s (realMat g.1)) (u • x.H)

omit [Finite α] in
theorem exists_at (f : g ∈ fits s) (B : GL (Fin n) Qbar) (a : α → D × ℝ) (p : 0 < w) (d : 0 < δ) : ∃ u x, At s g a w u δ x ∧ x.frame = axes B :=
  let ⟨_, ample, u, q, h⟩ := exists_above (polarised s g B) p d
  ⟨u, .of (polarised s g B) (fun j => (torsion g (a j).1, (a j).2)) ample u, ⟨p, q, f, rfl, rfl, fun _ => torsion_spec .., fun _ => rfl, fun _ => rfl,
    by simpa only [polarised_pol, f, ite_true, Problem.of_H] using h.self_of_nhds (Polarised.posDef _).1⟩, rfl⟩

def Bounded (s : Set Col) (a : α → D × ℝ) (w C : ℝ) : Prop := ∀ j, |(a j).2| ^ card Ix ≤ C * (w ^ card Ix * (polarised s 1 1).size)

theorem vol_eq (f : g ∈ fits s) : (point s).vol (lattice g) (polar s (realMat g.1)) = modulus g ^ n * (polarised s 1 1).size := by
  have := modulus_pos g
  rw [← size_polarised f 1, Polarised.size]; simp only [polarised_weight, polarised_pol, polarised_Λ, f, ite_true, ← mem_long]; simp [-mem_long]; field

namespace At
variable (A : At s g a w u δ x)
include A
omit [Finite α]

theorem approx (b : Bounded s a w C) {B : GL (Fin n) Qbar} (same : x.frame = axes B ∨ 1 ≤ modulus g ∧ ∃ c, ∀ k l, l.1 = column → x.frame k l = c * axes B k l) :
    x.Approx (polarised s g B) w (fun j => (torsion g (a j).1, (a j).2)) u C δ := by
  refine ⟨A.torus, A.w_pos, A.u_pos, A.lattice.symm, fun j => A.lattice ▸ sub_mem_comm_iff.1 (sub_torsion_mem.2 (A.site j)), fun j ν => ?_,
    by simpa only [polarised_pol, A.fits, ite_true] using A.above, size_polarised A.fits B ▸ b⟩
  have e : x.polarised.weight = (polarised s g B).weight := funext A.weight
  rw [A.order, mul_div_cancel₀ _ A.u_pos.ne']
  obtain f | ⟨l, c, f⟩ := same
  · simp only [Polarised.ideal, e, Problem.polarised_frame, polarised_frame, f]
  exact (ideal_eq (inv_le_one_of_one_le₀ l) e (fun _ => rfl) f _).symm

theorem gives {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) (b : Bounded s a w C) {B : GL (Fin n) Qbar}
    (same : x.frame = axes B ∨ 1 ≤ modulus g ∧ ∃ c, ∀ k l, l.1 = column → x.frame k l = c * axes B k l) (γ t) :
    x.Gives W (conf W w a s g B γ t) γ (Real.exp t * u) C δ := (A.approx b same).gives W γ t

end At

omit [Finite α] in
theorem At.exists_neighbour (A : At s (h * g) a w u δ x) (f : Fine g a N) {Q : QPlace} (l : N < Q.p) (m : k⁻¹.1 - 1 ∈ Adelic.multiples D ∅ N)
    (real : realMat k.1 = 1) (mod : modulus k = Q.p) {B : Matrix Ix Ix Qbar} (inj : B.mulVec.Injective) :
    ∃ y, y.frame = B ∧ At s (h * k * g) a w u δ y ∧ Problem.Neighbour Q long y x := by
  have e (z : Full D) : z * (h * g).1 = z * (h * k * g).1 + z * (h * k * g).1 * (g⁻¹.1 * (k⁻¹.1 - 1) * g) := by simp [mul_assoc, mul_sub, sub_mul]
  have le : CM.lattice (h * k * g) ≤ x.Λ := fun z i => by rw [A.lattice, mem_lattice, e]; exact add_mem i (f.lattice _ m _ i)
  have real : realMat (h * k * g).1 = realMat (h * g).1 := by simp [real]
  have fit : h * k * g ∈ CM.fits s := A.fits.imp_right (real ▸ ·)
  have mod : modulus (h * k * g) = Q.p * modulus (h * g) := by simp [mod]; ring
  refine ⟨{ polarised s (h * k * g) 1 with
      A := x.A, H := x.H, ample := x.ample.mono le, frame := B, injective := inj, site j := torsion (h * k * g) (a j).1, order := x.order }, rfl,
    ⟨A.w_pos, A.u_pos, fit, A.torus, rfl, fun _ => torsion_spec .., fun _ => rfl, A.order, real ▸ A.above⟩,
    ⟨fun i j e => by simp only [mem_long] at e; simp only [A.weight, e], fun i => ?_, rfl, ?_, fun j => ⟨N, (Nat.coprime_of_lt_prime f.pos.ne' l Q.prime).symm, ?_⟩⟩,
    rfl, rfl, le, fun j => ?_⟩
  · simp only [polarised_weight, A.weight, mod, mem_long]; split <;> ring
  · have := vol_eq fit
    rw [mod, mul_pow, mul_assoc (_ ^ n), ← vol_eq A.fits, real, Torus.vol, Torus.vol, ← mul_assoc (_ ^ n)] at this
    have z := (Torus.vol_pos (A := point s) (Λ := CM.lattice 1) (polarised s (h * g) 1).posDef).ne'
    simp only [polarised_pol, A.fits, ite_true] at z
    simp only [A.torus, A.lattice, polarised_Λ, Torus.vol, mul_right_cancel₀ (right_ne_zero_of_mul z) this, card_long]; ring
  · exact (Submodule.Quotient.mk_eq_zero _).2 (smul_torsion_mem.2 (f.order j))
  have t := torsion_spec (h * k * g) (a j).1
  dsimp only; rw [A.lattice, mem_lattice, map_sub, sub_mul, e]
  convert sub_mem (add_mem t (add_mem (f.lattice _ m _ t) (f.site j _ m))) (A.site j) using 1
  rw [sub_mul _ (Alg.of FullAdeleRing (a j).1)]; abel

omit [Finite α] in
theorem Fine.leAt (f : Fine g a N) {p j : ℕ} (c : j.Coprime p) {φ : D →ₗ[ℚ] D} {d : D} (e : ∀ a, φ a = a * d)
    (m : j • (h⁻¹.1 * Alg.of FullAdeleRing d * k.1) ∈ Adelic.multiples D ∅ N) : LeAt p ((CM.lattice (h * g)).map (φ.restrictScalars ℤ)) (CM.lattice (k * g)) := by
  rintro _ ⟨z, i, rfl⟩
  refine ⟨j, c, (Submodule.Quotient.mk_eq_zero _).2 (?_ : j • φ z ∈ _)⟩
  have := f.lattice _ m _ (mem_lattice.1 i)
  simp only [mul_smul_comm, smul_mul_assoc] at this
  rw [mem_lattice, e, map_nsmul, smul_mul_assoc]; simpa [mul_assoc] using this

theorem precedes {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) [HasAdic W] {Y : Type} {B : GL (Fin n) Qbar} {c : Y → Motives.GalQ → ℝ → Config L α} {R : Prime → Y → Prop} (b : Bounded s a w C)
    (h : ∀ δ ∈ Set.Ioo 0 1, ∃ u x, At s g a w u δ x ∧ x.frame = axes B.1 ∧ ∃ h > 0, ∀ᶠ P in Prime.large, ∀ i, R P i → ∃ (Q : _) (y : Problem D Ix α) (r : ℝ), P.Has Q ∧
      (∀ γ t, y.Gives W (c i γ t) γ (Real.exp t * (r * u)) C δ) ∧ Problem.Specialises Q (.id _) y x h δ r) : Precedes W (conf W w a s g B) c R := by
  refine Problem.reduces_fixed (V := D) (ι := Ix) W C fun δ m => ?_
  obtain ⟨u, x, A, e, h, h0, k⟩ := h δ m
  obtain ⟨p₀, k⟩ := exists_of_large k
  refine ⟨x, u, fun _ => A.gives W b (.inl e) .., h, h0, p₀, ?_⟩
  rintro _ ⟨i, γ, t⟩ P _ ⟨rfl, rfl, r⟩ l
  obtain ⟨Q, y, r, has, g, k⟩ := k (γ⁻¹ • P) l i r
  exact ⟨γ, Q, has, by simp, y, r, by rw [mul_left_comm]; exact g γ t, Real.exp_pos t, by rwa [inv_mul_cancel, mul_div_cancel_right₀ _ (Real.exp_ne_zero t)]⟩

end SteinbergForms.Legs.Heights
