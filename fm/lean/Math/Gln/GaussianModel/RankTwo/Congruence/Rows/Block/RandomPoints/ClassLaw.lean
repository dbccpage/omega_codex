import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.RandomPoints.Defs
import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.LineIntegrals
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Laws

noncomputable section
namespace RankTwoForms.Congruence.Rows
open GaussianFoundations Maass Lattices Planes Points Filter Topology MeasureTheory
open scoped MatrixGroups
variable {p : RayPrime} {J : ℕ} {R ε : ℝ} {f : G → ℝ} {φ : Lattices.Lat × ℕ × ℕ → ℝ} {𝒰 : Ultrafilter ℝ}

namespace Passage

theorem eventually_classFn (h : IsClassFn (p.asIdeal ^ J) f) (j : 0 < J) (l : J ≤ p) : ∀ᶠ R in atTop, |∫ g, f g ∂marked R - lineLaw p f| ≤ 3 / p :=
  (random_mul (NeZero.ne (p.asIdeal ^ J)) 1 le_rfl (one_div_pos.2 (prime_pos p))).mono fun _ k => (h.random (ε := 1 / p) j l (by simpa using k)).trans_eq (by ring)

theorem secondSlope_mul {A : Type} [CommRing A] {r : FldInt →+* A} (m : IsUnit (r auxMu)) {δ : IntMat} (k : r (δ 0 1) = 0) (γ) : secondSlope r (γ * δ) = secondSlope r γ := by
  have e {u : A} (d : u ∣ r auxMu) (a b) : u * a * Ring.inverse (u * b) = a * Ring.inverse b := by
    rw [Ring.mul_inverse_rev]; linear_combination a * Ring.inverse b * Ring.mul_inverse_cancel _ (isUnit_of_dvd_unit d m)
  rw [secondSlope, ← e (map_dvd r (γ.carry_dvd δ)), secondSlope, ← e (u := r (δ 1 1)) (.trans (by simp [← δ.det_eq, k]) (map_dvd r δ.det_dvd)) (r _)]
  simp only [← map_mul r, IntMat.mul_entry]; simp [k, mul_comm]

theorem basisClass_mul (g : G) (δ) (k : δ ∈ keeps (p.asIdeal ^ p.1)) (c : p.residue (δ 1 0) = 0) : basisClass p (g * ofInt δ) = basisClass p g := by
  have b := p.mem_ideal.1 (Ideal.pow_le_self p.2.ne_zero (mem_keeps.1 k))
  have n := ne_zero_of_dvd_ne_zero p.residue_mu (map_dvd p.residue ((coord g).carry_dvd δ))
  obtain ⟨a, d⟩ : p.residue (δ 0 0) ≠ 0 ∧ p.residue (δ 1 1) ≠ 0 := by simpa [b] using residue_det_ne p δ
  have e i j : p.residue ((coord g * δ) i j) = p.residue (coord g i j) * p.residue (δ j j) / p.residue ((coord g).carry δ) := by
    rw [eq_div_iff n, mul_comm, ← map_mul, IntMat.mul_entry]; fin_cases j <;> simp [b, c]
  simp only [basisClass, firstSlope, mk_mul_ofInt, coord_mul, secondSlope_mul (p.isUnit_residuePow p.mu_notMem) (mem_keeps_pow.1 k), secondSlope_mul p.residue_mu.isUnit b]
  congr 4; simp only [← IntMat.det_eq, map_sub, map_mul, e]; field_simp

@[fun_prop] theorem measurable_basisClass (p) : Measurable (basisClass p) :=
  QuotientGroup.measurable_coe.prodMk (measurable_coord fun γ => ((firstSlope p γ).val, (secondSlope (p.residuePow p) γ).val))

end Passage
open Passage

@[fun_prop] theorem measurable_classOf (p) : Measurable (classOf p) := by rw [classOf_eq]; fun_prop

def classLaw (p : RayPrime) : Weight (Lattices.Lat × ℕ × ℕ) :=
  ((Weight.ofMeasure volume).prod ((slopes p).prod (slopes p))).map fun a => (a.1, a.2.1 % p, a.2.2)

instance : (classLaw p).IsMean := inferInstanceAs (Weight.map _ _).IsMean

theorem eventually_classOf (p : RayPrime) (m : Measurable φ) (b : ∀ z, |φ z| ≤ 1) :
    ∀ᶠ R in atTop, |∫ g, φ (classOf p g) ∂marked R - classLaw p φ| ≤ 3 / p := by
  have m' := m.comp (measurable_basisClass p)
  have h g δ k c := congrArg φ (basisClass_mul (p := p) g δ k c)
  have inv g : ∀ γ ∈ Γm (p.asIdeal ^ p.1), (φ ∘ basisClass p) (g * γ) = (φ ∘ basisClass p) g := by
    rintro _ ⟨γ, k, rfl⟩; exact (gamma_mem p.2.pos k).elim (h g γ)
  filter_upwards [random_mul (NeZero.ne (p.asIdeal ^ p.1)) (toLine p)⁻¹ le_rfl (one_div_pos.2 (prime_pos p))] with R k
  have a := k.near (measurable_out inv m') fun _ => b _
  simp only [out_eq inv, classOf_eq] at a ⊢
  rw [integral_map (by fun_prop) m'.aestronglyMeasurable] at a
  refine (abs_sub_le ..).trans ((add_le_add a (le_of_eq_of_le ?_ (abs_integral_sub_cell p.2.pos m' (fun _ => b _) h))).trans_eq (by ring))
  simp only [classLaw, cellMean, Weight.map_apply, Weight.prod_apply, Weight.IsFinite.comm (slopes p) (slopes p) fun y x => φ (_, y % p, x), ← slopes_zmod rfl le_rfl]
  congr! 4 with Λ
  refine (Weight.uniform _).congr fun x => ?_
  simp only [LinearMap.funLeft_apply]
  rw [← uniform_bijective (((Equiv.subRight (x.1 : ZMod p.1)).trans (.mulLeft₀ _ p.residue_mu)).trans (.inv _)).bijective, ← slopes_residue]
  congr! 2 with y
  rw [ZMod.val_cast_of_lt x.2]
  simp only [Function.comp, basisClass, mk_mul_ofInt, coord_mul]
  simp [firstSlope, secondSlope, Nat.mod_eq_of_lt x.2, IntMat.det, IntMat.mul_mem_even, mul_comm (p.residue auxMu)]

theorem abs_mean_classOf (u : (𝒰 : Filter ℝ) ≤ atTop) (p : RayPrime) (m : Measurable φ) (b : ∀ z, |φ z| ≤ 1) :
    |(mean 𝒰 fun g => φ (classOf p g)) - classLaw p φ| ≤ 3 / p :=
  le_of_tendsto ((tendsto_mean u _ (by fun_prop) ⟨1, fun _ => b _⟩).sub_const _).abs (u (eventually_classOf p m b))

def misses (p : RayPrime) (z : Lattices.Lat × ℕ × ℕ) : ℝ := if (z.2.1 : ZMod p.1) = z.2.2 then 1 else 0

@[fun_prop] theorem measurable_misses (p) : Measurable (misses p) :=
  (Measurable.of_discrete (f := fun z : ℕ × ℕ => if (z.1 : ZMod p.1) = z.2 then (1 : ℝ) else 0)).comp measurable_snd

theorem abs_misses_le (p z) : |misses p z| ≤ 1 := by unfold misses; split <;> simp

@[fun_prop] theorem bdd_misses {α : Type} (p : α → RayPrime) (z : α → _) : Bdd fun a => misses (p a) (z a) := ⟨1, fun _ => abs_misses_le ..⟩

theorem classLaw_misses : classLaw p (misses p) = 1 / p := by
  have h (y : ℕ) := slopes_residue (p := p) fun x => if (y : ZMod p.1) = x then 1 else 0
  simp [classLaw, misses, h, Weight.uniform_apply]

theorem classLaw_le (b : ∀ z, φ z ∈ Set.Icc 0 1) (h : ∀ Λ (y x : ℕ), (y : ZMod p.1) ≠ x → φ (Λ, y % p, x) ≤ φ (Λ, y, x)) :
    classLaw p φ ≤ (Weight.ofMeasure volume).prod ((slopes p).prod (slopes p)) φ + 1 / p := by
  have : Bdd φ := .of_mem b
  rw [← classLaw_misses, classLaw, Weight.map_apply, Weight.map_apply, ← Weight.map_add]
  refine Weight.mono _ fun ⟨Λ, y, x⟩ => ?_
  by_cases n : (y : ZMod p.1) = x <;> simp [misses, n, h]
  linarith [(b (Λ, y % p, x)).2, (b (Λ, y, x)).1]

theorem eventually_misses (p : RayPrime) : ∀ᶠ R in atTop, ∫ g, misses p (classOf p g) ∂marked R ≤ 4 / p :=
  (eventually_classOf p (measurable_misses p) (abs_misses_le p)).mono fun _ h => by
    rw [classLaw_misses] at h; linear_combination le_of_abs_le h

end RankTwoForms.Congruence.Rows
