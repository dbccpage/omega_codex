import Gln.GaussianModel.RankTwo.Points.RandomPoints.RegularDirections
import Gln.GaussianModel.RankTwo.Points.Blocks.VanishingMeanErrors
import Gln.GaussianModel.RankTwo.Points.RowBasisChange

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations Maass Lattices Planes Filter Topology Finset MeasureTheory
open Weight (uniform)
variable {p : RayPrime} {J : ℕ} {N : Ideal FldInt} {ε : ℝ}

theorem mem_keeps_pow {γ} : γ ∈ keeps (p.asIdeal ^ J) ↔ p.residuePow J (γ 0 1) = 0 := mem_keeps.trans p.mem_ideal_pow

theorem cast_residuePow (j : 0 < J) (a) : ZMod.castHom (dvd_pow_self p.1 j.ne') (ZMod p.1) (p.residuePow J a) = p.residue a := by
  obtain ⟨n, -, d⟩ := p.exists_nat_mem J a
  have x := p.mem_ideal_pow.1 d; have y := p.mem_ideal.1 (Ideal.pow_le_self j.ne' d)
  rw [map_sub, sub_eq_zero] at x y; simp only [x, y, map_natCast]

theorem gamma_mem (j : 0 < J) {γ} (m : γ ∈ gamma (p.asIdeal ^ J)) : γ ∈ keeps (p.asIdeal ^ J) ∧ p.residue (γ 1 0) = 0 :=
  ⟨gamma_le_keeps m, by simp [γ.corner_eq, p.mem_ideal.1 (Ideal.pow_le_self j.ne' m.2.2.2.1)]⟩

theorem residue_det_ne (p : RayPrime) (γ : IntMat) : p.residue (γ 0 0) * p.residue (γ 1 1) - p.residue (γ 0 1) * p.residue (γ 1 0) ≠ 0 := by
  simpa [← γ.det_eq] using ne_zero_of_dvd_ne_zero p.residue_mu (map_dvd _ γ.det_dvd)

theorem uniform_bijective {α β : Type} [Fintype α] [Fintype β] {e : α → β} (h : e.Bijective) (f : β → ℝ) : (uniform α fun a => f (e a)) = uniform β f := by
  simp only [Weight.uniform_apply, h.sum_comp, Fintype.card_of_bijective h]

theorem slopes_zmod {N : ℕ} [NeZero N] (e : N = p.1 ^ J) (l : J ≤ p) (f : ZMod N → ℝ) : (slopes p fun ζ => f ζ) = uniform _ f := by
  subst e
  simpa using (slopes_mod l (f ·)).trans (uniform_bijective (e := fun ρ : Fin (p.1 ^ J) => (ρ.1 : ZMod (p.1 ^ J)))
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨fun x => ⟨⟨x.val, x.val_lt⟩, by simp⟩, by simp⟩) f)

theorem slopes_residue (f : ZMod p.1 → ℝ) : (slopes p fun ζ => f ζ) = uniform _ f := slopes_zmod (pow_one _).symm p.2.pos f

def cellMean (p : RayPrime) (J : ℕ) : Weight IntMat :=
  ((uniform (ZMod (p.1 ^ J))).prod (uniform (ZMod p.1))).map fun a => .upper a.1.val * .slide a.2.val

instance : (cellMean p J).IsMean := inferInstanceAs (Weight.map _ _).IsMean
instance : (cellMean p J).IsFinite := inferInstanceAs (Weight.map _ _).IsFinite

local instance [NeZero N] : Fintype (IntMat ⧸ gamma N) := .ofFinite _

theorem cell_mem (j : 0 < J) {γ δ : IntMat} {x x' k k' : FldInt} (e : δ = (.upper x * γ * .slide k)⁻¹ * (.upper x' * .slide k')) (n : p.residue (γ 1 1) ≠ 0)
    (a : p.residuePow J ((x' - x) * γ 1 1) = p.residuePow J (γ 0 1)) (b : p.residue (k' * γ.det) = p.residue ((k * γ 1 1 + γ.low) * γ 1 1)) :
    δ ∈ keeps (p.asIdeal ^ J) ∧ p.residue (δ 1 0) = 0 := by
  have u : δ 0 1 = (x' - x) * γ 1 1 - γ 0 1 := by simp [e, Matrix.mul_apply, IntMat.mul_mem_even, Matrix.vecMul, dotProduct]; ring
  have v : γ 1 1 * δ 1 0 = auxMu * (k' * γ.det - (k * γ 1 1 + γ.low) * γ 1 1) - auxMu ^ 2 * k' * (k * γ 1 1 + γ.low) * δ 0 1 := by
    rw [u, ← γ.det_eq]; simp [e, Matrix.mul_apply, IntMat.mul_mem_even, Matrix.vecMul, dotProduct, γ.corner_eq]; ring
  rw [← sub_eq_zero, ← map_sub] at a b; rw [← u] at a
  refine ⟨mem_keeps_pow.2 a, mul_left_cancel₀ n ?_⟩
  rw [← map_mul, v, map_sub, map_mul, b, map_mul, ← cast_residuePow j (δ 0 1), a]; simp

theorem abs_sub_cellMean (j : 0 < J) {f : IntMat → ℝ} (b : ∀ γ, |f γ| ≤ 1) (h : ∀ γ δ, δ ∈ keeps (p.asIdeal ^ J) → p.residue (δ 1 0) = 0 → f (γ * δ) = f γ) :
    |(uniform (IntMat ⧸ gamma (p.asIdeal ^ J)) fun q => f q.out) - cellMean p J f| ≤ 2 / p := by
  have := gamma_normal (p.asIdeal ^ J)
  let w := (uniform (IntMat ⧸ gamma (p.asIdeal ^ J))).map (·.out)
  let π := ZMod.castHom (dvd_pow_self p.1 j.ne') (ZMod p.1)
  have low (x) : p.residue x = π (p.residuePow J x) := (cast_residuePow j x).symm
  have inv {f : IntMat → ℝ} (h : ∀ γ, ∀ δ ∈ gamma (p.asIdeal ^ J), f (γ * δ) = f γ) (a c : IntMat) : (w fun γ => f (a * γ * c)) = w f := by
    refine (Weight.congr (uniform _) fun q => ?_).trans (uniform_bijective ((Equiv.mulLeft (a : _ ⧸ gamma (p.asIdeal ^ J))).trans (.mulRight (c : _ ⧸ _))).bijective (f ·.out))
    obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul (gamma (p.asIdeal ^ J)) (a * q.out * c)
    simpa [← e] using (h (a * q.out * c) δ δ.2).symm
  have rare : w.prob {γ | p.residue (γ 1 1) = 0} ≤ 1 / p := calc
    _ = uniform (ZMod p.1) fun k => w fun γ => if p.residue ((1 * γ * .upper k.val) 1 1) = 0 then 1 else 0 := by
      simp only [inv (f := fun γ => if p.residue (γ 1 1) = 0 then 1 else 0) fun γ δ m => by
        obtain ⟨e, -, a, -, d⟩ := gamma_mono (Ideal.pow_le_self j.ne') m
        simp only [p.mem_ideal, map_sub, sub_eq_zero] at a d
        simp [Matrix.mul_apply, e, a, d]]
      simp [Weight.ite_const]
    _ ≤ _ := by
      rw [← Weight.IsFinite.comm]
      refine w.le_const fun γ => ?_
      rw [Weight.uniform_apply, sum_boole, ZMod.card]; gcongr
      refine Nat.cast_le_one.2 (card_le_one.2 fun x a y b => ?_)
      simp [Matrix.mul_apply] at a b
      apply mul_left_cancel₀ (residue_det_ne p γ)
      linear_combination (p.residue (γ 0 0) * y + p.residue (γ 0 1)) * (b - a) + p.residue (γ 0 0) * (x - y) * b
  let g (γ) := uniform (ZMod (p.1 ^ J)) fun x => uniform (ZMod p.1) fun k => f (.upper x.val * γ * .slide k.val)
  have mean : w g = w f := by
    simp only [g, Weight.IsFinite.comm (uniform (ZMod _)) w,
      inv fun γ δ m => (gamma_mem j m).elim (h γ δ)]
    simp
  have good γ (n : p.residue (γ 1 1) ≠ 0) : g γ = cellMean p J f := by
    obtain ⟨u, e⟩ : ∃ u, p.residuePow J (u * γ 1 1) = 1 := by
      obtain ⟨u, e⟩ := (p.isUnit_residuePow (k := J) (mt p.mem_ideal.1 n)).exists_left_inv
      exact ⟨u.val, by simpa using e⟩
    obtain ⟨v, det⟩ := (ne_zero_of_dvd_ne_zero p.residue_mu (map_dvd _ γ.det_dvd)).isUnit.exists_left_inv
    refine .trans (Weight.congr _ fun x => ?_) (uniform_bijective (Equiv.addRight (p.residuePow J (γ 0 1 * u))).bijective _)
    refine .trans (Weight.congr _ fun k => ?_)
      (uniform_bijective ((Equiv.mulRight₀ _ (mul_ne_zero (left_ne_zero_of_mul_eq_one det) (pow_ne_zero 2 n))).trans (.addRight (v * p.residue (γ.low * γ 1 1)))).bijective _)
    refine ((cell_mem j rfl n ?_ ?_).elim (h _ _)).symm.trans (congrArg f (mul_inv_cancel_left ..))
    · simp at e ⊢; linear_combination p.residuePow J (γ 0 1) * e
    simp; linear_combination (k * p.residue (γ 1 1) + p.residue γ.low) * p.residue (γ 1 1) * det
  have a γ : |g γ| ≤ 1 := Weight.abs_le_const _ fun _ => Weight.abs_le_const _ fun _ => b _
  have : Bdd g := ⟨1, a⟩
  have := (w.abs_sub_le (f := g) (g := fun _ => cellMean p J f)).trans <| w.le_add_prob (g := fun _ => 0) (c := 2) {γ | p.residue (γ 1 1) = 0}
    (fun γ n => by simp [good γ n]) fun γ _ => by grw [abs_sub, a, (cellMean p J).abs_le_const b]; norm_num
  grw [rare, mean] at this
  simpa [div_eq_inv_mul, w] using this

structure IsClassFn (N : Ideal FldInt) (f : G → ℝ) : Prop where
  measurable : Measurable f
  abs_le (B) : |f B| ≤ 1
  mul (B) {γ} : γ ∈ keeps N → f (B * ofInt γ) = f B

theorem out_eq {H : Subgroup G} {f : G → ℝ} (h : ∀ g, ∀ γ ∈ H, f (g * γ) = f g) (g : G) : f (g : G ⧸ H).out = f g :=
  let ⟨γ, e⟩ := QuotientGroup.mk_out_eq_mul H g; e ▸ h g γ γ.2

theorem measurable_out {H : Subgroup G} {f : G → ℝ} (h : ∀ g, ∀ γ ∈ H, f (g * γ) = f g) (m : Measurable f) : Measurable fun x : G ⧸ H => f x.out :=
  QuotientGroup.measurable_from_quotient.2 (by simpa only [Function.comp_def, out_eq h])

theorem abs_integral_sub_cell (j : 0 < J) {f : G → ℝ} (m : Measurable f) (b : ∀ g, |f g| ≤ 1)
    (h : ∀ g δ, δ ∈ keeps (p.asIdeal ^ J) → p.residue (δ 1 0) = 0 → f (g * ofInt δ) = f g) :
    |(∫ x : G ⧸ Γm (p.asIdeal ^ J), f x.out) - Weight.ofMeasure volume fun Λ => cellMean p J fun γ => f (basis Λ * ofInt γ)| ≤ 2 / p := by
  have inv g : ∀ γ ∈ Γm (p.asIdeal ^ J), f (g * γ) = f g := by rintro _ ⟨γ, m, rfl⟩; exact (gamma_mem j m).elim (h g γ)
  have k := Represents.integral (K := gamma (p.asIdeal ^ J)) (t := fun q : _ ⧸ gamma (p.asIdeal ^ J) => q.out)
    (by simpa [Represents] using! Function.bijective_id) (Bdd.integrable ⟨1, fun _ => b _⟩ (measurable_out inv m).aestronglyMeasurable)
  convert (Weight.ofMeasure volume).abs_sub_le_const fun Λ =>
    abs_sub_cellMean j (f := fun γ => f (basis Λ * ofInt γ)) (fun _ => b _) fun γ δ x y => by simpa [mul_assoc] using h (basis Λ * ofInt γ) δ x y
  rw [Weight.ofMeasure_apply (Weight.IsFinite.integrable _ fun _ => Bdd.integrable ⟨1, fun _ => b _⟩ (Measurable.aestronglyMeasurable (by fun_prop)))]
  simp only [out_eq inv] at k; simp [Weight.uniform_apply, integral_div, k]

theorem IsClassFn.inv {f} (h : IsClassFn N f) (g) : ∀ γ ∈ (keeps N).map ofInt, f (g * γ) = f g := by rintro _ ⟨γ, m, rfl⟩; exact h.mul g m

theorem IsClassFn.haar {f} (h : IsClassFn (p.asIdeal ^ J) f) (j : 0 < J) (l : J ≤ p) : |(∫ x : G ⧸ Γm (p.asIdeal ^ J), f x.out) - lineLaw p f| ≤ 2 / p := by
  convert abs_integral_sub_cell j h.measurable h.abs_le fun g _ m _ => h.mul g m
  refine Weight.congr (.ofMeasure volume) fun Λ => .trans (Weight.congr (slopes p) fun ζ => ?_) (slopes_zmod rfl l _)
  refine Eq.symm <| (Weight.congr (uniform _) (g := fun _ => f (basis Λ * upper (ζ : Adele))) fun k => ?_).trans (by simp)
  convert h.mul (basis Λ * ofInt (.upper ζ)) (γ := (IntMat.upper ζ)⁻¹ * (.upper (ζ : ZMod (p.1 ^ J)).val * .slide k.val))
    (by simp [mem_keeps_pow, -ZMod.val_natCast]) using 1 <;> simp [mul_assoc, -ZMod.val_natCast]

theorem IsClassFn.random {f μ} (h : IsClassFn (p.asIdeal ^ J) f) (j : 0 < J) (l : J ≤ p) (r : Lattices.Random (Γm (p.asIdeal ^ J)) ε μ) :
    |∫ g, f g ∂μ - lineLaw p f| ≤ ε + 2 / p := by
  have inv g γ m := h.inv g γ (Subgroup.map_mono gamma_le_keeps m)
  simpa only [out_eq inv] using (abs_sub_le ..).trans (add_le_add (r.near (measurable_out inv h.measurable) fun _ => h.abs_le _) (h.haar j l))

theorem eventually_far_le (m : Member) : ∀ᶠ p : RayPrime in cofinite, m.scale 1 ≤ m.scale 0 * p := (tendsto_prime.const_mul_atTop (m.pos 0)).eventually_ge_atTop _

theorem eventually_toLine {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) (m : Member) (θ) (e : 0 < ε) : ∀ᶠ p : RayPrime in cofinite, ∀ g,
    Congruent W (power W p θ) ε (m.problem ⟨g * toLine p, p.leg, 1, 0⟩) (m.problem (far p (g, 0))) := by
  obtain ⟨J, j, d, deep⟩ := (eventually_depth θ (m.scale 0) e (m.pos 1)).exists
  filter_upwards [eventually_far_le m, eventually_prime_ge J] with p l big g
  simpa [Member.problem, mul_assoc] using
    (congruent_toLine W (w := m.leg 1) (l.trans (coe_far m p).ge) e.le ((deep p _ (coe_far m p).le).trans big) (m.g * g)).of_le (power_mono d)

def crossPoint (p : RayPrime) (Λ : Lattices.Lat) (y x : ℕ) : G := basis Λ * ofInt (.upper x * .slide (p.residue auxMu * (y - x))⁻¹.val)

def crossBasis (p : RayPrime) (Λ : Lattices.Lat) (y x : ℕ) : G := crossPoint p Λ y x * toLine p

@[simp] theorem mk_crossPoint (Λ y x) : (crossPoint p Λ y x : Lattices.Lat) = Λ := (mk_mul_ofInt ..).trans (mk_basis Λ)

@[simp] theorem mk_crossBasis (Λ y x) : ((crossBasis p Λ y x * hop p.leg : G) : Lattices.Lat) = Λ := by simp [crossBasis]

theorem near_crossPoint {Λ} {y x : ℕ} (n : (y : ZMod p.1) ≠ x) {m : Member} (l : m.scale 1 ≤ m.scale 0 * p) :
    Near 0 (m.problem (far p (crossPoint p Λ y x, 0))) (m.problem (far p (crossing p Λ y x))) := by
  have := mul_inv_cancel₀ (mul_ne_zero p.residue_mu (sub_ne_zero.2 n))
  have a : (y - x : Motives.Qbar) ≠ 0 := sub_ne_zero.2 (mod_cast ne_of_apply_ne _ n)
  have b : intEmb auxMu ≠ 0 := by simp [intEmb]
  convert near_row p (g := m.g * rowBasis Λ y) (w := m.leg 1) (α := 0) (α' := (crossing p Λ y x).2)
    ((.upper y * .fricke)⁻¹ * (.upper x * .slide (p.residue auxMu * (y - x))⁻¹.val))
    (by simp [p.mem_ideal, IntMat.mul_mem_even]; grind) (l.trans (coe_far m p).ge) (by simp [IntMat.mul_mem_even, crossing]; grind) using 1
  · simp [Member.problem, mul_assoc, crossPoint, rowBasis]
  · simp [Member.problem, crossing, mul_assoc]

theorem near_crossBasis [p.Principal] {Λ} {y x : ℕ} (n : (y : ZMod p.1) ≠ x) {m : Member} (l : m.scale 1 ≤ m.scale 0 * p) :
    Near 0 (m.problem ⟨crossBasis p Λ y x, p.leg, 1, 0⟩) (m.problem (far p (crossing p Λ y x))) := by
  rw [crossBasis, toLine_eq, ← far_eq p (crossPoint p Λ y x, 0)]; exact near_crossPoint n l

theorem eventually_crossBasis {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) (m : Member) (θ) (e : 0 < ε) : ∀ᶠ p : RayPrime in cofinite,
    ∀ (Λ) (y x : ℕ), (y : ZMod p.1) ≠ x → Congruent W (power W p θ) ε (m.problem ⟨crossBasis p Λ y x, p.leg, 1, 0⟩) (m.problem (far p (crossing p Λ y x))) := by
  filter_upwards [eventually_toLine W m θ e, eventually_far_le m] with p c l Λ y x n using (c _).congr .refl (near_crossPoint n l).symm

theorem exists_crossBasis (j : 0 < J) (l : J ≤ p) {γ : IntMat} {y x : ℕ} (a : p.residue (γ 0 0) = y * p.residue (γ 1 0))
    (b : p.residuePow J (γ 0 1) = x * p.residuePow J (γ 1 1)) (Λ) :
    (y : ZMod p.1) ≠ x ∧ ∃ δ ∈ keeps (p.asIdeal ^ J), basis Λ * ofInt γ * toLine p = crossBasis p Λ y x * ofInt δ := by
  have b' := congrArg (ZMod.castHom (dvd_pow_self p.1 j.ne') (ZMod p.1)) b
  simp only [map_mul, cast_residuePow j, map_natCast] at b'
  have n : (y : ZMod p.1) ≠ x := by have := residue_det_ne p γ; grind
  have := mul_inv_cancel₀ (mul_ne_zero p.residue_mu (sub_ne_zero.2 n))
  obtain ⟨δ, e, -, c⟩ := exists_conj (p := p) (δ := (.upper x * .slide (p.residue auxMu * (y - x))⁻¹.val)⁻¹ * γ) (by simp [Matrix.mul_apply, IntMat.mul_mem_even]; grind)
  exact ⟨n, δ, c J l (by simp [mem_keeps_pow, Matrix.mul_apply, IntMat.mul_mem_even, b]), by
    simp only [mul_assoc, ← e, crossBasis, crossPoint, map_mul _ _⁻¹, map_inv, mul_inv_cancel_left]⟩

def crossLaw (p : RayPrime) : Weight G := ((Weight.ofMeasure volume).prod ((slopes p).prod (slopes p))).map fun a => crossBasis p a.1 a.2.1 a.2.2

instance : (crossLaw p).IsMean := inferInstanceAs (Weight.map _ _).IsMean

theorem IsClassFn.conj {f} (h : IsClassFn (p.asIdeal ^ J) f) (l : J ≤ p) (g : G) (δ) (a : δ ∈ keeps (p.asIdeal ^ J)) (c : p.residue (δ 1 0) = 0) :
    f (g * ofInt δ * toLine p) = f (g * toLine p) := by
  obtain ⟨γ, e, -, b⟩ := exists_conj c
  rw [mul_assoc, e, ← mul_assoc, h.mul _ (b J l a)]

theorem IsClassFn.shift {f} (h : IsClassFn (p.asIdeal ^ J) f) (j : 0 < J) (l : J ≤ p) :
    ∫ x : G ⧸ Γm (p.asIdeal ^ J), f (x.out * toLine p) = ∫ x : G ⧸ Γm (p.asIdeal ^ J), f x.out := by
  have k {m : G} (c : ∀ γ ∈ Γm (p.asIdeal ^ J), m⁻¹ * γ * m ∈ (keeps (p.asIdeal ^ J)).map ofInt) :
      ∫ x : G ⧸ Γm (p.asIdeal ^ J), f (x.out * m) = ∫ x : G ⧸ (keeps (p.asIdeal ^ J)).map ofInt, f x.out := by
    rw [← (preserving_shift c).map_eq, integral_map (preserving_shift c).aemeasurable (measurable_out h.inv h.measurable).aestronglyMeasurable]
    simp only [Lattices.shift, out_eq h.inv]
  rw [k, ← k (m := 1) fun γ m => by simpa using Subgroup.map_mono gamma_le_keeps m]; simp
  rintro _ ⟨δ, m, rfl⟩
  obtain ⟨γ, e, -, b⟩ := exists_conj (gamma_mem j m).2
  exact ⟨γ, b J l (gamma_le_keeps m), by simp [mul_assoc, e]⟩

structure RandomBasis (μ : RayPrime → Weight G) : Prop where
  isMean (p : RayPrime) : (μ p).IsMean
  isIntegral (p : RayPrime) : (μ p).IsIntegral
  near : ∀ J > 0, ∀ ε > 0, ∀ᶠ p : RayPrime in cofinite, ∀ f, IsClassFn (p.asIdeal ^ J) f → |μ p f - lineLaw p f| ≤ ε

instance : (slopes p).IsIntegral := .map _ .of_discrete

theorem randomBasis_line : RandomBasis lineLaw :=
  ⟨inferInstance, fun _ => .map _ (measurable_from_prod_countable_left fun _ => by dsimp only; fun_prop), fun _ _ _ e => by simp [e.le, -eventually_cofinite]⟩

theorem eventually_div_prime (c : ℝ) (e : 0 < ε) : ∀ᶠ p : RayPrime in cofinite, c / p ≤ ε := (tendsto_prime.const_div_atTop c).eventually_le_const e

theorem RandomLaw.basis {μ} [∀ p, IsProbabilityMeasure (μ p)] (r : RandomLaw μ) : RandomBasis fun p => (Weight.ofMeasure (μ p)).map (· * toLine p) := by
  refine ⟨inferInstance, fun _ => .map _ (by fun_prop), fun J j ε e => ?_⟩
  filter_upwards [r J _ (half_pos e), eventually_prime_ge J, eventually_div_prime 2 (half_pos e)] with p r l small f h
  have inv g : ∀ γ ∈ Γm (p.asIdeal ^ J), f (g * γ * toLine p) = f (g * toLine p) := by rintro _ ⟨γ, m, rfl⟩; exact (gamma_mem j m).elim (h.conj l g γ)
  have m := h.measurable.comp (measurable_mul_const (toLine p))
  have k := r.near (measurable_out inv m) fun _ => h.abs_le _
  simp only [Function.comp, out_eq (f := fun g => f (g * toLine p)) inv, h.shift j l] at k
  rw [Weight.map_apply, Weight.ofMeasure_apply (Bdd.integrable ⟨1, fun _ => h.abs_le _⟩ m.aestronglyMeasurable)]
  exact (abs_sub_le ..).trans ((add_le_add k ((h.haar j l).trans small)).trans_eq (add_halves ε))

theorem randomBasis_cross : RandomBasis crossLaw := by
  refine ⟨inferInstance, fun _ => .map _ (measurable_from_prod_countable_left fun _ => by dsimp only [crossBasis, crossPoint]; fun_prop), fun J j ε e => ?_⟩
  filter_upwards [eventually_prime_ge J, eventually_div_prime 2 (half_pos e)] with p l small f h
  have k := abs_integral_sub_cell j (f := fun g => f (g * toLine p)) (h.measurable.comp (measurable_mul_const _)) (fun _ => h.abs_le _) (h.conj l)
  rw [h.shift j l, abs_sub_comm] at k
  convert (abs_sub_le ..).trans ((add_le_add (k.trans small) ((h.haar j l).trans small)).trans_eq (add_halves ε))
  simp only [crossLaw, cellMean, Weight.map_apply, Weight.prod_apply, Weight.IsFinite.comm (slopes p) (slopes p) fun y x => f (crossBasis p _ y x), ← slopes_zmod rfl l]
  congr! 4 with Λ x
  rw [← uniform_bijective (((Equiv.subRight (x : ZMod p.1)).trans (.mulLeft₀ _ p.residue_mu)).trans (.inv _)).bijective, ← slopes_residue]
  congr! 2 with y
  let k : IntMat := .slide (p.residue auxMu * (y - x))⁻¹.val
  refine (h.conj l _ ((.upper x * k)⁻¹ * (.upper (x : ZMod (p.1 ^ J)).val * k)) ?_ ?_).symm.trans ?_
  rotate_right; simp [mul_assoc, crossPoint, k]
  all_goals
    have e : ((x : ZMod (p.1 ^ J)).val : ZMod p.1) = x := by rw [ZMod.natCast_val, ZMod.cast_natCast (dvd_pow_self _ j.ne')]
    simp [mem_keeps_pow, IntMat.mul_mem_even, k, e, -ZMod.natCast_val, -ZMod.val_natCast, ZMod.natCast_zmod_val]
  ring

end RankTwoForms.Points
