import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Equidistribution
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Modulus

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology MeasureTheory

variable [Datum] {A B C : Addr → ℝ} {c : ℝ} {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']

private def timesUnit (g : Addrˣ) : Addr ≃ₜ Addr := ⟨g.mulRight, continuous_mul_const _, continuous_mul_const _⟩

theorem IsThickness.comp_homeomorph (hA : IsThickness A) (e : Addr ≃ₜ Addr) : IsThickness fun u => A (e u) :=
  let ⟨a, _, k, z⟩ := hA; ⟨a.comp e.continuous, _, e.isCompact_preimage.2 k, fun _ => z _⟩

theorem IsThickness.zero : IsThickness 0 := ⟨continuous_const, ∅, isCompact_empty, fun _ _ => le_rfl⟩
theorem IsThickness.of_le (hB : IsThickness B) (hA : Continuous A) (h : ∀ u, B u ≤ 0 → A u ≤ 0) : IsThickness A :=
  ⟨hA, hB.compact.imp fun _ k => ⟨k.1, fun u n => h u (k.2 u n)⟩⟩
theorem IsThickness.of_support (hA : Continuous A) (h : HasCompactSupport A) : IsThickness A :=
  ⟨hA, _, h, fun _ n => (image_eq_zero_of_notMem_tsupport n).le⟩
theorem IsThickness.sup (hA : IsThickness A) (hB : IsThickness B) : IsThickness (A ⊔ B) :=
  let ⟨a, _, k, x⟩ := hA; let ⟨b, _, l, y⟩ := hB
  ⟨a.max b, _, k.union l, fun u n => max_le (x u (n ∘ .inl)) (y u (n ∘ .inr))⟩
theorem IsThickness.inf (hA : IsThickness A) (hB : IsThickness B) : IsThickness (A ⊓ B) :=
  hA.of_le (hA.continuous.min hB.continuous) fun _ => min_le_of_left_le
theorem IsThickness.add (hA : IsThickness A) (hB : IsThickness B) : IsThickness fun u => A u + B u :=
  (hA.sup hB).of_le (hA.continuous.add hB.continuous) fun _ h => add_nonpos (le_of_max_le_left h) (le_of_max_le_right h)
theorem IsThickness.const_mul (hA : IsThickness A) (h : 0 ≤ c) : IsThickness fun u => c * A u :=
  hA.of_le (hA.continuous.const_mul c) fun _ => mul_nonpos_of_nonneg_of_nonpos h
theorem IsThickness.sub_const (hA : IsThickness A) (h : 0 ≤ c) : IsThickness fun u => A u - c :=
  hA.of_le (hA.continuous.sub continuous_const) fun _ _ => by linarith
theorem IsThickness.comp_add (hA : IsThickness A) (v : Addr) : IsThickness fun u => A (u + v) := hA.comp_homeomorph (.addRight v)
theorem IsThickness.comp_mul (hA : IsThickness A) (g : Addrˣ) : IsThickness fun u => A (u * g) := hA.comp_homeomorph (timesUnit g)
theorem IsThickness.hasCompactSupport (hA : IsThickness A) : HasCompactSupport fun u => max (A u) 0 :=
  let ⟨_, k, h⟩ := hA.compact; .intro k fun u n => max_eq_right (h u n)
theorem IsThickness.exists_le (hA : IsThickness A) : ∃ c > 0, ∀ u, A u ≤ c := by
  obtain ⟨c, h⟩ := (hA.continuous.max continuous_const).bddAbove_range_of_hasCompactSupport hA.hasCompactSupport
  exact ⟨max c 1, by positivity, fun u => le_max_of_le_left (le_of_max_le_left (h ⟨u, rfl⟩))⟩

theorem IsThickness.hasCompactSupport_cube (hA : IsThickness A) : HasCompactSupport fun u => max (A u) 0 ^ 3 / 6 :=
  hA.hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 3 / 6) (by simp)

theorem IsThickness.continuous_cube (hA : IsThickness A) : Continuous fun u => max (A u) 0 ^ 3 / 6 := by have := hA.continuous; fun_prop

theorem IsThickness.integrable_cube (hA : IsThickness A) : Integrable fun u => max (A u) 0 ^ 3 / 6 :=
  hA.continuous_cube.integrable_of_hasCompactSupport hA.hasCompactSupport_cube

theorem IsThickness.eventually_le (hA : IsThickness A) (h : 0 < c) : ∀ᶠ v in 𝓝 (0 : Addr), ∀ u, A u - c ≤ max (A (u + v)) 0 := by
  obtain ⟨a, C, k, z⟩ := hA
  filter_upwards [k.eventually_forall_of_forall_eventually (x₀ := 0) (P := fun v u => A u - c < A (u + v)) fun u _ =>
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)] with v l u
  by_cases m : u ∈ C
  exacts [le_max_of_le_left (l u m).le, le_max_of_le_right (by linarith [z u m])]

theorem mass_nonneg (A : Addr → ℝ) : 0 ≤ mass A := mul_nonneg density_pos.le (integral_nonneg fun _ => by positivity)
theorem mass_congr (h : ∀ u, max (A u) 0 = max (B u) 0) : mass A = mass B := by simp only [mass, h]
theorem mass_of_nonpos (h : ∀ u, A u ≤ 0) : mass A = 0 := by simp [mass, h]
theorem mass_pos (hA : IsThickness A) {u} (h : 0 < A u) : 0 < mass A := mul_pos density_pos <|
  hA.continuous_cube.integral_pos_of_hasCompactSupport_nonneg_nonzero hA.hasCompactSupport_cube (fun _ => by positivity) (x := u) (by positivity)
theorem mass_le_mass (hB : IsThickness B) (h : ∀ u, A u ≤ max (B u) 0) : mass A ≤ mass B := by
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (.of_forall fun _ => by positivity) hB.integrable_cube (.of_forall fun u => ?_)) density_pos.le
  dsimp only; gcongr ?_ ^ 3 / 6; exact max_le (h u) (le_max_right ..)
theorem mass_mono (hB : IsThickness B) (h : A ≤ B) : mass A ≤ mass B := mass_le_mass hB fun u => le_max_of_le_left (h u)
theorem mass_sup_add_inf (hA : IsThickness A) (hB : IsThickness B) : mass (A ⊔ B) + mass (A ⊓ B) = mass A + mass B := by
  simp only [mass, ← mul_add]
  rw [← integral_add (hA.sup hB).integrable_cube (hA.inf hB).integrable_cube, ← integral_add hA.integrable_cube hB.integrable_cube]
  congr 2; ext u
  obtain h | h := le_total (A u) (B u) <;> simp [h, add_comm]
theorem mass_const_mul (A : Addr → ℝ) (h : 0 ≤ c) : (mass fun u => c * A u) = c ^ 3 * mass A := by
  have e u : max (c * A u) 0 = c * max (A u) 0 := by rw [mul_max_of_nonneg _ _ h, mul_zero]
  simp only [mass, e, mul_pow, mul_div_assoc, integral_const_mul]; ring
theorem mass_pull (A : Addr → ℝ) (g : Addrˣ) (v : Addr) : (mass fun u => A (u * g + v)) = mass A / modulus g ^ 3 := by
  have e : volume.map (timesUnit g) = ENNReal.ofReal (modulus g⁻¹ ^ 3) • volume := Measure.ext fun s m => by
    rw [Measure.map_apply (timesUnit g).measurable m, ← Homeomorph.image_symm]; exact Addr.volume_mul_right g⁻¹ s
  have := (timesUnit g).measurableEmbedding.integral_map (μ := volume) fun u => max (A (u + v)) 0 ^ 3 / 6
  rw [e, integral_smul_measure, integral_add_right_eq_self (fun u => max (A u) 0 ^ 3 / 6), ENNReal.toReal_ofReal (pow_pos (modulus_pos _) _).le, map_inv] at this
  refine (congrArg (density * ·) this.symm).trans ?_
  simp only [mass, smul_eq_mul]; ring
theorem mass_comp_add (A : Addr → ℝ) (v : Addr) : (mass fun u => A (u + v)) = mass A := by simpa using mass_pull A 1 v
theorem mass_comp_mul (A : Addr → ℝ) (g : Addrˣ) : (mass fun u => A (u * g)) = mass A / modulus g ^ 3 := by simpa using mass_pull A g 0

def massDist (A B : Addr → ℝ) : ℝ := mass (A ⊔ B) - mass (A ⊓ B)

@[simp] theorem massDist_self (A : Addr → ℝ) : massDist A A = 0 := by simp [massDist]
theorem massDist_comm (A B : Addr → ℝ) : massDist A B = massDist B A := by rw [massDist, massDist, sup_comm, inf_comm]
theorem massDist_nonneg (hA : IsThickness A) (hB : IsThickness B) : 0 ≤ massDist A B := sub_nonneg.2 (mass_mono (hA.sup hB) inf_le_sup)
theorem massDist_pull (A B : Addr → ℝ) (g : Addrˣ) (v : Addr) :
    massDist (fun u => A (u * g + v)) (fun u => B (u * g + v)) = massDist A B / modulus g ^ 3 := by
  rw [massDist, massDist, sub_div, ← mass_pull _ g v, ← mass_pull _ g v]; rfl

structure IsFamily (A : X → Addr → ℝ) : Prop where
  continuous : Continuous fun p : X × Addr => A p.1 p.2
  compact (x) : ∃ C, IsCompact C ∧ ∀ᶠ y in 𝓝 x, ∀ u ∉ C, A y u ≤ 0

theorem IsThickness.family (hA : IsThickness A) : IsFamily fun _ : X => A :=
  ⟨hA.continuous.snd', fun _ => hA.compact.imp fun _ k => ⟨k.1, .of_forall fun _ => k.2⟩⟩

namespace IsFamily
variable {A B : X → Addr → ℝ} {f : X → ℝ}

theorem isThickness (hA : IsFamily A) (x) : IsThickness (A x) :=
  ⟨hA.continuous.comp (.prodMk_right x), (hA.compact x).imp fun _ k => ⟨k.1, k.2.self_of_nhds⟩⟩
theorem comp (hA : IsFamily A) {f : X' → X} (h : Continuous f) : IsFamily fun x => A (f x) :=
  ⟨hA.continuous.comp (h.prodMap continuous_id), fun x => (hA.compact (f x)).imp fun _ k => ⟨k.1, (h.tendsto x).eventually k.2⟩⟩
theorem sup (hA : IsFamily A) (hB : IsFamily B) : IsFamily fun x => A x ⊔ B x := .mk (hA.continuous.max hB.continuous) fun x =>
  let ⟨_, k, a⟩ := hA.compact x; let ⟨_, l, b⟩ := hB.compact x
  ⟨_, k.union l, (a.and b).mono fun _ h u n => max_le (h.1 u (n ∘ .inl)) (h.2 u (n ∘ .inr))⟩
theorem of_le (hB : IsFamily B) (hA : Continuous fun p : X × Addr => A p.1 p.2) (h : ∀ x u, B x u ≤ 0 → A x u ≤ 0) : IsFamily A :=
  ⟨hA, fun x => (hB.compact x).imp fun _ k => ⟨k.1, k.2.mono fun y l u n => h y u (l u n)⟩⟩
theorem inf (hA : IsFamily A) (hB : IsFamily B) : IsFamily fun x => A x ⊓ B x := hA.of_le (hA.continuous.min hB.continuous) fun _ _ => min_le_of_left_le
theorem mul (hA : IsFamily A) (h : Continuous f) (p : ∀ x, 0 ≤ f x) : IsFamily fun x u => f x * A x u :=
  hA.of_le (h.fst'.mul hA.continuous) fun x _ => mul_nonpos_of_nonneg_of_nonpos (p x)
theorem sub (hA : IsFamily A) (h : Continuous f) (p : ∀ x, 0 ≤ f x) : IsFamily fun x u => A x u - f x :=
  hA.of_le (hA.continuous.sub h.fst') fun x _ _ => by linarith [p x]
theorem pull (hA : IsFamily A) {g : X → Addrˣ} {v : X → Addr} (hg : Continuous g) (hv : Continuous v) : IsFamily fun x u => A x (u * g x + v x) := by
  refine ⟨hA.continuous.comp (f := fun p : X × Addr => (p.1, p.2 * g p.1 + v p.1)) (by fun_prop), fun x => ?_⟩
  obtain ⟨C, k, z⟩ := hA.compact x
  obtain ⟨S, s, n⟩ := exists_compact_mem_nhds (v x, (g x)⁻¹.1)
  refine ⟨(fun p => (p.1 - p.2.1) * p.2.2) '' C ×ˢ S, (k.prod s).image (by fun_prop), ?_⟩
  filter_upwards [z, (hv.prodMk (Units.continuous_val.comp hg.inv)).tendsto x n] with y z m u n
  exact z _ fun c => n ⟨(_, _), Set.mk_mem_prod c m, by simp⟩
theorem continuous_mass (hA : IsFamily A) : Continuous fun x => mass (A x) := by
  refine .const_mul (continuous_iff_continuousAt.2 fun x => ?_) _
  obtain ⟨C, k, z⟩ := hA.compact x
  exact (continuousOn_integral_of_compact_support (f := fun y u => max (A y u) 0 ^ 3 / 6) k
    (s := {y | ∀ u ∉ C, A y u ≤ 0}) (Continuous.continuousOn (by have := hA.continuous; unfold Function.uncurry; fun_prop)) fun y u h n => by simp [h u n]).continuousAt z
theorem continuous_massDist (hA : IsFamily A) (hB : IsFamily B) : Continuous fun x => massDist (A x) (B x) :=
  (hA.sup hB).continuous_mass.sub (hA.inf hB).continuous_mass
theorem tendsto_massDist (hA : IsFamily A) (x) : Tendsto (fun y => massDist (A y) (A x)) (𝓝 x) (𝓝 0) :=
  (hA.continuous_massDist (hA.isThickness x).family).tendsto' x 0 (massDist_self _)

theorem eventually_le (hA : IsFamily A) (x) (h : 0 < c) : ∀ᶠ y in 𝓝 x, ∀ u, A x u - c ≤ max (A y u) 0 ∧ A y u - c ≤ max (A x u) 0 := by
  obtain ⟨C, k, z⟩ := hA.compact x
  filter_upwards [z, k.eventually_forall_of_forall_eventually (x₀ := x) (P := fun y u => |A y u - A x u| < c) fun u _ =>
    (hA.continuous.sub (hA.isThickness x).continuous.snd').abs.continuousAt.eventually_lt continuousAt_const (by simpa)] with y z' l u
  by_cases m : u ∈ C
  · have := abs_lt.1 (l u m); constructor <;> apply le_max_of_le_left <;> linarith
  · constructor <;> apply le_max_of_le_right <;> linarith [z' u m, z.self_of_nhds u m]

end IsFamily
end SteinbergRankThree.Coordinates
