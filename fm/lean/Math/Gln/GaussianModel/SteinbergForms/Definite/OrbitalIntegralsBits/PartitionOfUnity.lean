import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LatticeMean

noncomputable section
namespace SteinbergForms.Definite.Orbits
open MeasureTheory Function
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {Λ X H Y : Type*} [Group Λ] [Countable Λ] [Group X] [MeasureSpace X] [MeasurableMul₂ X] [MeasurableInv X] [(volume : Measure X).IsMulLeftInvariant]
  [Group H] [MulAction H Y] {d : Λ →* X} {a : Λ →* H} {T T' : Set Y} {f v v' : X → ℝ≥0∞} {w w' : Y → X → ℝ≥0∞}

structure IsWeight (d : Λ →* X) (v : X → ℝ≥0∞) : Prop where
  meas : Measurable v
  sum (x) : ∑' γ, v (d γ * x) = 1

structure IsWeightOn (d : Λ →* X) (a : Λ →* H) (T : Set Y) (w : Y → X → ℝ≥0∞) : Prop where
  keep (γ) : ∀ y ∈ T, a γ • y ∈ T
  meas (y) : Measurable (w y)
  sum (x) : ∀ y ∈ T, ∑' γ, w (a γ • y) (d γ * x) = 1

def mass (T : Set Y) (w : Y → X → ℝ≥0∞) (f : X → ℝ≥0∞) : ℝ≥0∞ := ∑' y : T, ∫⁻ x, w y x * f x

theorem IsWeightOn.expand (h : IsWeightOn d a T w) (h' : IsWeightOn d a T w') (m : Measurable f) :
    mass T w f = ∑' (γ) (y : T), ∫⁻ x, w' (a γ • y.1) (d γ * x) * (w y x * f x) := by
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [← lintegral_tsum (f := fun γ x => w' (a γ • y.1) (d γ * x) * (w y x * f x)) fun γ =>
    (((h'.meas _).comp (measurable_const_mul _)).mul ((h.meas _).mul m)).aemeasurable]
  simp only [ENNReal.tsum_mul_right, h'.sum _ _ y.2, one_mul]

theorem IsWeightOn.mass_eq (h : IsWeightOn d a T w) (h' : IsWeightOn d a T w') (m : Measurable f) (p : ∀ γ x, f (d γ * x) = f x) :
    mass T w f = mass T w' f := by
  rw [h.expand h' m, h'.expand h m]
  refine .trans (tsum_congr fun γ => ?_) ((Equiv.inv Λ).tsum_eq _)
  let e : T ≃ T := ⟨fun y => ⟨_, h.keep γ _ y.2⟩, fun y => ⟨_, h.keep γ⁻¹ _ y.2⟩, fun _ => by simp, fun _ => by simp⟩
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun y => .trans ?_ (lintegral_mul_left_eq_self _ (d γ))
  simp only [p]; simp [e, mul_left_comm]

theorem IsWeight.on (h : IsWeight d v) (k : ∀ γ, ∀ y ∈ T, a γ • y ∈ T) : IsWeightOn d a T fun _ => v := ⟨k, fun _ => h.meas, fun x _ _ => h.sum x⟩

theorem IsWeightOn.mass_eq_card (h : IsWeightOn d a T w) (h' : IsWeight d v) (m : Measurable f) (p : ∀ γ x, f (d γ * x) = f x) :
    mass T w f = T.encard * ∫⁻ x, v x * f x := (h.mass_eq (h'.on h.keep) m p).trans (ENNReal.tsum_set_const ..)

theorem IsWeight.lintegral_eq (h : IsWeight d v) (h' : IsWeight d v') (m : Measurable f) (p : ∀ γ x, f (d γ * x) = f x) :
    ∫⁻ x, v x * f x = ∫⁻ x, v' x * f x := by
  simpa [mass] using (h.on (a := d) (T := {()}) fun _ _ _ => rfl).mass_eq_card h' m p

theorem IsWeightOn.mass_eq_of_bijOn (h : IsWeightOn d a T w) (h' : IsWeightOn d a T' w') (m : Measurable f) (p : ∀ γ x, f (d γ * x) = f x)
    {e} (b : T.BijOn e T') (k : ∀ γ, ∀ y ∈ T, e (a γ • y) = a γ • e y) : mass T w f = mass T' w' f :=
  (h.mass_eq (w' := w' ∘ e) ⟨h.keep, fun _ => h'.meas _, fun x y t => by simpa only [comp_apply, k _ y t] using h'.sum x _ (b.mapsTo t)⟩ m p).trans
    ((b.equiv e).tsum_eq fun y => ∫⁻ x, w' y x * f x)

theorem isWeight_domain [TopologicalSpace X] [IsTopologicalGroup X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] (d : Λ →* X) [IsLattice d] :
    IsWeight d ((IsLattice.domain d).indicator 1) := ⟨measurable_one.indicator (IsLattice.exists_domain d).choose_spec.1, fun x => by
  obtain ⟨γ, m, u⟩ := (IsLattice.exists_domain d).choose_spec.2.2 x
  exact (tsum_eq_single γ fun δ z => Set.indicator_of_notMem (mt (u δ) z) _).trans (Set.indicator_of_mem m _)⟩

theorem lintegral_domain [TopologicalSpace X] [IsTopologicalGroup X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] (d : Λ →* X) [IsLattice d] :
    ∫⁻ x in IsLattice.domain d, f x = ∫⁻ x, (IsLattice.domain d).indicator 1 x * f x := by
  rw [← lintegral_indicator (s := IsLattice.domain d) (IsLattice.exists_domain d).choose_spec.1]
  exact lintegral_congr fun x => by by_cases m : x ∈ IsLattice.domain d <;> simp [m]

def term (d : Λ →* X) (v f : X → ℝ≥0∞) (c : ConjClasses Λ) : ℝ≥0∞ := ∑' γ : ConjClasses.mk ⁻¹' {c}, ∫⁻ x, v x * f (x⁻¹ * d γ * x)

theorem tsum_term (h : Measurable v) (m : Measurable f) : ∑' c, term d v f c = ∫⁻ x, v x * ∑' γ, f (x⁻¹ * d γ * x) := by
  simp only [← ENNReal.tsum_mul_left]
  rw [lintegral_tsum fun _ => by fun_prop]
  exact ENNReal.tsum_fiberwise (fun γ => ∫⁻ x, v x * f (x⁻¹ * d γ * x)) _

abbrev centraliser (γ : Λ) : Subgroup.centralizer {γ} →* Λ := Subgroup.subtype _

theorem commute_centraliser (γ : Λ) (z) : Commute (centraliser γ z) γ := Subgroup.mem_centralizer_singleton_iff.1 z.2

theorem conj_centraliser (d : Λ →* H) (γ z x) : (d (centraliser γ z) * x)⁻¹ * d γ * (d (centraliser γ z) * x) = x⁻¹ * d γ * x := by
  conv_rhs => rw [← ((commute_centraliser γ z).map d).inv_mul_cancel]
  group

theorem IsWeight.exists_term (h : IsWeight d v) (γ) : ∃ u, IsWeight (d.comp (centraliser γ)) u ∧
    ∀ f, Measurable f → term d v f (.mk γ) = ∫⁻ x, u x * f (x⁻¹ * d γ * x) := by
  choose r e using fun β : ConjClasses.mk ⁻¹' {.mk γ} => isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 β.2.symm)
  have := h.meas
  refine ⟨fun x => ∑' β, v (d (r β) * x), ⟨by fun_prop, fun x => ?_⟩, fun f m => ?_⟩
  · have k (β z) : r β * centraliser γ z * γ * (r β * centraliser γ z)⁻¹ = β := by
      rw [← e, mul_assoc (r β), commute_centraliser]; group
    have b : Bijective fun p : _ × _ => r p.2 * centraliser γ p.1 := ⟨fun ⟨z, β⟩ ⟨z', β'⟩ q => by
      dsimp only at q
      obtain rfl : β = β' := Subtype.ext (by rw [← k β z, q, k])
      rw [Subtype.ext (mul_left_cancel q)], fun δ => by
      let β : ConjClasses.mk ⁻¹' {.mk γ} := ⟨δ * γ * δ⁻¹, (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨δ, rfl⟩)).symm⟩
      refine ⟨(⟨(r β)⁻¹ * δ, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩, β), mul_inv_cancel_left ..⟩
      have : r β * γ * (r β)⁻¹ = δ * γ * δ⁻¹ := e β
      simpa [mul_assoc] using congr((r β)⁻¹ * $this.symm * δ)⟩
    rw [← h.sum x, ← (Equiv.ofBijective _ b).tsum_eq, ENNReal.tsum_prod']
    simp only [Equiv.ofBijective_apply, map_mul, mul_assoc, MonoidHom.comp_apply]
  · simp only [← ENNReal.tsum_mul_right]
    rw [lintegral_tsum fun _ => by fun_prop]
    refine tsum_congr fun β => ?_
    rw [← lintegral_mul_left_eq_self _ (d (r β)), ← e]
    simp [mul_assoc]

variable [SFinite (volume : Measure X)] [MeasureSpace H] [MeasurableMul₂ H] [MeasurableInv H] [(volume : Measure H).IsMulLeftInvariant] [SFinite (volume : Measure H)]
  {P : Subgroup H} {u : X × H → ℝ≥0∞}

def mean (u : X × H → ℝ≥0∞) (y : H ⧸ P) (x : X) : ℝ≥0∞ := (volume (P : Set H))⁻¹ * ∫⁻ s in QuotientGroup.mk ⁻¹' {y}, u (x, s)

theorem measurable_mean (m : Measurable u) (y : H ⧸ P) : Measurable (mean u y) := m.lintegral_prod_right'.const_mul _

theorem coset_eq (t : H) : QuotientGroup.mk ⁻¹' {(t : H ⧸ P)} = (t⁻¹ * ·) ⁻¹' P := Set.ext fun _ => eq_comm.trans QuotientGroup.eq

theorem mean_mk (t : H) (x) : mean u (t : H ⧸ P) x = (volume (P : Set H))⁻¹ * ∫⁻ s in P, u (x, t * s) := by
  rw [mean, coset_eq, ← (measurePreserving_mul_left volume t⁻¹).setLIntegral_comp_preimage_emb (measurableEmbedding_mulLeft _) _ P]
  simp only [mul_inv_cancel_left]

theorem IsWeight.tsum_mean (h : IsWeight (d.prod a) u) (z : volume (P : Set H) ≠ 0) (t : volume (P : Set H) ≠ ∞) (y : H ⧸ P) (x) :
    ∑' γ, mean u (a γ • y) (d γ * x) = 1 := by
  induction y using QuotientGroup.induction_on with | H y
  have := h.meas
  simp only [MulAction.Quotient.smul_mk, mean_mk, ENNReal.tsum_mul_left, smul_eq_mul, mul_assoc]
  rw [← lintegral_tsum fun _ => by fun_prop, lintegral_congr (g := fun _ => 1) fun s => by exact h.sum (x, y * s), setLIntegral_one, ENNReal.inv_mul_cancel z t]

theorem tsum_fixed [Countable (H ⧸ P)] (p : MeasurableSet (P : Set H)) (h : Measurable u) (m : Measurable f) (b : X × H) :
    ∑' y : {y : H ⧸ P | b.2 • y = y}, ∫⁻ x, mean u y.1 x * f (x⁻¹ * b.1 * x) =
      (volume (P : Set H))⁻¹ * ∫⁻ x, u x * {y : X × H | y.2 ∈ P}.indicator (fun y => f y.1) (x⁻¹ * b * x) := by
  have c (y : H ⧸ P) : MeasurableSet (Set.univ ×ˢ (QuotientGroup.mk ⁻¹' {y}) : Set (X × H)) :=
    y.induction_on fun t => .prod .univ (coset_eq (P := P) t ▸ measurable_const_mul _ p)
  have k (y : H ⧸ P) : ∫⁻ x, mean u y x * f (x⁻¹ * b.1 * x) =
      (volume (P : Set H))⁻¹ * ∫⁻ x in .univ ×ˢ (QuotientGroup.mk ⁻¹' {y}), u x * f (x.1⁻¹ * b.1 * x.1) := by
    have m : Measurable fun x : X × H => u x * f (x.1⁻¹ * b.1 * x.1) := by fun_prop
    rw [Measure.volume_eq_prod, setLIntegral_prod _ m.aemeasurable, setLIntegral_univ, ← lintegral_const_mul _ m.lintegral_prod_right']
    exact lintegral_congr fun x => by rw [mean, mul_assoc, ← lintegral_mul_const _ (by fun_prop)]
  simp only [k, ENNReal.tsum_mul_left]
  rw [← lintegral_iUnion (fun _ => c _) fun y y' z => Set.disjoint_left.2 fun x a b => z (Subtype.ext (a.2.symm.trans b.2)),
    ← lintegral_indicator (.iUnion fun _ => c _)]
  refine congrArg _ (lintegral_congr fun x => ?_)
  have e : b.2 • (x.2 : H ⧸ P) = x.2 ↔ x⁻¹ * b * x ∈ {y : X × H | y.2 ∈ P} := eq_comm.trans (QuotientGroup.eq.trans (by simp [mul_assoc]))
  by_cases q : b.2 • (x.2 : H ⧸ P) = x.2
  · rw [Set.indicator_of_mem (e.1 q), Set.indicator_of_mem]; exacts [rfl, Set.mem_iUnion.2 ⟨⟨_, q⟩, trivial, rfl⟩]
  · rw [Set.indicator_of_notMem (mt e.2 q), mul_zero, Set.indicator_of_notMem]
    exact fun m => (Set.mem_iUnion.1 m).elim fun y m => q (by rw [show (x.2 : H ⧸ P) = y from m.2]; exact y.2)

end SteinbergForms.Definite.Orbits
