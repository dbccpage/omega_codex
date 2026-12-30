import Gln.GaussianModel.Ramanujan.Statement
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.FourierSeries

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement Matrix
open scoped MatrixGroups
variable (n : ℕ) (E : Type) [Field E] [NumberField E]

abbrev GA := GL (Fin n) (Adele E)
abbrev AdelicSpecialLinear := SL(n, Adele E)

instance instLocallyCompactSpaceMatrixFinAdele : LocallyCompactSpace (Matrix (Fin n) (Fin n) (Adele E)) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → Adele E))
instance instSecondCountableTopologyMatrixFinAdele : SecondCountableTopology (Matrix (Fin n) (Fin n) (Adele E)) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → Adele E))
instance : LocallyCompactSpace (GA n E) := inferInstance
instance : SecondCountableTopology (GA n E) :=
  have := (MulOpposite.opHomeomorph (M := Matrix (Fin n) (Fin n) (Adele E))).symm.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology
instance : LocallyCompactSpace (AdelicSpecialLinear n E) := SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
instance : SecondCountableTopology (AdelicSpecialLinear n E) := SpecialLinearGroup.isClosedEmbedding_val.secondCountableTopology
instance (priority := high) instMeasurableSpaceGA : MeasurableSpace (GA n E) := borel _
instance (priority := high) : BorelSpace (GA n E) := ⟨rfl⟩
instance (priority := high) : MeasurableSpace (AdelicSpecialLinear n E) := borel _
instance (priority := high) : BorelSpace (AdelicSpecialLinear n E) := ⟨rfl⟩
instance instCountableMatrixFin_gaussianModel : Countable (Matrix (Fin n) (Fin n) E) := have := countable E; inferInstanceAs (Countable (Fin n → Fin n → E))
instance instCountableUnits_gaussianModel {M : Type} [Monoid M] [Countable M] : Countable Mˣ := Units.val_injective.countable
instance instCountableSpecialLinearGroupFinOfMatrix {R : Type} [CommRing R] [Countable (Matrix (Fin n) (Fin n) R)] : Countable SL(n, R) := Subtype.countable

variable {n E} {v w : Place E}

abbrev global : GL (Fin n) E →* GA n E := GeneralLinearGroup.map (algebraMap E (Adele E))
abbrev globalSL : SL(n, E) →* AdelicSpecialLinear n E := SpecialLinearGroup.map (algebraMap E (Adele E))

def comp (v : Place E) : GA n E →* GL (Fin n) (v.adicCompletion E) := GeneralLinearGroup.map (ev v)

def compArch : GA n E →* GL (Fin n) (mixedEmbedding.mixedSpace E) := GeneralLinearGroup.map arch

theorem comp_apply (g : GA n E) (i j) : comp v g i j = ev v (g i j) := rfl
theorem compArch_apply (g : GA n E) (i j) : compArch g i j = arch (g i j) := rfl

theorem GA.ext {g h : GA n E} (a : compArch g = compArch h) (f : ∀ v, comp v g = comp v h) : g = h :=
  Units.ext <| Matrix.ext fun i j => Adele.ext congr($a i j) fun v => congr($(f v) i j)

@[simp] theorem arch_adeleAt (x) : arch (adeleAt v x) = 0 := Automorphic.arch_adeleAt x
@[simp] theorem ev_adeleAt (x) : ev v (adeleAt v x) = x := Automorphic.ev_adeleAt x
@[simp] theorem ev_adeleAt_ne (h : w ≠ v) (x) : ev w (adeleAt v x) = 0 := Automorphic.ev_adeleAt_ne h x

@[fun_prop] theorem continuous_adeleAt : Continuous (adeleAt v) := by
  refine continuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero, hasBasis_small.tendsto_right_iff]
  intro N ne
  filter_upwards [Metric.closedBall_mem_nhds 0 (norm_pos_iff.2 (Nat.cast_ne_zero.2 ne : (N : v.adicCompletion E) ≠ 0))] with x hx
  refine ⟨by classical simp, fun w => ?_⟩
  obtain rfl | h := eq_or_ne w v
  · simpa using hx
  · simp [h]

theorem matrixAt_apply (h : GL (Fin n) (v.adicCompletion E)) (i j) :
    matrixAt v h i j = (if i = j then 1 else 0) + adeleAt v (h i j - if i = j then 1 else 0) := rfl

@[simp] theorem comp_matrixAt (h : GL (Fin n) _) : comp v (matrixAt v h) = h :=
  Units.ext <| Matrix.ext fun i j => by rw [comp_apply, matrixAt_apply]; split_ifs <;> simp

@[simp] theorem comp_matrixAt_ne (ne : w ≠ v) (h : GL (Fin n) _) : comp w (matrixAt v h) = 1 :=
  Units.ext <| Matrix.ext fun i j => by rw [comp_apply, matrixAt_apply]; split_ifs <;> simp [*]

@[simp] theorem compArch_matrixAt (h : GL (Fin n) _) : compArch (matrixAt v h) = 1 :=
  Units.ext <| Matrix.ext fun i j => by rw [compArch_apply, matrixAt_apply]; split_ifs <;> simp [*]

theorem mul_matrixAt (g : GA n E) (h) : g * matrixAt v h = matrixAt v (comp v g * h * (comp v g)⁻¹) * g :=
  GA.ext (by simp) fun w => by obtain rfl | ne := eq_or_ne w v <;> simp [*]

theorem commute_matrixAt {g : GA n E} (e : comp v g = 1) (h) : Commute g (matrixAt v h) := by
  rw [commute_iff_eq, mul_matrixAt]; simp [e]

@[fun_prop] theorem continuous_comp : Continuous (comp (n := n) v) := (continuous_ev v).generalLinearGroup_map
@[fun_prop] theorem continuous_compArch : Continuous (compArch (n := n) (E := E)) := continuous_arch.generalLinearGroup_map

@[fun_prop] theorem continuous_matrixAt : Continuous (matrixAt (n := n) v) :=
  .units_map _ (continuous_const.add ((continuous_id.sub continuous_const).matrix_map continuous_adeleAt))

section
variable {R S : Type} [CommRing R] [CommRing S] {k : ℕ}

theorem unipotent_apply (x : Fin n → Fin n → R) (i j) :
    unipotent k x i j = (if i = j then 1 else 0) + if i < k ∧ k ≤ j then x i j else 0 := rfl

@[simp] theorem unipotent_zero : unipotent k (0 : Fin n → Fin n → R) = 1 := by ext; simp [unipotent_apply, one_apply]

theorem unipotent_add (x y : Fin n → Fin n → R) : unipotent k (x + y) = unipotent k x * unipotent k y := by
  ext i j
  have (l : Fin n) : (if i < k ∧ k ≤ l then x i l else 0) * (if l < k ∧ k ≤ j then y l j else 0) = 0 := by
    split_ifs <;> first | omega | simp
  simp only [Units.val_mul, mul_apply, unipotent_apply, add_mul, mul_add, this, Finset.sum_add_distrib, boole_mul, mul_boole]
  simp; split_ifs <;> ring

theorem map_unipotent (f : R →+* S) (x : Fin n → Fin n → R) :
    GeneralLinearGroup.map f (unipotent k x) = unipotent k fun i j => f (x i j) := by
  ext; simp [unipotent_apply, apply_ite f]

@[fun_prop] theorem continuous_unipotent [TopologicalSpace R] [IsTopologicalRing R] : Continuous (unipotent (n := n) (R := R) k) := by
  have : Continuous fun x : Fin n → Fin n → R => of fun i j : Fin n => if i < k ∧ k ≤ j then x i j else 0 :=
    continuous_matrix fun i j => by dsimp; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨continuous_const.add this, continuous_const.sub this⟩

end

variable (n E) in
abbrev box : Measure (Fin n → Fin n → Adele E) := .pi fun _ => Automorphic.Tate.cell E (Fin n)

theorem isCuspidal_iff {φ : GA n E → ℂ} (c : Continuous φ) (left : ∀ γ g, φ (global γ * g) = φ g) :
    IsCuspidal φ ↔ ∀ k, 0 < k → k < n → ∀ g, ∫ x, φ (unipotent k x * g) ∂box n E = 0 := by
  let π := QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 E) E)
  have key [MeasurableSpace (AdeleClass E)] [BorelSpace (AdeleClass E)] : ∃ μ : Measure (Fin n → Fin n → AdeleClass E), μ.IsAddHaarMeasure ∧
      ∀ k g, ∫ x, φ (unipotent k (fun i j => (x i j).out) * g) ∂μ = ∫ x, φ (unipotent k x * g) ∂box n E := by
    have m : Measurable π := QuotientAddGroup.continuous_mk.measurable
    have := Automorphic.Tate.isAddHaar_map π m (QuotientAddGroup.mk'_surjective _) fun a x =>
      add_comm x _ ▸ QuotientAddGroup.mk_add_of_mem x ⟨a, rfl⟩
    have p := measurePreserving_pi _ _ fun _ : Fin n => measurePreserving_pi _ _ fun _ : Fin n =>
      m.measurePreserving (volume.restrict (domain E))
    have := Measure.pi.isAddHaarMeasure fun _ : Fin n => (volume.restrict (domain E)).map π
    refine ⟨.pi fun _ => .pi fun _ => (volume.restrict (domain E)).map π, Measure.pi.isAddHaarMeasure _, fun k g => ?_⟩
    have e (x : Fin n → Fin n → Adele E) : φ (unipotent k (fun i j => (π (x i j)).out) * g) = φ (unipotent k x * g) := by
      have (z : Adele E) : ∃ a : E, (π z).out = algebraMap E _ a + z :=
        let ⟨⟨_, a, rfl⟩, h⟩ := QuotientAddGroup.mk_out_eq_add (AdeleRing.principalSubgroup (𝓞 E) E) z; ⟨a, h.trans (add_comm ..)⟩
      choose a h using this
      rw [← left (unipotent k fun i j => a (x i j)) (unipotent k x * g), map_unipotent, ← mul_assoc, ← unipotent_add]
      simp only [h, Pi.add_def]
    have q := IsOpenQuotientMap.piMap fun _ : Fin n => IsOpenQuotientMap.piMap fun _ : Fin n =>
      QuotientAddGroup.isOpenQuotientMap_mk (N := AdeleRing.principalSubgroup (𝓞 E) E)
    rw [← p.map_eq, integral_map p.aemeasurable (Continuous.aestronglyMeasurable ?_)]
    · exact congrArg _ (funext e)
    · exact q.continuous_comp_iff.1 ((c.comp (continuous_unipotent.mul_const g)).congr fun x => (e x).symm)
  refine ⟨fun h k p q g => ?_, fun h _ _ μ _ k p q g => ?_⟩
  · let := borel (AdeleClass E)
    have : BorelSpace (AdeleClass E) := ⟨rfl⟩
    obtain ⟨μ, _, e⟩ := key
    exact (e k g).symm.trans (h μ k p q g)
  · obtain ⟨ν, _, e⟩ := key
    rw [μ.isAddInvariant_eq_smul_of_compactSpace ν, integral_smul_nnreal_measure, e, h k p q, smul_zero]

end RamanujanBound.Cusp
