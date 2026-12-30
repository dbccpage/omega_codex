import Gln.GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.CellContinuity
import Gln.GaussianModel.Ramanujan.BaseChange.FundamentalLemma.Defs
import Gln.GaussianModel.Ramanujan.BaseChange.LocalHaarMeasure

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Compare
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E}

section
variable {R S : Type} [CommRing R] [CommRing S]

def phase (y : Twice n → R) : R := -simple fun p => y (.inl p) + y (.inr p)

theorem map_phase {F : Type} [FunLike F R S] [AddMonoidHomClass F R S] (f : F) (y : Twice n → R) : f (phase y) = phase fun i => f (y i) := by
  simp [phase, simple]

theorem phase_add (x y : Twice n → R) : (phase fun i => x i + y i) = phase x + phase y := by
  simp only [phase, simple, Finset.sum_add_distrib]; ring

def long : GL (Fin n) R := ⟨.submatrix 1 Fin.rev id, .submatrix 1 Fin.rev id,
  by ext; simp [mul_apply, one_apply, Fin.rev_eq_iff], by ext; simp [mul_apply, one_apply, Fin.rev_eq_iff]⟩

theorem long_mul (X : Matrix (Fin n) (Fin n) R) : long.1 * X = X.submatrix Fin.rev id := by ext; simp [long, mul_apply, one_apply]

theorem mul_long (X : Matrix (Fin n) (Fin n) R) : X * long.1 = X.submatrix id Fin.rev := by ext; simp [long, mul_apply, one_apply, Fin.rev_eq_iff]

@[simp] theorem long_long : (long * long : GL (Fin n) R) = 1 := mul_inv_cancel long

@[simp] theorem long_long_mul (g : GL (Fin n) R) : long * (long * g) = g := by rw [← mul_assoc, long_long, one_mul]

@[simp] theorem map_long (f : R →+* S) : GeneralLinearGroup.map f (long : GL (Fin n) R) = long := by ext; simp [long, one_apply, apply_ite f]

def wide (f : GL (Fin n) R → ℂ) : Matrix (Fin n) (Fin n) R → ℂ := Function.extend Units.val (fun g => f (long * g)) 0

variable {f : GL (Fin n) R → ℂ} {X : Matrix (Fin n) (Fin n) R}

@[simp] theorem wide_coe (g : GL (Fin n) R) : wide f g.1 = f (long * g) := Units.val_injective.extend_apply ..

theorem wide_eq_zero (h : ¬IsUnit X) : wide f X = 0 := Function.extend_apply' _ _ _ h

theorem of_wide_ne (h : wide f X ≠ 0) : ∃ g, f g ≠ 0 ∧ (long * g).1 = X := by
  obtain ⟨g, rfl⟩ := not_imp_comm.1 wide_eq_zero h
  exact ⟨long * g, by simpa using h, by simp⟩

theorem compact_wide [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (k : HasCompactSupport f) : HasCompactSupport (wide f) :=
  (k.comp_homeomorph (.mulLeft long)).extend_zero Units.continuous_val

theorem coe_torus (t : Fin n → Rˣ) :
    (Units.map (diagonalRingHom (Fin n) R).toMonoidHom (MulEquiv.piUnits.symm t)).1 = diagonal fun i => (t i).1 := rfl

def point (p : (Twice n → R) × (Fin n → Rˣ)) : GL (Fin n) R :=
  (lower fun i => p.1 (.inr i)) * Units.map (diagonalRingHom (Fin n) R).toMonoidHom (MulEquiv.piUnits.symm p.2) * upper fun i => p.1 (.inl i)

theorem coe_point (p : (Twice n → R) × (Fin n → Rˣ)) : (point p).1 = chart 0 p := (form_zero ..).symm

@[fun_prop] theorem continuous_point [TopologicalSpace R] [IsTopologicalRing R] : Continuous (point (n := n) (R := R)) := by
  refine .mul (.mul (by fun_prop) (Units.continuous_iff.2 ⟨?_, ?_⟩)) (by fun_prop)
  · exact Continuous.matrix_diagonal (A := fun (p : (Twice n → R) × (Fin n → Rˣ)) i => (p.2 i).1) (by fun_prop)
  · exact Continuous.matrix_diagonal (A := fun (p : (Twice n → R) × (Fin n → Rˣ)) i => (p.2 i)⁻¹.1) (by fun_prop)

end

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → ℂ}

theorem eventually_on {f : Y × X → ℂ} (l : IsLocallyConstant f) {C : Set X} (k : IsCompact C) (y) : ∀ᶠ z in 𝓝 y, ∀ x ∈ C, f (z, x) = f (y, x) :=
  k.eventually_forall_of_forall_eventually fun x _ => by
    filter_upwards [l.eventually_eq (y, x), (l.comp_continuous (f := fun p : Y × X => (y, p.2)) (by fun_prop)).eventually_eq (y, x)] with p a b
    exact a.trans b.symm

theorem step_extend [T2Space Y] (s : IsStep f) {e : X → Y} (o : IsOpenEmbedding e) : IsStep (e.extend f 0) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, s.2.extend_zero o.continuous⟩
  by_cases m : y ∈ tsupport (e.extend f 0)
  · obtain ⟨x, -, rfl⟩ := s.2.tsupport_extend_zero_subset o.continuous m
    simpa only [← o.map_nhds_eq, eventually_map, o.injective.extend_apply] using s.1.eventually_eq x
  · exact (notMem_tsupport_iff_eventuallyEq.1 m).mono fun _ h => h.trans (image_eq_zero_of_notMem_tsupport m).symm

theorem step_fixed (s : IsStep f) [Group Y] [ContinuousInv Y] {act : Y → X → X} (c : Continuous fun p : Y × X => act p.1 p.2) (one : ∀ x, act 1 x = x)
    (inv : ∀ g x, act g⁻¹ (act g x) = x) : ∀ᶠ g in 𝓝 1, ∀ x, f (act g x) = f x := by
  have h := eventually_on (s.1.comp_continuous c) s.2 1
  filter_upwards [h, (continuous_inv.tendsto' 1 1 inv_one).eventually h] with g a b x
  by_cases m : x ∈ tsupport f
  · simpa [one] using a x m
  by_cases m' : act g x ∈ tsupport f
  · simpa [one, inv] using (b _ m').symm
  rw [image_eq_zero_of_notMem_tsupport m, image_eq_zero_of_notMem_tsupport m']

end

variable {ψ : AddChar (Loc v) ℂ} {c : Loc v} {X : Matrix (Fin n) (Fin n) (Loc v)} {f : GL (Fin n) (Loc v) → ℂ}

theorem orbital_eq (Φ) (t : Fin n → Loc v) : orbital ψ c Φ t = ∫ y, Φ (form c y t) * ψ (phase y) := rfl

theorem cell_wide (o : OnCell f) (h : wide f X ≠ 0) : Cell 0 X := by
  obtain ⟨g, ne, rfl⟩ := of_wide_ne h
  rw [cell_zero, Units.val_mul, long_mul]; exact o g ne

theorem exists_transfer (d : SelfDual ψ) (c : Loc v) (s : IsStep f) (o : OnCell f) {χ : (Fin n → (Loc v)ˣ) → ℂ} (l : IsLocallyConstant χ) :
    ∃ Φ, IsStep Φ ∧ (∀ X, Φ X ≠ 0 → Cell c X) ∧ ∀ t, orbital ψ c Φ (fun i => (t i).1) = χ t * orbital ψ 0 (wide f) fun i => (t i).1 := by
  obtain ⟨C, k, sub⟩ : ∃ C, IsCompact C ∧ ∀ p ∉ C, wide f (chart 0 p) = 0 := by
    have : IsCompact f.support := s.2.of_isClosed_subset (s.1.isOpen_fiber 0).isClosed_compl subset_closure
    refine ⟨_, (isOpenEmbedding_chart 0).isInducing.isCompact_preimage' (this.image (f := fun g => (long * g).1) (by fun_prop)) ?_,
      fun p => not_imp_comm.1 of_wide_ne⟩
    rintro _ ⟨g, ne, rfl⟩
    exact (mem_range_chart 0).2 (cell_wide o (by rwa [wide_coe, long_long_mul]))
  have ω : IsLocallyConstant fun t : Fin n → (Loc v)ˣ => orbital ψ 0 (wide f) fun i => (t i).1 := by
    have : IsLocallyConstant fun p : (Fin n → (Loc v)ˣ) × (Twice n → Loc v) => wide f (chart 0 (p.2, p.1)) := by
      simp only [← coe_point, wide_coe]; exact s.1.comp_continuous (by fun_prop)
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => (eventually_on this (k.image continuous_fst) t).mono fun t' h => ?_
    refine congrArg (MeasureTheory.integral _) (funext fun y => congrArg (· * _) ?_)
    by_cases m : y ∈ Prod.fst '' C
    exacts [h y m, (sub (y, t') fun h => m ⟨_, h, rfl⟩).trans (sub (y, t) fun h => m ⟨_, h, rfl⟩).symm]
  let B := Metric.closedBall (0 : Twice n → Loc v) 1
  have β : IsLocallyConstant (B.indicator (1 : (Twice n → Loc v) → ℂ)) := (LocallyConstant.charFn ℂ (IsUltrametricDist.isClopen_closedBall _ one_ne_zero)).2
  refine ⟨(chart c).extend (fun p => B.indicator 1 p.1 * (χ p.2 * orbital ψ 0 (wide f) fun i => (p.2 i).1)) 0,
    step_extend ⟨(β.comp_continuous continuous_fst).mul ((l.mul ω).comp_continuous continuous_snd), ?_⟩ (isOpenEmbedding_chart c),
    fun X h => (mem_range_chart c).1 (by_contra fun m => h (Function.extend_apply' _ _ _ m)), fun t => ?_⟩
  · refine .intro ((isCompact_closedBall 0 1).prod (k.image continuous_snd)) fun p m => ?_
    obtain m | m := not_and_or.1 m
    · exact mul_eq_zero_of_left (Set.indicator_of_notMem m _) _
    · have this (y) : wide f (form 0 y fun i => (p.2 i).1) = 0 := sub (y, p.2) fun h => m ⟨_, h, rfl⟩
      simp [orbital_eq, this]
  rw [orbital_eq]
  calc _ = ∫ y, B.indicator (fun _ => χ t * orbital ψ 0 (wide f) fun i => (t i).1) y := congrArg _ (funext fun y => ?_)
    _ = _ := by
      rw [integral_indicator_const _ measurableSet_closedBall, Measure.real, volume_pi_closedBall _ zero_le_one]; simp [volume_ball]
  refine (congrArg (· * _) ((chart_injective c).extend_apply _ _ (y, t))).trans ?_
  by_cases m : y ∈ B
  · have i (i) := mem_integers.2 ((norm_le_pi_norm y i).trans (mem_closedBall_zero_iff.1 m))
    simp [m, d.eq_one (x := phase y) (mem_integers.1 (neg_mem (sum_mem fun _ _ => add_mem (i _) (i _))))]
  · simp [m]

end RamanujanBound.Change.Compare
