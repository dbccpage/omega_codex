import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.MatrixCoefficient
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.InfinitePlaces

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Local

theorem Groups.denseRange_zpow_circle {x : Circle} (h : ¬IsOfFinOrder x) : DenseRange fun n : ℤ => x ^ n := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let e := AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))
  obtain ⟨a, rfl⟩ := e.surjective x
  have eq (n : ℤ) : e (n • a) = e a ^ n := by simp only [e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul]
  simp only [← eq]
  refine e.surjective.denseRange.comp (AddCircle.denseRange_zsmul_iff.2 (addOrderOf_eq_zero_iff.2 fun finite => h ?_)) e.continuous
  obtain ⟨n, ne, zero⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1 finite
  exact isOfFinOrder_iff_zpow_eq_one.2 ⟨n, ne, by rw [← eq, zero]; simpa using eq 0⟩

namespace Tower

open Groups

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
  {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] (T : Tower K Ω G) (v : T.Place) {ι J : Type} [Fintype J]
  {ψ : K → Circle} {t : ι → K → ℂ} {P : J → ι → Multiset (ℤ × ℝ)} {φ j : Pt K}

def complexGroup : Subgroup (Pt K) := (T.isLocalKernel v).group ⊓ T.gal.ker.comap (.mk' Pt.sheet fun _ _ => rfl)

theorem mem_complexGroup : φ ∈ T.complexGroup v ↔ φ ∈ localSet (T.kernel v) ∧ T.gal φ.sheet = 1 := .rfl

theorem isClosed_complexGroup : IsClosed (T.complexGroup v : Set (Pt K)) :=
  (isClosed_localSet _).inter (T.isClosed_ker_gal.preimage TowerGroup.continuous_sheet)

theorem conj_mem_complexGroup (hj : j ∈ localSet (T.kernel v)) (mem : φ ∈ T.complexGroup v) : j * φ * j⁻¹ ∈ T.complexGroup v :=
  have h := T.isLocalKernel v
  ⟨h.mul_mem (h.mul_mem hj mem.1) (h.inv_mem hj), T.gal.normal_ker.conj_mem _ mem.2 _⟩

variable {T}

def IsAngle.angle (h : T.IsAngle ψ) : T.complexGroup v →* Circle := .mk' (ψ ·.1.sheet) fun a b => h.map_mul a.2.2 b.2.2

theorem IsAngle.complexCoord_mul (h : T.IsAngle ψ) {a b : Pt K} (ha : T.gal a.sheet = 1) (hb : T.gal b.sheet = 1) :
    complexCoord ψ (a * b) = complexCoord ψ a * complexCoord ψ b := by
  ext
  simp only [complexCoord, Units.val_mul, Units.val_mk0]
  rw [Pt.mul_sheet, Pt.mul_u, h.map_mul ha hb, add_div, exp_add, Complex.ofReal_mul, Circle.coe_mul, mul_mul_mul_comm]

def IsAngle.coord (h : T.IsAngle ψ) : T.complexGroup v →* ℂˣ := .mk' (fun a => complexCoord ψ a.1) fun a b => by
  rw [Subgroup.coe_mul]
  exact h.complexCoord_mul a.2.2 b.2.2

variable {v}

namespace IsRealPlace

variable (real : T.IsRealPlace v)
include real

theorem mem_of_ae [IsAlgClosed Ω] {Z : Set (Pt K)} (closed : IsClosed Z)
    (ae : ∀ᵐ φ ∂T.kernel v, φ ∈ rectangle (Ioi 0) T.gal.ker → φ ∈ Z) (mem : φ ∈ T.complexGroup v) (pos : 0 < φ.u) : φ ∈ Z := by
  obtain ⟨N, hN⟩ := exists_complex_level Ω
  refine mem_of_mem_localSet (A := {φ | φ ∈ rectangle (Ioi 0) (T.gal ⁻¹' N) → φ ∈ Z})
    (isClosed_imp ((isOpen_Ioi.preimage TowerGroup.continuous_u).inter ((N.isOpen.preimage T.continuous_gal).preimage
      TowerGroup.continuous_sheet)) closed) ?_ mem.1 (by rintro rfl; simp at pos) ⟨pos, by simp [((T.mem_complexGroup v).1 mem).2]⟩
  filter_upwards [ae, (rectangle_ae_eq hN real.isSpread.conj subset_rfl).mem_iff] with _ a b m using a (b.2 m)

theorem exists_of_ae [IsAlgClosed Ω] {p : Pt K → Prop} (ae : ∀ᵐ φ ∂T.kernel v, φ ∈ rectangle (Ioi 0) T.gal.ker → p φ) :
    ∃ φ : T.complexGroup v, p φ :=
  let ⟨φ, m, a, b⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (lt_of_lt_of_le (by simp [real.pos])
    (real.isSpread.le_kernel measurableSet_Ioi subset_rfl)).ne' (ae_restrict_of_ae ((ae_mem_localSet _).and ae))
  ⟨⟨φ, a, m.2⟩, b m⟩

theorem surjective_coord (h : T.IsAngle ψ) {g : T.complexGroup v} (infinite : ¬IsOfFinOrder (h.angle v g)) :
    Function.Surjective (h.coord v) := fun z => by
  obtain ⟨j, hj, -, ⟨e, conj⟩, -⟩ := real.exists_conj
  let g' : T.complexGroup v := ⟨_, T.conj_mem_complexGroup v hj g.2⟩
  have inv : h.angle v g' = (h.angle v g)⁻¹ := h.map_conj conj g.2.2
  have circle (x : Circle) : x ∈ (ψ ·.sheet) '' (ofDegree 0 0 ∩ (T.complexGroup v : Set (Pt K))) :=
    (denseRange_zpow_circle (x := h.angle v g ^ 2) fun k => infinite (k.of_pow two_ne_zero)).induction_on x
      (((isCompact_ofDegree 0 0).inter_right (T.isClosed_complexGroup v)).image (h.continuous.comp TowerGroup.continuous_sheet)).isClosed
      fun n => ⟨((g * g'⁻¹) ^ n).1, ⟨by simp [g'], Subtype.prop _⟩, show h.angle v _ = _ by simp [inv, sq]⟩
  obtain ⟨a, ha, u, one⟩ := real.exists_u_eq (2 * log ‖(z : ℂ)‖)
  obtain ⟨x, hx⟩ : ∃ x : Circle, (x : ℂ) = z / ‖(z : ℂ)‖ := ⟨⟨_, mem_sphere_zero_iff_norm.2 (by simp)⟩, rfl⟩
  obtain ⟨b, ⟨zero, hb⟩, (eq : ψ _ = _)⟩ := circle ((ψ a.sheet)⁻¹ * x)
  refine ⟨⟨a * b, mul_mem ⟨ha, one⟩ hb⟩, complexCoord_eq_iff.2 ⟨by simpa [u] using zero, ?_⟩⟩
  rw [Pt.mul_sheet, h.map_mul (b := b.sheet) one hb.2, eq, mul_inv_cancel_left, hx]

theorem injective_coord (h : T.HasMoments ψ t P)
    (graph : ∀ φ : T.complexGroup v, 0 < φ.1.u → ∃ τ, ∀ i, t i φ.1.sheet = parameterTrace (P τ i) (h.isAngle.coord v φ)) :
    Function.Injective (h.isAngle.coord v) := by
  refine (injective_iff_map_eq_one _).2 fun a one => ?_
  obtain ⟨zero, angle⟩ : a.1.u = 0 ∧ ψ a.1.sheet = 1 := by simpa [Circle.coe_eq_one] using complexCoord_eq_iff.1 one
  obtain ⟨g, u⟩ : ∃ g : T.complexGroup v, g.1.u = 1 := let ⟨g, mem, u, one⟩ := real.exists_u_eq 1; ⟨⟨g, mem, one⟩, u⟩
  let χ : ℂˣ →* ℤ × ℝ → Circle := .mk' (fun z n => ⟨unitaryChar n z, mem_sphere_zero_iff_norm.2 (by simp)⟩)
    fun _ _ => funext fun _ => Circle.ext (unitaryChar_mul ..)
  have closed : IsClosed {x : K × (ℤ × ℝ → Circle) | ∃ τ, ∀ i, t i (x.1 * a.1.sheet) = ((P τ i).map fun n => (x.2 n : ℂ)).sum} := by
    simp only [setOf_exists, setOf_forall]
    exact isClosed_iUnion_of_finite fun τ => isClosed_iInter fun i => isClosed_eq ((h.continuous i).comp (by fun_prop))
      (continuous_multiset_sum _ fun n _ => continuous_subtype_val.comp ((continuous_apply n).comp continuous_snd))
  obtain ⟨τ, eq⟩ := closed.mem_of_mapClusterPt (mapClusterPt_one_atTop_pow (g.1.sheet, χ (h.isAngle.coord v g))) <|
    (eventually_gt_atTop 0).mono fun m pos => by
      have := graph (g ^ m * a) (by simpa [u, zero])
      rw [map_mul, one, mul_one, map_pow] at this
      rw [Prod.pow_mk, ← map_pow, ← Pt.pow_sheet]
      exact this
  exact Subtype.ext (Pt.ext zero (h.faithful a.2.2 angle fun i => by simpa [h.rank_eq τ] using eq i))

theorem exists_chart (h : T.IsAngle ψ) (bijective : Function.Bijective (h.coord v)) : ∃ c, T.IsComplexChart v (ψ ·) c := by
  have := (Units.isOpenEmbedding_val (R := ℂ)).locallyCompactSpace
  have : SigmaCompactSpace (T.complexGroup v) := (T.isClosed_complexGroup v).sigmaCompactSpace
  let e := MulEquiv.ofBijective _ bijective
  have eq (z) := complexCoord_eq_iff.1 (e.apply_symm_apply z)
  refine ⟨(T.complexGroup v).subtype.comp e.symm.toMonoidHom, continuous_subtype_val.comp (e.toEquiv.continuous_symm_iff.2
    ((h.coord v).isOpenMap_of_sigmaCompact bijective.2 ((continuous_complexCoord h.continuous).comp continuous_subtype_val))),
    fun z => (eq z).1, fun z => (eq z).2, fun φ => ⟨by rintro ⟨z, rfl⟩; exact (e.symm z).2, fun mem => ⟨e ⟨φ, mem⟩, by simp⟩⟩,
    fun j hj ne z => congrArg Subtype.val ((e.eq_symm_apply (y := ⟨_, T.conj_mem_complexGroup v hj (e.symm z).2⟩)).2 ?_)⟩
  obtain ⟨_, -, -, ⟨_, conj⟩, all⟩ := real.exists_conj
  rw [← (all j hj).resolve_left ne] at conj
  refine complexCoord_eq_iff.2 ⟨by simpa using (eq z).1, (congrArg Subtype.val (h.map_conj conj (e.symm z).2.2)).trans ?_⟩
  exact (Circle.coe_inv_eq_conj _).trans ((congrArg _ (eq z).2).trans (by simp))

end IsRealPlace

namespace IsComplexChart

variable {c : ℂˣ →* Pt K} (hc : T.IsComplexChart v (ψ ·) c) (z : ℂˣ)
include hc

theorem mem_complexGroup : c z ∈ T.complexGroup v := (hc.mem_range _).1 ⟨z, rfl⟩

theorem complexCoord_eq : complexCoord ψ (c z) = z := complexCoord_eq_iff.2 ⟨hc.u_eq z, hc.character z⟩

theorem u_pos_of_one_lt (big : 1 < ‖(z : ℂ)‖) : 0 < (c z).u := hc.u_eq z ▸ mul_pos two_pos (log_pos big)

theorem isCoefficient (h : T.HasMoments ψ t P) (i : ι) : IsCoefficient fun z => t i (c z).sheet := by
  obtain ⟨r, U, eq⟩ := h.isTrace i
  refine .of_sum (ι := Fin r × Fin r) ((h.continuous i).comp (TowerGroup.continuous_sheet.comp hc.continuous))
    (fun p z => U (c z).sheet p.1 p.2) (fun p z => U (c z).sheet p.2 p.1) fun z w => ?_
  rw [map_mul, Fintype.sum_prod_type]
  exact eq (hc.mem_complexGroup z).2 (hc.mem_complexGroup w).2

end IsComplexChart

end Tower

end FontaineMazurTheory.Local
