import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.ArchimedeanChart
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.TraceRelations

open MeasureTheory Set FontaineMazurTheory.Local.Groups

namespace FontaineMazurTheory.Local.Tower.HasMoments

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
  {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {T : Tower K Ω G} {ι J : Type} [Fintype J]
  {ψ : K → Circle} {t : ι → K → ℂ} {P : J → ι → Multiset (ℤ × ℝ)} (hP : T.HasMoments ψ t P) (hT : T.CarriesInfinity)
include hP hT

theorem ae_exists_chart : ∀ᵐ v, 0 < T.archMass v →
    ∃ h τ, T.IsComplexChart v (ψ ·) h ∧ ∀ i z, t i (h z).sheet = parameterTrace (P τ i) z := by
  filter_upwards [hT.ae_isRealPlace, T.ae_ae_of_complexTotal hP.isAngle.ae_not_isOfFinOrder,
    T.ae_ae_of_complexTotal (p := (· ∈ T.complexTotal.support)) Measure.support_mem_ae] with v real infinite support pos
  have real := real pos
  have graph (φ : T.complexGroup v) (u : 0 < φ.1.u) :=
    hP.exists_of_mem_support (real.mem_of_ae Measure.isClosed_support (support pos) φ.2 u)
  obtain ⟨g, infinite⟩ := real.exists_of_ae (infinite pos)
  obtain ⟨c, hc⟩ := real.exists_chart hP.isAngle ⟨real.injective_coord hP graph, real.surjective_coord _ (g := g) infinite⟩
  obtain ⟨τ, eq⟩ := exists_forall_eq (fun _ => hc.isCoefficient hP) (fun τ i => isCoefficient_parameterTrace (P τ i))
    fun z big => by simpa only [hc.complexCoord_eq] using graph ⟨_, hc.mem_complexGroup z⟩ (hc.u_pos_of_one_lt z big)
  exact ⟨c, τ, hc, eq⟩

theorem frequently_chart (τ : J) : ∃ᵐ v, 0 < T.archMass v ∧
    ∃ h, T.IsComplexChart v (ψ ·) h ∧ ∀ i z, t i (h z).sheet = parameterTrace (P τ i) z := fun none => by
  classical
  let J' := {σ // ∃ i, parameterTrace (P τ i) ≠ parameterTrace (P σ i)}
  choose i ne using fun σ : J' => σ.2
  have hF := IsPolynomial.prod fun σ : J' => .difference (i σ) (P σ (i σ))
  have vanishes := (hP.ae_eq_zero_iff hF).1 (by
    have set := (isClosed_eq (hF.continuous.comp hP.continuous_traces) (continuous_const (y := 0))).measurableSet.compl
    refine (Measure.restrict_apply set).trans ((T.archTotal_apply (set.inter T.measurableSet_complex)).trans
      (lintegral_eq_zero_of_ae_eq_zero ((ae_restrict_iff' T.measurableSet_noPrime).2 ?_)))
    filter_upwards [none, hP.ae_exists_chart hT, hT.ae_archMass_pos] with v none chart pos zero
    by_contra heavy
    obtain ⟨φ, ⟨out, u, one⟩, mem⟩ := exists_mem_localSet heavy
    have pos := pos zero φ mem (ne_of_gt u)
    obtain ⟨c, σ, hc, eq⟩ := chart pos
    obtain ⟨z, rfl⟩ := (hc.mem_range φ).2 ⟨mem, one⟩
    exact out (Finset.prod_eq_zero (Finset.mem_univ (⟨σ, not_forall.1 fun same =>
      none ⟨pos, c, hc, by simpa only [same] using eq⟩⟩ : J')) (by simp [eq, hc.complexCoord_eq]))) τ
  obtain ⟨v, pos, real, chart, vanishes⟩ := ((frequently_ae_iff.2 hT.volume_ne_zero).and_eventually
    (hT.ae_isRealPlace.and ((hP.ae_exists_chart hT).and (T.ae_ae_of_complexTotal vanishes)))).exists
  obtain ⟨c, -, hc, -⟩ := chart pos
  obtain ⟨σ, eq⟩ := exists_forall_eq (ι := Unit) (fun σ _ => isCoefficient_parameterTrace (P τ (i σ)))
    (fun (σ : J') _ => isCoefficient_parameterTrace (P σ (i σ))) fun z big => by
      have zero := ((real pos).mem_of_ae (isClosed_eq (hF.continuous.comp
        (hP.continuous_parameters τ)) continuous_const) (vanishes pos) (hc.mem_complexGroup z) (hc.u_pos_of_one_lt z big))
      rw [mem_setOf, Function.comp_apply] at zero
      obtain ⟨σ, -, eq⟩ := Finset.prod_eq_zero_iff.1 zero
      exact ⟨σ, fun _ => by simpa only [hc.complexCoord_eq, sub_eq_zero] using eq⟩
  exact ne σ (funext (eq ()))

theorem exists_places (τ : J) : ∃ A, ∃ m > 0, MeasurableSet A ∧ volume A ≠ 0 ∧ volume A ≠ ⊤ ∧ ∀ v ∈ A,
    T.IsRealPlace v ∧ m ≤ T.archMass v ∧
      ∃ h, T.IsComplexChart v (ψ ·) h ∧ ∀ i z, t i (h z).sheet = parameterTrace (P τ i) z := by
  let Z := {φ : Pt K | (t · φ.sheet) = fun i => parameterTrace (P τ i) (complexCoord ψ φ)}
  have closed : IsClosed Z := isClosed_eq hP.continuous_traces.snd (hP.continuous_parameters τ).snd
  obtain ⟨C, full, hC, chart⟩ := (hP.ae_exists_chart hT).exists_measurable_mem
  obtain ⟨A, sub, m, pos, hA, ne, finite, real⟩ := hT.exists_places
    (hC.inter (T.measurable_kernel_apply (T.measurableSet_complex.diff closed.measurableSet) (measurableSet_singleton 0))) <|
    frequently_ae_mem_iff.1 <| ((hP.frequently_chart hT τ).and_eventually full).mono fun v ⟨⟨pos, c, hc, eq⟩, mem⟩ => by
      refine ⟨⟨mem, by_contra fun heavy => ?_⟩, pos⟩
      obtain ⟨φ, ⟨⟨-, one⟩, out⟩, mem⟩ := exists_mem_localSet heavy
      obtain ⟨z, rfl⟩ := (hc.mem_range φ).2 ⟨mem, one⟩
      exact out (by simp [Z, eq, hc.complexCoord_eq])
  refine ⟨A, m, pos, hA, ne, finite, fun v mem => ?_⟩
  obtain ⟨real, le⟩ := real v mem
  obtain ⟨c, -, hc, -⟩ := chart v (sub mem).1 real.pos
  obtain ⟨-, eq⟩ := exists_forall_eq (J := Unit) (fun _ => hc.isCoefficient hP) (fun _ i => isCoefficient_parameterTrace (P τ i))
    fun z big => ⟨(), fun i => by simpa only [hc.complexCoord_eq] using (congrFun
      (real.mem_of_ae closed (ae_le_set.2 (sub mem).2) (hc.mem_complexGroup z) (hc.u_pos_of_one_lt z big)) i)⟩
  exact ⟨real, le, c, hc, eq⟩

end FontaineMazurTheory.Local.Tower.HasMoments
