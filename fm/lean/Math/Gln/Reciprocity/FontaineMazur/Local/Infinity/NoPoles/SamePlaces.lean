import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.Effective
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.InfinitePlaces

noncomputable section

open MeasureTheory Set Filter Topology FontaineMazurTheory.Local.Lattice

namespace FontaineMazurTheory.Local.Infinity.NoPoles

variable {K K' : Type} [Group K] [TowerGroup K] [Group K'] [TowerGroup K'] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ}

namespace SamePlaces

section

variable {T : Sites K Λ} {T' : Sites K' Λ} (e : SamePlaces T T')

@[simps] def symm : SamePlaces T' T :=
  ⟨e.equiv.symm, e.measurePreserving.symm, fun f => by simp [e.chart_eq, Function.comp_def], fun v => by simp [← e.prime_eq]⟩

theorem ae {p : T'.Place → Prop} (h : ∀ᵐ v, p v) : ∀ᵐ v, p (e.equiv v) := e.measurePreserving.quasiMeasurePreserving.ae h

theorem ae_eq {f f'} (h : Integrable f) (h' : Integrable f') (eq : T'.chart f' = T.chart f) : ∀ᵐ v, f' (e.equiv v) = f v :=
  (T.chart.eq_iff (e.measurePreserving.integrable_comp_of_integrable h') h).1 ((e.chart_eq _).symm.trans eq)

theorem depth_preimage (A) : T.depth (e.equiv ⁻¹' A) = T'.depth A := (e.chart_eq (A.indicator 1)).symm

theorem real_preimage (A) : volume.real (e.equiv ⁻¹' A) = volume.real A := congrArg ENNReal.toReal (e.measurePreserving.measure_preimage_equiv A)

variable {W : Type} [Fintype W] (C : Probe T W) (rep : W → Pt K')

@[simps] def probe : Probe T' W where
  fn w v := C.fn w (e.equiv.symm v)
  nonneg _ _ := C.nonneg ..
  measurable w := (C.measurable w).comp e.equiv.symm.measurable
  integrable w := e.symm.measurePreserving.integrable_comp_of_integrable (C.integrable w)
  disjoint := C.disjoint
  apart := by simpa [e.chart_eq, Function.comp_def] using C.apart
  rep := rep

theorem depth_transport_samePlaces : (e.probe C rep).depth = C.depth := funext fun _ => (e.symm.chart_eq _).symm

theorem upper_apart_transport_samePlaces [Registers G] {A α : Type} [Finite A] [Nonempty A] (s : ℕ) (κ : W → A → α) :
    upper G (e.probe C rep).apart s κ = upper G C.apart s κ := by
  congr 1; exact e.depth_transport_samePlaces C rep

end

variable {T : Tower K Ω G} {T' : Tower K' Ω G} (e : SamePlaces T.toSites T'.toSites) (places : T'.places = T.places) (emb : T'.emb = T.emb)

private theorem integrable_fibre (T : Tower K Ω G) (N : Level Ω) {p : ℕ} (hp : p.Prime) (g) :
    Integrable ({v | T.prime v = p ∧ N.res (T.gal (T.sheet v)) = g}.indicator (1 : T.Place → ℝ)) :=
  (integrable_indicator_iff ((T.measurable_prime (.singleton p)).inter (Poles.measurable_res T N (.singleton g)))).2 <|
    integrableOn_const (measure_ne_top_of_subset inter_subset_left ((T.volume_prime hp).trans_ne ENNReal.ofReal_ne_top))

private theorem kernel_eq {H : Type} [Group H] [SheetGroup H] {P P' : PrimeDepths Λ} (eq : P' = P) {law : Cover.FrobeniusLaw H}
    {V : Cover.Places P law} {V' : Cover.Places P' law} {Q Q' κ κ'} (h : Kernel.IsKernel G V Q κ) (h' : Kernel.IsKernel G V' Q' κ')
    (agree : ∀ p, law.Good p → ∀ f, Integrable f (law.weighted p) → V'.chart p f = V.chart p f) {f} (off : Kernel.Off f) : κ f = κ' f := by
  subst eq
  refine h.comap h' (.id _) continuous_id Function.surjective_id (.of_forall fun p A m => ?_) off
  by_cases good : law.Good p
  · exact agree p good _ ((integrable_const 1).indicator m)
  have z : law.weighted p = 0 := by
    simp [Cover.FrobeniusLaw.weighted, Measure.measure_univ_eq_zero.1 ((law.measure_univ p).trans (if_neg good))]
  have zero (V : Cover.Places P' law) A : V.above p A = 0 :=
    ((V.chart p).congr_ae (g := 0) (by simp [z]) (by simp [z, EventuallyEq])).trans (Chart.map_zero _)
  rw [zero, zero]

include places emb

theorem ae_res_eq (N : Level Ω) : ∀ᵐ v, (T.prime v).Prime → T.prime v ∉ Primes.ramified N.Fixed →
    N.res (T'.gal (T'.sheet (e.equiv v))) = N.res (T.gal (T.sheet v)) := by
  have each (p : {p : ℕ // p.Prime ∧ p ∉ Primes.ramified N.Fixed}) g := e.ae_eq (integrable_fibre T N p.2.1 g) (integrable_fibre T' N p.2.1 g) <|
    (T'.depth_eq N.Fixed p.2.1 p.2.2 g).trans <| .trans (by rw [places, emb]) (T.depth_eq N.Fixed p.2.1 p.2.2 g).symm
  filter_upwards [ae_all_iff.2 fun p => ae_all_iff.2 (each p)] with v h hp good
  by_contra ne
  simpa [ne] using h ⟨_, hp, good⟩ (N.res (T.gal (T.sheet v)))

theorem ae_integral_eq {f : ℝ → ℝ} (nonneg : 0 ≤ f) (cont : Continuous f) (supp : HasCompactSupport f) (off : ∀ᶠ u in 𝓝 0, f u = 0) :
    IsOff (fun φ : Pt K => f φ.u) ∧ ∀ᵐ v, ∫ φ, f φ.u ∂T'.kernel (e.equiv v) = ∫ φ, f φ.u ∂T.kernel v := by
  let N : Level Ω := ⟨⊤, Subgroup.normal_top⟩
  obtain ⟨V, Q, c⟩ := T.galoisCover N
  obtain ⟨V', Q', c'⟩ := T'.galoisCover N
  have o : Kernel.Off fun x : Pt Gal(N.Fixed/ℚ) => f x.u := LieCover.off_mk (fun _ => nonneg _) (cont.comp Pt.continuous_u)
    (LieCover.hasCompactSupport_comp (isProperMap_fst_of_compactSpace.comp (Pt.isometryProd (K := Gal(N.Fixed/ℚ))).toHomeomorph.isProperMap) supp)
    ((Pt.continuous_u.tendsto' (1 : Pt Gal(N.Fixed/ℚ)) 0 rfl).eventually off :)
  have o₁ := LieCover.isOff ⟨_, _, _, c.continuous, c.surjective, V, Q, c.hasCurve⟩ o
  have o₂ := LieCover.isOff ⟨_, _, _, c'.continuous, c'.surjective, V', Q', c'.hasCurve⟩ o
  refine ⟨o₁, e.ae_eq (T.integrable_kernel o₁) (T'.integrable_kernel o₂) <| .symm <|
    kernel_eq (by rw [← T.places_primes, ← T'.places_primes, places]) c.isKernel c'.isKernel (fun p good g int => ?_) o⟩
  have one g : N.res g = 1 := N.res_eq_one.2 trivial
  rw [c.chart_eq good int, c'.chart_eq good int, e.chart_eq]
  exact congrArg _ (funext fun v => by simp only [Function.comp_apply, indicator_apply, mem_setOf, e.prime_eq, MonoidHom.comp_apply, one])

theorem ae_isRealPlace [IsAlgClosed Ω] (carries : T'.CarriesInfinity) : ∀ᵐ v, T.IsRealPlace v → T'.IsRealPlace (e.equiv v) := by
  let f : ContDiffBump (3 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have off : ∀ᶠ u in 𝓝 0, f u = 0 := notMem_tsupport_iff_eventuallyEq.1 (by norm_num [f.tsupport_eq, f])
  obtain ⟨o, same⟩ := e.ae_integral_eq places emb f.nonneg' f.continuous f.hasCompactSupport off
  filter_upwards [same, e.ae carries.ae_isRealPlace, e.ae carries.ae_archMass_pos] with v same real arch h
  obtain ⟨φ, mem, eq, -⟩ := h.exists_u_eq 3
  have pos : 0 < ∫ φ, f φ.u ∂T.kernel v :=
    (integral_pos_iff_support_of_nonneg o.nonneg (Riesz.IsRadon.integrable ⟨(T.isLocalKernel v).1, (T.isLocalKernel v).2⟩ o)).2 <|
      (Measure.mem_support_iff_forall φ).1 (mem.resolve_left (by rintro rfl; simp at eq)) _ <|
        o.continuous.isOpen_support.mem_nhds (f.pos_of_mem_ball (by simp [eq, f])).ne'
  obtain ⟨ψ, ne, m⟩ := ((frequently_ae_ne_zero_of_integral_ne_zero (same.trans_ne pos.ne')).and_eventually Measure.support_mem_ae).exists
  exact real <| arch ((e.prime_eq v).trans (by_contra fun n => h.pos.ne' (if_neg n))) ψ (.inr m) fun z => ne (z ▸ off.self_of_nhds)

end SamePlaces

end FontaineMazurTheory.Local.Infinity.NoPoles
