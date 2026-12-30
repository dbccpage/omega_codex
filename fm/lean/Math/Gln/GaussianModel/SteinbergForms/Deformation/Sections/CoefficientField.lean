import Gln.GaussianModel.SteinbergForms.Deformation.Sections.EtaleCoordinates
import Gln.GaussianModel.SteinbergForms.Deformation.Sections.LiftCompleteSubring
import Gln.GaussianModel.SteinbergForms.Deformation.Sections.MixedVariety
import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.SectionHypotheses
import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.RationalCoefficients
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.Integers

noncomputable section
namespace SteinbergForms.Deform.Sections
open Abelian SteinbergRankThree.Half Submodule MvPowerSeries IsLocalRing Function
open Filter hiding Germ

variable [Datum] {ι α : Type} {𝕜 𝕜₀ : Coef} {c : Col}

def Whole : Subring Cl := (NormedField.valuation (K := Cl)).integer

instance : IsLocalRing Whole := inferInstanceAs (IsLocalRing (NormedField.valuation (K := Cl)).integer)

instance : Algebra 𝕜.int Whole := (Subring.inclusion (S := 𝕜.int) (T := Whole) fun _ h => h.2).toAlgebra

def _root_.SteinbergForms.Deform.Setup.toInt (S : Setup c) : S.P.ring →+* Whole := S.toCl.codRestrict _ S.P.v_le

def _root_.SteinbergForms.Deform.Setup.ϖ (S : Setup c) : S.P.ring := IsPrincipal.generator (maximalIdeal S.P.ring)

variable (S : Setup c)

theorem span_ϖ : maximalIdeal S.P.ring = .span {S.ϖ} := (Ideal.span_singleton_generator _).symm

theorem res_ϖ : S.P.res S.ϖ = 0 := (residue_eq_zero_iff _).2 (IsPrincipal.generator_mem _)

theorem toInt_ϖ_ne : S.toInt S.ϖ ≠ 0 := fun e => IsDiscreteValuationRing.not_a_field S.P.ring <| by
  rw [span_ϖ, Ideal.span_singleton_eq_bot]; exact Subtype.ext ((map_eq_zero S.e).1 congr($(e).1))

theorem not_isUnit_iff {x : 𝕜.int} : ¬IsUnit x ↔ ‖x.1‖₊ < 1 := by simp [isUnit_iff_dvd_one, Coef.dvd_iff]

theorem eventually_range (x : Whole) : ∀ᶠ 𝕜 : Coef in atTop, ∃ y : 𝕜.int, algebraMap _ Whole y = x :=
  (Coef.eventually_mem x.1).mono fun _ m => ⟨⟨x, m, x.2⟩, rfl⟩

variable (𝕜) in
theorem exists_uniformiser : ∃ ϖ : 𝕜.int, Uniformiser ϖ := by
  obtain ⟨ϖ, e⟩ := IsPrincipal.principal (maximalIdeal 𝕜.int)
  refine ⟨ϖ, ?_, e, fun x => ?_⟩
  · rintro rfl
    simpa [NeZero.ne] using e.le ((not_isUnit_iff (x := ℓ)).2 (by simpa using inv_lt_one_of_one_lt₀ one_lt_ell))
  have := FiniteDimensional.complete ℚ_[ℓ] 𝕜.field
  let i : 𝕜.int →+* 𝕜.field := 𝕜.int.subtype.codRestrict _ (·.2.1)
  have l (z) : ‖i z‖ ≤ 1 := z.2.2
  have s (n) : Summable fun k => i ϖ ^ k * i (x (n + k)) :=
    .of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg (i ϖ)) (not_isUnit_iff.1 (e.ge (mem_span_singleton_self ϖ))))
      fun k => by grw [norm_mul, norm_pow, l (x _), mul_one]
  refine ⟨fun n => ⟨(∑' k, i ϖ ^ k * i (x (n + k)) : 𝕜.field), Subtype.prop _,
    IsUltrametricDist.nnnorm_tsum_le_of_forall_le (M := 𝕜.field) fun k => l (ϖ ^ k * x (n + k))⟩, fun n => Subtype.ext ?_⟩
  have : ∑' k, i ϖ ^ k * i (x (n + k)) = i (x n) + i ϖ * ∑' k, i ϖ ^ k * i (x (n + 1 + k)) := by
    rw [(s n).tsum_eq_zero_add, ← tsum_mul_left]; simp [_root_.pow_succ', mul_assoc, add_assoc, add_comm 1]
  exact congrArg (algebraMap 𝕜.field Cl) this

variable [Finite α]

include S in
omit [Finite α] in
theorem eventually_descends : ∀ᶠ 𝕜 : Coef in atTop, Descends α 𝕜.int Whole := by
  choose x e using fun i : Fin (Nat.card α + 1) => residue_surjective (R := S.P.ring) (Infinite.natEmbedding _ i)
  filter_upwards [eventually_all.2 fun i => eventually_range (S.toInt (x i))] with 𝕜 h
  choose y h using h
  constructor
  · have := FiniteDimensional.proper ℚ_[ℓ] 𝕜.field
    obtain ⟨ρ, o, l⟩ := SteinbergForms.Local.LocalThetaSections.exists_retraction (K := 𝕜.field) (L := Cl) fun _ => rfl
    exact ⟨{ toFun z := ⟨ρ z, (ρ z).2, (l z).trans z.2⟩, map_add' _ _ := by ext; simp
             map_smul' a z := Subtype.ext congr($(ρ.map_smul ⟨a, a.2.1⟩ z.1).1) }, Subtype.ext congr($(o).1)⟩
  refine lt_of_lt_of_le (by simpa using ENat.natCast_lt_succ) (ENat.card_le_card_of_injective (f := residue _ ∘ y) fun i j q => ?_)
  refine Fin.ext ((Infinite.natEmbedding S.P.Res).injective (e i ▸ e j ▸ S.P.res_eq_res.2 ?_))
  change ‖(S.toInt (x i - x j)).1‖₊ < 1
  rw [map_sub, ← h, ← h, ← map_sub]
  exact (not_isUnit_iff (x := y i - y j)).1 ((residue_eq_zero_iff _).1 (by rw [map_sub]; exact sub_eq_zero.2 q))

theorem eventually_up {f : α → MvPowerSeries ι S.P.ring} (h : ∀ a, OverNumberField ((f a).map S.P.ring.subtype)) :
    ∀ᶠ 𝕜 : Coef in atTop, ∃ g, up (O := 𝕜.int) Whole g = mapJets S.toInt f := by
  choose s h using h
  filter_upwards [eventually_all.2 fun a => (s a).eventually_all.2 fun x _ => Coef.eventually_mem (S.e x)] with 𝕜 m
  exact ⟨fun a d => ⟨_, (Subfield.closure_le (t := 𝕜.field.toSubfield.comap S.e)).2 (m a) (h a d), S.P.v_le (coeff d (f a))⟩, rfl⟩

variable (L : Lat) (s : α → tame L.Λ ℓ) {H : Matrix Ix Ix ℂ}

abbrev _root_.SteinbergForms.Deform.Setup.scheme : Scheme (point {c}) L.Λ ℓ Whole := (S.model L).map S.toInt

variable {S L s} in
theorem eventually_sec (h : (point {c}).Ample L.Λ H) {f} (m : f ∈ sec (S.scheme L) s H) : ∀ᶠ 𝕜 : Coef in atTop, ∃ g, up (O := 𝕜.int) Whole g = f := by
  obtain ⟨F, n, rfl⟩ := m
  induction n using span_induction with
  | mem _ m => obtain ⟨F, n, rfl⟩ := m; exact eventually_up S (f := F ∘ s) fun a => (S.model L).overNumberField h n _
  | zero => exact .of_forall fun _ => ⟨0, by simp⟩
  | add _ _ _ _ a b => filter_upwards [a, b] with _ ⟨f, a⟩ ⟨g, b⟩ using ⟨f + g, by rw [map_add, a, b]; rfl⟩
  | smul r _ _ a => filter_upwards [a, eventually_range r] with _ ⟨f, a⟩ ⟨t, b⟩ using ⟨t • f, by rw [map_smul, a, ← b]; rfl⟩

variable {S L s} in
theorem eventually_reg {f} (m : f ∈ reg (S.scheme L) s) : ∀ᶠ 𝕜 : Coef in atTop, ∃ g, up (O := 𝕜.int) Whole g = f := by
  obtain ⟨H, h, θ, m, u, n⟩ := m
  filter_upwards [eventually_sec h m, eventually_sec h n, eventually_descends (α := α) S]
  rintro 𝕜 ⟨θ, rfl⟩ ⟨g, e⟩ d
  obtain ⟨v, i⟩ := (Pi.isUnit_iff (x := θ) |>.2 fun a => isUnit_iff_constantCoeff.2
    (isUnit_of_dvd_one (d.dvd (isUnit_iff_constantCoeff.1 (u.apply a)).dvd))).exists_left_inv
  exact ⟨v * g, by rw [map_mul, e, ← mul_assoc, ← map_mul, i, map_one, one_mul]⟩

theorem eventually_defined (h : (point {c}).Ample L.Λ H) : ∀ᶠ 𝕜 : Coef in atTop, Defined 𝕜.int (sec (S.scheme L) s H) := by
  obtain ⟨t, e⟩ : (sec (S.scheme L) s H).FG := (fg_Θ _ h).map _
  refine (t.eventually_all.2 fun f m => eventually_sec h (e.le (subset_span m))).mono fun 𝕜 l =>
    ⟨_, mapSys_down_le.antisymm (e.ge.trans (span_le.2 fun f m => ?_))⟩
  obtain ⟨g, rfl⟩ := l f m
  exact mem_mapSys _ (mem_down.2 (e.le (subset_span m)))

theorem eventually_good (ρ : Ray (point {c}) L.Λ) :
    ∀ᶠ 𝕜 : Coef in atTop, ∀ π : 𝕜.int, algebraMap _ Whole π = S.toInt S.ϖ → Good π (S.scheme L) s ρ := by
  classical
  obtain ⟨H, h, g⟩ := ρ.exists_generators (S.scheme L)
  obtain ⟨y, m, r⟩ := exists_unramified (S.model L).toScheme (span_ϖ S) S.toInt s
  have k (a) {f} (n : f ∈ (S.scheme L).Θ H) (t : Whole) : ∃ v, constantCoeff (v a) = t ∧ v * restrict s f ∈ reg (S.scheme L) s := by
    obtain ⟨θ, m, u⟩ := exists_unit (S.scheme L) s h
    obtain ⟨v, e⟩ := u.exists_right_inv
    exact ⟨(t * constantCoeff (θ a)) • v, by simpa [mul_assoc] using congr(t * constantCoeff ($e a)),
      smul_mul_assoc (t * constantCoeff (θ a)) v _ ▸ Subalgebra.smul_mem _ (ratio_le_reg h m e (mem_span_singleton_mul.2 ⟨_, ⟨f, n, rfl⟩, rfl⟩)) _⟩
  have sep (a b) (n : s a ≠ s b) : ∃ x ∈ reg (S.scheme L) s, constantCoeff (x a) = 1 ∧ constantCoeff (x b) = 0 := by
    obtain ⟨f, m, z, u⟩ := (S.scheme L).separates h _ _ n.symm
    obtain ⟨t, e⟩ := (u.map constantCoeff).exists_left_inv
    obtain ⟨v, rfl, m⟩ := k a m t
    exact ⟨_, m, by simpa, by simp [z]⟩
  have co (a i) : ∃ x ∈ reg (S.scheme L) s, constantCoeff (x a) = 0 ∧ ∀ j, coeff (.single j 1) (x a) = if i = j then 1 else 0 := by
    obtain ⟨f, m, z, u⟩ := (S.scheme L).exists_coords h (s a) i
    obtain ⟨v, e, m⟩ := k a m 1
    exact ⟨_, m, by simp [z], fun j => by
      refine .trans ?_ ((u j).trans (by congr))
      rw [← sub_eq_zero, ← map_sub]
      convert (mem_deep_two.1 (mul_mem_deep (f := v a - 1) (mem_deep_one.2 (by simp [e])) (mem_deep_one.2 z))).2 j using 2; simp; ring⟩
  choose! x xm xa xb using sep
  choose z zm za zb using co
  filter_upwards [eventually_descends (α := α) S, eventually_defined S L s h, eventually_all.2 fun i => eventually_defined S L s (ρ.ample_gen i),
    eventually_all.2 fun i => eventually_reg (m i), eventually_all.2 fun a => eventually_all.2 fun i => eventually_reg (zm a i),
    eventually_all.2 fun a => eventually_all.2 fun b => eventually_imp_distrib_left.2 fun n => eventually_reg (xm a b n)] with 𝕜 d d₀ d₁ dy dz dx π e
  refine ⟨d, g.mono fun t g => (g (fun K _ => Defined 𝕜.int (sec (S.scheme L) s K)) d₀ fun _ _ i _ e u => by
      rw [sec, e, Submodule.map_mul]; exact u.mul (d₁ i)).choose_spec.2,
    ⟨?_, fun a b n => ?_, fun a i => ?_⟩, ?_⟩
  · rintro f ⟨_, _, _, ⟨θ, _, rfl⟩, u, G, _, e⟩ a b q
    have : up Whole f a = up Whole f b := (u.apply a).mul_left_cancel (congr($e a).symm.trans (by simpa [q] using congr($e b)))
    ext1 i; exact d.injective congr(coeff i $this)
  · obtain ⟨f, e⟩ := dx a b n
    exact ⟨f, show up Whole f ∈ reg _ s from e ▸ xm a b n, d.injective (congr(constantCoeff ($e a)).trans (xa a b n)),
      d.injective (congr(constantCoeff ($e b)).trans (xb a b n))⟩
  · obtain ⟨f, e⟩ := dz a i
    exact ⟨f, show up Whole f ∈ reg _ s from e ▸ zm a i, d.injective (congr(constantCoeff ($e a)).trans (za a i)),
      fun j => d.injective (congr(coeff (.single j 1) ($e a)).trans (by simp [zb]))⟩
  choose w q using dy
  exact ⟨w, by simpa only [q], by simpa only [q, e]⟩

omit [Finite α]

def jets (𝕜 : Coef) (U : Submodule Whole (α → MvPowerSeries ι Whole)) : Set (α → MvPowerSeries ι Cl) := up (O := 𝕜.int) Cl '' down 𝕜.int U

theorem span_jets {U : Submodule Whole (α → MvPowerSeries ι Whole)} (l : 𝕜₀ ≤ 𝕜) (h : Defined 𝕜₀.int U) (d : Descends α 𝕜.int Whole) :
    span 𝕜.int (jets 𝕜₀ U) = (down 𝕜.int U).map (up Cl).toLinearMap := by
  let i : 𝕜₀.int →+* 𝕜.int := Subring.inclusion fun _ m => ⟨l m.1, m.2⟩
  have : mapSys (algebraMap 𝕜.int Whole) (span _ (mapJets i '' down 𝕜₀.int U)) = U := by rw [mapSys_span, Set.image_image]; exact h.eq
  conv_rhs => rw [← this, d.down_mapSys, map_span, Set.image_image]
  rfl

theorem mem_integralSeries_iff_map {f} : f ∈ integralSeries₃ ι 𝕜 ↔ ∃ g, MvPowerSeries.map (algebraMap 𝕜.int Cl) g = f :=
  ⟨fun h => ⟨fun d => ⟨_, h d⟩, rfl⟩, by rintro ⟨g, rfl⟩ d; exact (coeff d g).2⟩

theorem Near.copies [Fintype ι] {ψ : α → Germ ι ι 𝕜.int} {r c m U U' D Θ Θ'} (h : Near ψ r c m U U') (d : (ℓ : 𝕜.int) ^ D ∣ c)
    (u : span 𝕜.int Θ = U.map (up Cl).toLinearMap) (u' : span 𝕜.int Θ' = U'.map (up Cl).toLinearMap) :
    Copies 𝕜 (fun a => (ψ a).map (algebraMap _ Cl)) r D m Θ Θ' := by
  classical
  obtain ⟨e, s, b, l, h⟩ := h
  have k (a c) : ∑ j, up Cl (e j) a * ((ψ a).map (algebraMap _ Cl)).pull ((c j).map (algebraMap _ Cl)) = (combine (ψ a) (e · a) c).map (algebraMap _ Cl) := by
    simp [Germ.map_pull, up_apply]
  refine ⟨fun j => up Cl (e j), s.image (up Cl), fun a => ⟨fun _ => mem_integralSeries_iff_map.2 ⟨_, rfl⟩, fun _ => mem_integralSeries_iff_map.2 ⟨_, rfl⟩, fun f m => ?_, fun c m z => ?_⟩,
    Finset.forall_mem_image.2 fun _ _ _ => mem_integralSeries_iff_map.2 ⟨_, rfl⟩, by grw [Finset.card_image_le, l], fun Z x y => ?_⟩
  · obtain ⟨g, rfl⟩ := mem_integralSeries_iff_map.1 m
    obtain ⟨c, rfl⟩ := (b a).2 g
    exact ⟨_, fun _ => mem_integralSeries_iff_map.2 ⟨_, rfl⟩, k a c⟩
  · choose g q using fun j => mem_integralSeries_iff_map.1 (m j)
    obtain rfl := funext q
    obtain rfl : g = 0 := (map_eq_zero_iff _ (b a).1).1 (MvPowerSeries.ext fun d => Subtype.ext congr(coeff d $((k a g).symm.trans z)))
    rfl
  have := congrArg (·.map (up Cl).toLinearMap ⊔ Z) <| h (Z.comap (up Cl).toLinearMap) (span_le.2 fun f m => x _ (Finset.mem_image_of_mem _ m))
    ((multiples_le d).trans (by rintro _ ⟨f, rfl⟩; exact y (up Cl f) fun _ => mem_integralSeries_iff_map.2 ⟨_, rfl⟩))
  simp only [Submodule.map_sup, sup_assoc, sup_of_le_right (Submodule.map_comap_le _ Z)] at this
  rw [u', ← this, span_iUnion, span_range_eq_iSup, iSup_mul, Submodule.map_iSup]
  congr 2; ext1 j
  refine (span_image (.mulLeft 𝕜.int (up Cl (e j)) ∘ₗ ((pullAt fun a => (ψ a).map (algebraMap _ Cl)).restrictScalars 𝕜.int).toLinearMap)).trans ?_
  rw [u]; ext; simp [mem_span_singleton_mul, up_pullAt]

end SteinbergForms.Deform.Sections
