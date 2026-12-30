import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.TriangularModMaximalIdeal
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.GeneralLinearDatum
section

open NumberField IsDedekindDomain WeilDeligneTheory.F PhiModuleTheory.PadicCompletionRank PhiModuleTheory.LocalDegreeSum
open scoped Classical

noncomputable section
namespace NearbyCycles
namespace CompletionFinrank
variable {l : ℕ} [Fact l.Prime] {L : Type} [Field L] [NumberField L]

theorem cont_of_bdd {w : HeightOneSpectrum (𝓞 L)} (f : ℚ_[l] →+* FinitePlaceCompletion w)
    (hb : ∀ x : ℚ_[l], ‖x‖ ≤ 1 → Valued.v (f x) ≤ 1) (hl : Valued.v (f l) < 1) : Continuous f := by
  refine continuous_of_continuousAt_zero f ?_
  rw [ContinuousAt, map_zero]
  intro s hs
  rw [Valued.mem_nhds_zero] at hs
  obtain ⟨γ, hγ⟩ := hs
  have : MulArchimedean (MonoidWithZeroHom.ValueGroup₀
      (MonoidWithZeroHom.ofClass (Valued.v : Valuation (FinitePlaceCompletion w) (WithZero (Multiplicative ℤ))))) :=
    MulArchimedean.comap MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  have hl' : (Valued.v : Valuation (FinitePlaceCompletion w) (WithZero (Multiplicative ℤ))).restrict (f l) < 1 :=
    (Valuation.restrict_lt_one_iff _).2 hl
  obtain ⟨n, hn⟩ := exists_pow_lt₀ hl' γ
  rw [Filter.mem_map]
  have hpos : (0 : ℝ) < ‖((l : ℚ_[l]) ^ n)‖ := norm_pos_iff.2 (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero))
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℚ_[l]) hpos] with x hx
  apply hγ
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hne : ((l : ℚ_[l]) ^ n) ≠ 0 := norm_pos_iff.1 hpos
  have hx' : x = (l : ℚ_[l]) ^ n * (x / (l : ℚ_[l]) ^ n) := by field_simp
  have hy : ‖x / (l : ℚ_[l]) ^ n‖ ≤ 1 := by
    rw [norm_div, div_le_one hpos]; exact hx
  show (Valued.v : Valuation (FinitePlaceCompletion w) (WithZero (Multiplicative ℤ))).restrict (f x) < γ
  rw [hx', map_mul, map_mul, map_pow, map_pow]
  calc _ ≤ (Valued.v : Valuation (FinitePlaceCompletion w) (WithZero (Multiplicative ℤ))).restrict (f l) ^ n * 1 :=
        mul_le_mul_right ((Valuation.restrict_le_one_iff _).2 (hb _ hy)) _
    _ = _ := mul_one _
    _ < γ := hn

theorem finrank_eq {K : Type} [Field K] [Algebra ℚ_[l] K] {w : HeightOneSpectrum (𝓞 L)} (hw : (l : 𝓞 L) ∈ w.asIdeal)
    (κ : K ≃+* FinitePlaceCompletion w) (O : ValuationSubring K) (hint : ∀ x, x ∈ O ↔ Valued.v (κ x) ≤ 1) {d : ℕ}
    (bs : Module.Basis (Fin d) ℚ_[l] K) (hbs : ∀ x, x ∈ O ↔ ∀ i, ‖bs.repr x i‖ ≤ 1) :
    Module.finrank ℚ_[l] K = (letI := completionPadicAlgebra hw; Module.finrank ℚ_[l] (FinitePlaceCompletion w)) := by
  let f : ℚ_[l] →+* FinitePlaceCompletion w := κ.toRingHom.comp (algebraMap ℚ_[l] K)
  have h1 : (1 : K) ∈ O := O.one_mem
  have hb : ∀ x : ℚ_[l], ‖x‖ ≤ 1 → Valued.v (f x) ≤ 1 := fun x hx => by
    refine (hint _).1 ((hbs _).2 fun i => ?_)
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) ((hbs 1).1 h1 i)
  have hl : Valued.v (f l) < 1 := by
    have := phi_l hw
    rw [map_natCast] at this
    rwa [map_natCast]
  have hf : f = padicToCompletion₂ hw := phi_uniq hw f (cont_of_bdd f hb hl)
  let _ := completionPadicAlgebra hw
  let e : K ≃ₐ[ℚ_[l]] FinitePlaceCompletion w := AlgEquiv.ofRingEquiv (f := κ) fun x => by
    show f x = padicToCompletion₂ hw x
    rw [hf]
  exact e.toLinearEquiv.finrank_eq

end CompletionFinrank
end NearbyCycles
end
end
section

open NumberField IsDedekindDomain WeilDeligneTheory.F PhiModuleTheory.PadicCompletionRank PhiModuleTheory.LocalDegreeSum
open scoped Classical

noncomputable section
namespace NearbyCycles
namespace LocalDegreeSum₂
variable {l : ℕ} [Fact l.Prime] {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {O E : Type} [CommRing O] [Field E]
  [Algebra O E] [Algebra ℚ_[l] E] {LA : Classicality.LocalDataAtPrime l O E} {pa : LA.V → AdelicSymplecticBasics.Pl L}
  {κa : ∀ v, LA.K v ≃+* AdelicSymplecticBasics.Fv L (pa v)}

theorem mem_of (h : Classicality.IsLocA LA pa κa) (v : LA.V) : (l : 𝓞 L) ∈ (pa v).asIdeal :=
  (h.mem (pa v)).2 ⟨v, rfl⟩

theorem d_eq (h : Classicality.IsLocA LA pa κa) (v : LA.V) :
    LA.d v = (letI := completionPadicAlgebra (mem_of h v); Module.finrank ℚ_[l] (FinitePlaceCompletion (pa v))) := by
  rw [← CompletionFinrank.finrank_eq (mem_of h v) (κa v) (LA.Ov v) (h.int v) (LA.bs v) (LA.int v),
    Module.finrank_eq_card_basis (LA.bs v), Fintype.card_fin]

theorem sum_d (h : Classicality.IsLocA LA pa κa) : ∑ v, LA.d v = Module.finrank ℚ L := by
  rw [← sum_rank (l := l) (L := L)]
  let e : LA.V ≃ PlacesOverHom (algebraMap ℚ L) (ratPlaceAt l) := Equiv.ofBijective (fun v => ⟨pa v, mem_T.2 (mem_of h v)⟩)
    ⟨fun a b hab => h.inj (congrArg Subtype.val hab), fun u => by
      obtain ⟨v, hv⟩ := (h.mem u.1).1 (mem_T.1 u.2)
      exact ⟨v, Subtype.ext hv.symm⟩⟩
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun v _ => d_eq h v

end LocalDegreeSum₂
end NearbyCycles
end
end
