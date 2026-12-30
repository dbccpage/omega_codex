import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.ClassicalStatements
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.SeparatedEigenvalues.NullVanishingLocus
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.SeparatedEigenvalues.Semisimple
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.SeparatedEigenvalues.NumberFieldRepresentation
import Gln.Motives.AbelianVarieties.Weights.SatoTate.Main
import Gln.Motives.AbelianVarieties.Weights.Variety.Main

noncomputable section
namespace ShtukaTheory.Abelian.Reference.Separated
open Filter Topology Polynomial MeasureTheory Finset Weights.Field Weights.SatoTate
open Weights.Examples (ofMatrix ofMatrix_apply ofMatrix_eq_one isContinuous_ofMatrix)
open Weights.Statement (NumberFieldGaloisGroup Place ResidueFieldSize IsFrobeniusAt IsLikeCohomology IsSemisimplification IsSatoTateGroup χPow)
variable {ℓ : ℕ} [Fact ℓ.Prime] {d r : ℕ} {K : Type} [Field K] [NumberField K]

theorem map_int {k L : Type} [Field k] [Field L] (j : k →+* L) (P : ℤ[X]) :
    (P.map (Int.castRingHom k)).map j = P.map (Int.castRingHom L) := by
  rw [Polynomial.map_map, RingHom.ext_int (j.comp _) (Int.castRingHom L)]

theorem isRoot_int {P : ℤ[X]} {z : ℂ} : (P.map (Int.castRingHom ℂ)).IsRoot z ↔ aeval z P = 0 :=
  Eq.congr_left (eval_map_algebraMap P z)

theorem of_apart (j : ℚ_[ℓ] →+* ℂ) {F : Matrix (Fin d) (Fin d) ℚ_[ℓ]} {Q : ℤ[X]} {c : ℝ} (c0 : 0 ≤ c)
    (hQ : F.charpoly = Q.map (Int.castRingHom _)) (deg : (_root_.minpoly ℚ_[ℓ] F).natDegree ≤ r)
    (h : Apart r c (Q.map (Int.castRingHom ℂ))) : ∃ P, Separated F P c := by
  obtain ⟨y, root, far⟩ := h
  obtain ⟨P, mo, sep, hP⟩ := exists_radical (monic_of_injective (RingHom.injective_int _) (hQ ▸ F.charpoly_monic))
  have mm := (_root_.minpoly.monic F.isIntegral).map j
  have mp := mo.map (Int.castRingHom ℂ)
  have dvd : P.map (Int.castRingHom ℂ) ∣ (_root_.minpoly ℚ_[ℓ] F).map j := by
    refine (IsAlgClosed.splits _).dvd_of_roots_le_roots mp.ne_zero ((Multiset.le_iff_subset
      (nodup_roots (map_int (Rat.castHom ℂ) P ▸ sep.map))).2 fun z hz => (mem_roots mm.ne_zero).2 ?_)
    refine isRoot_of_aeval (A := F.map j) ?_ ?_
    · refine (map_aeval_eq_aeval_map (φ := j) (ψ := j.mapMatrix) (RingHom.ext fun a => ?_)
        (_root_.minpoly ℚ_[ℓ] F) F).symm.trans (by rw [_root_.minpoly.aeval, map_zero])
      simp [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def]
    · rw [Matrix.charpoly_map, hQ, map_int, isRoot_int, ← hP, ← isRoot_int]
      exact isRoot_of_mem_roots hz
  have mem {z} : z ∈ (P.map (Int.castRingHom ℂ)).roots.toFinset ↔ aeval z P = 0 := by
    rw [Multiset.mem_toFinset, mem_roots mp.ne_zero, isRoot_int]
  have sub : univ.image y ⊆ (P.map (Int.castRingHom ℂ)).roots.toFinset :=
    image_subset_iff.2 fun i _ => mem.2 ((hP _).2 (isRoot_int.1 (root i)))
  have card : #(univ.image y) = r := (card_image_of_injective _ fun i k e => by_contra fun ne =>
    (far i k ne).not_ge (by simpa [e])).trans (card_fin r)
  have h1 := card_le_card sub
  have h2 := (Multiset.toFinset_card_le _).trans (card_roots' (P.map (Int.castRingHom ℂ)))
  have h3 := natDegree_le_of_dvd dvd mm.ne_zero
  rw [← natDegree_map j] at deg
  refine ⟨P, mo, sep, Polynomial.map_injective j j.injective ?_, fun z w hz hw ne => ?_⟩
  · rw [map_int]
    exact eq_of_monic_of_dvd_of_natDegree_le mp mm dvd (by omega)
  · rw [← mem, ← eq_of_subset_of_card_le sub (by omega), mem_image] at hz hw
    obtain ⟨i, -, rfl⟩ := hz
    obtain ⟨k, -, rfl⟩ := hw
    exact (far i k (ne_of_apply_ne y ne)).le

theorem densityLE {b : Place K → ℝ} (b0 : ∀ u, 0 ≤ b u) {m ε : ℝ} {A : Set ℕ}
    (lim : Tendsto (fun x => (∑ u ∈ upTo K x, b u) / #(upTo K x)) atTop (𝓝 m)) (hε : 0 < ε)
    (lt : m < ε / Module.finrank ℚ K / 2) (S : Finset (Place K))
    (h : ∀ p ∈ A, ∃ u, ResidueFieldSize u = p ∧ (u ∉ S → 1 / 2 < b u)) : DensityLE A ε := by
  classical
  have top : Tendsto (fun x => (#(upTo K x) : ℝ)) atTop atTop := (tendsto_count (tendsto_placeNorm₂ (K := K))).congr fun x =>
    congrArg _ (Set.ncard_eq_toFinset_card _ _)
  have n0 : (0 : ℝ) < Module.finrank ℚ K := mod_cast Module.finrank_pos
  filter_upwards [((lim.const_mul 2).add (top.const_div_atTop #S)).eventually_lt_const (u := ε / Module.finrank ℚ K)
    (by linarith), top.eventually_gt_atTop 0] with x hx pos
  rw [← mul_div_assoc, ← add_div, div_lt_iff₀ pos] at hx
  have h1 : #{p ∈ Nat.primesLE x | p ∈ A} ≤ #{u ∈ upTo K x | 1 / 2 < b u} + #S := by
    refine (card_le_card_of_surjOn ResidueFieldSize fun p hp => ?_).trans (card_union_le _ _)
    obtain ⟨le, hp⟩ := mem_filter.1 hp
    obtain ⟨u, rfl, hu⟩ := h p hp
    exact ⟨u, mem_union.2 (or_iff_not_imp_right.2 fun n =>
      mem_filter.2 ⟨(mem_upTo _ _).2 (Nat.mem_primesLE.1 le).1, hu n⟩), rfl⟩
  have h2 := (card_nsmul_le_sum {u ∈ upTo K x | 1 / 2 < b u} b _ fun u hu => (mem_filter.1 hu).2.le).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ => b0 u)
  have h3 : #(upTo K x) ≤ Module.finrank ℚ K * #(Nat.primesLE x) := card_le_mul_card_image_of_maps_to (f := below)
    (fun u hu => Nat.mem_primesLE.2 ⟨(below_le u).trans ((mem_upTo _ _).1 hu), below_prime u⟩) _
    fun p _ => card_le_finrank (p := p) fun u hu => (mem_filter.1 hu).2
  rify at h1 h3
  have := mul_le_mul_of_nonneg_left h3 (div_pos hε n0).le
  rw [← mul_assoc, div_mul_cancel₀ _ n0.ne'] at this
  rw [nsmul_eq_mul] at h2
  linarith

theorem exists_law (T : Weights.Statement.SatoTateTheorem ℓ)
    {ρ : NumberFieldGaloisGroup K →* Matrix (Fin d) (Fin d) ℚ_[ℓ]} {Q S} (h : IsLikeCohomology (ofMatrix ρ) Q S 1)
    (cont : Continuous ρ) (ss : IsSemisimpleRing (Algebra.adjoin ℚ_[ℓ] (Set.range ρ))) (j : PadicAlgCl ℓ →+* ℂ)
    (irr : Irred fun σ (i : Fin d × Fin d) => j (algebraMap ℚ_[ℓ] _ (ρ σ i.1 i.2))) {e : Fin r → _} {σ₀}
    (ne : minor e (ρ σ₀) ≠ 0) : ∃ (H : Subgroup (GL (Fin d) ℂ)) (_ : MeasurableSpace H) (_ : BorelSpace H) (μ : Measure H),
    IsProbabilityMeasure μ ∧ (∀ᵐ h ∂μ, Apart r 0 h.1.1.charpoly) ∧ ∀ f : (ℕ → ℂ) → ℝ, Continuous f →
      Tendsto (fun x => (∑ u ∈ upTo K x, f (normal 1 u ((Q u).map (Int.castRingHom ℂ)))) / #(upTo K x)) atTop
        (𝓝 (∫ h, f h.1.1.charpoly.coeff ∂μ)) := by
  let ι := algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
  let τ := ofMatrix (ι.mapMatrix.toMonoidHom.comp ρ)
  have s : IsSemisimplification (ofMatrix ρ) τ := by
    refine ⟨⟨isContinuous_ofMatrix (by exact cont.matrix_map (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))),
      h.galois.unramified.mono fun u hu σ i => ofMatrix_eq_one ?_⟩, semisimple_map ss ι, fun σ => ?_⟩
    · rw [MonoidHom.comp_apply, Matrix.toLin'.injective ((hu σ i).trans Matrix.toLin'_one.symm), map_one]
    · rw [ofMatrix_apply, ofMatrix_apply, Matrix.charpoly_toLin', Matrix.charpoly_toLin']
      exact Matrix.charpoly_map (ρ σ) ι
  have law := (Weights.Variety.obeysSatoTate T (Rat.castHom _) j (Weights.Variety.isSystem h s)
    (Weights.Variety.hasWeight h) s.2.1).2
  let π := along j τ
  have hπ (σ) : π σ = ((ρ σ).map ι).map j := congrArg (Matrix.map · j) (LinearMap.toMatrix'_toLin' _)
  obtain ⟨v, hv, hS, hℓ⟩ := (h.charpoly.and (S.eventually_cofinite_notMem.and (tendsto_below.eventually_ne_atTop ℓ))).exists
  obtain ⟨F, hF⟩ := exists_isFrobeniusAt v
  have mem := mem_zariskiClosure_rescaled π (cycIn K j 1) 1 (F := F) (r := √(ResidueFieldSize v))
    (Real.lt_sqrt_of_sq_lt (by exact_mod_cast two_le_norm_place v)) (by simp [cycIn, χPow, χ_frobeniusAt hℓ hF]) fun a ha => by
      have := (mem_roots (Matrix.charpoly_monic _).ne_zero).2 ha
      rw [charpoly_along, s.2.2, hv F hF, map_int, map_int] at this
      rw [h.pure v hS a this, sqrt_pow_eq]
  have st : IsSatoTateGroup j τ = Maximal fun H : Subgroup (GL (Fin d) ℂ) =>
      IsCompact (H : Set (GL (Fin d) ℂ)) ∧ H ≤ zariskiClosureSubgroup (rescaled π (cycIn K j 1) 1) := by
    have e (σ) : (fun x : Option (Fin d × Fin d) => j (x.elim (χPow ℓ 1 σ) fun i => (τ σ).toMatrix' i.1 i.2)) =
        coords (π σ) (cycIn K j 1 σ) := by ext (_ | i) <;> rfl
    refine congrArg Maximal (funext fun H => propext (and_congr_right' ?_))
    simp only [e]
    exact ⟨fun h g hg => (mem g).2 fun P hP => h P hP g hg, fun h P hP g hg => (mem g).1 (h hg) P hP⟩
  obtain ⟨⟨H, hH⟩, dense⟩ := maximal_compact (reducible_rescaled π (cycIn K j 1) 1 (complement_along j s.2.1)) isAlgebraic_zariskiClosure
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.1.1
  let _ := borel H
  have : BorelSpace H := ⟨rfl⟩
  let μ : Measure H := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  refine ⟨H, borel H, ‹_›, μ, this, ae_apart e μ (π := π) (σ := σ₀) ?_ (fun g hg => (mem g).1 (hH.1.2 hg))
    (le_zariskiClosure.trans (dense H hH)) ?_, fun f hf => Filter.tendsto_ofReal_iff.1 ?_⟩
  · simp only [hπ]; exact irr
  · rwa [hπ, ← map_minor, ← map_minor, _root_.map_ne_zero, _root_.map_ne_zero]
  have := law H (st ▸ hH) μ (fun x => f x) (by fun_prop)
  rw [integral_complex_ofReal] at this
  refine this.congr fun x => ?_
  rw [finsum_upTo, Nat.subtype_card (upTo K x) (mem_upTo x)]
  push_cast
  simp only [map_int, normal, Nat.cast_one]

theorem of_satoTate (T : Weights.Statement.SatoTateTheorem ℓ) : SeparatedTheorem ℓ := by
  intro V conn ε hε
  obtain ⟨K, _, _, φ, Q, S, surj, cont, h, frob⟩ := exists_system V
  obtain ⟨j⟩ := Weights.Examples.exists_j ℓ
  let ι := j.comp (algebraMap ℚ_[ℓ] _)
  let deg (σ) := (_root_.minpoly ℚ_[ℓ] (V.ρ (φ σ))).natDegree
  obtain ⟨_, ⟨σ₀, rfl⟩, max⟩ := BddAbove.exists_isGreatest_of_nonempty (S := Set.range deg)
    ⟨V.d, Set.forall_mem_range.2 fun σ => (natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly _)
      (Matrix.charpoly_monic _).ne_zero).trans (by simp)⟩ (Set.range_nonempty _)
  obtain ⟨e, ne⟩ := exists_minor (V.ρ (φ σ₀))
  have irr := irred_of_connected ι (continuous_pi fun i : Fin V.d × Fin V.d => V.continuous.matrix_elem i.1 i.2) conn
  obtain ⟨H, _, _, μ, _, ae, law⟩ := exists_law T h (V.continuous.comp cont)
    (by rw [MonoidHom.coe_comp, surj.range_comp]; exact V.semisimple) j
    (fun P Q => by have := irr P Q; simp only [surj.forall] at this; exact this) (σ₀ := σ₀) ne
  have n0 : (0 : ℝ) < Module.finrank ℚ K := mod_cast Module.finrank_pos
  obtain ⟨f, cf, f0, small, c, c0, hc⟩ := exists_cutoff μ (q := fun h => h.1.1.charpoly)
    (continuous_coeff.comp (Units.continuous_val.comp continuous_subtype_val)) ae V.d (half_pos (div_pos hε n0))
  refine ⟨c, c0, densityLE (fun _ => f0 _) (law f cf) hε small
    (eventually_cofinite.1 (h.charpoly.and S.eventually_cofinite_notMem)).toFinset ?_⟩
  rintro _ ⟨v, σ, rfl, hσ, bad⟩
  obtain ⟨σ, rfl⟩ := surj σ
  obtain ⟨u, nm, hu⟩ := frob v σ hσ
  refine ⟨u, nm, fun good => not_le.1 fun le => ?_⟩
  rw [Set.Finite.mem_toFinset] at good
  obtain ⟨cp, hS⟩ := not_not.1 good
  replace cp : (V.ρ (φ σ)).charpoly = _ := (Matrix.charpoly_toLin' _).symm.trans (cp σ hu)
  have eq : (Q u).map (Int.castRingHom ℂ) = (V.ρ (φ σ)).charpoly.map ι := by rw [cp, map_int]
  have mo : ((Q u).map (Int.castRingHom ℂ)).Monic := eq ▸ (Matrix.charpoly_monic _).map ι
  have pos : 0 < √v.p := Real.sqrt_pos.2 (mod_cast hσ.1.pos)
  rw [normal, neg_div, Real.rpow_neg (Nat.cast_nonneg _), sqrt_pow_eq, pow_one, nm] at le
  have root {z} (hz : (((Q u).map (Int.castRingHom ℂ)).scaleRoots ((√v.p)⁻¹ : ℝ)).IsRoot z) :
      ((Q u).map (Int.castRingHom ℂ)).IsRoot (√v.p * z) := by
    have s0 := Complex.ofReal_ne_zero.2 pos.ne'
    rw [IsRoot, ← inv_mul_cancel_left₀ s0 z, Complex.ofReal_inv, scaleRoots_eval_mul] at hz
    exact (mul_eq_zero.1 hz).resolve_left (pow_ne_zero _ (inv_ne_zero s0))
  obtain ⟨y, h1, h2⟩ := hc _ ((monic_scaleRoots_iff _).2 mo) (by simp [eq]) (fun z hz => by
    have := h.pure u hS _ ((mem_roots mo.ne_zero).2 (root hz))
    rw [sqrt_pow_eq, pow_one, nm, norm_mul, Complex.norm_of_nonneg pos.le, mul_eq_left₀ pos.ne'] at this
    exact this.le) le
  refine (of_apart ι (mul_pos c0 pos).le cp (max ⟨σ, rfl⟩) ⟨_, fun i => root (h1 i), fun i k ne => ?_⟩).elim bad
  rw [← mul_sub, norm_mul, Complex.norm_of_nonneg pos.le, mul_comm]
  exact mul_lt_mul_of_pos_left (h2 i k ne) pos

end ShtukaTheory.Abelian.Reference.Separated
