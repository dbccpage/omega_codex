import Gln.Motives.AbelianVarieties.Shtukas.Galois.SmallPrimesSpan
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Prime
import Gln.Motives.AbelianVarieties.Weights.Representation.Eigenvalues

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Abelian.TateModuleRepresentations
open Filter NumberField Polynomial Weights.Field Weights.Rep
open Weights.Statement hiding AbsoluteGaloisGroupOfRationals

variable (K : Type) [Field K] [NumberField K]

def cofiniteFrobeniusFilter₂ : Filter (NumberFieldGaloisGroup K) := cofinite.bind fun v : Place K => 𝓟 {σ | IsFrobeniusAt v σ}

variable {K}

theorem eventually_frobs {P : NumberFieldGaloisGroup K → Prop} :
    (∀ᶠ σ in cofiniteFrobeniusFilter₂ K, P σ) ↔ ∀ᶠ v in cofinite, ∀ σ, IsFrobeniusAt v σ → P σ := Iff.rfl

theorem eq_of_cofiniteFrobeniusFilter₂ [Chebotarev] {T : Type} [TopologicalSpace T] [T2Space T] {f g : NumberFieldGaloisGroup K → T} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ᶠ σ in cofiniteFrobeniusFilter₂ K, f σ = g σ) : f = g := by
  funext γ
  by_contra ne
  obtain ⟨S, hS⟩ := Galois.exists_finset_of_cofinite (eventually_frobs.1 h)
  have o := ((isOpenEmbedding_toQ K).isOpenMap _ (isOpen_ne_fun hf hg)).preimage (continuous_const_mul (toQ K γ))
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff ℚ _ _).1 (o.mem_nhds ⟨γ, ne, (mul_one _).symm⟩)
  obtain ⟨S', u⟩ := Galois.exists_unram E.fixingSubgroup_isOpen
  obtain ⟨C, -, hC⟩ := Galois.exists_frob_coset
  obtain ⟨σ, ⟨v, hv, F⟩, m⟩ := hC _ (S ∪ S') _ E.fixingSubgroup_isOpen (u.mono Finset.subset_union_right le_rfl) le_rfl (toQ K γ)
  obtain ⟨s, ne, e⟩ := hE m
  obtain rfl : toQ K s = σ := e.trans (mul_inv_cancel_left _ _)
  obtain ⟨w, hw, F'⟩ := Galois.place_of_isFrob F
  refine ne (hS w (fun h => (Galois.mem_window.1 hv).2.1 (Finset.mem_union_left _ ?_)) s F')
  rwa [← below_eq_of_placeNorm_eq F.1 hw]

theorem exists_pow {p f : ℕ} {v} (hv : IsPrimeOver p v) {σ : NumberFieldGaloisGroup K} (h : IsFrob v (p ^ f) (toQ K σ)) :
    ∃ (u : Place K) (F i : NumberFieldGaloisGroup K) (k : ℕ), below u = p ∧ ResidueFieldSize u ^ k = p ^ f ∧ IsFrobeniusAt u F ∧ IsInertiaAt u i ∧
      σ = i * F ^ k := by
  obtain ⟨w, rfl, rfl⟩ := hv.exists_algebraicPrime
  have hp := hv.prime
  obtain ⟨P, _, hP, hσ⟩ := down_aux (n := w.p ^ f) (F := toQ K σ) (g := 1) (σ := σ) hp (AlgebraicPrime.p_mem_ideal hp)
    (fun x => h x (AlgebraicPrime.abs_le_one hp x.2)) (by simp)
  have hb := below_placeOf (intEmbed K 1) (w.ideal hp) hp (AlgebraicPrime.p_mem_ideal hp)
  generalize placeOf (intEmbed K 1) (w.ideal hp) hp (AlgebraicPrime.p_mem_ideal hp) = u at hP hb
  obtain ⟨F, hF⟩ := exists_frobenius_of_liesOver u P
  obtain ⟨k, hk⟩ : resDegree u ∣ f := by
    let _ := Ideal.Quotient.field u.asIdeal
    let _ := Fintype.ofFinite (𝓞 K ⧸ u.asIdeal)
    have fix (x : 𝓞 K ⧸ u.asIdeal) : x ^ w.p ^ f = x := by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [eq_comm, ← map_pow, Ideal.Quotient.eq, Ideal.mem_of_liesOver P]
      simpa only [smul_algebraMap_integers, map_sub, map_pow] using hσ (algebraMap _ _ x)
    have := (FiniteField.forall_pow_eq_one_iff (𝓞 K ⧸ u.asIdeal) (w.p ^ f - 1)).1 fun x =>
      mul_right_cancel (b := x) (by rw [pow_sub_one_mul (pow_ne_zero _ hp.ne_zero), one_mul]; exact Units.ext (fix x))
    rw [← Nat.card_eq_fintype_card, ← norm_eq_card_residueField, placeNorm_eq_below_pow, hb, ← Nat.gcd_eq_left_iff_dvd,
      Nat.pow_sub_one_gcd_pow_sub_one] at this
    exact Nat.gcd_eq_left_iff_dvd.1 (Nat.pow_right_injective hp.two_le
      (Nat.sub_one_cancel (pow_pos hp.pos _) (pow_pos hp.pos _) this))
  have N : ResidueFieldSize u ^ k = w.p ^ f := by rw [placeNorm_eq_below_pow, hb, hk, pow_mul]
  have pow (j : ℕ) (x) : Ideal.Quotient.mk P (F ^ j • x) = Ideal.Quotient.mk P x ^ ResidueFieldSize u ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_smul, Ideal.Quotient.eq.2 (hF _), map_pow, ih, ← pow_mul, pow_succ]
  refine ⟨u, F, σ * (F ^ k)⁻¹, k, hb, N, ⟨P, ‹_›, hP, hF⟩, ⟨P, ‹_›, hP, fun x => ?_⟩, by simp⟩
  rw [← Ideal.Quotient.eq, mul_smul, Ideal.Quotient.eq.2 (hσ _), map_pow, ← N, ← pow, smul_inv_smul]

variable {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

def PureAt (f : Module.End k V) (r : ℝ) : Prop :=
  ∃ P : ℤ[X], f.charpoly = P.map (Int.castRingHom k) ∧ ∀ z : ℂ, aeval z P = 0 → ‖z‖ = r

theorem PureAt.pow {f : Module.End k V} {r : ℝ} (h : PureAt f r) (j : ℕ) : PureAt (f ^ j) (r ^ j) := by
  obtain ⟨P, e, h⟩ := h
  have mon : P.Monic := monic_of_injective (Int.castRingHom k).injective_int (e ▸ f.charpoly_monic)
  obtain ⟨n, A, hA⟩ : ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), A.charpoly = P :=
    ⟨_, _, (charpoly_leftMulMatrix (AdjoinRoot.powerBasis' mon)).trans <| by
      have i := AdjoinRoot.isIntegral_root' mon
      refine eq_of_monic_of_dvd_of_natDegree_le mon (minpoly.monic i) ?_ (AdjoinRoot.powerBasis' mon).natDegree_minpoly.le
      rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
      exact minpoly.aeval _ _⟩
  have cast (L : Type) [Field L] (j : ℕ) :
      (Matrix.toLin' (A.map (Int.castRingHom L)) ^ j).charpoly = (A ^ j).charpoly.map (Int.castRingHom L) := by
    rw [← Matrix.toLin'_pow, Matrix.charpoly_toLin', ← Matrix.map_pow, Matrix.charpoly_map]
  have roots (L : Type) [Field L] [IsAlgClosed L] :
      ((A ^ j).charpoly.map (Int.castRingHom L)).roots = (P.map (Int.castRingHom L)).roots.map (· ^ j) := by
    have := cast L 1
    rw [pow_one, pow_one, hA] at this
    rw [← cast, ← this]
    exact eigs_pow _ _
  refine ⟨(A ^ j).charpoly, map_injective _ (algebraMap k (AlgebraicClosure k)).injective ?_, fun z hz => ?_⟩
  · have comp (Q : ℤ[X]) : (Q.map (Int.castRingHom k)).map (algebraMap k (AlgebraicClosure k)) = Q.map (Int.castRingHom _) := by
      rw [Polynomial.map_map, RingHom.eq_intCast' (RingHom.comp _ _)]
    rw [← LinearMap.charpoly_baseChange, charpoly_eq_prod, LinearMap.baseChange_pow, eigs_pow, eigs,
      LinearMap.charpoly_baseChange, e, comp, comp, ← roots]
    exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic ((Matrix.charpoly_monic _).map _)).symm
  · have : z ∈ ((A ^ j).charpoly.map (Int.castRingHom ℂ)).roots := mem_aroots.2 ⟨(Matrix.charpoly_monic _).ne_zero, hz⟩
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 (roots ℂ ▸ this)
    rw [norm_pow, h y (mem_aroots.1 hy).2]

theorem continuous_linear {G : Type} [Group G] [TopologicalSpace G] [TopologicalSpace k] [IsTopologicalRing k]
    {ρ : Representation k G V} (h : IsContinuous ρ) (l : Module.End k V →ₗ[k] k) : Continuous fun g => l (ρ g) := by
  let b := Module.finBasis k V
  have e (g) : l (ρ g) = ∑ i, b.end.repr (ρ g) i * l (b.end i) := by
    conv_lhs => rw [← b.end.sum_repr (ρ g)]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp only [e]
  refine continuous_finsetSum _ fun i _ => .mul ?_ continuous_const
  simpa [Matrix.stdBasis, LinearMap.toMatrix_apply] using h (b i.2) (b.coord i.1)

end ShtukaTheory.Abelian.TateModuleRepresentations
