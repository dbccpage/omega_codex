import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.AdamsOperations

noncomputable section

namespace SteinbergRankThree.Full.Cases

open Automorphic Matrix ComplexConjugate Filter Topology
open scoped ComplexOrder

variable {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {Φ η : G → ℂ}

theorem mul_conj_eq {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by simp [Complex.mul_conj', h]

theorem eq_scalar {A : Matrix (Fin n) (Fin n) ℂ} (u : Aᴴ * A = 1) {c : ℂ} (h : ‖c‖ = 1) (t : A.trace = n * c) : A = c • 1 := by
  rw [← sub_eq_zero, ← trace_conjTranspose_mul_self_eq_zero_iff]
  simp [sub_mul, mul_sub, u, t]
  linear_combination -n * mul_conj_eq h

theorem isChar_pow (h : IsChar 1 η) (j : ℕ) : IsChar 1 fun g => η g ^ j :=
  isChar_one_iff.2 ⟨h.continuous.pow j, by simp [h.norm_eq], by simp [h.map_mul, mul_pow]⟩

theorem exists_generator (h : IsChar 1 η) (cube : ∀ g, η g ^ 3 = 1) : ∃ x : G, ∀ g, ∃ (j : ℕ) (k : G), η k = 1 ∧ g = x ^ j * k := by
  by_cases! t : ∀ g, η g = 1
  · exact ⟨1, fun g => ⟨0, g, t g, by simp⟩⟩
  refine t.imp fun x ne g => ?_
  obtain ⟨j, -, e⟩ := (orderOf_eq_prime (cube x) ne ▸ IsPrimitiveRoot.orderOf (η x)).eq_pow_of_pow_eq_one (cube g)
  exact ⟨j, (x ^ j)⁻¹ * g, by rw [h.map_mul, h.map_inv, h.map_pow, e, mul_comm, mul_conj_eq (h.norm_eq g)], by simp⟩

theorem exists_extension (h : IsChar 1 η) (cube : ∀ g, η g ^ 3 = 1) (k : IsChar n Φ) (pos : 0 < n) (s : ∀ g, η g = 1 → ‖Φ g‖ = n) :
    ∃ τ, IsChar 1 τ ∧ ∀ g, η g = 1 → Φ g = n * τ g := by
  obtain ⟨ρ, c, u, t⟩ := k
  obtain ⟨x, gen⟩ := exists_generator h cube
  have : NeZero n := ⟨pos.ne'⟩
  have ne : (n : ℂ) ≠ 0 := mod_cast pos.ne'
  have scalar (g) (m : η g = 1) : ρ g = (Φ g / n) • 1 := eq_scalar (u g).1 (by simp [s g m]) (by rw [t, mul_div_cancel₀ _ ne])
  obtain ⟨z, e⟩ := Module.End.exists_eigenvalue (ρ x).mulVecLin
  obtain ⟨v, e⟩ := e.exists_hasEigenvector
  have pow (j : ℕ) : ρ x ^ j *ᵥ v = z ^ j • v := by
    induction j with
    | zero => simp
    | succ j k => rw [pow_succ', ← mulVec_mulVec, k, mulVec_smul, show ρ x *ᵥ v = z • v from e.apply_eq_smul, smul_smul, pow_succ]
  have (g : G) : ∃ y : ℂ, ρ g *ᵥ v = y • v := by
    obtain ⟨j, k, m, rfl⟩ := gen g
    exact ⟨Φ k / n * z ^ j, by simp [scalar k m, smul_mulVec, pow, smul_smul]⟩
  choose τ eig using this
  have inj := smul_left_injective ℂ e.2
  obtain ⟨i, zero⟩ := Function.ne_iff.1 e.2
  refine ⟨τ, isChar_one_iff.2 ⟨?_, fun g => ?_, fun g k => inj ?_⟩, fun g m => ?_⟩
  · exact (by fun_prop : Continuous fun g => (ρ g *ᵥ v) i / v i).congr fun g => by rw [eig]; exact mul_div_cancel_right₀ _ zero
  · have a : star (ρ g *ᵥ v) ⬝ᵥ (ρ g *ᵥ v) = star v ⬝ᵥ v := by rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, show (ρ g)ᴴ * ρ g = 1 from (u g).1, vecMul_one]
    rw [eig, star_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul, mul_eq_right₀ (dotProduct_star_self_eq_zero.not.2 e.2)] at a
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (mod_cast (Complex.mul_conj' _).symm.trans a)
  · simp only [← eig (g * k)]; rw [map_mul, ← mulVec_mulVec, eig, mulVec_smul, eig, smul_smul, mul_comm]
  · rw [← inj (show (Φ g / n) • v = τ g • v by rw [← eig, scalar g m, smul_mulVec, one_mulVec]), mul_div_cancel₀ _ ne]

theorem commutator_eq_bot {K : Type} [Group K] [Finite K] [Group.IsNilpotent K] {x : K} (h : commutator K ⊔ .zpowers x = ⊤) : commutator K ≤ ⊥ := by
  obtain e | ⟨M, top, le⟩ := eq_top_or_exists_le_coatom (Subgroup.zpowers x)
  · exact Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top (H := .zpowers x) (by simpa) inferInstance
  have := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent top
  obtain ⟨y, -, out⟩ := SetLike.exists_of_lt top.lt_top
  refine (top.1 (top_unique (h ▸ sup_le ?_ le))).elim
  exact Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top (H := .zpowers y) (top.2 _ (by simpa)) inferInstance

variable [IsTopologicalGroup G]

theorem exists_char {K : Type} [Group K] [Finite K] (q : G →* K) (o : (q.ker : Set G) ∈ 𝓝 1) {x : G} (out : q x ∉ commutator K) :
    ∃ χ, IsChar 1 χ ∧ (∀ g, q g = 1 → χ g = 1) ∧ χ x ≠ 1 := by
  obtain ⟨χ, ne⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Abelianization K) ℂ (a := .of (q x))
    (by rwa [← Abelianization.ker_of] at out)
  let ψ := (Units.coeHom ℂ).comp (χ.comp Abelianization.of)
  refine ⟨ψ.comp q, isChar_one_iff.2 ⟨?_, fun g => (ψ.isOfFinOrder (isOfFinOrder_of_finite _)).norm_eq_one, by simp⟩, by simp +contextual,
    by simpa [ψ] using ne⟩
  exact continuous_of_continuousAt_one _ (EventuallyEq.continuousAt (y := 1) (mem_of_superset o fun g (m : q g = 1) => by simp [m]))

theorem exists_finite (h : IsChar n Φ) {m : ℕ} (ne : m ≠ 0) (e : ∀ g, Φ (g ^ m) = n) :
    ∃ (K : Type) (_ : Group K) (_ : Finite K) (q : G →* K), Function.Surjective q ∧ (q.ker : Set G) ∈ 𝓝 1 ∧ ∀ g, q g = 1 ↔ Φ g = n := by
  obtain ⟨ρ, c, u, t⟩ := h
  have one (g) : ρ g = 1 ↔ Φ g = n := ⟨fun e => by simp [← t, e], fun e => by simpa using eq_scalar (u g).1 norm_one (by simp [t, e])⟩
  let U := {A : Matrix (Fin n) (Fin n) ℂ | (∑ i ∈ Finset.range m, A ^ i).det ≠ 0}
  have o : IsOpen U := isOpen_ne.preimage (by fun_prop)
  have mem (g) : ρ g ∈ U ↔ ρ g = 1 := by
    refine ⟨fun d => sub_eq_zero.1 <| (((isUnit_iff_isUnit_det _).2 (.mk0 _ d)).mul_right_eq_zero).1 ?_, fun e => ?_⟩
    · rw [geom_sum_mul, ← map_pow, (one _).2 (e g), sub_self]
    · simp [U, e, ← diagonal_natCast, ne]
  let σ : G →* unitaryGroup (Fin n) ℂ := ρ.codRestrict _ u
  have ker (g) : σ.rangeRestrict g = 1 ↔ ρ g = 1 := Subtype.ext_iff.trans Subtype.ext_iff
  have : DiscreteTopology σ.range := discreteTopology_of_isOpen_singleton_one <| by
    convert o.preimage (f := fun k : σ.range => k.1.1) (by fun_prop)
    exact Set.ext (σ.rangeRestrict_surjective.forall.2 fun g => (ker g).trans (mem g).symm)
  have : CompactSpace (unitaryGroup (Fin n) ℂ) := isCompact_iff_compactSpace.1 <|
    (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary fun A m i j => by simpa using entry_norm_bound_of_unitary m i j
  have : CompactSpace σ.range := isCompact_iff_compactSpace.1 σ.range.isClosed_of_discreteTopology.isCompact
  exact ⟨σ.range, _, finite_of_compact_of_discrete, _, σ.rangeRestrict_surjective,
    mem_of_superset ((o.preimage c).mem_nhds ((mem 1).2 ρ.map_one)) fun g m => (ker g).2 ((mem g).1 m), fun g => (ker g).trans (one g)⟩

theorem exists_cubic (h : IsChar 1 η) (cube : ∀ g, η g ^ 3 = 1) (k : IsChar n Φ) (s : ∀ g, η g = 1 → ‖Φ (g ^ 3)‖ = n)
    {y : G} (mem : η y = 1) (ne : ‖Φ y‖ ≠ n) : ∃ χ, IsChar 1 χ ∧ (∀ g, ‖Φ g‖ = n → χ g = 1) ∧ ∃ g, η g = 1 ∧ χ g ≠ 1 := by
  have e (g) : (Φ * star Φ) g = (n * n : ℕ) ↔ ‖Φ g‖ = n := by
    rw [show (Φ * star Φ) g = _ from Complex.mul_conj' _, ← sq, ← sq_eq_sq₀ (norm_nonneg _) n.cast_nonneg]; norm_cast
  have nine (g : G) := (e _).2 (s (g ^ 3) (by rw [h.map_pow, cube]))
  simp only [← pow_mul] at nine
  obtain ⟨K, _, _, q, onto, o, one⟩ := exists_finite (k.mul k.star) (by simp) nine
  have := IsPGroup.isNilpotent (G := K) (p := 3) (onto.forall.2 fun g => ⟨2, by rw [← map_pow, one]; exact nine g⟩)
  suffices ∃ g, η g = 1 ∧ q g ∉ commutator K by
    obtain ⟨g, m, out⟩ := this
    exact (exists_char q o out).imp fun χ c => ⟨c.1, fun g m => c.2.1 g (by rwa [one, e]), g, m, c.2.2⟩
  obtain ⟨x, gen⟩ := exists_generator h cube
  contrapose! ne
  rw [← e, ← one]
  refine commutator_eq_bot (x := q x) ((Subgroup.eq_top_iff' _).2 (onto.forall.2 fun g => ?_)) (ne y mem)
  obtain ⟨j, k, m, rfl⟩ := gen g
  rw [map_mul, map_pow, sup_comm]
  exact Subgroup.mul_mem_sup (by simp) (ne k m)

theorem exists_kernel {H : Subgroup G} [H.Normal] (o : IsOpen (H : Set G)) (three : H.index = 3) :
    ∃ η, IsChar 1 η ∧ (∀ g, η g ^ 3 = 1) ∧ ∀ g, η g = 1 → g ∈ H := by
  have : H.FiniteIndex := ⟨by omega⟩
  have := isCyclic_of_prime_card (α := G ⧸ H) three
  obtain ⟨x, -, out⟩ := SetLike.exists_of_lt (show H < ⊤ from lt_top_iff_ne_top.2 fun e => by simp [e] at three)
  obtain ⟨η, c, one, ne⟩ := exists_char (QuotientGroup.mk' H) (by simpa using o.mem_nhds H.one_mem) (x := x)
    (by simpa [_root_.commutator_eq_bot])
  refine ⟨η, c, fun g => c.map_pow g 3 ▸ one _ ((QuotientGroup.eq_one_iff _).2 (three ▸ H.pow_index_mem g)), fun g e => ?_⟩
  contrapose! ne
  obtain ⟨j, k⟩ := mem_powers_of_prime_card (G := G ⧸ H) three (g := g) (g' := x) (by simpa)
  simpa [c.map_mul, c.map_inv, c.map_pow, e] using one ((g ^ j)⁻¹ * x) (by simpa [inv_mul_eq_one] using k)

end SteinbergRankThree.Full.Cases
