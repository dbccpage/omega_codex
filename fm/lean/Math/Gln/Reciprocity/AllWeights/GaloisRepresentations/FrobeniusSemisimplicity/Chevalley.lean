import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.Defs
import Gln.Reciprocity.FontaineMazur.Local.Periods.HodgeTateRange.Main

noncomputable section

open Filter Topology Matrix MeasureTheory FontaineMazurTheory FontaineMazurTheory.Character FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Local.Parameters.AtEll

namespace ReciprocityAllWeights.FrobeniusSemisimplicity₂

section Linear

open Science.ChevalleyTensorSemisimple FontaineMazurTheory.Local.Periods.Range

variable {k A V n : Type} [Field k] [Group A] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Fintype n] [DecidableEq n]

theorem exists_parts {ρ : Representation k A V} (ss : ρ.IsSemisimpleRepresentation) (U : Submodule k V)
    (st : ∀ g, U ≤ U.comap (ρ g)) :
    ∃ (ι : Type) (_ : Fintype ι) (X : ι → Submodule k V) (e : ι → V →ₗ[k] V), (∀ i, IsMinimal ρ (X i)) ∧
      (∀ i v, e i v ∈ X i) ∧ (∀ i g v, e i (ρ g v) = ρ g (e i v)) ∧ ∀ v ∈ U, ∑ i, e i v = v := by
  induction U using WellFoundedLT.induction with
  | ind U ih =>
  by_cases ne : U = ⊥
  · refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun v hv => ?_⟩
    rw [ne, Submodule.mem_bot] at hv
    simp [hv]
  obtain ⟨X₀, le, min⟩ := exists_isMinimal (ρ := ρ) st ne
  obtain ⟨Y, stY, compl⟩ := semisimple_iff.1 ss X₀ fun g v hv => min.1.1 g hv
  let pr : V →ₗ[k] V := X₀.projection Y compl
  have left {x : V} (hx : x ∈ X₀) : pr x = x := Submodule.projection_apply_of_mem_left compl hx
  have right {x : V} (hx : x ∈ Y) : pr x = 0 := (Submodule.projection_apply_eq_zero_iff compl).2 hx
  have mem (x : V) : pr x ∈ X₀ := Submodule.projection_apply_mem compl x
  have sub (x : V) : x - pr x ∈ Y := (Submodule.projection_apply_eq_zero_iff compl).1 <| by
    change pr (x - pr x) = 0
    rw [map_sub pr, left (mem x), sub_self]
  have comm (g : A) (x : V) : pr (ρ g x) = ρ g (pr x) := by
    have h1 : pr (ρ g (x - pr x)) = 0 := right (stY g _ (sub x))
    have h2 : pr (ρ g (pr x)) = ρ g (pr x) := left (min.1.1 g (mem x))
    rw [map_sub (ρ g), map_sub pr, h2] at h1
    exact sub_eq_zero.1 h1
  have lt : U ⊓ Y < U := inf_lt_left.2 fun h => min.1.2 (le_bot_iff.1 (compl.disjoint le_rfl (le.trans h)))
  obtain ⟨ι, _, X, e, hX, he, hc, hs⟩ := ih (U ⊓ Y) lt fun g v hv =>
    Submodule.mem_comap.2 (Submodule.mem_inf.2 ⟨st g (Submodule.mem_inf.1 hv).1, stY g v (Submodule.mem_inf.1 hv).2⟩)
  refine ⟨Option ι, inferInstance, fun i => i.elim X₀ X, fun i => i.elim pr fun i => e i ∘ₗ (LinearMap.id - pr),
    ?_, ?_, ?_, fun v hv => ?_⟩
  · rintro (_ | i)
    exacts [min, hX i]
  · rintro (_ | i) v
    exacts [mem v, he i (v - pr v)]
  · rintro (_ | i) g v
    · exact comm g v
    · change e i (ρ g v - pr (ρ g v)) = ρ g (e i (v - pr v))
      rw [comm, ← map_sub (ρ g), hc]
  · rw [Fintype.sum_option]
    change pr v + ∑ i, e i (v - pr v) = v
    rw [hs _ (Submodule.mem_inf.2 ⟨U.sub_mem hv (le (mem v)), sub v⟩)]
    abel

theorem exists_matrix_parts [IsAlgClosed k] (S : A →* Matrix n n k) (ss : (ofMatrix S).IsSemisimpleRepresentation) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (T : ∀ i, A →* Matrix (Fin (d i)) (Fin (d i)) k)
      (P Q : ∀ i, Matrix (Fin (d i)) n k) (J : ∀ i, Matrix n (Fin (d i)) k),
      (∀ i, Submodule.span k (Set.range (T i)) = ⊤) ∧ (∀ i, IsSummand ⊤ (fun g => (T i g).trace) fun g => (S g).trace) ∧
      (∀ i g, T i g = Q i * S g * J i) ∧ (∀ i g, P i * S g = T i g * P i) ∧ ∑ i, J i * P i = 1 := by
  obtain ⟨ι, _, X, e, hX, he, hc, hs⟩ := exists_parts ss ⊤ fun _ => (Submodule.comap_top _).ge
  let b i := Module.finBasis k (X i)
  let c := Pi.basisFun k n
  let τ i := (ofMatrix S).subrepresentation (X i) (hX i).1.1
  choose q hq using fun i => (X i).subtype.exists_leftInverse_of_injective (X i).ker_subtype
  have hS g : S g = LinearMap.toMatrix c c (ofMatrix S g) := by
    have : ofMatrix S g = Matrix.toLin' (S g) := LinearMap.ext fun _ => rfl
    rw [this]
    exact (LinearMap.toMatrix'_toLin' _).symm
  refine ⟨ι, inferInstance, fun i => Module.finrank k (X i), fun i => (LinearMap.toMatrixAlgEquiv (b i)).toMonoidHom.comp (τ i),
    fun i => LinearMap.toMatrix c (b i) ((e i).codRestrict (X i) (he i)), fun i => LinearMap.toMatrix c (b i) (q i),
    fun i => LinearMap.toMatrix (b i) c (X i).subtype, fun i => ?_, fun i => ?_, fun i g => ?_, fun i g => ?_, ?_⟩
  · have := Submodule.nontrivial_iff_ne_bot.2 (hX i).1.2
    exact Character.Linear.span_range_comp (ρ := τ i) (hX i).isSimple.span_eq_top (LinearMap.toMatrixAlgEquiv (b i))
  · have h1 : (fun g => (LinearMap.toMatrix (b i) (b i) (τ i g)).trace) = (τ i).character :=
      funext fun g => (LinearMap.trace_eq_matrix_trace k (b i) (τ i g)).symm
    have h2 := isSummand_character (ρ := ofMatrix S) (hX i).1.1
    rw [character_ofMatrix] at h2
    change IsSummand ⊤ (fun g => (LinearMap.toMatrix (b i) (b i) (τ i g)).trace) fun g => (S g).trace
    rw [h1]
    exact h2
  · change LinearMap.toMatrix (b i) (b i) (τ i g) =
      LinearMap.toMatrix c (b i) (q i) * S g * LinearMap.toMatrix (b i) c (X i).subtype
    rw [hS g, ← LinearMap.toMatrix_comp c c (b i), ← LinearMap.toMatrix_comp (b i) c (b i)]
    exact congrArg _ (LinearMap.ext fun x => (LinearMap.congr_fun (hq i) (τ i g x)).symm)
  · change LinearMap.toMatrix c (b i) ((e i).codRestrict (X i) (he i)) * S g =
      LinearMap.toMatrix (b i) (b i) (τ i g) * LinearMap.toMatrix c (b i) ((e i).codRestrict (X i) (he i))
    rw [hS g, ← LinearMap.toMatrix_comp c c (b i), ← LinearMap.toMatrix_comp c (b i) (b i)]
    exact congrArg _ (LinearMap.ext fun x => Subtype.ext (hc i g x))
  · have h1 : ∑ i, e i = LinearMap.id := LinearMap.ext fun x => (LinearMap.sum_apply ..).trans (hs x Submodule.mem_top)
    have h2 : ∑ i, LinearMap.toMatrix c c (e i) = 1 := by
      rw [← map_sum (LinearMap.toMatrix c c), h1, LinearMap.toMatrix_id]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2
    change LinearMap.toMatrix (b i) c (X i).subtype * LinearMap.toMatrix c (b i) ((e i).codRestrict (X i) (he i)) = _
    rw [← LinearMap.toMatrix_comp c (b i) c]
    exact congrArg _ (LinearMap.ext fun _ => rfl)

end Linear

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ r w : ℕ} [hℓ : Fact ℓ.Prime] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p}
  {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {σ : PadicAlgCl ℓ →+* ℂ}

local notation "𝕜" => PadicAlgCl ℓ

open Science.ChevalleyTensorSemisimple FontaineMazurTheory.Local.Periods.Range in
theorem semisimple_kron {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {S : Gal(Ω/ℚ) →* Matrix n n 𝕜} {S' : Gal(Ω/ℚ) →* Matrix m m 𝕜} (ss : (ofMatrix S).IsSemisimpleRepresentation)
    (ss' : (ofMatrix S').IsSemisimpleRepresentation) : (ofMatrix (AtEll.kron S S')).IsSemisimpleRepresentation := by
  refine semisimple_of_equiv (Semisimple.tprod ss ss') ((Pi.basisFun 𝕜 n).tensorProduct (Pi.basisFun 𝕜 m)).equivFun
    Function.surjective_id 1 fun g z => ?_
  induction z with
  | zero => simp only [map_zero, smul_zero]
  | add y z hy hz => simp only [map_add, hy, hz, smul_add]
  | tmul x y =>
    rw [Representation.tprod_apply, TensorProduct.map_tmul]
    funext ⟨i, j⟩
    simp only [ofMatrix_apply_eq, AtEll.kron_apply, mulVec, dotProduct, Fintype.sum_prod_type, Module.Basis.equivFun_apply,
      Module.Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr, kroneckerMap_apply, MonoidHom.one_apply, one_smul,
      smul_eq_mul, id_eq]
    rw [mul_comm, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem IsSimple.nonempty_decomposition (h : IsSimple w R) : Nonempty (Decomposition w R) := by
  have ss : (Science.ChevalleyTensorSemisimple.ofMatrix R).IsSemisimpleRepresentation :=
    Periods.Range.semisimple_of_isSimple (Character.Linear.isSimple_of_span
      (Character.Linear.span_range_comp (ρ := R) h.span Matrix.toLinAlgEquiv'))
  have e : twist (AtEll.dual R) w = Monodromy.dual R (inverseCyclotomic Ω ℓ ^ w) := MonoidHom.ext fun _ => rfl
  have ss' := Periods.Range.semisimple_dual ss (inverseCyclotomic Ω ℓ ^ w)
  rw [← e] at ss'
  obtain ⟨bad, ar⟩ := h.arithmetic
  have ar' : IsArithmetic bad ⊤ (2 * w) fun g => (kron R (twist (AtEll.dual R) w) g).trace := by
    have := ar.mul (ar.dual (isTate_inverseCyclotomic Ω ℓ))
    rw [← two_mul] at this
    have e' : (fun g => (kron R (twist (AtEll.dual R) w) g).trace) =
        (fun g => (R g).trace) * fun g => inverseCyclotomic Ω ℓ g ^ w * (R g⁻¹).trace := funext fun g => by
      rw [AtEll.kron_apply, trace_kronecker, AtEll.twist_apply, AtEll.dual_apply, trace_smul, trace_transpose, smul_eq_mul,
        Pi.mul_apply]
    rw [e']
    exact this
  obtain ⟨ι, _, d, T, P, Q, J, span, summand, eq, comm, sum⟩ := exists_matrix_parts _ (semisimple_kron ss ss')
  refine ⟨⟨ι, d, T, P, J, fun i => ⟨span i, bad, ar'.of_isSummand (summand i)⟩, fun ad i a b => ?_, comm, sum⟩⟩
  let l : Matrix (Fin r × Fin r) (Fin r × Fin r) 𝕜 →ₗ[𝕜] 𝕜 :=
    { toFun := fun M => (Q i * M * J i) a b
      map_add' := fun M N => by rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun c M => by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]; rfl }
  have := (ad.kron (ad.dual.twist w)).form l
  have e' : (fun g => T i g a b) = fun g => l (kron R (twist (AtEll.dual R) w) g) :=
    funext fun g => congrFun (congrFun (eq i g) a) b
  change (fun g => T i g a b) ∈ _
  rw [e']
  exact this

end ReciprocityAllWeights.FrobeniusSemisimplicity₂
