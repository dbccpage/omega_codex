import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.Defs
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.StrictInequality

noncomputable section

namespace FontaineMazurTheory.Local

open Real NumberField Filter Topology MeasureTheory Matrix Transport

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] {w r q n μ : ℕ} {𝔔 : Ideal (𝓞 Ω)} {φ : Gal(Ω/ℚ)}
  [IsGalois ℚ Ω] [IsAlgClosed Ω] {Λ : DepthSpace} {G : Ground Λ} [Registers G] {T : Tower K Ω G} {ℓ : ℕ} [Fact ℓ.Prime]
  {bad : Finset ℕ} {σ : PadicAlgCl ℓ →+* ℂ} {U : K → Matrix (Fin r) (Fin r) ℂ} {ω : ℂ}

theorem IsIntegralForm.ae_lt_finrank_of_invariant [NeZero r] {B : Character.AdicBase ℓ} {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic}
    (h : IsIntegralForm B bad w R) (hU : T.Realises σ ⊤ w (fun g => B.toCl (R g).trace) U) (conductor : T.LogConductor) {τ}
    (emb : B.embedding τ = σ.comp B.j) (hq : q.Prime) {a : 𝓞 B.E} (value : σ (B.j a) = (√q : ℝ) ^ w * ω) (one_le : 1 ≤ ‖ω‖)
    (max : 𝔔.IsMaximal) (mem : (q : 𝓞 Ω) ∈ 𝔔) (frob : IsFrobeniusPow 𝔔 q 1 φ)
    {x : Fin μ → Fin r → B.Adic} (indep : LinearIndependent B.Adic x) (fixed : ∀ i, ∀ ι ∈ 𝔔.inertia Gal(Ω/ℚ), R ι *ᵥ x i = x i)
    (nil : ∀ i, ((R φ - algebraMap _ B.Adic a • 1) ^ n) *ᵥ x i = 0) (move : ¬∀ i, (R φ - algebraMap _ B.Adic a • 1) *ᵥ x i = 0) :
    ∀ᵐ v, T.prime v = q → μ < Module.finrank ℂ (localEigenspace (T.kernel v) q U ω) := by
  set α := algebraMap _ B.Adic a with hα
  obtain ⟨b, V, V', split, range⟩ := exists_split_kernel
    ((LinearMap.pi fun ι : 𝔔.inertia Gal(Ω/ℚ) => (R ι).mulVecLin - .id).prod ((R φ - α • 1) ^ n).mulVecLin)
  replace range (x : Fin r → B.Adic) : (∃ y, V *ᵥ y = x) ↔ (∀ ι ∈ 𝔔.inertia Gal(Ω/ℚ), R ι *ᵥ x = x) ∧ ((R φ - α • 1) ^ n) *ᵥ x = 0 :=
    (range x).trans <| Prod.ext_iff.trans <| and_congr_left' <| funext_iff.trans <| Subtype.forall.trans <| forall₂_congr fun _ _ => sub_eq_zero
  have col (y : Fin b → B.Adic) := (range _).1 ⟨y, rfl⟩
  obtain ⟨Φ, eq⟩ : ∃ Φ, R φ * V = V * Φ := ⟨V' * R φ * V, ext_iff_mulVec.2 fun y => by
    obtain ⟨z, hz⟩ := (range (R φ *ᵥ V *ᵥ y)).2 ⟨frob.mulVec_invariant (col y).1, by
      rw [mulVec_mulVec, (((Commute.refl (R φ)).sub_left ((Commute.one_left _).smul_left α)).pow_left n).eq, ← mulVec_mulVec, (col y).2, mulVec_zero]⟩
    simp only [← mulVec_mulVec, ← hz]
    rw [mulVec_mulVec z V', split, one_mulVec]⟩
  have pow (m : ℕ) : V * (Φ - α • 1) ^ m = (R φ - α • 1) ^ m * V := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← Matrix.mul_assoc, ih, pow_succ, Matrix.mul_assoc, Matrix.mul_assoc]; simp [Matrix.mul_sub, Matrix.sub_mul, eq]
  have zero : (Φ - α • 1) ^ n = 0 := ext_iff_mulVec.2 fun y => by
    rw [← one_mul (_ ^ n)]
    nth_rw 1 [← split]
    rw [Matrix.mul_assoc, pow, ← mulVec_mulVec, ← mulVec_mulVec, (col y).2, mulVec_zero, zero_mulVec]
  choose y hy using fun i => (range (x i)).2 ⟨fixed i, nil i⟩
  have le : μ ≤ b := by
    simpa using (LinearIndependent.of_comp (v := y) V.mulVecLin (by simpa [Function.comp_def, hy] using indep)).fintype_card_le_finrank
  have ne : Φ - α • 1 ≠ 0 := fun e => move fun i => by
    have one := pow 1
    rw [pow_one, pow_one, e, Matrix.mul_zero] at one
    rw [← hy, mulVec_mulVec, ← one, zero_mulVec]
  obtain ⟨m, c, J⟩ := exists_jordanBlock_constants (r := r) ⟨n, zero⟩ ne
  filter_upwards [h.ae_lt_finrank hU conductor emb hq value one_le (hasPeriod_of_invariant T hq max mem frob split
    (fun ι h => ext_iff_mulVec.2 fun y => by rw [← mulVec_mulVec, (col y).1 ι h]) eq) J] with v lt hv
  exact le.trans_lt (lt hv)

theorem Tower.ae_lt_finrank_of_invariant (conductor : T.LogConductor) (ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ))
    (hρ : Continuous ρ) (span : Submodule.span (PadicAlgCl ℓ) (Set.range ρ) = ⊤)
    (ar : Character.IsArithmetic bad ⊤ w fun g => (ρ g).trace) (hU : T.Realises σ ⊤ w (fun g => (ρ g).trace) U)
    (hq : q.Prime) (ne : q ≠ ℓ) (max : 𝔔.IsMaximal) (mem : (q : 𝓞 Ω) ∈ 𝔔) (frob : IsFrobeniusPow 𝔔 q 1 φ)
    {α : PadicAlgCl ℓ} (value : σ α = (√q : ℝ) ^ w * ω) (one_le : 1 ≤ ‖ω‖) {x : Fin μ → Fin r → PadicAlgCl ℓ}
    (indep : LinearIndependent (PadicAlgCl ℓ) x) (fixed : ∀ i, ∀ ι ∈ 𝔔.inertia Gal(Ω/ℚ), ρ ι *ᵥ x i = x i)
    (nil : ∀ i, ((ρ φ - α • 1) ^ n) *ᵥ x i = 0) (move : ¬∀ i, (ρ φ - α • 1) *ᵥ x i = 0) :
    ∀ᵐ v, T.prime v = q → μ < Module.finrank ℂ (localEigenspace (T.kernel v) q U ω) := by
  obtain rfl | _ := eq_zero_or_neZero μ
  · exact absurd (fun i => i.elim0) move
  have : NeZero r := ⟨by rintro rfl; exact indep.ne_zero 0 (Subsingleton.elim ..)⟩
  have integral : IsIntegral ℤ α := by
    suffices ∀ (n : ℕ), ∀ x ≠ 0, (∀ ι ∈ 𝔔.inertia Gal(Ω/ℚ), ρ ι *ᵥ x = x) → ((ρ φ - α • 1) ^ n) *ᵥ x = 0 → IsIntegral ℤ α from
      this n _ (indep.ne_zero 0) (fixed 0) (nil 0)
    intro n
    induction n with
    | zero => simp +contextual
    | succ n ih =>
      intro x x0 fixed nil
      by_cases e : ρ φ *ᵥ x = α • x
      · exact (eigenvalueBound Ω ℓ ρ hρ span ar hq ne max mem (by simpa [IsFrobeniusPow] using frob) x0 fixed e).1
      · rw [pow_succ, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec] at nil
        exact ih _ (sub_ne_zero.2 e) (fun ι h => by rw [mulVec_sub, frob.mulVec_invariant fixed ι h, mulVec_smul, fixed ι h]) nil
  obtain ⟨P, forms⟩ := exists_isIntegralForm ρ hρ span ar
  obtain ⟨c, c0, small⟩ : ∃ c : PadicAlgCl ℓ, c ≠ 0 ∧ ∀ i l, ‖c * (P.val *ᵥ x i) l‖ ≤ 1 :=
    (eventually_mem_nhdsWithin (s := {0}ᶜ) (a := 0) |>.and <| eventually_all.2 fun i => eventually_all.2 fun l =>
      nhdsWithin_le_nhds (((continuous_mul_const ((P.val *ᵥ x i) l)).norm.tendsto 0).eventually_le_const (by simp))).exists
  obtain ⟨B, ⟨τ, emb⟩, ⟨R, form, conj⟩, ⟨a, rfl⟩, lifts⟩ := ((frequently_embedding σ).and_eventually <| forms.and <|
    (eventually_mem_range integral.tower_top).and <| eventually_all.2 fun i => eventually_all.2 fun l => eventually_integer (small i l)).exists
  obtain ⟨a, rfl⟩ : ∃ b : 𝓞 B.E, (b : B.E) = a := ⟨⟨a, (isIntegral_algHom_iff B.j.toIntAlgHom B.j.injective).1 integral⟩, rfl⟩
  choose y hy using lifts
  replace hy (i : Fin μ) : B.toCl ∘ y i = c • P.val *ᵥ x i := funext (hy i)
  have read {A : Matrix (Fin r) (Fin r) B.Adic} {A'} (e : SemiconjBy P.val A' (B.toCl.mapMatrix A)) (i) :
      B.toCl ∘ (A *ᵥ y i) = c • P.val *ᵥ A' *ᵥ x i := by
    rw [mulVec_mulVec, e.eq, ← mulVec_mulVec, ← mulVec_smul, ← hy]; exact funext (B.toCl.map_mulVec A _)
  have semi (g : Gal(Ω/ℚ)) : SemiconjBy P.val (ρ g) (B.toCl.mapMatrix (R g)) := by
    rw [RingHom.mapMatrix_apply, conj]; exact P.mk_semiconjBy _
  have shift : SemiconjBy P.val (ρ φ - B.j a • 1) (B.toCl.mapMatrix (R φ - algebraMap _ B.Adic a • 1)) := by
    rw [map_sub, show B.toCl.mapMatrix (algebraMap _ B.Adic a • (1 : Matrix (Fin r) (Fin r) _)) = B.j a • 1 by
      simp only [smul_one_eq_diagonal, RingHom.mapMatrix_apply, diagonal_map (map_zero _), B.toCl_algebraMap]]
    exact (semi φ).sub_right ((Commute.one_right _).smul_right _)
  refine form.ae_lt_finrank_of_invariant (n := n) (x := y) ?_ conductor emb hq value one_le max mem frob
    (Fintype.linearIndependent_iff.2 fun t zero i => (map_eq_zero_iff _ B.toCl_injective).1 ?_)
    (fun i ι h => B.toCl_injective.comp_left ((read (semi ι) i).trans (by rw [fixed i ι h, ← hy])))
    (fun i => B.toCl_injective.comp_left ((read (A' := (ρ φ - B.j a • 1) ^ n) ?_ i).trans (by ext; simp [nil])))
    fun all => move fun i => ?_
  · simpa only [AddMonoidHom.map_trace B.toCl, conj, trace_units_conj] using hU
  · refine Fintype.linearIndependent_iff.1 indep (B.toCl ∘ t) (mulVec_injective_of_isUnit P.isUnit (smul_right_injective _ c0 ?_)) i
    simp only [mulVec_sum, mulVec_smul, Finset.smul_sum, smul_comm c, ← hy, mulVec_zero, smul_zero]
    ext l; simpa using congrArg (fun z => B.toCl (z l)) zero
  · rw [map_pow]; exact shift.pow_right n
  · have e := read shift i
    rw [all i] at e
    refine mulVec_injective_of_isUnit P.isUnit (smul_right_injective _ c0 (e.symm.trans ?_))
    ext l; simp

end FontaineMazurTheory.Local

open Filter Topology Matrix MeasureTheory FontaineMazurTheory FontaineMazurTheory.Character FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Local.Parameters.AtEll

namespace ReciprocityAllWeights.FrobeniusSemisimplicity₂

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ r w : ℕ} [hℓ : Fact ℓ.Prime] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p}
  {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {σ : PadicAlgCl ℓ →+* ℂ}

local notation "𝕜" => PadicAlgCl ℓ

omit [IsAlgClosed Ω] in
theorem IsSimple.continuous_away (h : IsSimple w R) : Continuous R := by
  obtain ⟨bad, ar⟩ := h.arithmetic
  have cont : Continuous fun g => (R g).trace := ar.continuous
  have comb A : ∃ c : Gal(Ω/ℚ) →₀ 𝕜, ∀ g, (A * R g).trace = ∑ x ∈ c.support, c x * (R (x * g)).trace := by
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (h.span ▸ Submodule.mem_top (x := A))
    exact ⟨c, by simp [Finsupp.sum, Finset.sum_mul]⟩
  choose c entry using fun i j => comb (.single j i 1)
  simp only [Matrix.trace_single_mul, one_smul] at entry
  refine continuous_matrix fun i j => ?_
  rw [show (fun g => R g i j) = _ from funext (entry i j)]
  exact continuous_finset_sum _ fun x _ => continuous_const.mul (cont.comp (continuous_const.mul continuous_id))

theorem isStrict_away (h : IsSimple w R) (ne : (p : ℕ) ≠ ℓ) {W : WeilDeligne 𝔓 𝕜 (Fin r)} (hW : IsGrothendieck R W) : IsStrict w R σ W := by
  rintro K _ _ Λ G _ T M U - conductor real φ α ω d X Φ one value unit ⟨⟨X', split⟩, -, inertia, semi, ⟨n, nil⟩, ne'⟩
  obtain ⟨bad, ar⟩ := h.arithmetic
  simp only [hW.1] at inertia semi
  have col (A : Matrix (Fin r) (Fin r) 𝕜) (i : Fin d) : (A *ᵥ fun l => X l i) = fun l => (A * X) l i := rfl
  have pow (m : ℕ) : (R φ.val - α • 1) ^ m * X = X * (Φ - α • 1) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, pow_succ', ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      congr 1
      simp [Matrix.mul_sub, Matrix.sub_mul, semi]
  refine Tower.ae_lt_finrank_of_invariant (n := n) (x := fun i l => X l i) conductor R h.continuous_away h.span ar real p.2 ne
    𝔓.isMaximal 𝔓.mem one value unit.ge (Fintype.linearIndependent_iff.2 fun t zero => ?_) (fun i ι mem => ?_) (fun i => ?_)
    fun all => ne' ?_
  · have e : X *ᵥ t = 0 := by
      ext l
      simpa [mulVec, dotProduct, mul_comm] using congrFun zero l
    have : t = 0 := by rw [← one_mulVec t, ← split, ← mulVec_mulVec, e, mulVec_zero]
    exact congrFun this
  · have zero := (isFrobeniusPow_zero (q := p)).2 mem
    have e : R ι * X = X := inertia ⟨ι, 𝔓.mem_group zero⟩ zero
    rw [col, e]
  · rw [col, pow, nil, Matrix.mul_zero]; rfl
  · have e : (R φ.val - α • 1) * X = 0 := by
      ext l i
      exact congrFun ((col _ i).symm.trans (all i)) l
    have one := pow 1
    rw [pow_one, pow_one, e] at one
    rw [← Matrix.one_mul (Φ - α • 1)]
    nth_rw 1 [← split]
    rw [Matrix.mul_assoc, ← one, Matrix.mul_zero]

end ReciprocityAllWeights.FrobeniusSemisimplicity₂
