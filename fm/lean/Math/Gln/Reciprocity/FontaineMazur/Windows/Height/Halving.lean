import Gln.Reciprocity.FontaineMazur.Windows.Height.TruncatedRampWeights

later_mathlib

open NumberField Discrete CatZeroCone EuclideanCone Finset ParabolicBundle FiltrationCone ModP
  DigitProfile Function DigitHeight Filter Topology
open scoped NNReal RealInnerProductSpace
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
noncomputable section
namespace FontaineMazurTheory.Windows.Part

variable {F δ : Type} [Field F] [Fintype δ] {w : δ → 𝓞 F} {k k' K q : ℕ}

variable [NumberField F] {A : FiltrationCone F} {l : ℝ≥0} {θ : ℝ} {r r' ε D : ℝ} {V X Y : SampleSpace → 𝓞 F}

theorem fullPair_mul (h : FullPair A l θ X Y) {q : 𝓞 F} (hq : q ≠ 0) :
    FullPair A l θ (fun o => q * X o) Y := by
  have := h.linearMap (T := Matrix.toLin' (Matrix.diagonal (Sum.elim (fun _ => q) 1))) (by simp [hq])
  unfold FullPair
  convert this using 1
  funext o i
  cases i <;> simp [Matrix.mulVec_diagonal]

theorem far_fibre (h : FullPair A l θ X Y) (far : HasDominantDenominator (1 : 𝓞 F) q) :
    harderNarasimhanFibre ⟨farMarkedPoint F, farMarkedPoint_injective⟩ (fun v : Option (Fin K) =>
      v.elim (z A l θ Y) fun v => z A l θ fun o => X o + -((v : ℕ) + 1) * Y o) (((1 : 𝓞 F) : F) / q : F) =
    z A l θ Y ∔ (K : ℝ≥0) • z A l θ fun o => q * X o + Y o := by
  classical
  have ne : (q : F) ≠ 0 := mod_cast far.pos.ne'
  have ne' : (q : 𝓞 F) ≠ 0 := mod_cast far.pos.ne'
  let γ : GL (Fin 2) F := .mkOfDetNeZero !![q, 0; 0, 1] (by simpa using ne)
  let ν : Option (Fin K) ↪ OnePoint F :=
    ⟨(γ • farMarkedPoint F ·), (MulAction.injective γ).comp farMarkedPoint_injective⟩
  let node (i : Fin K) : 𝓞 F := -((i : ℕ) + 1) * q
  have integral (v) : ν v = (v.elim .infty (node ·) : OnePoint (𝓞 F)).map (algebraMap _ F) := by
    cases v <;> simp [ν, γ, node, farMarkedPoint, OnePoint.smul_infty_eq_ite,
      OnePoint.smul_some_eq_ite, mul_comm]
  have moved : γ • ((((1 : 𝓞 F) : F) / q : F) : OnePoint F) = ((1 : 𝓞 F) : F) := by
    simp [γ, OnePoint.smul_some_eq_ite, ne]
  have off : ↑((1 : 𝓞 F) : F) ∉ Set.range ν := fun ⟨v, eq⟩ =>
    far.notMem_range_farMarkedPoint ⟨v, MulAction.injective γ (eq.trans moved.symm)⟩
  have same (v : Fin K) : z A l θ (fun o => q * X o + node v * Y o) =
      z A l θ fun o => X o + -((v : ℕ) + 1) * Y o := by
    rw [← z_mul ne' (local_of_full (full_left (fullPair_shear h (-((v : ℕ) + 1)))))]
    exact congrArg _ (funext fun o => by ring)
  rw [harderNarasimhanFibre_mobius ν _ _ γ fun _ => rfl, moved]
  simpa only [Fintype.card_fin, same, one_mul] using fibre_eq (fullPair_mul h ne') integral off

variable (A w l θ k r D) in
def Bound : Prop := ∀ V, (∀ o, V o ∈ smallCombinations w univ k) → Full A l θ V → NearHeightLE r (z A l θ V) D

theorem Bound.mono {D'} (h : Bound w k A l θ r D) (hk : k' ≤ k) (hr : r ≤ r') (hD : D ≤ D') :
    Bound w k' A l θ r' D' := fun V mem full => (h V (fun o => smallCombinations_mono (mem o) hk) full).mono hr hD

theorem halve (hl : 0 < l) (hK : 2 ≤ K) (hq : 2 ≤ q) (h : Bound w (38 * K * q) A l θ r D)
    (tails : ∀ V, Full A l θ V → dist (z A l θ V) ((z A l θ V).truncate (l * K)) ≤ ε)
    (hr : (1 + 1 / K) * (r + ε) ≤ r') (hr' : r' ≤ l / K ^ 3) : Bound w (q * q) A l θ r'
      ((1 + 1 / K) * D + (len l θ ^ 2 + 16 * l ^ 2 / K) * Real.log q + 312 * l ^ 2 * K ^ 5) := by
  intro V mem full
  have ne : (q : 𝓞 F) ≠ 0 := by simp; omega
  have far : HasDominantDenominator (1 : 𝓞 F) q := ⟨isCoprime_one_left, by omega, by simpa [house]⟩
  choose! a b ha hb eq using fun x (hx : x ∈ smallCombinations w univ (q * q)) => smallCombinations_div far.pos hx
  obtain ⟨S, T, indep, S_le, T_le, first⟩ := exists_fullPair (A := A) hl (local_of_full full) a b
  refine noise_nearHeightLE_of_independent_add (T := fun o => q * S o + T o) full (indep.mono (by simp +contextual [FactorsThrough]) .rfl) ?_
  set X₁ := fun o => (S o : 𝓞 F) + a (V o)
  set Y₁ := fun o => (T o : 𝓞 F) + b (V o)
  let U := concat (vec X₁) (vec Y₁)
  have known {o o'} (e : U o = U o') : X₁ o = X₁ o' ∧ Y₁ o = Y₁ o' := ⟨congrFun e (.inl ()), congrFun e (.inr ())⟩
  obtain ⟨N, fresh, N_le, noise⟩ := noise_exists_independent_bounded_hasFullNorm A Unit first.isLocal
  let X := fun o => (-N o () : ℤ) + X₁ o
  let Y := fun o => q * N o () + Y₁ o
  have both : FullPair A l θ X Y := by
    have := first.add_of_independent (V' := concat (vec fun o => (-N o () : ℤ)) (vec fun o => q * N o ()))
      (fresh.symm.mono .rfl fun _ _ e => by funext i; cases i <;> simp [e])
    unfold FullPair
    convert this using 1
    funext o i
    cases i <;> exact add_comm ..
  have X_mem (o) : X o ∈ smallCombinations w univ (19 * q) := smallCombinations_mono (smallCombinations_add (smallCombinations_int (k := 9) (by simpa using N_le o ()))
    (smallCombinations_add (smallCombinations_int (k := 9) (S_le o)) (ha _ (mem o)))) (by omega)
  have Y_mem (o) : Y o ∈ smallCombinations w univ (19 * q) := by
    have := smallCombinations_mul (w := w) (Nat.abs_cast q).le (smallCombinations_int (k := 9) (N_le o ()))
    rw [Int.cast_natCast] at this
    exact smallCombinations_mono (smallCombinations_add this (smallCombinations_add (smallCombinations_int (k := 9) (T_le o)) (hb _ (mem o)))) (by omega)
  have sum (o) : q * X o + Y o = q * X₁ o + Y₁ o := by simp only [X, Y]; push_cast; ring
  rw [show (fun o => (q * S o + T o : 𝓞 F)) + V = fun o => q * X o + Y o from funext fun o => by
    simp only [sum, X₁, Y₁, Pi.add_apply]
    linear_combination eq _ (mem o)]
  have top : FullPair A l θ (fun o => q * X o + Y o) Y := by
    simpa only [one_mul] using fullPair_shear (fullPair_mul both ne) 1
  have law := far_law (ε := ε) (D := D) hK far (len_le (θ := θ) hl) (by
      rintro (_ | v)
      · exact ⟨norm_z (full_right both), tails _ (full_right both),
          h _ (fun o => smallCombinations_mono (Y_mem o) (by nlinarith)) (full_right both)⟩
      have own := full_left (fullPair_shear both (-((v : ℕ) + 1)))
      refine ⟨norm_z own, tails _ own, h _ (fun o => ?_) own⟩
      have := smallCombinations_mul (a := -((v : ℕ) + 1)) (k' := K) (abs_le.2 (by omega)) (Y_mem o)
      push_cast at this
      exact smallCombinations_mono (smallCombinations_add (X_mem o) this) (by nlinarith)) (far_fibre both far) (by
      rw [norm_coneAdd_sq, EuclideanCone.inner_smul_right, inner_comm, inner_z top,
        EuclideanCone.norm_smul, norm_z (full_left top), norm_z (full_right top)]
      push_cast
      ring) hr hr'
  have zero : condProj U (z A l θ Y) = 0 := by
    have own : Full A l θ fun o => q * N o () := full_mul ne <|
      (noise l hl).of_le_smul fun _ => rampOn_le (by linarith [l.coe_nonneg])
    have : ⟪condProj U (z A l θ Y), z A l θ Y⟫ ≤ 0 := own.inner_digitPoint_add_nonpos (V' := vec Y₁) (Z := U)
      (fresh.mono (fun _ _ e => by funext _; simp [e]) .rfl) (fun _ _ e => funext fun _ => (known e).2)
      (dependsOnVar_condProj _ _)
    rw [inner_comm, inner_condProj_self] at this
    simpa using this
  have lies : DependsOnVar (z A l θ fun o => q * X o + Y o) U :=
    dependsOnVar_digitPoint.mono fun _ _ e => funext fun _ => by simp only [vec, sum, known e]
  replace law := (law.condProj U).smul (K : ℝ≥0)⁻¹
  rw [(lies.nnreal_smul K).condProj_coneAdd (by simp [zero, EuclideanCone.inner_smul_left, inner_z top]), zero,
    zero_coneAdd, inv_smul_smul₀ (by simp; omega)] at law
  simpa only [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_cancel_left₀ (show (K : ℝ) ≠ 0 by simp; omega)] using law

theorem tails_le (hl : 0 < l) (full : Full A l θ V) {R : ℝ≥0} (hR : (2 : ℝ) ^ 21 ≤ R) :
    dist (z A l θ V) ((z A l θ V).truncate (l * R)) ≤ l * (4 * Real.exp (-(R / 8))) :=
  (full.dist_truncate_le (t := R / 8) (NNReal.coe_pos.2 hl) (fun _ => rampOn_le (by linarith [l.coe_nonneg]))
    (by simp; nlinarith [l.coe_nonneg])).trans_eq (by push_cast; ring)

end FontaineMazurTheory.Windows.Part
