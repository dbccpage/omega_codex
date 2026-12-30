import Gln.PCurvature.GrothendieckKatz.Basic.Defs

noncomputable section

open scoped Matrix

namespace GrothendieckKatz

namespace Coordinates

variable {k L ι : Type} [Field k] [Field L] [Algebra k L] [Fintype ι] [DecidableEq ι]

section Congruences

variable {D : Derivation k L L} {C : Subring L} {p : ℕ} {f : L}

theorem derivation_smul (D : Derivation k L L) (a b : L) : D (a • b) = D a • b + a • D b := by
  simp only [smul_eq_mul, Derivation.leibniz]
  ring

theorem iterate_prime_mul (hD : Set.MapsTo D C C) (hp : p.Prime) {a b : L} (ha : a ∈ C)
    (hb : b ∈ C) : ∃ c ∈ C, D^[p] (a * b) = a * D^[p] b + b * D^[p] a + p * c := by
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  have hsum : D^[r + 1] (a * b) =
      ∑ i ∈ Finset.range (r + 1 + 1), (r + 1).choose i • (D^[i] a * D^[r + 1 - i] b) :=
    iterate_smul (D := D) (θ := D.toLinearMap.toAddMonoidHom) (derivation_smul D) a b _
  have hterm : ∀ i ∈ Finset.range r, ∃ c ∈ C,
      (r + 1).choose (i + 1) • (D^[i + 1] a * D^[r + 1 - (i + 1)] b) = (r + 1) • c := by
    intro i hi
    obtain ⟨n, hn⟩ := hp.dvd_choose_self (k := i + 1) (by omega) (by simpa using hi)
    rw [hn, mul_smul]
    exact ⟨_, C.nsmul_mem (C.mul_mem (hD.iterate _ ha) (hD.iterate _ hb)) n, rfl⟩
  choose! c hc e using hterm
  refine ⟨_, C.sum_mem hc, ?_⟩
  rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_congr rfl e,
    ← Finset.smul_sum]
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero,
    Function.iterate_zero_apply, nsmul_eq_mul, Nat.cast_one]
  ring

theorem iterate_of_apply_eq_pow (hD : Set.MapsTo D C C) (hf : f ∈ C) {y : L} (hy : D y = f ^ p)
    {m : ℕ} (hm : 2 ≤ m) : ∃ c ∈ C, D^[m] y = p * c := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 + 1 := ⟨m - 2, by omega⟩
  refine ⟨_, hD.iterate r (C.mul_mem (C.pow_mem hf (p - 1)) (hD hf)), ?_⟩
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hy, D.leibniz_pow,
    iterate_map_nsmul, nsmul_eq_mul, smul_eq_mul]

theorem iterate_pow_smul {V : Type} [AddCommGroup V] [Module L V] (θ : V →+ V)
    (hθ : ∀ (a : L) v, θ (a • v) = D a • v + a • θ v) (hD : Set.MapsTo D C C) (W : AddSubgroup V)
    (hC : ∀ c ∈ C, ∀ w ∈ W, c • w ∈ W) (hW : Set.MapsTo θ W W) (hf : f ∈ C) {v : V} (hv : v ∈ W)
    (p m : ℕ) :
    ∃ w ∈ W, (fun u => f ^ p • θ u)^[m] v = (f ^ m) ^ p • θ^[m] v + (p : L) • w := by
  induction m with
  | zero => exact ⟨0, W.zero_mem, by simp⟩
  | succ m ih =>
    obtain ⟨w, hw, e⟩ := ih
    have hm := C.pow_mem hf m
    refine ⟨f ^ p • (((f ^ m) ^ (p - 1) * D (f ^ m)) • θ^[m] v + θ w), hC _ (C.pow_mem hf p) _
      (W.add_mem (hC _ (C.mul_mem (C.pow_mem hm _) (hD hm)) _ (hW.iterate m hv)) (hW hw)), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, map_add, hθ, hθ,
      D.leibniz_pow (f ^ m), D.map_natCast, nsmul_eq_mul, smul_eq_mul]
    module

theorem iterate_pow_smul_derivation (hD : Set.MapsTo D C C) (hf : f ∈ C) {z : L} (hz : z ∈ C)
    (p m : ℕ) : ∃ c ∈ C, (⇑(f ^ p • D))^[m] z = (f ^ m) ^ p * D^[m] z + p * c :=
  iterate_pow_smul D.toLinearMap.toAddMonoidHom (derivation_smul D) hD C.toAddSubgroup
    (fun _ hc _ hw => C.mul_mem hc hw) hD hf hz p m

theorem iterMatrix_eq_iterate (D : L → L) (A : Matrix ι ι L) (m : ℕ) :
    iterMatrix D A m = (fun M : Matrix ι ι L => M.map D + A * M)^[m] 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ← ih, iterMatrix]

theorem iterMatrix_pow_smul (hD : Set.MapsTo D C C) (hf : f ∈ C) {A : Matrix ι ι L}
    (hA : ∀ i j, A i j ∈ C) (p m : ℕ) : ∃ W : Matrix ι ι L, (∀ i j, W i j ∈ C) ∧
      iterMatrix ⇑(f ^ p • D) (f ^ p • A) m = (f ^ m) ^ p • iterMatrix D A m + (p : L) • W := by
  let θ : Matrix ι ι L →+ Matrix ι ι L :=
    D.toLinearMap.toAddMonoidHom.mapMatrix + AddMonoidHom.mulLeft A
  have hθ (M : Matrix ι ι L) : θ M = M.map D + A * M := rfl
  have leibniz (a : L) (M : Matrix ι ι L) : θ (a • M) = D a • M + a • θ M := by
    rw [hθ, hθ, Matrix.mul_smul, smul_add, ← add_assoc, add_left_inj]
    exact Matrix.ext fun i j => derivation_smul D a (M i j)
  have scale (M : Matrix ι ι L) : M.map ⇑(f ^ p • D) + f ^ p • A * M = f ^ p • θ M := by
    rw [hθ, Matrix.smul_mul, smul_add]
    rfl
  simp only [iterMatrix_eq_iterate, scale]
  exact iterate_pow_smul θ leibniz hD (C.matrix (n := ι)).toAddSubgroup
    (fun _ hc _ hM i j => C.mul_mem hc (hM i j))
    (fun _ hM i j => C.add_mem (hD (hM i j)) (C.sum_mem fun l _ => C.mul_mem (hA i l) (hM l j)))
    hf (C.matrix (n := ι)).one_mem p m

end Congruences

section Annihilator

open Polynomial

variable (R : Type) {B : Type} [CommRing R] [CommRing B] [Algebra R B]

def AnnihilatesDifferentials (s : Set B) (f : B) : Prop :=
  ∀ (N : Type) [AddCommGroup N] [Module B N] [Module R N] (δ : Derivation R B N),
    (∀ y ∈ s, δ y = 0) → ∀ z, f • δ z = 0

theorem derivation_aeval_adjoin {N : Type} [AddCommGroup N] [Module B N] [Module R N]
    {δ : Derivation R B N} {s : Set B} (hs : ∀ y ∈ s, δ y = 0) (z : B)
    (Q : (Algebra.adjoin R s)[X]) : δ (aeval z Q) = aeval z (derivative Q) • δ z := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ, add_smul]
  | monomial n a =>
    have ha : δ (algebraMap _ B a) = 0 := Derivation.eqOn_adjoin (D1 := δ) (D2 := 0) hs a.2
    rw [derivative_monomial, aeval_monomial, aeval_monomial, δ.leibniz, δ.leibniz_pow, ha,
      map_mul, map_natCast]
    module

theorem exists_annihilatesDifferentials [IsDomain B] [CharZero B] [Algebra.FiniteType R B]
    {s : Set B} (hs : ∀ z : B, IsAlgebraic (Algebra.adjoin R s) z) :
    ∃ f : B, f ≠ 0 ∧ AnnihilatesDifferentials R s f := by
  have := (algebraMap (Algebra.adjoin R s) B).charZero
  choose Q hQ hQ' using fun z : B =>
    exists_simple_root (R := Algebra.adjoin R s) Subtype.val_injective (hs z)
  obtain ⟨t, ht⟩ := ‹Algebra.FiniteType R B›.out
  refine ⟨∏ z ∈ t, aeval z (derivative (Q z)), Finset.prod_ne_zero_iff.2 fun z _ => hQ' z,
    fun N _ _ _ δ hδ z => ?_⟩
  have hz := Algebra.eq_top_iff.1 ht z
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun z : B => aeval z (derivative (Q z))) hz
    rw [hc, mul_comm, mul_smul, ← derivation_aeval_adjoin R hδ, hQ, δ.map_zero, smul_zero]
  | algebraMap r => rw [δ.map_algebraMap, smul_zero]
  | add a b _ _ ha hb => rw [map_add, smul_add, ha, hb, add_zero]
  | mul a b _ _ ha hb =>
    rw [δ.leibniz]
    linear_combination (norm := module) a • hb + b • ha

end Annihilator

namespace AnnihilatesDifferentials

variable {R : Type} [CommRing R] [Algebra R k] [Algebra R L] [IsScalarTower R k L]
  {B : Subalgebra R L} {s : Set B} {f : B} {D : Derivation k L L}

theorem exists_mul_eq (hf : AnnihilatesDifferentials R s f) (T : Module.End k L) (q : L)
    (hT : ∀ a ∈ B, ∀ b ∈ B, ∃ c ∈ B, T (a * b) = a * T b + b * T a + q * c)
    (hs : ∀ y ∈ s, ∃ c ∈ B, T y = q * c) (z : L) (hz : z ∈ B) : ∃ c ∈ B, f * T z = q * c := by
  let π := (Submodule.span B {q}).mkQ
  have hπ (y : L) : π y = 0 ↔ ∃ c ∈ B, y = q * c := by
    refine (Submodule.Quotient.mk_eq_zero _).trans (Submodule.mem_span_singleton.trans ⟨?_, ?_⟩)
    · rintro ⟨c, rfl⟩
      exact ⟨c, c.2, mul_comm (c : L) q⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c, hc⟩, mul_comm c q⟩
  have leibniz (a b : B) : π (T (a * b)) = π (a * T b + b * T a) := by
    obtain ⟨c, hc, e⟩ := hT a a.2 b b.2
    rw [e, map_add π _ (q * c), (hπ _).2 ⟨c, hc, rfl⟩, add_zero]
  let δ : Derivation R B (L ⧸ Submodule.span B {q}) :=
    .mk' (π.restrictScalars R ∘ₗ T.restrictScalars R ∘ₗ B.val.toLinearMap) leibniz
  exact (hπ _).1 (hf _ δ (fun y hy => (hπ _).2 (hs y hy)) ⟨z, hz⟩)

theorem mapsTo_pow_smul (hf : AnnihilatesDifferentials R s f) (hD : ∀ y ∈ s, D y = 0 ∨ D y = 1)
    {m : ℕ} (hm : m ≠ 0) : Set.MapsTo ⇑((f : L) ^ m • D) B B := by
  intro z hz
  obtain ⟨c, hc, e⟩ : ∃ c ∈ B, f * D z = 1 * c :=
    hf.exists_mul_eq D.toLinearMap 1 (fun a _ b _ => ⟨0, B.zero_mem, by simp⟩)
      (fun y hy => ⟨D y, by rcases hD y hy with h | h <;> simp [h], (one_mul _).symm⟩) z hz
  rw [Derivation.smul_apply, smul_eq_mul, ← pow_sub_one_mul hm, mul_assoc, e, one_mul]
  exact B.mul_mem (B.pow_mem f.2 _) hc

theorem mul_iterate_pow_smul (hf : AnnihilatesDifferentials R s f)
    (hD : ∀ y ∈ s, D y = 0 ∨ D y = 1) {p : ℕ} (hp : p.Prime) {z : L} (hz : z ∈ B) :
    ∃ c ∈ B, f * (⇑((f : L) ^ p • D))^[p] z = p * c := by
  have hB : Set.MapsTo ⇑((f : L) ^ p • D) B.toSubring B.toSubring :=
    hf.mapsTo_pow_smul hD hp.ne_zero
  have key := hf.exists_mul_eq (((f : L) ^ p • D).toLinearMap ^ p) (p : L)
  simp only [Module.End.pow_apply] at key
  refine key (fun a ha b hb => iterate_prime_mul hB hp ha hb) (fun y hy => ?_) z hz
  rcases hD y hy with h | h
  · exact iterate_of_apply_eq_pow (f := 0) hB B.zero_mem (by simp [h, hp.ne_zero]) hp.two_le
  · exact iterate_of_apply_eq_pow (f := (f : L)) hB f.2 (by simp [h]) hp.two_le

theorem iterate_sq_pow_smul (hf : AnnihilatesDifferentials R s f)
    (hD : ∀ y ∈ s, D y = 0 ∨ D y = 1) {p : ℕ} (hp : p.Prime) {z : L} (hz : z ∈ B) :
    ∃ c ∈ B, (⇑(((f : L) ^ 2) ^ p • D))^[p] z = p * c := by
  obtain ⟨b, hb, eb⟩ := hf.mul_iterate_pow_smul hD hp hz
  obtain ⟨c, hc, ec⟩ := iterate_pow_smul_derivation (C := B.toSubring) (f := (f : L))
    (hf.mapsTo_pow_smul hD hp.ne_zero) f.2 (z := z) hz p p
  refine ⟨(f : L) ^ (p * p - 1) * b + c, B.add_mem (B.mul_mem (B.pow_mem f.2 _) hb) hc, ?_⟩
  rw [sq, mul_pow, mul_smul, ec, ← pow_mul, ← pow_sub_one_mul (mul_ne_zero hp.ne_zero hp.ne_zero),
    mul_assoc, eb]
  ring

end AnnihilatesDifferentials

theorem flat_of_faithfulSMul (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [FaithfulSMul R K] : Module.Flat R K := by
  let _ := FractionRing.liftAlgebra R K
  exact Module.Flat.trans R (FractionRing R) K

theorem algebraicIndependent_coe (𝓜 : Model k L) {σ : Type} {y : σ → 𝓜.B}
    (hy : AlgebraicIndependent 𝓜.R y) : AlgebraicIndependent k fun i => (y i : L) := by
  have := flat_of_faithfulSMul 𝓜.R k
  have hinj := 𝓜.injective.comp (Module.Flat.lTensor_preserves_injective_linearMap (M := k)
    (MvPolynomial.aeval (R := 𝓜.R) y).toLinearMap hy)
  rw [algebraicIndependent_iff_injective_aeval,
    ← EquivLike.injective_comp (MvPolynomial.algebraTensorAlgEquiv (σ := σ) 𝓜.R k)]
  refine (congrArg Function.Injective (funext fun t => ?_)).mpr hinj
  simp only [Function.comp_apply]
  induction t with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a P =>
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, map_smul, MvPolynomial.aeval_map_algebraMap]
    exact congrArg (a • ·) (MvPolynomial.comp_aeval_apply (f := y) 𝓜.B.val P).symm

theorem exists_isTranscendenceBasis_coe [Algebra.EssFiniteType k L] (𝓜 : Model k L) :
    ∃ (d : ℕ) (x : Fin d → 𝓜.B), IsTranscendenceBasis k fun i => (x i : L) := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k (𝓜.B : Set L)) L := ⟨fun a => by
    obtain ⟨s, hs, hu, ha⟩ := 𝓜.fraction a
    exact .of_mul hu.mem_nonZeroDivisors
      (isAlgebraic_algebraMap (R := Algebra.adjoin k (𝓜.B : Set L)) ⟨s, hs⟩)
      (isAlgebraic_algebraMap (R := Algebra.adjoin k (𝓜.B : Set L)) ⟨s * a, ha⟩)⟩
  obtain ⟨t, hB, ht⟩ := exists_isTranscendenceBasis_subset (R := k) (𝓜.B : Set L)
  have := finite_of_isTranscendenceBasis ht
  obtain ⟨d, ⟨e⟩⟩ := Finite.exists_equiv_fin t
  exact ⟨d, fun i => ⟨e.symm i, hB (e.symm i).2⟩, ht.comp_equiv e.symm⟩

theorem isAlgebraic_adjoin (𝓜 : Model k L) {σ : Type} {x : σ → 𝓜.B}
    (hx : IsTranscendenceBasis k fun i => (x i : L)) (z : 𝓜.B) :
    IsAlgebraic (Algebra.adjoin 𝓜.R (Set.range x)) z := by
  by_contra hz
  have hR : AlgebraicIndependent 𝓜.R x :=
    .of_comp 𝓜.B.val (hx.1.restrictScalars (R := 𝓜.R) Subtype.val_injective)
  refine (hx.1.option_iff_transcendental (z : L)).1 ?_ (hx.isAlgebraic.isAlgebraic _)
  convert algebraicIndependent_coe 𝓜 ((hR.option_iff_transcendental z).2 hz) using 1
  funext o
  cases o <;> rfl

theorem exists_subset_adjoin (𝓜 : Model k L) :
    ∃ u : Finset L, (𝓜.B : Set L) ⊆ Algebra.adjoin ℤ (u : Set L) := by
  have := 𝓜.smooth
  have hB : Algebra.FiniteType ℤ 𝓜.B :=
    .trans (S := 𝓜.R) ((Subalgebra.fg_iff_finiteType _).1 𝓜.fg) inferInstance
  obtain ⟨u, hu⟩ := hB.out.map (𝓜.B.val.restrictScalars ℤ)
  refine ⟨u, fun z hz => ?_⟩
  rw [hu]
  exact ⟨⟨z, hz⟩, Algebra.mem_top, rfl⟩

theorem linearForm_mem {C : Subalgebra ℤ L} {ℓ : Matrix ι ι L →ₗ[L] L}
    (hℓ : ∀ i j, ℓ (Matrix.single i j 1) ∈ C) (M : Matrix ι ι L) (hM : ∀ i j, M i j ∈ C) :
    ℓ M ∈ C := by
  rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine C.sum_mem fun i _ => C.sum_mem fun j _ => ?_
  rw [← mul_one (M i j), ← smul_eq_mul, ← Matrix.smul_single, map_smul]
  exact C.mul_mem (hM i j) (hℓ i j)

theorem powersIn_of_pow_smul [CharZero k] [Algebra.EssFiniteType k L] (𝓜 : Model k L)
    {D : Derivation k L L} {A : Matrix ι ι L} {𝔥 : Set (Matrix ι ι L)} {g : L} (hg : g ≠ 0) (p₀ : ℕ)
    (h : ∀ p ≥ p₀, p.Prime → ∃ N ∈ 𝔥, ∀ i j, ∃ b ∈ 𝓜.B,
      iterMatrix ⇑(g ^ p • D) (g ^ p • A) p i j = N i j + p * b) : PowersIn D A 𝔥 := by
  intro ℓ hℓ
  obtain ⟨d, x, hx⟩ := exists_basis k L
  obtain ⟨u, hu⟩ := exists_subset_adjoin 𝓜
  obtain ⟨C, hC, hsub, hD⟩ := exists_stable hx D (((u.finite_toSet.insert g).insert g⁻¹).union
    ((Set.finite_range fun t : ι × ι => A t.1 t.2).union
      (Set.finite_range fun t : ι × ι => ℓ (Matrix.single t.1 t.2 1))))
  simp only [Set.union_subset_iff, Set.insert_subset_iff, Set.range_subset_iff, Prod.forall,
    SetLike.mem_coe] at hsub
  obtain ⟨⟨hinv, hgC, huC⟩, hAC, hℓC⟩ := hsub
  refine ⟨C, p₀, hC, fun p hle hp => ?_⟩
  obtain ⟨N, hN, hb⟩ := h p hle hp
  choose b hb eb using hb
  obtain ⟨W, hW, eW⟩ := iterMatrix_pow_smul (D := D) (C := C.toSubring) (f := g) hD hgC hAC p p
  have e : (g ^ p) ^ p • iterMatrix D A p + (p : L) • W = N + (p : L) • Matrix.of b :=
    eW.symm.trans (Matrix.ext eb)
  refine ⟨(g⁻¹ ^ p) ^ p * ℓ (Matrix.of b - W), C.mul_mem (C.pow_mem (C.pow_mem hinv p) p)
    (linearForm_mem hℓC _ fun i j => C.sub_mem (Algebra.adjoin_le huC (hu (hb i j))) (hW i j)), ?_⟩
  have eℓ := congrArg ℓ e
  simp only [map_add, map_smul, hℓ N hN, smul_eq_mul] at eℓ
  rw [inv_pow, inv_pow, mul_left_comm, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (pow_ne_zero _ hg)),
    map_sub]
  linear_combination eℓ

end Coordinates

variable {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem MatrixPCurvaturesIn.exists_coordinates {A : Derivation k L L → Matrix ι ι L}
    {𝔥 : Set (Matrix ι ι L)} (h : MatrixPCurvaturesIn A 𝔥) (hA : IsConnection A) :
    ∃ (d : ℕ) (x : Fin d → L) (D : Fin d → Derivation k L L), IsTranscendenceBasis k x ∧
      IsDual x D ∧ ∀ i, PowersIn (D i) (A (D i)) 𝔥 := by
  obtain ⟨𝓜, -, p₀, h⟩ := h
  have := 𝓜.smooth
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨d, x, hx⟩ := Coordinates.exists_isTranscendenceBasis_coe 𝓜
  obtain ⟨D, hD⟩ := exists_dual hx
  obtain ⟨f, hf₀, hf⟩ :=
    Coordinates.exists_annihilatesDifferentials 𝓜.R (Coordinates.isAlgebraic_adjoin 𝓜 hx)
  refine ⟨d, _, D, hx, hD, fun i => Coordinates.powersIn_of_pow_smul 𝓜 (g := (f : L) ^ 2)
    (by simpa using hf₀) p₀ fun p hle hp => ?_⟩
  have hi : ∀ y ∈ Set.range x, D i y = 0 ∨ D i y = 1 := by
    rintro _ ⟨j, rfl⟩
    exact (ite_eq_or_eq (i = j) (1 : L) 0).symm.imp (hD i j).trans (hD i j).trans
  have hB := hf.mapsTo_pow_smul hi (mul_ne_zero two_ne_zero hp.ne_zero)
  rw [pow_mul] at hB
  have hA₀ : A 0 = 0 := by simpa using hA.smul 0 0
  have hN := h p hle hp _ 0 hB (fun _ _ => 𝓜.B.zero_mem) fun z hz => by
    simpa only [Derivation.zero_apply, zero_add, SetLike.mem_coe] using
      hf.iterate_sq_pow_smul hi hp hz
  rwa [hA₀, sub_zero, hA.smul] at hN

end GrothendieckKatz
