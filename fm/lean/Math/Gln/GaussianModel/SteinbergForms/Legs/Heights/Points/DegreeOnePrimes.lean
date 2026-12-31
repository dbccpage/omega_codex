import Gln.GaussianModel.SteinbergForms.Legs.Points.Defs
import Gln.GaussianModel.SteinbergForms.Legs.Places.AlgebraicIntegerPrimes
import Gln.GaussianModel.SteinbergForms.Legs.Heights.IntegralFormalGroup

noncomputable section
namespace SteinbergForms.Legs.Heights
open NumberField Abelian CM Matrix Filter
open GaussianFoundations.Ideles (Place pnorm)
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem eventually_lt (N : ℕ) : ∀ᶠ P in Prime.large, N < P.p.1 := (Prime.tendsto_large.eventually_gt_atTop N).mono fun _ => Nat.cast_lt.1

theorem exists_of_large {R : Prime → Prop} (h : ∀ᶠ P in Prime.large, R P) : ∃ N : ℕ, ∀ P : Prime, N < P.p.1 → R P :=
  ((eventually_cofinite.1 (eventually_comap.1 h)).image (·.1)).bddAbove.imp fun _ k P l => by_contra fun n => l.not_ge (k ⟨P.p, fun h => n (h P rfl), rfl⟩)

theorem norm_le_of_mem {v : Place K} {x : 𝓞 K} (h : x ∈ v.asIdeal) : ‖algebraMap K (v.adicCompletion K) x‖ ≤ (pnorm v : ℝ)⁻¹ := by
  rw [← GaussianFoundations.Ideles.norm_uniformiser]
  refine (FinitePlace.norm_embedding_int K v x).trans_le (le_of_le_of_eq ?_ (FinitePlace.norm_embedding_int K v (GaussianFoundations.Ideles.uniformiser v)).symm)
  rw [GaussianFoundations.Ideles.intValuation_uniformiser]
  exact (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone ((v.intValuation_le_pow_iff_mem x 1).2 (by simpa))

theorem eventually_under_inj (i : K →+* Qbar) : ∀ᶠ P in Prime.large, pnorm (P.under i) = P.p → ∀ j, P.under j = P.under i → j = i := by
  filter_upwards [Prime.eventually_eq K] with P h deg j e
  refine h j i fun x => ?_
  have := (P.under i).asIdeal.finiteQuotientOfFreeOfNeBot (P.under i).ne_bot
  let _ := Fintype.ofFinite (𝓞 K ⧸ (P.under i).asIdeal)
  obtain ⟨k, m⟩ := (ZMod.ringEquivOfPrime (𝓞 K ⧸ (P.under i).asIdeal) P.p.2 (Fintype.card_eq_nat_card.trans deg)).surjective.comp ZMod.intCast_surjective (Ideal.Quotient.mk _ x)
  have m : x - k ∈ (P.under i).asIdeal := Ideal.Quotient.eq.1 (by simpa using m.symm)
  have m' : x - k ∈ (P.under j).asIdeal := e ▸ m
  simpa using sub_mem ((P.mem_under j).1 m') ((P.mem_under i).1 m)

theorem eventually_idempotent (i : K →+* Qbar) : ∀ᶠ P in Prime.large, ∀ j : ℕ, ∃ e : 𝓞 K, 1 - e ∈ (P.under i).asIdeal ∧
    (P.p.1 : 𝓞 K) ^ j ∣ e * (1 - e) ∧ ∀ x ∈ (P.under i).asIdeal, (P.p.1 : 𝓞 K) ∣ e * x := by
  let _ := FractionRing.liftAlgebra ℤ (FractionRing (𝓞 K))
  filter_upwards [(Prime.tendsto_under i).eventually (Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))).eventually_cofinite_notMem] with P h j
  have := Fact.mk P.p.2
  obtain ⟨I, fac⟩ : (P.under i).asIdeal ∣ .span {(P.p.1 : 𝓞 K)} := by simpa using P.mem
  obtain ⟨a, x, b, y, e⟩ := Ideal.isCoprime_iff_exists.1 (Ideal.isCoprime_iff_gcd.2 (((P.under i).irreducible.gcd_eq_one_iff (y := I)).2 fun d => h (by
    simpa using pow_sub_one_dvd_differentIdeal ℤ (p := .span {(P.p.1 : ℤ)}) (P.under i).asIdeal 2 (by simpa using P.p.2.ne_zero)
      (by simpa [Ideal.map_span, fac, sq] using mul_dvd_mul_left (P.under i).asIdeal d))))
  have key {z} (m : z ∈ (P.under i).asIdeal) : (P.p.1 : 𝓞 K) ∣ z * b := Ideal.mem_span_singleton.1 (fac ▸ Ideal.mul_mem_mul m y)
  obtain ⟨u, v, e⟩ := IsCoprime.pow (m := j + 1) (n := j + 1) (show IsCoprime a b from ⟨1, 1, by simpa⟩)
  refine ⟨v * b ^ (j + 1), ?_⟩
  rw [← eq_sub_of_add_eq e]
  exact ⟨Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ x _ j.succ_pos), (pow_dvd_pow_of_dvd (key x) j).trans ⟨u * v * a * b, by ring⟩,
    fun z m => (key m).trans ⟨v * b ^ j, by ring⟩⟩

variable [Datum]

def matrixRepAtInfinitePlace (w : InfinitePlace F) : D →+* Mat Qbar := (embeddingQbar w).mapMatrix.comp (matM : D →ₐ[F] _).toRingHom
def embeddingAtInfinitePlace (w : InfinitePlace F) : F →+* Qbar := (embeddingQbar w).comp (algebraMap F M)

@[simp] theorem matrixRepAtInfinitePlace_place : matrixRepAtInfinitePlace place = algebraicMatrixRep := rfl
@[simp] theorem embeddingAtInfinitePlace_place : embeddingAtInfinitePlace place = baseFieldEmbedding₂ := rfl

theorem matrixRepAtInfinitePlace_algebraMap (w a) : matrixRepAtInfinitePlace w (algebraMap F D a) = algebraMap _ _ (embeddingAtInfinitePlace w a) := by
  ext i j; by_cases h : i = j <;> simp [matrixRepAtInfinitePlace, embeddingAtInfinitePlace, algebraMap_matrix_apply, h]

theorem embeddingAtInfinitePlace_injective : Function.Injective embeddingAtInfinitePlace := fun v w e => InfinitePlace.ext _ _ fun a => by
  simpa [embeddingAtInfinitePlace, complexEmbeddingOver_algebraMap, InfinitePlace.norm_embedding_eq] using congr(‖toC ($e a)‖)

theorem embeddingAtInfinitePlace_imag (v w) : embeddingAtInfinitePlace v imag = embeddingAtInfinitePlace w imag := by
  simpa [type_empty, embeddingAtInfinitePlace] using congr($(type_quad (v, 0) (w, 0)) ⟨_, IntermediateField.mem_adjoin_simple_self ℚ (algebraMap F M imag)⟩)

def block (B : InfinitePlace F → Mat Qbar) : Matrix Ix Ix Qbar := .of fun k l => if k.1.1 = l.1.1 ∧ k.2 = l.2 then B k.1.1 l.1.2 k.1.2 else 0

theorem axes_eq (B) : axes B = block fun w => if w = place then B else 1 := rfl

theorem block_mul (B B') : block B * block B' = block fun w => B' w * B w := by
  ext ⟨⟨w, j⟩, i⟩ ⟨⟨w', j'⟩, i'⟩
  rw [mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_eq_single w fun _ h => by simp [block, h.symm]]
  by_cases a : w = w' <;> by_cases b : i = i' <;> simp [block, a, b, mul_apply, mul_comm]

theorem block_diagonal (d : Col → Qbar) : (block fun w => diagonal fun j => d (w, j)) = diagonal (d ·.1) := by
  ext ⟨⟨w, j⟩, i⟩ ⟨⟨w', j'⟩, i'⟩; simp only [block, of_apply, diagonal_apply]; grind

@[simp] theorem block_one : (block fun _ => 1) = 1 := by simpa using block_diagonal 1

theorem mat_mulHom (g) : (mulHom ∅ 1 g (.inl rfl)).mat = block (matrixRepAtInfinitePlace · g) := by
  ext ⟨k, i⟩ ⟨l, j⟩; by_cases h : i = j <;> simp [mulHom, block, matrixRepAtInfinitePlace, h, eq_comm]

theorem exists_eigenline [Algebra F K] (f : K →ₐ[F] D) {w} {σ : K →+* Qbar} (h : σ.comp (algebraMap F K) = embeddingAtInfinitePlace w) :
    ∃ v ≠ 0, ∀ x, v ᵥ* matrixRepAtInfinitePlace w (f x) = σ x • v := by
  obtain ⟨θ, top⟩ : ∃ θ : K, Algebra.adjoin F {θ} = ⊤ := ⟨_, (Field.powerBasisOfFiniteOfSeparable F K).adjoin_gen_eq_top⟩
  have root : (baseReducedCharpoly (f θ)).aeval θ = 0 := ((matrixRepAtInfinitePlace w).comp f.toRingHom).injective <| by
    have := (matrixRepAtInfinitePlace w (f θ)).aeval_self_charpoly
    rw [charpoly_eq_map_reducedCharpoly_base _ _ (matrixRepAtInfinitePlace_algebraMap w)] at this
    rw [map_zero, ← this]; exact Polynomial.map_aeval_eq_aeval_map (by ext1; simp [matrixRepAtInfinitePlace_algebraMap]) ..
  obtain ⟨v, z, e⟩ := (exists_vecMul_eq_zero_iff (M := scalar _ (σ θ) - matrixRepAtInfinitePlace w (f θ))).2 (by
    rw [← eval_charpoly, charpoly_eq_map_reducedCharpoly_base _ _ (matrixRepAtInfinitePlace_algebraMap w), ← h, Polynomial.eval_map, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, root, map_zero])
  refine ⟨v, z, fun x => ?_⟩
  induction (top.ge trivial : x ∈ _) using Algebra.adjoin_induction with
  | mem x m => rw [vecMul_sub, sub_eq_zero] at e; rw [m, ← e]; ext; simp [mul_comm]
  | algebraMap a => rw [f.commutes, matrixRepAtInfinitePlace_algebraMap, ← h, Algebra.algebraMap_eq_smul_one, vecMul_smul, vecMul_one]; rfl
  | add _ _ _ _ a b => simp [vecMul_add, a, b, add_smul]
  | mul _ _ _ _ a b => simp only [map_mul, ← vecMul_vecMul, a, smul_vecMul, b, mul_smul]

theorem emb_algebraMap (x : CM.Special) : x.emb.comp (algebraMap F x.K) = baseFieldEmbedding₂ := RingHom.ext fun a =>
  smul_left_injective Qbar ((linearIndependent_rows_of_isUnit x.frame.isUnit).ne_zero 0) <| (x.eigen _).symm.trans <| by
    rw [AlgHom.commutes, ← matrixRepAtInfinitePlace_place, matrixRepAtInfinitePlace_algebraMap, Algebra.algebraMap_eq_smul_one, vecMul_smul, vecMul_one]; rfl

structure Eigenframe (s : Set Col) (x : CM.Special) (σ : x.K →+* Qbar) (B : Matrix Ix Ix Qbar) (χ : Col → x.K →+* Qbar) : Prop where
  eq_iff (c) : χ c = σ ↔ c = column
  hom (m) : ∃ φ : (point s).Hom (point s), (∀ a, φ.map a = a * x.incl m) ∧ φ.mat * B = B * diagonal fun k => χ k.1 m

theorem eigenframe_std (s) : Eigenframe s .std (type s column) (axes 1) (type s) := by
  refine ⟨fun _ => (type_injective s).eq_iff, fun m => ⟨⟨(action s).act m, diagonal fun k => type s k.1 m, fun a => funext fun k => ?_⟩, action_act s m, by simp⟩⟩
  rw [(action s).emb_act, diagonal_map (map_zero _), mulVec_diagonal, action_type]

theorem exists_eigenframe (x : CM.Special) : ∃ B χ, Eigenframe ∅ x x.emb B χ ∧ B.mulVec.Injective ∧ (∀ k l, l.1 = column → B k l = axes x.frame k l) ∧
    ∀ c, (χ c).comp (algebraMap F x.K) = embeddingAtInfinitePlace c.1 := by
  have (w : InfinitePlace F) : ∃ χ : Fin n → x.K →+* Qbar, χ.Injective ∧ (∀ j, (χ j).comp (algebraMap F x.K) = embeddingAtInfinitePlace w) ∧ (w = place → χ 0 = x.emb) := by
    let _ := (embeddingAtInfinitePlace w).toAlgebra
    let e := (Fintype.equivFinOfCardEq ((AlgHom.card F x.K Qbar).trans x.finrank_eq)).symm
    obtain ⟨σ, h⟩ : ∃ σ : x.K →ₐ[F] Qbar, w = place → σ = x.emb := if h : w = place then ⟨⟨x.emb, fun a => by subst h; exact congr($(emb_algebraMap x) a)⟩, fun _ => rfl⟩
      else ⟨e 0, (absurd · h)⟩
    exact ⟨fun j => Equiv.swap (e 0) σ (e j), AlgHom.coe_ringHom_injective.comp (e.trans (.swap (e 0) σ)).injective, fun _ => AlgHom.comp_algebraMap _, by simpa⟩
  choose χ inj res first using this
  have (w : InfinitePlace F) (j : Fin n) : ∃ v ≠ 0, (∀ m, v ᵥ* matrixRepAtInfinitePlace w (x.incl m) = χ w j m • v) ∧ ((w, j) = column → v = x.frame.1 0) := by
    by_cases h : (w, j) = column
    · cases h; exact ⟨_, (linearIndependent_rows_of_isUnit x.frame.isUnit).ne_zero 0, first _ rfl ▸ x.eigen, fun _ => rfl⟩
    simpa only [h, false_imp_iff, and_true] using exists_eigenline x.incl (res w j)
  choose v z eigen long using this
  refine ⟨block (of <| v ·), χ.uncurry, ⟨fun ⟨w, j⟩ => ⟨fun e => ?_, fun e => e ▸ first _ rfl⟩, fun m => ⟨mulHom ∅ 1 (x.incl m) (.inl rfl), by simp, ?_⟩⟩, ?_, ?_, fun _ => res ..⟩
  · obtain rfl : w = place := embeddingAtInfinitePlace_injective ((res w j).symm.trans (.trans congr(($e).comp _) (emb_algebraMap x)))
    exact Prod.ext rfl (inj _ (e.trans (first _ rfl).symm))
  · rw [mat_mulHom, ← block_diagonal (χ.uncurry · m), block_mul, block_mul]; congr 1; ext w i j; rw [diagonal_mul]; exact congrFun (eigen w i m) j
  · have (w : InfinitePlace F) : IsUnit (of (v w)).det := by
      obtain ⟨θ, h⟩ : ∃ θ : x.K, Function.Injective fun σ : x.K →+* Qbar => σ θ :=
        ⟨_, fun σ τ e => RingHom.ext fun a => congr($((Field.powerBasisOfFiniteOfSeparable ℚ x.K).algHom_ext (f := σ.toRatAlgHom) (g := τ.toRatAlgHom) e) a)⟩
      rw [← isUnit_iff_isUnit_det, ← linearIndependent_rows_iff_isUnit]
      exact Module.End.eigenvectors_linearIndependent' (matrixRepAtInfinitePlace w (x.incl θ)).vecMulLinear _ (h.comp (inj w)) _ fun j => ⟨Module.End.mem_eigenspace_iff.2 (eigen w j θ), z w j⟩
    exact Function.LeftInverse.injective (g := (block fun w => (of (v w))⁻¹).mulVec) fun y => by simp only [mulVec_mulVec, block_mul, mul_nonsing_inv _ (this _), block_one, one_mulVec]
  intro k l e
  simp +contextual [block, axes, e, long]

end SteinbergForms.Legs.Heights
