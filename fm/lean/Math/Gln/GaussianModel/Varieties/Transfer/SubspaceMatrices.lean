import Gln.GaussianModel.Varieties.Transfer.Presentation
import Gln.GaussianModel.Varieties.Transfer.MatrixAction
import Gln.GaussianModel.Varieties.Transfer.SectionsOfVariety
import Gln.GaussianModel.Varieties.Transfer.Defs
noncomputable section
namespace GaussianVarieties.Transfer
open Module Matrix Filter Topology GaussianCohomology
open Fintype (linearCombination linearCombination_apply card)
variable {𝒪 K σ L Ω Ω' J : Type} [CommRing 𝒪] [IsDedekindDomain 𝒪] [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [Fintype σ] [Fintype Ω] [DecidableEq Ω] [Fintype Ω']

local notation:max A "♯" => Matrix.map A (algebraMap 𝒪 K)

theorem ker_one_sub {Y : Submodule K (Ω → K)} {e : Matrix Ω Ω 𝒪} (h : LinearMap.IsProj Y e♯.vecMulLinear) (x) : x ᵥ* (1 - e)♯ = 0 ↔ x ∈ Y := by
  simp [h.mem_iff_map_id, Matrix.map_sub, vecMul_sub, sub_eq_zero, eq_comm]

theorem Fits.near {T : Submodule K (MvPolynomial L K)} {M} {N : J → Ideal (MvPolynomial σ K)} {g n Δ} (F : Fits 𝒪 T M N g n Δ) (pos : 0 ≤ Δ) {μ : Ω → L →₀ ℕ}
    (box : T ≤ MvPolynomial.restrictSupport K (.range μ)) {e : Matrix Ω Ω 𝒪} {m : J → Matrix Ω Ω 𝒪} (he : LinearMap.IsProj (T.comap (poly K μ)) e♯.vecMulLinear)
    (hm : ∀ j, LinearMap.IsProj ((M j).comap (poly K μ)) (m j)♯.vecMulLinear) {q : J → Matrix Ω' Ω' 𝒪} (hq : Presents (algebraMap 𝒪 K) {m | m.degree = g} N q) :
    Below (3 * (n * Δ) + 1) (fun j => e * (1 - m j)) (copies (Fin n) q) ∧ Below (3 * (n * Δ) + 1) (copies (Fin n) q) fun j => e * (1 - m j) := by
  classical
  obtain @⟨V, _, _, Ψ, rfl, int, le, maps, dim, onto⟩ := F
  have ⟨s, ms, sp, h⟩ := hq
  have inj := IsFractionRing.injective 𝒪 K
  have hom (A : Type) [CommRing A] : MvPolynomial.homogeneousSubmodule σ A g = MvPolynomial.restrictSupport A {m | m.degree = g} :=
    MvPolynomial.homogeneousSubmodule_eq_finsupp_supported ..
  set S := linearCombination K fun ω => (s ω).map (algebraMap 𝒪 K)
  obtain ⟨P, key⟩ : ∃ P : Matrix Ω (V × Ω') 𝒪, ∀ {ι : Type} (X : Matrix ι Ω 𝒪) (Z : Matrix ι (V × Ω') 𝒪) j,
      (∀ i v, Ψ v (poly K μ (X♯ i)) - S (Z♯ i ⟨v, ·⟩) ∈ N j) → X * (P * copies V q j) = Z * copies V q j := by
    choose y hy eq using fun v ω => int v (.monomial (μ ω) 1)
    choose c hc using fun v ω => exists_coords sp ((hom _).le (hy v ω))
    refine ⟨of fun ω p => c p.1 ω p.2, fun X Z j k => ext fun i ⟨v, ω⟩ => inj ?_⟩
    have := ((h j).2 (X♯ i ᵥ* (of (c v))♯ - (Z♯ i ⟨v, ·⟩))).2 (by
      convert sub_mem (k i v) (combination_sub (G := of (c v)) (hc v · j) (X♯ i)) using 1
      rw [map_sub, ← sub_sub_sub_cancel_left _ _ (Ψ v (poly K μ (X♯ i)))]; simp [← eq, linearCombination_apply, S])
    rw [sub_vecMul, sub_eq_zero] at this
    rw [← Matrix.mul_assoc]
    simpa [copies, mul_apply, Fintype.sum_prod_type, one_apply, vecMul, dotProduct, -vecMul_vecMul] using congr($this ω)
  choose Y small onto using onto
  choose p hp using fun v => exists_proj 𝒪 (((Y v).restrictScalars K).comap S)
  have mS (x) : S x ∈ MvPolynomial.homogeneousSubmodule σ K g := sum_mem fun ω _ => Submodule.smul_mem _ _ ((hom _).ge (map_mem_support _ (ms ω)))
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Matrix (V × Ω') Ω 𝒪, ∀ i, poly K μ (Φ♯ i) ∈ T ∧ ∀ v j, Ψ v (poly K μ (Φ♯ i)) - S ((stack p)♯ i ⟨v, ·⟩) ∈ N j := by
    choose G mG hG using fun i : V × Ω' => onto i.1 (linearCombination 𝒪 s (p i.1 i.2)) (by rw [map_combination]; exact mS _)
      (by rw [map_combination]; have := (hp i.1).1 (Pi.single i.2 1); rwa [vecMulLinear_apply, single_one_vecMul] at this)
    choose Φ eq using fun i => (range_poly μ).ge (show G i ∈ _ from fun _ h => box (mG i) ((MvPolynomial.support_map_of_injective _ inj).ge h))
    refine ⟨Φ, fun i => ?_⟩
    rw [show poly K μ (Φ♯ i) = (G i).map (algebraMap 𝒪 K) by simp [← eq, map_combination]; rfl]
    refine ⟨mG i, fun v j => ?_⟩
    convert hG i v j; split_ifs with a
    · simp [stack, a, map_combination, S]
    · simp [stack, Ne.symm a, ← Pi.zero_def]
  have a (j) : (1 - m j) * (P * copies V q j) = P * copies V q j := by
    rw [Matrix.sub_mul, key (m j) 0 j fun i v => by simpa [← Pi.zero_def, Matrix.row] using maps j v _ ((hm j).1 (Pi.single i 1))]; simp
  have b : Φ * e = Φ := map_injective inj (Matrix.map_mul.trans (funext fun i => he.2 _ (hΦ i).1))
  have c (j) : ((copies V q j - Φ * (e * (1 - m j)) * (P * copies V q j))♯.rank : ℝ) ≤ card V * Δ := by
    rw [← Matrix.mul_assoc Φ, b, Matrix.mul_assoc, a, key Φ (stack p) j fun i v => (hΦ i).2 v j, ← one_sub_mul, Matrix.map_mul,
      show (1 - stack p)♯ = stack fun v => (1 - p v)♯ by ext ⟨a, _⟩ ⟨b, _⟩; by_cases e : a = b <;> simp [stack, one_apply, e]]
    grw [rank_mul_le_left, rank_stack, Nat.cast_sum, Finset.sum_le_sum fun v _ => (small v).trans' (Nat.cast_le.2 ?_)]
    · simp
    rw [rank_rows, LinearMap.range_eq_map]
    exact finrank_map_le (Submodule.mkQ _ ∘ₗ S) fun x _ => ⟨⟨_, mS x, rfl⟩, fun z => (ker_one_sub (hp v) x).2 (by simpa using z)⟩
  have : 0 ≤ card V * Δ := by positivity
  refine ⟨.right (q' := copies V q) ⟨e * P, fun j => ?_⟩ (.of_card (by simp)),
    .left (q' := copies V q) ⟨Φ, fun j => ⟨P * copies V q j, (small_rank K _).mono (by linarith [c j])⟩⟩ (.of_card (by simp))⟩
  obtain ⟨y, hy⟩ := (h j).1
  have := small_inverse K (y := copies V (fun _ => y) j) (by simp [copies, ← mul_kronecker_mul, hy]) (c j) ?_
  · rw [Matrix.mul_assoc e, a, ← Matrix.mul_assoc e] at this; exact ⟨_, this⟩
  rw [show (copies V q j)♯ = stack fun _ => (q j)♯ by ext; simp [copies, stack, one_apply, apply_ite (algebraMap 𝒪 K)], rank_stack, hq.rank, ← hom, rank_rows, LinearMap.range_eq_map]
  have := Submodule.finiteDimensional_of_le (box.trans (range_poly μ).ge)
  grw [finrank_map_le (W := T.map (M j).mkQ) ((M j).mkQ ∘ₗ poly K μ ∘ₗ e♯.vecMulLinear) fun x _ => ⟨⟨_, he.1 x, rfl⟩, fun z => ?_⟩, dim]
  · simp [hilb, mul_add]
  · simpa using (ker_one_sub (hm j) (x ᵥ* e♯)).2 (by simpa using z)

section
variable [Fintype L] [DecidableEq L]

def cube (w : ℕ) (p : L → Fin w) : L →₀ ℕ := Finsupp.equivFunOnFinite.symm (p ·)

theorem cube_injective {w} : (cube (L := L) w).Injective := fun _ _ e => funext fun l => Fin.ext congr($e l)

theorem range_cube {w} : (poly K (cube (L := L) w)).range = box K fun _ => w :=
  (range_poly _).trans (congrArg _ (Set.ext fun m => ⟨fun ⟨p, e⟩ l => e ▸ (p l).2, fun h => ⟨fun l => ⟨_, h l⟩, Finsupp.ext fun _ => rfl⟩⟩))

theorem jet_map' {A B : Type} [CommRing A] [CommRing B] (e : A →+* B) (n : L → ℕ) (s) : (Line.jet n s).map e = Line.jet n (s.1, e s.2.1, s.2.2) := by
  ext; simp only [Line.jet, map_apply, of_apply, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs <;> simp [one_apply, Line.rem, ← Polynomial.coeff_map, Polynomial.map_modByMonic e ((Polynomial.monic_X_sub_C _).pow _)]

theorem poly_jet {w} (s : L × K × ℝ) : poly K (cube w) ∘ₗ (Line.jet (fun _ => w) s).vecMulLinear = remOn s.1 ((.X - .C s.2.1) ^ ⌈s.2.2 * w⌉₊) ∘ₗ poly K (cube w) := by
  refine LinearMap.pi_ext' fun p => LinearMap.ext_ring ?_
  suffices poly K (cube w) (Line.jet _ s p) = remOn s.1 _ (.monomial (cube w p) 1) by simpa [Matrix.row] using this
  rw [remOn_monomial ((Polynomial.monic_X_sub_C _).pow _) (p s.1).2]
  refine (Fintype.sum_of_injective _ (Function.update_injective p s.1) _ _ (fun q n => ?_) fun q => ?_).symm
  · obtain ⟨l, a, b⟩ : ∃ l ≠ s.1, p l ≠ q l := by simpa [Function.update_eq_iff] using n
    rw [Line.jet, of_apply, Finset.prod_eq_zero (Finset.mem_univ l) (by simp [a, b]), zero_smul]
  · rw [Line.jet, of_apply, Fintype.prod_eq_single s.1 fun l n => by rw [Function.update_of_ne n]; simp [n], MvPolynomial.smul_monomial]
    congr 1
    · congr 1; ext l; by_cases e : l = s.1 <;> simp [cube, e]
    · simp [Line.rem, cube]

theorem Made.exists_term {Y : ℝ → Submodule K (MvPolynomial L K)} (h : Made 𝒪 Y) : ∀ᶠ b : ℝ in atTop, ∃ t : Term (L × 𝒪 × ℝ), ∀ w : ℕ,
    (t.eval fun s => (Line.jet (fun _ => w) s)♯.vecMulLinear).map (poly K (cube w)) = Y (w / b) := by
  induction h with
  | sup _ _ x y => filter_upwards [x, y] with b ⟨s, x⟩ ⟨t, y⟩ using ⟨s.sup t, by simp [x, y]⟩
  | inf _ _ x y => filter_upwards [x, y] with b ⟨s, x⟩ ⟨t, y⟩ using ⟨s.inf t, by simp [Submodule.map_inf _ (poly_injective cube_injective), x, y]⟩
  | leaf c l β t =>
  filter_upwards [eventually_all.2 fun l => eventually_ge_atTop (c l), eventually_ge_atTop 0] with b le pos
  refine ⟨.inf (.inter fun l => .range (l, 0, c l / b)) (.ker (l, β, t / b)), fun w => ?_⟩
  have : Nonempty L := ⟨l⟩
  have inj := poly_injective (B := K) (cube_injective (L := L) (w := w))
  simp only [Term.eval, Term.eval_inter, jet_map']
  rw [← LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 inj), poly_jet, LinearMap.ker_comp, ← Submodule.map_inf_eq_map_inf_comap, Submodule.map_iInf _ inj]
  simp only [← LinearMap.range_comp, poly_jet]
  simp only [LinearMap.range_comp, range_cube, map_zero, sub_zero, div_mul_eq_mul_div, mul_div_assoc]
  have rem (l k) (m : L →₀ ℕ) : remOn l (.X ^ k) (.monomial m (1 : K)) = if m l < k then .monomial m 1 else 0 := by
    split_ifs with lt
    · rw [monomial_split l, remOn_mul (erase_mem_free ..), remOn_apply, (Polynomial.modByMonic_eq_self_iff (by simp)).2 (by simpa), eval_along]
    · rw [remOn_eq_zero (by simp), monomial_split l, Polynomial.aeval_X_pow]; exact (pow_dvd_pow _ (by omega)).mul_left _
  refine congrArg (· ⊓ _) (le_antisymm (fun G m => mem_box.2 fun n h l => ?_) (le_iInf fun l => box_le fun m h => ⟨_, monomial_mem_box 1 fun k => (h k).trans_le ?_, by simp [rem, h]⟩))
  · refine Submodule.map_le_iff_le_comap.2 (box_le (Y := .comap _ (MvPolynomial.restrictSupport K {m | m l < _})) fun m _ => ?_) ((Submodule.mem_iInf _).1 m l) h
    rw [Submodule.mem_comap, rem]; split_ifs <;> simp [*]
  · rw [Nat.ceil_le, mul_div_left_comm]; exact mul_le_of_le_one_right (by simp) (div_le_one_of_le₀ (le k) pos)
end

namespace Action
variable {I Λ G α β : Type} [Ring Λ] [Norm Λ] [Neumann Λ] {l : Ultrafilter I} {Ω : I → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] (𝒜 : Action 𝒪 Λ l Ω)
  (big : Tendsto (fun i => card (Ω i)) l atTop)
include big

theorem mrank_le_rank [Fintype α] [Fintype β] {A : ∀ i, Matrix (α × Ω i) (β × Ω i) 𝒪} {r} (t : Tendsto (fun i => ((A i)♯.rank / card (Ω i) : ℝ)) l (𝓝 r)) :
    mrank (𝒜.blocks A) ≤ r := le_of_forall_gt_imp_ge_of_dense fun c lt => 𝒜.mrank_le ((ge_of_tendsto' t fun _ => by positivity).trans lt.le) <| by
  filter_upwards [(t.add (tendsto_one_div_atTop_nhds_zero_nat.comp big)).eventually_le_const (by simpa : _ < c), big.eventually_gt_atTop 0] with i h p
  exact (small_rank K _).mono (by rwa [Function.comp, ← add_div, div_le_iff₀ (by simpa)] at h)

theorem eval_term {x : G → ∀ i, Matrix (Ω i) (Ω i) 𝒪} (exact : ∀ {α β : Type} [Fintype α] [Fintype β] (A : Formula G α β),
      Tendsto (fun i => ((comp _ _ _ _ _ (subst (x · i) A))♯.rank / card (Ω i) : ℝ)) l (𝓝 (mrank (subst (𝒜.act <| x ·) A))))
    (t : Term G) {e : ∀ i, Matrix (Ω i) (Ω i) 𝒪} (he : ∀ i, LinearMap.IsProj (t.eval fun g => (x g i)♯.vecMulLinear) (e i)♯.vecMulLinear) :
    Λ ∙ 𝒜.act e = t.eval (right (𝒜.act <| x ·)) := by
  obtain ⟨β, γ, _, _, A, B, h⟩ := Definable.term t ()
  classical
  let m {α} (A : Formula G α γ) (i) := comp _ _ _ _ _ (subst (x · i) A)
  have blk {α} (A : Formula G α γ) : 𝒜.blocks (m A) = subst (𝒜.act <| x ·) A := ext fun a b => by
    change 𝒜.act (fun i => (A a b).elim _ _) = (A a b).elim _ _
    cases A a b; exacts [rfl, map_intCast 𝒜.act _]
  have ord {α} [Fintype α] (A : Formula G α γ) (i) : apply (fun g => (x g i)♯.vecMulLinear) A = fun v => (Function.uncurry v ᵥ* (m A i)♯).curry := by
    ext v c ω
    simp only [apply_eq, Finset.sum_apply, Function.curry, vecMul, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    cases h : A a c <;> simp [m, subst, h, vecMul, dotProduct, ← diagonal_intCast, diagonal_apply, apply_ite (algebraMap 𝒪 K), mul_comm]
  let E (i) : Matrix (Unit × Ω i) (Unit × Ω i) 𝒪 := (e i).submatrix (·.2) (·.2)
  have hE (i) : LinearMap.IsProj ((m B i)♯.vecMulLinear.range.comap (m A i)♯.vecMulLinear) (E i)♯.vecMulLinear := by
    have a (v) : v ∈ (m B i)♯.vecMulLinear.range.comap (m A i)♯.vecMulLinear ↔ (v ⟨(), ·⟩) ∈ t.eval fun g => (x g i)♯.vecMulLinear :=
      ((Equiv.curry ..).exists_congr fun _ => by simp [ord, Function.curry_injective.eq_iff]).trans (h K _ _ (Function.curry v)).symm
    have b (v) : (E i)♯.vecMulLinear v = fun p => (e i)♯.vecMulLinear (v ⟨(), ·⟩) p.2 := by ext; simp [E, vecMul, dotProduct, Fintype.sum_prod_type]
    exact ⟨fun v => (a _).2 (b v ▸ (he i).1 _), fun v m => by rw [b, (he i).2 _ ((a v).1 m)]⟩
  have inj := IsFractionRing.injective 𝒪 K
  replace h (v) := h Λ Λ (right (𝒜.act <| x ·)) v
  simp only [apply_right] at h
  refine eq_of_le_of_realDim_le ((Submodule.span_singleton_le_iff_mem ..).2 ((h fun _ => 𝒜.act e).2 ?_)) ?_
  · choose P hP using fun i => exists_proj 𝒪 (m B i)♯.vecMulLinear.range
    have fix {α} [Fintype α] {C : ∀ i, Matrix (α × Ω i) _ 𝒪} (k : ∀ i v, v ᵥ* (C i)♯ ∈ (m B i)♯.vecMulLinear.range) :
        (𝒜.blocks C).vecMulLinear.range ≤ (𝒜.blocks P).vecMulLinear.range := by
      rw [show C = fun i => C i * P i from funext fun i => eq_of_vecMul inj fun v => by simpa using ((hP i).2 _ (k i v)).symm, blocks_mul, vecMulLinear_mul]
      exact LinearMap.range_comp_le_range ..
    have := eq_of_le_of_realDim_le (fix (C := m B) fun i v => ⟨v, rfl⟩) (𝒜.mrank_le_rank (K := K) big (A := P) (r := mrank _)
      (blk B ▸ (exact B).congr fun i => by rw [rank_rows, rank_rows, (hP i).range]))
    refine blk B ▸ this.ge (fix (C := fun i => E i * m A i) (fun i v => by simpa using (hE i).1 v) ⟨1, ?_⟩)
    ext; simp [blocks_mul, blk, vecMul, dotProduct, mul_apply]; rfl
  have := 𝒜.mrank_le_rank (K := K) big (A := fun i => 1 - E i) (((exact (fromRows A B)).sub (exact B)).congr fun i => by
    have a := nullity ((m A i)♯.vecMulLinear.range ⊔ (m B i)♯.vecMulLinear.range) (m B i)♯.vecMulLinear.range.mkQ
    rw [Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq, Submodule.ker_mkQ, inf_of_le_right le_sup_right, ← range_fromRows, ← LinearMap.range_comp, ← rank_rows, ← rank_rows] at a
    have b := ((m B i)♯.vecMulLinear.range.mkQ ∘ₗ (m A i)♯.vecMulLinear).finrank_range_add_finrank_ker
    have c := (1 - E i)♯.vecMulLinear.finrank_range_add_finrank_ker
    rw [LinearMap.ker_comp, Submodule.ker_mkQ] at b
    rw [← rank_rows, Submodule.ext (p := LinearMap.ker (vecMulLinear _)) (ker_one_sub (hE i))] at c
    rw [← sub_div, show (comp _ _ _ _ _ (subst (x · i) (fromRows A B)))♯ = (fromRows (m A i)♯ (m B i)♯).reindex (Equiv.sumProdDistrib ..).symm (.refl _) by ext ⟨_ | _, _⟩ <;> rfl,
      rank_reindex, ← a]
    rw [add_right_cancel (b.trans c.symm), Nat.cast_add, add_sub_cancel_right])
  rw [blocks_sub, blocks_one, mrank_unique, subst, fromRows_map] at this
  have d := rdim_comap_range_vecMulLinear (subst (𝒜.act <| x ·) A) (subst (𝒜.act <| x ·) B)
  rw [show (subst (𝒜.act <| x ·) B).vecMulLinear.range.comap (subst (𝒜.act <| x ·) A).vecMulLinear =
    (t.eval (right (𝒜.act <| x ·))).comap (LinearEquiv.funUnique Unit Λ Λ).toLinearMap from Submodule.ext fun v => (h v).symm,
    realModuleDim_congr (LinearEquiv.ofSubmodule' ..)] at d
  have one := Neumann.add_le (1 - 𝒜.act e) (𝒜.act e)
  grw [show ‖1 - 𝒜.act e‖ ≤ _ from this] at one
  rw [d, realDim_span_singleton]; simp [subst] at one ⊢; linarith

end Action
end GaussianVarieties.Transfer
