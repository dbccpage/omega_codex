import Gln.Motives.WeilConjectures.Classical.Points

open Asymptotics Classical Filter FiniteField Module Pointwise Submodule TensorProduct

universe u
namespace Weil

variable {F : Type u} [Field F] {d N : ℕ} {E : ℕ → IntermediateField F (AlgebraicClosure F)}
  [∀ i, Fintype (E i)] (hE : Tendsto (fun i ↦ finrank F (E i)) atTop atTop)
local notation:max "#" i:max => Fintype.card (E i)
local notation "κ" => AlgebraicClosure F
local notation "dim " W:max => finrank F ↥W
local notation:max R "[t]" => MvPolynomial (Fin d) R

namespace LangWeil
open Algebra.TensorProduct

variable {S T A V : Type u} [CommRing S] [Algebra F S] [CommRing T] [Algebra F T] [CommRing A]
  [Algebra F A]

section
variable [AddCommGroup V] [Module F V] (ρ : V →ₗ[F] S) (B C : Submodule F S)
  [Module.Finite F B] [Module.Finite F C]

instance instFiniteSubtypeMemSubmoduleHMul : Module.Finite F ↥(B * C) := .of_fg (.mul .of_finite .of_finite)

theorem finrank_sup_map_add (W : Submodule F V) [Module.Finite F W] :
    dim (B ⊔ W.map ρ) + dim (W ⊓ B.comap ρ) = dim B + dim W := by
  have left := ((B.mkQ ∘ₗ ρ).domRestrict W).finrank_range_add_finrank_ker
  have right := (B.mkQ.domRestrict (B ⊔ W.map ρ)).finrank_range_add_finrank_ker
  rw [← finrank_map_subtype_eq _ (LinearMap.ker _), LinearMap.range_domRestrict,
    LinearMap.ker_domRestrict, map_comap_subtype] at left right
  rw [LinearMap.ker_comp, ker_mkQ, Submodule.map_comp] at left
  rw [ker_mkQ, inf_eq_right.2 le_sup_left, Submodule.map_sup, mkQ_map_self, bot_sup_eq] at right
  omega

theorem exists_finrank_mul_le [Finite V] [Nontrivial V] :
    ∃ U ≠ ⊥,
      dim (.map ρ U * (C * B)) * finrank F V ≤ dim (ρ.range * B) * dim (ρ.range * C) := by
  let rate (W : Submodule F V) : ℝ := dim (W.map ρ * B) / dim W
  obtain ⟨U, ne, min⟩ := {U | U ≠ ⊥}.exists_min_image rate (Set.toFinite _) ⟨⊤, top_ne_bot⟩
  set X := U.map ρ
  set K := rate U
  have attained : K * dim U = dim (X * B) := div_mul_cancel₀ _ (by simpa)
  have least (W : Submodule F V) : K * dim W ≤ dim (W.map ρ * B) := by
    obtain rfl | ne := eq_or_ne W ⊥
    · simp
    · exact mul_le_of_le_div₀ (by simp) (by simp) (min W ne)
  have slow : dim (C * X * B) ≤ K * dim (C * X) := by
    induction C, (.of_finite : C.FG) using fg_sup_span_induction with
    | bot =>
      rw [Submodule.bot_mul, Submodule.bot_mul]
      simp
    | sup C c fg ih =>
      have := Module.Finite.of_fg fg
      set T := C * X
      let μ := LinearMap.mulLeft F c
      let W := U ⊓ T.comap (μ ∘ₗ ρ)
      have sub : W.map ρ * B ≤ X * B ⊓ (T * B).comap μ :=
        mul_le.2 <| Set.forall_mem_image.2 fun u hu b hb ↦ ⟨mul_mem_mul ⟨u, hu.1, rfl⟩ hb, by
          simpa [μ, mul_assoc] using mul_mem_mul (M := T) hu.2 hb⟩
      have exact : dim (T ⊔ X.map μ) + dim W = dim T + dim U :=
        U.map_comp ρ μ ▸ finrank_sup_map_add ..
      have upper : dim (T * B ⊔ c • (X * B)) + dim (W.map ρ * B) ≤ dim (T * B) + dim (X * B) :=
        (add_le_add_right (finrank_mono sub) _).trans_eq (finrank_sup_map_add μ ..)
      rw [Submodule.sup_mul, Submodule.sup_mul, span_singleton_mul, smul_mul_assoc]
      rify at exact upper
      linarith! [ih, least W, congr(K * $exact)]
  use U, ne
  rify
  grw [mul_left_comm, ← mul_assoc, slow, mul_right_comm, ← finrank_top, least, Submodule.map_top,
    mul_comm _ C, ← finrank_mono (mul_le_mul_right LinearMap.map_le_range C)]

end

variable [Algebra (MvPolynomial (Fin d) F) S] [IsScalarTower F (MvPolynomial (Fin d) F) S]
  [Algebra (MvPolynomial (Fin d) F) T] [IsScalarTower F (MvPolynomial (Fin d) F) T] {D D' : ℕ}
  (b : Basis (Fin D) (MvPolynomial (Fin d) F) S) (b' : Basis (Fin D') (MvPolynomial (Fin d) F) T)
  (p q : S →ₐ[MvPolynomial (Fin d) F] T)

local notation "β" => Basis.smulTower (MvPolynomial.basisMonomials _ F) b

section Box
open MvPolynomial

noncomputable abbrev box (N : ℕ) : Submodule F S :=
  span F (β '' (Finset.univ.finsupp fun _ ↦ .range N) ×ˢ .univ)

instance : Module.Finite F (box b N) := .span_of_finite _ (Set.toFinite _)

theorem finrank_box : dim (box b N) = D * N ^ d := by
  rw [box, Set.image_eq_range, finrank_span_eq_card (Basis.linearIndepOn ..)]
  simp [mul_comm]

theorem eventually_mem_box (s : S) : ∀ᶠ c in atTop, s ∈ box b c := by
  simp [Basis.mem_span_image, Set.subset_def, Finset.mem_finsupp_iff, -eventually_atTop,
    -Finsupp.mem_support_iff, -Prod.forall, eventually_gt_atTop]

noncomputable abbrev pair (x y : S →ₐ[F] A) (k m : ℕ) : Submodule F A :=
  (box b k).map x.toLinearMap * (box b m).map y.toLinearMap

theorem card_le {M : Type u} {x y : S →ₐ[F] M → κ} (distinct : (fun m s ↦ x s m).Injective)
    {R P : ℕ} (hR : 1 < R) (hP : 1 < P) (hy : ∀ s, x s ^ R = y s)
    (hx : ∀ c : F[t], y (algebraMap _ S c) ^ P = x (algebraMap _ S c)) :
    Nat.card M ≤ dim (pair b x y R P) := by
  let ρ := productMap x y
  have top : ρ.toLinearMap.range ≤ pair b x y R P := by
    rw [LinearMap.range_le_iff_comap, eq_top_iff_forall_basis_mem ((β).tensorProduct β)]
    rintro ⟨⟨a, j⟩, a', k⟩
    induction h : a.degree + a'.degree using Nat.strong_induction_on generalizing a a' with | h n ih
    by_cases! ha : ∃ μ, R ≤ a μ
    ·
      obtain ⟨μ, a, rfl⟩ := ha.imp fun _ ↦ exists_add_of_le ∘ Finsupp.single_le_iff.2
      simpa [ρ, monomial_single_add, Algebra.smul_def, hy, mul_assoc, mul_left_comm] using
        ih _ (by simpa +arith [← h] using hR) a (.single μ 1 + a') rfl
    by_cases! ha' : ∃ μ, P ≤ a' μ
    ·
      obtain ⟨μ, a', rfl⟩ := ha'.imp fun _ ↦ exists_add_of_le ∘ Finsupp.single_le_iff.2
      simpa [ρ, monomial_single_add, Algebra.smul_def, hx, mul_assoc, mul_left_comm] using
        ih _ (by simpa +arith [← h] using hP) (.single μ 1 + a) a' rfl
    rw [Basis.tensorProduct_apply]
    refine mul_mem_mul ⟨_, subset_span ⟨_, ?_, rfl⟩, rfl⟩ ⟨_, subset_span ⟨_, ?_, rfl⟩, rfl⟩
    · simp [Finset.mem_finsupp_iff, ha]
    · simp [Finset.mem_finsupp_iff, ha']
  have : Module.Finite F ρ.range := finiteDimensional_of_le top
  have injective : (fun m ↦ (Pi.evalAlgHom F _ m).comp ρ.range.val).Injective :=
    fun _ _ eq ↦ distinct <| by simpa [ρ] using congr(fun s ↦ $eq (ρ.rangeRestrict (s ⊗ₜ 1)))
  grw [Nat.card_le_card_of_injective _ injective, card_algHom_le_finrank]
  exact finrank_mono top

theorem eventually_pow_mul_le : ∀ᶠ c in atTop, ∀ l n N,
    (box b l).map (p.restrictScalars F).toLinearMap ^ n * box b' N ≤ box b' (N + n * (l + c)) := by
  filter_upwards [eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
    eventually_mem_box b' (p (b i) * b' j)] with c hc l n N
  induction n with
  | zero => simp
  | succ n ih =>
    grw [pow_succ', mul_assoc, ih, map_span, span_mul_span, span_le]
    rintro _ ⟨_, ⟨_, ⟨⟨a, i⟩, ha, rfl⟩, rfl⟩, _, ⟨⟨a', j⟩, ha', rfl⟩, rfl⟩
    let τ := DistribSMul.toLinearMap F T (monomial (a' + a) (1 : F))
    suffices τ (p (b i) * b' j) ∈ box b' _ by simpa [τ, smul_smul]
    refine mapsTo_span (Set.forall_mem_image.2 fun (s, k) hs ↦
      ⟨(a' + a + s, k), ?_, by simp [τ, smul_smul]⟩) (hc i j)
    suffices ∀ μ, a' μ + a μ + s μ < N + (n + 1) * (l + c) by simpa [Finset.mem_finsupp_iff]
    grind [Finset.mem_finsupp_iff]

include b' in
theorem eventually_finrank_le : ∀ᶠ c in atTop, ∀ l, ∀ P > 0,
    ∀ ⦃A : Type u⦄ [CommRing A] [Algebra F A] (z : T →ₐ[F] A) {x y : S →ₐ[F] A},
      (∀ s, z (p s) ^ P = x s) → (∀ s, z (q s) = y s) →
        dim (pair b x y l P) ≤ D' * (P * (l + c)) ^ d := by
  obtain ⟨e, hp, hq, one⟩ := ((eventually_pow_mul_le b b' p).and <|
    (eventually_pow_mul_le b b' q).and (eventually_mem_box b' 1)).exists
  filter_upwards [eventually_gt_atTop (3 * e)] with c hc l P hP A _ _ z x y hx hy
  let N := e + 1 * (P + e) + P * (l + e)
  have inside : pair b x y l P ≤ (box b' N).map z.toLinearMap := by
    grw [← hp, ← hq, ← one_le.2 one, mul_one, Submodule.map_mul, pair]
    gcongr <;> exact map_le_iff_le_comap.2 fun u hu ↦
      ⟨_, pow_mem_pow _ (mem_map_of_mem hu) _, by simp [hx, hy]⟩
  have size : N ≤ P * (l + c) := by
    unfold N
    nlinarith
  grw [finrank_mono inside, finrank_map_le, finrank_box, size]

end Box

open Polynomial

variable (θ : PowerBasis (MvPolynomial (Fin d) F) S)

theorem exists_fibre {h : F[t]} {τ : F[t] →ₐ[F] κ} (hτ : τ h ≠ 0)
    (dvd : aeval θ.gen (minpoly F[t] θ.gen).derivative ∣ algebraMap _ S h) :
    ∃ x : Fin θ.dim → S →ₐ[F] κ, x.Injective ∧ ∀ j c, x j (algebraMap _ S c) = τ c := by
  algebraize [τ.toRingHom]
  have simple (z : κ) (root : aeval z (minpoly _ θ.gen) = 0) :
      aeval z (minpoly _ θ.gen).derivative ≠ 0 :=
    θ.lift_aeval z root _ ▸ ne_zero_of_dvd_ne_zero (by simpa) (map_dvd (θ.lift z root) dvd)
  have separable : ((minpoly _ θ.gen).map (algebraMap _ κ)).Separable :=
    (isCoprime_iff_aeval_ne_zero_of_isAlgClosed _ κ ..).2 <| by
      simpa [← imp_iff_not_or] using simple
  let e : (S →ₐ[F[t]] κ) ≃ Fin θ.dim := θ.liftEquiv'.trans <|
    Finset.equivFinOfCardEq (s := ⟨_, nodup_roots separable⟩) <| by
      simp [IsAlgClosed.card_roots_eq_natDegree, minpoly.monic θ.isIntegral_gen]
  exact ⟨_, (AlgHom.restrictScalars_injective F).comp e.symm.injective,
    fun j ↦ (e.symm j).commutes⟩

theorem eventually_mul_pow_lt {a a' : ℝ} (lt : a < a') (c d : ℕ) :
    ∀ᶠ x : ℕ in atTop, a * (x + c : ℕ) ^ d < a' * x ^ d := by
  have limit := ((tendsto_natCast_div_add_atTop (c : ℝ)).pow d).const_mul a'
  filter_upwards [limit.eventually_const_lt (by simpa), eventually_gt_atTop 0] with x lt pos
  simpa [field, div_pow] using lt

variable [Fintype F] {ε : ℝ} (hε : 0 < ε)
include hε hE

variable [IsDomain S] {w : S}
  (ne : w * aeval θ.gen (minpoly (MvPolynomial (Fin d) F) θ.gen).derivative ≠ 0)

include ne in
theorem eventually_exists_points :
    ∀ᶠ i in atTop, ∃ M : Set (S →ₐ[F] κ), (θ.dim - ε) * #i ^ d ≤ M.ncard ∧
      ∀ x ∈ M, x w ≠ 0 ∧ ∀ c : F[t], x (algebraMap _ S c) ∈ E i := by
  have := θ.finite
  obtain ⟨h, nonzero, dvd⟩ : ∃ h ≠ 0, _ ∣ algebraMap F[t] S h :=
    (IsAlgebraic.of_finite _ _).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ne)
  replace hE := ((tendsto_pow_atTop_atTop_of_one_lt Fintype.one_lt_card).comp hE).congr
    fun _ ↦ card_eq_pow_finrank.symm
  filter_upwards [hE.eventually ((tendsto_const_div_atTop_nhds_zero_nat
    (θ.dim * h.totalDegree : ℝ)).eventually_le_const hε)] with i small
  let j := (E i).val
  let Z : Finset (Fin d → E i) := {τ | h.aeval τ = 0}
  choose x injective hx using fun τ : ↥Zᶜ ↦ exists_fibre θ (τ := j.comp (MvPolynomial.aeval τ.1))
    (by simpa [Z] using τ.2) (dvd_of_mul_left_dvd dvd)
  have distinct : x.uncurry.Injective := by
    intro (τ, _) (τ', _) eq
    obtain rfl : τ = τ' := by
      ext μ
      simpa [hx, j] using congr($eq (algebraMap F[t] S (.X μ)))
    simpa using injective τ eq
  have zeros : (Z.card / #i ^ d : ℚ≥0) ≤ h.totalDegree / #i := by
    have map_ne : h.map (algebraMap F (E i)) ≠ 0 := by
      simpa [MvPolynomial.ext_iff, h.coeff_map] using nonzero
    simpa [Z, h.aeval_def, MvPolynomial.totalDegree,
      h.support_map_of_injective (RingHom.injective _)] using
      MvPolynomial.schwartz_zippel_totalDegree map_ne .univ
  rify at zeros
  refine ⟨.range x.uncurry, ?_, Set.forall_mem_range.2 fun (τ, _) ↦ ⟨?_, ?_⟩⟩
  ·
    rw [Set.ncard_range_of_injective distinct]
    calc _ ≤ (θ.dim - θ.dim * (Z.card / #i ^ d) : ℝ) * #i ^ d := by grw [zeros, mul_div, small]
      _ = (#i ^ d - Z.card) * θ.dim := by field
      _ = Nat.card (↥Zᶜ × Fin θ.dim) := by simp [Nat.cast_sub (by simpa using Z.card_le_univ)]
  ·
    exact ne_zero_of_dvd_ne_zero (by simpa [hx, Z] using τ.2) (map_dvd _ (dvd_of_mul_right_dvd dvd))
  ·
    simp [hx, j]

variable [IsDomain (S ⊗[F] S)]

omit hE [IsDomain S] in
theorem eventually_finrank_mul_le {l : ℕ} (pos : 0 < D * l ^ d) :
    ∀ᶠ m in atTop, ∀ᶠ k in atTop, ∀ ⦃A : Type u⦄ [CommRing A] [Algebra F A] (x y : S →ₐ[F] A),
      (dim (pair b x y k m) - ε * m ^ d * k ^ d) * (D * l ^ d) ^ 2 ≤
        dim (pair b x y k l) * dim (pair b x y l m) := by
  obtain ⟨e, add⟩ : ∃ e, ∀ N, box b l * box b N ≤ box b (N + e) :=
    (eventually_pow_mul_le b b (.id ..)).exists.elim fun c add ↦ ⟨l + c, by simpa using add l 1⟩
  rw [← map_add_atTop_eq_nat e]
  simp_rw [eventually_map]
  filter_upwards [eventually_mul_pow_lt (sub_lt_self (D ^ 2 : ℝ) hε) e d] with m large
  filter_upwards [eventually_mul_pow_lt large e d] with k large A _ _ x y
  let ρ := productMap x y
  let B : ℕ → ℕ → Submodule F (S ⊗[F] S) := pair b includeLeft includeRight
  have map_B k m : (B k m).map ρ.toLinearMap = pair b x y k m := by
    simp [B, ρ, Submodule.map_mul, ↓← Submodule.map_comp, ↓← AlgHom.comp_toLinearMap]
  have tmul :
      (LinearMap.mul F _).compl₁₂ includeLeft.toLinearMap includeRight.toLinearMap = mk F S S := by
    ext
    simp
  have dim_B k m : dim (B k m) = D * k ^ d * (D * m ^ d) := by
    rw [show B k m = _ from mul_eq_map₂, map₂_map_map, tmul, ← range_mapIncl,
      LinearMap.finrank_range_of_inj (Flat.tensorProduct_mapIncl_injective_of_left ..)]
    simp [finrank_box]
  have : Nontrivial (B l l) := nontrivial_of_finrank_pos (dim_B l l ▸ mul_pos pos pos)
  have : Finite (B l l) := finite_of_finite F
  obtain ⟨U, ne, small⟩ := exists_finrank_mul_le (ρ.toLinearMap.domRestrict (B l l))
    ((box b m).map y.toLinearMap) ((box b k).map x.toLinearMap)
  set W := _ * pair b x y k m
  replace small : dim W * dim (B l l) ≤
      dim (pair b x y (k + e) l) * dim (pair b x y l (m + e)) := by
    grw [small, LinearMap.range_domRestrict, map_B, mul_comm]
    gcongr <;> apply finrank_mono
    · grw [mul_right_comm, ← Submodule.map_mul, add]
    · grw [mul_assoc, ← Submodule.map_mul, add]
  obtain ⟨v, hv, ne⟩ := U.ne_bot_iff.1 ne
  let Z := B (k + e) (m + e)
  have inside : B l l * B k m ≤ Z := by
    grw [mul_mul_mul_comm, ← Submodule.map_mul, ← Submodule.map_mul, add, add]
  let τ : B k m →ₗ[F] ↥(Z ⊓ W.comap ρ.toLinearMap) :=
    (LinearMap.mulLeft F v.1).restrict fun s hs ↦ ⟨inside (mul_mem_mul v.2 hs), mem_comap.2 <|
      Set.mem_of_eq_of_mem (map_mul ρ ..) (mul_mem_mul ⟨v, hv, rfl⟩ (map_B k m ▸ ⟨s, hs, rfl⟩))⟩
  have most : dim (pair b x y (k + e) (m + e)) + dim (B k m) ≤ dim W + dim Z := by
    rw [← finrank_sup_map_add ρ.toLinearMap W, map_B]
    exact add_le_add (finrank_mono le_sup_right) <| τ.finrank_le_finrank_of_injective
      fun _ _ eq ↦ Subtype.ext (mul_left_cancel₀ (coe_eq_zero.ne.2 ne) congr($eq))
  rify [Z, dim_B] at small large most ⊢
  linear_combination small + (D * l ^ d) ^ 2 * (most + large.le)

include b b' in
theorem eventually_ncard_le {n : ℕ} (rank : D' = D * n) :
    ∀ᶠ i in atTop, ∀ M : Set (S →ₐ[F] κ),
      (∀ a ∈ M, ∃ z : T →ₐ[F] κ, z ∘ p = a ∧ z ∘ q = a ^ #i) →
        M.ncard ≤ (n + ε) * #i ^ d := by
  replace hε := half_pos hε
  obtain ⟨c, low, high⟩ :=
    ((eventually_finrank_le b b (.id ..) (.id ..)).and (eventually_finrank_le b b' p q)).exists
  obtain ⟨l, large, pos⟩ := ((eventually_mul_pow_lt (lt_add_of_pos_right ↑n hε) c (d * 2)).and
    (eventually_gt_atTop 0)).exists
  replace pos : 0 < D * l ^ d := by simp [b.index_nonempty.some.pos, pos]
  have powers := tendsto_pow_atTop_atTop_of_one_lt (Fintype.one_lt_card (α := F))
  obtain ⟨k, hP, triangle⟩ := (powers.eventually <|
    (eventually_gt_atTop 1).and (eventually_finrank_mul_le b hε pos)).exists
  filter_upwards [hE.eventually ((tendsto_sub_atTop_nat k).eventually <| powers.eventually <|
    (eventually_gt_atTop 1).and triangle), hE.eventually_ge_atTop k] with i ⟨hR, triangle⟩ le M hM
  set P := Fintype.card F ^ k
  set R := Fintype.card F ^ (_ - k)
  have card : #i = P * R := card_eq_pow_finrank.trans (pow_mul_pow_sub _ le).symm
  choose z hp hq using fun a : M ↦ by simpa [funext_iff] using hM a a.2
  let φ := frobeniusAlgHom F κ ^ k
  let x := AlgHom.pi fun a : M ↦ φ.comp a.1
  let y := (AlgHom.pi z).comp (q.restrictScalars F)
  have hx s : AlgHom.pi z (p s) ^ P = x s := by simp [x, φ, P, hp, coe_frobeniusAlgHom, funext_iff]
  have hy s : x s ^ R = y s := by simp [← hx, y, hp, hq, card, pow_mul, funext_iff]
  have points : Nat.card M ≤ dim (pair b x y R P) := card_le b
    (φ.injective.comp_left.comp <| DFunLike.coe_injective.comp Subtype.val_injective) hR hP hy
    (by simp [← hx, y])
  replace high : dim (pair b x y l P) ≤ D' * (P * (l + c)) ^ d := high l P hP.pos _ hx fun _ ↦ rfl
  replace low : dim (pair b x y R l) ≤ D * (R * (l + c)) ^ d := by
    rw [pair, mul_comm]
    exact low l R hR.pos x hy fun _ ↦ rfl
  specialize triangle x y
  grw [high, low, ← points] at triangle
  refine le_of_mul_le_mul_right ?_ (pow_pos (Nat.cast_pos.2 pos) 2)
  rify [mul_pow, pow_mul, card, rank, Nat.card_coe_set_eq] at triangle large ⊢
  linear_combination triangle + D ^ 2 * P ^ d * R ^ d * large.le

omit hε in
include ne in
theorem isEquivalent_card [Algebra S A] [IsScalarTower F S A] [IsLocalization.Away w A]
    [∀ i, Finite (A →ₐ[F] E i)] :
    (fun i ↦ (Nat.card (A →ₐ[F] E i) : ℝ)) ~[atTop] fun i ↦ #i ^ d := by
  refine .of_bound fun ε hε ↦ ?_
  replace hε := half_pos hε
  let r := minpolyDiv F[t] θ.gen
  let p : S →ₐ[F[t]] AdjoinRoot r := θ.lift (.root r) <| by
    rw [← aeval_map_algebraMap S, ← minpolyDiv_spec]
    simp [r]
  let b' := θ.basis.smulTower (AdjoinRoot.powerBasisAux' (minpolyDiv_monic θ.isIntegral_gen))
  filter_upwards [eventually_ncard_le hE θ.basis θ.basis (.id ..) (.id ..) hε (mul_one _).symm,
    eventually_ncard_le hE θ.basis (b'.reindex finProdFinEquiv) p (AdjoinRoot.ofAlgHom ..) hε rfl,
    eventually_exists_points hE θ hε ne] with i bound_fixed bound_moved ⟨M, le_ncard, hM⟩
  let j := (E i).val
  let U := Set.range fun ψ : A →ₐ[F] E i ↦ j.comp (ψ.comp (IsScalarTower.toAlgHom F S A))
  have card_U : U.ncard = Nat.card (A →ₐ[F] E i) := Set.ncard_range_of_injective fun _ _ ↦
    IsLocalization.algHom_ext (.powers w) ∘ (AlgHom.cancel_left j.injective).1
  have fixed_le : U.ncard ≤ (1 + ε / 2) * #i ^ d := by
    simpa using bound_fixed U fun x ⟨_, eq⟩ ↦ ⟨x, by simp [← eq, funext_iff, ← map_pow j, pow_card]⟩
  have moved_le : (M \ U).ncard ≤ (θ.dim - 1 + ε / 2) * #i ^ d := by
    refine (bound_moved (M \ U) ?_).trans_eq (by simp [natDegree_minpolyDiv, θ.dim_pos])
    rintro x ⟨hx, notMem⟩
    algebraize [(x.comp (IsScalarTower.toAlgHom F F[t] S)).toRingHom]
    let x' : S →ₐ[F[t]] κ := ⟨x, fun _ ↦ rfl⟩
    let φ := frobeniusAlgHom (E i) κ
    let y : S →ₐ[F[t]] κ := ⟨φ.toRingHom.comp x, (φ.commutes ⟨_, (hM x hx).2 ·⟩)⟩
    suffices root : r.eval₂ y (x' θ.gen) = 0 from
      let z := AdjoinRoot.liftAlgHom r y _ root
      have comp_eq : z.comp p = x' := θ.algHom_ext (by simp [z, p])
      ⟨z.restrictScalars F, congr($comp_eq), funext fun _ ↦ AdjoinRoot.lift_of root⟩
    refine (eval₂_minpolyDiv_self ..).trans (if_neg fun h ↦ notMem ?_)
    have mem (s : S) : x s ∈ E i :=
      splits_X_pow_nat_card_sub_X.mem_subfield_of_isRoot (E i).toSubfield
        (X_pow_card_sub_X_ne_zero _ Finite.one_lt_card)
        (by simpa [sub_eq_zero] using! congr($(θ.algHom_ext h) s))
    obtain ⟨ψ, rfl⟩ : ∃ ψ, j.comp ψ = x := ⟨x.codRestrict _ mem, rfl⟩
    exact ⟨IsLocalization.Away.liftAlgHom w (by simpa using (hM _ hx).1), AlgHom.ext (by simp)⟩
  grw [M.ncard_le_ncard_sdiff_add_ncard U, Nat.cast_add, moved_le] at le_ncard
  suffices |(U.ncard : ℝ) - #i ^ d| ≤ ε * #i ^ d by simpa [← card_U]
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

end LangWeil

open AlgebraicGeometry CategoryTheory Polynomial LangWeil

variable [Finite F] {X : Over (Spec (.of F))} [GeometricallyIrreducible X.hom] (U : Chart X d)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
instance (K : Type u) [Field K] [Algebra F K] : IsDomain (K ⊗[F] U.A) := by
  have := Algebra.Etale.isReduced K[t] (K[t] ⊗[F[t]] U.A)
  have : IsReduced (K ⊗[F] U.A) := isReduced_of_injective _
    (Algebra.IsPushout.cancelBaseChangeAlg F K F[t] K[t] U.A).symm.injective
  have := Set.range_nonempty_iff_nonempty.1 U.nonempty
  have irreducible := U.π.w ▸ (inferInstance : GeometricallyIrreducible (U.π.left ≫ X.hom))
  exact (affine_isIntegral_iff _).1 <| isIntegral_of_irreducibleSpace_of_isReduced _ (H :=
    irreducible.1 _ _ _ ((CommRingCat.isPushout_tensorProduct F K U.A).op.map Scheme.Spec))

instance : IsDomain U.A := (Algebra.TensorProduct.lid F U.A).symm.toMulEquiv.isDomain

instance (i) : Finite (U.A →ₐ[F] E i) := .of_injective _ U.P.comp_val_injective

include hE

theorem Chart.isEquivalent_ncard :
    (fun i ↦ ((Set.range (U.π.map (E := E i))).ncard : ℝ)) ~[atTop] fun i ↦ #i ^ d := by
  simp_rw [Set.ncard_range_of_injective U.π.map_injective]
  obtain ⟨P⟩ := U.etale.1
  have := Fintype.ofFinite F
  let S := Algebra.adjoin F[t] {P.x}
  have integral : _root_.IsIntegral F[t] P.x := ⟨P.f, P.monic_f, P.hasMap.1⟩
  let w : S := ⟨aeval P.x P.g, aeval_mem_adjoin_singleton _ _⟩
  choose numerator _ fraction using P.exists_mul_aeval_x_g_pow_eq_aeval_x
  have : IsLocalization.Away w U.A :=
    .mk w P.hasMap.2 (⟨_, ⟨_, aeval_mem_adjoin_singleton _ _⟩, fraction ·⟩) (by simp)
  have := Free.of_divisionRing F S
  have : IsDomain (S ⊗[F] S) := (map_injective_of_flat_flat _ _ (IsFractionRing.injective ..)
    Subtype.val_injective).isDomain
      (Algebra.TensorProduct.map (Algebra.algHom F S (FractionRing S)) (S.val.restrictScalars F))
  have derivative_ne : aeval P.x (minpoly F[t] P.x).derivative ≠ 0 := fun zero ↦ by
    obtain ⟨_, factor⟩ := minpoly.isIntegrallyClosed_dvd integral P.hasMap.1
    simpa [factor, zero] using P.hasMap.isUnit_derivative_f.ne_zero
  refine isEquivalent_card (w := w) hE (Algebra.adjoin.powerBasis' integral) ?_
  rw [← Algebra.adjoin.powerBasis'_minpoly_gen]
  simp [w, Subtype.ext_iff, P.hasMap.2.ne_zero, derivative_ne]

variable (d X) in
theorem isEquivalent_card_points [SmoothOfRelativeDimension d X.hom] [QuasiCompact X.hom] :
    (fun i ↦ (Nat.card (Points X (E i)) : ℝ)) ~[atTop] fun i ↦ #i ^ d := by
  have := GeometricallyIrreducible.irreducibleSpace_of_subsingleton X.hom
  obtain ⟨n, U, cover⟩ := exists_finite_charts X d
  obtain ⟨W, -, le⟩ := exists_chart d <| iInter_mem.2 fun p ↦ genericPoint_specializes _
    ((U p).π.left.opensRange.2.mem_nhds (U p).nonempty.some_mem)
  have count_W := W.isEquivalent_ncard hE
  refine .triangle ((IsBigO.of_norm_le fun i ↦ ?_).trans_isLittleO (.fun_sum (s := .univ)
    fun p _ ↦ ((U p).isEquivalent_ncard hE).triangle (.symm count_W))) count_W
  have union : ⋃ p, .range (U p).π.map = (.univ : Set (Points X (E i))) := by
    simp [Set.ext_iff, cover]
  rw [← Set.ncard_univ, ← Set.cast_ncard_sdiff (by simp) (union ▸ Set.toFinite _), ← union]
  grw [Set.iUnion_sdiff, Real.norm_natCast, Set.ncard_iUnion_le_of_fintype, Nat.cast_sum]
  gcongr with p
  refine (Set.cast_ncard_sdiff (Set.range_subset_iff.2 fun _ ↦ ?_) (Set.toFinite _)).le
  exact (U p).π.exists_map_eq fun _ _ ↦ Set.subset_iInter_iff.1 le p ⟨_, rfl⟩

end Weil
