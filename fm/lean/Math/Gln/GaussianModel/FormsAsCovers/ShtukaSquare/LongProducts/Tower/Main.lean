import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.Tower.CubeRulings
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.RatioField

noncomputable section

namespace FormsAsCovers.Blur.Long
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Variety Grand.Count Filter Topology QuaternionForms FormsAsCovers.Blur.True
open scoped Pointwise

variable {K F σ α : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] {d : ℕ} {X : Tower K F late σ d} {t : σ → ℚ} {D : σ → ℝ} {Λ : ℝ} {M B : Set (UltraPower F late)}

theorem exists_unit_near (x : F) : ∃ u, IsUnit u ∧ ‖u - x‖ ≤ 1 - ‖x‖ := by
  obtain ⟨_, ⟨u, rfl⟩, e⟩ := exists_unit_regular x
  exact ⟨u⁻¹.1, Units.isUnit _, by linarith [show ‖x * u * (u⁻¹.1 - x)‖ = 0 by simp [mul_sub, e], rank_sylvester (x * u) (u⁻¹.1 - x), e ▸ rank_mul_le_left (x * u) x]⟩

theorem exists_product [Fintype α] [DecidableEq α] {N : α → Set F} (f : ∀ j, (N j).Finite) (a) : ∃ M, IsProduct N a M ∧ M.Finite := by
  obtain ⟨s, rfl⟩ : ∃ s : Multiset α, (s.count ·) = a := ⟨(Finsupp.equivFunOnFinite.symm a).toMultiset, by simp⟩
  induction s using Multiset.induction with
  | empty => exact ⟨1, .one, Set.finite_one⟩
  | cons j s h =>
    obtain ⟨M, h, m⟩ := h
    have := m.to_subtype
    have := (f j).to_subtype
    obtain ⟨g, a⟩ := exists_apart_copy ((↑) : N j → F) ((↑) : M → F)
    refine ⟨_, ?_, ((f j).image (g • ·)).mul m⟩
    convert h.mul j g fun x i y o => ((a.apply ⟨x, i⟩).symm.apply ⟨y, o⟩).symm
    simp [Multiset.count_cons, Pi.single_apply]

theorem Volumes.inter_prod {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I} {𝒰 : Ultrafilter I} {hull W 𝓑} (𝓥 : Volumes k 𝒰 hull W 𝓑 d) [Fintype α] {N : α → I → Sys Ω} (m : ∀ j, N j ∈ 𝓑)
    (a : α → ℕ) (n L) : 𝓥.inter (.replicate n (∏ j, N j ^ a j) + L) = ∑ f : Fin n → α, 𝓥.inter (List.ofFn (N ∘ f) + L) * ∏ j, (a (f j) : ℝ) := by
  have one (s : Finset α) L : 𝓥.inter ((∏ j ∈ s, N j ^ a j) ::ₘ L) = ∑ j ∈ s, a j * 𝓥.inter (N j ::ₘ L) := by
    induction s using Finset.cons_induction with
    | empty => simpa using 𝓥.pow 𝓥.pad 0 L
    | cons j s _ e => rw [Finset.prod_cons, 𝓥.mul (pow_mem (m j) _) (prod_mem fun j _ => pow_mem (m j) _), 𝓥.pow (m j), e, Finset.sum_cons]
  induction n generalizing L with
  | zero => simp
  | succ n e =>
    rw [Multiset.replicate_succ, Multiset.cons_add, one, ← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Multiset.add_cons, e, Finset.mul_sum]
    simp [Fin.prod_univ_succ, ← Multiset.cons_coe, Function.comp_def, mul_left_comm]

namespace Systems
variable (𝓣 : Systems X) {N Z : Fam 𝓣.k late} {C : ℕ → Set F}

def Row (N : Fam 𝓣.k late) (M : Set (UltraPower F late)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (s : ι → ℕ → F), .range (fun j => .mk late (s j)) = M ∧ ∀ n, 𝓣.IsSpannedBy (N.1 n) (.range (s · n))

theorem exists_row (h : IsRow X M) : ∃ N, 𝓣.Row N M := by
  have := h.finite.fintype
  have (f : M) : ∃ s, UltraPower.mk late s = f.1 ∧ (IsUnit f.1 → ∀ n, IsUnit (s n)) := by
    obtain ⟨s, e⟩ := UltraPower.mk_surjective late f.1
    by_cases i : IsUnit f.1
    · choose u unit near using fun n => exists_unit_near (s n)
      refine ⟨u, ?_, fun _ => unit⟩
      have := le_of_tendsto_of_tendsto' (UltraPower.tendsto_rank late (u - s)) ((UltraPower.tendsto_rank late s).const_sub 1) near
      rwa [map_sub, e, isUnit_iff_rank.1 i, sub_self, norm_le_zero_iff, sub_eq_zero] at this
    · exact ⟨s, e, (absurd · i)⟩
  choose s e u using this
  obtain ⟨f, m, i⟩ := h.unit
  choose N o _ using fun n => 𝓣.exists_of (Set.finite_range (s · n)) ⟨_, ⟨⟨f, m⟩, rfl⟩, u _ i n⟩
  exact ⟨⟨N, .of_forall fun n => (o n).over⟩, M, ‹_›, s, by simp [e], o⟩

variable {𝓣}

theorem row_product [Fintype α] [DecidableEq α] {R : α → Set (UltraPower F late)} {a} {N : α → Fam 𝓣.k late} (r : ∀ j : α, 𝓣.Row (N j) (R j)) (h : IsProduct R a M) : 𝓣.Row (∏ j, N j ^ a j) M := by
  induction h with
  | one => exact ⟨Unit, inferInstance, fun _ => 1, by simp [Set.singleton_one], fun _ => by simpa [Set.singleton_one] using .one⟩
  | mul j g _ apart e =>
    obtain ⟨ι, _, s, eq, o⟩ := r j
    obtain ⟨κ, _, t, rfl, o'⟩ := e
    obtain ⟨τ, a⟩ := exists_apart_copy s t
    replace a i k : τ • s i ⫫ t k := ((a.apply i).symm.apply k).symm
    obtain ⟨π, e, e'⟩ := Apart.exists_glue (x := fun i => UltraPower.mk late (τ • s i)) (y := fun k => UltraPower.mk late (t k)) (g := g * τ⁻¹) (h := 1)
      (pi_apart.2 fun i => .symm (pi_apart.2 fun k => UltraPower.mk_apart _ (UltraPower.mk_apart _ (a i k)).symm))
      (pi_apart.2 fun i => .symm (pi_apart.2 fun k => by simpa [mul_smul] using (apart _ (eq.le ⟨i, rfl⟩) _ ⟨k, rfl⟩).symm))
    refine ⟨ι × κ, inferInstance, fun p => π • (τ • s p.1 * t p.2), ?_, fun n => ?_⟩
    · have out (g : 𝔖) (s : ℕ → F) : UltraPower.mk late (g • s) = g • UltraPower.mk late s := (UltraPower.smul_mk ..).symm
      simp only [funext_iff, Pi.smul_apply, one_smul, out, mul_smul, inv_smul_smul] at e e'
      simp only [out, map_mul, smul_mul', e, e', ← eq, ← Set.range_comp, ← Set.image2_mul, Set.image2_range, Function.comp]
    convert (((o n).copy τ).mul (o' n) (Set.forall_mem_image.2 (Set.forall_mem_range.2 fun i => Set.forall_mem_range.2 fun k => (((a i k).apply n).symm.apply n).symm))).copy π using 1
    · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, Pi.single_apply, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, ite_true]; exact mul_comm ..
    · simp only [← Set.range_comp, ← Set.image2_mul, Set.image2_range]; rfl

theorem ncard_range_le [Fintype α] (s : α → F) : (Set.range s).ncard ≤ Nat.card α := Finite.card_range_le s

variable [NeZero d] [Nonempty σ] [Serves K F]

namespace Row
variable (r : 𝓣.Row N M) (p : Pos t) (l : 0 < Λ)
include r p l

theorem hull_eq (s : Full X t C) (z : ∀ n, 𝓣.IsSpannedBy (Z.1 n) (C n)) : 𝓣.counting.meter (N * Z) Λ = 𝓣.H t N Λ := by
  obtain ⟨ι, _, f, -, o⟩ := r
  refine tendsto_nhds_unique_of_eventuallyEq (𝓣.tendsto_hull (N * Z).2 l) (tendsto_order.2 ⟨fun c lt => ?_, fun c lt => ?_⟩)
    (eventually_mem_nhdsWithin.mono fun e q => 𝓣.H_full s z l (fun n => ⟨o n, ncard_range_le _⟩) (pos_const q))
  · exact eventually_mem_nhdsWithin.mono fun e q => lt.trans_le (𝓣.H_mono N.2 l p (by simpa using pos_const q))
  obtain ⟨δ, z, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) ((Λ + 1) * Nat.card ι)
  filter_upwards [eventually_mem_nhdsWithin, (tendsto_len X t).eventually_lt_const (lt_add_of_pos_left _ z)] with e q near
  have u := 𝓣.shifts (pos_const q)
  replace q := p.add (pos_const q)
  refine (le_of_tendsto_of_tendsto' (𝓣.tendsto_H N.2 l.le q) ((𝓣.tendsto_H N.2 l.le p).add_const _) fun n => ?_).trans_lt (lt_sub_iff_add_lt'.1 small)
  simpa only [mul_one] using 𝓣.h_le (ε := δ) q p .one (AutomorphicFormDictionary.IsSpannedBy.one.smul u.2.1) (o n) (ncard_range_le _) l <|
    (eventually_fills q (add_comm t _ ▸ u.le p) (len_pos p) (fun c o => (stable_lower (X.len_real p ▸ X.stable p) (len_pos p) le_rfl o).mono fun i h => by
      rwa [← u.2.excess_eq, Set.image_empty] at h) (sub_lt_iff_lt_add.2 near)).mono fun i h => by
        rwa [u.2.tens_left, one_tens, one_tens, ← u.2.odd_image_mul, excess_image_oddEmbedding (X.finite ..) ((X.finite ..).image _)]

theorem H_mono (r' : 𝓣.Row Z B) (sub : M ⊆ B) : 𝓣.H t N Λ ≤ 𝓣.H t Z Λ := by
  obtain ⟨ι, _, s, rfl, o⟩ := r
  obtain ⟨κ, _, s', rfl, o'⟩ := r'
  choose f e using Set.range_subset_iff.1 sub
  refine (le_of_tendsto_of_tendsto' (𝓣.tendsto_H N.2 l.le p) ((𝓣.tendsto_H Z.2 l.le p).add
    ((tendsto_finsetSum .univ fun j _ => UltraPower.tendsto_rank late (s j - s' (f j))).const_mul (Λ + 1))) fun n => ?_).trans (by simp only [map_sub, e]; simp)
  simpa using 𝓣.h_le (r := 1) (ε := ∑ j, ‖s j n - s' (f j) n‖) p p (o n) (o' n) .one (by simp [← Set.singleton_one]) l <| .of_forall fun i => by
    rw [show tens (.range (s · n)) (X.pad t i) = ⋃ j, tens {s j n} (X.pad t i) by ext; simp [mem_tens]]
    refine (excess_iUnion ..).trans (Finset.sum_le_sum fun j _ => (excess_le_norm (tens_subset.2 ?_)).trans (norm_hom ev _).le)
    rintro _ rfl z m
    exact Submodule.mem_sup.2 ⟨_, Submodule.subset_span (mul_mem_tens ⟨f j, rfl⟩ m), _, dvd_mul_right _ (od z), by simp [← add_mul]⟩

theorem size (sec : M ⊆ X.𝒜 D) : 𝓣.H t N Λ ≤ size X M t ∧ size X M t ≤ X.len (D + real t) ∧ (X.len (D + real t) ≤ Λ → size X M t ≤ 𝓣.H t N Λ) := by
  obtain ⟨ι, _, s, rfl, o⟩ := r
  have sub : X.image (fun j => .mk late (s j)) (fun _ => real t) ≤ X.Γ (D + real t) := iSup_le fun j => X.mem_𝒜.1 (sec ⟨j, rfl⟩) _
  have top : Rk (X.image (fun j => .mk late (s j)) fun _ => real t) ⊥ ≤ .ofReal (X.len (D + real t)) := (Rk.mono_left sub).trans_eq (X.Rk_Γ _)
  have row n i : X.row (s · n) (fun _ => approx (real t) n) i = tens (.range (s · n)) (X.pad t i) := by ext; simp [Tower.row, mem_tens]
  have iff {r} z := X.Rk_le_iff (s := s) (s' := Empty.elim) (t := fun _ => real t) (t' := 0) (r := r) z
  simp only [row] at iff
  have none : X.image (fun j : Empty => .mk late j.elim) 0 = ⊥ := by rw [Tower.image, iSup_of_empty]
  rw [none] at iff
  simp only [Tower.row, Set.iUnion_of_empty] at iff
  have lim {Λ : ℝ} (l : 0 < Λ) : Tendsto (fun q : ℕ × ℕ => Λ * excess K (X.κ q.2 * Λ) (tens (.range (s · q.1)) (X.pad t q.2)) ∅) iteratedPairUltrafilter (𝓝 (𝓣.H t N Λ)) := by
    refine (nhds_basis_opens _).tendsto_right_iff.2 fun V ⟨m, v⟩ => ?_
    rw [eventually_pair_iff_eventually_eventually]
    filter_upwards [(𝓣.tendsto_H N.2 l.le p).eventually_mem (v.mem_nhds m)] with n m using (𝓣.tendsto_set p (o n) l).eventually_mem (v.mem_nhds m)
  have eq : Long.size X (.range fun j => .mk late (s j)) t = (Rk (X.image (fun j => .mk late (s j)) fun _ => real t) ⊥).toReal := by rw [Long.size, iSup_range, Tower.image]
  generalize Rk (X.image (fun j => .mk late (s j)) fun _ => real t) ⊥ = ρ at iff top eq
  replace iff {r : ℝ} (z : 0 ≤ r) := (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top top) z).symm.trans (iff z)
  replace top := ENNReal.toReal_le_of_le_ofReal (X.len_nonneg _) top
  have v0 := ENNReal.toReal_nonneg.trans eq.ge
  rw [← eq] at iff top
  clear eq
  generalize Long.size X (.range fun j => .mk late (s j)) t = v at iff top v0 ⊢
  have dim : DimLe K iteratedPairUltrafilter (X.κ ·.2) (fun q => tens (.range (s · q.1)) (X.pad t q.2)) (fun _ => ∅) v := .of_near v0 fun ε e => by
    rw [eventually_pair_iff_eventually_eventually]; exact ((iff v0).1 le_rfl ε e).mono fun _ h => h.mono fun _ h => h.2
  refine ⟨le_of_forall_pos_le_add fun ε e => le_of_tendsto (lim l) (dim Λ l ε e), top, fun high => ?_⟩
  have z := ge_of_tendsto' (lim l) fun _ => mul_nonneg l.le excess_nonneg
  suffices flat : ∀ L > (0 : ℝ), 𝓣.H t N L ≤ 𝓣.H t N Λ by
    replace dim : DimLe K iteratedPairUltrafilter (X.κ ·.2) (fun q => tens (.range (s · q.1)) (X.pad t q.2)) (fun _ => ∅) (𝓣.H t N Λ) :=
      fun L q _ e => (lim q).eventually_le_const (lt_add_of_le_of_pos (flat L q) e)
    refine (iff z).2 fun ε e => ?_
    have := dim.near e
    rw [eventually_pair_iff_eventually_eventually] at this
    exact this.mono fun _ h => h.mono fun _ h => ⟨by positivity, h⟩
  intro L q
  obtain le | le := le_total L Λ
  · exact le_of_tendsto_of_tendsto' (𝓣.tendsto_H N.2 q.le p) (𝓣.tendsto_H N.2 l.le p) fun n => hullIn_mono (𝓣.systems p (o n).over) (unit_pos X) q.le le
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt e (L + 1)
  have near := (X.Rk_le_iff (s := s) (s' := fun _ : Unit => 1) (t := fun _ => real t) (t' := fun _ => D + real t) le_rfl).1 (by simpa using Rk.eq_zero sub) δ δ0
  have big {L} (o : Λ ≤ L) := (X.stable_real (D + real t) L (l.trans_le o)).const_mul L
  refine (le_of_tendsto_of_tendsto (lim q) (((lim l).add ((big le).sub (big le_rfl))).add_const ε) (eventually_pair_iff_eventually_eventually.2 (near.mono fun n h => h.mono fun i ⟨_, y, ny, h⟩ => ?_))).trans
    (by rw [min_eq_right ((div_le_one l).2 high), min_eq_right ((div_le_one q).2 (high.trans le))]; simp [mul_div_cancel₀, l.ne', q.ne'])
  rw [row] at h
  simp only [Tower.row, Set.iUnion_const, Pi.one_apply, Set.singleton_one, one_tens] at h
  have f := finite_tens (o n).1 (X.finite t i)
  have k := unit_pos X i
  have b := excess_le (Λ := X.κ i * L) (div_pos δ0 q).le (h.trans_eq (congrArg _ (by field_simp; ring)))
  have a := excess_increment («K» := K) (f.union ((X.finite (approx (D + real t) n) i).image od)) Set.subset_union_left (mul_pos k l) (mul_le_mul_of_nonneg_left le k.le)
  dsimp only
  generalize tens (.range (s · n)) (X.pad t i) = A at a b
  generalize od '' X.pad (approx (D + real t) n) i = P at a b
  have c := excess_triangle («K» := K) (Λ := X.κ i * L) (A ∪ P) P ∅
  grw [excess_union A P P, b, ny, excess_eq_zero Submodule.subset_span] at c
  simp only [mul_assoc, ← mul_sub, mul_le_mul_iff_right₀ k] at a
  linear_combination a + L * c + Λ * excess_mono («K» := K) (le_refl (X.κ i * Λ)) (Set.subset_union_right (s := A) (t := P)) (subset_refl ∅) + small + δ * mul_inv_cancel₀ q.ne'

end Row
end Systems

theorem len_nsmul (m : ℕ) (D) : X.len (m • D) = m ^ (d * Fintype.card σ) * X.len D := by
  have (x : ℝ) : max (m * x) 0 = m * max x 0 := by simp [mul_max_of_nonneg]
  simp [Tower.len, this, mul_pow, Finset.prod_mul_distrib, pow_mul, mul_left_comm]

theorem IsProduct.sec [NeZero d] [Serves K F] [Fintype α] [DecidableEq α] {N a} {D : α → σ → ℝ} (h : IsProduct N a M) (s : ∀ j, N j ⊆ X.𝒜 (D j)) : M ⊆ X.𝒜 (∑ j, a j • D j) := by
  induction h with
  | one => rintro _ rfl t; simp
  | mul j g _ _ e =>
    rintro _ ⟨_, ⟨x, m, rfl⟩, y, o, rfl⟩
    convert X.mul_mem (X.smul_mem_𝒜 g (s j m)) (e o)
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; simp [Pi.single_apply, add_comm]

set_option maxHeartbeats 1600000 in
theorem HasCube.hasVolumes [NeZero d] [Nonempty σ] [Serves K F] {E : Type} [AddCommGroup E] [Module ℚ E] {x : AddChar E F} {ψ v} (h : HasCube X x ψ v) : HasVolumes X := by
  obtain ⟨𝓣⟩ : Nonempty (Systems X) := inferInstance
  obtain ⟨Q, pads⟩ := h.exists_cube 𝓣
  choose! C Γ full of covers big using pads
  obtain ⟨𝓥, inter⟩ := Q.exists_volumes (𝓑 := 𝓣.counting.finite Q.ruled.W) ⟨Q.ruled.W, .of_le (j := 1) (.of_eq (by simp)), rfl⟩
    (by simpa using (Ruled.Tame.one (R := Q.ruled)).big) fun _ => id
  have power {t C} {Z : Fam 𝓣.k late} (s : Full X t C) (z : ∀ n, 𝓣.IsSpannedBy (Z.1 n) (C n)) (m n : ℕ) : 𝓣.IsSpannedBy ((Z ^ m).1 n) ((C ^ m) n) := (z n).pow (fun c m => (s.shifts n c m).2) m
  have scale (m : ℕ) (D t) : X.len (m • D + real (m • t)) = X.len (D + real t) * m ^ (d * Fintype.card σ) := by rw [mul_comm, ← len_nsmul]; congr; ext; simp [real]
  have tame {M N} (row : IsRow X M) (r : 𝓣.Row N M) : N.1 ∈ 𝓣.counting.finite Q.ruled.W := by
    have p := pos_const (σ := σ) one_pos
    refine ⟨N, Counting.Under.trans (covers _ p) fun ε e => ?_, rfl⟩
    obtain ⟨θ, q, cov⟩ := 𝓣.counting.exists_cov e
    obtain ⟨D, sec⟩ := row.sec
    generalize (fun _ : σ => (1 : ℚ)) = t at p
    obtain ⟨j, j0, lt⟩ := ((eventually_gt_atTop 0).and (((X.continuous_len.tendsto _).comp (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const D).add_const (real t))).eventually_lt_const
      (u := (1 + θ) * X.len (real t)) (by simpa [len_pos p]))).exists
    have eq (m : ℕ) : X.len (real (m • t)) = X.len (real t) * m ^ (d * Fintype.card σ) := by simpa using scale m 0 t
    have := len_pos (X := X) p
    refine ⟨j, (eventually_gt_atTop 0).mono fun m m0 => cov (by positivity) (fun Λ l => eq _ ▸ 𝓣.hull_len ((full t p).pow _) (power (full t p) (of t p) _) l) ?_⟩
    obtain ⟨M, prod, -⟩ := exists_product (fun _ : Unit => row.finite) fun _ => m
    have pos : Pos ((j * m) • t) := fun i => nsmul_pos (p i) (by positivity)
    replace r : 𝓣.Row (N ^ m) M := by simpa using Systems.row_product (fun _ => r) prod
    have size := r.size (Λ := 2 * (X.len (real t) * (j * m : ℕ) ^ (d * Fintype.card σ))) pos (by positivity) (prod.sec fun _ => sec)
    rw [r.hull_eq pos (by positivity) ((full t p).pow _) (power (full t p) (of t p) _), ← two_mul]
    refine (size.1.trans size.2.1).trans_lt ?_
    rw [Fintype.sum_unique, mul_nsmul, scale, show D = j • (j : ℝ)⁻¹ • D by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity)], scale, mul_assoc]
    exact (mul_lt_mul_of_pos_right lt (by positivity)).trans_eq (by push_cast; ring)
  have limit {N Z : Fam 𝓣.k late} {Λ} (m : N.1 ∈ 𝓣.counting.finite Q.ruled.W) (b : Q.ruled.Big Z) (dvd : Z ∣ N) (l : 0 ≤ Λ) :
      Tendsto (fun m : ℕ => 𝓣.counting.meter (N ^ m) (Λ * m ^ (d * Fintype.card σ)) / m ^ (d * Fintype.card σ)) atTop (𝓝 (min (𝓥.vol N) Λ)) := by
    have c : Q.Covers N := let ⟨_, c, e⟩ := m; Subtype.ext e ▸ c
    replace b : Q.ruled.Big N := ⟨c.tame, b.2.imp fun j => .imp_right (·.trans ((HullFunction.HullLe₂.of_dvd dvd).pow j))⟩
    rw [Volumes.vol, ← Multiset.map_replicate, inter _ (by simp), Multiset.map_replicate, ← Cube.w_eq_points b.ample]; exact c.tendsto b l
  have volume {α : Type} [Fintype α] [DecidableEq α] {R : α → Set (UltraPower F late)} {N : α → Fam 𝓣.k late} {t C} {Y Z : Fam 𝓣.k late} (row : ∀ j : α, IsRow X (R j)) (r : ∀ j, 𝓣.Row (N j) (R j)) (a : α → ℕ) (p : Pos t) (s : Full X t C)
      (z : ∀ n, 𝓣.IsSpannedBy (Z.1 n) (C n)) (m : Z.1 ∈ 𝓣.counting.finite Q.ruled.W) (b : Q.ruled.Big Y) (dvd : Y ∣ Z) :
      ((∏ j, N j ^ a j) * Z).1 ∈ 𝓣.counting.finite Q.ruled.W ∧ HasVolume X R a t (𝓥.vol ((∏ j, N j ^ a j) * Z).1) := by
    replace m : ((∏ j, N j ^ a j) * Z).1 ∈ 𝓣.counting.finite Q.ruled.W := by push_cast; exact mul_mem (prod_mem fun j _ => pow_mem (tame (row j) (r j)) _) m
    choose D sec using fun j => (row j).sec
    obtain ⟨Λ, l, hi, lo⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (X.len (∑ j, a j • D j + real t))).and (eventually_ge_atTop (𝓥.vol ((∏ j, N j ^ a j) * Z).1)))).exists
    refine ⟨m, fun ε e => ?_⟩
    filter_upwards [Metric.tendsto_nhds.1 (limit m b (dvd.mul_left _) l.le) ε e, eventually_gt_atTop 0] with m near m0 M prod
    have pos : Pos (m • t) := fun i => nsmul_pos (p i) m0.ne'
    have q : 0 < Λ * m ^ (d * Fintype.card σ) := by positivity
    replace r : 𝓣.Row ((∏ j, N j ^ a j) ^ m) M := by simpa [← Finset.prod_pow, ← pow_mul'] using Systems.row_product r prod
    have size := r.size pos q (prod.sec sec)
    rw [mul_pow, r.hull_eq pos q (s.pow m) (power s z m), min_eq_left lo,
      size.1.antisymm (size.2.2 (by simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, scale]; gcongr))] at near
    exact near.le
  have unique {α : Type} [Fintype α] [DecidableEq α] {R : α → Set (UltraPower F late)} {a t v w} (row : ∀ j : α, IsRow X (R j)) (x : HasVolume X R a t v) (y : HasVolume X R a t w) : v = w :=
    eq_of_forall_dist_le fun ε e =>
      have ⟨m, x, y⟩ := ((x _ (half_pos e)).and (y _ (half_pos e))).exists
      have ⟨M, p, _⟩ := exists_product (fun j => (row j).finite) (m • a)
      (dist_triangle_left ..).trans ((add_le_add (x M p) (y M p)).trans (add_halves ε).le)
  refine ⟨fun {α β _ _ _ R T} row p => ?_, fun {α _ _ R a t v ε} row p vol e => ?_⟩ <;> choose N r using fun j => 𝓣.exists_row (row j)
  · refine ⟨fun f => 𝓥.inter (List.ofFn (Sum.elim (N · |>.1) (Γ <| T ·) ∘ f)) / (d * Fintype.card σ).factorial, fun _ => div_nonneg (𝓥.nonneg _) (by positivity), fun a b z => ?_⟩
    obtain ⟨i, z⟩ := Function.ne_iff.1 z
    obtain ⟨G, s, o⟩ : ∃ G, Full X (∑ i, b i • T i) G ∧ ∀ n, 𝓣.IsSpannedBy ((∏ i, Γ (T i) ^ b i).1 n) (G n) := by
      induction (Finset.univ : Finset β) using Finset.cons_induction with
      | empty => exact ⟨1, .one, fun _ => .one⟩
      | cons i s _ e =>
        obtain ⟨G, s, o⟩ := e
        have f := (full _ (p i)).pow (b i)
        rw [Finset.prod_cons, Finset.sum_cons]
        exact ⟨_, f.mul s, fun n => (power (full _ (p i)) (of _ (p i)) _ n).scalars (o n) fun c m => (f.shifts n c m).2⟩
    have m i : (Γ (T i)).1 ∈ 𝓣.counting.finite Q.ruled.W := ⟨_, covers _ (p i), rfl⟩
    convert (volume row r a (fun j => by rw [Finset.sum_apply]; exact Finset.sum_pos' (fun i _ => nsmul_nonneg (p i j).le _) ⟨i, by simp, nsmul_pos (p i j) z⟩) s o
      (by push_cast; exact prod_mem fun i _ => pow_mem (m i) _) (big _ (p i)) ((dvd_pow_self _ z).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))).2 using 1
    have := 𝓥.inter_prod (N := Sum.elim (N · |>.1) (Γ <| T ·)) (Sum.rec (fun j => tame (row j) (r j)) m) (Sum.elim a b) (d * Fintype.card σ) 0
    simp only [add_zero, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr] at this
    push_cast; simp only [Volumes.vol, this, Finset.sum_div, div_mul_eq_mul_div]
  obtain ⟨mem, same⟩ := volume row r a p (full t p) (of t p) ⟨_, covers t p, rfl⟩ (big t p) dvd_rfl
  replace same := unique row same vol
  have v0 := same ▸ 𝓥.vol_nonneg _
  filter_upwards [(limit mem (big t p) (dvd_mul_left ..) v0).eventually_const_le (u := v - ε / (d * Fintype.card σ : ℕ)) (by have := Q.pos; rw [same, min_self, sub_lt_self_iff]; positivity),
    eventually_gt_atTop 0] with m lo m0 β _ _ R' b M B D w prod row' prod' sub sec vol' u
  choose N' r' using fun j => 𝓣.exists_row (row' j)
  have pos : Pos (m • t) := fun i => nsmul_pos (p i) m0.ne'
  have s := (full t p).pow m
  have z := power (full t p) (of t p) m
  obtain ⟨mem, same⟩ := volume row' r' b pos s z ((𝓣.counting.finite Q.ruled.W).pow_mem (x := Γ t) ⟨_, covers t p, rfl⟩ m) (big t p) (dvd_pow_self _ m0.ne')
  obtain rfl := unique row' same vol'
  have u0 : 0 < u := by positivity
  obtain rfl | v0 := v0.eq_or_lt
  · simpa using mul_nonneg (X.len_nonneg _) (add_nonneg (𝓥.vol_nonneg _) (mul_pos u0 e).le)
  replace r : 𝓣.Row ((∏ j, N j ^ a j) ^ m) M := by simpa [← Finset.prod_pow, ← pow_mul'] using Systems.row_product r prod
  replace r' := Systems.row_product r' prod'
  have q := mul_pos v0 u0
  rw [le_div_iff₀ u0, mul_pow, r.hull_eq pos q s z, sub_mul] at lo
  replace lo := (lo.trans (r.H_mono pos q r' sub)).trans (r'.hull_eq pos q s z).ge
  have key {Λ} (o : v * u < Λ) := 𝓥.hull_sub_le_add Q.pos mem (Subtype.prop _) q o lo
  have up {Λ} (o : v * u < Λ) (l : _ ≤ Λ) := ((r'.size pos (q.trans o) sec).2.2 l).trans (r'.hull_eq pos (q.trans o) s z).ge
  generalize (∏ j, N' j ^ b j) * Γ t ^ m = Y at key up ⊢
  rw [show 𝓥.vol Y - v * u + (d * Fintype.card σ : ℕ) * (ε / (d * Fintype.card σ : ℕ) * u) = 𝓥.vol Y - u * (v - ε) by have := Q.pos; field_simp; ring] at key
  generalize 𝓥.vol Y - u * (v - ε) = gap at key ⊢
  rw [mul_comm u]
  obtain o | o := le_or_gt (X.len (D + real (m • t))) (v * u)
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((r'.size pos q sec).2.1.trans o)) q.le).trans (mul_nonneg (X.len_nonneg _)
      (nonneg_of_mul_nonneg_right ((sub_nonneg.2 (𝓣.hull_mono Y.2 q.le (lt_add_one _).le)).trans (key (lt_add_one _))) (by positivity)))
  rw [← le_div_iff₀ q, mul_div_right_comm]
  exact (sub_le_sub (up o le_rfl) (𝓣.counting.meter.le Y q.le)).trans (key o)

end FormsAsCovers.Blur.Long
