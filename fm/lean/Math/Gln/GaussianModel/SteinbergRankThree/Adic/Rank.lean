import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryMapLaws
import Gln.GaussianModel.SteinbergRankThree.Adic.RankBetweenIdempotents

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass Half Filter Topology Matrix
open Fintype (card)
open Maass.Adic (Bounded)
open scoped Kronecker

attribute [-instance] NumberField.IsCMField.starRing

variable [Datum] {σ : Scale} {ι κ μ ν : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
  {a b : ∀ i, Matrix (ι i) (κ i) Cl} {r : ℝ}

theorem ordRank_nonneg (a : ∀ i, Matrix (ι i) (κ i) Cl) : 0 ≤ ordRank a := sub_nonneg.2 (Adic.share_le_one _)

theorem ordRank_le_one (a : ∀ i, Matrix (ι i) (κ i) Cl) : ordRank a ≤ 1 := sub_le_self _ (Adic.share_nonneg _)

theorem ordRank_mono {b : ∀ i, Matrix (μ i) (κ i) Cl} (h : ∀ x, Adic.Moderate x → Adic.Kills b x → Adic.Kills a x) : ordRank a ≤ ordRank b := sub_le_sub_left (Adic.share_mono h) 1

theorem ordRank_congr_null (n : NullMatrix fun i => a i - b i) : ordRank a = ordRank b := by
  have z {x} (m : Adic.Moderate x) : Adic.Null fun i => (a i - b i) *ᵥ x i :=
    (n.mul (b := fun i => replicateCol Unit (x i)) (m.imp fun _ h => h.mono fun _ h u _ => h u)).comp fun _ u => (u, ())
  exact (ordRank_mono fun x m k => ((z m).add k).congr (by simp [sub_mulVec])).antisymm
    (ordRank_mono fun x m k => (Adic.Null.sub k (z m)).congr (by simp [sub_mulVec]))

theorem ordRank_congr (e : ∀ᶠ i in σ.𝒰, a i = b i) : ordRank a = ordRank b := ordRank_congr_null (NullMatrix.zero.congr (e.mono fun _ e => by simp [e]))

theorem ordRank_le_of_rank (n : ∀ᶠ i in σ.𝒰, Nonempty (κ i)) (h : ∀ s > r, ∀ᶠ i in σ.𝒰, (a i).rank ≤ s * card (κ i)) : ordRank a ≤ r := 
  ordRank_le_of_null n (NullMatrix.zero.congr (by simp)) h

theorem ordRank_le_of_tendsto (n : ∀ᶠ i in σ.𝒰, Nonempty (κ i)) (h : Tendsto (fun i => ((a i).rank / card (κ i) : ℝ)) σ.𝒰 (𝓝 r)) : ordRank a ≤ r := 
  ordRank_le_of_rank n fun s l => by filter_upwards [n, h.eventually_le_const l] with i n l using (div_le_iff₀ (by positivity)).1 l

theorem exists_tendsto_ordRank (n : ∀ᶠ i in σ.𝒰, Nonempty (κ i)) (h : Ordinary a) :
    ∃ b, Ordinary b ∧ (NullMatrix fun i => a i - b i) ∧ Tendsto (fun i => ((b i).rank / card (κ i) : ℝ)) σ.𝒰 (𝓝 (ordRank a)) := by
  obtain ⟨q, f, o, z, t, e⟩ := h.hasOrdRank.upper
  have k := Adic.tendsto_ratio fun i => (a i * q i).rank_le_card_width
  refine ⟨_, h.mul o, z, ?_⟩
  convert k
  exact ((ordRank_congr_null z).trans_le (ordRank_le_of_tendsto n k)).antisymm (le_of_tendsto_of_tendsto k t (n.mono fun i n =>
    (div_le_iff₀ (by positivity)).2 (by grw [rank_mul_le_right, (e i).2])))

theorem exists_inverse_of_lt_ordRank (h : Ordinary a) (l : r < ordRank a) :
    ∃ b : ∀ i, Matrix (κ i) (ι i) Cl, Ordinary b ∧ ∀ᶠ i in σ.𝒰, b i * a i * b i = b i ∧ r * card (κ i) ≤ (b i).rank := 
  (h.hasOrdRank.lower r l).imp fun b h => ⟨h.1, h.2.mono fun i h => ⟨h.1, by grw [h.2, rank_mul_le_left]⟩⟩

theorem tendsto_ordRank_of_regular (n : ∀ᶠ i in σ.𝒰, Nonempty (κ i)) {b : ∀ i, Matrix (κ i) (ι i) Cl} (e : ∀ᶠ i in σ.𝒰, a i * b i * a i = a i)
    (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) : Tendsto (fun i => ((a i).rank / card (κ i) : ℝ)) σ.𝒰 (𝓝 (ordRank a)) := by
  have t := Adic.tendsto_ratio fun i => (a i).rank_le_card_width
  convert t
  have e' := e.mono fun i e => show a i * (b i * a i * b i) * a i = a i by simp only [← Matrix.mul_assoc, e]
  refine (ordRank_le_of_tendsto n t).antisymm (le_ordRank_of_inverse n ((k.mul h).mul k)
    (e'.mono fun i e => by simpa only [Matrix.mul_assoc] using congrArg (fun x : Matrix (ι i) (κ i) Cl => b i * x * b i) e) fun s l => ?_)
  filter_upwards [n, e', t.eventually_const_le l] with i n e l
  grw [(le_div_iff₀ (by positivity)).1 l, ← rank_mul_le_right (a i) (b i * a i * b i), ← rank_mul_le_left (a i * (b i * a i * b i)) (a i), e]

theorem ordRank_null (n : ∀ᶠ i in σ.𝒰, Nonempty (κ i)) (h : NullMatrix a) : ordRank a = 0 := 
  (ordRank_le_of_null (b := fun _ => 0) n (h.congr (by simp)) fun s p => .of_forall fun i => by simp; positivity).antisymm (ordRank_nonneg a)

theorem ordRank_zero (n : ∀ᶠ i in σ.𝒰, Nonempty (κ i)) : (ordRank fun i => (0 : Matrix (ι i) (κ i) Cl)) = 0 := ordRank_null n .zero

@[simp] theorem ordRank_one [∀ i, DecidableEq (ι i)] : (ordRank fun i => (1 : Matrix (ι i) (ι i) Cl)) = 1 := by
  wlog n : ∀ᶠ i in σ.𝒰, Nonempty (ι i); · simp [ordRank_of_empty n]
  exact (ordRank_le_one _).antisymm (le_ordRank_of_inverse n .one (by simp) fun s l => .of_forall fun i => by grw [l]; simp)

@[simp] theorem ordRank_neg : (ordRank fun i => -a i) = ordRank a := 
  le_antisymm (ordRank_mono fun x _ k => (Adic.Null.neg k).congr (by simp [neg_mulVec])) (ordRank_mono fun x _ k => (Adic.Null.neg k).congr (by simp [neg_mulVec]))

theorem ordRank_sub_comm : (ordRank fun i => a i - b i) = ordRank fun i => b i - a i := by rw [← ordRank_neg]; simp only [neg_sub]

theorem ordRank_smul_le {c : σ → Cl} (h : OrdScalar c := by fun_prop) : (ordRank fun i => c i • a i) ≤ ordRank a := 
  ordRank_mono fun x _ k => (Adic.Null.smul k h.bounded.choose_spec).congr (by simp [smul_mulVec])

theorem ordRank_smul {c : σ → Cl} (z : ∀ i, c i ≠ 0) (h : OrdScalar c := by fun_prop) (k : OrdScalar fun i => (c i)⁻¹ := by fun_prop) :
    (ordRank fun i => c i • a i) = ordRank a := 
  (ordRank_smul_le h).antisymm (by simpa [z] using ordRank_smul_le (a := fun i => c i • a i) k)

theorem ordRank_mul_le_right {b : ∀ i, Matrix (κ i) (μ i) Cl} (h : Ordinary a := by fun_prop) : (ordRank fun i => a i * b i) ≤ ordRank b := 
  ordRank_mono fun x _ k => (h.bounded.null k).congr (by simp)

theorem ordRank_mul_le {b : ∀ i, Matrix (κ i) (μ i) Cl} (n : ∀ᶠ i in σ.𝒰, Nonempty (μ i)) (t : Tendsto (fun i => (card (κ i) / card (μ i) : ℝ)) σ.𝒰 (𝓝 r))
    (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) : (ordRank fun i => a i * b i) ≤ r * ordRank a := by
  obtain ⟨q, f, o, z, t', e⟩ := h.hasOrdRank.upper
  refine ordRank_le_of_null (b := fun i => a i * q i * b i) n ((z.mul k.bounded).congr (by simp [Matrix.sub_mul])) fun s l => ?_
  filter_upwards [n, (t.mul t').eventually_le_const l] with i n l
  grw [rank_mul_le_left, rank_mul_le_right, (e i).2, ← l]; field_simp; rfl

theorem ordRank_mul_le_left {b : ∀ i, Matrix (κ i) (κ i) Cl} (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) :
    (ordRank fun i => a i * b i) ≤ ordRank a := by
  wlog n : ∀ᶠ i in σ.𝒰, Nonempty (κ i); · simp [ordRank_of_empty n]
  simpa using ordRank_mul_le (r := 1) n (tendsto_nhds_of_eventually_eq (n.mono fun i n => by simp)) h k

theorem ordRank_add_le (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) : (ordRank fun i => a i + b i) ≤ ordRank a + ordRank b := by
  wlog n : ∀ᶠ i in σ.𝒰, Nonempty (κ i); · simp [ordRank_of_empty n]
  obtain ⟨⟨a', -, z, t⟩, b', -, z', t'⟩ := And.intro (exists_tendsto_ordRank n h) (exists_tendsto_ordRank n k)
  refine ordRank_le_of_null (b := fun i => a' i + b' i) n ((z.add z').congr (by simp [add_sub_add_comm])) fun s l => ?_
  filter_upwards [n, (t.add t').eventually_le_const l] with i n l
  rw [← add_div, div_le_iff₀ (by positivity)] at l
  grw [← l, Matrix.rank, mulVecLin_add]
  exact mod_cast (Submodule.finrank_mono (LinearMap.range_add_le ..)).trans (Submodule.finrank_add_le_finrank_add_finrank ..)

theorem le_ordRank_mul {b : ∀ i, Matrix (κ i) (κ i) Cl} (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) :
    ordRank a + ordRank b - 1 ≤ ordRank fun i => a i * b i := by
  classical
  wlog n : ∀ᶠ i in σ.𝒰, Nonempty (κ i); · simp [ordRank_of_empty n]
  suffices ∀ s < ordRank b, s ≤ 1 + (ordRank fun i => a i * b i) - ordRank a by linarith [le_of_forall_lt_imp_le_of_dense this]
  intro s l
  obtain ⟨c, o, e⟩ := exists_inverse_of_lt_ordRank k l
  have u : (ordRank fun i => 1 - b i * c i) ≤ 1 - s := ordRank_le_of_rank n fun t l => e.mono fun i e => by
    have : ((c i).rank + (1 - b i * c i).rank : ℝ) ≤ card (κ i) := mod_cast rank_add_rank_le_card_of_mul_eq_zero (by simp [mul_sub, ← mul_assoc, e.1])
    grw [← l.le]; linarith [e.2]
  have := ordRank_add_le ((h.mul k).mul o) (h.mul (Ordinary.one.sub (k.mul o)))
  grw [ordRank_mul_le_left (h.mul k) o, ordRank_mul_le_right (b := fun i => 1 - b i * c i) h, u] at this
  simp only [Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_one, add_sub_cancel] at this; linarith

theorem ordRank_sub_le (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) : (ordRank fun i => a i - b i) ≤ ordRank a + ordRank b := by
  simpa [sub_eq_add_neg] using ordRank_add_le h k.neg

theorem ordRank_sum_le (n : ∀ᶠ i in σ.𝒰, Nonempty (κ i)) {α : Type*} {s : Finset α} {a : α → ∀ i, Matrix (ι i) (κ i) Cl}
    (h : ∀ j ∈ s, Ordinary (a j) := by intros; fun_prop) : (ordRank fun i => ∑ j ∈ s, a j i) ≤ ∑ j ∈ s, ordRank (a j) := by
  induction s using Finset.cons_induction with
  | empty => simp [ordRank_zero n]
  | cons j s _ k => rw [Finset.forall_mem_cons] at h; simp only [Finset.sum_cons]; grw [ordRank_add_le h.1 (.sum h.2), k h.2]

theorem ordRank_fromRows_le {b : ∀ i, Matrix (μ i) (κ i) Cl} (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) :
    (ordRank fun i => fromRows (a i) (b i)) ≤ ordRank a + ordRank b := by
  refine (ordRank_congr (.of_forall fun i => by ext (u | u) <;> simp)).trans_le ((ordRank_add_le (h.fromRows .zero) (Ordinary.zero.fromRows k)).trans ?_)
  gcongr <;> exact ordRank_mono fun x _ k => Adic.null_sum.2 (by simpa [Adic.Null, Adic.Kills, Real.exp_nonneg] using k)

theorem ordRank_reindex (e : ∀ i, μ i ≃ ι i) (f : ∀ i, ν i ≃ κ i) (h : Ordinary a := by fun_prop) :
    (ordRank fun i => (a i).submatrix (e i) (f i)) = ordRank a := by
  simp only [ordRank]
  wlog n : ∀ᶠ i in σ.𝒰, Nonempty (κ i); · rw [share_of_empty n, share_of_empty (by simpa only [(f _).nonempty_congr] using n)]
  obtain ⟨⟨q, g, o, z, t, k⟩, l⟩ := h.hasOrdRank
  refine HasOrdRank.eq ⟨⟨_, g, o.submatrix (f ·) (f ·), (z.submatrix (e ·) (f ·)).congr (by simp [submatrix_sub]), t, by simpa [k, Fintype.card_congr (f _)]⟩,
    fun s p => ?_⟩ (by simpa only [(f _).nonempty_congr] using n)
  obtain ⟨b, o, k⟩ := l s p
  exact ⟨_, o.submatrix (f ·) (e ·), k.mono fun i k => by simp [k, Fintype.card_congr (f _)]⟩

theorem ordRank_transpose {a : ∀ i, Matrix (ι i) (ι i) Cl} (h : Ordinary a := by fun_prop) : (ordRank fun i => (a i)ᵀ) = ordRank a := by
  wlog n : ∀ᶠ i in σ.𝒰, Nonempty (ι i); · simp [ordRank_of_empty n]
  have {a : ∀ i, Matrix (ι i) (ι i) Cl} (h : Ordinary a) : (ordRank fun i => (a i)ᵀ) ≤ ordRank a := by
    obtain ⟨b, -, z, t⟩ := exists_tendsto_ordRank n h
    exact (ordRank_congr_null (b := fun i => (b i)ᵀ) z.transpose).trans_le (ordRank_le_of_tendsto n (by simpa using t))
  exact (this h).antisymm (this h.transpose)

theorem ordRank_kronecker {b : ∀ i, Matrix (μ i) (ν i) Cl} (n : ∀ᶠ i in σ.𝒰, Nonempty (κ i)) (n' : ∀ᶠ i in σ.𝒰, Nonempty (ν i))
    (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) : (ordRank fun i => a i ⊗ₖ b i) = ordRank a * ordRank b := by
  have key {i} {p : Matrix (κ i) (κ i) Cl} {q : Matrix (ν i) (ν i) Cl} (h : p * p = p) (k : q * q = q) : (p ⊗ₖ q).rank = p.rank * q.rank :=
    Nat.cast_injective (R := Cl) (by simp [rank_eq_trace_of_mul_self, ← mul_kronecker_mul, h, k, trace_kronecker])
  obtain ⟨⟨⟨p, f, o, z, t, e⟩, l⟩, ⟨q, g, o', z', t', e'⟩, l'⟩ := And.intro h.hasOrdRank k.hasOrdRank
  refine HasOrdRank.eq ⟨⟨_, _, o.kronecker o', ((z.kronecker k.bounded).add (z'.kronecker_left (h.mul o).bounded)).congr (.of_forall fun i => ?_), t.mul t',
    fun i => ?_⟩, fun s p => ?_⟩ (by simpa using n.and n')
  · rw [← mul_kronecker_mul]; ext; simp only [Matrix.add_apply, Matrix.sub_apply, kroneckerMap_apply]; ring
  · simp only [← mul_kronecker_mul, e, e', key, true_and, Fintype.card_prod, Nat.cast_mul]; ring
  obtain ⟨ε, v, rfl⟩ : ∃ ε > 0, s = ordRank a * ordRank b - 2 * ε := ⟨(ordRank a * ordRank b - s) / 2, by linarith, by ring⟩
  obtain ⟨⟨c, o, e⟩, d, o', e'⟩ := And.intro (l _ (sub_lt_self _ v)) (l' _ (sub_lt_self _ v))
  refine ⟨_, o.kronecker o', ?_⟩
  filter_upwards [e, e'] with i ⟨e, l⟩ ⟨e', l'⟩
  simp only [← mul_kronecker_mul, e, e', key, ← Matrix.mul_assoc, true_and, Fintype.card_prod, Nat.cast_mul]
  have u : ((c i * a i).rank : ℝ) ≤ card (κ i) := mod_cast rank_le_card_width _
  have := ordRank_nonneg b
  linear_combination ((c i * a i).rank : ℝ) * l' + ordRank b * card (ν i) * l + ε * card (ν i) * u + ε * card (κ i) * card (ν i) * ordRank_le_one b

theorem ordRank_fromBlocks {b : ∀ i, Matrix (μ i) (ν i) Cl} (t : Tendsto (fun i => (card (κ i) / card (κ i ⊕ ν i) : ℝ)) σ.𝒰 (𝓝 r))
    (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) : (ordRank fun i => fromBlocks (a i) 0 0 (b i)) = r * ordRank a + (1 - r) * ordRank b := by
  wlog n : ∀ᶠ i in σ.𝒰, Nonempty (κ i ⊕ ν i)
  · rw [ordRank_of_empty n, ordRank_of_empty (mt (·.mono (by simp +contextual)) n) a, ordRank_of_empty (mt (·.mono (by simp +contextual)) n) b]; ring
  have key {i} {p : Matrix (κ i) (κ i) Cl} {q : Matrix (ν i) (ν i) Cl} (h : p * p = p) (k : q * q = q) : (fromBlocks p 0 0 q).rank = p.rank + q.rank :=
    Nat.cast_injective (R := Cl) (by simp [rank_eq_trace_of_mul_self, fromBlocks_multiply, h, k, trace])
  have mean (i) (x y : ℝ) : (card (κ i) / card (κ i ⊕ ν i) * x + (1 - card (κ i) / card (κ i ⊕ ν i)) * y) * card (κ i ⊕ ν i) = x * card (κ i) + y * card (ν i) := by
    have := div_mul_cancel_of_imp (a := (card (κ i) : ℝ)) (b := card (κ i ⊕ ν i)) (by norm_cast; simp +contextual)
    simp only [Fintype.card_sum, Nat.cast_add] at this ⊢; linear_combination (x - y) * this
  obtain ⟨⟨⟨p, f, o, z, u, e⟩, l⟩, ⟨q, g, o', z', u', e'⟩, l'⟩ := And.intro h.hasOrdRank k.hasOrdRank
  refine HasOrdRank.eq ⟨⟨_, _, o.fromBlocks .zero .zero o', nullMatrix_iff.2 fun C => ?_, (t.mul u).add ((t.const_sub 1).mul u'),
    fun i => by rw [mean]; simp [fromBlocks_multiply, key, e, e']⟩, fun s p => ?_⟩ n
  · filter_upwards [nullMatrix_iff.1 z C, nullMatrix_iff.1 z' C] with i z z'
    simpa [fromBlocks_multiply, Real.exp_nonneg] using And.intro z z'
  obtain ⟨ε, p, v⟩ := exists_between (sub_pos.2 p)
  obtain ⟨⟨c, o, e⟩, d, o', e'⟩ := And.intro (l _ (sub_lt_self _ p)) (l' _ (sub_lt_self _ p))
  refine ⟨_, o.fromBlocks .zero .zero o', ?_⟩
  filter_upwards [e, e', ((t.mul_const (ordRank a - ε)).add ((t.const_sub 1).mul_const (ordRank b - ε))).eventually_const_le (u := s) (by linarith)] with i e e' v
  grw [v, mean]; simpa [fromBlocks_multiply, key, ← Matrix.mul_assoc, e.1, e'.1] using add_le_add e.2 e'.2

variable {K : Lin} [Tensor K] [Complete K] [AdicAction σ K] [∀ i, DecidableEq (ι i)] {a : ∀ i, Matrix (ι i) (ι i) Cl}

theorem rk_ordMap (R : Chart ι) (h : Ordinary a := by fun_prop) : rk (ordMap K R a).range = rk (ordMap K R fun _ => 1).range * ordRank a := by
  obtain ⟨𝕜, b, h, e⟩ := h.eventually_lift.exists
  rw [ordMap_congr R e, ordRank_congr e, ordRank_map h, ← adic_op, ← adic_top R 𝕜]
  have := ((adic K 𝕜).op R b).rk_exact ((adic K 𝕜).top R)
  rw [← Adic.ker_kills _ _ h, Adic.rk_ker _ _ (Adic.isCond_kills h), Adic.image_top] at this; linarith

theorem rk_ordMap_of_one {R : Chart ι} (o : ordMap K R (fun _ => 1) = 1) (h : Ordinary a := by fun_prop) : rk (ordMap K R a).range = ordRank a := by
  simp [rk_ordMap R h, o]

end SteinbergRankThree
