import Gln.GaussianModel.MaassForms.TwoLegs.Square.Kernels

noncomputable section
namespace Maass.Legs.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {α : Type*} {δ ε r : ℝ} {K S X : L.Sub Unit} {R : Set Site}

theorem exists_list (Y : α → L.Sub Unit) (p : 0 < δ) : ∃ T : Finset α, T.card * δ ≤ 1 ∧ ∀ a, exc (T.inf Y) (Y a) ≤ δ := by
  classical
  by_contra! h
  have key (n : ℕ) : ∃ T : Finset α, T.card ≤ n ∧ rk (T.inf Y) ≤ 1 - n * δ := by
    induction n with
    | zero => exact ⟨∅, by simp⟩
    | succ n ih =>
      obtain ⟨T, c, l⟩ := ih
      obtain ⟨a, lt⟩ := h T (by nlinarith [rk_nonneg (T.inf Y), (Nat.cast_le (α := ℝ)).2 c])
      rw [excess_eq_rank_sub_rank_inf₂, inf_comm] at lt
      exact ⟨insert a T, (T.card_insert_le a).trans (by omega), by rw [Finset.inf_insert]; push_cast; linarith⟩
  obtain ⟨n, lt⟩ := exists_nat_gt (1 / δ)
  obtain ⟨T, -, l⟩ := key n
  linarith [(div_lt_iff₀ p).1 lt, rk_nonneg (T.inf Y)]

def Consistent (K : L.Sub Unit) (ε r : ℝ) (Y : α → L.Sub Unit) : Prop := ∀ T : Finset α, r - ε - T.card * (ε * (1 - rk K)) ≤ rk (T.inf Y)

variable {N : Cover Θ Z}

theorem HasSections.consistent (h : HasSections K ε X) (k : N.field K) (x : N.field X) (z : α → Z) :
    Consistent K ε (rk X) fun a => N.act (z a) X ⊔ N.act (z a) K := fun T => by
  obtain ⟨S, n, big, small⟩ := h
  have le a : exc S (N.act (z a) X ⊔ N.act (z a) K) ≤ ε * (1 - rk K) := by
    rw [← N.act.const (z a) n, ← PHom.map_sup _ x k, PartialRankEmbedding.exc_apply_apply _ (N.act.constants_le n) (Class.sup _ x k)]
    simpa using small
  have := (excess_finsetInf_subspace_le S T _).trans (T.sum_le_card_nsmul _ _ fun a _ => le a)
  rw [nsmul_eq_mul] at this
  linarith [rk_le_rk_add_excess S (T.inf fun a => N.act (z a) X ⊔ N.act (z a) K)]

theorem Consistent.exists_mem {Y : α → L.Sub Unit} (h : Consistent K (δ ^ 2) r Y) (m : ∀ a, N.field (Y a)) (k : rk K < 1) (p : 0 < δ) :
    ∃ S, N.field S ∧ r - δ ^ 2 - δ ≤ rk S ∧ ∀ a, exc S (Y a) ≤ δ * (1 - rk K) := by
  obtain ⟨T, c, e⟩ := exists_list Y (mul_pos p (sub_pos.2 k))
  exact ⟨_, Class.finsetInf _ fun a _ => m a, by nlinarith [h T], e⟩

instance instNeBotCarrierComapRealPosAtTop_gaussianModel : (comap Z.pos atTop).NeBot := NeBot.comap_of_surj inferInstance fun t => ⟨_, Z.pos_real t⟩

theorem recurrent (z : Z) : MapClusterPt 1 atTop fun n : ℕ => Z.phase (z ^ n) := by
  simpa [Function.comp_def] using (mapClusterPt_one_atTop_pow (⟨Z.phase z, Z.pos_phase z⟩ : Z.ker)).continuousAt_comp continuous_subtype_val.continuousAt

theorem conj_phase (z g : Z) : Z.phase z * g * (Z.phase z)⁻¹ = z * g * z⁻¹ := by
  rw [Z.phase_apply, Z.real_comm, mul_assoc z, Z.real_comm]; group

variable [HasCopies L]

theorem IsKernel.eventually_fills (k : IsKernel N ε K) (s : N.field S) (e : 0 < ε) :
    ∀ᶠ z in comap Z.pos atTop, (rk S - 2 * ε) * (1 - rk K) ≤ exc S (N.act z K) := by
  obtain ⟨a, t⟩ := exists_tendsto_excess N s k.mem
  have := k.fills (.id L) (S := S) (e := a) (l := comap Z.pos atTop) fun z => by
    simpa [Function.comp_def] using t.comp (f := (z * ·)) (tendsto_comap_iff.2 (by
      simpa [Function.comp_def] using tendsto_atTop_add_const_left (comap Z.pos atTop) (Z.pos z) tendsto_comap))
  simp only [Nat.card_unique, Nat.cast_one] at this
  exact t.eventually_const_le (by nlinarith [k.rk_lt])

theorem Consistent.interpolate {X : α → L.Sub Unit} {z : α → Z} (h : Consistent K (δ ^ 2) r fun a => X a ⊔ N.act (z a) K) (k : IsKernel N (δ ^ 2) K)
    (o : On Rᶜ K) (m : ∀ a, N.field (X a)) (p : 0 < δ) (one : δ ≤ 1) : ∃ S t, N.field S ∧
      ∀ a, t ≤ Z.pos (z a) → On R (X a) → rk (X a) ≤ r + δ → dist (S ⊔ N.act (z a) K) (X a ⊔ N.act (z a) K) ≤ 7 * δ * (1 - rk K) := by
  obtain ⟨S, s, big, small⟩ := h.exists_mem (fun a => Class.sup _ (m a) (N.act.mem _ k.mem)) k.rk_lt p
  obtain ⟨t, -, f⟩ := (atTop_basis.comap _).eventually_iff.1 (k.eventually_fills s (by positivity))
  refine ⟨S, t, s, fun a far on le => ?_⟩
  have e := exc_pow_eq_rk_mul_one_sub (On.indep_compl on (N.act.on (z a) k.mem o))
  have u := excess_sup_le₂ S (N.act (z a) K) (X a ⊔ N.act (z a) K)
  rw [excess_eq_zero₂.2 le_sup_right] at u
  have f := f far
  rw [PartialRankEmbedding.rk_eq _ k.mem, show (N.act (z a) K).pow Unit = N.act (z a) K by simp] at e
  rw [dist_eq_two_mul_excess]
  rw [exc] at e f
  linarith [small a, mul_le_mul_of_nonneg_right (show rk (X a) - (rk S - 2 * δ ^ 2) ≤ 5 * δ by nlinarith) (sub_pos.2 k.rk_lt).le]

theorem commutes_of_consistent {J : Subgroup Z} {z g : Z} (mz : z ∈ J) (pz : 0 < Z.pos z) (x : N.field X) (on : On R X)
    (h : ∀ ε > 0, ∃ K, IsKernel N ε K ∧ On Rᶜ K ∧ Consistent K ε (rk X) fun u : J => N.act u X ⊔ N.act (u * g) K) {u : Z} (mu : u ∈ J) :
    N.act (u * g⁻¹ * u⁻¹) X = N.act g⁻¹ X := by
  refine eq_of_le_of_rk_le (excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' ?_)) (by simp [x])
  suffices ∀ δ > 0, δ ≤ 1 → exc (N.act (u * g⁻¹ * u⁻¹) X) (N.act g⁻¹ X) ≤ 10 * δ from le_of_forall_pos_le_add fun ε e => by
    linarith [this (min (ε / 10) 1) (by positivity) (min_le_right ..), min_le_left (ε / 10) 1]
  intro δ p one
  obtain ⟨K, k, o, h⟩ := h (δ ^ 2) (by positivity)
  obtain ⟨S, s, big, small⟩ := h.exists_mem (N := N) (fun a => Class.sup _ (N.act.mem _ x) (N.act.mem _ k.mem)) k.rk_lt p
  have μ := sub_pos.2 k.rk_lt
  have ind a b : Indep (N.act a X) (N.act b K) := On.indep_compl (N.act.on _ x on) (N.act.on _ k.mem o)
  have pow (Q : L.Sub Unit) : Q.pow Unit = Q := by simp
  have key u (mu : u ∈ J) : ∀ᶠ w in comap Z.pos atTop, exc S (N.act (u * g⁻¹ * u⁻¹ * w) X ⊔ N.act w K) ≤ 3 * δ * (1 - rk K) := by
    obtain ⟨a, t⟩ := exists_tendsto_excess N s (Class.sup _ (N.act.mem (u * g⁻¹ * u⁻¹) x) k.mem)
    simp only [PHom.map_sup _ (N.act.mem _ x) k.mem, N.act.apply_apply _ _ x] at t
    refine t.eventually_le_const (lt_of_le_of_lt (isClosed_Iic.mem_of_frequently_of_tendsto ?_ t : a ≤ 2 * δ * (1 - rk K)) (by nlinarith))
    have c : Continuous fun y => N.act (y * (u * g⁻¹ * u⁻¹) * y⁻¹) X := (N.act.continuous x).comp (by fun_prop)
    have far : Tendsto (fun n : ℕ => z ^ n * u * g) atTop (comap Z.pos atTop) := tendsto_comap_iff.2 <| by
      simpa [Function.comp_def, add_assoc] using tendsto_atTop_add_const_right _ (Z.pos u + Z.pos g) (tendsto_natCast_atTop_atTop.atTop_mul_const pz)
    refine far.frequently (((recurrent z).frequently (Metric.tendsto_nhds.1 (c.tendsto 1) δ p)).mono fun n d => ?_)
    rw [conj_phase, one_mul, inv_one, mul_one, ← N.act.dist_mul x x _ _ (z ^ n * u * g),
      show z ^ n * (u * g⁻¹ * u⁻¹) * (z ^ n)⁻¹ * (z ^ n * u * g) = z ^ n * u by group] at d
    have e := excess_sup_pow₂ (ind (z ^ n * u) (z ^ n * u * g)) (ind (u * g⁻¹ * u⁻¹ * (z ^ n * u * g)) _)
    rw [pow, PartialRankEmbedding.rk_eq _ k.mem] at e
    refine (excess_triangle₄ _ (N.act (z ^ n * u) X ⊔ N.act (z ^ n * u * g) K) _).trans ?_
    have := small ⟨z ^ n * u, mul_mem (pow_mem mz n) mu⟩
    nlinarith [(excess_le_dist₂ ..).trans d.le]
  obtain ⟨w, a, b, f⟩ := ((key u mu).and ((key 1 (one_mem _)).and (k.eventually_fills s (by positivity)))).exists
  simp only [one_mul, inv_one, mul_one] at b
  rw [← (N.act w).exc_apply_apply (N.act.mem _ x) (N.act.mem _ x), N.act.apply_apply _ _ x, N.act.apply_apply _ _ x, excess_eq_rank_sub_rank_inf₂, PartialRankEmbedding.rk_eq _ x]
  have i := ind (u * g⁻¹ * u⁻¹ * w) w
  have j := ind (g⁻¹ * w) w
  generalize N.act (u * g⁻¹ * u⁻¹ * w) X = A at *
  generalize N.act (g⁻¹ * w) X = B at *
  have e := inf_sup_pow i j
  have v := exc_pow_eq_rk_mul_one_sub (i.inf_left j)
  rw [pow] at e v
  rw [PartialRankEmbedding.rk_eq _ k.mem] at v
  have l := e ▸ excess_inf_le₂ S (A ⊔ N.act w K) (B ⊔ N.act w K)
  have : rk S - 2 * δ ^ 2 ≤ 6 * δ + rk (A ⊓ B) := le_of_mul_le_mul_right (by
    linarith [excess_triangle₄ S (A ⊓ B ⊔ N.act w K) (N.act w K), excess_sup_le₂ (A ⊓ B) (N.act w K) (N.act w K), excess_self₃ (N.act w K)]) μ
  nlinarith

end Maass.Legs.Square
