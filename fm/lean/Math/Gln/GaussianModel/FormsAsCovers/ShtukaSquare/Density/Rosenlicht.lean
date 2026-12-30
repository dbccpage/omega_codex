import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.SupermodularMaxima
import Gln.GaussianModel.AllRanks.CountingFunctions.Hull

noncomputable section

namespace FormsAsCovers.Blur.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set

section lattice
variable {α H : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]

theorem exists_greedy [Nonempty H] (N : α) (Y : H → α) {b c : ℝ} (b0 : 0 ≤ b) (h : ∀ Z ≤ N, exc N Z < c → ∃ γ, b ≤ exc Z (Y γ)) :
    ∀ J : ℕ, ∃ γ : Fin J → H, min c (J * b) ≤ exc N (Finset.univ.inf fun j => Y (γ j))
  | 0 => ⟨Fin.elim0, by simp⟩
  | J + 1 => by
    obtain ⟨γ, l⟩ := exists_greedy N Y b0 h J
    set Z := Finset.univ.inf fun j => Y (γ j)
    have le (δ) : (Finset.univ.inf fun j => Y ((Fin.cons δ γ : Fin (J + 1) → H) j)) ≤ Z ⊓ Y δ :=
      le_inf (Finset.le_inf fun j _ => Finset.inf_le_of_le (Finset.mem_univ j.succ) (by simp)) (Finset.inf_le_of_le (Finset.mem_univ 0) (by simp))
    obtain big | small := le_or_gt c (exc N Z)
    · exact ⟨_, min_le_of_left_le (big.trans (excess_mono₃ le_rfl ((le (Classical.arbitrary H)).trans inf_le_left)))⟩
    obtain ⟨δ, d⟩ := h (N ⊓ Z) inf_le_left (by simpa [excess_eq_rank_sub_rank_inf₂] using small)
    refine ⟨_, min_le_of_right_le (le_trans ?_ (excess_mono₃ le_rfl (le δ)))⟩
    replace l := (min_le_iff.1 l).resolve_left small.not_ge
    simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc] at d l ⊢; push_cast; linarith

variable [Group H] [MulAction H α] {f c c' : α → ℝ} {K B : ℝ}

variable (H) in
structure IsMean (f : α → ℝ) (K : ℝ) (c : α → ℝ) : Prop where
  sub (x y) : c (x ⊔ y) + c (x ⊓ y) ≤ c x + c y
  lip (x y) : c x ≤ c y + K * dist x y
  mem (x a b) : (∀ h : H, f (h • x) ∈ Icc a b) → c x ∈ Icc a b

theorem IsMean.mix (h : IsMean H f K c) (k : IsMean H f K c') : IsMean H f K fun x => (c x + c' x) / 2 :=
  ⟨fun x y => by linarith [h.sub x y, k.sub x y], fun x y => by linarith [h.lip x y, k.lip x y],
    fun x a b m => ⟨by linarith [(h.mem x a b m).1, (k.mem x a b m).1], by linarith [(h.mem x a b m).2, (k.mem x a b m).2]⟩⟩

theorem isClosed_isMean : IsClosed {c | IsMean H f K c} := by
  refine isClosed_of_closure_subset fun c m => ⟨fun x y => ?_, fun x y => ?_, fun x a b k => ?_⟩
  · exact closure_minimal (t := {c : α → ℝ | c (x ⊔ y) + c (x ⊓ y) ≤ c x + c y}) (fun _ h => IsMean.sub h x y) (isClosed_le (by fun_prop) (by fun_prop)) m
  · exact closure_minimal (t := {c : α → ℝ | c x ≤ c y + K * dist x y}) (fun _ h => IsMean.lip h x y) (isClosed_le (by fun_prop) (by fun_prop)) m
  · exact closure_minimal (t := {c : α → ℝ | c x ∈ Icc a b}) (fun _ h => IsMean.mem h x a b k) (isClosed_Icc.preimage (continuous_apply x)) m

variable [CompleteSpace α]

theorem IsMean.exists_best (h : IsMean H f K c) (bd : ∀ x, f x ∈ Icc 0 B) : ∃ z, (∀ y, c z ≤ c y) ∧ ∀ y, c y ≤ c z → y ≤ z := by
  have k := (LipschitzWith.of_le_add_mul' K h.lip).continuous
  let S : Super α := ⟨fun _ => True, (-c ·), ⟨⊥, trivial⟩, by simp, by simp, fun {x y} _ _ => by linarith [h.sub x y],
    ⟨0, fun x _ => neg_nonpos.2 (h.mem x _ _ fun _ => bd _).1⟩, fun b => by simpa using isClosed_le (continuous_const (y := b)) k.neg⟩
  have e := S.H_eq 0
  have d (x) : S.d x = -c x := rfl
  exact ⟨S.best 0, fun y => by linarith [S.le_H (x := y) trivial 0, d y, d (S.best 0)], fun y l => S.le_best trivial (by rw [Super.gap]; linarith [d y, d (S.best 0)])⟩

theorem exists_fixed (sup : ∀ (h : H) (x y : α), h • (x ⊔ y) = h • x ⊔ h • y) (inf : ∀ (h : H) (x y : α), h • (x ⊓ y) = h • x ⊓ h • y)
    (rank : ∀ (h : H) (x : α), rk (h • x) = rk x) (sub : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y) (lip : ∀ x y, f x ≤ f y + K * dist x y) (bd : ∀ x, f x ∈ Icc 0 B) :
    ∃ z : α, (∀ h : H, h • z = z) ∧ ∀ y b, (∀ h : H, f (h • y) ≤ b) → f z ≤ b := by
  have iso (h : H) (x y : α) : dist (h • x) (h • y) = dist x y := by simp only [dist_eq_excess_add_excess, exc, ← sup, rank]
  let S : Set ((α → ℝ) × ℝ) := {p | IsMean H f K p.1 ∧ 0 ≤ p.2 ∧ ∀ x, p.2 ≤ p.1 x}
  have compact : IsCompact S := ((isCompact_univ_pi fun _ => isCompact_Icc (a := 0) (b := B)).prod (isCompact_Icc (a := 0) (b := B))).of_isClosed_subset
    ((isClosed_isMean.preimage continuous_fst).and ((isClosed_le continuous_const continuous_snd).and
      (by rw [← iInter_ofPred]; exact isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop))))
    fun p m => ⟨fun x _ => m.1.mem x _ _ fun _ => bd _, m.2.1, (m.2.2 ⊥).trans (m.1.mem _ _ _ fun _ => bd _).2⟩
  obtain ⟨⟨c₀, M⟩, ⟨m₀, M0, l₀⟩, max⟩ := compact.exists_isMaxOn ⟨(f, 0), ⟨sub, lip, fun x a b k => by simpa using k 1⟩, le_rfl, fun x => (bd x).1⟩ continuous_snd.continuousOn
  let Good : Set α := {z | ∃ c, IsMean H f K c ∧ (∀ y, M ≤ c y) ∧ c z ≤ M ∧ ∀ y, c y ≤ M → y ≤ z}
  have mix {c c'} (m : IsMean H f K c) (m' : IsMean H f K c') (l : ∀ y, M ≤ c y) (l' : ∀ y, M ≤ c' y) : ∃ z ∈ Good, c z ≤ M ∧ c' z ≤ M := by
    obtain ⟨z, min, top⟩ := (m.mix m').exists_best bd
    have low (y) : M ≤ (c y + c' y) / 2 := by linarith [l y, l' y]
    have : (c z + c' z) / 2 ≤ M := max (a := (_, _)) ⟨m.mix m', M0.trans (low z), min⟩
    exact ⟨z, ⟨_, m.mix m', low, this, fun y k => top y (k.trans (low z))⟩, by linarith [l' z], by linarith [l z]⟩
  set r := sInf (rk '' Good)
  have near {z z'} : z ∈ Good → z' ∈ Good → dist z z' ≤ rk z + rk z' - 2 * r := fun ⟨c, m, l, _, top⟩ ⟨c', m', l', _, top'⟩ => by
    obtain ⟨w, g, a, b⟩ := mix m m' l l'
    have : r ≤ rk w := csInf_le ⟨0, forall_mem_image.2 fun _ _ => rk_nonneg _⟩ ⟨w, g, rfl⟩
    linarith [dist_triangle_left z z' w, dist_of_le (top w a), dist_of_le (top' w b)]
  have move (h : H) {z} : z ∈ Good → h • z ∈ Good := fun ⟨c, m, l, e, top⟩ => ⟨fun x => c (h⁻¹ • x),
    ⟨fun x y => by simpa only [sup, inf] using m.sub .., fun x y => iso h⁻¹ x y ▸ m.lip .., fun x a b k => m.mem _ a b fun g => mul_smul g h⁻¹ x ▸ k _⟩,
    fun _ => l _, by simpa, fun y k => sup_eq_right.1 (by simpa only [sup, smul_inv_smul] using congrArg (h • ·) (sup_eq_right.2 (top _ k)))⟩
  have (i : ℕ) : ∃ z ∈ Good, c₀ z ≤ M ∧ rk z ≤ r + 1 / (i + 1) := by
    obtain ⟨_, ⟨z, ⟨c, m, l, _, top⟩, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (Nonempty.image rk ((mix m₀ m₀ l₀ l₀).imp fun _ => And.left)) (lt_add_of_pos_right r (Nat.one_div_pos_of_nat (n := i)))
    obtain ⟨w, g, a, b⟩ := mix m₀ m l₀ l
    exact ⟨w, g, a, (rk_mono (top w b)).trans lt.le⟩
  choose z good low small using this
  have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  rw [mul_zero] at t
  obtain ⟨w, lim⟩ := cauchySeq_tendsto_of_complete (u := z) <| cauchySeq_of_le_tendsto_0' _
    (fun i j l => by linarith [near (good i) (good j), small i, small j, Nat.one_div_le_one_div (α := ℝ) l]) t
  have fix (h : H) : h • w = w := dist_le_zero.1 <| le_of_tendsto_of_tendsto' ((((Isometry.of_dist_eq (iso h)).continuous.tendsto _).comp lim).dist lim) t
    fun i => by rw [Function.comp_apply]; linarith [near (move h (good i)) (good i), small i, rank h (z i)]
  refine ⟨w, fix, fun y b k => ?_⟩
  calc f w ≤ c₀ w := (m₀.mem w _ (f w) fun h => by simp [fix]).1
    _ ≤ M := le_of_tendsto' (((LipschitzWith.of_le_add_mul' K m₀.lip).continuous.tendsto _).comp lim) low
    _ ≤ b := (l₀ y).trans (m₀.mem y 0 b fun h => ⟨(bd _).1, k h⟩).2

end lattice

variable {Ω : Lin} [Tensor Ω] {H ι : Type} [Group H] [Finite ι] {Λ : ℝ}

variable (H Ω) in
structure Action where
  σ : H → SitedFieldEmbedding Ω Ω
  one {ι : Type} [Finite ι] (X : Ω.Sub ι) : σ 1 X = X
  mul {ι : Type} [Finite ι] (g h) (X : Ω.Sub ι) : σ (g * h) X = σ g (σ h X)

namespace Action
variable (𝒜 : Action Ω H)

def field : SubField Ω := ⨅ h, .equalizer (𝒜.σ h) (.id Ω)

theorem field_iff {X : Ω.Sub ι} : 𝒜.field X ↔ ∀ h, 𝒜.σ h X = X := by simp [field]

variable [Complete Ω] {N : Ω.Sub ι}

theorem rawHull_le (n : 𝒜.field N) (l : 0 ≤ Λ) {A Z : Ω.Sub ι} {b : ℝ} (h : ∀ γ, exc Z (𝒜.σ γ A) ≤ b) : rawHull 𝒜.field Λ N A ≤ exc N Z + Λ * b := by
  let _ : MulAction H (Ω.Sub ι) := { smul := fun h X => 𝒜.σ h X, one_smul := 𝒜.one, mul_smul := 𝒜.mul }
  have smul (h : H) (X : Ω.Sub ι) : h • X = 𝒜.σ h X := rfl
  obtain ⟨K, fix, best⟩ := exists_fixed (H := H) (f := fun Z : Ω.Sub ι => exc N Z + Λ * exc Z A) (K := 1 + Λ) (B := rk N + Λ * Nat.card ι)
    (by simp [smul]) (by simp [smul]) (by simp [smul])
    (fun x y => by
      have := Super.excess_submodular₃ x y N
      simp only [excess_eq_rank_sub_rank_inf₂ N, excess_eq_rank_sub_rank_inf₂ _ N, inf_comm N] at this ⊢
      linarith [mul_le_mul_of_nonneg_left (Super.excess_submodular₃ x y A) l, rk_sup_add_inf x y])
    (fun x y => by
      linarith [excess_triangle₄ N y x, mul_le_mul_of_nonneg_left (excess_triangle₄ x y A) l, mul_le_mul_of_nonneg_left (excess_le_dist₂ x y) l, excess_le_dist₂ y x, dist_comm x y])
    fun x => ⟨add_nonneg (exc_nonneg ..) (mul_nonneg l (exc_nonneg ..)), add_le_add (excess_le_rk₂ ..) (mul_le_mul_of_nonneg_left ((excess_le_rk₂ ..).trans (rk_le_card _)) l)⟩
  refine (Maass.rawHull_le l (𝒜.field_iff.2 fix)).trans (best Z _ fun γ => add_le_add ?_ (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (h γ⁻¹)) l))
  · conv_lhs => rw [← 𝒜.field_iff.1 n γ]
    simp [smul]
  · conv_lhs => rw [← smul_inv_smul γ A]
    simp [smul]

theorem exists_points (n : 𝒜.field N) (l : 0 ≤ Λ) {A : Ω.Sub ι} {b : ℝ} (b0 : 0 ≤ b) (J : ℕ) (h : (J + Λ) * b ≤ rawHull 𝒜.field Λ N A) :
    ∃ γ : Fin J → H, J * b ≤ exc N (Finset.univ.inf fun j => 𝒜.σ (γ j) A) := by
  simpa using exists_greedy N (𝒜.σ · A) (c := J * b) b0 (fun Z _ lt => by
    by_contra! k
    linarith [𝒜.rawHull_le n l fun γ => (k γ).le]) J

end Action
end FormsAsCovers.Blur.Dense
