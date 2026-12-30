import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.MonomialIdealSums

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Forests Finset Filter Topology MeasureTheory
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H ι I κ : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  [Group Γ] [MulAction Γ P] [MulAction Γ H] {μ ρ τ : σ → H → P → ℝ≥0}

def Cuts.inIdeal (L : Cuts K P H) (ρ : σ → H → P → ℝ≥0) : Submodule ℤ L.Fun := AddSubgroup.toIntSubmodule
  { carrier := {s | ∃ τ, IsWeight τ ∧ L.Le s fun i g z => τ i g z * ρ i g z}
    zero_mem' := ⟨_, .const 1, .zero⟩
    add_mem' := fun ⟨_, a, h⟩ ⟨_, b, k⟩ => ⟨_, a.sup b, (h.trans fun _ _ _ => mul_le_mul_left le_sup_left _).add
      (k.trans fun _ _ _ => mul_le_mul_left le_sup_right _)⟩
    neg_mem' := Exists.imp fun _ h => ⟨h.1, h.2.neg⟩ }

theorem Cuts.inIdeal_mono (L : Cuts K P H) (l : ∀ᶠ i in σ.𝒰, ∀ g z, ρ i g z ≤ τ i g z) : L.inIdeal ρ ≤ L.inIdeal τ :=
  fun _ => Exists.imp fun _ h => ⟨h.1, h.2.mono fun _ => l.mono fun _ l g _ z _ => mul_le_mul_right (l g z) _⟩

theorem Label.mem_inIdeal [IsFoliation P Γ H] {L : Label K P Γ H} {j s} (m : s ∈ L.T j fun i g z => μ i g z * ρ i g z) (a : IsWeight μ) (b : IsWeight ρ) :
    s ∈ L.inIdeal ρ :=
  let ⟨_, t, h⟩ := (mem_T (a.mul b)).1 m; ⟨_, (IsMetric.size t).1.mul a, by simpa only [mul_assoc] using h⟩

namespace Crossing

variable (X : Crossing σ P Γ H ι I) (L : Label K P Γ H)

def Across (ρ : σ → H → P → ℝ≥0) : Prop := ∀ (R) {Z}, IsCompact Z → ∃ (R' : ℕ) (C : ℝ≥0) (F : Finset I), ∀ g ∈ Z, ∀ z ∈ region P R,
  ∃ (S : Finset ι) (δ : ι → F) (φ : _ → P), (∀ i t, ρ i g (φ t) = ρ i g z) ∧ (S : Set ι).Pairwise X.meets ∧ IsAnalyticPolydiscMap φ ∧
    (∀ t ∈ cube ι, φ t ∈ region P R' ∧ ∀ n ∈ S, X.θ n (δ n) g (φ t) ≤ ‖t n‖₊) ∧ ∃ t ∈ cube ι, φ t = z ∧ (∀ n, ‖t n‖₊ ≤ C * X.r n g z) ∧ ∀ n ∉ S, t n = 1

def beside (ρ : σ → H → P → ℝ≥0) (c : κ → ι → ℝ) : Submodule ℤ L.Fun :=
  ⨅ (S : Finset ι) (δ : ι → I) (β : ι → ℝ) (_ : (S : Set ι).Pairwise X.meets) (_ : ∀ k, ∃ n ∈ S, β n ≤ c k n),
    ⨆ n ∈ S, L.inIdeal fun i g z => ρ i g z * X.θ n (δ n) g z ^ expo (β n) i

variable {X L} {j : Cocycle σ P Γ} {s : L.Fun} {c : κ → ι → ℝ}

theorem mem_beside : s ∈ X.beside L ρ c ↔ ∀ (S : Finset ι) (δ : ι → I) (β : ι → ℝ), (S : Set ι).Pairwise X.meets → (∀ k, ∃ n ∈ S, β n ≤ c k n) →
    s ∈ ⨆ n ∈ S, L.inIdeal fun i g z => ρ i g z * X.θ n (δ n) g z ^ expo (β n) i := by simp only [beside, Submodule.mem_iInf]

theorem beside_inf {κ' : Type} {c' : κ' → ι → ℝ} (h : s ∈ X.beside L ρ c) (k : s ∈ X.beside L ρ c') : s ∈ X.beside L ρ fun p : κ × κ' => c p.1 ⊔ c' p.2 := by
  rw [mem_beside] at *
  refine fun S δ β m l => by_contra fun n => ?_
  have h := mt (h S δ β m) n; have k := mt (k S δ β m) n; push Not at h k
  obtain ⟨⟨a, h⟩, b, k⟩ := And.intro h k
  obtain ⟨n, m, l⟩ := l (a, b)
  exact l.not_gt (max_lt (h n m) (k n m))

variable [Fintype ι] [IsLamination P Γ H]

theorem beside_of_mem (w : IsWeight μ) (r : IsWeight ρ) (k) (m : s ∈ L.T j fun i g z => μ i g z * ρ i g z * X.weight (c k) i g z) : s ∈ X.beside L ρ c := by
  refine mem_beside.2 fun S δ β _ l => ?_
  obtain ⟨n, a, l⟩ := l k
  simp only [mul_assoc] at m
  refine Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem a (L.inIdeal_mono ?_ (Label.mem_inIdeal m w (r.mul (X.isWeight_weight _)))))
  filter_upwards [scaledExponent_mono l] with i l g z
  grw [weight, prod_le_prod_of_subset_of_le_one (subset_univ {n}) fun n _ _ => pow_le_one' (X.le_one n g z) _, prod_singleton, ← X.le,
    pow_le_pow_right_of_le_one' (X.le_one n g z) l]

variable [Fintype κ] [Nonempty κ]

theorem Across.le (x : X.Across ρ) (r : IsSchwarz ρ) (w : IsMetric μ) (k : j.Keeps fun i g z => μ i g z * ρ i g z) (c₀ : ∀ k, 0 ≤ c k)
    (m : s ∈ L.T j fun i g z => μ i g z * ρ i g z) (h : s ∈ X.beside L ρ c) :
    ∃ C, ∀ ν, IsMetric ν → (1 : Cocycle σ P Γ).Keeps ν → (∀ k, ∀ᶠ i in σ.𝒰, ∀ g z, X.weight (c k) i g z ≤ ν i g z) →
      L.Le s fun i g z => size C i * (μ i g z * ρ i g z * ν i g z) := by
  classical
  lamination_instances P Γ H
  obtain ⟨R, fund⟩ := IsLamination.cocompact (P := P) (Γ := Γ) L.isOpen_window L.nonempty
  obtain ⟨R', C, F, probe⟩ := x R L.bounded
  obtain ⟨m, t₀, h₀⟩ := (Label.mem_T (w.1.mul r.1)).1 m
  simp only [← mul_assoc] at h₀
  have w₀ := (IsMetric.size t₀).mul w
  obtain ⟨t₁, h₁⟩ := (w₀.eventually_le R' L.bounded).exists
  obtain ⟨t₂, h₂⟩ := (w.eventually_ge R L.bounded).exists
  obtain ⟨t₃, h₃⟩ := ((show IsWeight fun (i : σ) (_ : H) (_ : P) => univ.sup fun k => ∏ n, C ^ expo (c k n) i by ordinary).eventually_le R L.bounded).exists
  refine ⟨t₁ + t₃ - t₂, fun ν v k' l => ?_⟩
  have W := (IsMetric.size (t₁ + t₃ - t₂)).mul (w.mul v)
  obtain ⟨t₄, h₄⟩ := (W.eventually_ge R L.bounded).exists
  let far i g z := (if z ∈ region P R then 0 else 1) * (size t₀ i * μ i g z)
  have wf : IsWeight far := (IsWeight.of_bounded (ω := fun z => if z ∈ region P R then 0 else 1) fun _ => ⟨1, fun z _ => by split_ifs <;> simp⟩).mul w₀.1
  suffices L.Le s fun i g z => (size (t₁ + t₃ - t₂) i * (μ i g z * ν i g z) ⊔ far i g z) * ρ i g z by
    refine Label.le_of_schwarz m (by convert r.mul_left W using 4; dsimp; ring) ((k.mul_right k').mul_left (.const _)) ((W.sup_right wf).div W)
      (this.mono fun R => ?_) (R := R) .rfl fund (.of_forall fun i p m => by simp [far, m.2, div_self_le_one])
    obtain ⟨t, l⟩ := (W.eventually_ge R L.bounded).exists
    filter_upwards [l] with i l g a z b
    dsimp only [Pi.mul_apply]
    rw [mul_right_comm (μ ..), ← mul_assoc (size ..) _ (ρ ..), ← mul_assoc (_ / _), div_mul_cancel₀ _ ((size_pos ..).trans_le (l g (subset_closure a) z b)).ne']
  let J := {x : Finset ι × (ι → F) × (ι → κ) // s ∈ ⨆ n ∈ x.1, L.inIdeal fun i g z => ρ i g z * X.θ n (x.2.1 n) g z ^ expo (c (x.2.2 n) n) i}
  choose u e using fun x : J => (Submodule.mem_iSup_finset_iff_exists_sum ..).1 x.2
  choose τ wτ le using fun x n => show ∃ _, _ from (u x n).2
  let v (y : Option (J × ι)) := y.elim s fun y => u y.1 y.2
  let B (y : Option (J × ι)) := y.elim (fun i g z => size t₀ i * μ i g z * ρ i g z) fun (x, n) i g z =>
    τ x n i g z * (ρ i g z * X.θ n (x.1.2.1 n) g z ^ expo (c (x.1.2.2 n) n) i)
  have wθ (x : J) (n) := (X.isWeight_θ n (x.1.2.1 n)).power (.expo (c (x.1.2.2 n) n))
  obtain ⟨t₅, h₅⟩ := (eventually_all.2 fun x => eventually_all.2 fun n =>
    ((wτ x n).eventually_le R' L.bounded).and (((wτ x n).mul (wθ x n)).eventually_le R' L.bounded)).exists
  refine (Cuts.Models.var none).le (s := v) (ρ := B) (Option.rec (w₀.1.mul r.1) fun y => (wτ ..).mul (r.1.mul (wθ ..))) (Option.rec h₀ fun _ => le ..) ?_
  filter_upwards [r.uniform, eventually_all.2 fun x : J => ((Cuts.Models.var (L := L.toCuts) none).sub
    (.sum (F := x.1.1) fun n _ => .var (some (x, n)))).null (s := v) (by simp [v, e]) B] with 𝕜 r null
  obtain ⟨t₆, r⟩ := r R' _ L.bounded
  filter_upwards [eventually_all.2 null, L.shadow_obeys 𝕜 v B] with ⟨g, f⟩ null ⟨win, fn, ob⟩ R₀ ε o
  filter_upwards [h₁, h₂, h₃, h₄, r, eventually_all.2 l, eventually_all.2 (null · R' (t₄ - t₆)), ob none R₀, eventually_all.2 (ob · R'),
    eventually_all.2 fun x => eventually_all.2 fun n => (h₅ x n).1.and (h₅ x n).2] with i h₁ h₂ h₃ h₄ r l null ob₀ ob h₅ z z₀
  refine le_mul_of_one_le_of_le (by simp [o.le]) ?_
  have win := subset_closure (win i); dsimp only at *
  obtain e | pos := eq_zero_or_pos (ρ i (g i) z)
  · simpa [B, e] using ob₀.2 z z₀
  by_cases zR : z ∈ region P R; swap
  · grw [← le_sup_right]; simpa [far, zR, B] using ob₀.2 z z₀
  obtain ⟨S, δ, φ, same, meet, pr, lie, t, tc, e, tr, one⟩ := probe _ win z zR
  have big (y) (m : y ∈ region P R') : ‖f i none y‖₊ ≤ size t₁ i * ρ i (g i) y := ((ob none).2 y m).trans (mul_le_mul_left (h₁ _ win y m) _)
  grw [← le_sup_left]; nth_rw 1 [← e]
  refine ((pr (fn i none)).le_of_lacks (mul_pos (size_pos t₄ i) pos) (fun t m => same i t ▸ big _ (lie t m).1) tc (W := size t₃ i * ν i (g i) z)
    fun α => ?_).trans (max_le (mul_le_mul_left (h₄ _ win _ zR) _) (by grw [← h₂ _ win _ zR, mul_right_comm]; simp [← mul_assoc, ← size_add]))
  by_cases! d : ∃ k, ∀ n ∈ S, expo (c k n) i ≤ α n
  · obtain ⟨k, d⟩ := d; right
    grw [← l k, ← Finset.sup_le_iff.1 (h₃ _ win _ zR) k (mem_univ k), weight, ← prod_mul_distrib]
    refine prod_le_prod fun n _ => ?_
    grw [← mul_pow, ← tr]
    by_cases m : n ∈ S; exacts [pow_le_pow_right_of_le_one' (tc n) (d n m), by simp [one n m]]
  left
  let S' := {n ∈ S | ∃ k, α n < expo (c k n) i}
  choose! b lt min using fun n (m : n ∈ S') => Set.exists_min_image {k | α n < expo (c k n) i} (c · n) (Set.toFinite _) (mem_filter.1 m).2
  let x : J := ⟨(S', δ, b), mem_beside.1 h _ _ _ (meet.mono (filter_subset _ S)) fun k =>
    (d k).imp fun n h => have m : n ∈ S' := mem_filter.2 ⟨h.1, k, h.2⟩; ⟨m, min n m k h.2⟩⟩
  rw [← sub_add_cancel (fun t => f i none (φ t)) (∑ n ∈ S', fun t => f i (some (x, n)) (φ t))]
  refine add_mem (lacks_of_small fun t m => ?_) (sum_mem fun n k => ?_)
  · have := r _ win (size t₁ i ⊔ size t₅ i) _ (f i none - ∑ n ∈ S', f i (some (x, n)))
      (sub_mem ⟨fn _ _, fun y m => (big y m).trans (mul_le_mul_left le_sup_left _)⟩ (sum_mem fun n _ => ⟨fn _ _, fun y m => ((ob _).2 y m).trans <| by
        dsimp only [B, Option.elim, Pi.smul_apply, smul_eq_mul]
        grw [← le_sup_right, ← (h₅ x n).2 _ win y m, mul_assoc, mul_comm (ρ ..)]⟩)) (null x) _ (lie t m).1
    simpa [same, ← size_add] using this
  refine (pr (fn i _)).mem_lacks (mul_pos (size_pos ..) pos) (S := {n}) (B := size t₅ i * ρ i (g i) z) (by simpa using lt n k) fun t m => ?_
  grw [(ob _).2 _ (lie t m).1, sup_singleton, ← (lie t m).2 n (mem_filter.1 k).1, ← (h₅ x n).1 _ win _ (lie t m).1, ← same i t, mul_assoc]; rfl

variable {p : Polarisation P Γ} {top : ι → ℝ}

theorem Room.mem_hull_of_le (h : X.Room p μ top) (μw : IsWeight μ) (μk : j.Keeps μ) (c₀ : ∀ k, 0 ≤ c k) (c₁ : ∀ k, c k ≤ top) (m : s ∈ L.sections j)
    (l : ∃ C, ∀ ν, IsMetric ν → (1 : Cocycle σ P Γ).Keeps ν → (∀ k, ∀ᶠ i in σ.𝒰, ∀ g z, X.weight (c k) i g z ≤ ν i g z) →
      L.Le s fun i g z => size C i * (μ i g z * ν i g z))
    {F} (o : IsOpen F) (conv : Convex ℝ F) (cF : ∀ k, c k ∈ F) : s ∈ ⨆ a ∈ F, L.T j fun i g z => μ i g z * X.weight a i g z := by
  lamination_instances P Γ H
  have this (k) : Tendsto (fun w : ℝ => fun n => w * (1 - w) * ⌊c k n / w⌋₊) (𝓝[>] 0) (𝓝 (c k)) := tendsto_pi_nhds.2 fun n => by
    convert ((tendsto_nat_floor_mul_div_atTop (c₀ k n)).comp tendsto_inv_nhdsGT_zero).mul ((tendsto_id.const_sub 1).mono_left nhdsWithin_le_nhds) using 2
      <;> simp [div_eq_mul_inv]; ring
  obtain ⟨w, aF, w₀, w₁⟩ := ((eventually_all.2 fun k => (this k).eventually_mem (o.mem_nhds (cF k))).and (Ioo_mem_nhdsGT one_pos)).exists
  have t₀ := mul_pos w₀ (sub_pos.2 w₁)
  obtain ⟨u, u₀, u₁⟩ := exists_between (show w * (1 - w) < w by nlinarith)
  generalize w * (1 - w) = t at *
  obtain ⟨θ, ρ, wide, e, nef⟩ := h w w₀
  let r k g z := ∏ n, X.r n g z ^ ⌊c k n / w⌋₊
  have n (k) : IsNef fun (_ : σ) g z => θ z * r k g z := nef _ fun n => by gcongr; exact c₁ k n
  have n₀ : IsNef fun (_ : σ) (_ : H) => θ := by simpa using nef 0 (by simp)
  have one (k g z) : r k g z ≤ 1 := prod_le_one fun n _ => pow_le_one' (X.le_one n g z) _
  have inv (k) (γ : Γ) (g z) : r k (γ • g) (γ • z) = r k g z := by simp [r, X.invariant]
  have wt : IsWeight fun (_ : σ) g z => univ.sup (r · g z) := .finsetSup fun k _ => .prod fun n _ => (X.isWeight n).pow _
  obtain ⟨C, l⟩ := l
  have : s ∈ L.T j fun i g z => μ i g z * univ.sup (r · g z) ^ expo u i := by
    refine (Label.mem_T (μw.mul (wt.power (.expo u)))).2 ⟨m, ⌈C⌉, ?_⟩
    simp only [← mul_assoc]
    refine le_of_approx (by simpa only [NNReal.mul_finset_sup] using isNef_sup n) n₀ (fun g z => Finset.sup_le fun k _ => one k g z)
      ((IsNef.size ⌈C⌉).mul (wide.isNef p.ample)) (e.mono fun i e g z => by rw [e, mul_assoc]) (t₀.trans u₀).le u₁ fun η q => ?_
    refine (l _ (((IsMetric.const q).sup_left wt).power (.expo w)) (.of_invariant (by simp [inv])) fun k => ?_).trans fun i g z => by
      dsimp only; grw [mul_assoc, ← Int.le_ceil]
    filter_upwards [X.weight_anti (a := fun n => ⌊c k n / w⌋₊ * w) (b := c k) fun n => (le_div_iff₀ w₀).1 (Nat.floor_le (div_nonneg (c₀ k n) w₀.le)),
      eventually_all.2 fun n => eventually_exponent_nat_mul ⌊c k n / w⌋₊ w] with i a b g z
    grw [a, ← le_max_left, ← le_sup (mem_univ k)]; simp only [weight, b, pow_mul, prod_pow, r, le_rfl]
  refine ((skoda n inv (wide.mul_right (n₀.power (.expo (w - u)))) one μk ?_ t₀.le u₀).trans (iSup₂_le fun a ⟨a₀, a₁⟩ => ?_)) this
  · filter_upwards [e, eventually_exponent_eq_add_sub (t₀.trans u₀).le u₁.le] with i e a g z; rw [e, a]; ring
  refine le_iSup₂_of_le (fun n => ∑ k, ⌊c k n / w⌋₊ * a k) ?_ (T_mono ?_)
  · convert conv.sum_mem (t := univ) (w := (a · / t)) (fun k _ => div_nonneg (a₀ k) t₀.le) (by rw [← sum_div, a₁, div_self t₀.ne']) fun k _ => aF k
    rw [Finset.sum_apply]; exact sum_congr rfl fun k _ => by simp; field
  filter_upwards [eventually_all.2 fun n => scaledExponent_sum (S := univ) fun k _ => mul_nonneg (Nat.cast_nonneg ⌊c k n / w⌋₊) (a₀ k),
    eventually_all.2 fun n => eventually_all.2 fun k => eventually_exponent_nat_mul ⌊c k n / w⌋₊ (a k)] with i a b g z
  simp only [weight, a, b, r, ← prod_pow, ← prod_pow_eq_pow_sum, pow_mul]; rw [Finset.prod_comm]


theorem Across.dim_le (x : X.Across ρ) (r : IsSchwarz ρ) (w : IsMetric μ) (k : j.Keeps fun i g z => μ i g z * ρ i g z)
    (h : X.Room p (fun i g z => μ i g z * ρ i g z) top) (fin : dim (L.sections j) ≠ ⊤) (c₀ : ∀ k, 0 ≤ c k) (c₁ : ∀ k, c k ≤ top) {N}
    (m : N ≤ L.T j fun i g z => μ i g z * ρ i g z) (l : ∀ s ∈ N, s ∈ X.beside L ρ c) {ε : ℝ} (o : 0 < ε) :
    dim N ≤ dim (⨆ k, L.T j fun i g z => μ i g z * ρ i g z * X.weight (c k · - ε) i g z) := by
  let T a := L.T j fun i g z => μ i g z * ρ i g z * X.weight a i g z
  have anti : Antitone T := fun a b l => T_mono ((X.weight_anti l).mono fun i l g z => by grw [l])
  have e : T 0 = L.T j fun i g z => μ i g z * ρ i g z := by simp [T, weight]
  refine dim_le_of_slabs anti (fun _ => e ▸ T_mono (.of_forall fun _ _ _ => mul_le_of_le_one_right' (X.weight_le_one ..)))
    (ne_top_of_le_ne_top fin (dim_mono inf_le_left)) (e ▸ m) (fun t B b s ⟨u, y⟩ => ?_) o
  obtain rfl | n := B.eq_empty_or_nonempty
  · simp [show s = 0 by simpa using y]
  have := n.to_subtype
  rw [iSup_subtype'] at y
  have c₂ (q : κ × B) : 0 ≤ c q.1 ⊔ q.2.1 ⊓ top := le_sup_of_le_left (c₀ _)
  refine h.mem_hull_of_le (w.1.mul r.1) k c₂ (fun _ => sup_le (c₁ _) inf_le_right) (m u).1 (x.le r w k c₂ (m u) (beside_inf (l s u) (c' := fun b : B => b.1 ⊓ top)
    (Submodule.iSup_induction _ (motive := (· ∈ X.beside L ρ _)) y (fun b s m => beside_of_mem w.1 r.1 b (anti inf_le_left m)) (zero_mem _) fun _ _ => add_mem)))
    (F := {a | deficit c a < t}) (isOpen_lt (by unfold deficit; fun_prop) (by fun_prop))
    (by simpa using (convexOn_deficit c).convex_lt t) fun k => (sum_le_sum fun x _ => ?_).trans_lt (b _ k.2.2 k.1)
  have := c₁ x.1 x.2; simp only [Pi.sup_apply, Pi.inf_apply]; grind

end Crossing

end SteinbergRankThree.Lam
