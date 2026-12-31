import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Ideal
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Separation
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Weights

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Set Function
open scoped NNReal

variable [Datum] {σ : Scale} {𝕜 : Coef} {ι α : Type} [Fintype ι] [DecidableEq ι] {a b : ι} {γ δ : GL (Fin 3) ℚ_[ℓ]} {ψ : Gt → ℝ}

theorem isGraph_smul (n : a ≠ b) (𝕜) (γ : GL (Fin 3) ℚ_[ℓ]) : IsGraph 𝕜 b fun z : ι → Hs => γ • z a := ⟨by is_fn, by simp [n]⟩

theorem isGraph_const {y : Hs} (h : 𝕜.Has y) (a : ι) : IsGraph 𝕜 a fun _ : ι → Hs => y := ⟨isFn_point h, by simp⟩

theorem isCoprime_graphs (n : a ≠ b) (h : ∀ z : Hs, γ • z ≠ δ • z) : IsCoprime (isGraph_smul n 𝕜 γ).ideal (isGraph_smul n 𝕜 δ).ideal := by
  obtain ⟨e, f, h⟩ := exists_separator h
  let e : Fn 𝕜 (ι → Hs) := ⟨fun z => e (z a, z b), mem_Fn.2 ((f.mono bot_le).comp (by is_fn))⟩
  exact Ideal.isCoprime_iff_exists.2 ⟨1 - e, IsGraph.mem_ideal _ (by simp [e, n, h]), e, IsGraph.mem_ideal _ (by simp [e, n, h]), by simp⟩

theorem exists_cutoff {P : Type} [Leaf P] (e : Fn 𝕜 P) (m n : ℕ) :
    ∃ f : Fn 𝕜 P, e ^ m ∣ f ∧ (1 - e) ^ n ∣ 1 - f ∧ ∀ z, ‖f.1 z‖₊ ≤ (1 ⊔ ‖e.1 z‖₊) ^ (m + n) := by
  induction m generalizing n with
  | zero => exact ⟨1, by simp [one_le_pow₀]⟩
  | succ m i => induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n j =>
      obtain ⟨⟨f, a, b, c⟩, g, p, q, r⟩ := And.intro (i (n + 1)) j
      refine ⟨e * f + (1 - e) * g, dvd_add (pow_succ' e m ▸ mul_dvd_mul_left e a) (p.mul_left _), ?_, fun z => ?_⟩
      · convert dvd_add (b.mul_left e) (pow_succ' (1 - e) n ▸ mul_dvd_mul_left (1 - e) q) using 1; ring
      · have : ‖1 - e.1 z‖₊ ≤ 1 ⊔ ‖e.1 z‖₊ := by simpa [sub_eq_add_neg] using IsUltrametricDist.nnnorm_add_le_max 1 (-e.1 z)
        refine (IsUltrametricDist.nnnorm_add_le_max (e.1 z * f.1 z) ((1 - e.1 z) * g.1 z)).trans (max_le ?_ ?_) <;> rw [nnnorm_mul]
        exacts [(mul_le_mul' (le_max_right 1 _) (c z)).trans_eq (by ring), (mul_le_mul' this (r z)).trans_eq (by ring)]

theorem exists_vanishing {φ : α → (ι → Hs) → Hs} (h : ∀ k, IsGraph 𝕜 b (φ k)) {n : α → σ → ℕ} (c : ∀ k, IsCount (n k)) (F : Finset α)
    (p : (F : Set α).Pairwise fun k l => IsCoprime (h k).ideal (h l).ideal) (f : σ → Fn 𝕜 (ι → Hs)) (m : IsMult fun i => (f i).1)
    (e : ∀ k ∈ F, IsNull fun i => taylorAlong (n k i) b (φ k) (f i).1) :
    ∃ g : σ → Fn 𝕜 (ι → Hs), IsMult (fun i => (g i).1) ∧ IsNull (fun i => (g i).1) ∧ ∀ k ∈ F, ∀ i, f i - g i ∈ (h k).ideal ^ n k i := by
  induction F using Finset.cons_induction with
  | empty => exact ⟨0, .const 0, .zero, by simp⟩
  | cons k F d j =>
    obtain ⟨g, u, v, w⟩ := j (p.mono (by simp)) fun l m => e l (by simp [m])
    obtain ⟨x', x₁, x, x₂, q⟩ := Ideal.isCoprime_iff_exists.1
      (IsCoprime.prod_right (t := F) fun l m => p (x := k) (by simp) (y := l) (by simp [m]) (by grind))
    obtain rfl := eq_sub_of_add_eq q
    choose y y₁ y₂ y₃ using fun i => exists_cutoff x (∑ l ∈ F, n l i) (n k i)
    have s : IsCount (∑ l ∈ F, n l) := Finset.sum_induction _ IsCount (fun _ _ => .add) (.const 0) fun l _ => c l
    have Y : IsMult fun i => (y i).1 := ⟨⟨𝕜, .of_forall fun i => mem_Fn.1 (y i).2⟩, fun R => by
      obtain ⟨B, l⟩ := (mem_Fn.1 x.2).exists_bound
      refine ((s.add (c k)).pow_le_size (1 ⊔ ℓ ^ (B * (R + 1)))).imp fun t h => h.mono fun i h z m => ?_
      grw [y₃, l R z m, ← h, Finset.sum_apply]⟩
    have o := isOper_taylorAlong (a := b) (c k) (h k).isFn
    refine ⟨fun i => g i + y i * ((h k).tay (n k i) (f i) - (h k).tay (n k i) (g i)), u.add (Y.mul ((o.isMult m).sub (o.isMult u))),
      v.add (((e k (by simp)).sub (o.isNull u v)).mul_left Y), (Finset.forall_mem_cons _ _).2 ⟨fun i => ?_, fun l m i => ?_⟩⟩
    · convert add_mem ((h k).sub_tay_mem (n k i) (f i - g i))
        (Ideal.mul_mem_right ((h k).tay (n k i) (f i - g i)) _ (Ideal.mem_of_dvd _ (y₂ i) (Ideal.pow_mem_pow x₁ _))) using 1
      rw [map_sub]; ring
    · rw [← sub_sub]
      exact sub_mem (w l m i) (Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (y₁ i) (Ideal.pow_le_pow_right
        (Finset.single_le_sum (f := (n · i)) (by simp) m) (Ideal.pow_mem_pow ((Ideal.prod_le_inf.trans (Finset.inf_le m)) x₂) _))))

theorem nnnorm_coord_sub_eq (y z : Hs) : ‖coord y - coord z‖₊ = ‖y.vec - z.vec‖₊ :=
  eq_of_forall_ge_iff fun c => by simp [pi_nnnorm_le_iff, Fin.forall_fin_succ, Hs.coord_eq]

variable (a b) in
theorem exists_le_gap_pow (R) : ∃ R', ∃ C ≥ (1 : ℝ≥0), ∀ z ∈ region (ι → Hs) R, ∀ 𝕜 B n (γ : GL (Fin 3) ℚ_[ℓ]), ∀ f ∈ Sec 𝕜 (region _ R') fun _ => B,
    (gap (γ • z a) (z b) ^ n ≠ 1 → taylorAlong n b (fun z : ι → Hs => γ • z a) f = 0) → ‖f z‖₊ ≤ B * C ^ n * gap (γ • z a) (z b) ^ n := by
  obtain ⟨R', l, h⟩ := exists_region_of_gap R
  obtain ⟨C, k⟩ := exists_gap_le R'
  refine ⟨R', 1 ⊔ ℓ ^ (R' + 1) * C, le_sup_left, fun z m 𝕜 B n γ f s e => ?_⟩
  have m' := region_mono l m
  by_cases c : gap (γ • z a) (z b) ^ n = 1
  · rw [c, mul_one]; exact le_mul_of_le_of_one_le (s.2 z m') (one_le_pow₀ le_sup_left)
  have p := h (γ • z a) _ (mem_region_pi.1 m b) fun e => c (by simp [e])
  have := sub_taylorAlong_le (a := b) (φ := fun z : ι → Hs => γ • z a) s p m' n
  rw [e c, Pi.zero_apply, sub_zero, nnnorm_coord_sub_eq] at this
  grw [this, (k _ (mem_region_pi.1 m' b) _ p).2, gap_comm, ← le_max_right]; exact le_of_eq (by ring)

theorem exists_taylorAlong_eq_zero (d : a ≠ b) (γ : GL (Fin 3) ℚ_[ℓ]) (R) : ∃ R', ∀ 𝕜 B n,
    ∀ f ∈ Sec 𝕜 (region (ι → Hs) R') fun z => B * gap (γ • z a) (z b) ^ n, ∀ z ∈ region _ R, taylorAlong n b (fun z : ι → Hs => γ • z a) f z = 0 := by
  obtain ⟨R₁, h⟩ := (isGraph_smul d ⊥ γ).isFn.exists_mapsTo R
  obtain ⟨C, k⟩ := exists_gap_le (R ⊔ R₁)
  refine ⟨R ⊔ R₁, fun 𝕜 B n f s z m => ?_⟩
  obtain ⟨_, e⟩ := (IsGraph.eventually_slice ⟨f, mem_Fn.2 s.1⟩ z b).exists
  obtain ⟨r, p, l⟩ := exists_pos_mul_lt one_pos (height (γ • z a))
  refine congrFun (taylorPoly_eq_zero_of_le (B := B * C ^ n) e p fun y q => ?_) _
  have u : γ • z a ∈ region Hs (R ⊔ R₁) := region_mono le_sup_right (h m)
  have v : y ∈ region Hs (R ⊔ R₁) := by rwa [mem_region_iff_height, height_eq_of_mem_disc (by rwa [mul_comm]) q, ← mem_region_iff_height]
  refine (s.2 (update z b y) (mem_region_pi.2 ((forall_update_iff z fun _ y => y ∈ region Hs _).2
    ⟨v, fun c _ => region_mono le_sup_left (mem_region_pi.1 m c)⟩))).trans ?_
  simp only [update_self, update_of_ne d]
  grw [gap_comm, (k _ v _ u).1, nnnorm_coord_sub_eq, mul_pow, mul_assoc]

namespace IsEdge

variable (h : IsEdge ψ)
include h

omit [Fintype ι] [DecidableEq ι] in
theorem graphWeight_eq {i : σ} {g : ι → G} {z : ι → Hs} {δ} (n : gap (unitMat δ • z a) (z b) ^ expo (ψ (shift (g a) (g b) δ)) i ≠ 1) :
    graphWeight a b ψ i g z = gap (unitMat δ • z a) (z b) ^ expo (ψ (shift (g a) (g b) δ)) i :=
  finprod_eq_single _ δ fun ε d => by_contra fun m => d (h.sparse.subsingleton (g a) (g b) (z a) (z b)
    ⟨fun e => m (by simp [e]), fun e => m (by simp [e])⟩ ⟨fun e => n (by simp [e]), fun e => n (by simp [e])⟩)

omit [Fintype ι] [DecidableEq ι] in
theorem graphWeight_le (a b : ι) (i : σ) (g z δ) : graphWeight a b ψ i g z ≤ gap (unitMat δ • z a) (z b) ^ expo (ψ (shift (g a) (g b) δ)) i :=
  (eq_or_ne _ 1).elim (fun e => (graphWeight_le_one ..).trans e.ge) fun n => (h.graphWeight_eq n).le

omit [Fintype ι] [DecidableEq ι] in
theorem exists_graphWeight_eq (a b : ι) (i : σ) (g z) :
    ∃ δ, graphWeight a b ψ i g z = gap (unitMat δ • z a) (z b) ^ expo (ψ (shift (g a) (g b) δ)) i := by
  by_contra! n
  have e (δ) := not_imp_comm.1 h.graphWeight_eq (n δ)
  exact n 1 ((finprod_eq_one_of_forall_eq_one e).trans (e 1).symm)

theorem exists_le_graphWeight (a b : ι) (R) : ∃ R' c, ∀ᶠ i : σ in σ.𝒰, ∀ g 𝕜 B, ∀ f ∈ Sec 𝕜 (region _ R') fun _ => B, ∀ z ∈ region (ι → Hs) R,
    (∀ δ, ψ (shift (g a) (g b) δ) ≠ 0 → gap (unitMat δ • z a) (z b) ≠ 1 →
      taylorAlong (expo (ψ (shift (g a) (g b) δ)) i) b (fun z : ι → Hs => unitMat δ • z a) f = 0) → ‖f z‖₊ ≤ B * size c i * graphWeight a b ψ i g z := by
  obtain ⟨R', C, p, k⟩ := exists_le_gap_pow a b R
  obtain ⟨t, l⟩ := h.finite.bddAbove
  obtain ⟨c, e⟩ := (IsCount.expo (σ := σ) t).pow_le_size C
  refine ⟨R', c, ?_⟩
  filter_upwards [e, h.finite.eventually_all.2 fun _ m => scaledExponent_mono (σ := σ) (l m)] with i e l g 𝕜 B f s z m v
  obtain ⟨δ, q⟩ := h.exists_graphWeight_eq a b i g z
  grw [q, ← e, ← pow_le_pow_right₀ p (l _ ⟨shift (g a) (g b) δ, rfl⟩)]
  exact k z m 𝕜 B _ _ f s fun n => v δ (fun e => n (by simp [e])) fun e => n (by simp [e])

end IsEdge

end SteinbergRankThree.Lam
