import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.DiagonalTranslates
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.CohomologyGrowth.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Main

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Function Finset Filter Topology MeasureTheory

variable [Datum] {ι κ α : Type} {r : ℕ} {ψ : G → ℝ} {t : ℝ} {L : (Γ → ℝ) → (Fin 2 → G) → ℝ} {c : ℕ → Set G →₀ ℝ}

theorem tendsto_prod_sub {l : Filter α} {a b : ι → α → ℝ} (t : ∀ i, Tendsto (fun x => a i x - b i x) l (𝓝 0)) (h : ∀ i, ∃ C, ∀ x, |b i x| ≤ C) (s : Finset ι) :
    Tendsto (fun x => ∏ i ∈ s, a i x - ∏ i ∈ s, b i x) l (𝓝 0) := by
  have o (i) : b i =O[l] fun _ => (1 : ℝ) := (isBoundedUnder_of (h i)).isBigO_one ℝ
  simp only [← Asymptotics.isLittleO_one_iff ℝ] at t ⊢
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons i s _ k =>
    have p : (fun x => ∏ i ∈ s, b i x) =O[l] fun _ => (1 : ℝ) := by simpa using Asymptotics.IsBigO.finsetProd (s := s) fun i _ => o i
    exact ((((t i).mul k).add ((o i).mul_isLittleO k)).add ((t i).mul_isBigO p)).congr (fun _ => by simp only [prod_cons]; ring) (by simp)

theorem Current.tendsto {M : Mesh ι} (B : Current κ M) {F : ℕ → Kernel ι κ} {F' : Kernel ι κ}
    (t : ∀ v x, Tendsto (fun p : ℕ × _ => F p.1 p.2 v x - F' p.2 v x) (atTop ×ˢ ⊤) (𝓝 0)) : Tendsto (B.map <| F ·) atTop (𝓝 (B.map F')) := by
  obtain ⟨C, S, b⟩ := B.bound
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt p C
  filter_upwards [(S.eventually_all.2 fun s _ => Metric.tendsto_nhds.1 (t s.1 s.2) δ d).curry] with n h
  have := b (δ⁻¹ • (F n - F')) fun g s m => by simpa [abs_of_pos d, inv_mul_le_one₀ d] using (h g s m).le
  rw [map_smul, map_sub, smul_eq_mul, abs_mul, abs_inv, abs_of_pos d, inv_mul_le_iff₀' d] at this; exact this.trans_lt l

theorem Imitates.isSeries (h : Imitates ψ t L c) : IsSeries L :=
  .limit (fun n => .sum (c n).support (c n) fun U m => isSeries_series (h.small n U m).1.measurableSet (h.small n U m).2) h.kernel

theorem Imitates.number [Finite ι] (h : Imitates ψ t L c) {D : Diagonal} {M : Mesh ι} (B : Current (Fin r × Fin 2) M) {e : Fin r → Fin 2 → ι}
    (f : ∀ i, D.Fits M (e i)) (inj : ∀ i, Injective (e i)) {k : Fin r → G → ℝ} (eigen : ∀ i, IsEigenfunction ψ t (k i))
    (eq : ∀ n, ∀ U ∈ Fintype.piFinset fun _ => (c n).support,
      B.map (fun g v x => ∏ i, D.theta ((U i).indicator 1) (e i) g v (x (i, 0)) (x (i, 1))) = ∏ i, ∫ u in U i, k i u) :
    B.number (cup fun i => lift L D.A (e i)) (slots r) = ∏ i, k i 1 := by
  let T (n φ g) := (c n).sum fun U a => a * series (U.indicator 1) φ g
  refine tendsto_nhds_unique (B.tendsto (F := fun n g v x => cup (fun i => lift (T n) D.A (e i)) g (place v x ∘ slots r, x)) fun v x => ?_)
    ((tendsto_finsetProd _ fun i _ => h.value (eigen i)).congr fun n => ?_)
  · have a (i v w x y) : Tendsto (fun p : ℕ × _ => lift (T p.1) D.A (e i) p.2 v w x y - lift L D.A (e i) p.2 v w x y) (atTop ×ˢ ⊤) (𝓝 0) := by
      simpa [tendstoUniformly_iff_tendsto, uniformity_eq_comap_nhds_zero, comp_def, lift] using (h.kernel (D.near_A.isLocal (e i) v w x y)).comp (· ∘ e i)
    have b (i u v x y) := (D.isLink (e i) h.isSeries).1.bounded ((u, v), x, y)
    have d (i u v w x y) : ∃ C, ∀ g, |(lift L D.A (e i)).d g u v w x y| ≤ C :=
      let ⟨_, p⟩ := b i v w x y; let ⟨_, q⟩ := b i u w x y; let ⟨_, s⟩ := b i u v x y
      ⟨_, fun g => norm_add_le_of_le (E := ℝ) (norm_sub_le_of_le (p g) (q g)) (s g)⟩
    have s (i u v w x y) : Tendsto (fun p : ℕ × _ => (lift (T p.1) D.A (e i)).d p.2 u v w x y - (lift L D.A (e i)).d p.2 u v w x y) (atTop ×ˢ ⊤) (𝓝 0) := by
      convert ((a i v w x y).sub (a i u w x y)).add (a i u v x y) using 2 <;> simp [Link.d]; ring
    exact tendsto_prod_sub (fun _ => s ..) (fun _ => (d ..).imp fun _ h _ => h _) _
  simp only [Finsupp.sum, prod_univ_sum, prod_mul_distrib]
  rw [sum_congr rfl fun U m => congrArg _ <| (eq n U m).symm.trans <| B.descent fun i =>
    have s := h.small n _ (Fintype.mem_piFinset.1 m i); D.links _ (f i) (inj i) (isSeries_series s.1.measurableSet s.2)]
  refine (B.sum ..).symm.trans (B.congr fun g v x _ => ?_)
  simp only [cup, Link.d, lift, T, Finsupp.sum, ← sum_sub_distrib, ← sum_add_distrib, ← mul_sub, ← mul_add, prod_univ_sum, prod_mul_distrib]

abbrev pair (π : Equiv.Perm (Fin r)) (i : Fin r) : Fin 2 → Fin r ⊕ Fin r := ![.inl i, .inr (π i)]

theorem prod_mem_products {W} (π : Equiv.Perm (Fin r)) {f : Fin r → _} (h : ∀ i, f i ∈ products (Fin 2) W) :
    (fun g => ∏ i, f i (g ∘ pair π i)) ∈ products _ W := by
  choose n a b e using fun i => Submodule.mem_span_set'.1 (h i)
  choose w m k using fun i j => (b i j).2
  convert (products (Fin r ⊕ Fin r) W).sum_mem (t := univ) fun (j : ∀ i, Fin (n i)) _ => Submodule.smul_mem _ (∏ i, a i (j i)) <|
    Submodule.subset_span ⟨Sum.elim (fun i => w i (j i) 0) ((fun i => w i (j i) 1) ∘ π.symm), by simp [m], rfl⟩ with g
  simp only [← e, k, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.prod_sum, Fin.prod_univ_two, prod_mul_distrib, Fintype.prod_sum_type]
  refine sum_congr rfl fun j _ => ?_
  congr 2; exact Fintype.prod_equiv π _ _ fun i => by rw [Sum.elim_inr, comp_apply (g := π.symm), π.symm_apply_apply]; rfl

theorem exists_relation (cont : Continuous ψ) (compact : HasCompactSupport ψ) (symm : ∀ u, ψ u⁻¹ = ψ u) (n : t ≠ 0) :
    ∃ r > 0, ∃ c : Equiv.Perm (Fin r) → ℝ, c ≠ 0 ∧ ∀ χ (k : Fin r → Fin r → G → ℝ), IsCycle χ → HasNumbers χ k →
      (∀ i j, IsEigenfunction ψ t (k i j)) → ∑ π, c π * ∏ i, k i (π i) 1 = 0 := by
  obtain ⟨D, current⟩ := exists_diagonal
  obtain ⟨L, rank, imitates⟩ := exists_imitates cont compact symm n
  have l : IsSeries L := (imitates .univ fun _ => ⟨_, univ_mem, by simp⟩).elim fun _ h => h.1.isSeries
  obtain ⟨W, mem⟩ : ∃ W, ∀ v w x y, L (orbit D.A id (standard v) (standard w) (standard x).pt (standard y).pt) ∈ products (Fin 2) W := by
    refine Eventually.exists (f := atTop) ?_
    simp only [eventually_all]; intro v w x y
    obtain ⟨N, a, b, e⟩ := rank _ (D.near_A.isLocal id (standard v) (standard w) (standard x).pt (standard y).pt)
    filter_upwards [eventually_all.2 fun j => eventually_all.2 fun i => eventually_ge_atTop {![a j, b j] i}] with W m
    convert (products (Fin 2) W).sum_mem (t := univ) fun j _ => Submodule.subset_span ⟨_, fun i => singleton_subset_iff.1 (m j i), rfl⟩
    ext; simp [e]
  obtain ⟨C, count⟩ := exists_coboundary W
  obtain ⟨r, big⟩ := ((tendsto_add_atTop_nat 1).eventually (Nat.eventually_pow_lt_factorial_sub (C * C) 0)).exists
  let ω (π : Equiv.Perm (Fin (r + 1))) := cup fun i => lift L D.A (pair π i)
  have h (π) : IsCochain (ω π) := isCochain_cup fun _ => D.isLink _ l
  obtain ⟨c, ne, Ξ, cochain, eq⟩ := count (n := 2 * r + 1) (fun π => alt (ω π)) (fun π => (h π).alt) (fun _ => (isCocycle_cup (r := r + 1) _).alt) (fun _ => alt_perm _)
    (fun π v x => by
      unfold alt; rw [← sum_fn]
      refine Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ (σ.sign : ℝ) ?_
      have := prod_mem_products π fun i =>
        have m (a b) := mem (v a ∘ pair π i) (v b ∘ pair π i) (x (σ (i, 0)) ∘ pair π i) (x (σ (i, 1)) ∘ pair π i)
        add_mem (sub_mem (m ⟨2 * i + 1, by omega⟩ ⟨2 * i + 2, by omega⟩) (m ⟨2 * i, by omega⟩ ⟨2 * i + 2, by omega⟩)) (m ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩)
      exact this)
    (by rwa [Fintype.card_sum, Fintype.card_perm, Fintype.card_fin, pow_add, ← mul_pow])
  refine ⟨r + 1, r.succ_pos, c, ne, fun χ k cycle numbers eigen => ?_⟩
  obtain ⟨M, fits, current⟩ := current (r + 1) r.succ_pos
  obtain ⟨B, 𝒮, small, total⟩ := current χ k cycle numbers
  obtain ⟨s, imitates, sub⟩ := imitates 𝒮 small
  have number (π) : B.number (alt (ω π)) (slots _) = _ * ∏ i, k i (π i) 1 := (B.number_alt _ (h π) (isCocycle_cup _)).trans <| congrArg _ <|
    imitates.number B (fun _ => fits ..) (by simp) (fun _ => eigen ..) fun n U m => total π U fun i => sub n (Fintype.mem_piFinset.1 m i)
  have : ∑ π, c π * B.number (alt (ω π)) (slots _) = 0 :=
    (B.sum ..).symm.trans ((B.congr fun g _ _ s => eq g _ _ (s.together _)).trans (B.number_coboundary (slots (r + 1)) cochain))
  simp only [number, mul_left_comm (c _), ← mul_sum] at this
  simpa using this

end SteinbergRankThree.Picard.Minors
