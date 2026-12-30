import Gln.GaussianModel.SteinbergRankThree.Surface.FatPointVanishing

noncomputable section
namespace SteinbergRankThree.Gauss.Count.Lagrange
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology Finset Function
variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] {n : ℕ} (T : Frame Ω G P) (ψ : Fin n → Profile G) {c ε : ℝ}

def kern (z : Fin n → P) : Ω.Sub Unit := T.space ⊓ univ.inf fun i => T.K (z i) (ψ i)

def least : ℝ := ⨅ z, rk (kern T ψ z)

def bumps (g : Fin n → G) : Profile G := univ.sup fun i => (ψ i).about (g i)

theorem le_bumps (g : Fin n → G) (i) : (ψ i).about (g i) ≤ bumps ψ g := le_sup (f := fun i => (ψ i).about (g i)) (mem_univ i)

theorem K_bumps (g : Fin n → G) (x : P) : T.K x (bumps ψ g) = kern T ψ (g · • x) := by simp only [bumps, kern, T.K_finsetSup, T.K_smul]

theorem least_le (z) : least T ψ ≤ rk (kern T ψ z) := ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => rk_nonneg _⟩ z

theorem kern_update_update (z j φ y) : kern T (update ψ j φ) (update z j y) = kern T (update ψ j 0) z ⊓ T.K y φ := by
  have e (z φ) : kern T (update ψ j φ) z = (univ.erase j).inf (fun i => T.K (z i) (ψ i)) ⊓ T.K (z j) φ := by
    rw [kern]; nth_rw 1 [← insert_erase (mem_univ j)]
    rw [inf_insert, update_self, ← inf_assoc, inf_of_le_right (T.K_le ..), inf_comm]
    congr 1; exact inf_congr rfl (by simp +contextual)
  rw [e, e, update_self, T.K_zero, inf_assoc, inf_of_le_right (T.K_le ..)]
  congr 1; exact inf_congr rfl (by simp +contextual)

theorem kern_update (z j φ) : kern T (update ψ j φ) z = kern T (update ψ j 0) z ⊓ T.K (z j) φ := by
  simpa using kern_update_update T ψ z j φ (z j)

theorem le_least [Nonempty P] : T.unit * (T.width ^ 2 - ∑ i, (ψ i).area) ≤ least T ψ := le_ciInf fun z => by
  have := (Jets.excess_finsetInf_le_sum₉ univ T.space fun i => T.K (z i) (ψ i)).trans (sum_le_sum fun i _ => T.excess_space_le₂ ..)
  rw [excess_eq_rank_sub_rank_inf₂, T.rk_space, ← mul_sum] at this
  unfold kern; linarith

variable [Complete Ω] {S : Surface Ω G P} {T ψ}

theorem wide_bumps (m : T ∈ S.frames) (w : ∀ i, S.Wide T (ψ i)) (g) : S.Wide T (bumps ψ g) :=
  sup_induction (p := S.Wide T) (S.fits_zero m).toWide
    (fun _ a _ b => ⟨m, by rw [peak_sup, mul_max_of_nonneg _ _ S.bound_pos.le]; exact max_le a.wide b.wide⟩)
    fun i _ => ⟨m, by simpa using (w i).wide⟩

theorem wide_update (w : ∀ i, S.Wide T (ψ i)) (j) {φ} (f : S.Wide T φ) (i) : S.Wide T (update ψ j φ i) := by grind

theorem exists_filter {s : Set P} (d : ∃ᶠ x in S.generic, x ∈ s) : ∃ L : Filter (Fin n → P), (∃ᶠ z in L, ∀ i, z i ∈ s) ∧
    ∀ ψ, (∀ i, S.Wide T (ψ i)) → ∀ c, least T ψ < c → ∀ᶠ z in L, rk (kern T ψ z) < c := by
  have := S.nonempty
  have h (t : Finset (Fin n)) : ∃ L : Filter (Fin n → P), (∃ᶠ z in L, ∀ i ∈ t, z i ∈ s) ∧
      ∀ ψ, (∀ i, S.Wide T (ψ i)) → ∀ c x, rk (kern T ψ x) < c → ∀ᶠ z in L, rk (kern T ψ (t.piecewise z x)) < c := by
    induction t using Finset.induction with
    | empty => exact ⟨⊤, by simp, by simp⟩
    | insert j t _ h =>
      obtain ⟨L, a, b⟩ := h
      refine ⟨(L.curry S.generic).map fun p => update p.1 j p.2, ?_, fun ψ w c x l => ?_⟩
      · rw [frequently_map, frequently_curry_iff]
        exact a.mono fun z h => d.mono fun y k => by grind
      rw [eventually_map, eventually_curry_iff]
      filter_upwards [b ψ w c x l] with z l
      filter_upwards [(S.isMeet_pow (w j) (kern T (update ψ j 0) (t.piecewise z x))).eventually_le (half_pos (sub_pos.2 l))] with y h
      have e : (insert j t).piecewise (update z j y) x = update (t.piecewise z x) j y := by ext i; grind [Finset.piecewise]
      have h := h (t.piecewise z x j)
      simp only [Generation.pow_unit, ← kern_update_update, update_eq_self] at h
      rw [e]; linarith
  obtain ⟨L, a, b⟩ := h univ
  refine ⟨L, by simpa using a, fun ψ w c l => ?_⟩
  obtain ⟨x, l⟩ := exists_lt_of_ciInf_lt l
  simpa using b ψ w c x l

theorem exists_sharp (m : T ∈ S.frames) {t : Set (Profile G)} (k : t ∈ thin G) (z : 0 ∈ t) (p : 0 < ε) (l : c < T.unit) :
    ∃ (n : ℕ) (ψ : Fin n → Profile G), (∀ j, ψ j ∈ t) ∧ T.width ^ 2 - ε < ∑ j, (ψ j).area ∧
      ∀ j, least T ψ + c * (ψ j).area ≤ least T (update ψ j 0) := by
  have := S.nonempty
  obtain ⟨b, cb, l⟩ := exists_between (max_lt l T.unit_pos)
  obtain ⟨cb, b0⟩ := max_lt_iff.1 cb
  obtain ⟨δ, d, e⟩ := exists_pos_mul_lt (mul_pos (sub_pos.2 l) p) (1 + b)
  obtain ⟨n, x, α, h, a, r⟩ := S.exists_generic_list m univ_mem k d
  obtain ⟨ψ, i, min⟩ := (Set.univ.pi fun j => {0, α j}).exists_min_image (fun ψ => least T ψ + b * ∑ j, (ψ j).area)
    (.pi fun _ => by simp) ⟨α, by simp⟩
  refine ⟨n, ψ, fun j => by have := i j trivial; grind, ?_, fun j => ?_⟩
  · have := min α (by simp)
    have := (least_le T α x).trans r
    refine lt_of_mul_lt_mul_left ?_ (sub_pos.2 l).le
    linarith [le_least T ψ, mul_le_mul_of_nonneg_left a b0.le]
  · have h := min (update ψ j 0) fun k _ => by have := i k trivial; grind
    have e : ∑ i, (ψ i).area = ∑ i, (update ψ j 0 i).area + (ψ j).area := by
      simp [apply_update (fun _ => Divisor.area), sum_update_of_mem]
    rw [e] at h
    nlinarith [area_nonneg (ψ j)]

variable [IsRich Ω] (v : S.Var) (m : T ∈ v.frames)
include m

theorem thin_least (d : ∃ᶠ x in S.generic, v.Rational x) (f : ∀ i, S.Fits T (ψ i)) {j}
    (l : least T ψ + c * (ψ j).area < least T (update ψ j 0)) :
    ∀ᶠ α : Profile G in Maass.thin G, ∀ u : G, least T (update ψ j (α.about u)) < least T (update ψ j 0) - c * α.area := by
  obtain ⟨ε, p, l⟩ := exists_pos_mul_lt (sub_pos.2 l) ((ψ j).area + 2)
  obtain ⟨L, a, b⟩ := exists_filter (T := T) (n := n) (s := {x | v.Rational x}) d
  have h := v.excess_jets_le_excess_mark (U := ⊥) (A := (⊥ : Ω.Sub Unit)) m (f j)
    (mem_nhdsSet_iff_forall.2 fun g (e : g = 1) => e ▸ S.nhd_mem) Level.bot_fixes (Class.bot _) (Class.bot _) p
  rw [Level.thin_bot] at h
  filter_upwards [h, thin_ne_zero] with α h o u
  have o := area_pos.2 o
  have w i := (f i).toWide
  obtain ⟨z, r, s, t⟩ := (a.and_eventually ((b ψ w _ (lt_add_of_pos_right _ p)).and
    (b _ (wide_update w j (S.fits_zero (v.subset m)).toWide) _ (lt_add_of_pos_right _ (mul_pos p o))))).exists
  have k : v.const (kern T (update ψ j 0) z) :=
    Class.inf _ (v.const_space m) (inf_induction (Class.top _) (fun _ a _ b => Class.inf _ a b) fun i _ => r i T m _)
  have h := h v (.refl _) rfl _ k (by simp [kern])
  have i := v.excess_kernel_pow_le m (f j) k (z j)
  have e := least_le T (update ψ j (α.about u)) (update z j (u⁻¹ • v.pt))
  rw [kern_update_update, ← T.K_smul, smul_inv_smul] at e
  simp only [v.jets_bot m (f j), T.mark_bot, Generation.pow_unit] at h i
  rw [excess_eq_rank_sub_rank_inf₂, ← kern_update, update_eq_self] at i
  have q : c + ε < exc (kern T (update ψ j 0) z) (T.K v.pt α) / α.area :=
    lt_of_mul_lt_mul_left (by linarith [least_le T (update ψ j 0) z]) (area_nonneg (ψ j))
  rw [lt_div_iff₀ o, excess_eq_rank_sub_rank_inf₂] at q
  linarith

theorem exists_translates {H : Set G} {y : P} (r : v.Rational y) (d : ∃ᶠ x in S.generic, ∃ g ∈ H, x = g • y) {W : Set G} (w : W ∈ 𝓝 1)
    (p : 0 < ε) (l : c < T.unit) :
    ∃ (n : ℕ) (ψ : Fin n → Profile G), (∀ j, S.Fits T (ψ j) ∧ tsupport (ψ j) ⊆ W ∧ ∀ u, ψ j u ≤ ε) ∧ T.width ^ 2 - ε < ∑ j, (ψ j).area ∧
      ∀ᶠ α : Profile G in Maass.thin G, ∃ g : Fin n → G, (∀ j, g j ∈ H) ∧
        ∀ j γ, 0 < ψ j (γ * (g j)⁻¹) → c * α.area ≤ exc (T.K v.pt (bumps (update ψ j 0) g)) (T.K (γ • v.pt) α) := by
  have m' := v.subset m
  obtain ⟨b, cb, l⟩ := exists_between l
  obtain ⟨b', bb, l⟩ := exists_between l
  obtain ⟨n, ψ, f, a, s⟩ := exists_sharp m' ((S.thin_fits m').and ((thin_support w).and (thin_le p)))
    ⟨S.fits_zero m', by simp [tsupport, Function.support], fun _ => p.le⟩ p l
  refine ⟨n, ψ, f, a, ?_⟩
  have w i := (f i).1.toWide
  obtain ⟨L, q, h⟩ := exists_filter (T := T) (n := n) (s := {x | ∃ g ∈ H, x = g • y}) d
  filter_upwards [S.thin_fits m', thin_ne_zero, eventually_all.2 fun j : {j // ψ j ≠ 0} =>
    thin_least (c := b) (j := j.1) v m (d.mono fun _ ⟨g, _, e⟩ => e ▸ r.smul g) (f · |>.1) (by nlinarith [s j, area_pos.2 j.2])] with α k o t
  have e := half_pos (mul_pos (sub_pos.2 cb) (area_pos.2 o))
  have wa (j) (u : G) := wide_update w j (φ := α.about u) ⟨m', by simpa using k.wide⟩
  have (j : {j // ψ j ≠ 0}) : ∀ᶠ x in L ×ˢ 𝓝ˢ (tsupport (ψ j)),
      rk (kern T (update ψ j (α.about x.2)) x.1) ≤ least T (update ψ j 0) - c * α.area := by
    refine (ψ j).hasCompactSupport.isCompact.mem_prod_nhdsSet_of_forall fun u _ => ?_
    filter_upwards [(h _ (wa j u) _ (t j u)).prod_mk (T.eventually_K (α.tendsto_areaDist_about u) e)] with ⟨z, u'⟩ ⟨a, b⟩
    dsimp only at a b ⊢
    rw [kern_update] at a ⊢
    have := ((le_abs_self _).trans (abs_rk_sub_le ..)).trans
      (dist_inf_inf (kern T (update ψ j 0) z) (T.K (z j) (α.about u')) (kern T (update ψ j 0) z) (T.K (z j) (α.about u)))
    rw [dist_self] at this; linarith [b (z j)]
  obtain ⟨z, i, h⟩ := (q.and_eventually (eventually_all.2 fun j => (this j).curry)).exists
  choose g i e using i
  obtain rfl := funext e
  refine ⟨g, i, fun j γ p => ?_⟩
  have h := (h ⟨j, DFunLike.ne_iff.2 ⟨_, p.ne'⟩⟩).self_of_nhdsSet _ (subset_tsupport _ p.ne')
  have k := v.rk_block_inf_le (ι := Unit) (fun _ => m) (fun _ => wide_bumps m' (wa j (γ * (g j)⁻¹)) g) (Class.top _) y
  simp only [inf_top_eq, Frame.block, rk_pi, univ_unique, sum_singleton, K_bumps] at k
  rw [kern_update, ← T.K_smul, smul_smul, inv_mul_cancel_right] at k
  rw [K_bumps, excess_eq_rank_sub_rank_inf₂]
  linarith [least_le T (update ψ j 0) (g · • v.pt)]

end SteinbergRankThree.Gauss.Count.Lagrange
