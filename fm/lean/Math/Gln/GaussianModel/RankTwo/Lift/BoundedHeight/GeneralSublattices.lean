import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.HallSubspace
import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.CongruenceSolutions

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass Lin.Sub ValuedField Heights

section
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝒦 : Kit K P} {N B : Amb K P} {U T : Set Site} {τ : K.Mod Unit → K.Mod Unit} {t : K.Sub Unit → K.Sub Unit}
  {X Γ J : K.Mod Unit} {L : K.Sub Unit} {ρ θ δ : ℝ}

theorem Kit.Data.Plain.rk_le (n : 𝒦.Plain N) (p : 0 ≤ ρ) (h : ∀ N, 𝒦.Basic N → N.tot ≤ 𝒦.H → ρ ≤ N.rank) (l : N.tot ≤ 𝒦.H) :
    ρ ^ N.count * rk (span N.source) ≤ N.rank := by
  induction n with
  | one => simp
  | of k =>
    rcases k with k | k
    · grw [𝒦.count k, rk_le_card]; simpa using h _ k l
    · simp [k.count, k.rank]
  | @mul N M n m d a b =>
    have n := Kit.Data.Plain.valid n; have m := Kit.Data.Plain.valid m
    rw [Amb.mul_tot] at l
    rw [Amb.mul_source, span_mul, (show Indep (span N.source) (span M.source) by sites).rk_inf, Amb.mul_count, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (a (by linarith [m.tot_nonneg])) (b (by linarith [n.tot_nonneg])) (mul_nonneg (by positivity) (rk_nonneg _)) n.rank_pos.le

theorem len_sup_twist_source (e : B.source = lat L) (l : X ≤ (N * B).source) (lo : twist θ (N * B).source ≤ J) (hi : J ≤ (N * B).source)
    (a : Apart N.source B.source := by sites) : len X (J ⊔ twist θ N.source) = len X J := by
  have : Apart N.source (sub L) := by obtain ⟨_, _, _⟩ := a; rw [← span_lat L, ← e]; sites
  rw [Amb.mul_source, e, mul_lat] at l lo hi
  rw [← len_inf_of_le (l.trans inf_le_right), sup_inf_assoc_of_le _ (hi.trans inf_le_right), sup_of_le_left (by simpa using lo)]

theorem HallUpTo.val_le (h : HallUpTo τ δ B.sites T X Γ) (k : IsSwap U τ t) (b : B.Valid) (e : B.source = lat L) (s : B.sites ⊆ U) (d : Disjoint B.sites T)
    (l : Γ ≤ X) (x : X ≤ B.source) (o : Lies (B.sites ∪ T) X) (r : min B.rank (rk (span X)) ≤ rk (span Γ)) (p : 0 ≤ θ) (z) :
    B.val θ X z ≤ B.val θ Γ z + θ * (δ + 4 * exc (t L) L + 2 * exc (t (B.kernel z)) (B.kernel z)) := by
  have lo : twist θ B.source ≤ (twist θ B.source ⊔ sub (B.kernel z)) ⊓ B.source := le_inf le_sup_left (twist_le _ p)
  obtain ⟨Z, i, a, c⟩ := k.exists_defect (N := 1) (J := (twist θ B.source ⊔ sub (B.kernel z)) ⊓ B.source) .one b e s (by simp) p (by rwa [one_mul]) (by rw [one_mul]; simp)
  have same {X} (x : X ≤ B.source) := (len_sup_twist_source (N := 1) (X := X) (θ := θ) (J := (twist θ B.source ⊔ sub (B.kernel z)) ⊓ B.source) e
    (by rwa [one_mul]) (by rwa [one_mul]) (by rw [one_mul]; simp)).trans (len_inf_of_le x)
  have := b.integral
  obtain ⟨Y, y, oY, w, h⟩ := h (M := (1 : Amb K P).source) (J := (twist θ B.source ⊔ sub (B.kernel z)) ⊓ B.source ⊔ _) le_rfl le_rfl
    (sup_le (inf_le_right.trans this) (twist_le _ p)) p le_sup_right (by sites) (by sites) (by sites)
  have m : Y * X ≤ X := smul_le_self y
  replace c := c z
  rw [one_mul] at i c
  rw [show (1 : Amb K P).source * Γ = Γ from one_mul Γ, same (m.trans x), same (l.trans x)] at h
  rw [len_inf_of_le i] at a
  have v : X ≲ Y * X := within_smul w
  have key := len_mul_target 1 Y X ⊥ (B.kernel z) (w.trans_le le_sup_left)
  simp only [one_mul, bot_sup_eq, Lax.map_bot, sup_bot_eq] at key
  have tri := len_triangle X (Y * X ⊔ sub (B.kernel z)) (twist θ B.source ⊔ sub (B.kernel z))
  rw [key, len_sup_of_le le_sup_right] at tri
  simp only [Amb.val, show rk (span (1 : Amb K P).source) = 1 by simp] at a c h ⊢
  rw [Amb.one_source] at a h
  rw [len_of_le (inf_le_left (b := B.source))] at c
  linarith [mul_le_mul_of_nonneg_left ((le_min (b.excess_span_kernel_le_rank x z) (excess_le_rk₂ ..)).trans r) (len_nonneg 1 Y)]

end

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {F : Form 𝓛} {P V : Set Site} {s ρ : ℝ} {c : Cheap 𝓛}

theorem Budget.exists_sample (b : Budget 𝓛) (h : c.Fits F P s) (f : F.Valid) (v : V.Countable) (r : F.rank ≤ ρ) : ∃ (T : Set Site) (Γ : _), T.Countable ∧
    Disjoint (V ∪ (F.sites ∪ P)) T ∧ Cheap.Fits { c with N := Γ } F (P ∪ T) s ∧ Γ ⊓ c.Z = ⊥ ∧ ∀ u, let g := c.d u (neutralLat 𝓛 Γ)
      rk (span g) = min ρ (rk (span (c.at u))) ∧
      (∀ w ∈ 𝓛.means, ∀ θ ∈ Set.Icc 0 b.H, (F.amb u).share w θ (c.at u) ≤ (F.amb u).share w θ g + b.η) ∧
      ∀ 𝒦, b.Good u 𝒦 → IsGeneral ((𝒦.withError b.η).admissibleTestSubmodules (F.amb u) (F.sites ∪ P ∪ T)) (F.sites ∪ P) T (c.at u) g := by
  obtain ⟨x, x0, x1, bound⟩ : ∃ x > 0, x ≤ 1 ∧ ∀ u 𝒦 N, b.Good u 𝒦 → 𝒦.Plain N → N.size ≤ 𝒦.H → x * rk (span N.source) ≤ N.rank := by
    obtain ⟨x, p, k⟩ := b.rank
    refine ⟨min x 1 ^ ⌊b.H⌋₊, by positivity, pow_le_one₀ (by positivity) (by simp), fun u 𝒦 N g n l => ?_⟩
    have e := (b.parametersEq g).2.2.1
    refine le_trans ?_ (n.rk_le (ρ := min x 1) (by positivity) (fun N n l => (min_le_left ..).trans (k u 𝒦 N g n (e ▸ l))) (N.tot_le_size.trans l))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) (by simp) (Nat.le_floor (by linarith [n.valid.tot_nonneg, N.size_eq]))) (rk_nonneg _)
  have H := b.H_pos; have ζ := b.ζ_pos; have R := f.rank_pos
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt (show 0 < x * (b.ζ * F.rank) by positivity) b.H
  obtain ⟨T, Γ, τ, t, cT, d, k, l, z, swap, near, hall⟩ := h.exists_hall f v p (R.le.trans r)
  refine ⟨T, Γ, cT, d, k, z, fun u => ?_⟩
  obtain ⟨rank, hall⟩ := hall u
  have i : c.d u (neutralLat 𝓛 Γ) ≤ c.at u := (h.down u).mono (lat_mono ((𝓛.emb 0).mono l))
  have iX : c.at u ≤ (F.amb u).source := h.at_le f u
  have oX := h.lies u; have oΓ : Lies _ (c.d u (neutralLat 𝓛 Γ)) := k.lies u
  refine ⟨rank, fun w m θ ⟨t0, t1⟩ => ?_, fun 𝒦 g => ⟨cT, by sites, i, by sites, ?_⟩⟩
  · have := Huge.isMean_of_mem m; have := Amb.bdd_val θ (i.trans iX)
    rw [Amb.share_eq, Amb.share_eq, Form.amb_rank]
    grw [w.mono (hall.val_le (B := F.amb u) swap (f.amb u) f.lat Set.subset_union_left k.disjoint i iX (by sites) (by rw [rank]; gcongr; exact r) t0)
      (Amb.bdd_val θ iX)]
    simp only [Weight.map_add, Weight.const_mul, Weight.const, show w.mass = 1 by simp, Form.amb_kernel]
    grw [near.1, near.2 u w m, ← b.pow_le 0]; field_simp
    nlinarith [mul_pos ζ R]
  rintro Y J y _ ⟨N, θ, n, a, fr, iY, rfl, test⟩ oY - - - above
  obtain ⟨ew, eγ, eH, eη⟩ := b.parametersEq g
  replace n : 𝒦.Late N := n
  replace fr : 𝒦.Frame (N * F.amb u) := ⟨fr.1, fr.2⟩
  have vF := f.amb u; have eS : (F.amb u).sites = F.sites := rfl
  obtain ⟨w, m, μ, pr, lθ⟩ : ∃ w ∈ 𝓛.means, ∃ μ, 𝒦.Priced (N * F.amb u) w θ J μ ∧ θ ≤ 𝒦.H := by
    obtain ⟨t, rfl⟩ | ⟨t, l, rfl⟩ := test
    exacts [⟨_, by simp [ew], _, fr.price_lengthLeMulShare_of_mem_Icc θ t, t.2⟩, ⟨_, by simp [eγ], _, fr.price_length_dimension_bound_of_one_le θ t l, by linarith [l true, fr.valid.deg_le_tot true, fr.tot_le]⟩]
  have tiny : θ * (rk (span N.source) * δ) ≤ 𝒦.η * (N * F.amb u).rank := by
    have := rk_nonneg (span N.source)
    grw [lθ, eH, eη, Amb.mul_rank, Form.amb_rank, ← bound u 𝒦 N g n.plain (by degs), mul_left_comm, small]; linarith
  have defect := have := Huge.isMean_of_mem m
    swap.defect_le n.valid vF f.lat Set.subset_union_left (by sites) pr near.1 (near.2 u w m) tiny
  have := pr.lies; have := h.disjoint
  obtain ⟨Y', l, o, w, key⟩ := hall (J := J ⊔ _) n.valid.integral iY (sup_le (pr.le.trans ((mul_le_inf n.valid.integral vF.integral).trans inf_le_left)) (twist_le _ pr.depth))
    pr.depth le_sup_right (by sites) (by sites) (by sites)
  have same {X} (x : X ≤ (N * F.amb u).source) := len_sup_twist_source (B := F.amb u) f.lat x pr.twist_le pr.le
  rw [same (mul_le_mul_of_apart (l.trans iY) iX), same (mul_le_mul_of_apart iY (i.trans iX))] at key
  have e : 99 * (𝒦.H ^ 2 * 𝒦.η) ≤ b.η := by grw [eH, eη, b.le_μ, b.pow_le 2]
  have U := 𝒦.scale_pos pr.valid
  linarith [above Y' l (by sites) w, mul_le_mul_of_nonneg_right e U.le, mul_le_mul_of_nonneg_right (𝒦.η_le 2) U.le, mul_pos 𝒦.η_pos U,
    mul_le_mul_of_nonneg_right (𝒦.one_le_unit (N * F.amb u).gen) (mul_pos 𝒦.η_pos pr.valid.rank_pos).le]

end RankTwoForms.Lift
