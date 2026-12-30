import Gln.GaussianModel.RankTwo.Leaf.Heights.Sections
import Gln.GaussianModel.RankTwo.Leaf.Heights.OrbitVanishing
import Gln.GaussianModel.RankTwo.Leaf.Heights.AbstractHeights

noncomputable section
namespace RankTwoForms.Leaf.Base
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset Functions
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F : Lin} [Tensor F] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {A N : Pt → F.Sub Unit} {v m : ℕ} {ε σ h M c c' : ℝ} {S R : Set Site}
  {s : Finset Qbar}

theorem rk_zeros_sup {Q : F.Sub Unit} (o : On 𝒜.sitesᶜ Q) (p : 0 ≤ ε) (l : ε ≤ v) (x) : rk (𝒜.zeros v x ε ⊔ Q.pow _) = v - ε * (1 - rk Q) := by
  rw [rk_sup_pow (On.indep_compl (𝒜.on_zeros ..) o), 𝒜.rk_zeros p l, Nat.card_fin]; ring

theorem rank_zeros_sup (a : 𝓕.Fn A) (o : ∀ z, On 𝒜.sitesᶜ (A z)) (p : 0 ≤ ε) (l : ε ≤ v) : (rank fun z => 𝒜.zeros v z.2 ε ⊔ (A z).pow _) = v - ε * corank A :=
  ((((a.tendsto.const_sub 1).const_mul ε).const_sub _).congr fun z => (rk_zeros_sup (o z) p l _).symm).limUnder_eq

theorem target_le (b : Base 𝓕) {X : Qbar → F.Sub Unit} (o : ∀ x, On 𝒜.sitesᶜ (X x)) {w} (p : 0 < ε) (z : 0 ≤ w) (l : w + ε ≤ v) :
    b.d * (v - rank fun z => 𝒜.zeros v z.2 ε ⊔ (b.T z).pow _ ⊔ 𝒜.polys v (w + ε) ⊓ 𝒜.relations v ε s X) ≤
      ε * (1 + 2 / b.d) - (rk (𝒜.polys v (w + ε) ⊓ 𝒜.relations v ε s X) - rk (𝒜.polys v w ⊓ 𝒜.relations v ε s X)) := by
  have step x (n : x ∉ s) := 𝒜.excess_sections_le₃ o (n := v) p.le p.le z l n
  simp only [𝒜.sections_unit, excess_left₂, Nat.card_unique, Nat.cast_one, one_mul] at step
  generalize 𝒜.relations v ε s X = Γ at *
  have t := tendsto_finsetSum (range b.d) fun i _ =>
    ((((Fn.zeros v p).sup b.label.fn.pow).sup (.const (𝒜.polys v (w + ε) ⊓ Γ))).tendsto.comp (tendsto_add (arc b.d i))).const_sub (v : ℝ)
  rw [sum_const, card_range, nsmul_eq_mul] at t
  refine le_of_tendsto t ?_
  filter_upwards [tendsto_comap.eventually s.eventually_cofinite_notMem, b.label.exhausts, eventually_rotate b.label.rk_near] with x n e r
  have le : ε ≤ v := by linarith
  have h := sum_excess_sub_anti ⊤ (range b.d) fun i : ℕ => le_sup_left (a := 𝒜.zeros v x.2 ε ⊔ (b.T (x + arc b.d i)).pow _) (b := 𝒜.polys v (w + ε) ⊓ Γ)
  have h₁ := rk_mono (finsetInf_zeros_sup (v := v) (x := x.2) (ε := ε) (fun i => b.off (x + arc b.d i)) (range b.d))
  have h₂ := rk_mono (Finset.le_inf (s := range b.d) fun i _ =>
    sup_le_sup_right (le_sup_left (a := 𝒜.zeros v x.2 ε) (b := (b.T (x + arc b.d i)).pow _)) (𝒜.polys v (w + ε) ⊓ Γ))
  have h₃ := sum_le_card_nsmul (range b.d) _ _ fun i _ => sub_le_iff_le_add.1 (le_of_abs_le (r (arc b.d i) rfl))
  have h₄ := rk_sup_add_inf (𝒜.polys v (w + ε)) (𝒜.zeros v x.2 ε)
  have h₅ := rk_sup_add_inf (𝒜.polys v (w + ε) ⊓ Γ) (𝒜.zeros v x.2 ε)
  specialize step _ n
  rw [sup_comm, inf_right_comm] at h₅
  rw [((𝒜.isCompl_zeros p.le le).codisjoint.mono_right (𝒜.polys_mono (le_add_of_nonneg_left z))).symm.eq_top] at h₄
  simp only [excess_eq_rank_sub_rank_inf₂, top_inf_eq, rk_top, Nat.card_fin, rk_zeros_sup (b.off _) p.le le, rk_zeros_sup (Class.finsetInf _ fun i _ => b.off (x + arc b.d (i : ℕ))) p.le le,
    sub_sub_cancel, ← mul_sum, Function.comp, Prod.snd_add, arc_snd, add_zero, 𝒜.rk_zeros p.le le, 𝒜.rk_polys z (show w ≤ v by linarith),
    𝒜.rk_polys (add_nonneg z p.le) l] at h h₁ h₄ h₅ step ⊢
  rw [card_range, nsmul_eq_mul, mul_add, mul_div_cancel₀ _ b.pos.ne', mul_div_cancel₀ _ b.pos.ne'] at h₃
  linear_combination h + h₁ + h₂ + ε * h₃ + h₄ - h₅ + step + ε * e.trans (div_le_self (one_div_pos.2 b.pos).le b.one_le)

variable [Complete F] [IsRich F]

theorem Height.divide (H : Height 𝓕) {K : Pt → F.Sub (Fin v)} {Γ} {t : ℝ → ℝ} (k : 𝓕.Fn K) (n : 𝓕.Fn N) (cS : S.Countable) (cR : R.Countable) (d : Disjoint R S)
    (sub : 𝒜.sites ⊆ S) (oK : ∀ z, On S (K z)) (oΓ : On S Γ) (oN : ∀ z, On R (N z)) (p : 0 < ε) (m0 : 0 < m) (e : m * m * ε = v) (le : ∀ z, 𝒜.zeros v z.2 ε ≤ K z)
    (ht : ∀ w, rank (K · ⊔ 𝒜.polys v w ⊓ Γ) = v - t w) :
    (H.ht fun z => (K z ⊔ Γ ⊔ (N z).pow _) ⊓ 𝒜.polys v ε) ≤ (H.ht fun z => (K z ⊔ (N z).pow _) ⊓ 𝒜.polys v ε) - (t 0 - t v) * H.ht N +
      corank N * (ε * ∑ j ∈ range (m * m), t (j * ε + ε) - v * t v + 4 * m * ε * t 0) := by
  have one : (1 : ℝ) ≤ m := Nat.one_le_cast.2 m0
  have εv : ε ≤ v := e ▸ le_mul_of_one_le_left p.le (by nlinarith)
  have : NeZero v := ⟨(Nat.cast_pos.1 (p.trans_le εv)).ne'⟩
  have f w := k.sup (.const (𝒜.polys v w ⊓ Γ))
  have anti : Antitone t := fun w w' l => by linarith [ht w, ht w', (f w).rank_mono (f w') fun z => by gcongr]
  have og w : On S (𝒜.polys v w ⊓ Γ) := Class.inf _ (On.mono (𝒜.on_polys ..) sub) oΓ
  have c := n.corank_nonneg
  have nn w : 0 ≤ t w := by simpa [ht] using (f w).rank_le_card
  let g w u := H.ht fun z => (K z ⊔ 𝒜.polys v w ⊓ Γ ⊔ (N z).pow _) ⊓ 𝒜.polys v u
  have twist w {u u'} (i : u ∈ Set.Icc ε v) (i' : u' ∈ Set.Icc ε v) : g w u ≤ g w u' + (u - u' + ε) * (corank N * t w) := by
    convert H.twist (c := 0) ((f w).sup n.pow) one_ne_zero (fun z => le_sup_of_le_left (le_sup_of_le_left (by simpa using le z))) p.le i i' using 3
    rw [rank, (((n.tendsto.const_mul _).add ((f w).tendsto.mul (n.tendsto.const_sub 1))).congr fun z =>
      (rk_sup_pow (On.indep (Class.sup _ (oK z) (og w)) (oN z) d.symm)).symm).limUnder_eq, ht, corank, Nat.card_fin]; ring
  have quot {w u} (l : w ≤ u) : g u u + (t w - t u) * H.ht N ≤ g w u := by
    have eq z : K z ⊔ 𝒜.polys v w ⊓ Γ ⊔ 𝒜.polys v u ⊓ Γ = K z ⊔ 𝒜.polys v u ⊓ Γ := by rw [sup_assoc, sup_eq_right.2 (inf_le_inf_right _ (𝒜.polys_mono l))]
    have a := H.times n cR oN (f w) cS d (fun z => Class.sup _ (oK z) (og w)) (og u)
    have b := H.submodular (((f w).sup n.pow).inf (.const (𝒜.polys v u))) (.const (𝒜.polys v u ⊓ Γ))
    simp only [sup_comm (𝒜.polys v u ⊓ Γ), eq, ht] at a
    have mod X : X ⊓ 𝒜.polys v u ⊔ 𝒜.polys v u ⊓ Γ = (X ⊔ 𝒜.polys v u ⊓ Γ) ⊓ 𝒜.polys v u := by rw [sup_comm X, sup_inf_assoc_of_le _ inf_le_left, sup_comm]
    simp only [mod, sup_right_comm _ ((N _).pow _), eq, inf_assoc, inf_left_idem] at b
    linarith [H.const (𝒜.polys v u ⊓ Γ)]
  have main (i : ℕ) (l : i ≤ m) : g (i * m * ε) (max ε (i * m * ε)) ≤ g 0 ε - (t 0 - t (i * m * ε)) * H.ht N +
      corank N * ε * (∑ j ∈ range (i * m), t (j * ε + ε) + m * (t 0 - t (i * m * ε)) + i * t 0) := by
    induction i with
    | zero => simp [p.le]
    | succ i ih =>
      have up : (i + 1) * m * ε ≤ v := e ▸ by gcongr; exact_mod_cast l
      have mono : i * m * ε ≤ (i + 1) * m * ε := by gcongr; simp
      have lo : ε ≤ (i + 1) * m * ε := le_mul_of_one_le_left p.le (one_le_mul_of_one_le_of_one_le (by simp) one)
      have sum := card_nsmul_le_sum (range m) (fun j => t ((i * m + j : ℕ) * ε + ε)) (t ((i + 1) * m * ε)) fun j l => anti (by
        push_cast; nlinarith [show (j + 1 : ℝ) ≤ m by exact_mod_cast mem_range.1 l])
      rw [card_range, nsmul_eq_mul] at sum
      rw [Nat.cast_succ, max_eq_right lo, Nat.succ_mul, sum_range_add]
      linear_combination quot mono + twist (i * m * ε) ⟨lo, up⟩ ⟨le_max_left .., max_le εv (mono.trans up)⟩ + ih (by omega) +
        mul_le_mul_of_nonneg_right (le_max_right ε (i * m * ε)) (mul_nonneg c (nn (i * m * ε))) + corank N * ε * (sum + anti (show 0 ≤ i * m * ε by positivity))
  specialize main m le_rfl
  specialize twist v ⟨le_rfl, εv⟩ ⟨εv, le_rfl⟩
  simp only [e, max_eq_right εv, g, 𝒜.polys_self, 𝒜.polys_zero, top_inf_eq, bot_inf_eq, sup_bot_eq] at main twist
  linear_combination main + twist + corank N * ε * (2 * anti v.cast_nonneg + 2 * le_mul_of_one_le_left (nn 0) one + (m : ℝ) * nn v)

theorem exists_near_of_relations (b : Base 𝓕) (a : 𝓕.Fn A) (n : 𝓕.Fn N) (cS : S.Countable) (cR : R.Countable) (d : Disjoint R S)
    (d' : Disjoint (𝒜.sites ∪ b.sites) (S ∪ R)) (oA : ∀ z, On S (A z)) (oN : ∀ z, On R (N z)) (p : 0 < ε) (q : 0 < σ) (k : 0 < corank b.T) (m0 : 0 < m)
    (e : m * m * ε = v) (few : exc ⊤ (𝒜.relations v ε s (b.image A)) + v * (2 / b.d) ≤ h * (b.d * corank b.T))
    (small : ∀ᶠ z in generic, exc (𝒜.relations v ε s (b.image A)) (b.kernel A v ε z) ≤ σ * (ε * corank b.T)) :
    ∃ B, 𝓕.Fn B ∧ (∀ᶠ z in generic, dist (B z) (N z ⊔ A z) ≤ h / v - corank A + 4 * σ) ∧
      ∀ H : Height 𝓕, H.ht B ≤ h / v * H.ht N + corank N * (h - v * corank A + (v * σ + 4 * m * ε)) + 1 / b.d / b.d / corank b.T := by
  have εv : ε ≤ v := e ▸ le_mul_of_one_le_left p.le (by exact_mod_cast Nat.mul_pos m0 m0)
  have v0 := p.trans_le εv
  have : NeZero v := ⟨(Nat.cast_pos.1 v0).ne'⟩
  have off : b.Off A := fun z => On.compl (On.inl (oA z)) d'
  let K (z : Pt) := 𝒜.zeros v z.2 ε ⊔ (b.T z).pow _
  have fK : 𝓕.Fn K := (Fn.zeros v p).sup b.label.fn.pow
  have oK z : On (𝒜.sites ∪ b.sites) (K z) := Class.sup _ (On.inl (𝒜.on_zeros ..)) (Class.pow _ (On.inr (b.on z)))
  have rK : rank K = _ := rank_zeros_sup b.label.fn b.off p.le εv
  have sum := sum_le_sum (s := range (m * m)) fun j l => target_le (s := s) (v := v) (w := j * ε) b off.image p (by positivity)
    (by rw [← e, ← add_one_mul]; gcongr; exact_mod_cast mem_range.1 l)
  have oΓ : On (𝒜.sites ∪ b.sites ∪ S) (𝒜.relations v ε s (b.image A)) := Class.finsetInf _ fun _ _ => Class.sup _ (On.inl (On.inl (𝒜.on_zeros ..)))
    (Class.pow _ (on_direct (fun z => On.inr (oA z)) (fun z => On.inl (On.inr (b.on z))) _))
  generalize 𝒜.relations v ε s (b.image A) = Γ at *
  obtain ⟨t, ht⟩ : ∃ t : ℝ → ℝ, ∀ w, rank (K · ⊔ 𝒜.polys v w ⊓ Γ) = v - t w := ⟨_, fun _ => (sub_sub_cancel ..).symm⟩
  have t0 : t 0 = ε * corank b.T := by simpa [rK] using (ht 0).symm
  have tv : rank (K · ⊔ Γ) = v - t v := by simpa using ht v
  have fΓ := fK.sup (.const Γ)
  replace sum : ε * ∑ j ∈ range (m * m), t (j * ε + ε) ≤ h * (ε * corank b.T) := by
    have tele := sum_range_sub (fun j : ℕ => rk (𝒜.polys v (j * ε) ⊓ Γ)) (m * m)
    simp only [Nat.cast_succ, add_one_mul, Nat.cast_mul, e, Nat.cast_zero, zero_mul, 𝒜.polys_self, 𝒜.polys_zero, top_inf_eq, bot_inf_eq, rk_bot] at tele
    simp only [K] at ht
    simp only [ht, sub_sub_cancel] at sum
    rw [sum_sub_distrib, tele, sum_const, ← mul_sum, card_range, nsmul_eq_mul, Nat.cast_mul, ← mul_assoc, e] at sum
    rw [excess_of_ge₂ le_top, rk_top, Nat.card_fin] at few
    exact le_of_mul_le_mul_left (by linear_combination ε * (sum + few)) b.pos
  have up : t v ≤ h / v * (ε * corank b.T) := by
    grw [div_mul_eq_mul_div, le_div_iff₀ v0, ← sum, ← card_nsmul_le_sum _ _ (t v) fun (j : ℕ) _ => by
      linarith [ht (j * ε + ε), (fK.sup (.const (𝒜.polys v (j * ε + ε) ⊓ Γ))).rank_mono fΓ fun _ => sup_le_sup_left inf_le_right _]]
    rw [card_range, nsmul_eq_mul, Nat.cast_mul]; linear_combination -t v * e
  have rA : rank (b.kernel A v ε) = v - ε * (corank A * corank b.T) :=
    a.corank_sup b.label.fn (fun _ => off.indep ..) ▸ rank_zeros_sup (a.sup b.label.fn) (fun z => Class.sup _ (off.line z) (b.off z)) p.le εv
  have eK z : b.kernel A v ε z = K z ⊔ (A z).pow _ := by rw [kernel, pow_sup, ← sup_assoc, sup_right_comm]
  replace small : ∀ᶠ z in generic, exc (K z ⊔ Γ) (b.kernel A v ε z) ≤ σ * (ε * corank b.T) :=
    small.mono fun z h => by grw [excess_sup_le₂, h, eK, excess_eq_zero₂.2 le_sup_left, zero_add]
  have diff := (b.fn_kernel (v := v) a p).tendsto.sub fΓ.tendsto
  rw [rA, tv] at diff
  have lo := ge_of_tendsto (b := -(σ * (ε * corank b.T))) diff (small.mono fun z h => by linarith [rk_le_rk_add_excess (K z ⊔ Γ) (b.kernel A v ε z)])
  have pos := mul_pos p k
  obtain ⟨D, hD⟩ := exists_down (Γ := 𝒜.polys v ε) fK (𝒜.countable.union b.countable) (cS.union cR) d'.symm oK (On.inl (𝒜.on_polys ..)) pos
    (by rw [rK]; simp [K, ← sup_assoc, (𝒜.isCompl_zeros p.le εv).symm.sup_eq_top]) q
  obtain ⟨f, le, near⟩ := hD _ (fΓ.sup n.pow) fun z => Class.sup _ (Class.sup _ (On.inl (oK z)) (On.mono oΓ (by gcongr; simp))) (Class.pow _ (On.inr (On.inr (oN z))))
  refine ⟨_, f, ?_, fun H => (le _).trans ((div_le_iff₀ pos).2 ?_)⟩
  · filter_upwards [near, small, diff.eventually_le_const (lt_add_of_pos_right _ (mul_pos q pos))] with z near small r
    grw [near _ (Class.sup _ (On.inr (oN z)) (On.inl (oA z))), pow_sup, ← sup_assoc, sup_right_comm _ _ ((A z).pow _), ← eK, dist_sup_sup, dist_self,
      dist_eq_two_mul_excess, ← le_sub_iff_add_le, div_le_iff₀ pos]
    linarith
  have on z : On 𝒜.sitesᶜ (N z ⊔ b.T z) := Class.sup _ (On.compl (oN z) (d'.mono (by simp) (by simp))) (b.off z)
  have eq z : (K z ⊔ (N z).pow _) ⊓ 𝒜.polys v ε = 𝒜.polys v ε ⊓ (N z ⊔ b.T z).pow _ := by
    have := excess_inf_pow_sup_pow (𝒜.on_polys v ε) (𝒜.on_zeros v z.2 ε) (Class.top _) (on z)
    simp only [pow_top, inf_top_eq, excess_eq_rank_sub_rank_inf₂, (𝒜.isCompl_zeros p.le εv).symm.inf_eq_bot, rk_bot, top_inf_eq, rk_top, Nat.card_unique, Nat.cast_one] at this
    rw [sup_right_comm, sup_assoc, ← pow_sup, inf_comm]
    exact (eq_of_le_of_rk_le (inf_le_inf_left _ le_sup_right) (by rw [rk_inf_pow (On.indep_compl (𝒜.on_polys ..) (on z))]; linarith)).symm
  refine (H.divide fK n ((𝒜.countable.union b.countable).union cS) cR (.union_right (d'.symm.mono_left (by simp)) d) (by grind) (fun z => On.inl (oK z)) oΓ oN p m0 e
    (fun _ => le_sup_left) ht).trans ?_
  have dR := Set.disjoint_union_right.1 (d'.symm.mono_left Set.subset_union_right)
  simp only [eq]
  rw [H.const_inf_pow (n.sup b.label.fn) (cR.union b.countable) (fun z => Class.sup _ (On.inl (oN z)) (On.inr (b.on z)))
    (On.compl (𝒜.on_polys ..) (dR.1.union_left b.disjoint.symm)), t0, 𝒜.rk_polys p.le εv]
  have := n.corank_nonneg
  have := H.nonneg n
  linear_combination ε * (H.sup_le n cR oN b.label.fn (fun z => On.compl (b.on z) dR.2) + H.le_size b.label.size - div_mul_cancel₀ (1 / b.d / b.d : ℝ) k.ne') +
    H.ht N * up + corank N * (sum + (v : ℝ) * lo)

theorem exists_near [LabelClaim] (a : 𝓕.Fn A) (n : 𝓕.Fn N) (cS : S.Countable) (cR : R.Countable) (d : Disjoint R S) (d' : Disjoint 𝒜.sites (S ∪ R))
    (oA : ∀ z, On S (A z)) (oN : ∀ z, On R (N z)) (v0 : 0 < v) (q : 0 < σ) (M0 : 0 < M) (thin : Thin 𝓕 A v M c) (l : c < σ * M / 8) (few : DirectImageSectionBound 𝓕 A v M c')
    (l' : c' < h) : ∃ B, 𝓕.Fn B ∧ (∀ᶠ z in generic, dist (B z) (N z ⊔ A z) ≤ h / v - corank A + 4 * σ) ∧
      ∀ H : Height 𝓕, H.ht B ≤ h / v * H.ht N + corank N * (h - v * corank A) + (v + 5) * σ := by
  have t : Tendsto (fun b : Base 𝓕 => b.d * corank b.T) (fine 𝓕) (𝓝 1) := tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun b => by
    have := (le_div_iff₀' b.pos).1 b.label.corank_near
    rwa [← abs_of_pos b.pos, ← abs_mul, abs_of_pos b.pos, mul_sub, mul_one_div_cancel b.pos.ne'] at this) tendsto_fine)
  obtain ⟨k, all⟩ := eventually_atTop.1 <| eventually_comap.1 <| few.and <| (thin.exists_small a (half_pos q) M0 (by linarith)).and <|
    (t.eventually_const_lt one_half_lt_one).and <| (tendsto_fine.eventually_le_const (half_pos q)).and <|
    ((tendsto_fine.const_mul (v * 2 : ℝ)).const_add c').eventually_lt (t.const_mul h) (by simpa)
  obtain ⟨b, big, new⟩ := exists_off 𝓕 k (cS.union cR)
  obtain ⟨few, small, h₁, h₂, h₃⟩ := all _ big b rfl
  have off : b.Off A := fun z => On.compl (On.inl (oA z)) (d'.union_left new.symm)
  obtain ⟨m, m0, lm, ⟨Z, few⟩, small⟩ := ((eventually_gt_atTop 0).and <| ((tendsto_const_div_atTop_nhds_zero_nat (v : ℝ)).eventually_le_const q).and <|
    ((tendsto_div_nat (Nat.cast_pos.2 v0)).comp tendsto_mul_self_atTop).eventually ((few off).and (small off))).exists
  obtain ⟨s, dis, mass, small⟩ := small Z
  have pos := b.pos
  have k : 0 < corank b.T := by nlinarith
  specialize few s dis mass
  simp only [Function.comp] at few small
  obtain ⟨B, f, near, le⟩ := exists_near_of_relations (h := h) (s := s) (v := v) (ε := v / (m * m : ℕ)) b a n cS cR d (d'.union_left new.symm) oA oN (by positivity) q k m0
    (by push_cast; field_simp) (by linear_combination few + h₃) (small.mono fun z l => l.trans (by field_simp; linarith))
  refine ⟨B, f, near, fun H => (le H).trans ?_⟩
  have : 1 / b.d / b.d / corank b.T ≤ σ := by rw [div_div, div_le_iff₀ (by positivity)]; nlinarith
  rw [show 4 * m * (v / (m * m : ℕ) : ℝ) = 4 * (v / m) by push_cast; field_simp]
  linarith [mul_le_of_le_one_left (show 0 ≤ v * σ + 4 * (v / m) by positivity) n.corank_le_one]

end RankTwoForms.Leaf.Base
