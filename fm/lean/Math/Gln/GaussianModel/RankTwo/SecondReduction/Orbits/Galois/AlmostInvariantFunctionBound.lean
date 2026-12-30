import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.InterpolationUnit

noncomputable section
namespace RankTwoForms.Integers.Orbits.Galois
open GaussianFoundations GaussianFoundations.Galois Maass Planes Leaf Lin.Sub Filter Topology Finset ValuedField
open GaussianFoundations.Motives (Qbar)
open scoped BigOperators

variable {τ : Scale} {F : Lin} [Tensor F] {ι κ : Type} [Finite ι] [Finite κ] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {b δ η : ℝ} {X : Pt → F.Sub ι}

theorem le_rk_conditions {X : Pt → F.Sub Unit} (h : 𝓕.Size b X) (o : ∀ z, On 𝒜.sitesᶜ (X z)) (z : 0 ≤ δ)
    (n : ∀ᶠ x in cofinite, ∀ θ, dist (X (θ, x)) (X (0, x)) ≤ δ) {v : ℕ} (v0 : 0 < v) (M : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Z : Finset Qbar, ∀ (k : ℕ) (α : ℕ → Qbar), k * ε ≤ M → α.Injective → (∀ j, α j ∉ Z) →
      v * rank X ≤ rk ((range k).inf fun j => 𝒜.zeros v (α j) ε ⊔ (X (0, α j)).pow _) + b + 1 + M * δ := by
  classical
  have B := 𝓕.bounded h (𝓕.const ⊥) ⟨𝒜.sitesᶜ, ∅, by simp, by simpa using disjoint_compl_right, o, fun _ => Class.bot _⟩ v M
  simp only [sup_bot_eq, corank, rank_const, rk_bot] at B
  obtain ⟨d, e, d0⟩ := ((B 1 one_pos).and (eventually_ne_atTop 0)).exists
  filter_upwards [e, Ioc_mem_nhdsGT (Nat.cast_pos.2 v0)] with ε ⟨Z, e⟩ ⟨ε0, ε1⟩
  refine ⟨Z ∪ (eventually_cofinite.1 n).toFinset, fun k α l i off => ?_⟩
  let Γ (k : ℕ) := (range k).inf fun j => 𝒜.zeros v (α j) ε ⊔ (X (0, α j)).pow _
  have := (sum_le_sum (f := fun j => rk (Γ j) - rk (Γ (j + 1)) - ε * δ) fun j _ => le_expect (nonempty_range_iff.2 d0) fun r _ => ?_).trans
    (e k α Γ l i (fun j m => off j (mem_union_left _ m)) fun _ _ l => inf_mono (range_mono l))
  · rw [sum_sub_distrib, sum_range_sub' fun j => rk (Γ j), sum_const, card_range, nsmul_eq_mul, show rk (Γ 0) = v by simp [Γ]] at this
    linarith [mul_le_mul_of_nonneg_right l z]
  generalize Angle.spot d r = θ
  have near : ∀ θ, dist (X (θ, α j)) (X (0, α j)) ≤ δ := by_contra fun c => off j (mem_union_right _ ((Set.Finite.mem_toFinset _).2 c))
  have succ : Γ (j + 1) = Γ j ⊓ (𝒜.zeros v (α j) ε ⊔ (X (0, α j)).pow _) := by simp only [Γ, range_add_one, inf_insert, inf_comm]
  have oZ := 𝒜.on_zeros v (α j) ε
  have : exc (Γ (j + 1) ⊔ 𝒜.zeros v (α j) ε ⊔ (X (θ, α j)).pow _) (𝒜.zeros v (α j) ε ⊔ (X (0, α j)).pow _) = ε * exc (X (θ, α j)) (X (0, α j)) := by
    rw [exc, sup_right_comm, sup_of_le_right (sup_le (succ.le.trans inf_le_right) le_sup_left), sup_assoc, ← pow_sup,
      rk_sup_pow (On.indep_compl oZ (o _)), rk_sup_pow (On.indep_compl oZ (Class.sup _ (o _) (o _))), 𝒜.rk_zeros ε0.le ε1, exc, sup_comm, Nat.card_fin]; ring
  linarith [excess_triangle₄ (Γ j) (Γ (j + 1) ⊔ 𝒜.zeros v (α j) ε ⊔ (X (θ, α j)).pow _) (𝒜.zeros v (α j) ε ⊔ (X (0, α j)).pow _),
    succ ▸ excess_eq_rank_sub_rank_inf₂ (Γ j) (𝒜.zeros v (α j) ε ⊔ (X (0, α j)).pow _), mul_le_mul_of_nonneg_left ((excess_le_dist₂ ..).trans (near θ)) ε0.le]

variable [IsRich F]

theorem le_rk_times (h : 𝓕.Size b X) (o : ∀ z, On 𝒜.sitesᶜ (X z)) (z : 0 ≤ δ)
    (n : ∀ᶠ x in cofinite, ∀ θ, dist (X (θ, x)) (X (0, x)) ≤ δ) {v : ℕ} (v0 : 0 < v) {M : ℝ} (M0 : 0 ≤ M) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Z : Finset Qbar, ∀ (k : ℕ) (α : ℕ → Qbar), k * ε ≤ M → α.Injective → (∀ j, α j ∉ Z) →
      v * rank X ≤ rk ((range k).inf fun j => times (𝒜.zeros v (α j) ε) (X (0, α j))) + Nat.card ι * (b + 1) + M * δ := by
  cases isEmpty_or_nonempty ι
  · exact .of_forall fun _ => ⟨∅, fun _ _ _ _ _ => by grw [Functions.Fn.rank_le_card ⟨_, h⟩, ← rk_nonneg]; simp; positivity⟩
  obtain ⟨S, c, oX⟩ := Functions.Fn.exists_on ⟨_, h⟩
  obtain ⟨Φ, q, -⟩ := (rich_top (Ω := F)).packings ι
  obtain ⟨g, oΦ⟩ := exists_on_compl (c.union 𝒜.countable) Φ
  replace q := q.perm g
  generalize perm g Φ = Φ at *
  have pos : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  have i (z) : Indep (X z) Φ := by sites
  have r : (rank fun z => pack Φ (X z)) = rank X / Nat.card ι := by simpa only [rank, q.rk_pack (i _)] using ((𝓕.tendsto_rank h).div_const _).limUnder_eq
  refine (le_rk_conditions (δ := δ / Nat.card ι) (𝓕.graded.pack Φ h) (fun z => Class.pack _ (by sites) (o z)) (by positivity)
    (n.mono fun x n θ => by rw [q.dist_pack (i _) (i _)]; gcongr; exact n θ) v0 M).mono fun ε ⟨Z, e⟩ => ⟨Z, fun k α l inj off => ?_⟩
  replace e := e k α l inj off
  have oZ := 𝒜.on_zeros v
  have : ((range k).inf fun j => 𝒜.zeros v (α j) ε ⊔ (pack Φ (X (0, α j))).pow _) ≤
      pack (packAlong (Fin v) Φ) ((range k).inf fun j => times (𝒜.zeros v (α j) ε) (X (0, α j))) :=
    (q.along _).gc.le_u (Finset.le_inf fun j m => (q.along _).gc.l_le ((inf_le m).trans
      (sup_le ((q.pack_left (by sites)).ge.trans (pack_mono le_sup_left)) ((q.pack_right _).ge.trans (pack_mono le_sup_right)))))
  grw [this, q.rk_packAlong (by unfold times; sites), r] at e
  field_simp at e; linarith

theorem exists_loss_of_invariant (h : 𝓕.Fn X) (o : ∀ z, On 𝒜.sitesᶜ (X z)) (z : 0 < δ) (f : Mat ι κ)
    (n : ∀ᶠ x in cofinite, ∀ θ, dist (X (θ, x)) (X (0, x)) ≤ δ) (inj : ∀ᶠ z in generic, rk (X z ⊓ ker f) ≤ δ) :
    ∃ (v : ℕ) (Γ : F.Sub (Fin v × ι)), ∀ {K : Lin} [Tensor K] [ValuedField K] (V : Valuation K 𝒜) (t : ℚ) (c), V.abs c = (V.p : ℝ) ^ (-t : ℝ) → ∀ s > 0,
      ∀ᶠ x in disc V.abs V.p 0 t, rk (X (0, x)) ≤ test s f (V.emb (X (0, x))) + 5 * δ + V.loss c s f Γ := by
  classical
  obtain ⟨b, size⟩ := id h
  obtain ⟨v, v0, large⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_gt_atTop (Nat.card ι * (b + 1) / δ))).exists
  obtain ⟨k, k0, Z, B⟩ := ((eventually_gt_atTop 0).and ((tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually
    (le_rk_times size o z.le n v0 (M := 2 * v) (by positivity)))).exists
  have good := Z.eventually_cofinite_notMem.and ((tendsto_mk 0).eventually (inj.and (h.near z)))
  obtain ⟨γ, γ1, γ2⟩ := exists_seq_of_forall_finset_exists' _ (· ≠ ·) fun s _ =>
    (good.and (s.eventually_all.2 fun x _ => (eventually_cofinite_ne x).mono fun _ => Ne.symm)).exists
  let C (x) := times (𝒜.zeros v x (k : ℝ)⁻¹) (X (0, x))
  have mass : (v * k : ℕ) * (k : ℝ)⁻¹ = v := by simp [k0.ne']
  have v1 : (1 : ℝ) ≤ v := Nat.one_le_cast.2 v0
  have ker := rk_inf_times_le (range (v * k)) (fun j => 𝒜.on_zeros v (γ j) (k : ℝ)⁻¹) (fun j => o (0, γ j)) f
  have zero := 𝒜.corank_inf_zeros (v := v) (ε := (k : ℝ)⁻¹) (by positivity) ((range (v * k)).image γ) (by rw [card_image_of_injective _ (Function.injective_iff_pairwise_ne.2 γ2), card_range, mass])
  rw [card_image_of_injective _ (Function.injective_iff_pairwise_ne.2 γ2), card_range, mass, inf_image, excess_of_ge₂ le_top, rk_top, Nat.card_fin, sub_eq_self, Function.comp_def] at zero
  simp only [zero, 𝒜.rk_zeros (ε := (k : ℝ)⁻¹) (by positivity) ((Nat.cast_inv_le_one k).trans v1), Nat.card_fin, sub_sub_cancel] at ker
  grw [sum_le_card_nsmul _ _ ((k : ℝ)⁻¹ * δ) fun j _ => mul_le_mul_of_nonneg_left (γ1 j).2.1 (by positivity), card_range, nsmul_eq_mul, ← mul_assoc, mass] at ker
  refine ⟨v, (range (v * k)).inf fun j => C (γ j), fun V t c e s p => by_contra fun bad => ?_⟩
  have c0 : 0 < V.abs c := e ▸ Real.rpow_pos_of_pos (Nat.cast_pos.2 V.prime.pos) _
  have far (y) : ∀ᶠ x in disc V.abs V.p 0 t, V.abs (x - y) = max (V.abs c) (V.abs y) := mem_iInf_of_mem y (by simp [e])
  have : Std.Symm fun x y => V.abs (y - x) = V.abs c := ⟨fun _ _ => (V.abs.map_sub ..).trans⟩
  obtain ⟨β, β1, β2⟩ := exists_seq_of_forall_finset_exists'
    (fun x => ¬rk (X (0, x)) ≤ test s f (V.emb (X (0, x))) + 5 * δ + V.loss c s f ((range (v * k)).inf fun j => C (γ j)) ∧ V.abs x = V.abs c ∧
      x ∉ (range (v * k)).image γ ∧ x ∉ Z ∧ rk (X (0, x)) ≤ rank X + δ) (fun x y => V.abs (y - x) = V.abs c) fun u m =>
    ((not_eventually.1 bad).and_eventually ((far 0).and ((u.eventually_all.2 fun y _ => far y).and
      (V.disc_le t (((range (v * k)).image γ).eventually_cofinite_notMem.and good))))).exists.imp fun x ⟨a, b, d, g⟩ =>
        ⟨⟨a, by simpa using b, g.1, g.2.1, by linarith [(abs_le.1 g.2.2.2).2]⟩, fun y i => by rw [d y i, (m y i).2.1, max_self]⟩
  let α (j) := if j < v * k then γ j else β j
  have iβ : β.Injective := fun i j e => by_contra fun n => c0.ne (by simpa [e, Function.onFun] using β2 n)
  have both := B (v * k + v * k) α (by simp only [Function.comp, Nat.cast_add]; linarith) (fun i j e => by
      have (i j) (l : i < v * k) : γ i ≠ β j := fun e => (β1 j).2.2.1 (mem_image.2 ⟨i, mem_range.2 l, e⟩)
      simp only [α] at e; split_ifs at e with a b b
      exacts [γ2.eq (not_not.2 e), (this _ _ a e).elim, (this _ _ b e.symm).elim, iβ e])
    fun j => by simp only [α]; split; exacts [(γ1 j).1, (β1 j).2.2.2.1]
  change _ ≤ rk ((range (v * k + v * k)).inf fun j => C (α j)) + _ + _ at both
  have sub : ((range (v * k + v * k)).inf fun j => C (α j)) ≤ (range (v * k)).inf fun j => C (γ j) :=
    Finset.le_inf fun j m => (inf_le (b := j) (by simp at m ⊢; omega)).trans (by simp [α, mem_range.1 m])
  have low := V.test_dilate_le (t := Ico (v * k) (v * k + v * k)) (x := β) (ε := (k : ℝ)⁻¹) (v := v) (Γ := (range (v * k + v * k)).inf fun j => C (α j)) f p (by positivity)
    (V.abs.pos_iff.1 c0) (by simpa using mass) (fun j _ => (β1 j).2.1) (fun _ _ _ _ n => β2 n.symm) (fun j => o (0, β j))
    fun j m => (inf_le (mem_range.2 (mem_Ico.1 m).2)).trans (by simp [α, C, (mem_Ico.1 m).1.not_gt])
  change rk (((range (v * k)).inf fun j => C (γ j)) ⊓ _) ≤ _ at ker
  generalize (range (v * k)).inf (fun j => C (γ j)) = Γ at *
  generalize (range (v * k + v * k)).inf (fun j => C (α j)) = Γ' at *
  grw [sum_le_card_nsmul _ _ (rank X - 4 * δ - V.loss c s f Γ) fun j _ => by linarith [not_le.1 (β1 j).1, (β1 j).2.2.2.2],
    Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul, mul_left_comm, ← mul_assoc, mass] at low
  have lip : test s (f.right _) (V.dilate c Γ) ≤ test s (f.right _) (V.dilate c Γ') + (rk Γ - rk Γ') :=
    (test_le_add_excess _ _ _ p).trans (add_le_add le_rfl ((Lin.Map.excess_image_le₄ ..).trans (by rw [Emb.excess_hom_eq, excess_of_ge₂ sub])))
  have pos : 0 ≤ V.loss c s f Γ := sub_nonneg.2 ((test_le_rk_map _ _ p).trans (V.rk_map_dilate (V.abs.pos_iff.1 c0) f Γ).le)
  linarith [le_mul_of_one_le_left pos v1, (div_lt_iff₀ z).1 large, rk_exact (f.right _) Γ, Valuation.loss.eq_1 V c s f Γ]

end RankTwoForms.Integers.Orbits.Galois
