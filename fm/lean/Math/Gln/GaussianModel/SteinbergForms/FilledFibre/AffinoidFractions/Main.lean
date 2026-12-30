import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.CountableWalls
import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.NarrowFrameFilling
import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.FractionLength

noncomputable section
namespace SteinbergForms.Filling.Stokes.Make
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small IsProj)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Filling.Stage (Back SectionFractionData Blocks mix)
open Cells (apart above)
open SteinbergForms.Leaf.Potential (lg)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {Y : Set (Pt (m + 1))}
  {b : Back L} {F : Divisor (m + 1)} {ε δ B : ℝ}

theorem exists_pack {α : Type} [Fintype α] (r : α → Bop K) (l : ∑ j, (r j).rank ≤ 1) : ∃ a : α → Bop K, (∀ j, Deep 0 (a j)) ∧ ∀ {x : Bop K} {δ}, Shrinks x δ → ∀ j,
    ∃ z y x' : Bop K, Deep 0 z ∧ Deep 0 y ∧ Shrinks x' δ ∧ r j * y = r j * x' ∧ ∀ S : α → L.Fun, op z • op x • ∑ i, op (a i) • S i = op y • S j := by
  choose k p e f using fun j => (r j).exists_right_proj
  obtain ⟨π, o, h⟩ := Limit.exists_blocks_le (K := K) infinite_univ (r · |>.rank_nonneg) l
  have C (j) := (Bop.Copies.nonempty (k := 1) (o.proj j) (p j) (by simp [e, h])).some
  refine ⟨fun j => (C j).v 0 * π j, fun j => ((C j).deep_v 0).mul (o.proj j).deep, fun s j => ?_⟩
  obtain ⟨x', z, s', n, q⟩ := s.exists_ore (Bop.deep_zero_iff.1 ((C j).deep_w 0))
  refine ⟨z, k j * x', x', Bop.deep_zero_iff.2 n, (p j).deep.mul (Bop.deep_zero_iff.2 s'.1), s', by rw [← mul_assoc, f], fun S => ?_⟩
  rw [smul_smul, ← op_mul, ← q, ← (C j).mul_w]
  simp only [Finset.smul_sum, smul_smul, ← op_mul, ← mul_assoc]
  rw [Fintype.sum_eq_single j fun i n => by simp [mul_assoc _ (π i) (π j), o.mul n, -op_mul]]
  simp only [(C j).v_mul, (Fin.sum_univ_one _).symm.trans (C j).sum]

variable (L) in
theorem exists_room : ∃ (R : Room L) (T : Set Site), R.cut = 1 ∧ L.sites ⊆ T ∧ T ⊆ R.all ∧ (T \ L.sites).Infinite ∧ T ∩ R.cells ⊆ L.sites := by
  obtain ⟨U, c, i, d⟩ := SteinbergForms.Filling.Stage.exists_room L.countable
  obtain ⟨S, x, y, i, j⟩ := exists_middle (S := L.sites) (T := L.sites ∪ U) subset_union_left (by simpa [d.symm.sdiff_eq_left])
  obtain ⟨Z, z, k, d⟩ := SteinbergForms.Filling.Stage.exists_room (L.countable.union c)
  obtain ⟨g, s⟩ := SteinbergForms.Filling.Stage.exists_swap (L.countable.union c) z k d
  exact ⟨⟨S, _, Z, g, s, x, y, i, 1, .one, .one, by simp⟩, L.sites ∪ U \ S, rfl, by simp, by grind, j.mono (by grind), by grind⟩

theorem Room.exists_perms (R : Room L) {E T : Set Site} (c : E.Countable) (l : T ⊆ R.all) (d : T ∩ R.cells ⊆ L.sites) : ∃ g k : Equiv.Perm Site,
    (∀ s ∈ T, g s = s) ∧ (∀ s ∈ R.cells, k s = s) ∧ (∀ s ∈ E, g s ∉ R.far) ∧ ∀ s ∈ E, s ∉ L.sites → k (g s) ∉ R.all ∪ R.far := by
  obtain ⟨N, -, i, n⟩ := SteinbergForms.Filling.Stage.exists_room (R.isSwap.left.union R.isSwap.right)
  have x := R.subset; have y := disjoint_left.1 R.isSwap.disjoint; simp only [disjoint_right, mem_union] at n
  obtain ⟨g, a, p⟩ := Limit.exists_perm_into (T := N) (R.isSwap.left.mono l) c (i.mono (by grind))
  obtain ⟨k, e, q⟩ := Limit.exists_perm_into (T := N) (R.isSwap.left.mono x) (c.image g) (i.mono (by grind))
  refine ⟨g, k, a, e, fun s m => by have := p ⟨s, m, rfl⟩; grind, fun s m o => ?_⟩
  obtain ⟨-, u⟩ | u := q ⟨_, ⟨s, m, rfl⟩, rfl⟩; swap; · exact n u
  rw [k.injective (e _ u)] at u
  obtain ⟨-, v⟩ | v := p ⟨s, m, rfl⟩
  exacts [(o (g.injective (a _ v) ▸ d ⟨v, u⟩)).elim, (n v (.inl (x u))).elim]

theorem exists_abs_flatWeight_le (β : Rim →₀ ℝ) : ∃ C ≥ 0, ∀ y, |baseWeightValuation y β| ≤ C := by
  refine ⟨∑ c ∈ β.support, |β c| * |(c.depth : ℝ)|, by positivity, fun y => (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun c _ => ?_)⟩
  have := Potential.log_nonpos_of_le_one (show c.size y ≤ 1 from max_le (Roots.norm_lt_one _).le (by simpa using Leaf.negPower_le_negPower.2 (Rat.cast_nonneg.2 c.pos.le)))
  exact (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (abs_le_abs_of_nonneg (by linarith) (by linarith [le_size c y])) (abs_nonneg _))

set_option maxHeartbeats 800000 in
theorem make_on (two : 2 ≤ m) (stock : Stock L b.home) {𝒱 : Finset (Finset Rim)} (q : Request A (coords m)) {rule} (large : rule ∈ fractions A b (low · (|B| • border m) - |B|))
    (h𝒱 : ∀ V ∈ 𝒱, (V : Set Rim).Pairwise Rim.Apart ∧ ∃ μ > 0, ∀ c ∈ V, A.Holds μ c) (hF : F ∈ poles (coords m)) (ample : F.Ample)
    {β : Rim →₀ ℝ} (miss : ∀ r, β r ≠ 0 → A.Misses r) :
    ∃ δ > 0, ∃ μ > 0, ∀ U ∈ 𝓝 (1 : G), ∀ r > 0, ∃ p : Set G × ℝ, p.1 ∈ 𝓝 1 ∧ 0 < p.2 ∧ ∃ Y θ, A.Inner μ (coords m) Y ∧
      ∀ q' : Request A (coords m), ∃ 𝒳 : ∀ V : 𝒱, Set (L.Listing (gauss m) V), (∀ V : 𝒱, 𝒳 V ∈ lists L V.1) ∧ ∀ X : ∀ V : 𝒱, L.Listing (gauss m) V,
        (∀ V, ((X V).unit = stock.unit ∧ ∀ j, (X V).leaves j ⊆ b.home ∧ (X V).piece j ⊆ stock.reach V) ∧ X V ∈ 𝒳 V) → ∃ T : L.Fun,
        (T.IsSection q'.set q'.depth ∧ T.IsBoundedByPow univ q'.set fun z => Leaf.pw (low z F + baseWeightValuation z.base β - q.err)) ∧
        ∀ (x : Bop K) (s : Set L.Fun), Shrinks x δ → s.Finite → op x • T ∈ s → (∀ S ∈ s, S.IsSection Y θ ∧ S.IsBoundedByPow univ Y (denominatorBound (B • border m) B)) →
          ∀ R ⊆ L.sitesᶜ, R.Countable → ∃ Φ : L.Fun → G × Pt (m + 1) → Bop K, (∃ g : Equiv.Perm Site, (∀ s ∈ L.sites, g s = s) ∧ ∀ S ∈ s, (g • Φ S, p) ∈ rule) ∧
            (∀ (J : Type) [Fintype J] (c : J → Bop K) (S : J → L.Fun), (∀ j, (c j).On R) → ∀ y : G × _, y.1 ∈ b.home → ∀ t,
              (∑ j, L.left (c j) (S j)).IsBoundedByPow (y.1 • U) (blob y.2 r) (fun _ => Leaf.pw t) → Deep (t - q.err) (∑ j, c j * Φ (S j) y)) ∧
            ∀ V, ∑ j, (X V).share ((X V).leaves j) * (1 - (Φ (op x • T) ((X V).point j)).count (q.err + baseWeightValuation ((X V).point j).2.base β)) ≤ q.err := by
  choose apart μ pμ holds using fun V : 𝒱 => h𝒱 V V.2
  have tiny (a : ℝ) {e : ℝ} (p : 0 < e) : ∀ᶠ x in 𝓝 0, a * x ≤ e := ((continuous_const_mul a).tendsto' 0 0 (mul_zero _)).eventually_le_const p
  obtain ⟨ε, pε, e₁, e₂, e₃, e₄⟩ := ((tiny 4 one_pos).and <| (tiny 3 q.pos).and <| (tiny (Fintype.card (Σ V : 𝒱, V.1)) one_pos).and <|
    eventually_all.2 fun V : 𝒱 => tiny (V.1.card * 19) q.pos).exists_gt
  obtain ⟨δ, pδ, circle⟩ := (eventually_mem_nhdsWithin.and <| eventually_all.2 fun c : Σ V : 𝒱, V.1 =>
    exists_circle b two (pμ c.1) (holds c.1 _ c.2.2) hF ample pε (by linarith) stock.pos miss).exists
  obtain ⟨n, large, reach⟩ := ((fractions_iff.1 large).and <| eventually_all.2 fun V : 𝒱 => Interior.eventually (A := A) (W := coords m)
    (Y := stock.reach V ∩ A.zone (μ V) (coords m) 1) ⟨_, pμ V, (stock.bounded V).subset inter_subset_left, 1, one_pos, inter_subset_right⟩).exists
  obtain ⟨ξ, pξ, inner⟩ := interior_region (A := A) (W := coords m) n
  obtain ⟨ν, pν, lν⟩ := exists_margin (lt_min pξ (lt_min pδ (Nat.one_div_pos_of_nat (n := n))))
  simp only [le_min_iff] at lν
  have hY : Interior (shrink A ν) (coords m) (region A (coords m) n) := ⟨ν, pν, (inner_shrink ..).2 (inner_mono inner lν.1)⟩
  refine ⟨δ, pδ, ν, pν, fun U u r pr => ?_⟩
  obtain ⟨R, T, one, t₁, t₂, t₃, t₄⟩ := exists_room L
  have := neBot_of_interior_shrink (b := b) (R := R) two pν hY
  have mild := mild_low (A := shrink A ν) (W := coords m) (Submodule.smul_mem _ |B| border_mem) |B|
  obtain ⟨C, hC⟩ := exists_abs_le hY.bounded (mild.slow hY)
  obtain ⟨H, pH, hH⟩ := exists_abs_flatWeight_le β
  obtain ⟨η, pη, η₁, η₂⟩ := ((tiny 1 pε).and (tiny (1 + 7 * ε + 2 * (|C| + 1 + H)) (mul_pos pε pε))).exists_gt
  obtain ⟨t, large, circle, read, ⟨err, loss, loss'⟩, ⟨supp, -⟩, radius⟩ := ((large ν _ (by linarith [lν.2.2]) .rfl hY R).and <|
    (eventually_all.2 fun c => circle c ν _ R T (by linarith [lν.2.1]) hY one t₁ t₂ t₃).and <| (eventually_read hY mild one_pos).and <|
    (eventually_err pη).and <| (eventually_leaves u).and (of_radius (Ioc_mem_nhdsGT pr))).exists
  have I := interior_region (A := shrink A ν) (W := coords m) t.quality
  refine ⟨(t.leaves, t.modulus), t.leaves_mem, t.modulus_pos, _, t.quality, I.elim fun _ h => inner_mono ((inner_shrink ..).1 h.2) (by linarith [h.1]), fun q' => ?_⟩
  refine ⟨_, fun V => (eventually_zone (W := coords m) (holds V) (pμ V).le).and <|
    Eventually.and (lists_le (eventually_share one_pos)) <| eventually_all.2 fun c : V.1 => (tendsto_part c.2).eventually (circle ⟨V, c⟩ q'), fun X hX => ?_⟩
  have mem (V j) : (X V).piece j ⊆ region A (coords m) n := fun z i => reach V ⟨((hX V).1.2 j).2 i, ((hX V).2.1 j z i).1⟩
  choose S ρ oS oρ rank good lower using fun c : Σ V : 𝒱, V.1 => (hX c.1).2.2.2 c.2 (hX c.1).1.1 (fun j => ((hX c.1).1.2 j).1) fun j => mem c.1 j
  obtain ⟨a, da, pack⟩ := exists_pack (L := L) ρ ((Finset.sum_le_card_nsmul _ _ _ fun c _ => rank c).trans (by rwa [nsmul_eq_mul]))
  refine ⟨∑ c, op (a c) • S c, ⟨.sum fun c _ => (Stable.isSection ..).smul (good c).1 (Bop.deep_zero_iff.1 (da c)), .sum fun c _ =>
    (Stable.le ..).smul ((good c).2.weaken fun _ _ => Leaf.negPower_anti (by linarith only [e₂, pε])) (Bop.deep_zero_iff.1 (da c))⟩, fun x s sx fin self sec E sE cE => ?_⟩
  choose z y x' dz dy sx' eq₁ eq₂ using pack sx
  replace eq₂ (c) := eq₂ c S
  generalize op x • ∑ c, op (a c) • S c = P at self eq₂
  choose N cN oN using fun S : L.Fun => S.exists_on
  choose M cM oM using fun c => (y c).exists_on
  obtain ⟨g, k, f₁, f₂, far, out⟩ := R.exists_perms (cE.union ((fin.countable.biUnion fun S _ => cN S).union (countable_iUnion cM))) t₂ t₄
  have fg (s) (i : s ∈ L.sites) := f₁ s (t₁ i); have fk (s) (i : s ∈ L.sites) := f₂ s (R.sites i)
  have f (s) (i : s ∈ L.sites) : (k * g) s = s := by simp [fg s i, fk s i]
  let π := (L.copy g fg).map.trans (L.copy k fk).map
  have ripe (S) (i : S ∈ s) : Ripe (shrink A ν) (coords m) t.quality (low · (|B| • border m) - |B|) (π S) :=
    ⟨(isSection_copy fk).2 ((isSection_copy fg).2 (sec S i).1), (le_copy fk).2 <| (le_copy fg).2 <| (sec S i).2.weaken fun z i => by
      simp only [I.divisorWeight_eq_powNeg_of_interior (Submodule.smul_mem _ B border_mem) i, Leaf.negPower_le_negPower, map_smul, smul_eq_mul]
      exact sub_le_sub (mul_le_mul_of_nonpos_right (le_abs_self B) (low_border_le (I.log_ne i))) (le_abs_self B)⟩
  have off (S) (i : S ∈ s) : (π S).On R.farᶜ := ((L.copy k fk).on_iff.2 ((L.copy g fg).on_iff.2 (oN S))).mono <| forall_mem_image.2 <| forall_mem_image.2 fun x j =>
    (em (x ∈ L.sites)).symm.imp (fun n e => out x (.inr (.inl (mem_biUnion i j))) n (.inr e)) fun n => (f x n).symm.subst (motive := (· ∈ L.sites)) n
  have rc : R.cut.rank = 1 := by simp [one]
  have pμ := t.fractionData.rank_pos
  obtain ⟨v, ov, dv, count⟩ := t.fractionData.fractionConstruction.exists_count (x := fun j : Σ V, (X V).J => (((X j.1).point j.2).1, ⟨_, mem _ _ ((X j.1).point_mem j.2).2⟩)) (C := |C| + 1 + H)
    (mul_pos R.pos pμ) err.1 (fun j => (t.fractionData.off_read (off P self) (((X j.1).point j.2).1, ⟨_, mem _ _ ((X j.1).point_mem j.2).2⟩)).mul
      (Bop.on_power _ (-baseWeightValuation ((X j.1).point j.2).2.base β))) (fun _ => by rw [← mul_assoc, t.fractionData.jets_read (by simp [one])]) pε (by positivity)
    (fun j => (read (ripe P self) _).mul (.power _) (by linarith only [le_of_abs_le (hH ((X j.1).point j.2).2.base), le_abs_self C,
      (abs_le.1 (hC _ (mem _ _ ((X j.1).point_mem j.2).2))).1])) (by linarith only [loss', η₁])
    (by have := loss.1; grw [err.2]; linarith only [η₂, loss', mul_le_mul_of_nonneg_left (show t.loss ≤ ε by linarith only [loss', η₁]) pη.le])
  refine ⟨fun S y => (k * g)⁻¹ • t.fractionData.frac v y (π S), ⟨_, f, fun S i => large _ ⟨_, v, ripe S i, off S i, by simp [one], ov, dv, 
    funext fun y => smul_inv_smul (k * g) (t.fractionData.frac v y (π S))⟩⟩,
    fun J _ c S o y home τ le => ?_, fun V => le_trans ?_ (e₄ V)⟩
  · refine ((t.fractionData.deep_frac (x := y) dv fun _ => ((le_copy fk).2 ((le_copy fg).2 le)).onto (by rw [b.rep_eq home]; exact fun z i => i.1.trans radius.2)
      (by rw [b.rep_eq home]; exact smul_set_mono supp)).perm (k * g)⁻¹).mono (by linarith only [loss', η₁, e₂, pε]) |>.of_eq ?_
    simp only [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(L.copy g fg).left _ ((o j).mono sE), (L.copy k fk).left _ (by simpa [image_compl_eq g.bijective, Site.image_of_fix fg] using ((o j).mono sE).perm g), smul_smul,
      ← t.fractionData.mul_frac (((o j).perm (k * g)).mono (forall_mem_image.2 fun x i => out x (.inl i) (sE i))), smul_mul', inv_smul_smul]; rfl
  simp only [fun x a r => show t.fractionData.fractionConstruction.frac v x (a * (Bop.power K r).1) = t.fractionData.fractionConstruction.frac v x a * (Bop.power K r).1 by
    rw [← ((Bop.on_power ∅ r).central a).eq, ← t.fractionData.fractionConstruction.mul_frac _ _ _ (Bop.on_power ..), ((Bop.on_power ∅ r).central _).eq], count_mul_power, sub_neg_eq_add] at count
  rw [← sum_part]
  refine (Finset.sum_le_card_nsmul _ _ (19 * ε) fun c _ => le_of_mul_le_mul_left ?_ pμ).trans (by simp [mul_assoc])
  have h := lower ⟨V, c⟩ _ _ ((sx' ⟨V, c⟩).perm g) (((oM ⟨V, c⟩).perm g).mono (forall_mem_image.2 fun x i => far x (.inr (.inr (mem_iUnion_of_mem _ i))))) ((dy _).perm g)
    (by simpa only [smul_mul', (oρ _).fixed f₁] using congr(g • $(eq₁ ⟨V, c⟩)))
  replace h := h.trans <| Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_trans (by
    change _ ≤ ((t.fractionData.cell _).read ((L.copy k fk).map ((L.copy g fg).map P))).count _
    rw [read_copy _ fk (t.sites_eq ▸ f₂), Bop.count_perm, ← op_smul_eq_mul, ← map_smul, ← (oS _).copy_eq fg f₁, ← (L.copy g fg).smul, ← eq₂, (L.copy g fg).smul, map_smul]
    exact ((dz _).perm g).count_mul_right _) ((count ⟨V, j⟩).trans
      (mul_le_mul_of_nonneg_left (add_le_add (Bop.count_mono _ (add_le_add e₂ le_rfl)) le_rfl) (mul_pos R.pos pμ).le))) ((hX V).2.2.1 j).1
  have sum := (part c.2 (X V)).sum_share fun _ => 1
  simp only [rc, one_mul, mul_left_comm _ t.fractionData.rank, ← Finset.mul_sum] at h
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Bop.count_perm, mul_one, Finset.sum_singleton,
    fun j => t.fractionData.frac_eq (mem V j ((X V).point_mem j).2), show (part c.2 (X V)).share = (X V).share from rfl] at h sum ⊢
  rw [sum] at h ⊢; linarith only [h]

theorem make (two : 2 ≤ m) (stock : Stock L b.home) {𝒱 : Finset (Finset Rim)} (q : Request A (coords m)) {rule} (large : rule ∈ fractions A b (low · (|B| • border m) - |B|))
    (h𝒱 : ∀ V ∈ 𝒱, (V : Set Rim).Pairwise Rim.Apart ∧ ∃ μ > 0, ∀ c ∈ V, A.Holds μ c) (hF : F ∈ poles (coords m)) (ample : F.Ample) :
    ∃ δ > 0, ∃ μ > 0, ∀ U ∈ 𝓝 (1 : G), ∀ r > 0, ∃ p : Set G × ℝ, p.1 ∈ 𝓝 1 ∧ 0 < p.2 ∧ ∃ Y θ, A.Inner μ (coords m) Y ∧
      ∀ 𝒳 : ∀ V, Set (L.Listing (gauss m) V), (∀ V, 𝒳 V ∈ lists L V) → ∀ q' : Request A (coords m), ∃ T : L.Fun, Good q' F q.err T ∧
        ∀ (x : Bop K) (s : Set L.Fun), Shrinks x δ → s.Finite → op x • T ∈ s → (∀ S ∈ s, S.IsSection Y θ ∧ S.IsBoundedByPow univ Y (denominatorBound (B • border m) B)) →
          ∀ R ⊆ L.sitesᶜ, R.Countable → ∃ Φ : L.Fun → G × Pt (m + 1) → Bop K, (∃ g : Equiv.Perm Site, (∀ s ∈ L.sites, g s = s) ∧ ∀ S ∈ s, (g • Φ S, p) ∈ rule) ∧
            (∀ (J : Type) [Fintype J] (c : J → Bop K) (S : J → L.Fun), (∀ j, (c j).On R) → ∀ y : G × _, y.1 ∈ b.home → ∀ t,
              (∑ j, L.left (c j) (S j)).IsBoundedByPow (y.1 • U) (blob y.2 r) (fun _ => Leaf.pw t) → Deep (t - q.err) (∑ j, c j * Φ (S j) y)) ∧
            ∀ V ∈ 𝒱, ∃ X ∈ 𝒳 V, X.unit = stock.unit ∧ (∀ j, X.leaves j ⊆ b.home ∧ X.piece j ⊆ stock.reach V) ∧
              ∑ j, X.share (X.leaves j) * (1 - (Φ (op x • T) (X.point j)).count q.err) ≤ q.err := by
  obtain ⟨δ, pδ, μ, pμ, H⟩ := make_on (β := 0) two stock q large h𝒱 hF ample (by simp)
  refine ⟨δ, pδ, μ, pμ, fun U u r o => ?_⟩
  obtain ⟨p, u, o, Y, θ, inner, H⟩ := H U u r o
  refine ⟨p, u, o, Y, θ, inner, fun 𝒳 long q' => ?_⟩
  obtain ⟨𝒴, mem, H⟩ := H q'
  choose X h k l using fun V : 𝒱 => ((stock.out (h𝒱 V V.2).1).and_eventually (Eventually.and (mem V) (long V))).exists
  obtain ⟨T, good, H⟩ := H X fun V => ⟨h V, k V⟩
  simp only [map_zero, add_zero] at good H
  exact ⟨T, ⟨good.1, good.2.weaken fun _ i => (q'.interior.divisorWeight_eq_powNeg_of_interior hF i _).ge⟩, fun x s a b c d R e f => (H x s a b c d R e f).imp fun _ H =>
    ⟨H.1, H.2.1, fun V i => ⟨X ⟨V, i⟩, l ⟨V, i⟩, (h ⟨V, i⟩).1, (h ⟨V, i⟩).2, H.2.2 ⟨V, i⟩⟩⟩⟩

def _root_.SteinbergForms.Filling.Stokes.AnnulusStageData.Complete (Z : AnnulusStageData L A) (b : Back L) : Prop := (∃ s : Stock L b.home, s.unit = Z.unit ∧ s.reach = Z.reach) ∧
  ∀ B k, ∃ rule ∈ fractions A b (low · (|B| • border m) - |B|), ∀ p : Set G × ℝ, p.1 ∈ 𝓝 1 → 0 < p.2 → ∃ q : Set G × ℝ, q.1 ∈ 𝓝 1 ∧ 0 < q.2 ∧
    ∀ a (g : Equiv.Perm Site), (∀ s ∈ L.sites, g s = s) → (g • a, p) ∈ rule → a ∈ Z.Frac B k ∧ q ≤ Z.modulus a B k

variable (A b) in
theorem exists_complete (two : 2 ≤ m) (𝒮 : ℝ → Set _) (count : ∀ B, (𝒮 B).Countable) (large : ∀ B, 𝒮 B ⊆ (fractions A b (low · (|B| • border m) - |B|)).sets) :
    ∃ Z : AnnulusStageData L A, Z.Complete b ∧ Z.O = b.home ∧ (∀ B k, ∀ᶠ f in fractions A b (low · (|B| • border m) - |B|), f.1 ∈ Z.Frac B k) ∧ ∀ B, ∀ s ∈ 𝒮 B, ∀ᶠ k in atTop,
      ∀ a ∈ Z.Frac B k, ∃ f ∈ s, ∃ g : Equiv.Perm Site, (∀ s ∈ L.sites, g s = s) ∧ g • f.1 = a ∧ Z.modulus a B k ≤ f.2 := by
  have := L.second
  obtain ⟨stock⟩ := nonempty_stock two b
  obtain ⟨U, hU⟩ := (𝓝 (1 : G)).exists_antitone_basis
  choose ℛ sub cℛ acts using fun B : ℝ => exists_rules A b two (abs_nonneg B)
  have mild (B : ℝ) (A) := mild_low (A := A) (W := coords m) (Submodule.smul_mem _ |B| border_mem) |B|
  have gen (B : ℝ) : (generate (ℛ B ∪ 𝒮 B)).IsCountablyGenerated := ⟨_, (cℛ B).union (count B), rfl⟩
  choose r hr using fun B => (generate (ℛ B ∪ 𝒮 B)).exists_antitone_basis
  let rule (B k) := {f ∈ r B k | (∃ S ⊆ L.sitesᶜ, S.Countable ∧ ∀ x, (f.1 x).On S) ∧ ∀ x, Deep (low x.2 (|B| • border m) - |B| - 1) (f.1 x)}
  have big (B k) : rule B k ∈ fractions A b (low · (|B| • border m) - |B|) :=
    inter_mem (le_generate_iff.2 (union_subset (sub B) (large B)) ((hr B).mem k)) (eventually_sites.and (eventually_deep (mild B) one_pos))
  let p (i : ℕ) : Set G × ℝ := (U i, 1 / (i + 1))
  let N (a B k) := {i | ∃ f ∈ rule B k, ∃ g : Equiv.Perm Site, (∀ s ∈ L.sites, g s = s) ∧ g • f.1 = a ∧ p (i + k) ≤ f.2}
  have fine {q : Set G × ℝ} (u : q.1 ∈ 𝓝 1) (o : 0 < q.2) (k) : ∃ i, p (i + k) ≤ q :=
    ((tendsto_add_atTop_nat k).eventually ((hU.eventually_subset u).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const o))).exists
  have perm {g : Equiv.Perm Site} (h : ∀ s ∈ L.sites, g s = s) (a B k) : N a B k ⊆ N (g • a) B k := fun i ⟨f, r, e, x, y, l⟩ =>
    ⟨f, r, g * e, by simp +contextual [h, x], by rw [mul_smul, y], l⟩
  have inv {g : Equiv.Perm Site} (h : ∀ s ∈ L.sites, g s = s) (s) (i : s ∈ L.sites) : g⁻¹ s = s := Equiv.Perm.inv_eq_iff_eq.2 (h s i).symm
  have rules {B s} (i : s ∈ ℛ B ∪ 𝒮 B) := (hr B).eventually_subset (mem_generate_of_mem i)
  refine ⟨{
    O := b.home, isOpen := b.isOpen, nonempty := b.nonempty, subset := b.subset, unit := stock.unit, reach := stock.reach, bounded_reach := stock.bounded
    Frac B k := {a | (N a B k).Nonempty}
    modulus a B k := p (sInf (N a B k) + k)
    anti B j k l a := fun ⟨i, f, r, h⟩ => ⟨i + k - j, f, ⟨(hr B).antitone l r.1, r.2⟩, by rwa [Nat.sub_add_cancel (by omega)]⟩
    sites := ?_
    perm h f := h.mono (perm f _ _ _)
    bounded B q := ?_
    modulus_perm a g f := funext₂ fun B k => by rw [(perm f a B k).antisymm (by simpa using perm (inv f) (g • a) B k)]
    modulus_pos _ _ _ := ⟨hU.mem _, Nat.one_div_pos_of_nat⟩
    modulus_le _ _ _ := Nat.one_div_le_one_div le_add_self
    acts B W D s one d _ := ?_
    make q B k h d flat := ?_ }, ⟨⟨stock, rfl, rfl⟩, fun B k => ⟨_, big B k, fun q u o => let ⟨i, l⟩ := fine u o k
      ⟨p (i + k), hU.mem _, Nat.one_div_pos_of_nat, fun a g f r =>
        have mem : i ∈ N a B k := ⟨_, r, _, inv f, inv_smul_smul .., l⟩
        have l := Nat.add_le_add_right (Nat.sInf_le mem) k
        ⟨⟨i, mem⟩, hU.antitone l, Nat.one_div_le_one_div l⟩⟩⟩⟩,
    rfl, fun B k => ?_, fun B s i => (rules (.inr i)).mono fun k l a h => let ⟨f, r, h⟩ := Nat.sInf_mem h; ⟨f, l r.1, h⟩⟩
  · rintro B k a ⟨_, _, ⟨_, ⟨S, s, c, o⟩, _⟩, g, f, rfl, _⟩
    exact ⟨g '' S, by simpa [image_compl_eq g.bijective, Site.image_of_fix f, -image_subset_iff] using image_mono (f := g) s, c.image _, fun x => (o x).perm g⟩
  · obtain ⟨C, h⟩ := exists_abs_le q.interior.bounded ((mild B A).slow q.interior)
    refine ⟨-C - 1, .of_forall ?_⟩
    rintro k a ⟨_, _, r, g, _, rfl, _⟩ x i
    exact ((r.2.2 x).perm g).mono (by linarith [(abs_le.1 (h _ i.2)).1])
  · have : Fence W := ⟨s, one⟩
    obtain ⟨E, e, pos, le, acts⟩ := acts B W D d.mem
    refine ⟨_, |B| + 1, hasPoles (widen_mem e |B|), add_nonneg pos (smul_nonneg (abs_nonneg B) border_nonneg), fun q => ?_⟩
    obtain ⟨n, ln⟩ := q.le_nth.exists
    obtain ⟨n', s, i, acts⟩ := acts n
    obtain ⟨μ, o, inner⟩ := id (interior_region (A := A) (W := W) n')
    refine ⟨μ, o, (rules (.inl i)).mono fun k l a h => ⟨_, n', inner, fun S sec bd => ?_⟩⟩
    obtain ⟨f, ⟨r, ⟨T, t, -, on⟩, -⟩, g, fix, rfl, small⟩ := Nat.sInf_mem h
    obtain ⟨x, S', sx, ripe, w⟩ := (acts f (l r)).perm fix (on · |>.mono t) small S ⟨sec, bd.weaken fun z i => by
      simpa [(interior_region n').divisorWeight_eq_powNeg_of_interior d.mem i] using low_anti ((interior_region n').log_ne i) d.mem e le⟩
    exact ⟨x, S', sx.mono ln.2.2, ripe.1.mono ln.1 ln.2.1, (ripe.2.onto ln.1).weaken fun z i => (q.interior.divisorWeight_eq_powNeg_of_interior (widen_mem e |B|) i _).ge,
      fun y i => (w y ⟨i.1, ln.1 i.2⟩).mono ln.2.2 (le_sup_of_le_left (Leaf.negPower_le_negPower.2 ln.2.1))⟩
  · obtain ⟨δ, pδ, μ, pμ, H⟩ := make two stock q (big B k) h (widen_mem (W := coords m) (fun l i => d.mem l i) q.err)
      fun j => by have := q.pos; simp [flat]; positivity
    refine ⟨δ, pδ, μ, pμ, fun V u ρ o 𝒳 long => ?_⟩
    obtain ⟨w, u, o, Y, θ, inner, H⟩ := H V u ρ o
    obtain ⟨i, le⟩ := fine u o k
    refine ⟨Y, θ, inner, fun q' => ?_⟩
    obtain ⟨T, good, H⟩ := H _ (fun V => inter_mem (lists_le (long V)) (eventually_fine (hU.mem (i + k)) (Nat.one_div_pos_of_nat (n := i + k)))) q'
    refine ⟨T, good.1, good.2, fun x s sx fin self sec R sR cR => ?_⟩
    obtain ⟨Φ, ⟨g, f, mem⟩, rel, H⟩ := H x s sx fin self sec R sR cR
    replace mem (S) (j : S ∈ s) : i ∈ N (Φ S) B k := ⟨_, mem S j, _, inv f, inv_smul_smul .., le⟩
    have l := Nat.add_le_add_right (Nat.sInf_le (mem _ self)) k
    refine ⟨Φ, fun S j => ⟨i, mem S j⟩, fun J _ c S h y i t _ l => (rel J c S (h · |>.2.1) y i.1 t l).small q.pos.le, fun V j => ?_⟩
    obtain ⟨X, ⟨x, fine⟩, unit, home, sum⟩ := H V j
    exact ⟨X, x, fun j => ⟨subset_inter (home j).1 ((fine j).1.trans (inter_subset_right.trans (smul_set_mono (hU.antitone l)))),
      fun z k => ((fine j).2 k).out.trans (Nat.one_div_le_one_div l)⟩, unit, (home · |>.2), sum⟩
  · refine (Eventually.and (big B k) (fractions_iff (p := fun f => ∃ i, p (i + k) ≤ f.2) |>.2 <|
      .of_forall fun _ _ _ _ _ _ _ => .of_forall fun t _ _ => fine t.leaves_mem t.modulus_pos k)).mono fun f ⟨r, i, l⟩ => ⟨i, f, r, 1, by simp, one_smul .., l⟩

variable (A b) in
theorem exists_countable_fraction_representatives (two : 2 ≤ m) (𝒮 : ℝ → Set _) (count : ∀ B, (𝒮 B).Countable) (large : ∀ B, 𝒮 B ⊆ (fractions A b (low · (|B| • border m) - |B|)).sets) :
    ∃ Z : AnnulusStageData L A, Z.O = b.home ∧ (∀ B k, ∀ᶠ f in fractions A b (low · (|B| • border m) - |B|), f.1 ∈ Z.Frac B k) ∧ ∀ B, ∀ s ∈ 𝒮 B, ∀ᶠ k in atTop,
      ∀ a ∈ Z.Frac B k, ∃ f ∈ s, ∃ g : Equiv.Perm Site, (∀ s ∈ L.sites, g s = s) ∧ g • f.1 = a ∧ Z.modulus a B k ≤ f.2 :=
  (exists_complete A b two 𝒮 count large).imp fun _ => And.right

theorem _root_.SteinbergForms.Filling.Stokes.nonempty_annulusStageData (two : 2 ≤ m) (L : Setting K (m + 1) Γ G) (A) : Nonempty (AnnulusStageData L A) :=
  (exists_countable_fraction_representatives A (Classical.arbitrary (Back L)) two (fun _ => ∅) (by simp) (by simp)).nonempty

end SteinbergForms.Filling.Stokes.Make
