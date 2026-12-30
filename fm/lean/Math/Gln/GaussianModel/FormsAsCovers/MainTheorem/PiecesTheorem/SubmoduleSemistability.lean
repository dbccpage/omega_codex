import Gln.GaussianModel.FormsAsCovers.RankModules.Main

noncomputable section

namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology Steps
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)
open Maass (FieldUltraproduct ulim tendsto_rk_ultralimit)

local notation "𝒰" => hyperfilter ℕ

theorem _root_.FormsAsCovers.Summit.Prime.exists_away {S T U : Set Site} (s : S.Countable) (t : T.Countable) (u : U.Countable) (d : Disjoint S T) : ∃ g : Laurent.Sym, (∀ s ∈ S, g s = s) ∧ Disjoint T (g '' U) := by
  have k := u.mono (Set.sdiff_subset (t := S))
  obtain ⟨b, e⟩ := Site.exists_disjoint k (s.union t)
  obtain ⟨g, x, y⟩ := Site.exists_glue₂ s k 1 b Set.disjoint_sdiff_right (by simpa using e.mono_left Set.subset_union_left)
  refine ⟨g, x, Set.disjoint_right.2 (Set.forall_mem_image.2 fun i m n => ?_)⟩
  by_cases c : i ∈ S
  exacts [Set.disjoint_left.1 d c (by rwa [x i c] at n), Set.disjoint_left.1 e (.inr n) ⟨i, ⟨m, c⟩, (y i ⟨m, c⟩).symm⟩]

section
variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {ι : Type} {M : Kron k ι} {j : SitedFieldEmbedding k L} {d : Op k} {C γ η : ℝ}

theorem Kron.matched' (pos : 0 < γ) (semi : ∀ X, (∀ a ∈ M.ring, Keeps a X) → -γ ≤ M.tilt j (j X)) (top : M.tilt j ⊤ ≤ γ) : M.Matched γ := by
  obtain ⟨e, ie, le, ne⟩ := exists_fraction k (r := M.l / 4) (by linarith [M.l_mem.1]) (by linarith [M.l_mem.2]) M.countable
  obtain ⟨f, jf, lf, nf⟩ := exists_fraction k (r := 1 / 4) (by norm_num) (by norm_num) M.countable
  rw [Kron.tilt_eq_sub (Class.top _) le_rfl le lf ne nf] at top
  simp only [img_top, Op.rk_range, OpHom.rank_map] at top
  suffices ∃ x ∈ M.ring, ‖M.p * e‖ - γ / 2 < ‖M.q * f * x * (M.p * e)‖ from
    let ⟨x, m, h⟩ := this; ⟨e, f, x, ie, jf, le, lf, ne, nf, m, by linarith, by linarith⟩
  by_contra! h
  obtain ⟨mp, ip⟩ := mul_mem_ring_and_idempotent M.p_mem M.p_idem le ie
  obtain ⟨Z, z, b⟩ := exists_obstruction (ε := γ / 8) mp (mul_mem_ring_and_idempotent M.q_mem M.q_idem lf jf).1 ip h (by positivity)
  have := semi Z z.2
  rw [Kron.tilt_eq_sub (by simpa using z.lies) le_rfl le lf ne nf, img_up, img_up, Emb.rk_eq, Emb.rk_eq] at this
  linarith

namespace Kron.IsWild
variable {X Z : L.Sub Unit} (m : d ∈ M.ring) (l : Lies (M.sites ∪ M.spare) d) (pure : ∀ Y, M.IsWild (.id k) Y → irregularity d ⊥ Y ≤ C * (M.tilt j (j Y) + γ))
include m l pure

theorem irregularity_le' : M.IsWild j X → irregularity (up j d) ⊥ X ≤ C * (M.tilt j X + γ) := by
  rintro ⟨T, c, apart, o, keeps⟩
  have := M.disjoint
  let M' := M.enlarge c Set.countable_empty (by grind)
  obtain ⟨w, i, new⟩ := Site.exists_new ℕ (M'.countable.union M'.spare_countable)
  have far : Disjoint ((M.sites ∪ T) ∪ (M.spare ∪ ∅)) (Set.range w) := Set.disjoint_right.2 (Set.forall_mem_range.2 new)
  obtain ⟨Y, s⟩ := exists_shadow (M := M') (j := j) ⟨o, fun m => keeps _ ⟨m.1, Lies.mono m.2 (by grind)⟩⟩ (Set.countable_range w)
    (Set.infinite_range_of_injective i) far
  have y : M.IsWild (.id k) Y := .rational (c.union (Set.countable_range w)) (by grind) (Set.union_assoc .. ▸ s.lies) fun a m =>
    s.keeps_off ⟨o, fun m => keeps _ ⟨m.1, Lies.mono m.2 (by grind)⟩⟩ ⟨⟨m.1, Lies.mono m.2 fun _ n => .inr fun m => n (.inl m)⟩, Lies.mono m.2 fun _ n m => n (.inr m)⟩
  refine le_trans ?_ ((pure Y y).trans_eq (congrArg (fun x => C * (x + γ)) s.tilt_eq))
  have := s.le (.pre (a := d) ⟨⟨m, l.mono (by grind)⟩, l.mono (by grind)⟩ .bot)
  rw [pre_bot, ← Op.ker_map] at this
  simp only [irregularity, excess_bot₂, rk_img]; simp only [excess_eq_rank_sub_rank_inf₂, s.rk_eq, rk_bot]
  linarith [show rk (X ⊓ (up j d).ker) ≤ _ from this]

theorem irregularity_le_mul' (h : M.IsWild j X) (o : On (M.sites ∪ M.spare)ᶜ Z) (le : X ≤ Z) :
    irregularity (up j d) ⊥ X ≤ C * (M.tilt j X + γ * rk Z) := by
  have cS := M.countable.union M.spare_countable
  obtain ⟨p, i, rfl, lp⟩ := exists_idem_off cS o
  obtain ⟨W, dW, cW, lW⟩ := lp.exists_countable
  have oW : On W p.ker := Class.comap _ (Op.lies_iff.1 lW)
  let F (Y : {Y // M.IsWild j Y}) := irregularity (up j d) ⊥ Y - C * M.tilt j Y
  have bound Y : F Y ≤ C * γ := by linarith [Y.2.irregularity_le' m l pure]
  have bdd : BddAbove (Set.range F) := ⟨_, Set.forall_mem_range.2 bound⟩
  have : Nonempty {Y // M.IsWild j Y} := ⟨X, h⟩
  have key : (1 - ‖p‖) * ⨆ Y, F Y ≤ (⨆ Y, F Y) - F ⟨X, h⟩ := by
    rw [Real.mul_iSup_of_nonneg (sub_nonneg.2 (rank_le_one p))]
    refine ciSup_le fun ⟨Y, y⟩ => ?_
    obtain ⟨T, c, apart, oY, -⟩ := id y
    obtain ⟨g, f, far⟩ := exists_copy cS c cW apart
    have oY : On Wᶜ (perm g Y) := On.mono (On.copy oY fun s m => f s (.inl m)) (by grind)
    have e {a : Op k} (la : Lies (M.sites ∪ M.spare) a) :
        rk (img (up j a) (X ⊔ perm g Y ⊓ p.ker)) = rk (img (up j a) X) + (1 - ‖p‖) * rk (img (up j a) Y) := by
      have la := (up j).lies_iff.2 la
      have lc : Lies Wᶜ (up j a) := la.mono (by grind)
      have z : img (up j a) X ⊓ (img (up j a) (perm g Y) ⊓ p.ker) = ⊥ := bot_unique fun v m => mem_bot.2 <| funext fun _ =>
        ((Op.mem_range_idem i).1 (keeps_of_lies o (by rwa [compl_compl]) (img_mono le m.1))).symm.trans (Op.mem_ker.1 m.2.2)
      have := rk_sup_add_inf (img (up j a) X) (img (up j a) (perm g Y) ⊓ p.ker)
      have og := Op.lies_iff.1 lc
      rw [z, rk_bot, add_zero, Indep.rk_inf ⟨Wᶜ, by unfold img; in_class, by rwa [compl_compl]⟩] at this
      rw [img_sup, Stable.img_inf lc oY (by rwa [compl_compl]), this, Op.rk_ker, ← (perm g).rk_eq (img _ Y), ← img_smul, la.fixed f, mul_comm]
    have := le_ciSup bdd ⟨_, h.sup ((y.moved f).inf (value (fun _ _ _ _ _ _ => rk_tens) (On.mono oW dW)))⟩
    have one := e (a := 1) (.of_fixed smul_one)
    simp only [_root_.map_one, img_one] at one
    generalize (⨆ Y, F Y) = s at this ⊢
    simp only [F, irregularity, tilt, excess_bot₂, rk_bot, one, e l, e (Lies.mono M.p_mem.2 Set.subset_union_left),
      e (Lies.mono M.q_mem.2 Set.subset_union_left)] at this ⊢
    linarith
  rw [Op.rk_range]; linarith [mul_le_mul_of_nonneg_left (ciSup_le bound) (norm_nonneg p)]

end Kron.IsWild

theorem Kron.sum_irregularity_le' {j : SitedFieldEmbedding k L} {X : ℕ → L.Sub Unit} {Z} {n : ℕ} (m : d ∈ M.ring) (l : Lies (M.sites ∪ M.spare) d) (z : d * d = 0) (cp : 0 ≤ C)
    (ep : 0 ≤ η) (pure : ∀ Y, M.IsWild (.id k) Y → irregularity d ⊥ Y ≤ C * (M.tilt j (j Y) + γ)) (small : (n + 1) * γ ≤ η) (w : ∀ i, M.IsWild j (X i))
    (o : On (M.sites ∪ M.spare)ᶜ Z) (le : ∀ i, X i ≤ Z) (tight : ∀ i, (n + 1) * M.tilt j (X i) ≤ η * rk Z) :
    ∑ i ∈ .range n, irregularity (up j d) (X i) (X (i + 1)) ≤ 4 * C * η * rk Z := by
  have := rk_nonneg Z
  have b i : irregularity (up j d) ⊥ (X i) ≤ 2 * C * η * rk Z / (n + 1) := (le_div_iff₀ (by positivity)).2 <| by
    linear_combination (n + 1) * (w i).irregularity_le_mul' m l pure o (le i) + C * tight i + C * rk Z * small
  grw [Finset.sum_le_sum fun i _ => (irregularity_le (by rw [← map_mul, z, map_zero]) ..).trans (add_le_add (b i) (b _)), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← add_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith [show 0 ≤ C * η * rk Z by positivity]

end

section
variable {k L : ℕ → Lin} [∀ n, Tensor (k n)] [∀ n, Complete (k n)] [∀ n, Products (k n)] [∀ n, Tensor (L n)] [∀ n, Complete (L n)] [∀ n, Products (L n)] {ι : Type}
  {M : KroneckerSequence k ι} {j : ∀ n, SitedFieldEmbedding (k n) (L n)} {P : ∀ n, (L n).Sub Unit} {γ : ℕ → ℝ} {η : ℝ}

theorem KroneckerSequence.eventually_hasSteps' [Fintype ι] [RamanujanBound.IsHard (FieldUltraproduct 𝒰 k)] (closed : ∀ n, SeparablyClosed (k n)) (t : Tendsto γ 𝒰 (𝓝 0)) (p : ∀ n, 0 < γ n)
    (semi : ∀ n X, (∀ a ∈ (M.term n).ring, Keeps a X) → -γ n ≤ (M.term n).tilt (j n) (j n X)) (top : ∀ n, (M.term n).tilt (j n) ⊤ ≤ γ n)
    (h : ∀ n, (M.term n).IsSub (j n) (P n)) (tight : ∀ n, (M.term n).tilt (j n) (P n) ≤ γ n) (pos : 0 < η) {W} {Y : ∀ n, (k n).Sub Unit}
    {Q : ∀ n, (k n).Sub Unit → Prop} {ζ : ℕ → ℝ} (s : M.lim.Shadows (.uprod 𝒰 j) W (ulim 𝒰 P) (ulim 𝒰 Y))
    (keeps : ∀ n, ∀ a ∈ off (M.term n).ring W, Keeps a (Y n)) (twin : ∀ n, Q n (Y n))
    (low : ∀ n, (M.term n).tilt (j n) (j n (Y n)) ≤ (M.term n).tilt (j n) (P n) + ζ n) :
    ∀ᶠ n in 𝒰, (M.term n).HasSteps (j n) (Q n) η (γ n) (ζ n) (P n) := by
  have cW := s.countable
  have d : Disjoint (M.sites ∪ M.spare) W := s.apart
  have sub n := Set.union_subset_union (M.sites_le n) (M.spare_le n)
  have lies n := on_of_keeps cW (keeps n)
  obtain ⟨T, m, D, D', Z, Z', c, dT, a, a', o, o', z, e, b, b', same⟩ := s.steps (closed_uprod closed) (isSub j h)
    (matched t fun n => Kron.matched' (p n) (semi n) (top n)) (le_of_tendsto_of_tendsto' (M.tendsto_tilt j P) t tight) (η := η / 4) (by positivity)
  obtain ⟨D, f, rfl⟩ := exists_chain_terms c a
  obtain ⟨D', f', rfl⟩ := exists_chain_terms c a'
  obtain ⟨Z, Z', spec, rfl, rfl⟩ := exists_spectator_terms ((M.countable.union M.spare_countable).union cW) o o' e
  simp only [SitedFieldEmbedding.uprod_ultralimit, ← Maass.ultralimit_inf, lim_letter, up_ultralimitOperator] at b b' same
  have chains (Q : ∀ n, (L n).Sub Unit) {D : ℕ → ∀ n, (k n).Sub Unit} (f : ∀ n, (M.term n).IsChain T m (D · n)) : Chains m fun l n => Q n ⊓ j n (D l n) :=
    ⟨fun n _ _ l => inf_le_inf_left _ ((j n).mono ((f n).mono l)), fun n => by simp [(f n).zero], fun n l b => by simp [(f n).last b, (f n).last le_rfl]⟩
  have small {X} (x : Chains m X) (b : ∀ l, M.lim.tilt (.uprod 𝒰 j) (ulim 𝒰 (X l)) ≤ 0) :
      ∀ᶠ n in 𝒰, ∀ l, (m + 1) * (M.term n).tilt (j n) (X l n) ≤ η * rk (Z n) :=
    eventually_steps (m := m) (fun l => (((M.tendsto_tilt j (X l)).const_mul (m + 1 : ℝ)).eventually_lt ((tendsto_rk_ultralimit 𝒰 Z).const_mul η)
      ((mul_nonpos_of_nonneg_of_nonpos (by positivity) (b l)).trans_lt (mul_pos pos z))).mono fun _ => le_of_lt) fun l n b h => by rwa [x.last n l b]
  have q := mul_pos pos z
  filter_upwards [small (chains _ f) b, small (chains _ f') b', (t.const_mul (m + 1 : ℝ)).eventually_le_const (u := η) (by simpa),
    eventually_sameGraded (η' := η / 2 * rk (ulim 𝒰 Z)) (chains _ f) (chains _ f') same (by linarith),
    ((tendsto_rk_ultralimit 𝒰 Z).const_mul η).eventually_const_le (u := η / 2 * rk (ulim 𝒰 Z)) (by linarith)] with n x x' g iso big
  obtain ⟨⟨U, u, cU, fU⟩, oz, r⟩ := spec n
  obtain ⟨V, v, cV, fV⟩ := id oz
  have := sub n
  simp only [lim_sites, lim_spare] at dT
  exact ⟨T ∪ W ∪ U ∪ V, Y n, m, _, _, Z n, Z' n, ((c.union cW).union cU).union cV, by grind, twin n, On.mono (lies n) (by grind),
    fun a m => keeps n a ⟨m.1, m.2.mono (by grind)⟩, low n, (f n).wider (by grind), (f' n).wider (by grind), ⟨U, by grind, cU, fU⟩,
    ⟨V, by grind, cV, fV⟩, ⟨_, lies n, On.mono oz (by grind)⟩, pos_of_mul_pos_right (by linarith) pos.le, r, g, x, x', iso.mono big⟩

end

theorem exists_pure_steps (k₀ : Lin) [Ranked k₀] [RamanujanBound.IsHard k₀] (ι : Type) [Fintype ι] {η : ℝ} (pos : 0 < η) :
    ∃ γ > 0, ∀ ζ ≥ 0, ∃ c, ∀ {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] (_ : Emb k₀ k) (j : SitedFieldEmbedding k L),
      SeparablyClosed k → ∀ (M : Kron k ι) (P : L.Sub Unit), (∀ X, (∀ a ∈ M.ring, Keeps a X) → -γ ≤ M.tilt j (j X)) → M.tilt j ⊤ ≤ γ →
      M.IsSub j P → M.tilt j P ≤ γ → M.HasSteps j (M.Twin c ζ) η γ ζ P := by
  by_contra! H
  have p (n : ℕ) := Nat.one_div_pos_of_nat (α := ℝ) (n := n)
  choose ζ zp H using fun n => H _ (p n)
  obtain ⟨u, i, -⟩ := Site.exists_new (Prop × ℕ) Set.countable_empty
  obtain ⟨w, iw, new⟩ := Site.exists_new ℕ (Set.countable_range u)
  have d : Disjoint (Set.range fun n => u (True, n)) (.range fun n => u (False, n)) := by simp [Set.disjoint_left, i.eq_iff]
  have dW : Disjoint (Set.range (fun n => u (True, n)) ∪ .range fun n => u (False, n)) (.range w) :=
    Set.disjoint_right.2 (Set.forall_mem_range.2 fun n m => new n (m.elim (fun ⟨_, e⟩ => ⟨_, e⟩) fun ⟨_, e⟩ => ⟨_, e⟩))
  choose depth shadow using fun n => exists_twinShadow ι (Set.countable_range _) (Set.countable_range _) (Set.countable_range w)
    (Set.infinite_range_of_injective iw) d dW n (p n) (zp n)
  choose k L _ _ _ _ _ _ e j closed M P semi top sub tight bad using fun n => H n (depth n)
  have := RamanujanBound.IsHard.map (embLim e)
  choose g M' c a b using fun n => (M n).exists_standard_copy i
  choose Y s twin low using fun n => shadow n (j n) (M' n) _ (a n) (b n) ((c n).isSub (sub n))
  obtain ⟨l, t⟩ := exists_kroneckerSequence M'
  let N : KroneckerSequence k ι := ⟨M', _, _, Set.countable_range _, Set.countable_range _, d, a, b, l, t⟩
  have back {n X} (r : ∀ a ∈ (M' n).ring, Keeps a X) a (m : a ∈ (M n).ring) : Keeps a (perm (g n)⁻¹ X) := by
    simpa [← img_smul, Keeps] using (perm (g n)⁻¹).mono (r _ ((c n).ring.2 m))
  obtain ⟨n, h⟩ := (N.eventually_hasSteps' (j := j) (Q := fun n => (M' n).Twin (depth n) (ζ n)) closed tendsto_one_div_add_one_ultrafilter p
    (fun n X r => by simpa only [SitedFieldEmbedding.map_perm, (c n).symm.tilt] using semi n (perm (g n)⁻¹ X) (back r))
    (fun n => by simpa using (c n).tilt.trans_le (top n)) (fun n => (c n).isSub (sub n)) (fun n => (c n).tilt.trans_le (tight n)) pos
    (N.shadows_of_near (Set.countable_range w) dW tendsto_one_div_add_one_ultrafilter s) (s · |>.keeps) twin low).exists
  have := (c n).symm.hasSteps (Q' := (M n).Twin (depth n) (ζ n)) h fun Y y => ⟨fun z => (c n).symm.rational (y.1 z), fun z =>
    let ⟨X, x, near⟩ := y.2 z; ⟨perm (g n)⁻¹ X, x.map (perm _).toHom fun _ => (c n).symm.ring.2, by simpa using near⟩⟩
  exact bad n (by simpa only [perm_inv_perm] using this)

end FormsAsCovers.Labels
