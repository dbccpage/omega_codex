import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.Defs
import Gln.GaussianModel.SteinbergRankThree.Line.Legs.CoverReduction
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.Reduction

noncomputable section
namespace SteinbergRankThree.Line.Frozen
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology Rules Set Maass Maass.Legs Maass.Legs.Frozen

variable {L L' k : Lin} [World L] [HasCopies L] [World L'] [Tensor k] [Complete k] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z} {R : Set Site}
  {ι F : Type} {ε : ℝ} [Field F] [NumberField F] [Sheaves L] [Places L] {A : SteinbergRankThree.Artin Z F} {𝒱 : Ultrafilter ℕ} {ψ : PartialFieldEmb N.field L'}
  {hat : Point (FieldUltrapower 𝒱 L') k} {emb : PartialFieldEmb N.field k} {π : ℕ → Cl F} {w : ℕ → Z} {V : ι → Cl F → L.Sub Unit} {ξ : CoverPoint N k}

theorem exists_form (two : TwoLegs N A.rel 𝒱 π V) (count : R.Countable) (oV : ∀ i c, On R (V i c)) (e : 0 < ε) (i) :
    ∃ (κ : Type) (_ : Finite κ) (S X : L.Sub κ) (f : Mat κ Unit), N.field S ∧ N.field X ∧ Bdl X ∧
      ∀ c, ∀ᶠ m in 𝒱, ∀ z, (z, c * π m) ∈ A.rel → dist ((S ⊓ N.act z X).map f) (V i (c * π m)) ≤ 3 * ε := by
  obtain ⟨C, pos, big⟩ := ((eventually_ge_atTop 0).and (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const e)).exists
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt e (C + 1)
  obtain ⟨S, K, s, m, ne, oK, h⟩ := two {i} R count η p
  have j : 0 < 1 - rk K := by simpa using rk_strictMono ne.lt_top
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, C ≤ n * (1 - rk K) ∧ n * (1 - rk K) ≤ C + 1 := ⟨⌈C / (1 - rk K)⌉₊, (div_le_iff₀ j).1 (Nat.le_ceil _), by
    linarith [(lt_div_iff₀ j).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (div_nonneg pos j.le))), rk_nonneg K]⟩
  have tiny : rk K ^ n ≤ ε := by
    grw [← big, lo, ← mul_neg, Real.exp_nat_mul]; gcongr; exacts [rk_nonneg _, by simpa using Real.one_sub_le_exp_neg (1 - rk K)]
  obtain ⟨T, sub, t, oT⟩ := On.exists_countable oK
  obtain ⟨g, cp, -⟩ := exists_copies ℕ count t t (subset_compl_iff_disjoint_left.1 sub)
  obtain ⟨κ, _, Y, X, f, y, x, eq⟩ : forms N.field.toClass (shifted N) fun z => (Finset.range n).inf fun a => perm (g a) (S i ⊔ N.act z K) := by
    simp only [Hom.map_sup, ← PartialFieldEmb.map_perm _ _ m]
    exact Families.finsetInf _ fun a _ => Families.sup _ (forms_const (N.field.perm_mem _ (s i))) (forms_moved (N.field.perm_mem _ m))
  obtain ⟨B, b, d, _, bdl⟩ := Twist.exists_finiteHeight N x e
  refine ⟨κ, _, Y, B, f, y, b, N.act.one_apply b ▸ (bdl 1).1, fun c => (h c).mono fun k h z r => ?_⟩
  specialize h z r i (by simp); specialize oV i (c * π k)
  generalize V i (c * π k) = W at *
  have o := N.act.on z m oT
  have off a : On Rᶜ (perm (g a) (N.act z K)) := On.mono (On.image o _) (cp.shared a).subset_compl_left
  have all n : rk ((Finset.range n).inf fun a => perm (g a) (N.act z K)) = rk K ^ n ∧ dist ((Finset.range n).inf fun a => perm (g a) (S i ⊔ N.act z K))
      (((Finset.range n).inf fun a => perm (g a) (N.act z K)) ⊔ W) ≤ n * (η * (1 - rk K)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.range_add_one, Finset.inf_insert]
      rw [(Indep.of_apart ((Apart _).finsetInf fun a l => cp.indep o o (Finset.mem_range.1 l).ne)).symm.rk_inf, ih.1,
        inf_sup_indep (On.indep_compl oV (off n)).symm (On.indep_compl oV (Class.finsetInf _ fun a _ => off a)).symm]
      rw [← (perm (g n)).dist_eq, sup_comm W, Hom.map_sup _ _ W, On.fixed oV (cp.fix n)] at h
      exact ⟨by simp [m, pow_succ'], by grw [dist_inf_inf, h, ih.2]; push_cast; linarith⟩
  have one : dist ((Y ⊓ N.act z X).map f) ((Y ⊓ N.act z B).map f) ≤ ε := by grw [dist_map_le, dist_inf_inf, (N.act z).dist_eq x b, d]; simp
  grw [dist_triangle_left, one, ← show _ = (Y ⊓ N.act z X).map f from eq z, dist_triangle, (all n).2, dist_comm, dist_of_le le_sup_right, rk_sup_le, (all n).1]
  nlinarith

theorem two_legs (two : TwoLegs N A.rel 𝒱 π V) (rel : ∀ m, (w m, π m) ∈ A.rel) (high : Tendsto w 𝒱 (far Z))
    (const : ∀ ⦃α : Type⦄ [Finite α] ⦃X : L.Sub α⦄, Neutral X → ξ X = emb X) (low : ∀ ⦃X : L.Sub Unit⦄, N.field X → (lower ψ hat fun _ => X) = emb X)
    (leg : ∀ X : L.Sub Unit, ξ X = lower ψ hat fun m => N.act (w m) X) (count : R.Countable) (oV : ∀ i c, On R (V i c)) (mV : ∀ i c, N.field (V i c))
    (I : Finset ι) (e : 0 < ε) : ∃ K, N.field K ∧ rk K < 1 ∧ On Rᶜ K ∧
      (∀ g t, (g, t) ∈ A.rel → Z.pos g = 0 → (∀ i c, V i (c * t) = V i c) → N.act g K = K) ∧ ∀ i ∈ I, ∃ S, N.field S ∧
      ∀ a b c, (∀ m, (b * w m * a⁻¹, c * π m) ∈ A.rel) →
        dist (emb (N.act a S) ⊔ ξ (N.act b K)) (lower ψ hat (fun m => N.act a (V i (c * π m))) ⊔ ξ (N.act b K)) ≤ ε * (1 - rk K) := by
  obtain ⟨η, p, rfl⟩ : ∃ η > 0, ε = 75 * η := ⟨ε / 75, by positivity, by ring⟩
  choose κ _ S X f s x b h using fun i : I => exists_form two count oV p i
  obtain ⟨T, t, oS⟩ := exists_on_family S; obtain ⟨U, u, oX⟩ := exists_on_family X
  let D : Subgroup (Cl F) := ⟨⟨⟨{t | ∀ i c, V i (c * t) = V i c}, fun a b i c => by rw [← mul_assoc, b, a]⟩, by simp⟩, fun a i c => by rw [← a]; simp⟩
  obtain ⟨K, m, lt, oK, fixed, H⟩ := exists_restriction k f s x b (count.union (t.union u)) (fun i => On.inr (On.inl (oS i))) (fun i => On.inr (On.inr (oX i)))
    (ε := 3 * η + 3 * η) (by positivity) (M := Z.ker ⊓ (A.rel ⊓ D.comap (.snd ..)).map (.fst ..)) inf_le_left <| by
      rintro i _ ⟨-, ⟨g, t⟩, ⟨r, d : ∀ i c, V i (c * t) = V i c⟩, rfl⟩
      refine high.frequently <| Eventually.frequently <| ((h i t).and (h i 1)).mono fun n h =>
        (excess_le_dist₂ ..).trans ((dist_triangle_right ..).trans (add_le_add (h.1 _ (A.rel.mul_mem r (rel n))) ?_))
      simpa [mul_comm t, d] using h.2 _ (by simpa using rel n)
  have off : On Rᶜ K := On.mono oK (by simp)
  refine ⟨K, m, lt, off, fun g t r z d => fixed g ⟨Z.mem_ker.2 z, (g, t), ⟨r, d⟩, rfl⟩, fun i mem => ?_⟩
  obtain ⟨S', r, s', spans, near⟩ := H ⟨i, mem⟩
  refine ⟨S', s', fun a b c rel => ?_⟩
  have far : Tendsto (fun n => b * w n * a⁻¹) 𝒱 (far Z) := by
    simpa only [tendsto_far, Z.pos_mul] using tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ (tendsto_far.1 high))
  have all : ∀ᶠ n in 𝒱, rk (N.act a (V i (c * π n))) ≤ r + 9 * η ∧
      exc (N.act a S') (N.act a (V i (c * π n)) ⊔ N.act (w n) (N.act b K)) ≤ 27 * η * (1 - rk K) := by
    filter_upwards [far.eventually near, h ⟨i, mem⟩ c] with n near h
    specialize h _ (rel n); specialize mV i (c * π n); specialize oV i (c * π n)
    rw [show N.act (w n) (N.act b K) = N.act a (N.act (b * w n * a⁻¹) K) by simp [m]]
    generalize b * w n * a⁻¹ = z at *
    have o := N.act.on z m oK; have k := N.act.mem z m
    have := dist_sup_pow (On.indep_compl (On.inr (Class.map _ (f := f ⟨i, mem⟩) (Class.inf _ (On.inl (oS _)) (On.inr (N.act.on z (x _) (oX _)))))) o)
      (On.indep_compl (On.inl oV) o)
    rw [pow_unit, (N.act z).rk_eq m] at this
    rw [(N.act a).rk_eq mV, ← (N.act a).map_sup mV k, (N.act a).exc_apply_apply s' (N.field.sup mV k)]
    exact ⟨by linarith [near.1, abs_le.1 ((abs_rk_sub_le ..).trans h)],
      (excess_triangle₄ ..).trans ((add_le_add near.2 ((excess_le_dist₂ ..).trans_eq this)).trans (by nlinarith))⟩
  have o₁ n := N.act.on a (mV i (c * π n)) (oV ..); have k := N.act.mem b m; have o₂ := N.act.on b m off
  have m₁ n := N.act.mem a (mV i (c * π n)); have m₂ n := N.act.mem (w n) k
  have one := rk_lower_le (ψ := ψ) (hat := hat) m₁ (all.mono fun _ => And.left)
  have two := excess_lower_le_of_eventually (ψ := ψ) (hat := hat) (fun _ => N.act.mem a s') (fun n => N.field.sup (m₁ n) (m₂ n)) (all.mono fun _ => And.right)
  rw [lower_sup m₁ m₂ o₁ fun _ => N.act.on _ k o₂, ← leg, low (N.act.mem a s')] at two
  have three : _ ≤ exc (emb (N.act a S')) (ξ (N.act b K)) := spans (emb.comp (N.act a) fun _ _ _ => N.act.mem a) (moved ξ b)
    fun _ _ _ n => show emb (N.act a _) = ξ (N.act b _) by simp [N.act.const _ n, const n]
  rw [exc] at three
  grw [dist_eq_two_mul_excess, excess_sup_le₂, two, excess_eq_zero₂.2 le_sup_right, (On.indep_compl (on_lower m₁ o₁) (ξ.on k o₂)).rk_sup]
  rw [ξ.rk_eq k, (N.act b).rk_eq m] at three ⊢
  nlinarith

end SteinbergRankThree.Line.Frozen
