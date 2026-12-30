import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Main
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.PointExponent
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ExchangeableValuedFamilies
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Product

namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField.Hall

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {T R : Set Site} {V : K.Sub Unit} {r ε θ : ℝ}

theorem IsPencil.hallLen_le_of_le_sup {S} {X X' J Z : K.Mod ι} (p : IsPencil T S X J) (q : IsPencil T S X' J) (l : X ≤ X' ⊔ Z) (k : S • Z ≤ J)
    (z : Lies Tᶜ Z := by sites) (lo : 0 ≤ r := by positivity) : hallLen T S r X J ≤ hallLen T S r X' J := q.le_hallLen fun Y i v y => by
  have s := p.on_sites; have x := p.off; have w := (q.of_le i).within
  have e : S • (X ⊓ (Y ⊔ Z)) ≤ S • Y ⊔ S • Z := (smul_le_right inf_le_right).trans_eq (smul_sup_eq (I := S) (Y := Y) (Y' := Z))
  grw [p.hallLen_le r (inf_le_left (b := Y ⊔ Z)), len_inf, len_mono_left e J, len_sup_of_le k, len_mono_left l _, len_sup_right ..]

theorem exists_hall_quot {A : K.Sub (Unit ⊕ Unit)} (p : IsPacking A) (oV : On T V) (cT : T.Countable) (cR : R.Countable) (lo : 0 ≤ r) (hi : r ≤ rk V) (e : 0 < ε) :
    ∃ (G : K.Sub Unit) (Q : Set Site), Q.Countable ∧ Disjoint (T ∪ R) Q ∧ On (T ∪ Q) G ∧ G ≤ V ∧ rk G = r ∧ ∀ (X J : K.Mod Unit) (D θ),
      Lies (T ∪ Q)ᶜ X → Lies (T ∪ Q)ᶜ (unpack (sub A) J) → On (T ∪ Q)ᶜ D → Indep D A → sub D ≤ J → 0 ≤ θ → twist θ X ≤ J →
        hallLen T (lat V) r X J ≤ len (lat G • X) J + ε * θ * exc ⊤ D := by
  obtain ⟨G, Q, cQ, dQ, oG, l, rfl, h⟩ := exists_generalFor (α := Unit) (ι := fun _ => Unit) (μ := fun _ => Unit) (S := lat V)
    (fun _ => A.comap (.prod 1 (.pull (·, ())))) cT cR (r := r) (by simpa) e
  refine ⟨G, Q, cQ, dQ, oG, by simpa using l, rfl, fun X J D θ x j d i dJ t kills => ?_⟩
  obtain ⟨U, W, -, cW, dW, oD, oA⟩ := i.exists_countable
  obtain ⟨C, -, oC, c⟩ := rich_top.exists_isCompl_off (X := D) auxiliaryOperator_top ((cT.union cQ).union cW) (by sites)
  have eq : (X ⊔ sub D) ⊓ sub C ⊔ sub D = X ⊔ sub D := by rw [inf_sup_assoc_of_le _ le_sup_right, ← Hom.map_sup, c.symm.sup_eq_top]; simp
  have k : twist θ ((X ⊔ sub D) ⊓ sub C) ≤ J := by grw [inf_le_left]; simp [kills, dJ]
  have pen {Y} (y : Lies Tᶜ Y) (k : twist θ Y ≤ J) : twist θ (lat V • Y) ≤ J := ((twist θ).mono (smul_le_self (lat_le_ball _))).trans k
  have z (N : K.Sub Unit) : lat N • sub D ≤ J := by grw [smul_le_span, span_sub, dJ]
  have q := (p.hom sub).packs
  have im : pack (sub A) (unpack (sub A) J ⊓ sub C) = J ⊓ sub C := by
    rw [q.pack_inf, q.pack_unpack, ← Hom.map_pack, ← pow_unit C, p.packs.pack_pow (by sites)]
  have lC : (X ⊔ sub D) ⊓ sub C ≤ sub C := inf_le_right
  have oY : Lies (T ∪ Q)ᶜ ((X ⊔ sub D) ⊓ sub C) := by sites
  generalize (X ⊔ sub D) ⊓ sub C = Y at *
  have k' : twist θ (lat V • Y) ≤ J ⊓ sub C := le_inf (pen (by sites) k) (twist_le_sub.2 ((smul_le_self (lat_le_ball _)).trans lC))
  replace h := h () Y (unpack (sub A) J ⊓ sub C) ((J ⊓ sub C).left Unit) θ C oY (by sites)
    (by rw [← im]; ext; simp [mem_pack, Lin.Sub.Rel, Unique.forall_iff]) t (by simpa only [product_eq_left, Lax.map_left] using left_mono k') (by sites) (by sites)
    (by simpa) (by simp)
  have lG : lat G • Y ≤ Y := smul_le_self (lat_le_ball _)
  have w : lat G • (X ⊔ sub D) ≲ J := (smul_le_self (lat_le_ball _)).trans_within (Within.sup ⟨θ, kills⟩ dJ.within)
  rw [lat_inf_sub, inf_eq_right.2 (l.trans_eq (span_lat V)), len_product_unit (lG.trans_within (Within.inf ⟨θ, k⟩ lC.within)), len_inf_of_le (lG.trans lC), ← hallLen] at h
  have pY : IsPencil T (lat V) Y J := { countable := cT, within := ⟨θ, pen (by sites) k⟩ }
  grw [IsPencil.hallLen_le_of_le_sup { countable := cT, within := ⟨θ, pen (by sites) kills⟩ } pY (le_sup_left.trans eq.ge) (z V),
    pY.hallLen_le_add_kernel _ ⟨θ, k'⟩, len_of_le (inf_le_right.trans inf_le_left), h, len_mono_left (smul_le_right (I := lat G) (le_sup_left.trans eq.le)) J w,
    smul_sup_eq, len_sup_of_le (z G), excess_of_ge₂ le_top, rk_top, ← rk_add_of_isCompl c]
  simp

theorem Hall.len_values_le {α : Type} (s : Finset α) {D B B' : α → K.Sub Unit} {X : K.Mod Unit} (x : X ≤ ball 0) (t : 0 ≤ θ) (d : ∀ a, On Tᶜ (D a))
    (b : ∀ a, On T (B a)) (b' : ∀ a, On T (B' a)) {μ : ℝ} (m : ∀ a, exc ⊤ (D a) ≤ μ) :
    len (X ⊓ s.inf fun a => ball θ ⊔ sub (D a ⊔ B a)) (s.inf fun a => ball θ ⊔ sub (D a ⊔ B' a)) ≤ θ * μ * ∑ a ∈ s, dist (B a) (B' a) := by
  rw [Finset.mul_sum]
  refine (len_finsetInf_le _ _ _ fun _ _ => by within).trans (Finset.sum_le_sum fun a h => ?_)
  have l : X ⊓ (s.inf fun a => ball θ ⊔ sub (D a ⊔ B a)) ≤ lat (D a ⊔ B a) ⊔ ball θ := by
    grw [x, Finset.inf_le h, inf_comm, sup_inf_assoc_of_le _ (ball_le_ball t), sup_comm, lat]
  have e : exc (D a ⊔ B a) (D a ⊔ B' a) = exc ⊤ (D a) * exc (B a) (B' a) := by
    rw [← excess_inf_sup_pow (Class.top _) (d a) (by sites) (by sites), pow_unit, pow_unit, top_inf_eq, exc, exc]; congr 2; order
  have := (exc_nonneg ..).trans (m a)
  grw [len_mono_left l _, len_sup_of_le le_sup_left, len_le_of_sub_le t (le_sup_of_le_left (by simp [twist_lat])) le_sup_right, span_lat, e, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (m a) (excess_le_dist₂ ..) (exc_nonneg ..) this) t

theorem exists_hall_mean (w : Weight P) (B : P → K.Sub Unit) [w.IsMeanExchangeable B] (oV : On T V) (oB : ∀ z, On T (B z)) (cT : T.Countable) (cR : R.Countable) (lo : 0 ≤ r)
    (hi : r ≤ rk V) (e : 0 < ε) : ∃ (G : K.Sub Unit) (Q : Set Site) (β : P → ℝ), Q.Countable ∧ Disjoint (T ∪ R) Q ∧ On (T ∪ Q) G ∧ G ≤ V ∧ rk G = r ∧ Bdd β ∧
      w β ≤ ε ∧ ∀ {α : Type} (s : Finset α) (z : α → P) (D : α → K.Sub Unit) (X : K.Mod Unit) (θ μ : ℝ), 0 ≤ θ → X ≤ ball 0 → Lies (T ∪ Q)ᶜ X →
        (∀ a, On (T ∪ Q)ᶜ (D a)) → (∀ a, exc ⊤ (D a) ≤ μ) → let J := s.inf fun a => ball θ ⊔ sub (D a ⊔ B (z a))
          hallLen T (lat V) r X J ≤ len (lat G • X) J + θ * μ * ∑ a ∈ s, β (z a) := by
  obtain ⟨σ, d, fix⟩ := Maass.Hall.exists_exchange cT cR
  have c₁ := cT.preimage σ.injective
  obtain ⟨l, _, const, lim⟩ := exists_const_exchanges K (cT.union c₁) fix
  obtain ⟨A, ⟨k, p, off⟩, near⟩ := ((const (R \ T) (cR.mono Set.sdiff_subset) (by sites)).and
    ((lim w fun z => perm σ⁻¹ (B z)).eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))).exists
  obtain ⟨U, u, cU, oA⟩ := On.exists_countable off
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt (half_pos e) w.mass
  obtain ⟨G, Q, cQ, dQ, oG, lG, rG, h⟩ := exists_hall_quot p oV cT (cR.union (c₁.union cU)) lo hi pos
  clear const lim fix
  have o₀ z : On (σ ⁻¹' T) (perm σ⁻¹ (B z)) := on_perm.1 (by simpa using oB z)
  simp only [perm_perm_inv, show ∀ X : K.Sub Unit, turn A X = pack A X from fun _ => by ext; simp [mem_turn, mem_pack, Unique.forall_iff]] at near
  obtain ⟨B₀, o₀, near⟩ : ∃ B₀ : P → K.Sub Unit, (∀ z, On (σ ⁻¹' T) (B₀ z)) ∧ (w fun z => dist (pack A (B₀ z)) (B z)) < ε / 4 := ⟨_, o₀, near⟩
  generalize σ ⁻¹' T = T' at *
  refine ⟨G, T' ∪ U \ T ∪ Q, fun z => 2 * dist (pack A (B₀ z)) (B z) + δ, (c₁.union (cU.mono Set.sdiff_subset)).union cQ, by sites, by sites, lG, rG, by fun_prop,
    by simp only [w.map_add, w.const_mul, w.const]; linarith, fun {α} s z D X θ μ t x oX oD m => ?_⟩
  intro J
  have o₁ a : On (T ∪ T' ∪ U) (pack A (B₀ (z a))) := Class.pack _ (by sites) (by sites)
  have o₂ a : On (T ∪ T' ∪ U) (B (z a)) := by sites
  have o₃ a : On (T ∪ T' ∪ U)ᶜ (D a) := by sites
  have q := (p.hom sub).packs
  have inv Y : unpack (sub A) (pack (sub A) Y) = Y := by
    simp [q.unpack_pack, ← Hom.map_packBase, show packBase A = ⊤ from rk_eq_card.1 (by simp [p.rk_base])]
  have same {Y} (a : Apart Y (sub A)) : unpack (sub A) Y = Y := .trans (congrArg _ (q.pack_eq fun x y m =>
    ((mem_iff_of_packing p (unimodular_const k) (x := fun _ => x) (y := y) fun _ => m).trans (forall_const _)).symm).symm) (inv Y)
  have below (C : α → K.Sub Unit) {Y} (y : Y ≤ ball 0) : twist θ Y ≤ s.inf fun a => ball θ ⊔ sub (C a) :=
    Finset.le_inf fun _ _ => le_sup_of_le_left (by simpa using (twist θ).mono y)
  replace h := h X (s.inf fun a => ball θ ⊔ sub (D a ⊔ pack A (B₀ (z a)))) (s.inf D) θ (by sites) (by
      refine Finset.inf_induction (p := fun Y => Lies _ (unpack (sub A) Y)) (by rw [same (by sites)]; sites)
        (fun _ a _ b => q.unpack_inf .. ▸ Class.inf _ a b) fun a _ => ?_
      rw [Hom.map_sup, q.unpack_sup, q.unpack_sup, Hom.map_pack, inv, same (by sites), same (by sites)]; sites)
    (by sites) (by sites) (Finset.le_inf fun _ h => le_sup_of_le_right (sub.mono (le_sup_of_le_left (Finset.inf_le h)))) t (below _ x)
  have corank : exc ⊤ (s.inf D) ≤ ∑ _a ∈ s, μ := by
    clear * - m
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => grw [Finset.inf_cons, Finset.sum_cons, excess_inf_le₂, ih, m]
  have xV : lat V • X ≤ ball 0 := (smul_le_self (lat_le_ball _)).trans x
  have xG : lat G • X ≤ ball 0 := (smul_le_self (lat_le_ball _)).trans x
  have a := IsPencil.hallLen_le_add_kernel (J := J) { countable := cT, within := ⟨θ, below _ xV⟩ } r ⟨θ, below (fun a => D a ⊔ pack A (B₀ (z a))) xV⟩
  have v : lat G • X ≲ J ⊓ _ := .inf ⟨θ, below _ xG⟩ ⟨θ, below (fun a => D a ⊔ pack A (B₀ (z a))) xG⟩
  have b := len_values_le s xG t o₃ o₂ o₁ m
  simp only [dist_comm (B _), Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at b corank ⊢
  dsimp only [J] at a v ⊢
  linear_combination a + h + b + len_values_le s xV t o₃ o₁ o₂ m + len_mono_right _ inf_le_right v + len_inf_eq _ _ _ v + δ * θ * corank

end RankTwoForms.ValuedField
