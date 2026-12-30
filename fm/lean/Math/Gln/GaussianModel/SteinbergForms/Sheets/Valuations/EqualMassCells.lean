import Gln.GaussianModel.RankTwo.Square.Division.Multiplication
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Points.Flatness

noncomputable section

namespace SteinbergForms.Sheets.Valuations
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Rules Maass Filter Topology
variable {L Ω Ω' : Lin} [World L] [Tensor Ω] [Tensor Ω'] {Z : GaussianFoundations.Flow} {S : Set Site} {δ ε : ℝ}

theorem pow_unit {K : Lin} (Q : K.Sub Unit) : Q.pow Unit = Q := by ext; simp

theorem excess_sup_sup_eq_mul_one_sub_rank {X Y K : Ω.Sub Unit} (x : On S X) (y : On S Y) (k : On Sᶜ K) : exc (X ⊔ K) (Y ⊔ K) = exc X Y * (1 - rk K) := by
  simpa only [pow_unit] using excess_sup_pow₂ (On.indep_compl x k) (On.indep_compl y k)

theorem inf_sup_cell {X Y K : Ω.Sub Unit} (x : On S X) (y : On S Y) (k : On Sᶜ K) : X ⊓ Y ⊔ K = (X ⊔ K) ⊓ (Y ⊔ K) := by
  simpa only [pow_unit] using inf_sup_pow (On.indep_compl x k) (On.indep_compl y k)

structure Divides (S : Set Site) (δ : ℝ) (Γ K K' P P' D : Ω.Sub Unit) : Prop where
  on : On Sᶜ P ∧ On Sᶜ P' ∧ On Sᶜ D ∧ On Sᶜ K'
  indep : Indep (Γ ⊓ K) P ∧ Indep (Γ ⊓ K') P'
  ranks : 0 < rk P ∧ rk P' = rk P ∧ rk (P ⊓ K ⊓ D) = 0 ∧ exc ((Γ ⊔ D) ⊓ P') Γ = 0 ∧ exc (P ⊓ K) (P' ⊓ K' ⊔ D) ≤ δ * rk P

namespace Divides
variable {Γ K K' P P' D Y : Ω.Sub Unit} (h : Divides S δ Γ K K' P P' D)
include h

theorem map {F : SubField Ω} (ξ : PartialFieldEmb F Ω') (g : F Γ) (k : F K) (k' : F K') (m : F P ∧ F P' ∧ F D) :
    Divides S δ (ξ Γ) (ξ K) (ξ K') (ξ P) (ξ P') (ξ D) := by
  obtain ⟨p, p', d⟩ := m
  refine ⟨⟨ξ.toPPoint.on p h.on.1, ξ.toPPoint.on p' h.on.2.1, ξ.toPPoint.on d h.on.2.2.1, ξ.toPPoint.on k' h.on.2.2.2⟩, ?_, ?_⟩ <;>
    simp (disch := in_class) only [← ξ.map_inf, ← ξ.map_sup, ξ.rk_eq, ξ.exc_apply_apply]
  exacts [⟨ξ.toPPoint.indep (F.inf g k) p h.indep.1, ξ.toPPoint.indep (F.inf g k') p' h.indep.2⟩, h.ranks]

theorem rk_le (y : On S Y) : rk (Γ ⊓ Y ⊓ K) ≤ rk (Γ ⊓ Y ⊓ K') + δ := by
  obtain ⟨⟨p, p', d, k⟩, ⟨i, i'⟩, pos, r, z, l, e⟩ := h
  rw [excess_eq_zero₂] at l; rw [rk_eq_zero] at z
  have key : (P' ⊓ K' ⊔ D) ⊓ (Y ⊓ Γ) ≤ Γ ⊓ K' ⊓ Y ⊓ P' ⊔ D := calc
    _ ≤ (D ⊔ P' ⊓ K' ⊓ Y) ⊓ (Γ ⊔ D) := by
      rw [← inf_assoc, (On.indep_compl y (Class.inf _ p' k)).symm.sup_inf (On.indep_compl y d).symm]; clear * -; order
    _ ≤ _ := by rw [sup_inf_assoc_of_le _ le_sup_right]; clear * - l; order
  have a := (excess_mono₃ (a := Γ ⊓ K ⊓ Y ⊓ P) (by clear * -; order) key).trans ((excess_inf_right_le ..).trans e)
  have b := (excess_triangle₄ _ _ D).trans (add_le_add a ((excess_sup_le₂ ..).trans (add_le_add_left (excess_le_rk₂ ..) _)))
  rw [excess_self₃, excess_eq_rank_sub_rank_inf₂, show Γ ⊓ K ⊓ Y ⊓ P ⊓ D = ⊥ by clear * - z; order, rk_bot, (i.inf_left (On.indep_compl y p)).rk_inf,
    (i'.inf_left (On.indep_compl y p')).rk_inf, r] at b
  rw [inf_right_comm, inf_right_comm Γ Y]
  exact le_of_mul_le_mul_right (by linarith) pos
end Divides

open RankTwoForms.Multiply in
theorem exists_divides {C : Rules.Square L Z} [C.Wide] (G : Rules.Factor C) (c : S.Countable) (s : Disjoint S G.sites) {X : L.Sub Unit} (o : On S X)
    {a b : Z → ℝ} (p : IsProfile a) (q : IsProfile b) (e : mass b = mass a) (w : mass a < G.width) (z : 0 < δ) :
    ∃ P P' D, (C.Alg P ∧ C.Alg P' ∧ C.Alg D) ∧ Divides S δ (G.Γ X) (G.K a) (G.K b) P P' D := by
  obtain ⟨η, y, small⟩ := exists_pos_mul_lt (mul_pos z G.width_pos) 3
  obtain ⟨F, l, d⟩ := C.exists_factor (c.union G.countable) (mass a + η)
  obtain ⟨s', d⟩ := Set.disjoint_union_left.1 d
  have n := mul_pos F.width_pos G.width_pos
  obtain ⟨α, t, m, gap, mul⟩ := ((C.eventually_diagonal y).and <| (C.eventually_mass_le y).and <| (C.eventually_mass_le (sub_pos.2 w)).and <|
    multiply d.symm l le_rfl q p p q (add_comm ..) (by linarith) (by linarith) η y).exists
  have pos := t.mass_pos
  have k : mass a + mass α ≤ mass a + η := by linarith
  have r := F.rk_K_T q (k.trans l); have r' := F.rk_K_T p (k.trans l)
  simp only [e, add_sub_cancel_left, max_eq_left pos.le] at r r'
  have o' : On F.sitesᶜ X := On.compl o s'.symm
  refine ⟨F.K b ⊓ F.T (mass a + mass α), F.K a ⊓ F.T (mass a + mass α), G.Γ (F.K α), by clear * -; and_intros <;> member,
    by clear * - s s'; and_intros <;> member, by clear * - d o'; exact ⟨F.indep', F.indep'⟩, pos_of_mul_pos_right (r.symm ▸ pos) F.width_pos.le,
    mul_left_cancel₀ F.width_pos.ne' (r'.trans r.symm), ?_, excess_eq_zero₂.2 ?_, ?_⟩
  · simpa only [box, G.T_width, inf_top_eq] using
      (mul_eq_zero_iff_left n.ne').1 ((rk_box_inf d.symm (k.trans l) le_rfl q p t.fin.1).trans (C.V_of_le_mass t.fin.1 (by linarith) _))
  · have c : C.Const ((G.Γ X ⊔ G.Γ (F.K α)) ⊓ F.T (mass a + mass α)) := by clear * -; member
    obtain ⟨y, f, dom, e, dom', e'⟩ := (F.val_K.and <| (C.eventually_dom (C.const_alg c)).and <| (C.val_const c).and <|
      (C.eventually_dom (C.const_alg (G.const_Γ X))).and (C.val_const (G.const_Γ X))).exists
    rw [inf_left_comm, ← (C.val y).le_iff (Class.inf _ (f _ p).1 dom) dom', PHom.map_inf _ (f _ p).1 dom, e, e', (f _ p).2, inf_left_comm]
    have := F.rk_van_K (C.graph y a) t.fin.profile (k.trans l)
    rw [C.degree_graph y p, add_sub_cancel_left, sub_self, max_self, mul_eq_zero_iff_left F.width_pos.ne', rk_eq_zero, inf_right_comm] at this
    have u := inf_sup_cell (Class.inf _ (F.on_van (C.graph y a)) (F.on_T (mass a + mass α))) (F.on_K α) o'
    rw [this, bot_sup_eq] at u
    have v := G.Γ_mono ((inf_le_inf_right _ le_sup_left).trans u.ge)
    rw [G.Γ_inf, G.Γ_eq (_ ⊓ _) (by clear * -; member) (by clear * - d; member), inf_comm] at v
    exact (inf_le_inf_right _ (sup_le (G.Γ_mono le_sup_right) (G.Γ_mono le_sup_left))).trans v
  have := excess_trans₂ mul (excess_box_box_le d.symm l le_rfl p q p q t (k.trans l) (inf_le_inf_right _ (inf_le_inf_left _ (F.T_mono k)))
    (by and_intros <;> linarith)) le_rfl
  simp only [box, G.T_width, inf_top_eq] at this
  refine (excess_mono₃ (inf_le_inf_right _ (inf_le_inf_left _ (F.T_mono k))) le_rfl).trans (le_of_mul_le_mul_left (this.trans ?_) n)
  linear_combination mul_lt_mul_of_pos_right small pos + mul_pos pos pos - δ * G.width * r

theorem inf_cells {C : Rules.Square L Z} (G : Rules.Factor C) {α : Z → ℝ} (t : Thin 1 1 α) (n : ℕ) : ∃ ψ, IsProfile ψ ∧ mass ψ = n * mass α ∧
    (∀ σ, ψ σ ≠ 0 → Z.pos σ ≤ 3 * n - 2) ∧ ((Finset.range n).inf fun i => G.K (Z.shift (Z.real (3 * i)) α)) = G.K ψ := by
  induction n with
  | zero => exact ⟨0, .zero, by simp⟩
  | succ n h =>
    obtain ⟨ψ, p, m, s, e⟩ := h
    have q := t.1.shift (Z.real (3 * n))
    have b σ (h : Z.shift (Z.real (3 * n)) α σ ≠ 0) := abs_le.1 ((Z.abs_pos_sub_le ..).trans ((t.shift _).near h))
    simp only [one_mul, Z.pos_real] at b
    refine ⟨_, q.add p, by rw [mass_add q p, m]; simp; ring, fun σ => ?_, ?_⟩
    · have := b σ; have := s σ; simp only [Pi.add_apply]; grind
    rw [Finset.range_add_one, Finset.inf_insert, e, ← G.K_sup q p]
    congr 1; ext σ
    have := b σ; have := s σ; have : 0 ≤ ψ σ := p.1 σ; have : 0 ≤ Z.shift _ α σ := q.1 σ
    simp only [Pi.add_apply, Pi.sup_apply]; grind

variable {Θ : GaussianFoundations.Integers.Theta L} (N : GaussianFoundations.Integers.Cover Θ Z)

structure Cell (S : Set Site) (X : L.Sub Unit) (ε : ℝ) where
  n : ℕ
  (Γ K : L.Sub Unit)
  z : ℕ → Z
  neutral : Neutral Γ
  mem : N.field K
  off : On Sᶜ K
  card : n * (1 - rk K) = 1
  small : 1 - rk K ≤ ε
  inf_eq : ((Finset.range n).inf fun i => N.act (z i) K) = ⊥
  large : rk X ≤ rk Γ + ε
  values : exc Γ (X ⊔ K) ≤ ε * (1 - rk K)
  divides (i) : ∃ P P' D, (N.field P ∧ N.field P' ∧ N.field D) ∧ Divides S (ε * (1 - rk K)) Γ K (N.act (z i) K) P P' D

theorem nonempty_cell [HasCopies L] {X : L.Sub Unit} (x : N.field X) (s : S.Countable) (o : On S X) (e : 0 < ε) : Nonempty (Cell N S X ε) := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  obtain ⟨B, b, near⟩ := Metric.mem_closure_iff.1 (R.alg x) _ (half_pos e)
  obtain ⟨T, t, k⟩ := exists_on B
  obtain ⟨G, wide, d⟩ := R.curve.square.exists_factor (s.union t) (ht B / (ε / 2))
  have w := G.width_pos
  have off : On G.sitesᶜ B := On.compl (On.inr k) d.symm
  obtain ⟨δ, z, values⟩ := G.values (R.curve.alg_of_expr b) off _ (div_pos (half_pos e) w)
  obtain ⟨β, thin, pos⟩ := Rules.exists_thin (Z := Z) (lt_min z one_pos)
  obtain ⟨n, many⟩ := exists_nat_gt (max (G.width / mass β) (max 1 (1 / ε)))
  simp only [max_lt_iff, div_lt_iff₀ pos, div_lt_iff₀ e] at many
  have n0 := one_pos.trans many.2.1
  obtain ⟨α, thin, card⟩ : ∃ α : Z → ℝ, Thin (min δ 1) 1 α ∧ n * mass α = G.width :=
    ⟨(G.width / (n * mass β)) • β, thin.of_le (thin.1.smul (by positivity)) fun σ =>
      mul_le_of_le_one_left (thin.1.1 σ) (div_le_one_of_le₀ many.1.le (by positivity)), by rw [Rules.mass_smul]; field_simp⟩
  have p : 0 < mass α := pos_of_mul_pos_right (card ▸ w) n0.le
  have lt : mass α < G.width := by nlinarith [many.2.1]
  have r : mass α = G.width * (1 - rk (G.K α)) := by have := G.rk_K thin.1; rw [max_eq_left (by linarith)] at this; linarith
  have one : n * (1 - rk (G.K α)) = 1 := mul_left_cancel₀ w.ne' (by linear_combination card - n * r)
  have m : 0 < 1 - rk (G.K α) := pos_of_mul_pos_right (r ▸ p) w.le
  choose P P' D alg div using fun i : ℕ =>
    exists_divides G (s.union t) d (On.inr k) thin.1 (thin.1.shift (Z.real (3 * i))) (by simp) lt (mul_pos e m)
  have large : rk (R.ext X) ≤ rk (G.Γ B) + ε := by
    have := (le_h0_bot (R.curve.isBundle_of_expr b) le_rfl G.width).trans (G.rk_Γ B ⟨R.curve.reg_of_alg (R.curve.alg_of_expr b), off⟩).ge
    have : rk B ≤ rk (G.Γ B) + ε / 2 := le_of_mul_le_mul_left (by linarith [(div_le_iff₀ (half_pos e)).1 wide]) w
    linarith [(abs_le.1 (abs_rk_sub_le (R.ext X) B)).2]
  replace values : exc (G.Γ B) (R.ext X ⊔ G.K α) ≤ ε * (1 - rk (G.K α)) := by
    have := values α (thin.mono (min_le_left ..))
    rw [r, ← mul_assoc, div_mul_cancel₀ _ w.ne', sup_comm] at this
    grw [excess_triangle₄ _ (B ⊔ G.K α), this, excess_sup_sup_eq_mul_one_sub_rank (On.inr k) (On.inl (R.ext.toFieldEmbedding.on o) : On _ (R.ext X)) (On.compl (G.on_K α) d), excess_le_dist₂, dist_comm, near]
    linarith
  have := R.ext.neBot_copies R.keeps R.swaps
  have mem {Y : L'.Sub Unit} (a : R.curve.Alg Y) := (R.ext.eventually_dom Y).and (R.ext.above_iff.1 (R.alg_le_above a))
  obtain ⟨c, g, x, fix, ⟨k, mem⟩, h⟩ := ((R.ext.eventually_dom (G.Γ B)).and <| (R.ext.eventually_dom (R.ext X)).and <| (R.ext.eventually_fix X).and <|
    (mem (G.alg_K α)).and <| eventually_countable_forall.2 fun i : ℕ => (R.eventually_tr (G.alg_K α) (Z.real (3 * i))).and <|
      (R.ext.eventually_dom (G.K (Z.shift (Z.real (3 * i)) α))).and <| (mem (alg i).1).and <| (mem (alg i).2.1).and (mem (alg i).2.2)).exists
  choose tr k' p p' q using h
  replace tr (i : ℕ) : N.act (Z.real (3 * i)) (c (G.K α)) = c (G.K (Z.shift (Z.real (3 * i)) α)) := (tr i).symm.trans (congrArg (c ·) (G.tr_K thin.1 _))
  have r : rk (c (G.K α)) = rk (G.K α) := c.emb.rk_eq k
  refine ⟨n, _, c (G.K α), fun i => Z.real (3 * i), c.neutral g (G.neutral_Γ B), mem,
    (Absolute.copyEmb c).toPPoint.on k (On.compl (G.on_K α) (d.mono_left Set.subset_union_left)), r ▸ one, by nlinarith [many.2.2], ?_,
    by rwa [← c.emb.rk_eq x, ← c.emb.rk_eq g, fix] at large, by rwa [← c.emb.exc_apply_apply g (Class.sup _ x k), c.emb.map_sup x k, fix, ← r] at values, fun i =>
    ⟨_, _, _, ⟨(p i).2, (p' i).2, (q i).2⟩, ?_⟩⟩
  · obtain ⟨ψ, p, m, -, e⟩ := inf_cells G (thin.mono (min_le_right ..)) n
    have := G.K_inf_T_eq_bot p le_rfl (m.trans card).ge
    rw [G.T_width, inf_top_eq] at this
    simp only [tr]
    rw [← c.emb.map_finsetInf fun i _ => k' i, e, this, c.emb.map_bot]
  · obtain ⟨o, h⟩ := (div i).map (Absolute.copyEmb c) g k (k' i) ⟨(p i).1, (p' i).1, (q i).1⟩
    rw [tr, r]
    exact ⟨⟨On.mono o.1 (by simp), On.mono o.2.1 (by simp), On.mono o.2.2.1 (by simp), On.mono o.2.2.2 (by simp)⟩, h, ‹_›⟩

end SteinbergForms.Sheets.Valuations
