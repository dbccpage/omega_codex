import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.RuzsaCovering

noncomputable section

namespace FormsAsCovers.Blur.Dense
open GaussianFoundations.Laurent QuaternionForms Filter Topology Grand.Variety MulOpposite
open Set hiding mul_union
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {K F I : Type} [OpField K] [OpField F] [Consts K F] {S S' : Set Site} {Λ Λ' V γ D : ℝ}

namespace Equation
variable (e : Equation K F)

structure LiesOnSites (S : Set Site) : Prop where
  a : Lies S e.a
  a' : Lies S e.a'
  b : Lies S e.b
  c : Lies S e.c

theorem excess_le (on : e.LiesOnSites S) (sub : S' ⊆ Sᶜ) {W T O : Set F} {σ w : F} {k : ℕ} (fin : W.Finite) (card : T.encard ≤ k) (lW : ∀ x ∈ W, Lies S' x)
    (lT : ∀ f ∈ T, Lies (S ∪ S')ᶜ f) (lσ : Lies S'ᶜ σ) (lw : Lies S'ᶜ w) (cover : ∀ x ∈ O, σ * x ∈ span Kᵐᵒᵖ (T * range e.a) ⊔ ideal K w) (z : 0 ≤ Λ)
    (le : Λ * (Fintype.card e.J * k : ℕ) ≤ Λ') : excess K Λ' ({σ} * W * O) (range (e.row id id) * (W * T)) ≤ ‖w‖ + excess K Λ (range e.b * W) ∅ := by
  let G := range e.a' * T * (range e.b * W)
  refine (excess_triangle _ (G ∪ range (e.row id id) * (W * T)) _).trans (add_le_add (excess_le_norm ?_) ((excess_union ..).trans ?_))
  · rintro _ ⟨_, ⟨σ, rfl, x, m, rfl⟩, o, n, rfl⟩
    dsimp only; rw [← (Apart.commute ⟨_, lW x m, lσ⟩).eq, mul_assoc]
    refine (sup_le (c := Submodule.comap (lmul K x) (span Kᵐᵒᵖ (G ∪ range (e.row id id) * (W * T)) ⊔ ideal K w)) (span_le.2 ?_) ?_) (cover o n)
    · rintro _ ⟨t, mt, _, ⟨i, rfl⟩, rfl⟩
      have cx {s : F} (l : Lies S s) : Commute s x := Apart.commute ⟨S, l, (lW x m).mono sub⟩
      have ct {s : F} (l : Lies S s) : Commute s t := Apart.commute ⟨_, l.mono subset_union_left, lT t mt⟩
      have xt : Commute x t := Apart.commute ⟨_, (lW x m).mono subset_union_right, lT t mt⟩
      have term (j h) : e.a' j * e.b h * emb K F (e.c i j h) * (x * t) = op (e.c i j h) • (e.a' j * t * (e.b h * x)) := by
        have l : Lies S (emb K F (e.c i j h)) := by simpa using ((on.c.apply i).apply j).apply h
        rw [((cx l).mul_right (ct l)).right_comm, mul_assoc _ t, ← ((ct (on.b.apply h)).mul_left xt).eq]; simp [mul_assoc]
      have : x * (t * e.a i) = e.row id id i * (x * t) + ∑ j, ∑ h, op (e.c i j h) • (e.a' j * t * (e.b h * x)) := by
        simp only [row, id, sub_mul, Finset.sum_mul, term, sub_add_cancel]
        rw [((cx (on.a.apply i)).mul_right (ct (on.a.apply i))).eq, mul_assoc]
      show x * (t * e.a i) ∈ span Kᵐᵒᵖ _ ⊔ ideal K w
      rw [this]
      exact Submodule.mem_sup_left (add_mem (subset_span (.inr (mul_mem_mul ⟨i, rfl⟩ (mul_mem_mul m mt)))) (sum_mem fun j _ => sum_mem fun h _ =>
        Submodule.smul_mem _ _ (subset_span (.inl (mul_mem_mul (mul_mem_mul ⟨j, rfl⟩ mt) (mul_mem_mul ⟨h, rfl⟩ m))))))
    · rintro _ ⟨u, rfl⟩; exact Submodule.mem_sup_right ⟨_, (Apart.commute ⟨_, lW x m, lw⟩).left_comm u⟩
  obtain ⟨R, p, q⟩ := e.apart.symm
  rw [excess_eq_zero subset_span, add_zero]
  refine (excess_mono le subset_rfl (empty_subset _)).trans ((excess_mul (S := R ∩ S ∪ S') ((finite_range _).mul (finite_of_encard_le_coe card)).countable
    ((finite_range _).mul fin).countable ?_ ?_).trans_le (excess_tens_card ?_ z))
  · rintro _ ⟨_, ⟨j, rfl⟩, t, m, rfl⟩; exact lies_mul (((q.inter on.a').apply j).mono (by tauto_set)) ((lT t m).mono (by tauto_set))
  · rintro _ ⟨_, ⟨h, rfl⟩, x, m, rfl⟩; exact lies_mul (((p.inter on.b).apply h).mono subset_union_left) ((lW x m).mono subset_union_right)
  rw [← image_mul_prod, Nat.cast_mul]; exact (encard_image_le ..).trans (encard_prod.trans_le (mul_le_mul' (by simpa using encard_image_le e.a' univ) card))

variable [Countable I] [Serves K F] {X : Graded K F I}

theorem siegel (𝓩 : Pairs X) (on : e.LiesOnSites S) (c : S.Countable) (sub : X.sites ⊆ Sᶜ) {m t : ℕ} (le : t ≤ 4 * m) (red : 𝓩.Reduces (S ∪ X.sites) m (4 * m) t 1 γ)
    (poles : 𝓩.h * m ≤ 1 / 32) (generic : 𝓩.Faint (-1 / 8) γ fun _ => span Kᵐᵒᵖ (range e.a)) (size : 𝓩.Size m (range e.b))
    (faint : 𝓩.Faint (1 / 2) (2 * γ) fun _ => range (e.row id id))
    (cell : ∀ {S : Set Site}, S.Countable → ∃ W M, (∀ w ∈ W, Lies Sᶜ w) ∧ 𝓩.IsCell (range e.a) m (4 * γ) γ D W M) (γ0 : 0 < γ) (D0 : 0 < D) (Λ0 : 0 < Λ)
    (many : 1 - γ ≤ excess K Λ (range e.a) ∅) (few : ∀ᶠ q in X.l, Λ ≤ X.κ q * V ∧ excess K (X.κ q * V) (tens (range e.a) (X.Γ t q)) ∅ < γ) (V0 : 0 < V) :
    Λ < 2 * D * V * Fintype.card e.J := by
  by_contra! small
  obtain ⟨T, mem, unit, oT, B, sB, oB, Z, fZ, oZ, thin, h⟩ := red
  obtain ⟨S₂, c₂, lB⟩ := exists_lies_all (𝓩.finite sB).countable
  obtain ⟨S₁, sub₁, c₁, l₁⟩ := exists_stays ((few_only_family T).union fZ).finite ((c.union X.countable).union c₂)
  obtain ⟨sub₁, sub₂⟩ := union_subset_iff.1 sub₁
  obtain ⟨W, M, oW, cell⟩ := cell c₁
  have fW := cell.finite
  have fin := fW.mul (𝓩.finite sB)
  obtain ⟨S', sub', c', l'⟩ := ((lies_val (S := (S ∪ X.sites)ᶜ) fin.countable).2 (by
    rintro _ ⟨w, i, b, j, rfl⟩; exact lies_mul ((oW w i).mono (compl_subset_compl.2 sub₁)) (oB b j))).exists_countable
  rw [compl_union, subset_inter_iff] at sub'
  have growth : excess K (D * M) (range e.b * (W * B)) ∅ ≤ γ := by
    have lb : ∀ x ∈ range e.b, Lies (S ∪ X.sites) x := forall_mem_range.2 fun h => (on.b.apply h).mono subset_union_left
    have s := 𝓩.size_mul size sB fun x i y j => ⟨_, lb x i, oB y j⟩
    rw [← mul_assoc, mul_comm_of_lies (fun x i => (lb x i).mono sub₁) oW, mul_assoc, excess_mul fW.countable (𝓩.finite s).countable oW]
    · exact cell.growth s
    · rintro _ ⟨x, i, b, j, rfl⟩; exact lies_mul ((lb x i).mono sub₁) ((lB b j).mono sub₂)
  have (q : I) : ∃ U ⊆ (span Kᵐᵒᵖ (X.Γ t q) : Set F), ∃ σ ∈ span Kᵐᵒᵖ (range e.a), Λ ≤ X.κ q * V ∧ excess K (X.κ q * V) (tens (range e.a) (X.Γ t q)) ∅ < γ →
      1 - 4 * γ ≤ ‖σ‖ ∧ excess K (X.κ q * M) ({σ} * (W * B) * X.Γ t q) (range (e.row id id) * (W * B * U)) ≤ 3 * γ := by
    by_cases good : Λ ≤ X.κ q * V ∧ excess K (X.κ q * V) (tens (range e.a) (X.Γ t q)) ∅ < γ
    swap; exact ⟨∅, empty_subset _, 0, zero_mem _, good.elim⟩
    obtain ⟨U, s, σ, i, w, card, nσ, nw, lU, lσ, lw, cover⟩ := exists_spectator (finite_range _) (X.finite t q) c (forall_mem_range.2 on.a.apply) ((X.stays t).mono sub q) c'
      (subset_compl_comm.1 sub'.1) ((X.stays t).mono (subset_compl_comm.1 sub'.2) q) Λ0 (Λ0.trans_le good.1) many good.2
    have M0 := cell.pos
    have κ0 : 0 < X.κ q := pos_of_mul_pos_left (Λ0.trans_le good.1) V0.le
    refine ⟨U, s, σ, i, fun _ => ⟨by linarith, (e.excess_le (Λ := D * M) on sub'.1 fin card ((lies_val fin.countable).1 l') lU lσ lw cover (by positivity) ?_).trans (by linarith)⟩⟩
    grw [Nat.cast_mul, Nat.ceil_le_two_mul (le_trans (by norm_num) ((one_le_div Λ0).2 good.1))]
    calc _ = X.κ q * M * (2 * D * V * Fintype.card e.J / Λ) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one Λ0).2 small)
  choose U sU σ mσ key using this
  have a := (generic.low mσ).mul_faint (thin.mul (cell.integral.mul ((𝓩.pad_poles (4 * m)).mono le_rfl le_rfl (B := X.Γ (4 * m)) fun _ => subset_span) (hasBoundedCard_const fW)) fZ)
  have b := faint.mul ((cell.integral.mul (𝓩.integral sB) (hasBoundedCard_const fW)).mul ((𝓩.pad_poles t).mono le_rfl le_rfl sU) (hasBoundedCard_const fin)) (hasBoundedCard_const (finite_range _))
  have ht : 𝓩.h * t ≤ 𝓩.h * (4 * m) := mul_le_mul_of_nonneg_left (mod_cast le) 𝓩.nonneg
  obtain ⟨q, big, good, near⟩ := ((cell.estimate mem unit (oT.mono (compl_subset_compl.2 subset_union_right)) (fun w i => ⟨S₁, lies_pi.2 fun q => l₁ q _ (.inl rfl), oW w i⟩) mσ
    (few.mono fun q g => (key q g).1) (((a.weaken (by push_cast; linarith) le_rfl).union (b.weaken (by linarith) le_rfl)).weaken le_rfl (by linarith))).and_eventually
    (few.and (h.mul ((few_only_family σ).mul (hasBoundedCard_const fW)) M cell.pos γ γ0))).exists
  refine big.not_ge ((excess_triangle ..).trans ((add_le_add near (show _ ≤ 3 * γ + 0 from ?_)).trans (by linarith)))
  rw [mul_union]
  refine (excess_union ..).trans (add_le_add (le_trans (excess_mono le_rfl (by simp only [Pi.mul_apply, only, mul_assoc, subset_rfl]) subset_union_right) (key q good).2)
    (excess_eq_zero (.trans (subset_union_of_subset_left ?_ _) subset_span)).le)
  simp only [Pi.mul_apply]
  rw [← mul_assoc (Z q), mul_comm_of_lies (A := Z q) (fun x i => l₁ q x (.inr i)) oW, mul_assoc, mul_assoc]

abbrev copy (g : 𝔖) : Equation K F := ⟨e.ι, e.J, e.H, g • e.a, g • e.a', g • e.b, g • e.c, e.apart.smul g⟩

omit [Serves K F] in
variable {e} in
theorem Holds.copy {𝒞} (h : e.Holds 𝒞 γ) (g : 𝔖) : (e.copy g).Holds 𝒞 γ := fun E _ y x c => by
  obtain ⟨w, n, k⟩ := h E y x c
  refine ⟨g • w, by simpa, forall_mem_range.2 fun i => ?_⟩
  obtain ⟨b, k⟩ := k _ ⟨i, rfl⟩
  refine ⟨g • b, ?_⟩
  rw [show (e.copy g).row y x i = g • e.row y x i by simp [row, smul_sub, Finset.smul_sum], ← smul_mul', ← smul_sub]
  generalize e.row y x i - w * b = u at k; simpa using k

end Equation

theorem positive_rank [Countable I] {X : Graded K F I} {𝒞 : Contacts F} (top : Tendsto X.κ X.l atTop) (𝒯 : X.Tame 𝒞) (pairs : HasPairs X 𝒞) :
    ∃ t > 0, ∃ γ > 0, ∃ μ > 0, ∀ e : Equation K F, e.Holds 𝒞 γ → ∀ Λ > 0, ∀ V > 0, 1 - γ / 2 ≤ excess K Λ (range e.a) ∅ →
      (∀ᶠ q in X.l, excess K (X.κ q * V) (tens (range e.a) (X.Γ t q)) ∅ < γ) → μ * Λ / V ≤ Fintype.card e.J := by
  obtain ⟨c, c0, h⟩ := pairs
  obtain ⟨γ, rfl⟩ : ∃ γ, c = 4 * γ := ⟨c / 4, by ring⟩
  have γ0 : 0 < γ := by linarith
  have θ0 := 𝒯.pos
  obtain ⟨D, D0, h⟩ := h 𝒯.a _ θ0 _ (div_pos tolerance_pos three_pos) 𝒯.congruent γ γ0
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨m, m0, big, small⟩ := ((eventually_gt_atTop 0).and (((cast.atTop_mul_const (div_pos θ0 four_pos)).eventually_ge_atTop 8).and
    ((cast.const_div_atTop (Fintype.card X.ι : ℝ)).eventually_le_const γ0))).exists
  refine ⟨4 * m, by omega, γ, γ0, (2 * D * D)⁻¹, by positivity, fun e holds Λ Λ0 V V0 many few => ?_⟩
  wlog off : Lies X.sitesᶜ (e.a, e.a', e.b, e.c) generalizing e
  · obtain ⟨g, l⟩ := exists_copy_off (e.a, e.a', e.b, e.c) X.countable
    have r : range (e.copy g).a = (g • ·) '' range e.a := range_comp (g • ·) e.a
    exact this (e.copy g) (holds.copy g) (by rwa [r, ← image_empty (g • ·), excess_copy])
      (few.mono fun q k => by rwa [r, excess_copy_tens (countable_range _) (X.finite ..).countable]) l
  obtain ⟨j, ⟨𝓢⟩⟩ := (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const' m0).eventually (h e holds)).exists
  obtain ⟨S, sub, c, on⟩ := (lies_prod.2 ⟨off, 𝓢.lies (off.of fun _ k => congr($k.2.2.1))⟩).exists_countable
  simp only [lies_prod] at on
  obtain ⟨on, lb⟩ := on
  have le : m ≤ 2 ^ j * m := Nat.le_mul_of_pos_left _ (by positivity)
  have poles : 64 * 𝓢.pairs.h ≤ 𝒯.θ / 4 := le_of_mul_le_mul_right
    (by linarith [𝓢.poles, mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 le) 𝓢.pairs.nonneg]) (Nat.cast_pos.2 m0)
  have trade : 𝓢.pairs.NearCongruenceData (𝒯.θ / 4) tolerance := ⟨fun q => 𝓢.y (𝒯.τ q), fun j q => 𝓢.y (𝒯.σ j q), 𝓢.x', Pi.isUnit_iff.2 fun q => (Pi.isUnit_iff.1 𝒯.unit q).map _,
    ⟨_, 𝒯.τ_mem, rfl⟩, fun j => ⟨_, 𝒯.σ_mem j, rfl⟩, 𝓢.size_a, fun j => by
      have a : 𝓢.pairs.Low (𝒯.θ / 4) (tolerance / 3) fun q => 𝓢.y (X.u j q * 𝒯.τ q - 𝒯.a j * 𝒯.σ j q) := .of_norm (by simpa only [OpHom.rank_map] using 𝓢.late.eventually (𝒯.near j))
      convert a.add (((𝓢.low j).mul (𝓢.pairs.sec_poles (by norm_num) ⟨_, 𝒯.σ_mem j, rfl⟩)).mono (by linarith) le_rfl) using 1
      · ring
      · ext q; simp [Graded.map, sub_mul]⟩
  obtain ⟨T, mem, unit, oT, B, sB, oB, Z, fZ, oZ, thin, inside⟩ := trade.reduces (by positivity) poles (c.union X.countable) subset_union_right big j (by linarith [𝓢.poles])
  let e' : Equation 𝓢.K' 𝓢.Φ := ⟨e.ι, e.J, e.H, fun i => 𝓢.y (e.a i), fun j => 𝓢.y (e.a' j), fun h => 𝓢.x (e.b h), fun i j h => 𝓢.ψ (e.c i j h),
    𝓢.apart.imp fun _ l => ⟨lies_pi.2 fun j => by simpa using l.1.apply j, l.2⟩⟩
  have r : range e'.a = 𝓢.y '' range e.a := range_comp 𝓢.y e.a
  have := e'.siegel (V := V) 𝓢.pairs ⟨lies_pi.2 fun j => by simpa [e'] using on.1.apply j, lies_pi.2 fun j => by simpa [e'] using on.2.1.apply j, lb,
    lies_pi.2 fun i => lies_pi.2 fun j => lies_pi.2 fun h => (OpHom.lies_iff 𝓢.ψ).2 (((on.2.2.2.apply i).apply j).apply h)⟩
    c (subset_compl_comm.1 sub) (Nat.mul_le_mul_left 4 le) ⟨T, mem, unit, oT, B, sB, oB, Z, fZ, oZ,
      thin.weaken le_rfl ((mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (Nat.cast_nonneg _)).trans small), inside⟩
    𝓢.poles 𝓢.generic 𝓢.size_b (by convert 𝓢.faint using 3; ext i; simp only [Equation.row, 𝓢.const]; rfl) 𝓢.cell γ0 D0 (div_pos Λ0 D0) (𝓢.dense Λ0 many)
    (((top.atTop_mul_const V0).eventually_ge_atTop (Λ / D)).and (few.mono fun q k => by
      have := (excess_image_le 𝓢.ψ.toRingHom 𝓢.y.toRingHom 𝓢.const _ _).trans_lt k
      rwa [image_empty, show ⇑𝓢.y.toRingHom = 𝓢.y from rfl, image_tens, ← r] at this)) V0
  rw [div_le_iff₀ V0, inv_mul_le_iff₀ (by positivity)]; exact ((div_le_iff₀ D0).1 this.le).trans_eq (by simp only [e']; ring)

end FormsAsCovers.Blur.Dense
