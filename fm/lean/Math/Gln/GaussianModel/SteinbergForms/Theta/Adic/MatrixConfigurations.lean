import Gln.GaussianModel.SteinbergForms.Theta.TensorProduct
import Gln.GaussianModel.SteinbergRankThree.Adic.Rank
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.BoundedMaps

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology GaussianFoundations Maass Maass.Adic SteinbergRankThree SteinbergRankThree.Half Matrix Module
open SteinbergRankThree.Coordinates (portion HasSize)
open Fintype (card)

theorem exists_select {k E μ : Type*} [Field k] [AddCommGroup E] [Module k E] (n : AbsoluteValue k ℝ) (v : μ → E) (f : (Set.range v).Finite) :
    ∃ (r : ℕ) (e : Fin r → μ) (c : μ → Fin r → k), LinearIndependent k (v ∘ e) ∧ (∀ j u, n (c j u) ≤ 1) ∧ ∀ j, v j = ∑ u, c j u • v (e u) := by
  let S := Submodule.span k (Set.range v)
  have : FiniteDimensional k S := .span_of_finite k f
  let w (j) : S := ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
  have top : Submodule.span k (Set.range w) = ⊤ := (Submodule.span_range_subtype_eq_top_iff ..).2 rfl
  have fin : (Set.range w).Finite := (f.preimage Subtype.val_injective.injOn).subset (Set.range_subset_iff.2 fun j => ⟨j, rfl⟩)
  let B := (Basis.ofSpan top.ge).reindex ((Basis.ofSpan top.ge).indexEquiv (finBasis k S))
  have mem : ⇑B ∈ Set.univ.pi fun _ => Set.range w := fun u _ => Basis.ofSpan_subset top.ge ⟨_, (Basis.reindex_apply ..).symm⟩
  obtain ⟨b, m, max⟩ := Set.exists_max_image _ (fun b => n (B.det b)) (Set.Finite.pi fun _ => fin) ⟨_, mem⟩
  have pos : 0 < n (B.det b) := one_pos.trans_le (by simpa [B.det_self] using max _ mem)
  obtain ⟨i, s⟩ := B.is_basis_iff_det.2 (n.pos_iff.1 pos).isUnit
  choose e h using fun u => m u trivial
  refine ⟨_, e, fun j u => (Basis.mk i s.ge).coord u (w j), ?_, fun j u => le_of_mul_le_mul_left ?_ pos, fun j => ?_⟩
  · rw [← funext h] at i; exact i.map' S.subtype S.ker_subtype
  · have := congr($(B.det_smul_mk_coord_eq_det_update i s.ge u) (w j))
    rw [← n.map_mul, mul_one]
    exact (congrArg n this).trans_le (max (Function.update b u (w j)) fun t _ => by rw [Function.update_apply]; split; exacts [⟨j, rfl⟩, m t trivial])
  · have := congr($((Basis.mk i s.ge).sum_repr (w j)).1)
    simpa only [Basis.mk_apply, ← h, Submodule.coe_sum, Submodule.coe_smul, Basis.coord_apply, w] using this.symm

theorem exists_minor {k m n : Type} [Field k] [Fintype m] [Fintype n] (a : Matrix m n k) : ∃ (e : Fin a.rank → m) (f : Fin a.rank → n), (a.submatrix e f).det ≠ 0 := by
  have key {m n : Type} [Fintype m] [Fintype n] (a : Matrix m n k) {r} (h : a.rank = r) : ∃ e : Fin r → m, LinearIndependent k (a.submatrix e id).row := by
    obtain rfl := a.rank_eq_finrank_span_row.symm.trans h
    obtain ⟨v, m, -, i⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range a.row)
    choose e h using m
    exact ⟨e, by rwa [← funext h] at i⟩
  obtain ⟨e, h⟩ := key a rfl
  obtain ⟨f, h⟩ := key (a.submatrix e id)ᵀ (r := a.rank) (by rw [rank_transpose, h.rank_matrix, Fintype.card_fin])
  exact ⟨e, f, ((isUnit_iff_isUnit_det (a.submatrix e f)).1 (linearIndependent_cols_iff_isUnit.1 h)).ne_zero⟩

theorem rank_map_field {k k' m n : Type} [Field k] [Field k'] [Fintype m] [Fintype n] (a : Matrix m n k) (j : k →+* k') : (a.map j).rank = a.rank := by
  have key {k : Type} [Field k] (a : Matrix m n k) {r} (e : Fin r → m) (f) (h : (a.submatrix e f).det ≠ 0) : r ≤ a.rank := by
    simpa [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 h.isUnit)] using rank_submatrix_le a e f
  have d {r} (e : Fin r → m) (f) : ((a.map j).submatrix e f).det = j (a.submatrix e f).det := (j.map_det _).symm
  obtain ⟨e, f, h⟩ := exists_minor a
  obtain ⟨e', f', h'⟩ := exists_minor (a.map j)
  exact (key _ e' f' (by simpa [d] using h')).antisymm (key _ e f (by simpa [d] using h))

variable [Datum] {σ : Scale} {ι κ μ μ' μ'' : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] {J α : Type} {p : ℝ}
  {P : ∀ i, Matrix (μ i) (ι i) Cl} {Q : ∀ i, Matrix (μ' i) (ι i) Cl} {S : ∀ i, Matrix (μ'' i) (ι i) Cl}

variable (P Q) in
def Controls : Prop := ∃ C : ℝ, ∀ᶠ i in σ.𝒰, ∀ x, ∀ ε > 0, (∀ r, ‖(P i *ᵥ x) r‖ ≤ ε) → ∀ r, ‖(Q i *ᵥ x) r‖ ≤ Real.exp (C * σ.N i) * ε

namespace Controls

theorem of_rows (h : ∀ᶠ i in σ.𝒰, ∀ r, Q i r = 0 ∨ ∃ s, Q i r = P i s) : Controls P Q := ⟨0, h.mono fun i h x ε p l r => by
  obtain e | ⟨s, e⟩ := h r
  · simp [mulVec, e, p.le]
  · simpa [mulVec, e] using l s⟩

@[refl] protected theorem refl (P : ∀ i, Matrix (μ i) (ι i) Cl) : Controls P P := of_rows (.of_forall fun _ r => .inr ⟨r, rfl⟩)

protected theorem trans : Controls P Q → Controls Q S → Controls P S | ⟨C, h⟩, ⟨D, k⟩ => ⟨D + C, by
  filter_upwards [h, k] with i h k x ε p l
  simpa only [add_mul, Real.exp_add, mul_assoc] using k x _ (by positivity) (h x ε p l)⟩

theorem mul (h : Controls P Q) (T : ∀ i, Matrix (ι i) (κ i) Cl) : Controls (fun i => P i * T i) fun i => Q i * T i :=
  h.imp fun _ h => h.mono fun i h x => by simpa only [mulVec_mulVec] using h (T i *ᵥ x)

theorem congr {P' Q'} (h : Controls P Q) (e : ∀ᶠ i in σ.𝒰, P i = P' i) (f : ∀ᶠ i in σ.𝒰, Q i = Q' i) : Controls (μ := μ) (μ' := μ') P' Q' :=
  h.imp fun _ h => by filter_upwards [h, e, f] with i h e f; rwa [← e, ← f]

theorem kills (h : Controls P Q) {x} (k : Kills P x) : Kills Q x := let ⟨C, h⟩ := h; Null.mono k C (h.mono fun i h => h (x i))

theorem ordRank_le (h : Controls P Q) : ordRank Q ≤ ordRank P := sub_le_sub_left (share_mono fun _ _ => h.kills) _

theorem submatrix (P : ∀ i, Matrix (μ i) (ι i) Cl) (e : ∀ i, μ' i → μ i) : Controls P fun i => (P i).submatrix (e i) id := of_rows (.of_forall fun _ _ => .inr ⟨_, rfl⟩)

end Controls

variable (P) in
structure IsRows : Prop where
  ordinary : Ordinary P
  select : ∃ a : ∀ i, Matrix (ι i) (ι i) Cl, Ordinary a ∧ Controls a P ∧ Controls P a

theorem isRows_square {a : ∀ i, Matrix (ι i) (ι i) Cl} (h : Ordinary a) : IsRows a := ⟨h, a, h, .refl _, .refl _⟩

theorem exists_submatrix [∀ i, Nonempty (μ i)] (f : ∀ i, (Set.range (P i)).Finite) : ∃ e : ∀ i, ι i → μ i, Controls (fun i => (P i).submatrix (e i) id) P := by
  choose r e c indep l s using fun i => exists_select (NormedField.toAbsoluteValue Cl) (P i) (f i)
  have g (i) : Fin (r i) ↪ ι i := (Function.Embedding.nonempty_of_card_le (by simpa using (indep i).fintype_card_le_finrank)).some
  refine ⟨fun i => Function.extend (g i) (e i) (Classical.arbitrary _), 0, .of_forall fun i x ε p k j => ?_⟩
  rw [show (P i *ᵥ x) j = c i j ⬝ᵥ fun u => (P i *ᵥ x) (e i u) by change P i j ⬝ᵥ x = _; rw [s i j, sum_dotProduct]; simp only [smul_dotProduct]; rfl,
    zero_mul, Real.exp_zero]
  exact norm_dotProduct_le zero_le_one p.le (l i j) fun u => by simpa [mulVec, (g i).injective.extend_apply] using k (g i u)

theorem isRows_of_finite (h : Ordinary P) (f : ∀ i, (Set.range (P i)).Finite) : IsRows P := by
  let Q (i) := fromRows (P i) (0 : Matrix Unit (ι i) Cl)
  obtain ⟨e, c⟩ := exists_submatrix (P := Q) fun i => (Set.Sum.elim_range ..).symm ▸ (f i).union (Set.finite_range _)
  refine ⟨h, _, (h.fromRows .zero).submatrix e fun _ => id, c.trans (.submatrix Q fun _ => .inl), .trans (.of_rows (.of_forall ?_)) (.submatrix Q e)⟩
  rintro i (r | r); exacts [.inr ⟨r, rfl⟩, .inl rfl]

variable (K : Lin) [Tensor K] [Complete K] [AdicAction σ K] (R : Chart ι)

variable (P) in
@[irreducible] def rowKer : K.Sub Unit := ⨅ (a : ∀ i, Matrix (ι i) (ι i) Cl) (_ : Ordinary a ∧ Controls P a), (ordMap K R a).ker

theorem on_rowKer : On R.sites (rowKer P K R) := by
  rw [rowKer]; exact on_iInf fun a => on_iInf fun _ => Class.HasMap.preimage (on_ordMap R a) (On _).bot

@[simps] def Config.ofRows (P : J → ∀ i, Matrix (μ i) (ι i) Cl) : Config K J := ⟨R.sites, R.sites.countable_toSet, fun a => rowKer (P a) K R, fun _ => on_rowKer ..⟩

variable [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (κ i)]

structure Full : Prop where
  poly : σ.Poly fun i => card (ι i)
  one : ordMap K R (fun _ => 1) = 1

theorem exists_full (h : σ.Poly fun i => card (ι i)) (n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)) {S : Set Site} (c : S.Countable) :
    ∃ R : Chart ι, Disjoint S R.sites ∧ Full K R := (exists_chart_one K h n c).imp fun _ => .imp_right (⟨h, ·⟩)

variable {K R} {R' : Chart κ}

omit [∀ i, DecidableEq (ι i)] in
theorem Controls.rowKer_le (h : Controls P Q) : rowKer P K R ≤ rowKer Q K R := by rw [rowKer, rowKer]; exact biInf_mono fun _ => .imp_right h.trans

def cond (𝕜 : Coef) (P : ∀ i, Matrix (μ i) (ι i) Cl) : Cond 𝕜.field ι := fun x => Kills P fun i u => x i u

omit [∀ i, DecidableEq (ι i)] in
private theorem coe_mulVec {𝕜 : Coef} {m n : Type} [Fintype n] (b : Matrix m n 𝕜.field) (x : n → 𝕜.field) :
    (b.map (algebraMap 𝕜.field Cl) *ᵥ fun u => (x u : Cl)) = fun r => ((b *ᵥ x) r : Cl) := funext fun r => (RingHom.map_mulVec (algebraMap 𝕜.field Cl) b x r).symm

omit [∀ i, DecidableEq (ι i)] in
theorem cond_eq {𝕜 : Coef} {b : ∀ i, Matrix (μ i) (ι i) 𝕜.field} (e : ∀ᶠ i in σ.𝒰, P i = (b i).map (algebraMap 𝕜.field Cl)) : cond 𝕜 P = Kills b :=
  funext fun _ => propext (forall_congr' fun _ => eventually_congr (e.mono fun i e => by simp only [e, coe_mulVec]; rfl))

namespace Full
variable (f : Full K R)
include f

omit [Complete K] in
theorem nonempty : ∀ᶠ i in σ.𝒰, Nonempty (ι i) := nonempty_of_chart_one f.one

omit [Complete K] in
theorem move (g) : Full K (R.move g) := ⟨f.poly, chart_one_move f.one g⟩

omit [Complete K] in
theorem tens (f' : Full K R') (d) : Full K (R.tens R' d) := ⟨by simpa using f.poly.mul f'.poly, chart_one_tens f.one f'.one d⟩

omit [Complete K] in
theorem top (𝕜) : (adic K 𝕜).top R = ⊤ := by simp [adic_top, f.one]

private theorem eventually_square {a : ∀ i, Matrix (ι i) (ι i) Cl} (h : Ordinary a) : ∀ᶠ 𝕜 in atTop, IsCond (cond 𝕜 a) ∧ (ordMap K R a).ker = (adic K 𝕜).ker R (cond 𝕜 a) :=
  h.eventually_lift.mono fun 𝕜 ⟨b, l, e⟩ => by
    rw [cond_eq e, ker_kills _ _ l, f.top, adic_op, ordMap_congr R e, top_inf_eq]; exact ⟨isCond_kills l, rfl⟩

theorem rowKer_square {a : ∀ i, Matrix (ι i) (ι i) Cl} (h : Ordinary a) : rowKer a K R = (ordMap K R a).ker := by
  rw [rowKer]; refine le_antisymm (iInf₂_le a ⟨h, .refl a⟩) (le_iInf₂ fun b k => ?_)
  obtain ⟨𝕜, u, v⟩ := ((f.eventually_square h).and (f.eventually_square k.1)).exists
  rw [u.2, v.2]; exact ker_mono _ _ fun _ _ => k.2.kills

theorem eventually_rowKer (h : IsRows P) : ∀ᶠ 𝕜 in atTop, IsCond (cond 𝕜 P) ∧ rowKer P K R = (adic K 𝕜).ker R (cond 𝕜 P) := by
  obtain ⟨a, o, c, d⟩ := h.select
  filter_upwards [f.eventually_square o] with 𝕜
  rw [d.rowKer_le.antisymm c.rowKer_le, f.rowKer_square o, show cond 𝕜 P = cond 𝕜 _ from funext fun _ => propext ⟨d.kills, c.kills⟩]; exact id

theorem rk_rowKer (h : IsRows P) : rk (rowKer P K R) = 1 - ordRank P := by
  obtain ⟨a, o, c, d⟩ := h.select
  rw [d.rowKer_le.antisymm c.rowKer_le, c.ordRank_le.antisymm d.ordRank_le]
  obtain ⟨𝕜, ⟨c, e⟩, b, l, k⟩ := ((f.eventually_rowKer (isRows_square o)).and o.eventually_lift).exists
  rw [e, rk_ker _ _ c, f.top, ordRank_congr k, ordRank_map l, cond_eq k]; simp

theorem inf_le_rowKer (h : IsRows P) (h' : IsRows Q) (k : IsRows fun i => fromRows (P i) (Q i)) :
    rowKer P K R ⊓ rowKer Q K R ≤ rowKer (fun i => fromRows (P i) (Q i)) K R := by
  obtain ⟨𝕜, ⟨a, b⟩, c⟩ := (((f.eventually_rowKer h).and (f.eventually_rowKer h')).and (f.eventually_rowKer k)).exists
  rw [a.2, b.2, c.2, ← ker_and _ _ a.1 b.1]; exact ker_mono _ _ fun _ _ h => null_sum.2 h

theorem rowKer_le_of_true [∀ i, Fintype (μ i)] (h : IsRows P) (h' : IsRows Q) (t : Tendsto (fun i => ((P i).rank / card (ι i) : ℝ)) σ.𝒰 (𝓝 (ordRank P)))
    (l : ∀ᶠ i in σ.𝒰, ∀ x, P i *ᵥ x = 0 → Q i *ᵥ x = 0) : rowKer P K R ≤ rowKer Q K R := by
  obtain ⟨𝕜, ⟨u, v⟩, b, -, e⟩ := (((f.eventually_rowKer h).and (f.eventually_rowKer h')).and h.ordinary.eventually_lift).exists
  let Y (i) := LinearMap.ker (b i).mulVecLin
  have key {μ : σ → Type} {Q : ∀ i, Matrix (μ i) (ι i) Cl} (l : ∀ᶠ i in σ.𝒰, ∀ x, P i *ᵥ x = 0 → Q i *ᵥ x = 0) : (adic K 𝕜).sub R Y ≤ (adic K 𝕜).ker R (cond 𝕜 Q) :=
    sub_le_ker _ _ fun x _ m C => by
      filter_upwards [l, e] with i l e r
      rw [l _ (by rw [e, coe_mulVec, show b i *ᵥ x i = 0 from m i]; rfl)]; simp [Real.exp_nonneg]
  refine (eq_of_le_of_rk_le ((key (.of_forall fun _ _ => id)).trans u.2.ge) ?_).ge.trans ((key l).trans v.2.ge)
  rw [f.rk_rowKer h]
  refine le_of_tendsto_of_tendsto (t.const_sub 1) (tendsto_sub _ R Y) ?_
  filter_upwards [e, f.nonempty] with i e _
  have : ((b i).rank + finrank _ (Y i) : ℝ) = card (ι i) := mod_cast (b i).mulVecLin.finrank_range_add_finrank_ker.trans (by simp)
  rw [f.top, rk_top, Nat.card_unique, Nat.cast_one, one_mul, sub_le_iff_le_add', ← add_div, e, rank_map_field, this, div_self (by positivity)]

variable {P : J → ∀ i, Matrix (μ i) (ι i) Cl} {Q : J → ∀ i, Matrix (μ' i) (κ i) Cl} [Finite J]

theorem eventually_count (h : ∀ a, IsRows (P a)) (Y) :
    ∀ᶠ 𝕜 in atTop, (∀ a ∈ Set.univ, IsCond (cond 𝕜 (P a))) ∧ (Config.ofRows K R P).count Y = portion (adic K 𝕜) (fun a => cond 𝕜 (P a)) Y .univ := by
  obtain ⟨g, o⟩ := (Config.ofRows K R P).exists_off Y
  filter_upwards [eventually_all.2 fun a => f.eventually_rowKer (h a)] with 𝕜 e
  have k := Coordinates.rk_solve (adic K 𝕜) (R := R.move g) (Y := Y) Set.finite_univ (fun a _ => (e a).1) fun a _ => by simpa using o a
  refine ⟨fun a _ => (e a).1, ?_⟩
  simpa [Config.count_eq_move o, Coordinates.solve, (f.move g).top, Config.sol, (e _).2, perm_ker, inter_eq_iInf] using k

omit f [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (κ i)] in
private theorem eventually_map {T : ∀ i, Matrix (κ i) (ι i) Cl} (t : Ordinary T) : ∀ᶠ 𝕜 : Coef in atTop, ∃ u : ∀ i, (ι i → 𝕜.field) →ₗ[𝕜.field] κ i → 𝕜.field,
    (∀ x, Moderate x → Moderate fun i => u i (x i)) ∧ (share fun x => Null fun i => u i (x i)) = 1 - ordRank T ∧
      ∀ {μ : σ → Type} (Q : ∀ i, Matrix (μ i) (κ i) Cl) x, (cond 𝕜 Q fun i => u i (x i)) ↔ cond 𝕜 (fun i => Q i * T i) x :=
  t.eventually_lift.mono fun 𝕜 ⟨b, l, e⟩ => ⟨fun i => (b i).mulVecLin, fun _ => l.moderate, by rw [ordRank_congr e, ordRank_map l, sub_sub_cancel]; rfl,
    fun Q x => forall_congr' fun _ => eventually_congr (e.mono fun i e => by simp only [e, ← mulVec_mulVec, coe_mulVec]; rfl)⟩

variable (f' : Full K R') {T : ∀ i, Matrix (κ i) (ι i) Cl} (t : Ordinary T) (size : Tendsto (fun i => (card (ι i) / card (κ i) : ℝ)) σ.𝒰 (𝓝 p))
include f' t size

theorem count_le (h : ∀ a, IsRows (P a)) (h' : ∀ a, IsRows (Q a)) (c : ∀ a, Controls (P a) fun i => Q a i * T i) (Y) :
    p * (Config.ofRows K R P).count Y ≤ (Config.ofRows K R' Q).count Y + p * (1 - ordRank T) := by
  obtain ⟨𝕜, ⟨a, b⟩, u, m, s, e⟩ := (((f.eventually_count h Y).and (f'.eventually_count h' Y)).and (eventually_map t)).exists
  simpa only [a.2, b.2, s, one_mul] using
    Coordinates.portion_le_add_share (adic K 𝕜) (Y := Y) ⟨f.poly, size⟩ (.self f'.poly f'.nonempty) Set.finite_univ a.1 b.1 u m fun j _ x _ k => (e _ x).2 ((c j).kills k)

theorem le_count (h : ∀ a, IsRows (P a)) (h' : ∀ a, IsRows (Q a)) (c : ∀ a, Controls (fun i => Q a i * T i) (P a)) (Y) :
    (Config.ofRows K R' Q).count Y ≤ p * (Config.ofRows K R P).count Y + (1 - p) := by
  obtain ⟨𝕜, ⟨a, b⟩, u, m, s, e⟩ := (((f.eventually_count h Y).and (f'.eventually_count h' Y)).and (eventually_map t)).exists
  simpa only [a.2, b.2, s, one_mul] using
    Coordinates.portion_le_of_reflects (adic K 𝕜) (Y := Y) ⟨f.poly, size⟩ (.self f'.poly f'.nonempty) Set.finite_univ a.1 b.1 u m fun j _ x _ k => (c j).kills ((e _ x).1 k)

theorem span_le [Finite α] {P : Option α → ∀ i, Matrix (μ i) (ι i) Cl} {Q : Option α → ∀ i, Matrix (μ' i) (κ i) Cl} (pos : 0 < p) (h : ∀ a, IsRows (P a))
    (h' : ∀ a, IsRows (Q a)) (c : ∀ a, Controls (P (some a)) fun i => Q (some a) i * T i) (d : Controls (fun i => Q none i * T i) (P none)) (Y) :
    (Config.ofRows K R P).span Y ≤ (Config.ofRows K R' Q).span Y := by
  have z := (Config.ofRows K R' Q).countIn_span Y
  generalize (Config.ofRows K R' Q).span Y = Z at z
  obtain ⟨𝕜, ⟨⟨a, b⟩, a', b'⟩, u, m, -, e⟩ := ((((f.eventually_count h (·.elim Z Y)).and (f'.eventually_count h' (·.elim Z Y))).and
    ((f.eventually_count (fun a => h (some a)) Y).and (f'.eventually_count (fun a => h' (some a)) Y))).and (eventually_map t)).exists
  have k := Coordinates.portion_sub_le (adic K 𝕜) (Y := (·.elim Z Y)) ⟨f.poly, size⟩ (.self f'.poly f'.nonempty) Set.finite_univ a.1 b.1 u m
    (Set.subset_univ (some '' .univ)) (Set.forall_mem_image.2 fun j _ x _ k => (e _ x).2 ((c j).kills k))
    (by rintro (_ | j) - n x - k; exacts [d.kills ((e _ x).1 k), (n ⟨j, trivial, rfl⟩).elim])
  simp only [Coordinates.portion_image, Option.elim_some, ← a.2, ← b.2, ← a'.2, ← b'.2] at k
  refine Config.span_le.2 ((Config.countIn_mono _ _ le_top).antisymm ?_)
  rw [Config.countIn_top] at z ⊢
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_right (k.trans_eq (mul_eq_zero_of_right _ (sub_eq_zero.2 z.symm))) pos)

end SteinbergForms.Theta.Full
