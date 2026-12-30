import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.FrameIndependence
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.FullSystems.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Noether.Ingleton

namespace SteinbergRankThree.Descent.Noether
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Varieties.Stable Maass.Hulls Filter Topology

namespace IsSquare
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {S₀ S₁ S₂ W : Sys Ω} {Λ L : ℝ} (h : IsSquare k S₀ S₁ S₂ W)
include h

theorem rank_le : W.rank + S₀.rank ≤ S₁.rank + S₂.rank := by
  obtain ⟨C, P, Q, A, ⟨-, -, -, p, q⟩, rfl, rfl, rfl, rfl⟩ := h
  simp only [Sys.rank_sys]
  grw [← excess_submodular₄ P A Q A, sup_idem, inf_idem, excess_mono₃ (le_inf p q) le_rfl]

theorem «over» (o : S₀.Over k F) : W.Over k F := by
  obtain ⟨C, P, Q, A, ⟨-, p, q, l, -⟩, rfl, rfl, rfl, rfl⟩ := h
  rw [Sys.over_sys] at o ⊢
  exact ⟨Class.sup _ p q, o.2.1, o.2.2.trans_le (excess_mono₃ (le_sup_of_le_left l) le_rfl)⟩

theorem tilt_le (o : S₀.Over k F) (H : Height k F) (l : 0 ≤ Λ) : H.tilt W Λ ≤ H.tilt S₁ Λ + H.tilt S₂ Λ + Λ * (1 - S₀.rank / W.rank) := by
  obtain ⟨C, P, Q, A, ⟨-, p, q, lP, lQ⟩, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨-, a, pos⟩ := Sys.over_sys.1 o
  have p' : F (P ⊓ A) := F.inf (H.le p) a; have q' : F (Q ⊓ A) := F.inf (H.le q) a
  have r₁ := excess_mono₃ (le_sup_left (a := P) (b := Q)) (le_refl A); have r₂ := excess_mono₃ (le_sup_right (a := P) (b := Q)) (le_refl A)
  have p₁ := pos.trans_le (excess_mono₃ lP le_rfl); have p₂ := pos.trans_le (excess_mono₃ lQ le_rfl); have w := p₁.trans_le r₁
  have near : dist ((P ⊔ Q) ⊓ A) (P ⊓ A ⊔ Q ⊓ A) ≤ exc (P ⊔ Q) A - exc C A := by
    have r := excess_mono₃ (le_inf lP lQ) (le_refl A)
    have le : P ⊓ A ⊔ Q ⊓ A ≤ (P ⊔ Q) ⊓ A := by apply sup_le <;> gcongr <;> simp
    rw [dist_eq_rk, sup_eq_left.2 le, inf_eq_right.2 le]
    simp only [exc] at *
    linarith [rk_sup_add_inf P A, rk_sup_add_inf Q A, rk_sup_add_inf P Q, rk_sup_add_inf (P ⊔ Q) A, rk_sup_add_inf (P ⊓ Q) A,
      inf_inf_distrib_right P Q A ▸ rk_sup_add_inf (P ⊓ A) (Q ⊓ A)]
  have e {N : Ω.Sub Unit} (n : k N) : H.tilt (sys N A) Λ = tiltHt Λ (H.emb (N ⊓ A)) / exc N A := by rw [H.tilt_sys (H.le n) a, H.emb.map_inf (H.le n) a]
  rw [e p, e q, e (Class.sup _ p q), Sys.rank_sys, Sys.rank_sys]
  grw [tiltHt_le_add l _ (H.emb (P ⊓ A ⊔ Q ⊓ A)), H.emb.dist_eq (F.inf (H.le (Class.sup _ p q)) a) (Class.sup _ p' q'), near, H.emb.map_sup p' q', tiltHt_sup_le l,
    add_div, add_div, div_le_div_of_nonneg_left (tiltHt_nonneg l _) p₁ r₁, div_le_div_of_nonneg_left (tiltHt_nonneg l _) p₂ r₂, mul_div_assoc, sub_div, div_self w.ne']

theorem exists_meet [Complete Ω] (pos : 0 < L) : ∃ J : Sys Ω, S₀.IsSub k J ∧ J.IsSub k W ∧ ∀ Λ, 0 ≤ Λ →
    S₁.raw k Λ + S₂.raw k Λ + W.raw k Λ ≤ J.raw k Λ + 2 * W.raw k L + 3 * Λ * (W.raw k L / L) ∧ ∀ M : Sys Ω, k M.source →
      (W * M).raw k Λ + (J * M).raw k Λ ≤ (S₁ * M).raw k Λ + (S₂ * M).raw k Λ + Λ * (W.raw k L / L * M.rank) := by
  obtain ⟨C, P, Q, A, ⟨c, p, q, lP, lQ⟩, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨K, j⟩ : ∃ K, IsMinimiser k L (P ⊔ Q) A K := ⟨_, isMinimiser (Class.sup _ p q) pos.le _⟩
  have small := (le_div_iff₀' pos).2 j.mul_share_le
  have q' : k (Q ⊔ K) := Class.sup _ q j.mem
  refine ⟨sys (P ⊓ (Q ⊔ K)) A, Sys.isSub_sys c (by order) A, Sys.isSub_sys (k.inf p q') (by order) A, fun Λ l => ⟨?_, fun M m => ?_⟩⟩ <;>
    simp only [Sys.raw_sys_eq_unnormalisedHull]
  · grw [← small]
    have e : exc (P ⊔ Q) (P ⊓ (Q ⊔ K) ⊔ K) + exc P K + exc Q K = 2 * exc (P ⊔ Q) K := by
      have a := rk_sup_add_inf (P ⊓ (Q ⊔ K)) K
      rw [show P ⊓ (Q ⊔ K) ⊓ K = P ⊓ K by order] at a
      simp only [exc, show P ⊔ Q ⊔ (P ⊓ (Q ⊔ K) ⊔ K) = P ⊔ Q ⊔ K by order]
      linarith [sup_assoc P Q K ▸ rk_sup_add_inf P (Q ⊔ K), rk_sup_add_inf P K]
    grw [rawHull_le_add_excess l (P ⊔ Q) (P ⊓ (Q ⊔ K) ⊔ K), unnormalisedHull_sup_le l, unnormalisedHull_le_mul j.mem l, rawHull_le (N := P) l j.mem, rawHull_le (N := Q) l j.mem]
    linarith [j.corank_le_unnormalisedHull]
  · have a := (IsSquare.mul_left ⟨_, _, _, A, ⟨k.inf p q', p, q', inf_le_left, inf_le_right⟩, rfl, rfl, rfl, rfl⟩ m).raw_add_raw_le l
    have b := (IsSquare.mul_left ⟨_, _, _, A, ⟨Class.bot _, q, j.mem, bot_le, bot_le⟩, rfl, rfl, rfl, rfl⟩ m).raw_add_raw_le l
    have c := (sys K A * M).raw_le_mul_rank (Sys.source_mem_mul (Sys.source_mem_sys.2 j.mem) m) l
    simp only [mul_comm M, Sys.rank_mul, Sys.rank_sys, ← sup_assoc, sup_eq_left.2 j.le] at a b c
    have := M.rank_nonneg
    grw [← small]
    linarith [(sys ⊥ A * M).unnormalised_nonneg (k := k) l]

end IsSquare

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {S₀ S₁ S₂ W X Y O : ∀ n, Sys (Ω n)} {Λ Λ' D : ℝ} {κ : I → ℝ}

variable (𝓕) in
structure Gen (X W : ∀ n, Sys (Ω n)) : Prop extends Alike 𝓕 X W where
  sub : ∀ᶠ n in 𝓕.𝒰, (X n).IsSub (𝓕.const n) (W n)

theorem Alike.symm (a : Alike 𝓕 X W) : Alike 𝓕 W X := ⟨a.right, a.left, by simpa using a.share.inv₀⟩

theorem Alike.trans (a : Alike 𝓕 X Y) (b : Alike 𝓕 Y W) : Alike 𝓕 X W :=
  ⟨a.left, b.right, (mul_one (1 : ℝ) ▸ a.share.mul b.share).congr' (a.right.mono fun _ y => div_mul_div_cancel₀ y.pos.ne')⟩

theorem Alike.between (a : Alike 𝓕 X W) (h : ∀ᶠ n in 𝓕.𝒰, (X n).IsSub (𝓕.const n) (Y n) ∧ (Y n).IsSub (𝓕.const n) (W n)) : Gen 𝓕 X Y ∧ Gen 𝓕 Y W := by
  suffices b : Alike 𝓕 Y W from ⟨⟨a.trans b.symm, h.mono fun _ => And.left⟩, b, h.mono fun _ => And.right⟩
  refine ⟨?_, a.right, tendsto_of_tendsto_of_tendsto_of_le_of_le' a.share (Alike.refl a.right).share ?_ ?_⟩ <;> filter_upwards [h, a.left, a.right] with n h s w
  exacts [h.2.over w (s.pos.trans_le h.1.rank_le), div_le_div_of_nonneg_right h.1.rank_le w.pos.le, div_le_div_of_nonneg_right h.2.rank_le w.pos.le]

theorem Gen.mul_left (g : Gen 𝓕 X W) (y : 𝓕.Over Y) : Gen 𝓕 (Y * X) (Y * W) :=
  ⟨(Alike.refl y).mul g.1, by filter_upwards [g.sub, y] with n s y using s.mul_left y.source⟩

theorem Gen.incl (g : Gen 𝓕 X W) : 𝓕.Incl X W := fun ε e => by
  filter_upwards [g.sub, g.right, g.share.eventually_const_le (sub_lt_self 1 e)] with n ⟨C, N, A, _, l, x, w⟩ o h
  rw [le_div_iff₀ o.pos] at h
  simp only [← x, ← w, Sys.rank_sys] at h ⊢
  exact Sys.incl_sys l (by simpa using mul_nonneg e.le (exc_nonneg N A)) (by linarith)

theorem Square.of_sides (h : ∀ᶠ n in 𝓕.𝒰, IsSquare (𝓕.const n) (S₀ n) (S₁ n) (S₂ n) (W n)) (a : Alike 𝓕 S₀ S₁) (b : Alike 𝓕 S₀ S₂) :
    Square 𝓕 S₀ S₁ S₂ W := by
  have r := (Alike.refl a.left).share
  refine ⟨.symm ⟨?_, a.left, tendsto_of_tendsto_of_tendsto_of_le_of_le' r (add_sub_cancel_right (1 : ℝ) 1 ▸ (a.symm.share.add b.symm.share).sub r) ?_ ?_⟩, h⟩ <;>
    filter_upwards [h, a.left] with n h s
  · exact h.over s
  · exact div_le_div_of_nonneg_right (h.isSub.1.trans h.isSub.2).rank_le s.pos.le
  · simpa only [add_div, sub_div] using div_le_div_of_nonneg_right (le_sub_iff_add_le.2 h.rank_le) s.pos.le

theorem Square.rational (h : Square 𝓕 S₀ S₁ S₂ W) (a : 𝓕.Rational S₁) (b : 𝓕.Rational S₂) : 𝓕.Rational W := by
  refine (h.bot.right.rational (a := fun i => 𝓕.deg S₁ i + 𝓕.deg S₂ i) fun i Λ => ?_).1
  have l := Λ.cast_nonneg (α := ℝ)
  refine (le_of_tendsto_of_tendsto (h.bot.right.tendsto_tilt i l) (((a.over.tendsto_tilt i l).add (b.over.tendsto_tilt i l)).add
    ((h.bot.share.const_sub 1).const_mul (Λ : ℝ))) ?_).trans (by linarith [a.tilt_le i Λ, b.tilt_le i Λ])
  filter_upwards [h.terms, h.bot.left] with n h o
  have u := 𝓕.unit_pos n
  exact (div_le_div_of_nonneg_right (h.tilt_le o _ (by positivity)) u.le).trans_eq (by field_simp)

variable [∀ n, Complete (Ω n)]

theorem Gen.hull_le (g : Gen 𝓕 X W) (l : 0 ≤ Λ) : 𝓕.hull X Λ ≤ 𝓕.hull W Λ := (g.incl.covers g.left g.right).hull_le g.right g.left l

theorem hull_mul_base (o : 𝓕.Box O 0) (x : 𝓕.Over X) (l : 0 ≤ Λ) : 𝓕.hull (X * O) Λ = 𝓕.hull X Λ := by
  rw [← hullOver_univ x l, ← hullOver_univ (x.mul o.even.over) l, hullOver_mul_eq x o.even.rational (by simp [o.even.deg_eq]) l]

theorem exists_dim (x : 𝓕.Over X) (h : ∀ Λ, 0 ≤ Λ → 𝓕.hull X Λ ≤ D) : ∃ D, Tendsto (𝓕.hull X) atTop (𝓝 D) ∧ ∀ Λ, 0 ≤ Λ → 𝓕.hull X Λ ≤ D := by
  have b : BddAbove (Set.range fun Λ : ℝ => 𝓕.hull X (max Λ 0)) := ⟨D, Set.forall_mem_range.2 fun _ => h _ (by simp)⟩
  exact ⟨_, (tendsto_atTop_ciSup (fun _ _ l => hull_mono x (by simp) (by gcongr)) b).congr' ((eventually_ge_atTop 0).mono fun _ l => by simp [l]),
    fun Λ l => by simpa [l] using le_ciSup b Λ⟩

theorem exists_base {α : Type} [Countable α] {X : α → ∀ n, Sys (Ω n)} (x : ∀ j, 𝓕.Over (X j)) (w : 𝓕.Over W) (l : 0 ≤ Λ) :
    ∃ O κ, 𝓕.Box O 0 ∧ (∀ n, 0 < κ n) ∧ 𝓕.Absorbed (O * W) κ ∧ ∀ j, 𝓕.hullIn (O * X j) κ Λ = 𝓕.hull (X j) Λ := by
  let f : Filter 𝓕.Pad := (⨅ i, comap (·.width i) (𝓝 0)) ⊓ ⨅ j, comap (fun T => 𝓕.hullIn (T.sys * X j) T.κ Λ) (𝓝 (𝓕.hull (X j) Λ))
  have le : 𝓕.late .univ ≤ f := le_inf (le_iInf fun i => (tendsto_width_free (Finset.mem_univ i)).le_comap)
    (le_iInf fun j => by simpa only [Pad.unit_univ, hullOver_univ (x j) l] using (tendsto_hullOver .univ (x j) l).le_comap)
  obtain ⟨T, h, ab⟩ := exists_seq_forall_of_frequently ((eventually_absorbed_sys_mul .univ w).frequently.filter_mono le)
  simp only [f, tendsto_inf, tendsto_iInf, tendsto_comap_iff] at h
  obtain ⟨k, o, ab, lim⟩ := ((box_diag (b := 0) (.of_forall fun m => (T m).box) h.1).and ((absorbed_diag ab fun _ => Pad.κ_pos _).and
    (eventually_countable_forall.2 fun j => tendsto_diag (fun m => tendsto_hullIn ((T m).over.mul (x j)) (T m).κ_pos l) (h.2 j)))).exists
  exact ⟨_, _, o, fun n => (T (k n)).κ_pos n, ab, fun j => 𝓕.lim_eq (lim j)⟩

theorem Square.hullIn_le (h : Square 𝓕 S₀ S₁ S₂ W) (a : 𝓕.Rational S₁) (b : 𝓕.Rational S₂) (x : Full 𝓕 S₀) (le : 𝓕.cls S₁ + 𝓕.cls S₂ ≼ 𝓕.cls W + 𝓕.cls S₀)
    (ab : 𝓕.Absorbed W κ) (p : ∀ n, 0 < κ n) (dim : ∀ Λ, 0 ≤ Λ → 𝓕.hull W Λ ≤ D) (l : 0 ≤ Λ) :
    𝓕.hullIn S₁ κ Λ + 𝓕.hullIn S₂ κ Λ + 𝓕.hullIn W κ Λ ≤ 𝓕.vol (𝓕.cls S₀) + 2 * D := by
  have w := h.rational a b
  refine Degree.le_of_small (fun ε => 𝓕.vol (𝓕.cls S₀) + 2 * (D + ε)) fun ε e => ?_
  obtain ⟨L, pos, top, low⟩ := (slow_pos.and (slow_tendsto.and (slow_of_eventually (.of_forall fun m : ℕ =>
    (tendsto_hullIn w.over p m.cast_nonneg).eventually_le_const (lt_add_of_le_of_pos (ab.hullIn_le_of_hull p w.over dim m.cast_nonneg) e))))).exists
  replace pos (n) : (0 : ℝ) < L n := mod_cast pos n
  replace low : ∀ᶠ n in 𝓕.𝒰, (W n).raw (𝓕.const n) (L n * κ n) ≤ (W n).rank * ((D + ε) * κ n) := by
    filter_upwards [low, w.over] with n low o
    exact o.raw_eq_rank_mul_hull _ ▸ mul_le_mul_of_nonneg_left ((div_le_iff₀ (p n)).1 low) o.pos.le
  have zero : Tendsto (fun n => (D + ε) / L n) 𝓕.𝒰 (𝓝 0) := (tendsto_natCast_atTop_atTop.comp top).const_div_atTop _
  obtain ⟨J, j⟩ := Filter.skolem.1 (h.terms.mono fun n h => h.exists_meet (mul_pos (pos n) (p n)))
  obtain ⟨lo, hi⟩ := h.bot.between (j.mono fun _ j => ⟨j.1, j.2.1⟩)
  have r := hi.incl.rational hi.left w
  have out : 𝓕.PositivePartCoversNegativePart .univ ![1, 1, -1, -1] ![S₁, S₂, W, J] := by
    refine ⟨by simp [Fin.sum_univ_four], fun η z => ?_⟩
    filter_upwards [j, low, h.terms, a.over, b.over, w.over, r.over, (zero.add (hi.share.const_sub 1)).eventually_le_const (u := η) (by simpa)]
      with n j low h a b w r small M m Λ l
    have key := (j.2.2 Λ l).2 M m.source
    have := m.pos; have := w.pos; have := pos n; have := p n
    have z (X : Sys (Ω n)) := X.hull_nonneg (k := 𝓕.const n) l
    grw [low, (w.top.mul m).raw_eq_rank_mul_hull, (r.top.mul m).raw_eq_rank_mul_hull, (a.top.mul m).raw_eq_rank_mul_hull, (b.top.mul m).raw_eq_rank_mul_hull] at key
    simp only [Sys.rank_mul, show (W n).rank * ((D + ε) * κ n) / (L n * κ n) = (W n).rank * ((D + ε) / L n) by field_simp] at key
    have small := mul_le_mul_of_nonneg_left small w.pos.le
    rw [mul_add, mul_sub, mul_div_cancel₀ _ w.pos.ne'] at small
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    refine le_of_mul_le_mul_left ?_ (mul_pos w.pos m.pos)
    linarith [mul_le_mul_of_nonneg_right h.isSub.2.rank_le (mul_nonneg m.pos.le (z (S₁ n * M))),
      mul_le_mul_of_nonneg_right h.symm.isSub.2.rank_le (mul_nonneg m.pos.le (z (S₂ n * M))), mul_le_mul_of_nonneg_right small (mul_nonneg m.pos.le l),
      mul_le_mul_of_nonneg_right j.2.1.rank_le (mul_nonneg m.pos.le (sub_nonneg.2 ((r.top.mul m).hull_le l)))]
  have out := out.nonneg fun i _ => by fin_cases i <;> assumption
  have cls : 𝓕.cls J ≼ 𝓕.cls S₀ := (le.add (.of_le out)).congr (by simp only [Fin.sum_univ_four, Matrix.cons_val]; module)
  obtain ⟨full, vol⟩ := full_of_hull r x.pos (Full.vol_mono (.cls _) (.cls _) cls) (by simpa [x.hull x.pos.le] using lo.hull_le x.pos.le)
  have few := (ab.incl p w.over r.over hi.incl).hullIn_le_of_hull p r.over (fun _ l => (full.hull l).trans_le (min_le_left ..)) l
  have t {X} (a : Alike 𝓕 X W) := a.share.mul (tendsto_hullIn a.left p l)
  have := le_of_tendsto_of_tendsto (((t h.side).add (t h.symm.side)).add (t h.top)) (((t hi.1).add_const (2 * (D + ε))).add (zero.const_mul (3 * Λ))) <| by
    filter_upwards [j, low, a.over, b.over, w.over, r.over] with n j low a b w r
    have key := (j.2.2 _ (mul_nonneg l (p n).le)).1
    have := w.pos; have := pos n; have := p n
    grw [low, a.raw_eq_rank_mul_hull, b.raw_eq_rank_mul_hull, w.raw_eq_rank_mul_hull, r.raw_eq_rank_mul_hull] at key
    refine le_of_mul_le_mul_left ?_ (mul_pos w.pos (p n))
    convert key using 1 <;> field_simp
  linarith

theorem Square.exists_le_dim (h : Square 𝓕 S₀ S₁ S₁ W) (a : Full 𝓕 S₁) (x : Full 𝓕 S₀) (le : 𝓕.cls S₁ + 𝓕.cls S₁ ≼ 𝓕.cls W + 𝓕.cls S₀) :
    ∃ D, Tendsto (𝓕.hull W) atTop (𝓝 D) ∧ 2 * 𝓕.vol (𝓕.cls S₁) ≤ 𝓕.vol (𝓕.cls S₀) + D := by
  have s := a.rational
  have w := h.rational s s
  obtain ⟨D, lim, dim⟩ := exists_dim (D := 2 * 𝓕.vol (𝓕.cls S₁)) w.over fun Λ l => by
    linarith [h.hull_le l, hull_nonneg h.bot.left l, (a.hull l).trans_le (min_le_left ..)]
  suffices D ≤ 𝓕.vol (𝓕.cls S₀) + 2 * D - 2 * 𝓕.vol (𝓕.cls S₁) from ⟨D, lim, by linarith⟩
  refine le_of_tendsto lim ((eventually_ge_atTop (𝓕.vol (𝓕.cls S₁))).mono fun Λ high => ?_)
  have l := a.pos.le.trans high
  obtain ⟨O, κ, o, p, ab, e⟩ := exists_base (X := ![S₁, W]) (by simp [s.over, w.over]) w.over l
  have r := o.even.rational
  have := (h.mul_left r.over).hullIn_le (D := D) (r.mul s) (r.mul s) (mul_comm O _ ▸ x.mul_box o)
    (le.congr (by rw [cls_mul r s, cls_mul r w, cls_mul r x.rational]; module)) ab p (fun Λ l => by rw [mul_comm, hull_mul_base o w.over l]; exact dim Λ l) l
  simp only [Fin.forall_fin_two, Matrix.cons_val, a.hull l, min_eq_left high] at e
  rw [cls_mul r x.rational, cls_eq_zero (congrFun o.even.deg_eq), zero_add] at this
  linarith

end SteinbergRankThree.Descent.Noether
