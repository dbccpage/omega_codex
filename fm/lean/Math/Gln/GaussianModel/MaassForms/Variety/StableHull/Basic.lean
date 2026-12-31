import Gln.GaussianModel.MaassForms.Variety.StableHull.Main

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y K V Z : ∀ n, Sys (Ω n)} {N A A' B C : ∀ n, (Ω n).Sub Unit} {a b : ι → ℝ} {κ : I → ℝ} {c ε σ θ u Λ Λ' D : ℝ} {i : ι}

open Stable

theorem hullAt_le_hull_mul (𝓕 : Varieties Ω ι) (e : 0 < ε) : ∃ δ > 0, ∀ {X V a b Λ}, 𝓕.Over X → 𝓕.Box V a →
    (∀ i, 0 < b i ∧ b i ≤ δ * a i) → 0 ≤ Λ → 𝓕.hullAt X b Λ ≤ 𝓕.hull (X * V) Λ + ε * Λ := by
  classical
  refine (hullAt_le_hullIn 𝓕 e).imp fun δ ⟨d, h⟩ => ⟨d, fun {X V a b Λ} x v w l => ?_⟩
  have o := x.mul v.even.over
  rw [← hullOver_univ o l]
  refine ge_of_tendsto ((tendsto_hullOver .univ o l).add_const _) ((eventually_absorbed_sys_mul _ v.even.over).mono fun T ab => ?_)
  rw [T.unit_univ, mul_comm X, ← mul_assoc]
  exact h x (T.isPad_mul v ab) (fun i => ⟨(w i).1, (w i).2.trans (by gcongr; exact le_add_of_nonneg_left (T.width_pos i).le)⟩) l

theorem Stable.abs_hull_sub_le {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {N A A' : Ω.Sub Unit} {M : Sys Ω} (n : k N) (m : M.Over k F) (l : 0 ≤ Λ) :
    exc N A * |(sys N A' * M).hull k Λ - (sys N A * M).hull k Λ| ≤ Λ * dist (N ⊓ A) (N ⊓ A') := by
  have h (A A') : exc N A * (sys N A * M).hull k Λ ≤ exc N A' * (sys N A' * M).hull k Λ + Λ * exc (N ⊓ A') A := by
    have := m.pos
    grw [Sys.excess_mul_hull_mul n m l, Sys.excess_mul_hull_mul n m l, Sys.mul_le_add_inf n m.source l A A']
    exact le_of_eq (by field)
  have lo := Sys.hull_nonneg (X := sys N A' * M) (k := k) l
  have hi := Sys.hull_le (X := sys N A' * M) (Sys.source_mem_mul (by simpa) m.source) l
  have := exc_nonneg (N ⊓ A) A'
  have := exc_nonneg (N ⊓ A') A
  rw [Hulls.dist_inf_eq]
  obtain e | e := abs_choice ((sys N A' * M).hull k Λ - (sys N A * M).hull k Λ) <;> rw [e]
  · linear_combination h A' A + (sys N A' * M).hull k Λ * Hulls.excess_le_add_inf₂ N A A' + exc (N ⊓ A') A * hi
  · linear_combination h A A' + (sys N A' * M).hull k Λ * Hulls.excess_le_add_inf₂ N A' A + exc (N ⊓ A) A' * hi

theorem Stable.piece_of_quotient (x : 𝓕.Over fun n => sys (N n) (A n)) (f : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (B n))
    (share : Tendsto (fun n => exc (N n) (A n ⊔ B n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ)) :
    Piece 𝓕 (fun n => sys (N n) (A n ⊔ B n)) (fun n => exc (N n) (A n ⊔ B n) / exc (N n) (A n)) σ := by
  refine ⟨share, ?_⟩
  filter_upwards [x, f] with n x f
  rw [Sys.over_sys] at x ⊢
  exact (exc_nonneg (N n) (A n ⊔ B n)).eq_or_lt'.imp (by rw [·, zero_div]) fun p => ⟨x.1, Class.sup _ x.2.1 f, p⟩

variable [DecidableEq ι] {s : Finset ι}

theorem hullOver_pieces (x : 𝓕.Over fun n => sys (N n) (A n)) (c : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (C n) ∧ C n ≤ N n)
    (share : Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ)) (l : 0 ≤ Λ) :
    σ * 𝓕.hullOver s (fun n => sys (C n) (A n)) Λ + (1 - σ) * 𝓕.hullOver s (fun n => sys (N n) (A n ⊔ C n)) Λ ≤
      𝓕.hullOver s (fun n => sys (N n) (A n)) Λ := by
  have p := piece_of_sub (σ := σ) x (c.mono fun n c => Sys.isSub_sys c.1 c.2 (A n)) (by simpa)
  have q := piece_of_quotient x (c.mono fun n c => (𝓕.term n).le c.1) ((share.const_sub 1).congr' (by
    filter_upwards [x, c] with n x c; rw [Hulls.exc_sup_eq_sub_of_le c.2, one_sub_div (Sys.over_sys.1 x).2.2.ne']))
  refine le_of_tendsto_of_tendsto ((p.tendsto_curry s l).add (q.tendsto_curry s l))
    (tendsto_curry_hullOver s x (.of_forall fun _ => l) tendsto_const_nhds) (eventually_curry_iff.2 (.of_forall fun T => ?_))
  filter_upwards [x, c, T.over] with n x c t
  have u := T.unit_pos s n
  have ⟨k, _, r⟩ := Sys.over_sys.1 x
  simp only [mul_comm (T.sys n), Sys.rank_sys]
  linear_combination (norm := (apply le_of_eq; field)) Sys.hull_mul_add_quot c.1 k t (mul_nonneg l u.le) c.2 (A n) / (exc (N n) (A n) * T.unit s n)

theorem hullOver_quotient (x : 𝓕.Over fun n => sys (N n) (A n)) (f : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (B n))
    (share : Tendsto (fun n => exc (N n) (A n ⊔ B n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ)) (l : 0 ≤ Λ) :
    σ * (Λ - 𝓕.hullOver s (fun n => sys (N n) (A n ⊔ B n)) Λ) ≤ Λ - 𝓕.hullOver s (fun n => sys (N n) (A n)) Λ := by
  rw [mul_sub]
  refine le_of_tendsto_of_tendsto (((tendsto_term s share).mul_const Λ).sub ((piece_of_quotient x f share).tendsto_curry s l))
    ((tendsto_curry_hullOver s x (.of_forall fun _ => l) tendsto_const_nhds).const_sub Λ) (eventually_curry_iff.2 (.of_forall fun T => ?_))
  filter_upwards [x, T.over] with n x t
  have u := T.unit_pos s n
  have ⟨k, _, r⟩ := Sys.over_sys.1 x
  simp only [mul_comm (T.sys n)]
  linear_combination (norm := (apply le_of_eq; field))
    Sys.deficit_mul_quot k t (mul_nonneg l u.le) (le_sup_left : A n ≤ A n ⊔ B n) / (exc (N n) (A n) * T.unit s n)

theorem hullOver_tail (x : 𝓕.Over X) (k : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (X n))
    (share : Tendsto (fun n => (K n).rank / (X n).rank) 𝓕.𝒰 (𝓝 σ)) (l : 0 ≤ Λ) (l' : Λ ≤ Λ') :
    σ * (𝓕.hullOver s K Λ' - 𝓕.hullOver s K Λ) ≤ 𝓕.hullOver s X Λ' - 𝓕.hullOver s X Λ := by
  have p := piece_of_sub x k share
  have t {Λ} (l : 0 ≤ Λ) := tendsto_curry_hullOver s x (.of_forall fun _ => l) tendsto_const_nhds
  rw [mul_sub]
  refine le_of_tendsto_of_tendsto ((p.tendsto_curry s (l.trans l')).sub (p.tendsto_curry s l)) ((t (l.trans l')).sub (t l))
    (eventually_curry_iff.2 (.of_forall fun T => ?_))
  filter_upwards [x, k, T.over] with n x k t
  have u := T.unit_pos s n
  have := x.pos
  have := t.pos
  have k := k.mul_left t.source
  have h := k.unnormalisedHull_sub_le (t.mul x).source (mul_nonneg l u.le) (mul_le_mul_of_nonneg_right l' u.le)
  simp only [(t.mul x).raw_eq_rank_mul_hull, ← Sys.rank_mul_hull k.source (mul_nonneg l u.le), ← Sys.rank_mul_hull k.source (mul_nonneg (l.trans l') u.le), Sys.rank_mul] at h
  linear_combination (norm := (apply le_of_eq; field)) h / ((T.sys n).rank * (X n).rank * T.unit s n)

theorem hullOver_move (x : 𝓕.Over fun n => sys (N n) (A n)) (y : 𝓕.Over fun n => sys (N n) (A' n))
    (move : ∀ᶠ n in 𝓕.𝒰, dist (N n ⊓ A n) (N n ⊓ A' n) ≤ θ * exc (N n) (A n)) (l : 0 ≤ Λ) :
    |𝓕.hullOver s (fun n => sys (N n) (A' n)) Λ - 𝓕.hullOver s (fun n => sys (N n) (A n)) Λ| ≤ 2 * θ * Λ := by
  have t {X} (x : 𝓕.Over X) := tendsto_curry_hullOver s x (.of_forall fun _ => l) tendsto_const_nhds
  refine le_of_tendsto ((t y).sub (t x)).abs (eventually_curry_iff.2 (.of_forall fun T => ?_))
  filter_upwards [x, move, T.over] with n x m t
  have u := T.unit_pos s n
  have ⟨k, _, r⟩ := Sys.over_sys.1 x
  simp only [mul_comm (T.sys n), ← sub_div, abs_div, abs_of_pos u, div_le_iff₀ u]
  refine le_of_mul_le_mul_left ?_ r
  linear_combination abs_hull_sub_le (A := A n) (A' := A' n) k t (mul_nonneg l u.le) + Λ * T.unit s n * (m + dist_nonneg.trans m)

theorem hullOver_mix {α : Type} [Fintype α] {Y : α → ∀ n, Sys (Ω n)} {p : I → α → ℝ} {q : α → ℝ} (y : ∀ j, 𝓕.Over (Y j))
    (h : ∀ᶠ n in 𝓕.𝒰, (X n).IsMix (𝓕.const n) (p n) (Y · n)) (t : Tendsto p 𝓕.𝒰 (𝓝 q)) (l : 0 ≤ Λ) :
    𝓕.hullOver s X Λ = ∑ j, q j * 𝓕.hullOver s (Y j) Λ := by
  have x : 𝓕.Over X := by filter_upwards [h, eventually_all.2 y] with n h using h.over (𝓕.term n).le
  refine tendsto_nhds_unique ((tendsto_hullOver s x l).congr fun T => ?_) (tendsto_finsetSum _ fun j _ => (tendsto_hullOver s (y j) l).const_mul _)
  exact hullIn_mix (h.mono fun n h => h.mul_left (T.sys n)) (fun j => T.over.mul (y j)) (tendsto_pi_nhds.1 t) (T.unit_pos s) l

structure Pad.IsMinimiserWithShare (T : 𝓕.Pad) (s : Finset ι) (X K : ∀ n, Sys (Ω n)) (Λ σ : ℝ) : Prop where
  isSub : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (T.sys n * X n)
  le : ∀ᶠ n in 𝓕.𝒰, (T.sys n * X n).size - (K n).size + Λ * T.unit s n * (K n).rank ≤
    (T.sys n * X n).rank * (T.sys n * X n).hull (𝓕.const n) (Λ * T.unit s n)
  share : Tendsto (fun n => (K n).rank / (T.sys n * X n).rank) 𝓕.𝒰 (𝓝 σ)

theorem Pad.exists_minimises (T : 𝓕.Pad) (s) (x : 𝓕.Over X) (l : 0 ≤ Λ) : ∃ K σ, T.IsMinimiserWithShare s X K Λ σ := by
  obtain ⟨K, k⟩ := Filter.skolem.1 (Eventually.mono (T.over.mul x) fun n o => Sys.exists_minimiser o.source (mul_nonneg l (T.unit_pos s n).le))
  refine ⟨K, _, k.mono fun _ h => h.1, ?_, 𝓕.tendsto_lim (a := 0) (b := 1) (k.mono fun n h =>
    ⟨div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _), div_le_one_of_le₀ h.1.rank_le (Sys.rank_nonneg _)⟩)⟩
  filter_upwards [k, T.over.mul x] with n k o using (k.2.1.symm.trans (o.raw_eq_rank_mul_hull _)).le

theorem Pad.IsMinimiserWithShare.hullOver_le {T : 𝓕.Pad} (k : T.IsMinimiserWithShare s X K Λ σ) (x : 𝓕.Over X) (l : 0 ≤ Λ) (l' : 0 ≤ u) :
    𝓕.hullOver s X u ≤ σ * 𝓕.hullOver s K u + (𝓕.hullIn (T.sys * X) (T.unit s) Λ - σ * Λ) := le_of_forall_pos_le_add fun ε e => by
  rw [add_assoc]
  refine T.hullOver_le_sub x l' ?_ k.share
  filter_upwards [k.isSub, k.le, T.over.mul x,
    ((tendsto_hullIn (T.over.mul x) (T.unit_pos s) l).sub (k.share.mul_const Λ)).eventually_le_const (lt_add_of_pos_right _ e)] with n k le o h
  have := T.unit_pos s n
  have : 0 < (T.sys n * X n).rank := o.pos
  rw [Pi.mul_apply] at h
  exact ⟨k, by linear_combination (norm := (apply le_of_eq; field)) le + T.unit s n * (T.sys n * X n).rank * h⟩

theorem Pad.IsMinimiserWithShare.deficit_le {T : 𝓕.Pad} (k : T.IsMinimiserWithShare s X K Λ σ) (x : 𝓕.Over X) (l : 0 ≤ Λ) :
    σ * (Λ - 𝓕.hullOver s K Λ) ≤ 𝓕.hullIn (T.sys * X) (T.unit s) Λ - 𝓕.hullOver s X Λ := by
  linear_combination k.hullOver_le x l l

theorem Pad.IsMinimiserWithShare.deficit_add_le {T : 𝓕.Pad} (k : T.IsMinimiserWithShare s X K Λ σ) (x : 𝓕.Over X) (l : 0 ≤ Λ) (l' : 0 ≤ u) :
    σ * (u - 𝓕.hullOver s K u) + (u - Λ) * (1 - σ) ≤ u - 𝓕.hullOver s X u := by
  linear_combination k.hullOver_le x l l' + hullIn_le (T.over.mul x) (T.unit_pos s) l

omit [∀ n, Complete (Ω n)] in
theorem dimOver_congr (h : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.dimOver s X = 𝓕.dimOver s Y := by rw [dimOver, dimOver, hullOver_congr h]

theorem dimOver_univ (x : 𝓕.Over X) : 𝓕.dimOver .univ X = 𝓕.dim X := iSup_congr fun m : ℕ => hullOver_univ x m.cast_nonneg
theorem dimOver_nonneg (x : 𝓕.Over X) : 0 ≤ 𝓕.dimOver s X := Real.iSup_nonneg fun m : ℕ => hullOver_nonneg x m.cast_nonneg

theorem dimOver_mul_eq (x : 𝓕.Over X) (z : 𝓕.Rational Z) (d : ∀ i ∈ s, 𝓕.deg Z i = 0) : 𝓕.dimOver s (X * Z) = 𝓕.dimOver s X :=
  iSup_congr fun m : ℕ => hullOver_mul_eq x z d m.cast_nonneg

theorem Box.dimOver_eq (v : 𝓕.Box V a) : 𝓕.dimOver s V = ∏ i ∈ s, a i := by
  rw [← (Incl.refl v.even.over).hullOver_eq v.even.over v.even le_rfl, v.hullOver_eq (Finset.prod_nonneg fun i _ => v.even.nonneg i), min_self]

theorem dimOver_empty (x : 𝓕.Rational X) : 𝓕.dimOver ∅ X = 1 := by
  simpa [Box.one.dimOver_eq] using dimOver_mul_eq (s := ∅) .one x (by simp)

theorem Incl.dimOver_le (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Even Y a) : 𝓕.dimOver s X ≤ ∏ i ∈ s, a i :=
  (h.hullOver_eq x y le_rfl).ge.trans (price_hullOver_le_of_nonneg x (Finset.prod_nonneg fun i _ => y.nonneg i))

theorem Bounded.hullOver_eq (x : 𝓕.Bounded X) (s) : ∀ᶠ Λ in atTop, 𝓕.hullOver s X Λ = 𝓕.dimOver s X :=
  let ⟨o, _, _, e, h⟩ := x; (eventually_ge_atTop _).mono fun _ => h.hullOver_eq o e

theorem Bounded.hullOver_le (x : 𝓕.Bounded X) (l : 0 ≤ Λ) : 𝓕.hullOver s X Λ ≤ 𝓕.dimOver s X :=
  let ⟨_, e, le⟩ := ((x.hullOver_eq s).and (eventually_ge_atTop Λ)).exists; (hullOver_mono x.over l le).trans_eq e

theorem Covers.dimOver_le (h : 𝓕.Covers X Y) (x : 𝓕.Bounded X) (y : 𝓕.Over Y) : 𝓕.dimOver s Y ≤ 𝓕.dimOver s X :=
  ciSup_le fun m : ℕ => (h.hullOver_le x.over y m.cast_nonneg).trans (x.hullOver_le m.cast_nonneg)

theorem dimOver_le_mul (x : 𝓕.Bounded X) (y : 𝓕.Bounded Y) : 𝓕.dimOver s X ≤ 𝓕.dimOver s (X * Y) :=
  (covers_mul x.over y.over).dimOver_le (x.mul y) x.over

theorem Bounded.late (x : 𝓕.Bounded X) (s) : ∀ᶠ Λ in atTop, ∀ᶠ T : 𝓕.Pad in 𝓕.late s, ∀ Λ' ≥ Λ,
    𝓕.hullIn (T.sys * X) (T.unit s) Λ' = 𝓕.hullIn (T.sys * X) (T.unit s) Λ :=
  let ⟨o, _, _, e, h⟩ := x; (eventually_gt_atTop _).mono fun _ => h.late o e

theorem tendsto_dimOver_mul {α : Type*} {f : Filter α} {Z : α → ∀ n, Sys (Ω n)} {a : α → ι → ℝ} (x : 𝓕.Bounded X)
    (z : ∀ᶠ j in f, 𝓕.Even (Z j) (a j)) (d : ∀ i ∈ s, Tendsto (a · i) f (𝓝 0)) :
    Tendsto (fun j => 𝓕.dimOver s (X * Z j)) f (𝓝 (𝓕.dimOver s X)) := by
  obtain ⟨o, E, b, e, h⟩ := x
  obtain ⟨Λ, lt⟩ := exists_gt (∏ i ∈ s, b i)
  have t := tendsto_finsetProd s fun i m => (d i m).const_add (b i)
  simp only [add_zero] at t
  rw [← h.hullOver_eq o e lt.le]
  refine (tendsto_hullOver_mul o (z.mono fun _ => Even.rational) (fun i m => (d i m).congr' (z.mono fun _ z => by simp [z.deg_eq]))
    ((Finset.prod_nonneg fun i _ => e.nonneg i).trans lt.le)).congr' ?_
  filter_upwards [z, t.eventually_le_const lt] with j z using (h.mul_right z.over).hullOver_eq (o.mul z.over) (e.mul z)

theorem tendsto_dimOver_pad (s) (x : 𝓕.Bounded X) :
    Tendsto (fun T : 𝓕.Pad => 𝓕.dimOver s (T.sys * X)) (𝓕.late s) (𝓝 (𝓕.dimOver s X)) := by
  simp only [mul_comm _ X]
  exact tendsto_dimOver_mul x (.of_forall Pad.even) fun _ => tendsto_width_free

end
end Maass.Varieties
