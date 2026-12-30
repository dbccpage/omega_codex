import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Limits.Boxes

namespace Maass.Varieties.Printed.Limits
open GaussianFoundations GaussianFoundations.Galois Filter Topology
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false

def IsPiece {Ω : Lin} [Tensor Ω] (k : SubField Ω) (Q X : Sys Ω) : Prop :=
  ∃ N A C C', k C ∧ k C' ∧ C' ≤ C ∧ C ≤ N ∧ sys N A = X ∧ sys C (A ⊔ C') = Q

theorem IsPiece.le {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {Q X M : Sys Ω} {Λ : ℝ} (h : IsPiece k Q X) (r : k.Rich) (x : X.Over k F)
    (m : M.Over k F) (l : 0 ≤ Λ) : Q.rank * ((M * Q).hull k Λ - M.hull k Λ) ≤ X.rank * ((M * X).hull k Λ - M.hull k Λ) := by
  obtain ⟨N, A, C, C', c, c', lo, hi, rfl, rfl⟩ := h
  have n := (Sys.over_sys.1 x).1
  have h₄ {N} (n : k N) (A) : exc N A * M.hull k Λ ≤ exc N A * (sys N A * M).hull k Λ := by
    rw [Sys.excess_mul_hull_mul n m l, Sys.hull_eq_div, mul_comm _ M]
    grw [← Sys.unnormalizedHull_le_mul r m.source (Sys.source_mem_sys.2 n) l]
    exacts [le_of_eq (by simp; ring), m.pos.le]
  simp only [Sys.rank_sys, mul_comm M]
  linear_combination Sys.hull_mul_add_quot c n m l hi A + Sys.hull_mul_add_quot c' c m l lo A + h₄ c' A + h₄ n (A ⊔ C) -
    M.hull k Λ * (Hulls.exc_sup_eq_sub_of_le lo A + Hulls.exc_sup_eq_sub_of_le hi A)

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}
  {F : Boxes 𝓕} {X Y Z N Q : ∀ n, Sys (Ω n)} {a b : ι → ℝ} {κ : I → ℝ} {c t σ C Λ Λ' : ℝ}

structure Base (F : Boxes 𝓕) where
  sys : ∀ n, Sys (Ω n)
  κ : I → ℝ
  pos (n) : 0 < κ n
  even : 𝓕.Even sys 0
  mult {a : ι → ℝ} {Λ : ℝ} : (∀ i, 0 < a i) → 0 ≤ Λ → 𝓕.hullIn (sys * F.sys a) κ Λ = min (∏ i, a i) Λ

theorem mult_of_dense {s : Set (ι → ℝ)} (d : Dense s) (x : 𝓕.Over X) (k : ∀ n, 0 < κ n) (l : 0 ≤ Λ)
    (h : ∀ a ∈ s, (∀ i, 0 < a i) → 𝓕.hullIn (X * F.sys a) κ Λ = min (∏ i, a i) Λ) (p : ∀ i, 0 < a i) :
    𝓕.hullIn (X * F.sys a) κ Λ = min (∏ i, a i) Λ := by
  have mono {a b : ι → ℝ} (p : ∀ i, 0 < a i) (le : ∀ i, a i < b i) :=
    ((F.covers (b := b) (fun i => (p i).le) fun i => (le i).le).mul_left x).hullIn_le (x.mul (F.over _)) (x.mul (F.over _)) k l
  have near {u v : ι → ℝ} (lt : ∀ i, u i < v i) (m : ∀ i, a i ∈ Set.Icc (u i) (v i)) : a ∈ closure (Set.univ.pi (fun i => .Ioo (u i) (v i)) ∩ s) :=
    closure_minimal (d.open_subset_closure_inter (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo)) isClosed_closure
      (mem_closure_pi.2 fun i _ => closure_Ioo (lt i).ne ▸ m i)
  have c : Continuous fun a : ι → ℝ => min (∏ i, a i) Λ := by fun_prop
  refine le_antisymm (le_on_closure (fun b m => ?_) continuousOn_const c.continuousOn (near (u := a) (fun _ => lt_add_one _) (by simp)))
    (le_on_closure (fun b m => ?_) c.continuousOn continuousOn_const (near (u := 0) p fun i => ⟨(p i).le, le_rfl⟩)) <;> have e (i) := m.1 i trivial
  · exact (mono p fun i => (e i).1).trans_eq (h b m.2 fun i => (p i).trans (e i).1)
  · exact (h b m.2 fun i => (e i).1).ge.trans (mono (fun i => (e i).1) fun i => (e i).2)

namespace Base
variable (O : Base F)

theorem «over» (a) : 𝓕.Over (O.sys * F.sys a) := O.even.over.mul (F.over a)

def law (N : ∀ n, Sys (Ω n)) (Λ t : ℝ) : ℝ := 𝓕.hullIn (O.sys * F.cube t * N) O.κ (Λ * t ^ card ι) / t ^ card ι

structure Takes (N : ∀ n, Sys (Ω n)) : Prop where
  «over» : 𝓕.Over N
  tendsto {Λ : ℝ} : 0 ≤ Λ → Tendsto (O.law N Λ) atTop (𝓝 (min 1 Λ))

def Absorbs (N : ∀ n, Sys (Ω n)) : Prop := ∀ l : ℕ, O.Takes (N ^ l)

theorem law_one (l : 0 ≤ Λ) (p : 0 < t) : O.law 1 Λ t = min 1 Λ := by
  rw [law, mul_one, O.mult (fun _ => p) (by positivity), ← min_div_div_right (by positivity)]
  simp [p.ne']

theorem law_mono (h : 𝓕.Covers X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) (l : 0 ≤ Λ) (p : 0 < t) : O.law Y Λ t ≤ O.law X Λ t :=
  div_le_div_of_nonneg_right ((h.mul_left (O.over _)).hullIn_le ((O.over _).mul x) ((O.over _).mul y) O.pos (by positivity)) (by positivity)

theorem le_law (x : 𝓕.Over X) (l : 0 ≤ Λ) (p : 0 < t) : min 1 Λ ≤ O.law X Λ t :=
  (O.law_one l p).ge.trans (O.law_mono (by simpa using covers_mul .one x) x .one l p)

theorem takes_of_le (x : 𝓕.Over X) (h : ∀ Λ, 0 ≤ Λ → ∀ ε > 0, ∀ᶠ t in atTop, O.law X Λ t < 1 + ε) : O.Takes X := by
  refine ⟨x, fun {Λ} l => tendsto_order.2 ⟨fun b lt => (eventually_gt_atTop 0).mono fun t p => lt.trans_le (O.le_law x l p), fun b lt => ?_⟩⟩
  obtain lt | lt := min_lt_iff.1 lt
  · simpa only [add_sub_cancel] using h Λ l _ (sub_pos.2 lt)
  · exact (eventually_gt_atTop 0).mono fun t p => lt.trans_le' ((div_le_iff₀ (by positivity)).2 (hullIn_le ((O.over _).mul x) O.pos (by positivity)))

theorem takes_one : O.Takes 1 := ⟨.one, fun l => tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun _ p => (O.law_one l p).symm)⟩

theorem takes_of_bound (x : 𝓕.Over X) (h : ∀ Λ, 0 ≤ Λ → ∀ σ > 0, ∀ t > 0, O.law X Λ t ≤ (1 + C / σ / t) ^ card ι + σ * Λ) : O.Takes X := by
  refine O.takes_of_le x fun Λ l ε e => ?_
  obtain ⟨σ, s, lt⟩ := exists_pos_mul_lt e Λ
  have := ((((tendsto_const_nhds (x := C / σ)).div_atTop tendsto_id).const_add 1).pow (card ι)).add_const (σ * Λ)
  filter_upwards [this.eventually_lt_const (u := 1 + ε) (by simp; linarith), eventually_gt_atTop 0] with t lt p using (h Λ l σ s t p).trans_lt lt

variable {O}

theorem Takes.eventually_lt (h : O.Takes X) (l : 0 ≤ Λ) {ε} (e : 0 < ε) : ∀ᶠ t in atTop, O.law X Λ t < 1 + ε :=
  (h.tendsto l).eventually_lt_const (by simp [e])

theorem Takes.covers (h : O.Takes X) (c : 𝓕.Covers X Y) (y : 𝓕.Over Y) : O.Takes Y := O.takes_of_le y fun Λ l ε e => by
  filter_upwards [h.eventually_lt l e, eventually_gt_atTop 0] with t lt p using (O.law_mono c h.over y l p).trans_lt lt

theorem Takes.box_mul (h : O.Takes X) (p : 0 ≤ a) : O.Takes (F.sys a * X) := by
  obtain ⟨s, s0, le⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (a i))).exists
  refine Takes.covers (O.takes_of_le ((F.over _).mul h.over) fun Λ l ε e => ?_) ((F.covers (b := fun _ => s) p le).mul_right h.over) ((F.over _).mul h.over)
  have := ((((tendsto_const_nhds (x := s)).div_atTop tendsto_id).const_add 1).pow (card ι)).mul
    ((h.tendsto l).comp (tendsto_atTop_add_const_right _ s tendsto_id))
  filter_upwards [this.eventually_lt_const (u := 1 + ε) (by simp [e]), eventually_gt_atTop 0] with t lt p
  refine lt.trans_le' ?_
  dsimp only [Function.comp, id]
  rw [law, law, hullIn_congr (Y := O.sys * F.cube (t + s) * X) ((F.cube_add p.le s0).mono fun n e => by simp [← e, mul_assoc]) (.of_forall fun _ => rfl)]
  grw [hullIn_mono (Λ := Λ * t ^ card ι) (Λ' := Λ * (t + s) ^ card ι) ((O.over _).mul h.over) O.pos (by positivity) (by gcongr; linarith)]
  rw [one_add_div p.ne', div_pow]
  exact le_of_eq (by field)

theorem Takes.absorbed (h : O.Takes X) : 𝓕.Absorbed (O.sys * X) O.κ := by
  intro ε e
  obtain ⟨t, p, lt⟩ := ((eventually_gt_atTop 0).and (((h.tendsto zero_le_two).sub (h.tendsto zero_le_one)).eventually_lt_const (u := ε) (by simpa))).exists
  have lim {Λ} (l : 0 ≤ Λ) := (tendsto_hullIn ((O.over fun _ => t).mul h.over) O.pos (Λ := Λ * t ^ card ι) (by positivity)).div_const (t ^ card ι)
  filter_upwards [F.box_cube p.le ε e, ((lim zero_le_two).sub (lim zero_le_one)).eventually_le_const lt] with n ⟨V, v, e⟩ l
  refine ⟨V, fun _ => t, fun _ => p, v, ?_⟩
  have := O.pos n
  rw [← sub_div, ← sub_div, div_div, div_le_iff₀ (by positivity), sub_le_iff_le_add'] at l
  simpa [e, mul_comm, mul_left_comm, mul_assoc] using l

theorem Takes.absorbed_pad (h : O.Takes X) (p : 0 ≤ a) : 𝓕.Absorbed (O.sys * F.sys a * X) O.κ := by simpa only [mul_assoc] using (h.box_mul p).absorbed

theorem box (O : Base F) (p : 0 ≤ a) : 𝓕.Box (O.sys * F.sys a) a := by
  simpa using (O.even.box (i := Classical.ofNonempty) fun _ _ => rfl).mul (F.box p)

theorem isPad (O : Base F) (p : ∀ i, 0 < a i) : 𝓕.IsPad (O.sys * F.sys a) O.κ a :=
  have q (i) := (p i).le
  ⟨p, O.pos, O.box q, by simpa using O.mult p (Finset.prod_nonneg (s := .univ) fun i _ => q i), by simpa using O.takes_one.absorbed_pad q⟩

theorem Takes.castelnuovo (h : O.Takes N) (x : 𝓕.Rational X) (s : 0 < σ) (full : 𝓕.hullIn X O.κ c = c)
    (sub : ∀ᶠ n in 𝓕.𝒰, (X n).IsSub (𝓕.const n) ((O.sys * N) n) ∧ σ * ((O.sys * N) n).rank ≤ (X n).rank) : c ≤ ∏ i, 𝓕.deg X i :=
  (h.absorbed.sub O.pos (O.even.over.mul h.over) s sub).castelnuovo O.pos x full

theorem Takes.law_le (h : 𝓕.Absorbed (O.sys * F.cube t * Z) O.κ) (z : 𝓕.Rational Z) (d : ∀ i, 𝓕.deg Z i ≤ C) (l : 0 ≤ Λ) (s : 0 < σ) (p : 0 < t) :
    O.law Z Λ t ≤ (1 + C / σ / t) ^ card ι + σ * Λ := by
  have c := (deg_nonneg Z Classical.ofNonempty).trans (d _)
  have o := (O.over fun _ => t).mul z.over
  have l' : 0 ≤ Λ * t ^ card ι := by positivity
  have q0 : 0 ≤ (t + C / σ) ^ card ι := by positivity
  have q : ∏ i, (t + 𝓕.deg Z i / σ) ≤ (t + C / σ) ^ card ι := by
    rw [← Finset.card_univ, ← Finset.prod_const]
    gcongr with i
    exacts [fun i _ => by have := 𝓕.deg_nonneg Z i; positivity, d i]
  rw [law, div_le_iff₀ (by positivity), add_mul, ← mul_pow, one_add_mul, div_mul_cancel₀ _ p.ne']
  linear_combination h.even_mul O.pos (O.box fun _ => p.le).even z s q (le_add_of_nonneg_right l') +
    hullIn_mono o O.pos l' (le_add_of_nonneg_left q0) + hullIn_le o O.pos q0

theorem Absorbs.takes (h : O.Absorbs X) : O.Takes X := by simpa using h 1
theorem Absorbs.pow (h : O.Absorbs X) (m : ℕ) : O.Absorbs (X ^ m) := fun l => pow_mul X m l ▸ h _

theorem Absorbs.covers (h : O.Absorbs X) (c : 𝓕.Covers X Y) (y : 𝓕.Over Y) : O.Absorbs Y := fun l => (h l).covers (c.pow h.takes.over y l) (y.pow l)

theorem Absorbs.left (h : O.Absorbs (X * Y)) (x : 𝓕.Over X) (y : 𝓕.Over Y) : O.Absorbs X := h.covers (covers_mul x y) x

theorem Absorbs.right (h : O.Absorbs (X * Y)) (x : 𝓕.Over X) (y : 𝓕.Over Y) : O.Absorbs Y := (mul_comm X Y ▸ h).left y x

theorem Absorbs.piece (h : O.Absorbs X) (q : 𝓕.Over Q) (s : 0 < σ) (p : ∀ᶠ n in 𝓕.𝒰, IsPiece (𝓕.const n) (Q n) (X n) ∧ σ * (X n).rank ≤ (Q n).rank) :
    O.Absorbs Q := by
  have x := h.takes.over
  have step {M} (m : O.Takes M) (h : O.Takes (M * X)) : O.Takes (M * Q) := O.takes_of_le (m.over.mul q) fun Λ l ε e => by
    filter_upwards [((m.tendsto l).add (((h.tendsto l).sub (m.tendsto l)).div_const σ)).eventually_lt_const (u := 1 + ε) (by simp [e]),
      eventually_gt_atTop 0] with t lt t0
    have o := (O.over fun _ => t).mul m.over
    have lim {Y} (y : 𝓕.Over Y) := (tendsto_hullIn ((O.over fun _ => t).mul y) O.pos (Λ := Λ * t ^ card ι) (by positivity)).div_const (t ^ card ι)
    refine lt.trans_le' (le_of_tendsto_of_tendsto (lim (m.over.mul q)) ((lim m.over).add (((lim h.over).sub (lim m.over)).div_const σ)) ?_)
    filter_upwards [p, x, q, o] with n p x q o
    have k := O.pos n
    have l : 0 ≤ Λ * t ^ card ι * O.κ n := by positivity
    have r := (𝓕.term n).rich
    have h := (mul_le_mul_of_nonneg_right p.2 (sub_nonneg.2 (Sys.hull_le_mul r o.source q l))).trans (p.1.le r x o l)
    rw [mul_comm σ, mul_assoc (X n).rank, mul_le_mul_iff_right₀ x.pos, ← le_div_iff₀' s] at h
    simp only [Pi.mul_apply, mul_assoc] at h ⊢
    linear_combination h / O.κ n / t ^ card ι
  have all (l j : ℕ) : O.Takes (X ^ j * Q ^ l) := by
    induction l generalizing j with
    | zero => simpa using h j
    | succ l ih => simpa only [pow_succ, mul_assoc] using step (ih j) (by simpa only [pow_succ, mul_right_comm] using ih (j + 1))
  exact fun l => by simpa using all l 0

end Base

theorem Boxes.exists_base (F : Boxes 𝓕) (x : 𝓕.Rational N) : ∃ O : Base F, O.Absorbs N := by
  obtain ⟨s, c, d⟩ := TopologicalSpace.exists_countable_dense (ι → ℝ)
  have := c.to_subtype
  obtain ⟨O, κ, b, k, ab, pad⟩ := Varieties.exists_base (𝓕 := 𝓕) (X := Sum.elim (fun a : s => F.sys a) fun p : ℕ × ℕ => F.cube p.1 * N ^ p.2)
    (Sum.rec (fun _ => F.over _) fun _ => (F.over _).mul (x.over.pow _))
  have o := b.even.over
  refine ⟨⟨O, κ, k, b.even, fun p l => mult_of_dense d o k l (fun a m p => (pad (.inl ⟨a, m⟩) a (F.box fun i => (p i).le) p).hullIn_eq l) p⟩, fun j => ?_⟩
  obtain ⟨C, le⟩ := Finite.exists_le (𝓕.deg (N ^ j))
  refine Base.takes_of_bound _ (x.over.pow j) fun Λ l σ s t p => Base.Takes.law_le ?_ (x.pow j) le l s p
  have y := (o.mul (F.over fun _ => t)).mul (x.over.pow j)
  refine (ab (.inr (⌈t⌉₊, j))).incl k (o.mul ((F.over _).mul (x.over.pow _))) y fun ε e => ?_
  filter_upwards [incl_mul y (F.over fun _ => ⌈t⌉₊ - t) ε e, F.cube_add p.le (sub_nonneg.2 (Nat.le_ceil t))] with n h e
  rw [add_sub_cancel] at e
  simpa [← e, mul_comm, mul_left_comm, mul_assoc] using h

end
end Maass.Varieties.Printed.Limits
