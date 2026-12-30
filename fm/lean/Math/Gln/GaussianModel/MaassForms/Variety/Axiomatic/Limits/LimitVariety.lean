import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Limits.Defs
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Limits.StableHull
import Gln.GaussianModel.MaassForms.Variety.Volume.HighPowers

namespace Maass.Varieties.Printed.Limits
open GaussianFoundations GaussianFoundations.Galois Filter Topology
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false

section
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}

variable (𝓕) in
def Tight (X : ∀ n, Sys (Ω n)) : Prop := ∀ i, letI K n := ((𝓕.term n).height i).emb ((X n).source ⊓ (X n).kernel)
  (∀ᶠ n in 𝓕.𝒰, Bdl (K n)) ∧ Tendsto (fun n => ht (K n) / (X n).rank / 𝓕.unit n) 𝓕.𝒰 (𝓝 (𝓕.deg X i))

variable (𝓕) in
def V3 : Prop := ∀ X, 𝓕.Rational X → ∃ Y, 𝓕.Over Y ∧ Tight 𝓕 Y ∧ 𝓕.Incl X Y ∧ 𝓕.Incl Y X

end

variable {J : Type} {I : J → Type} {Ω : ∀ k, I k → Lin} [∀ k n, Tensor (Ω k n)] [∀ k n, Complete (Ω k n)] {ι : Type} [Fintype ι] [Nonempty ι]
  {N M : ∀ k n, Sys (Ω k n)} {Λ η η' : ℝ}

namespace Sequence
variable {S : Sequence Ω ι}

theorem tame_of_tight (o : S.limit.Over (glue N)) (t : Tight S.limit (glue N)) : S.Tame N := by
  obtain ⟨C, h⟩ := (eventually_all.2 fun i => eventually_gt_atTop (S.limit.deg (glue N) i)).exists
  refine ⟨C, ?_⟩
  filter_upwards [over_limit.1 o, eventually_all.2 fun i => S.eventually_limit.1 ((t i).1.and ((t i).2.eventually_le_const (h i)))] with k o h
  refine o.rational fun i Λ => o.tilt_le Λ.cast_nonneg ((h i).mono fun n h => ?_)
  exact (div_le_div_of_nonneg_right (tiltHt_le_ht (mul_unit_nonneg_for_price _ Λ.cast_nonneg n) h.1) (Sys.rank_nonneg _)).trans
    (((div_le_iff₀ (S.limit.unit_pos _)).1 h.2).trans_eq (mul_assoc ..).symm)

theorem exists_tame (v : V3 S.limit) {X} (x : S.limit.Rational X) : ∃ N, S.Tame N ∧ S.limit.Covers (glue N) X ∧ S.limit.Covers X (glue N) := by
  obtain ⟨Y, o, t, a, b⟩ := v X x
  obtain ⟨N, rfl⟩ := glue_surjective Y
  exact ⟨N, tame_of_tight o t, a.covers x.over o, b.covers o x.over⟩

variable (S) (F : ∀ k, Boxes (S.term k))

theorem smul_nonneg (k) {a : ι → ℝ} (p : 0 ≤ a) : 0 ≤ fun i => S.u k * a i := fun i => mul_nonneg (S.pos k).le (p i)

def boxes : Boxes S.limit where
  sys a := glue fun k => (F k).sys fun i => S.u k * a i
  «over» _ := over_limit.2 (.of_forall fun k => (F k).over _)
  even p := even_limit (.of_forall fun k => (F k).even (S.smul_nonneg k p)) (by simp [(S.pos _).ne'])
  add p q := S.eventually_limit.2 (.of_forall fun k => by simpa [mul_add, Pi.add_def] using (F k).add (S.smul_nonneg k p) (S.smul_nonneg k q))

theorem tendsto_hullIn_unit {κ : ∀ k, I k → ℝ} (x : S.limit.Over (glue N)) (p : ∀ k n, 0 < κ k n) (l : 0 ≤ Λ) :
    Tendsto (fun k => (S.term k).hullIn (N k) (κ k) (Λ * S.u k ^ card ι) / S.u k ^ card ι) S.𝒱
      (𝓝 (S.limit.hullIn (glue N) (fun p => κ p.1 p.2 * S.u p.1 ^ card ι) Λ)) :=
  (Sequence.tendsto_hullIn (κ := fun p => κ p.1 p.2 * S.u p.1 ^ card ι) x (fun _ => mul_pos (p _ _) (pow_pos (S.pos _) _)) l).congr' <|
    (over_limit.1 x).mono fun k x => hullIn_unit x (p k) (pow_pos (S.pos k) (card ι)) l

variable {F} (O : ∀ k, Base (F k))

def base : Base (S.boxes F) where
  sys := glue fun k => (O k).sys
  κ p := (O p.1).κ p.2 * S.u p.1 ^ card ι
  pos _ := mul_pos ((O _).pos _) (pow_pos (S.pos _) _)
  even := even_limit (.of_forall fun k => (O k).even) (by simp)
  mult {a Λ} p l := tendsto_nhds_unique (S.tendsto_hullIn_unit (N := fun k => (O k).sys * (F k).sys fun i => S.u k * a i) (κ := fun k => (O k).κ)
      (over_limit.2 (.of_forall fun k => (O k).over _)) (fun k => (O k).pos) l) <|
    tendsto_const_nhds.congr fun k => by
      have u := S.pos k
      rw [(O k).mult (fun i => mul_pos u (p i)) (by positivity), ← min_div_div_right (by positivity)]
      simp [Finset.prod_mul_distrib, u.ne']

theorem absorbs_base (x : S.Tame N) (h : ∀ᶠ k in S.𝒱, (O k).Absorbs (N k)) : (S.base O).Absorbs (glue N) := by
  intro j
  have o := (x.pow j).rational.over
  obtain ⟨C, d⟩ := x.pow j
  refine Base.takes_of_bound (C := C) _ o fun Λ l σ s t p => le_of_tendsto ((S.tendsto_hullIn_unit (Λ := Λ * t ^ card ι)
    (N := fun k => (O k).sys * (F k).cube (S.u k * t) * N k ^ j) (((S.base O).over _).mul o) (fun k => (O k).pos) (by positivity)).div_const _) ?_
  filter_upwards [h, d] with k h d
  have u := S.pos k
  convert Base.Takes.law_le ((h j).absorbed_pad fun _ => (mul_pos u p).le) d.1 d.2 l s (mul_pos u p) using 1
  · rw [Base.law, div_div, mul_assoc Λ, ← mul_pow, ← mul_pow, mul_comm t]
  · congr 3; field

theorem exists_bases (F : ∀ k, Boxes (S.term k)) {p : ∀ k, Base (F k) → Prop} (h : ∀ᶠ k in S.𝒱, ∃ O, p k O) : ∃ O : ∀ k, Base (F k), ∀ᶠ k in S.𝒱, p k (O k) :=
  have n (k : J) := ((F k).exists_base .one).nonempty
  skolem.1 h

theorem exists_base (F : ∀ k, Boxes (S.term k)) (v : V3 S.limit) {X} (x : S.limit.Rational X) : ∃ O : ∀ k, Base (F k), (S.base O).Absorbs X := by
  obtain ⟨N, t, c, -⟩ := exists_tame v x
  obtain ⟨O, h⟩ := S.exists_bases F (t.terms.mono fun k => (F k).exists_base)
  exact ⟨O, (S.absorbs_base O t h).covers c x.over⟩

def hull (N : ∀ k n, Sys (Ω k n)) (Λ : ℝ) : ℝ := limUnder S.𝒱 fun k => (S.term k).hull (N k) (Λ * S.u k ^ card ι) / S.u k ^ card ι

theorem mul_pow_card_nonneg_for_price (k) (l : 0 ≤ Λ) : 0 ≤ Λ * S.u k ^ card ι := mul_nonneg l (pow_pos (S.pos k) _).le

variable {S} (F)

theorem tendsto_hull (x : S.limit.Over (glue N)) (l : 0 ≤ Λ) :
    Tendsto (fun k => (S.term k).hull (N k) (Λ * S.u k ^ card ι) / S.u k ^ card ι) S.𝒱 (𝓝 (S.hull N Λ)) := by
  refine tendsto_nhds_limUnder (((isCompact_Icc (a := 0) (b := Λ)).ultrafilter_le_nhds' (S.𝒱.map _) ((over_limit.1 x).mono fun k x => ?_)).imp fun _ h => h.2)
  have u := pow_pos (S.pos k) (card ι)
  exact ⟨div_nonneg (hull_nonneg x (S.mul_pow_card_nonneg_for_price k l)) u.le, (div_le_iff₀ u).2 (price_hull_le_parameter₂ x (S.mul_pow_card_nonneg_for_price k l))⟩

theorem over_cube (x : S.limit.Over (glue N)) (η) : S.limit.Over (glue fun k => N k * (F k).cube (S.u k * η)) := x.mul ((S.boxes F).over _)

open Classical in
theorem exists_between (x : S.limit.Over (glue N)) (l : 0 ≤ Λ) (t : S.Tame M) (p : 0 < η) {ε} (e : 0 < ε) : ∃ O : Base (S.boxes F), O.Absorbs (glue M) ∧
    S.limit.hullIn (O.sys * (S.boxes F).cube η * glue N) O.κ Λ ∈
      Set.Icc (S.hull (fun k => N k * (F k).cube (S.u k * (η / 2))) Λ) (S.hull (fun k => N k * (F k).cube (S.u k * η)) Λ + ε) := by
  have u k := pow_pos (S.pos k) (card ι)
  obtain ⟨O, h⟩ := S.exists_bases F (p := fun k O => O.Absorbs (M k) ∧ (S.term k).hullIn (O.sys * (F k).cube (S.u k * η) * N k) O.κ (Λ * S.u k ^ card ι) ≤
      (S.term k).hull (N k * (F k).cube (S.u k * η)) (Λ * S.u k ^ card ι) + ε * S.u k ^ card ι) (by
    filter_upwards [over_limit.1 x, t.terms] with k x m
    have y := x.mul ((F k).over fun _ => S.u k * η)
    have l := S.mul_pow_card_nonneg_for_price k l
    obtain ⟨X, r, h⟩ := Boxes.exists_rational_eventually_of_absorbs (((F k).tendsto_stable _ y l).eventually_le_const (lt_add_of_pos_right _ (mul_pos e (u k))))
    obtain ⟨O, o⟩ := (F k).exists_base (r.mul m)
    obtain ⟨δ, d, h⟩ := h.exists_gt
    refine ⟨O, o.right r.over m.over, (hullIn_le_mul ((O.over _).mul x) ((F k).over fun _ => δ) O.pos l).trans ?_⟩
    have h := h d O (o.left r.over m.over)
    rw [Boxes.stable_eq _ _ y l, hullOver_univ y l, Pad.unit_univ] at h
    convert h using 2
    simp only [Pad.sys, Boxes.cube]; ac_rfl)
  have lim := S.tendsto_hullIn_unit (N := fun k => (O k).sys * (F k).cube (S.u k * η) * N k) (((S.base O).over _).mul x) (fun k => (O k).pos) l
  refine ⟨S.base O, S.absorbs_base O t (h.mono fun _ h => h.1), le_of_tendsto_of_tendsto (tendsto_hull (over_cube F x _) l) lim ?_,
    le_of_tendsto_of_tendsto lim ((tendsto_hull (over_cube F x _) l).add_const ε) (h.mono fun k h => ?_)⟩
  · filter_upwards [over_limit.1 x] with k x
    have q := mul_pos (S.pos k) (half_pos p)
    refine div_le_div_of_nonneg_right ((((O k).isPad fun _ => q).hull_le (x.mul ((F k).over _)) (S.mul_pow_card_nonneg_for_price k l)).trans_eq (hullIn_congr ?_ (by simp))) (u k).le
    filter_upwards [(F k).cube_add q.le q.le] with n e
    rw [← mul_add, add_halves] at e
    simp only [Pi.mul_apply, ← e, Boxes.cube]; ac_rfl
  · have := u k
    dsimp only
    grw [h.2, add_div, mul_div_cancel_right₀ _ this.ne']

open Classical in
theorem proposition_16_2_6 (v : V3 S.limit) (x : S.limit.Over (glue N)) (l : 0 ≤ Λ) :
    Tendsto (fun η => S.hull (fun k => N k * (F k).cube (S.u k * η)) Λ) (𝓝[>] 0) (𝓝 (S.limit.hull (glue N) Λ)) := by
  refine tendsto_order.2 ⟨fun b lt => eventually_mem_nhdsWithin.mono fun η p => ?_, fun b lt => ?_⟩
  · obtain ⟨O, -, h⟩ := exists_between (M := 1) F x l ⟨0, by simp⟩ p (half_pos (sub_pos.2 lt))
    linarith [h.2, (O.isPad (a := fun _ => η) fun _ => p).hull_le x l]
  rw [← hullOver_univ x l, ← (S.boxes F).stable_eq _ x l] at lt
  obtain ⟨X, r, h⟩ := Boxes.exists_rational_eventually_of_absorbs (((S.boxes F).tendsto_stable _ x l).eventually_lt_const lt)
  obtain ⟨M, t, c, -⟩ := exists_tame v r
  filter_upwards [(((continuous_mul_const (2 : ℝ)).tendsto' 0 0 (by simp)).eventually h).filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with η h p
  have p : 0 < η * 2 := mul_pos p two_pos
  obtain ⟨O, o, le, -⟩ := exists_between F x l t p one_pos
  simpa using le.trans_lt (by simpa using h p O (o.covers c r.over))

theorem tendsto_hullAt_limit (x : S.limit.Over (glue N)) (l : 0 ≤ Λ) (p : 0 < η) :
    Tendsto (fun k => (S.term k).hullAt (N k) (fun _ => S.u k * η) (Λ * S.u k ^ card ι) / S.u k ^ card ι) S.𝒱 (𝓝 (S.limit.hullAt (glue N) (fun _ => η) Λ)) := by
  refine (tendsto_limit ((over_limit.1 x).mono fun k x => ?_)).1 (Volume.tendsto_term_hull x (fun _ => p) l)
  refine ((Volume.tendsto_term_hull x (fun _ => mul_pos (S.pos k) p) (S.mul_pow_card_nonneg_for_price k l)).div_const _).congr fun n => ?_
  rw [limit_unit, div_div, mul_assoc Λ, ← mul_pow, ← mul_pow, mul_comm (S.u k) η, mul_assoc η, mul_comm _ (S.u k)]; rfl

theorem hull_limit_le (x : S.limit.Over (glue N)) (l : 0 ≤ Λ) (p : 0 < η) : S.limit.hull (glue N) Λ ≤ S.hull (fun k => N k * (F k).cube (S.u k * η)) Λ :=
  le_of_forall_pos_le_add fun _ e => let ⟨O, _, h⟩ := exists_between (M := 1) F x l ⟨0, by simp⟩ p e; ((O.isPad fun _ => p).hull_le x l).trans h.2

theorem le_hull_limit (x : S.limit.Over (glue N)) (l : 0 ≤ Λ) : S.hull N Λ ≤ S.limit.hull (glue N) Λ := by
  refine ge_of_tendsto ((tendsto_hullAt x l).comp ((continuous_pi fun _ : ι => continuous_id).continuousWithinAt.tendsto_nhdsWithin (x := (0 : ℝ)) (s := .Ioi 0)
    fun _ p _ => p)) (eventually_mem_nhdsWithin.mono fun η p => le_of_tendsto_of_tendsto (tendsto_hull x l) (tendsto_hullAt_limit x l p) ?_)
  exact (over_limit.1 x).mono fun k x => div_le_div_of_nonneg_right (hull_le_hullAt x (fun _ => mul_pos (S.pos k) p) (S.mul_pow_card_nonneg_for_price k l)) (pow_pos (S.pos k) _).le

theorem tendsto_hull_limit (x : S.limit.Over (glue N)) (l : 0 ≤ Λ) :
    Tendsto (fun η => S.hull (fun k => N k * (F k).cube (S.u k * η)) Λ) (𝓝[>] 0) (𝓝 (S.limit.hull (glue N) Λ)) := by
  refine tendsto_order.2 ⟨fun b lt => eventually_mem_nhdsWithin.mono fun η p => lt.trans_le (hull_limit_le F x l p), fun b lt => ?_⟩
  obtain ⟨δ, d, h⟩ := hull_mul_le x l (half_pos (sub_pos.2 lt))
  filter_upwards [Ioc_mem_nhdsGT d] with η p
  exact ((le_hull_limit (over_cube F x η) l).trans (h _ ((S.boxes F).rational_cube p.1.le) fun i => ((S.boxes F).deg_cube p.1.le i).trans_le p.2)).trans_lt (by linarith)

end Sequence

end
end Maass.Varieties.Printed.Limits
