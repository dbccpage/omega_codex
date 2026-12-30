import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.RiemannHypothesisFactors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.SmallRootDiscriminants

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Tempered

open NumberField Module ComplexConjugate Filter Finset Quarter
open GaussianFoundations.Ideles (Place)
open GaussianTensorProducts (place)
open GaussianTensorProducts.Zeros (algebra)
open Infinity.Capelli (envelope Takes)
open scoped Classical

variable {E : Type} [Field E] [NumberField E] {A : Invariants}

variable (E) in
def Cusp.one : Cusp E := ⟨1, one_pos, 1, ∅, 1, ⟨one_ne_zero, continuous_const, ⟨1, by simp⟩, fun _ _ => rfl, fun _ _ _ _ _ => by omega⟩, fun v _ =>
  ⟨fun _ _ _ => rfl, fun ϖ _ j a b g => by
    obtain rfl := a.antisymm b
    rw [Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self (M := RamanujanBound.Statement.maximalCompact 1 v) _, ?_⟩]
    · simp
    rintro _ ⟨k, rfl⟩
    exact (congrArg _ (Units.ext (Matrix.ext fun i j => by simp [Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm]))).trans
      (QuotientGroup.mk_mul_of_mem _ k.2)⟩⟩

namespace Invariants.ExponentBoundHypotheses

variable (H : A.ExponentBoundHypotheses)
include H

theorem total_mem (tower : IsTower E) (g : Cusp E) : (fun p : Place ℚ => total g.trace (PlaceNorm₄ p)) ∈ algebra := by
  induction tower with
  | rat => exact algebra_congr (GaussianTensorProducts.Zeros.trace_mem g.form) (.of_forall fun p => .symm (sum_eq_single_of_mem p (by simp) fun v m ne =>
      (ne (GaussianTensorProducts.val_injective (by simpa using m))).elim))
  | step K L _ two ih =>
    obtain ⟨l, e, -⟩ := H.induction K L two g
    refine algebra_congr (multiset_sum_mem (l.map _) (Multiset.forall_mem_map_iff.2 fun f _ => ih f)) ?_
    filter_upwards [tendsto_norm.eventually ((eventually_cofinite.1 e).image PlaceNorm₄).eventually_cofinite_notMem] with p good
    have under {w : Place L} (h : PlaceNorm₄ w = PlaceNorm₄ p) := (norm_under (K := K) (h ▸ GaussianTensorProducts.prime_val p)).trans h
    simp only [Pi.multiset_sum_apply, Multiset.map_map, Function.comp_def, total, Multiset.sum_map_sum]
    refine (sum_congr rfl fun v m => ?_).trans (sum_fiberwise_of_maps_to (g := (·.under (𝓞 K))) (fun w m => by simpa using under (by simpa using m)) _)
    replace m : PlaceNorm₄ v = PlaceNorm₄ p := by simpa using m
    exact (not_not.1 fun ne => good ⟨v, ne, m⟩).trans (finsum_cond_eq_sum_of_cond_iff _ fun _ => by simp [← m, and_comm])

theorem exists_lift (tower : IsTower E) (f : Cusp ℚ) (e₀) : ∃ l : Multiset (Cusp E),
    (∀ᶠ w in cofinite, (PlaceNorm₄ w).Prime → (l.map (·.trace w)).sum = f.trace (place (PlaceNorm₄ w))) ∧ (∀ e, l.bind (A.params · e) = A.params f e₀) ∧
      ∀ g ∈ l, A.cond g ≤ A.cond f ^ finrank ℚ E := by
  induction tower with
  | rat => exact ⟨{f}, .of_forall fun _ _ => by simp [GaussianTensorProducts.place_val], fun e => by simp [Subsingleton.elim e e₀], by simp⟩
  | step K L _ two ih =>
    obtain ⟨l, trace, arch, cond⟩ := ih
    choose up trace' arch' cond' using H.baseChange K L two
    refine ⟨l.bind up, ?_, fun e => by simp only [Multiset.bind_assoc, arch', arch], fun g m => ?_⟩
    · filter_upwards [l.finite_toSet.eventually_all.2 fun g _ => trace' g,
        tendsto_norm.eventually ((eventually_cofinite.1 trace).image PlaceNorm₄).eventually_cofinite_notMem] with w all good pr
      rw [Multiset.map_bind, Multiset.sum_bind, Multiset.map_congr rfl fun g m => all g m pr, ← norm_under (K := K) pr]
      exact not_not.1 (fun ne => good ⟨_, ne, norm_under pr⟩) (by rwa [norm_under pr])
    obtain ⟨h, a, b⟩ := Multiset.mem_bind.1 m
    grw [cond' h g b, cond h a, ← finrank_mul_finrank ℚ K L, two, pow_mul]

theorem rational (f : Cusp ℚ) {e x} (mem : x ∈ A.params f e) : -(1 / 2) < x.2.re := not_le.1 fun bad => by
  have generic : -1 < x.2.re := let ⟨i, _, h⟩ := Multiset.mem_map.1 mem; h ▸ (abs_lt.1 (H.generic f e i)).1
  obtain ⟨C, rank, cond, size⟩ := ((eventually_ge_atTop (2 * f.n)).and ((eventually_ge_atTop (A.cond f)).and
    ((A.params f e).finite_toSet.eventually_all.2 fun a _ => (A.params f e).finite_toSet.eventually_all.2 fun b _ =>
      tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖(a.2 + conj b.2 + |a.1 - b.1|) / 2‖))).exists
  obtain ⟨a, small⟩ := exists_degree H C
  obtain ⟨Q, two, T, _, huge⟩ := exists_tower a
  obtain ⟨l, trace, arch, level⟩ := H.exists_lift T.tower f e
  have sub {g} (m : g ∈ l) w : A.params g w ≤ A.params f e := arch w ▸ Multiset.le_bind (f := (A.params · w)) l m
  choose G on has using fun w : InfinitePlace T.E => Multiset.mem_bind.1 (arch w.embedding ▸ mem)
  obtain ⟨o, best⟩ := Finite.exists_max fun o => #{w | G w = G o}
  obtain ⟨β, q, t, Λ, R⟩ := H.rankinSelberg (G o) (G o)
  have riemann := bare_ne H (on o) R <| algebra_congr (mul_mem (H.total_mem T.tower (.one _))
    (mul_mem (GaussianTensorProducts.Zeros.trace_mem f.form) (GaussianTensorProducts.Zeros.trace_mem (GaussianTensorProducts.Zeros.conjugate f.form)))) <|
      (tendsto_norm.eventually ((eventually_cofinite.1 trace).image PlaceNorm₄).eventually_cofinite_notMem).mono fun p good => (sum_mul ..).trans <| sum_congr rfl fun w m => by
        replace m : PlaceNorm₄ w = PlaceNorm₄ p := by simpa using m
        have := not_not.1 (fun ne => good ⟨w, ne, m⟩) (m ▸ GaussianTensorProducts.prime_val p)
        simp only [Pi.mul_apply, Pi.conj_apply, Pi.multiset_sum_apply, Multiset.map_map, Function.comp_def, this, m, GaussianTensorProducts.place_val]
        simp [Cusp.trace, Cusp.one, GaussianTensorProducts.Zeros.conjugate]
  have shift w (h : G w = G o) : ∃ j, A.shift (G o) (G o) (w, j) = x.2.re :=
    let ⟨j, _, e⟩ := Multiset.mem_map.1 (h ▸ has w); ⟨(j, j), by simp [Invariants.shift, e, Complex.add_conj]⟩
  have eq : x.2.re = -(1 / 2) := bad.eq_of_not_lt fun lt => let ⟨j, e⟩ := shift o rfl
    riemann _ (by rw [e, Complex.neg_re]; exact lt_neg.1 lt) (by rw [e, Complex.neg_re]; exact neg_lt.1 generic) (bare_eq_zero (o, j))
  refine huge.not_gt (small R Q two T.discr (le_trans (by simpa [params] using Multiset.card_le_card (sub (on o) o.embedding)) (show f.n ≤ C by omega))
    (by grw [level _ (on o), cond]) (fun _ => size _ (Multiset.mem_of_le (sub (on o) _) (Multiset.mem_map_of_mem _ (mem_univ_val _))) _
      (Multiset.mem_of_le (sub (on o) _) (Multiset.mem_map_of_mem _ (mem_univ_val _)))) riemann ?_)
  have few : #(image G univ) ≤ f.n := (card_le_card (t := l.toFinset) (image_subset_iff.2 (by simp [on]))).trans <| l.toFinset_card_le.trans <| by
    have := congrArg Multiset.card (arch o.embedding)
    simp only [Multiset.card_bind, Function.comp_def, params, Multiset.card_map, card_val, card_fin] at this
    exact le_of_eq_of_le (by rw [Multiset.card_map, smul_eq_mul, mul_one])
      ((Multiset.card_nsmul_le_sum (s := l.map Cusp.n) (a := 1) (Multiset.forall_mem_map_iff.2 fun g _ => g.pos)).trans_eq this)
  have many : #{w | G w = G o} ≤ #{y | A.shift (G o) (G o) y = -(1 / 2)} := card_le_card_of_surjOn Prod.fst fun w m =>
    let ⟨j, e⟩ := shift w (mem_filter.1 m).2; ⟨(w, j), by simp [e, eq], rfl⟩
  grw [IsTotallyComplex.finrank, InfinitePlace.nrComplexPlaces, Fintype.card_subtype_le, ← card_univ,
    card_le_mul_card_image (f := G) univ _ (forall_mem_image.2 fun w _ => best w), few, many, ← rank]
  exact le_of_eq (by ring)

theorem quarter (two : finrank ℚ E = 2) (g : Cusp E) (e i) : |(A.arch g e i).2.re| < 1 / 2 := by
  obtain ⟨⟨l, -, arch⟩, j, dual⟩ := And.intro (H.induction ℚ E two g) (H.unitary g e i)
  have low i : -(1 / 2) < (A.arch g e i).2.re :=
    let ⟨f, _, m⟩ := Multiset.mem_bind.1 (Multiset.mem_of_le (arch e) (Multiset.mem_map_of_mem _ (mem_univ i))); H.rational f m
  exact abs_lt.2 ⟨low i, by simpa [dual] using low j⟩

end Invariants.ExponentBoundHypotheses

theorem KnownAtInfinity.exists_isBelow (H : KnownAtInfinity) [IsTotallyComplex E] (two : finrank ℚ E = 2) {n N : ℕ} [NeZero n]
    {ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedEmbedding.mixedSpace E)} (e : ∀ w g a b, (ι g a b).2 w = g a b) {S α φ} (form : Grand.Cusp.IsForm S α φ) (ne : φ ≠ 0)
    (pos : N ≠ 0) (level : Infinity.True.ResonantSeries.IsCuspFormOfLevel N φ) (smooth : ∀ D ∈ envelope n, ∃ ψ, Takes ι D φ ψ ∧ Grand.Cusp.Decays ψ) :
    ∃ σ ∈ Set.Ico 0 4⁻¹, IsBelow ι σ φ := by
  obtain ⟨A, H⟩ := H
  let f : Cusp E := ⟨n, NeZero.pos n, φ, S, α, Grand.Cusp.isCuspForm_iff.2 ⟨ne, form.1⟩, form.satake⟩
  obtain ⟨σ, m, h⟩ := (Eventually.and (Ico_mem_nhdsLT (show (0 : ℝ) < 4⁻¹ by simp)) (eventually_all.2 fun e => eventually_all.2 fun i =>
    Ioo_mem_nhdsLT (show |(A.arch f e i).2.re| / 2 < 4⁻¹ by linarith [H.quarter two f e i]))).exists
  exact ⟨σ, m, H.coefficient f ι two e ⟨N, pos, level⟩ smooth σ fun e i => by linarith [(h e i).1]⟩

end FormsAsCovers.Summit.Tempered
