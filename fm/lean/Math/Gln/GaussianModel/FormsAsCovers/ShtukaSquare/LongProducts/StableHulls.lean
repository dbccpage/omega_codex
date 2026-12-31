import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.HullPolytopes
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.OperatorHulls

noncomputable section

namespace FormsAsCovers.Blur.Long
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Variety Grand.Volume MulOpposite Grand.Count Filter Topology QuaternionForms
open Submodule (span subset_span)
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type} {𝒰 : Ultrafilter I} {ε Λ σ τ : ℝ}

variable (k 𝒰) in
def Fam : Submonoid (I → Sys Ω) := ⟨⟨{X | Systems k 𝒰 X}, Systems.mul⟩, Systems.one⟩

open Classical in
variable (k 𝒰) in
def toFam (X : I → Sys Ω) : Fam k 𝒰 := if h : Systems k 𝒰 X then ⟨X, h⟩ else 1

theorem toFam_eq {X} (h : Systems k 𝒰 X) : toFam k 𝒰 X = ⟨X, h⟩ := by simp [toFam, h]

variable (k 𝒰) in
abbrev model : Model k (Fam k 𝒰) I := ⟨𝒰, (Fam k 𝒰).subtype, (·.2), toFam k 𝒰, fun h => by simp [toFam_eq h]⟩

variable [Complete Ω] [Products Ω] [Exact k]

local notation "K" => Op k.lin
local notation "ι" => emb (Op k.lin) (Op Ω)

variable {X : Sys Ω} {S : Finset (Op Ω)} in
theorem exists_part (h : Rep k X S) (V) (e : 0 < ε) : ∃ Y T, Rep k Y T ∧ Y.IsSub k X ∧ sp K T ≤ sp K S ⊓ V ∧
    ∃ r > 0, X.rank = r * tail K 1 S ∧ Y.rank = r * tail K 1 T ∧ X.size - Y.size ≤ r * (corank K S V + 2 * ε) := by
  obtain ⟨_, le, ⟨T, rfl⟩, near⟩ := Rk.exists_fg_near (X := sp K S ⊓ V) (Y := ⊥) (ne_top_of_le_ne_top Rk_finsetSpan_ne_top (Rk.mono_left inf_le_left))
    (ENNReal.ofReal_pos.2 e).ne'
  replace near : corank K S (sp K T) ≤ corank K S V + ε := ENNReal.toReal_le_of_le_ofReal (add_nonneg corank_nonneg e.le) <| by
    grw [ENNReal.ofReal_add corank_nonneg e.le, ← near, Rk.triangle _ (sp K S ⊓ V)]; simp [corank]
  obtain ⟨z, p, ⟨n, r, a, span⟩, b⟩ := h.fresh T
  rw [← norm_pos_iff] at n
  obtain ⟨c, small, m⟩ := Variety.exists_of_Rk_lt (x := z) (Y := sp K (T * {ι p})) (r := ‖p‖ * (corank K S V + 2 * ε)) <| by
    rw [← Finset.coe_singleton, ← sp, span, ENNReal.lt_ofReal_iff_toReal_lt Rk_finsetSpan_ne_top]
    exact (corank_mul_const (sep_union.2 ⟨a, b⟩)).trans_lt (by gcongr; linarith)
  obtain ⟨d, dvd, mem, gen⟩ : ∃ d, d ∣ 1 - c ∧ z * ι d ∈ sp K (T * {ι p}) ∧ sp K (T * {ι p}) ≤ sp K {z * ι d} := by
    choose f e using fun t : ↥(T * {ι p}) => (mem_finsetSpan_singleton k).1 (span.ge (hull_mul_le_of_sep (le.trans inf_le_left) b a (subset_span t.2)))
    obtain ⟨d, i⟩ := exists_eq_img (Submodule.fg_span (R := (K)ᵐᵒᵖ) ((Set.finite_range f).insert (1 - c)))
    refine ⟨d, mem_img.1 (i ▸ subset_span (by simp)), ?_, finsetSpan_le.2 fun t m => ?_⟩
    · exact Submodule.span_induction (p := fun d _ => z * ι d ∈ _) (by rintro _ (rfl | ⟨t, rfl⟩); exacts [by simpa [mul_sub] using m, e t ▸ subset_span t.2])
        (by simp) (fun _ _ _ _ h k => by simpa [mul_add] using add_mem h k) (fun a _ _ h => by simpa [mul_assoc] using Submodule.smul_mem _ a h) (i.ge (self_mem_img d))
    · obtain ⟨a, v⟩ := mem_img.1 (i.le (subset_span (.inr ⟨⟨t, m⟩, rfl⟩)))
      exact (mem_finsetSpan_singleton k).2 ⟨a, by rw [mul_assoc, ← map_mul, ← v, e]⟩
  have eq := gen.antisymm' (finsetSpan_le.2 (by simpa using mem))
  have rank {X z S} (r : Realises k X z) (a : Sep S {ι p}) (e : sp K {z} = sp K (S * {ι p})) : X.rank = ‖p‖ * tail K 1 S := by
    rw [r.rank, ← tail_mul_const one_pos a, ← (tail_mono e.le).antisymm (tail_mono e.ge), tail_one_eq (z := z) (subset_span (by simp)) (by simp)]
  have big := rank r a span
  obtain ⟨x, s, rfl, ker⟩ := r
  have real : Realises k (sys (ι (s * d)).range x.ker) (z * ι d) := ⟨x, _, rfl, by ext v; simpa using SetLike.ext_iff.1 ker fun _ => ι d (v ())⟩
  refine ⟨_, T, ⟨_, p, norm_pos_iff.1 n, real, b, eq⟩, Sys.isSub_sys (const_range k _) (by simp [Op.range_mul_le]) _, le, _, n, big, rank real b eq, ?_⟩
  obtain ⟨w, v⟩ := dvd
  simp only [Sys.size_sys, Op.rk_range, OpHom.rank_map]
  linarith [rank_sylvester s d, v ▸ rank_mul_le_left d w, norm_sub_norm_le 1 c, norm_one (α := K)]

variable (k 𝒰) in
structure Counting where
  hull : (I → Sys Ω) → ℝ → ℝ
  counter : Counter K (Op Ω) 𝒰
  tail_eq {X : I → Sys Ω} {M : I → Finset (Op Ω)} {Λ : ℝ} : (∀ n, Rep k (X n) (M n)) → 0 < Λ → counter.tail M Λ = share k 𝒰 M * (hull X Λ / Λ)
  bases {s : Set (Fam k 𝒰)} : s.Countable → ∃ (P : I → Sys Ω) (κ : I → ℝ), (∀ n, ∃ Z, Rep k (P n) Z ∧ 1 ∈ Z) ∧ (∀ n, 0 < κ n) ∧
    (∀ N, Systems k 𝒰 N → ∀ Λ ≥ 0, hull (P * N) Λ ≤ hull N Λ) ∧ ∀ N ∈ s, (∀ Λ ≥ 0, hullIn k 𝒰 (P * N) κ Λ = hull N Λ) ∧
    ((∀ ε > 0, ∃ Λ > 0, hull N Λ ≤ ε * Λ) → ∀ (Y : I → Sys Ω) σ c Λ, (∀ᶠ n in 𝒰, (Y n).IsSub k (P n * N.1 n)) →
      Tendsto (fun n => (Y n).rank / (P n * N.1 n).rank) 𝒰 (𝓝 σ) → Tendsto (fun n => ((P n * N.1 n).size - (Y n).size) / (P n * N.1 n).rank / κ n) 𝒰 (𝓝 c) →
      0 < σ → 0 ≤ Λ → hull N Λ ≤ σ * hull Y Λ + c)

variable (k 𝒰) in
def rows : Submonoid (Fam k 𝒰) where
  carrier := {X | ∃ Z : I → Finset (Op Ω), (∀ n, Rep k (X.1 n) (Z n)) ∧ 1 ≤ Z}
  one_mem' := ⟨1, fun _ => .one, le_rfl⟩
  mul_mem' := fun ⟨V, r, o⟩ ⟨W, s, e⟩ => have ⟨g, a⟩ := exists_separatedFamilies_smul W V
    ⟨V * g • W, fun n => (r n).mul ((s n).copy _) (a.symm.1 n), o.trans (le_mul_of_one (one_le_copy e g) _)⟩

namespace Counting
variable (𝓢 : Counting k 𝒰) {X Y : Fam k 𝒰} {M N Z : I → Finset (Op Ω)}

theorem exists_reads (X Y : Fam k 𝒰) : ∃ P κ, Systems k 𝒰 P ∧ (∀ n, 0 < κ n) ∧ (∀ Λ ≥ 0, 𝓢.hull X Λ = hullIn k 𝒰 (P * X) κ Λ) ∧
    ∀ Λ ≥ 0, 𝓢.hull Y Λ = hullIn k 𝒰 (P * Y) κ Λ :=
  have ⟨P, κ, r, p, _, h⟩ := 𝓢.bases (s := {X, Y}) (by simp)
  ⟨P, κ, .of_forall fun n => let ⟨_, r, o⟩ := r n; r.over o, p, fun Λ l => ((h X (by simp)).1 Λ l).symm, fun Λ l => ((h Y (by simp)).1 Λ l).symm⟩

def meter : HullFunction (Fam k 𝒰) where
  toFun X := 𝓢.hull X
  nonneg X Λ l := have ⟨_, _, o, p, e, _⟩ := 𝓢.exists_reads X X; e Λ l ▸ hullIn_nonneg (o.mul X.2) p l
  le X Λ l := have ⟨_, _, o, p, e, _⟩ := 𝓢.exists_reads X X; e Λ l ▸ hullIn_le (o.mul X.2) p l
  mono X Λ Λ' l q := have ⟨_, _, o, p, e, _⟩ := 𝓢.exists_reads X X; e Λ l ▸ e Λ' (l.trans q) ▸ hullIn_mono (o.mul X.2) p l q
  concave X Λ Λ' a b l l' x y q := by
    have ⟨_, _, o, p, e, _⟩ := 𝓢.exists_reads X X
    rw [e _ l, e _ l', e _ (by positivity)]; exact (concaveOn_hullIn (o.mul X.2) p).2 l l' x y q
  dvd := by
    rintro X _ Λ ⟨Y, rfl⟩ l
    have ⟨_, _, o, p, e, e'⟩ := 𝓢.exists_reads X (X * Y)
    rw [e _ l, e' _ l, Submonoid.coe_mul, ← mul_assoc]; exact hullIn_le_mul (o.mul X.2) p (Exact.rich k) Y.2 l

theorem le_of_covers (h : ∀ᶠ n in 𝒰, Sys.Covers k 0 (Y.1 n) (X.1 n)) : 𝓢.meter.HullLe₂ X Y := fun M Λ l => by
  have ⟨P, κ, o, p, e, e'⟩ := 𝓢.exists_reads (X * M) (Y * M)
  refine (e Λ l).trans_le (le_of_le_of_eq (le_of_tendsto_of_tendsto (tendsto_hullIn (o.mul (X * M).2) p l) (tendsto_hullIn (o.mul (Y * M).2) p l) ?_) (e' Λ l).symm)
  filter_upwards [h, o.mul M.2] with n h m
  exact div_le_div_of_nonneg_right (by simpa [mul_left_comm] using h _ m _ (mul_nonneg l (p n).le)) (p n).le

theorem le_one (h : ∀ᶠ n in 𝒰, (X.1 n).Over k k) : 𝓢.meter.HullLe₂ X 1 :=
  𝓢.le_of_covers (h.mono fun n h M m Λ l => by simp [mul_comm (X.1 n), Sys.hull_mul_const (Exact.rich k) m.source h l])

theorem exists_base (s : Set (Fam k 𝒰)) (c : s.Countable) : ∃ T, (model k 𝒰).IsBase 𝓢.meter T {X | ∀ ε > 0, ∃ Λ > 0, 𝓢.meter X Λ ≤ ε * Λ} s ∧ T.sys ∈ rows k 𝒰 := by
  obtain ⟨P, κ, r, p, small, h⟩ := 𝓢.bases c
  choose Z r one using r
  have o : Systems k 𝒰 P := .of_forall fun n => (r n).over (one n)
  refine ⟨⟨⟨P, o⟩, κ, p⟩, ⟨fun M Λ l => by rw [one_mul]; exact small M M.2 Λ l, fun m => (h _ m).1 _, fun {X} m fin Y Y' σ c Λ y z l => ?_⟩, Z, r, fun n => Finset.one_subset.2 (one n)⟩
  replace y := y.and (o.mul X.2)
  have lim {f : I → ℝ} {b} (h : ∀ᶠ n in 𝒰, f n ∈ Set.Icc 0 b) : ∃ v ∈ Set.Icc 0 b, Tendsto f 𝒰 (𝓝 v) := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map f) h
  obtain ⟨σ', ⟨s0, s1⟩, share⟩ := lim (f := fun n => (Y n).rank / (P n * X.1 n).rank)
    (y.mono fun n ⟨y, o⟩ => ⟨div_nonneg (Sys.rank_nonneg _) o.pos.le, (div_le_iff₀ o.pos).2 y.2.2.1⟩)
  obtain ⟨c', ⟨-, c1⟩, corank⟩ := lim (f := fun n => ((P n * X.1 n).size - (Y n).size) / (P n * X.1 n).rank / κ n)
    (y.mono fun n ⟨y, o⟩ => ⟨div_nonneg (div_nonneg (sub_nonneg.2 y.2.1.size_le) o.pos.le) (p n).le, (div_le_iff₀ (p n)).2 ((div_le_iff₀ o.pos).2 y.2.2.2)⟩)
  obtain rfl | s0 := s0.eq_or_lt
  · refine le_add_of_nonneg_of_le (mul_nonneg z (HullFunction.nonneg _ _ l)) (((h X m).1 Λ l).ge.trans ?_)
    refine (le_of_tendsto_of_tendsto (tendsto_hullIn (o.mul X.2) p l) (corank.add (share.const_mul Λ)) (y.mono fun n ⟨y, o⟩ => ?_)).trans (by simpa)
    have := p n
    exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (y.2.1.cost_raw_le_size_sub_add_mul_rank (mul_nonneg l this.le)) o.pos.le) this.le).trans_eq (by simp; field_simp)
  have e := y.mono fun n y => y.1.1 (s0.trans_le s1).ne'
  have := (𝓢.le_of_covers (Y := Y') (X := ⟨Y, Eventually.mp Y'.2 (e.mono fun _ e h => e ▸ h)⟩) (e.mono fun n (e : Y'.1 n = Y n) => by rw [e]; exact .refl _ _)).le l
  exact ((h X m).2 fin Y σ' c' Λ (y.mono fun _ y => y.1.2.1) share corank s0 l).trans (add_le_add (mul_le_mul_of_nonneg s1 this s0.le (HullFunction.nonneg _ _ l)) c1)

structure Spans (σ : ℝ) (X : Fam k 𝒰) (M : I → Finset (Op Ω)) : Prop where
  share : share k 𝒰 M = σ
  rep : σ ≠ 0 → ∃ Y : Fam k 𝒰, (∀ n, Rep k (Y.1 n) (M n)) ∧ 𝓢.meter.HullLe₂ X Y ∧ 𝓢.meter.HullLe₂ Y X

theorem spans_toFam {Y} (r : ∀ n, Rep k (Y n) (M n)) : 𝓢.Spans (share k 𝒰 M) (toFam k 𝒰 Y) M :=
  ⟨rfl, fun z => ⟨_, by rwa [toFam_eq (systems_of_share r z)], .rfl, .rfl⟩⟩

theorem exists_spans (e : share k 𝒰 M = σ) : ∃ X, 𝓢.Spans σ X M := ⟨_, e ▸ 𝓢.spans_toFam fun n => (exists_sys k (M n)).choose_spec⟩

theorem share_of_one (o : 1 ≤ M) : share k 𝒰 M = 1 := share_eq_one fun n => tail_one (Finset.one_subset.1 (o n))
theorem share_mul (o : 1 ≤ Z) (M) : share k 𝒰 (M * Z) = share k 𝒰 M := congrArg (limUnder _) (funext fun n => tail_one_mul (Finset.one_subset.1 (o n)) _)

theorem share_single {q : I → Op Ω} (t : Tendsto (‖q ·‖) 𝒰 (𝓝 σ)) : share k 𝒰 (single q) = σ :=
  (t.congr fun n => (tail_one_eq (k := k) (S := {q n}) (subset_span (by simp)) (by simp)).symm).limUnder_eq

theorem spans_of_rep (r : ∀ n, Rep k (X.1 n) (M n)) (o : 1 ≤ M) : 𝓢.Spans 1 X M := ⟨share_of_one o, fun _ => ⟨X, r, .rfl, .rfl⟩⟩

theorem exists_sets (X : Fam k 𝒰) (U) : ∃ M, 𝓢.Spans 1 X M ∧ 1 ≤ M ∧ Apt U M := by
  have (n : I) : ∃ Y S, Rep k Y S ∧ 1 ∈ S ∧ ((X.1 n).Over k ⊤ → ∃ Q, Q.Over k k ∧ X.1 n * Q = Y) := by
    by_cases o : (X.1 n).Over k ⊤
    exacts [let ⟨Q, S, q, r, m⟩ := exists_rep o; ⟨_, S, r, m, fun _ => ⟨Q, q, rfl⟩⟩, ⟨1, 1, .one, by simp, (absurd · o)⟩]
  choose Y M r o h using this
  obtain ⟨g, a⟩ := exists_separatedFamilies_smul M U
  have one := one_le_copy (Z := M) (fun n => Finset.one_subset.2 (o n)) g
  refine ⟨_, ⟨share_of_one one, fun _ => ⟨⟨Y, .of_forall fun n => (r n).over (o n)⟩, fun n => (r n).copy _, ?_, ?_⟩⟩, one, a.symm⟩ <;>
    refine 𝓢.le_of_covers (Eventually.mono X.2 fun n x M m Λ l => ?_) <;> obtain ⟨Q, q, e⟩ := h n x <;>
    simp [← e, mul_right_comm _ Q, Sys.hull_mul_const (Exact.rich k) (x.mul m).source q l]

namespace Spans
variable {𝓢} (s : 𝓢.Spans σ X M)
include s

theorem nonneg : 0 ≤ σ := s.share ▸ ge_of_tendsto' (tendsto_share k 𝒰 M) fun _ => tail_nonneg

theorem tail (p : 0 < Λ) : σ * 𝓢.meter X Λ = Λ * 𝓢.counter.tail M Λ := by
  obtain rfl | z := eq_or_ne σ 0
  · simp [𝓢.tail_eq (fun n => (exists_sys k (M n)).choose_spec) p, s.share]
  obtain ⟨Y, r, a, b⟩ := s.rep z
  rw [𝓢.tail_eq r p, s.share, (a.le p.le).antisymm (b.le p.le)]; simp only [meter]; field_simp

theorem mul (t : 𝓢.Spans 1 Y Z) (o : 1 ≤ Z) (a : Apt M Z) : 𝓢.Spans σ (X * Y) (M * Z) := ⟨(share_mul o M).trans s.share, fun z =>
  have ⟨X', r, x, x'⟩ := s.rep z
  have ⟨Y', r', y, y'⟩ := t.rep one_ne_zero
  ⟨X' * Y', fun n => (r n).mul (r' n) (a.1 n), x.mul y, x'.mul y'⟩⟩

theorem le (t : 𝓢.Spans σ Y N) (z : σ ≠ 0) (h : 𝓢.counter.Sub M N) : 𝓢.meter.HullLe₂ X Y := fun C Λ l => by
  obtain rfl | p := l.eq_or_lt
  · simp
  obtain ⟨Z, c, o, a⟩ := 𝓢.exists_sets C (M ⊔ N)
  rw [separatedFamilies_sup_left] at a
  refine le_of_mul_le_mul_left ?_ (s.nonneg.lt_of_ne' z)
  grw [(s.mul c o a.1).tail p, (t.mul c o a.2).tail p, (h Z a.1 a.2).tail_le p]

theorem congr (e : Volume.share k 𝒰 N = σ) (h : 𝓢.counter.Sub M N) (h' : 𝓢.counter.Sub N M) : 𝓢.Spans σ X N := ⟨e, fun z =>
  have ⟨_, t⟩ := 𝓢.exists_spans e
  (t.rep z).imp fun _ ⟨r, a, b⟩ => ⟨r, (s.le t z h).trans a, b.trans (t.le s z h')⟩⟩

theorem quot {q : I → Op Ω} (t : 𝓢.Spans τ Y (single q * M)) (e : σ = 1) (r : Tendsto (‖q ·‖) 𝒰 (𝓝 τ)) : 𝓢.meter.Quot τ Y X := fun C Λ l => by
  obtain rfl | p := l.eq_or_lt
  · simp
  obtain ⟨Z, c, o, a⟩ := 𝓢.exists_sets C (M ⊔ single q * M)
  rw [separatedFamilies_sup_left] at a
  have := tail_le_quot (𝓒 := 𝓢.counter) r p (M * Z)
  rw [← mul_assoc] at this
  subst e
  linear_combination (s.mul c o a.1).tail p - (t.mul c o a.2).tail p + Λ * this

theorem exists_minimiser [Unbounded (𝒰 : Filter I)] {g 𝒜 l} {P : Fam k 𝒰 → Prop} {v : I → Op Ω} (t : 𝓢.Spans τ Y (single v * M)) (pads : (model k 𝒰).Pads g 𝒜 l) (late : ∀ᶠ T in l, T.sys ∈ rows k 𝒰 ∧ P T.sys)
    (mono : ∀ {X Y}, 𝓢.meter.HullLe₂ X Y → g.HullLe₂ X Y) (x : ∀ Y, 𝓢.meter.HullLe₂ Y X → Y ∈ 𝒜) (s0 : 0 < σ) (t0 : 0 < τ) (p : 0 < Λ) (e : 0 < ε) (U) :
    ∃ (B Z X' N : _) (y : I → Op Ω) (σ' ρ c : ℝ), P B ∧ 𝓢.Spans 1 B Z ∧ 1 ≤ Z ∧ Apt (M ⊔ U) Z ∧ 𝓢.Spans σ' X' N ∧
      (∀ n, sp K (N n) ≤ sp K (M n * Z n) ⊓ (ideal K (y n)).comap (lmul K (v n))) ∧ Tendsto (‖y ·‖) 𝒰 (𝓝 ρ) ∧ 0 ≤ c ∧
      c + Λ * ρ ≤ τ * Λ ∧ c + Λ * ρ ≤ τ * g Y Λ + ε ∧ ∀ u ≥ 0, σ * g X u ≤ σ' * g X' u + c := by
  obtain ⟨X₀, r, a, a'⟩ := s.rep s0.ne'
  obtain ⟨Y₀, r', -, b⟩ := t.rep t0.ne'
  have := pads.neBot
  obtain ⟨T, ⟨⟨Z, z, one⟩, good⟩, parts, near⟩ := (late.and ((pads.parts (s := {X₀}) (by simp) (by simpa using x _ a')).and
    (((pads.tendsto Y₀ p.le).const_mul τ).eventually_le_const (lt_add_of_pos_right _ e)))).exists
  obtain ⟨Z, z, one, apt, apt'⟩ : ∃ Z : I → Finset (Op Ω), (∀ n, Rep k (T.sys.1 n) (Z n)) ∧ 1 ≤ Z ∧ Apt (M ⊔ U) Z ∧ Apt (single v * M) Z :=
    have ⟨g, a⟩ := exists_separatedFamilies_smul Z (M ⊔ U ⊔ single v * M); ⟨g • Z, fun n => (z n).copy _, one_le_copy one g, separatedFamilies_sup_left.1 a.symm⟩
  replace r n : Rep k ((T.sys * X₀).1 n) (M n * Z n) := mul_comm X₀ _ ▸ (r n).mul (z n) ((separatedFamilies_sup_left.1 apt).1.1 n)
  replace r' n : Rep k ((T.sys * Y₀).1 n) (v n • (M n * Z n)) := by
    rw [← Finset.singleton_mul, ← mul_assoc, mul_comm T.sys]; exact (r' n).mul (z n) (apt'.1 n)
  have big : Tendsto (fun n => Volume.tail K 1 (M n * Z n)) 𝒰 (𝓝 σ) := (share_mul one _).trans s.share ▸ tendsto_share k 𝒰 (M * Z)
  have lim : Tendsto (fun n => Λ * Volume.tail K (Λ * T.κ n) (v n • (M n * Z n))) 𝒰 (𝓝 (τ * (model k 𝒰).read T Y₀ Λ)) :=
    (((share_mul one _).trans t.share ▸ tendsto_share k 𝒰 (single v * M * Z)).mul ((model k 𝒰).tendsto_read T Y₀ p.le)).congr fun n => by
      rw [(r' n).tail_eq (mul_pos p (T.pos n)), ← Finset.singleton_mul, ← mul_assoc {v n}]; field_simp; rfl
  obtain ⟨η, e0, null⟩ := exists_null 𝒰
  choose y min using fun n => exists_tail_lt («K» := K) (S := v n • (M n * Z n)) (mul_pos p (T.pos n)) (lt_add_of_pos_right _ (e0 n))
  obtain ⟨ρ, -, norm⟩ := exists_tendsto_norm 𝒰 y
  choose X' N rep sub le w w0 rank rank' size using fun n => exists_part (r n) ((ideal K (y n)).comap (lmul K (v n))) (mul_pos (e0 n) (T.pos n))
  obtain ⟨θ, lim, small⟩ : ∃ θ : I → ℝ, Tendsto θ 𝒰 (𝓝 (τ * (model k 𝒰).read T Y₀ Λ - Λ * ρ)) ∧
      ∀ n, corank K (M n * Z n) ((ideal K (y n)).comap (lmul K (v n))) + 2 * (η n * T.κ n) ≤ θ n * T.κ n := by
    refine ⟨_, by simpa only [mul_zero, add_zero] using (lim.sub (norm.const_mul Λ)).add (null.const_mul (Λ + 2)), fun n => ?_⟩
    have := (div_lt_iff₀ (mul_pos p (T.pos n))).1 (lt_sub_iff_add_lt.2 (min n))
    rw [corank, finsetSpan_smul, Rk.map_left, ← corank] at this
    linarith
  refine ⟨_, Z, _, N, y, _, ρ, _, good, 𝓢.spans_of_rep z one, one, apt, 𝓢.spans_toFam rep, le, norm,
    ge_of_tendsto' lim fun n => nonneg_of_mul_nonneg_left ((small n).trans' (add_nonneg corank_nonneg (by linarith [mul_pos (e0 n) (T.pos n)]))) (T.pos n), ?_, ?_, fun u l => ?_⟩
  · rw [sub_add_cancel]; exact mul_le_mul_of_nonneg_left (hullIn_le (T.sys * Y₀).2 T.pos p.le) t0.le
  · linear_combination near + τ * (mono b).le p.le
  have := ((mono a).le l).trans <| (parts _ rfl).le (Y := X') ((big.eventually_const_lt s0).mono fun n q => ⟨sub n, (size n).trans <|
    (mul_le_mul_of_nonneg_left (small n) (w0 n).le).trans_eq (by simp only [Submonoid.subtype_apply, rank, Pi.div_apply]; field_simp)⟩)
    (((tendsto_share k 𝒰 N).div big s0.ne').congr fun n => by simp only [Submonoid.subtype_apply, rank, rank', Pi.div_apply, mul_div_mul_left _ _ (w0 n).ne'])
    (lim.div big s0.ne') l
  grw [this]; exact le_of_eq (by field_simp)

end Spans
end Counting
end FormsAsCovers.Blur.Long
