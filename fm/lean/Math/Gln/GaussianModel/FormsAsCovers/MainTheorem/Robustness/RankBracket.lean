import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SubquotientRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FiniteLevelModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.FormalLengths

noncomputable section
namespace FormsAsCovers.Summit.Robustness
open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound Filter Topology Finset FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True
open Ranks (Stage)
open Grand.Variety (late)
open scoped ENNReal
variable {ι β K Λ E Ω Ω' : Type} [Fintype β] [OpField K] [Ring Λ] [Ring E] {d k r N : ℕ} [NeZero d] {X : Polarised K Unit d}

variable (X E) in
structure Terms where
  limit : E →+* X.Lim
  good : Graded ℚ E
  onto (a : ℚ) : limit '' good.sec a = (sections X.Lim).sec a

namespace Terms
variable (𝓣 : Terms E X) {a : ℚ} {s : X.Lim} {A : Set (Row X.Lim k Ω)}

theorem exists_term (a s) : ∃ x ∈ 𝓣.good.sec a, (s = 0 → x = 0) ∧ (s ∈ (sections X.Lim).sec a → 𝓣.limit x = s) := by
  by_cases h : s ≠ 0 ∧ s ∈ (sections X.Lim).sec a
  · exact ((𝓣.onto a).ge h.2).imp fun _ k => ⟨k.1, (absurd · h.1), fun _ => k.2⟩
  exact ⟨0, zero_mem _, fun _ => rfl, fun m => by simp_all⟩

def term (a : ℚ) (s : X.Lim) : E := (𝓣.exists_term a s).choose

theorem term_mem (a s) : 𝓣.term a s ∈ 𝓣.good.sec a := (𝓣.exists_term a s).choose_spec.1
@[simp] theorem term_zero : 𝓣.term a 0 = 0 := (𝓣.exists_term a 0).choose_spec.2.1 rfl
theorem limit_term : s ∈ (sections X.Lim).sec a → 𝓣.limit (𝓣.term a s) = s := (𝓣.exists_term a s).choose_spec.2.2

abbrev row (x : Row X.Lim k Ω) : Row E k Ω := x.map (𝓣.term x.deg)
abbrev lift (P : Formal X.Lim k) : Formal E k := ⟨P.e, 𝓣.row '' P.gen, 𝓣.row '' P.rel⟩

def Good (A : Set (Row E k Ω)) : Prop := A.Finite ∧ ∀ x ∈ A, 0 ≤ x.deg ∧ ∀ ω i, x.q ω i ∈ 𝓣.good.sec x.deg

theorem good_row (h : Rows A) : 𝓣.Good (𝓣.row '' A) := ⟨h.1.image _, Set.forall_mem_image.2 fun x m => ⟨(h.2 x m).1, fun _ _ => term_mem ..⟩⟩

theorem limit_row (h : Rows A) : Row.map 𝓣.limit '' (𝓣.row '' A) = A :=
  (Set.image_image ..).trans (Set.EqOn.image_eq_self fun x m => by simp [Row.map, 𝓣.limit_term ((h.2 x m).2 _ _)])

variable {𝓣} in
theorem Good.rows {A : Set (Row E k Ω)} (h : 𝓣.Good A) : Rows (Row.map 𝓣.limit '' A) :=
  ⟨h.1.image _, Set.forall_mem_image.2 fun x m => (h.2 x m).imp_right fun g ω i => (𝓣.onto _).le ⟨_, g ω i, rfl⟩⟩
end Terms

variable (𝓣 : Terms E X) (𝒰 : Ultrafilter ι) {L : ι → Stage r} [∀ i, Gauged (L i).c.R] (T : ∀ i, Carrier (L i).𝒜 (L i).c.R E k) (ω : ∀ i, (L i).G)
  (base : β → ∀ i, (L i).G) (M : Presentation X.Lim Λ k) (G : Gauge Λ)

abbrev degree (t : ℚ) (b : β) (i : ι) : (L i).G := (t : ℝ) • ω i + base b i

structure HasFormalLengths : Prop where
  finite (i src) : ((T i).lat src).IsFinite
  len (P : Formal E k) : 𝓣.Good P.gen → 𝓣.Good P.rel → ∀ t,
    .ofReal ((P.map 𝓣.limit).len M G t) = ∑ b, gap 𝒰 (fun i => ((T i).top (ω i) P).row (degree ω base t b i)) fun i => ((T i).bot (ω i) P).row (degree ω base t b i)
  nil {a s} : s ∈ 𝓣.good.sec a → ∀ t b,
    gap 𝒰 (fun i => ((T i).nil.row (degree ω base (t - a) b i)).map ((T i).fix s)) (fun i => (T i).nil.row (degree ω base t b i)) = 0

variable (N) in
structure HodgeRowReading where
  ψ (i : ι) : (L i).G → (L i).G
  regrades (i) : Sub.ActsOnRegrading (L i).𝒜 (T i).fn (ψ i)
  index : ℕ → β
  eq : ∀ n ∈ Icc 1 N, ∀ i, ψ i (n • (L i).h) = degree ω base n (index n) i
  unit (i) : (L i).κ.unit = ∅

variable {𝒰 T ω base M G}

namespace HodgeRowReading
variable (R : HodgeRowReading N T ω base) {P P' : Formal E k}

abbrev top (P : Formal E k) : Subs fun i => onColumns P.Ω (T i).fn := fun i => ((T i).top (ω i) P).along ((R.regrades i).onColumns _)
abbrev bot (P : Formal E k) : Subs fun i => onColumns P.Ω (T i).fn := fun i => ((T i).bot (ω i) P).along ((R.regrades i).onColumns _)

abbrev mod (P : Formal X.Lim k) : ∀ i, (L i).Mod := Subs.sp (R.top (𝓣.lift P)) (R.bot (𝓣.lift P))

include R in
theorem steady {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (L i).c.R (V i)] {φ : ∀ i, (L i).B →+* Module.End (L i).c.R (V i)} (A : Subs φ) : A.IsSteady :=
  fun i => by simp [R.unit]
end HodgeRowReading

variable (𝒰 T ω base) in
def length (P : Formal E k) (t : ℚ) (b : β) : ℝ≥0∞ :=
  gap 𝒰 (fun i => ((T i).top (ω i) P).row (degree ω base t b i)) fun i => ((T i).bot (ω i) P).row (degree ω base t b i)

namespace HasFormalLengths
variable {𝓣} (h : HasFormalLengths 𝓣 𝒰 T ω base M G) (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (R : HodgeRowReading N T ω base) [Fintype Ω] {e t : ℚ} {A B : Set (Row E k Ω)}
  {A' B' : Set (Row X.Lim k Ω)} {σ : (∀ i, (L i).Mod) → ℝ} {w : ℚ} {P P' : Formal X.Lim k}
include h

theorem sum_length (a : 𝓣.Good A) (b : 𝓣.Good B) (x : Row.map 𝓣.limit '' A = A') (y : Row.map 𝓣.limit '' B = B') (e t) :
    ∑ b, length 𝒰 T ω base ⟨e, A, B⟩ t b = .ofReal ((Formal.mk e A' B').len M G t) := by subst x y; exact (h.len ⟨e, A, B⟩ a b t).symm

theorem subquotient_fit_lift (p : P.Fits (sections _) w) : Subs.Fit 𝒰 N (R.top (𝓣.lift P)) (R.bot (𝓣.lift P)) := by
  refine ⟨R.steady _, R.steady _, fun i D => ?_, fun n m => ?_⟩
  · have := (p.gen.1.image 𝓣.row).fintype
    simp only [Sub.along_row, Carrier.span, Sub.sum_row]; rw [iSup_subtype']
    exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun x _ => (h.finite i _).map ((T i).isMap_mat _) _) (Gauge.iSup_le_sum ..)
  have := ENNReal.sum_ne_top.1 ((h.sum_length (𝓣.good_row p.gen) (𝓣.good_row p.rel) rfl rfl P.e n).trans_ne ENNReal.ofReal_ne_top) (R.index n) (mem_univ _)
  simp only [length, ← R.eq n m] at this; exact this

include fin

theorem null (a : 𝓣.Good A) (c : Rows B') (x : Row.map 𝓣.limit '' A ⊆ B') (e t b) : length 𝒰 T ω base ⟨e, A, 𝓣.row '' B'⟩ t b = 0 :=
  sum_eq_zero_iff.1 ((h.sum_length a (𝓣.good_row c) rfl (𝓣.limit_row c) e t).trans (by simp [(within_of_subset x).len fin a.rows c])) b (mem_univ _)

theorem near (rank : Ranks.IsRank 𝒰 N σ) (p : P.Fits (sections _) w) (p' : P'.Fits (sections _) w) (f : P.Arrow P' (sections _)) :
    |σ (R.mod 𝓣 P) - σ (R.mod 𝓣 P')| ≤ N * ∑ n ∈ Icc 1 N, (P.len M G (n : ℕ) - P'.len M G n + 2 * f.coker.len M G n) := by
  let u (a b) := 𝓣.term (P.e - P'.e) (f.u a b)
  let push (A : Set (Row X.Lim k P.Ω)) : Set (Row E k P'.Ω) :=
    (fun x : Row _ k P.Ω => ⟨x.src, P.e - P'.e + x.deg, fun ω' i => ∑ ω, u ω' ω * x.q ω i⟩) '' (𝓣.row '' A)
  have lim {A} (a : Rows A) : Row.map 𝓣.limit '' push A = (·.mul (P.e - P'.e) f.u) '' A := by
    simp only [push, Set.image_image]; exact Set.image_congr fun x m => by simp [u, Row.map, Row.mul, 𝓣.limit_term (f.mem _ _), 𝓣.limit_term ((a.2 x m).2 _ _)]
  have good {A} (a : Rows A) : 𝓣.Good (push A) := ⟨(a.1.image _).image _, Set.forall_mem_image.2 fun x m => ((𝓣.good_row a).2 x m).imp (add_nonneg (sub_nonneg.2 f.le))
    fun g _ i => sum_mem fun ω _ => 𝓣.good.mul_mem (𝓣.term_mem ..) (g ω i)⟩
  have span (i A D) : (((T i).span (ω i) P.e (𝓣.row '' A)).row D).map ((T i).mat u) = ((T i).span (ω i) P'.e (push A)).row D := by rw [Carrier.span_mul]; rfl
  let S (A : Set (Row E k P'.Ω)) (t b i) := ((T i).span (ω i) P'.e A).row (degree ω base t b i)
  let C (t b i) := ((T i).bot (ω i) (𝓣.lift P')).row (degree ω base t b i)
  have top (t b) : gap 𝒰 (S (push P.gen) t b) (S (𝓣.row '' P'.gen) t b ⊔ C t b) = 0 :=
    nonpos_iff_eq_zero.1 ((gap_mono le_rfl fun _ => sup_le_sup_left le_sup_right _).trans (h.null fin (good p.gen) p'.gen ((lim p.gen).le.trans f.gen) P'.e t b).le)
  have bot (t b) : gap 𝒰 (fun i => (((T i).bot (ω i) (𝓣.lift P)).row (degree ω base t b i)).map ((T i).mat u)) (C t b) = 0 := by
    simp only [Sub.row_sup, Submodule.map_sup, span]
    refine nonpos_iff_eq_zero.1 ((gap_sup_le (S (push P.rel) t b) ..).trans (add_nonpos (h.null fin (good p.rel) p'.rel ((lim p.rel).le.trans f.rel) P'.e t b).le ?_))
    have key := tendsto_finsetSum univ fun a _ => tendsto_finsetSum univ fun c _ => (h.nil (s := u a c) (𝓣.term_mem ..) (t - P'.e) b) ▸ tendsto_gap ..
    refine le_of_tendsto_of_tendsto' (tendsto_gap ..) (by simpa only [sum_const_zero] using key) fun i => ?_
    have deg (e : ℚ) : degree ω base t b i - (e : ℝ) • ω i = degree ω base (t - e) b i := by simp only [degree, Rat.cast_sub]; module
    refine le_trans ?_ ((Gauge.pi ..).trans_le (sum_le_sum fun a _ => Gauge.iSup_le_sum ..))
    refine Gauge.mono _ (Submodule.map_le_iff_le_comap.2 fun ξ m a _ => ?_) (le_sup_of_le_right (by simp [deg]))
    simp only [SetLike.mem_coe, Carrier.mat_apply]
    exact Submodule.sum_mem_iSup fun c => ⟨_, by simpa [deg] using m c trivial, rfl⟩
  refine (Subs.rank_almost rank (h.subquotient_fit_lift R p) (h.subquotient_fit_lift R p') (fun i => (T i).isMap_mat u) (fun n m => by simpa only [S, C, ← R.eq n m, ← span] using! top n (R.index n))
    fun n m => by simpa only [C, ← R.eq n m] using! bot n (R.index n)).trans ?_
  gcongr with n m
  let ℓ (P b) := length 𝒰 T ω base P n b
  have rows := p.gen.mul (sub_nonneg.2 f.le) f.mem
  have real {Ω} [Fintype Ω] {A B} {A' B' : Set (Row X.Lim k Ω)} (a : 𝓣.Good A) (b : 𝓣.Good B) (x : Row.map 𝓣.limit '' A = A') (y : Row.map 𝓣.limit '' B = B') (e) :
      (∀ b, ℓ ⟨e, A, B⟩ b ≠ ∞) ∧ (Formal.mk e A' B').len M G n = ∑ b, (ℓ ⟨e, A, B⟩ b).toReal := by
    have eq := h.sum_length a b x y e n
    have top := ENNReal.sum_ne_top.1 (eq.trans_ne ENNReal.ofReal_ne_top)
    exact ⟨(top · (mem_univ _)), by rw [← ENNReal.toReal_sum top, eq, ENNReal.toReal_ofReal (len_nonneg fin (x ▸ a.rows) (y ▸ b.rows))]⟩
  obtain ⟨x, x'⟩ := real (𝓣.good_row p.gen) (𝓣.good_row p.rel) (𝓣.limit_row p.gen) (𝓣.limit_row p.rel) P.e
  obtain ⟨y, y'⟩ := real (𝓣.good_row p'.gen) (𝓣.good_row p'.rel) (𝓣.limit_row p'.gen) (𝓣.limit_row p'.rel) P'.e
  obtain ⟨-, z⟩ := real (good p.gen) (𝓣.good_row p'.rel) (lim p.gen) (𝓣.limit_row p'.rel) P'.e
  have split := len_union (e := P'.e) (t := n) fin p'.gen rows p'.rel
  rw [Set.union_eq_left.2 f.gen, Set.union_comm] at split
  let E (b) := (ℓ (𝓣.lift P) b).toReal + (ℓ (𝓣.lift P') b).toReal - 2 * (ℓ ⟨P'.e, push P.gen, 𝓣.row '' P'.rel⟩ b).toReal
  refine le_trans (b := E (R.index n)) (le_of_eq ?_) ((single_le_sum (fun b _ => ?_) (mem_univ _)).trans ?_)
  · simp only [Subs.error, E, ℓ, length, ← R.eq n m, Subs.row, Sub.along_row, span]; rfl
  · have one : ℓ ⟨P'.e, push P.gen, 𝓣.row '' P'.rel⟩ b ≤ ℓ (𝓣.lift P) b := (gap_triangle _ _ (C n b)).trans <| (add_le_add le_rfl (bot n b).le).trans <| by
      rw [add_zero]; exact limsup_le_limsup (.of_forall fun i => by dsimp only; rw [← span]; exact Gauge.map_le ..)
    have two : ℓ ⟨P'.e, push P.gen, 𝓣.row '' P'.rel⟩ b ≤ ℓ (𝓣.lift P') b :=
      (gap_mono le_sup_right (sup_idem _).le).trans (gap_null (top n b) gap_self).le
    linarith [ENNReal.toReal_mono (x b) one, ENNReal.toReal_mono (y b) two]
  · simp only [E, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    change P.len M G n = _ at x'; change P'.len M G n = _ at y' split
    linarith

omit fin in
theorem prod (rank : Ranks.IsRank 𝒰 N σ) (p : P.Fits (sections _) w) (p' : P'.Fits (sections _) w) (e : P.e = P'.e) : σ (R.mod 𝓣 (P.prod P')) = σ (R.mod 𝓣 P) + σ (R.mod 𝓣 P') := by
  have q := h.subquotient_fit_lift R (p.prod p' e)
  refine Subs.rank_sum rank (h.subquotient_fit_lift R p).isFit (h.subquotient_fit_lift R p').isFit q.isFit fun i =>
    (((h.subquotient_fit_lift R p).finite i).nonempty_sum ((h.subquotient_fit_lift R p').finite i) (q.finite i) (Nonempty.some ?_)).some
  let φ := (LinearEquiv.sumArrowLequivProdArrow P.Ω P'.Ω (L i).c.R (T i).V).symm.toLinearMap
  have a : IsMap (onColumns _ (T i).fn) (onColumns _ (T i).fn) (φ ∘ₗ .inl ..) := fun x _ => funext (Sum.rec (fun _ => rfl) fun _ => (map_zero ((T i).fn x)).symm)
  have b : IsMap (onColumns _ (T i).fn) (onColumns _ (T i).fn) (φ ∘ₗ .inr ..) := fun x _ => funext (Sum.rec (fun _ => (map_zero ((T i).fn x)).symm) fun _ => rfl)
  have span (A B) : (T i).span (ω i) P.e (𝓣.row '' (Row.inl '' A ∪ Row.inr '' B)) =
      ((T i).span (ω i) P.e (𝓣.row '' A)).map a ⊔ ((T i).span (ω i) P'.e (𝓣.row '' B)).map b := by
    rw [← e, Set.image_union, Carrier.span_union, ← (T i).span_image (ω i) (e' := P.e) (f := fun x => ⟨x.src, x.deg, Sum.elim x.q 0⟩) a (fun _ => rfl) (fun _ => rfl),
      ← (T i).span_image (ω i) (e' := P.e) (f := fun x => ⟨x.src, x.deg, Sum.elim 0 x.q⟩) b (fun _ => rfl) (fun _ => rfl)]
    · simp only [Set.image_image]; congr! 4 <;> (funext ω _; cases ω <;> simp)
    all_goals exact fun x => LinearMap.ext fun ξ => funext (Sum.rec (by simp [φ]) (by simp [φ]))
  have nil (A : Submodule (L i).c.R (T i).V) : Submodule.pi .univ (fun _ => A) = (Submodule.pi .univ fun _ => A).map (φ ∘ₗ .inl ..) ⊔
      (Submodule.pi .univ fun _ => A).map (φ ∘ₗ .inr ..) := by
    rw [Submodule.map_comp, Submodule.map_comp, ← Submodule.map_sup, ← LinearMap.prod_eq_sup_map]; ext; simp [φ]
  convert Sub.nonempty_sum (A := R.top (𝓣.lift P) i) (C := R.bot (𝓣.lift P) i) (A' := R.top (𝓣.lift P') i) (C' := R.bot (𝓣.lift P') i)
    (p := .funLeft _ _ Sum.inl) (q := .funLeft _ _ Sum.inr) a b (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩ using 3
  all_goals ext1; funext D; dsimp only [HodgeRowReading.top, HodgeRowReading.bot, Carrier.top, Carrier.bot, Sub.along_row]; rw [span]
  · rfl
  simp only [Sub.row_sup, Sub.map_row, Sub.along_row, Sub.pi_row, Submodule.map_sup, nil, ← e]; exact sup_sup_sup_comm ..

theorem isTaut (rank : Ranks.IsRank 𝒰 N σ) (z : N ≠ 0) : IsTaut M G ((Icc 1 N).image (↑)) w fun P => σ (R.mod 𝓣 P) / N := fun _ _ f p p' => by
  rw [← sub_div, abs_div, Nat.abs_cast, div_le_iff₀' (by positivity)]
  simpa [sum_add_distrib, mul_sum] using h.near fin R rank p p' f

theorem isBracket {σ : Bool → _} (rank : ∀ i, Ranks.IsRank 𝒰 N (σ i)) (z : N ≠ 0) : IsBracket M G ((Icc 1 N).image (↑)) w fun i P => σ i (R.mod 𝓣 P) / N := by
  have near {P P' : Formal X.Lim k} (f : P.Arrow P' (sections _)) (p : P.Fits (sections _) w) (p' : P'.Fits (sections _) w) (i) := h.isTaut fin R (rank i) z f p p'
  refine ⟨fun {Ω _ e A B C} p i => ?_, fun p p' e i => by rw [h.prod R (rank i) p p' e, add_div], fun f p p' i => by linarith [(abs_le.1 (near f p p' i)).1],
    fun f p p' z i => by have := (abs_le.1 (near f p p' i)).2; simp only [Formal.mass, z, sum_const_zero] at this ⊢; linarith⟩
  classical
  obtain ⟨⟨a, b⟩, c, low⟩ := (Formal.fits_iff.1 p).imp_left rows_union.1
  have d := rows_union.2 ⟨b, c⟩
  have one (x : Row X.Lim k Ω) : x.mul 0 (1 : Matrix Ω Ω X.Lim) = x := by simp [Row.mul, Matrix.one_apply]
  have key := near (P := ⟨e, A, B ∪ C⟩) (P' := ⟨e, A ∪ B, B ∪ C⟩) ⟨(1 : Matrix Ω Ω X.Lim), le_rfl, fun _ _ => by
    rw [Matrix.one_apply]; split; exacts [Graded.one_mem' .., zero_mem _], by simp [one], by simp [one]⟩
    (Formal.fits_iff.2 ⟨a, d, fun x m => low x (.inl m)⟩) (Formal.fits_iff.2 ⟨p.gen, d, low⟩) i
  simp only [Formal.mass, Formal.Arrow.coker, one, Set.image_id', len_union fin a b d, Set.union_eq_right.2 (Set.subset_union_left (s := B) (t := C)),
    (within_of_subset Set.subset_union_left).len fin b d, (within_of_subset (by grind)).len fin p.gen (rows_union.2 ⟨d, a⟩), add_zero, sub_self,
    sum_const_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at key
  rw [key, ← add_div]; gcongr
  let S (A : Set (Row X.Lim k Ω)) : Subs fun i => onColumns Ω (T i).fn := R.top (𝓣.lift ⟨e, A, C⟩)
  let Z (C : Set (Row X.Lim k Ω)) : Subs fun i => onColumns Ω (T i).fn := R.bot (𝓣.lift ⟨e, A, C⟩)
  have eq : S B ⊔ Z C = Z (B ∪ C) := by
    funext i; ext1; funext D; simp only [S, Z, Sub.along_row, Sub.row_sup, Set.image_union, Carrier.span_union, sup_assoc, Pi.sup_apply]
  have := Subs.rank_ext (A := S (A ∪ B)) (C := Z C) (A₁ := S B) (rank i) (h.subquotient_fit_lift R p) (fun i D => by simp [S, Set.image_union, Carrier.top, Carrier.span_union]) (R.steady _)
  rw [eq, add_comm] at this; exact this

end HasFormalLengths
end FormsAsCovers.Summit.Robustness
