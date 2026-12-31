import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.ApproximateInclusions
import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings
import Gln.GaussianModel.AllRanks.Variety.LimitDimensions

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {K F₁ F ι : Type} [OpField K] [OpField F₁] [OpField F] [Consts K F] {A B E Z Z' : Set F} {δ δ' r r' ρ η : ℝ} {n : ℕ} {P P' z z' : F}

theorem exists_swap (J J' : Site ↪ Site) (d : ∀ s t, J s ≠ J' t) :
    ∃ g : 𝔖, (∀ s, g (J s) = J' s) ∧ (∀ s, g (J' s) = J s) ∧ ∀ s, (∀ t, J t ≠ s) → (∀ t, J' t ≠ s) → g s = s :=
  let e : Site ⊕ Site ↪ Site := ⟨Sum.elim J J', J.injective.sumElim J'.injective d⟩
  ⟨.viaEmbedding (.sumComm ..) e, fun s => Equiv.Perm.viaEmbedding_apply _ e (.inl s), fun s => Equiv.Perm.viaEmbedding_apply _ e (.inr s),
    fun s a b => Equiv.Perm.viaEmbedding_apply_of_notMem _ e s (by rintro ⟨t | t, h⟩; exacts [a t h, b t h])⟩

theorem even_ne_odd (s t) : GaussianFoundations.TestsBoundedBy.even s ≠ GaussianFoundations.TestsBoundedBy.odd t := disjoint_halves.ne_of_mem ⟨s, rfl⟩ ⟨t, rfl⟩

namespace Close

variable (K) in
theorem of_finite (f : A.Finite) : ∃ r, Close K 0 r A ∅ := ⟨_, ENNReal.toReal_nonneg, 0, by simp, (ENNReal.ofReal_toReal (ne_top f le_rfl)).ge⟩

theorem tens_right (h : Close K δ 0 A B) (f : E.Finite) : Close K δ 0 (Variety.tens A E) (Variety.tens B E) := by simpa using h.tens (of_finite K f).choose_spec

theorem move_iff (J) (f : A.Finite) : Close K δ r (move J '' A) ∅ ↔ Close K δ r A ∅ := by
  obtain ⟨g, e⟩ := exists_move_on J f.countable
  rw [image_congr e]
  exact ⟨fun h => by simpa [image_image] using h.copy g⁻¹, fun h => by simpa using h.copy g⟩

theorem move_single (J) : Close K δ r {move J z} ∅ ↔ Close K δ r {z} ∅ := by simpa using move_iff (K := K) J (finite_singleton z)

theorem mul_const (z : F) (c : K) : Close K 0 ‖c‖ {z * emb K F c} ∅ := by
  obtain ⟨q, reg⟩ := OpField.regular c
  exact ⟨norm_nonneg _, 0, by simp, rank_quasi_mul reg ▸ Rk_span_le_norm (by rw [smul_eq, MulOpposite.unop_op, mul_assoc, ← map_mul, ← mul_assoc, reg]; simp)⟩

theorem add (h : Close K δ r {z} ∅) (k : Close K δ' r' {z'} ∅) : Close K (δ + δ') (r + r') {z + z'} ∅ :=
  (h.sup (k.subset le_rfl (empty_subset _))).mono (singleton_subset_iff.2 (add_mem (subset_span (.inl rfl)) (subset_span (.inr rfl)))) subset_span

theorem exists_sub (h : Close K δ r {z} {P}) (l : r < r') : ∃ c : K, Close K δ r' {z - P * emb K F c} ∅ := by
  obtain ⟨p, y, n, h⟩ := h
  obtain ⟨a, small, m⟩ := exists_of_Rk_lt (h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg p).2 l))
  obtain ⟨u, m, w, i, e⟩ := Submodule.mem_sup.1 m
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 m
  have : Close K δ 0 {w} ∅ := ⟨le_rfl, y, n, (Rk.eq_zero (by simpa [Submodule.span_singleton_le_iff_mem] using i)).trans_le zero_le⟩
  refine ⟨c.unop, (((mul_const z a).add this).weaken (by simp) (by linarith)).subset (singleton_subset_iff.2 ?_) le_rfl⟩
  rw [eq_sub_of_add_eq' e]; simp only [smul_eq, MulOpposite.unop_op, mem_singleton_iff]; abel

end Close

variable (K) in
theorem exists_constantOfNorm (n : ℕ) : ∃ e : K, 0 < n → ‖e‖ = (n : ℝ)⁻¹ ∧ ∃ u v : Fin n → K, ∑ i, u i * e * v i = 1 := by
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨U, -, u, -⟩ := Hall.exists_units (R := K) (ι := Fin (n + 1)) countable_empty
    exact ⟨U 0 0, fun _ => ⟨eq_inv_of_mul_eq_one_right (by simpa using u.norm_corner (x := 1) (by simp) 0), (U · 0), U 0, by simp [u.mul, u.sum]⟩⟩

variable (K) in
def thin (n : ℕ) (A : Set F) : Set F := tens A {emb K F (exists_constantOfNorm K n).choose}

theorem Close.thin (h : Close K δ (n * r) A B) (p : 0 < n) : Close K (δ / n) r (thin K n A) (thin K n B) :=
  (h.const _).weaken (by rw [((exists_constantOfNorm K n).choose_spec p).1, inv_mul_eq_div]) (by rw [((exists_constantOfNorm K n).choose_spec p).1, inv_mul_cancel_left₀ (by positivity)])

theorem Close.of_const {c : K} {u v : Fin n → K} (h : Close K δ r (Variety.tens A {emb K F c}) ∅) (e : ∑ i, u i * c * v i = 1) (f : A.Finite) :
    Close K (n * δ) (n * r) A ∅ := by
  have := Close.iUnion fun i => image_empty _ ▸ h.lmul (od (emb K F (u i)))
  rw [Fintype.card_fin] at this
  refine (Close.move_iff GaussianFoundations.TestsBoundedBy.even f).1 (this.mono (image_subset_iff.2 fun s m => ?_) subset_span)
  change ev s ∈ span _ _
  rw [← mul_one (ev s), ← map_one od, ← map_one (emb K F), ← e, map_sum, map_sum, Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  convert Submodule.smul_mem _ (MulOpposite.op (od (v i))) (subset_span 
    ((mem_iUnion (s := fun i => (od (emb K F (u i)) * ·) '' Variety.tens A {emb K F c})).2 ⟨i, _, mul_mem_tens m rfl, rfl⟩)) using 1
  simp only [smul_eq, MulOpposite.unop_op, map_mul, map_oddEmbedding, mul_assoc]; exact (commute_evenEmbedding_oddEmbedding ..).left_comm _

variable (K) in
structure Generates (n : ℕ) (η : ℝ) (A : Set F) (P : F) : Prop where
  mem : {P} ⊆ (span Kᵐᵒᵖ (thin K n A) : Set F)
  close : Close K (η / n) 0 (thin K n A) {P}

theorem Generates.weaken (h : Generates K n η A P) (l : η ≤ δ) : Generates K n δ A P := ⟨h.1, h.2.weaken (by gcongr) le_rfl⟩

theorem exists_generates (h : Close K η (n * r) A ∅) (p : 0 < n) (f : A.Finite) (l : r ≤ 1) (lt : r < r') :
    ∃ (P : F) (a : K), Generates K n η A P ∧ a * a = a ∧ P * emb K F a = P ∧ ‖a‖ ≤ r' := by
  obtain ⟨z, y, small, k⟩ := h.thin p
  rw [thin.eq_1 K n ∅, empty_tens, Submodule.span_empty, bot_sup_eq] at k
  obtain ⟨P, m, gen⟩ := exists_generators (n := 1) (Submodule.fg_span (finite_tens f (finite_singleton _))) one_pos (k.trans (by simpa))
  obtain ⟨a, rank, i⟩ := exists_of_Rk_lt (((Rk.mono_left ((Submodule.span_singleton_le_iff_mem ..).2 (m 0))).trans k).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg z).2 lt))
  obtain ⟨q, reg⟩ := OpField.regular a
  have idem : q * a * (q * a) = q * a := by rw [mul_assoc, ← mul_assoc a, reg]
  refine ⟨P 0 * emb K F (q * a), q * a, ⟨singleton_subset_iff.2 (Submodule.smul_mem _ (.op (q * a)) (m 0)), le_rfl, y, small,
    (Rk.anti_right (sup_le (span_le.2 (range_subset_iff.2 (Fin.forall_fin_one.2 ?_))) le_sup_right)).trans (gen.trans_le zero_le)⟩, idem,
    by rw [mul_assoc, ← map_mul, idem], (rank_mul_le_right ..).trans rank.le⟩
  refine Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, Submodule.smul_mem _ (.op (1 - q * a)) i, ?_⟩
  have := congrArg (P 0 * emb K F ·) reg
  simp only [smul_eq, MulOpposite.unop_op, map_sub, map_mul, map_one] at this ⊢
  linear_combination (norm := noncomm_ring) this

variable [Consts F₁ F]

local notation "x" => emb F₁ F

variable (F₁) in
def KeepsDimension (n : ℕ) (ρ : ℝ) (P : F) : Prop := ∀ ⦃δ r⦄, Close F₁ δ r {P} ∅ → ρ ≤ r + n * δ

theorem KeepsDimension.move (h : KeepsDimension F₁ n ρ P) (J) : KeepsDimension F₁ n ρ (move J P) := fun _ _ k => h ((Close.move_single J).1 k)

theorem KeepsDimension.kernel (h : KeepsDimension F₁ n ρ P) {a : F₁} (e : P * x a = P) (k : Close F₁ δ r E ∅) (y : F) :
    ∃ w : F₁, ‖w‖ ≤ ‖a‖ - ρ + r + n * (δ + ‖y‖) ∧ ∀ ξ, a ∣ ξ → P * x ξ ∈ span F₁ᵐᵒᵖ E ⊔ ideal F₁ y → w ∣ ξ := by
  let L : F₁ →ₗ[F₁ᵐᵒᵖ] F := ⟨⟨(P * x ·), by simp [mul_add]⟩, by simp [mul_assoc]⟩
  let J := span F₁ᵐᵒᵖ E ⊔ ideal F₁ y
  obtain ⟨w, eq⟩ := exists_eq_img (saturated_iff_fg.1 (Rk.closed_closure (img a ⊓ J.comap L)))
  refine ⟨w, ?_, fun ξ d m => mem_img.1 (eq ▸ Rk.le_closure _ ⟨mem_img.2 d, m⟩)⟩
  have sum := Rk.map_add_comap (f := L) (Y := ⊥) (Y' := J) bot_le (img a)
  rw [← Rk.closure_left (_ ⊓ _), eq, Rk_img, Rk_img] at sum
  have le : ‖w‖ ≤ ‖a‖ := (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 (le_add_self.trans sum.le)
  have : Close F₁ ‖y‖ (‖a‖ - ‖w‖) {P} E := ⟨by linarith, y, le_rfl,
    (Rk.mono_left ((Submodule.span_singleton_le_iff_mem _ ((img a).map L)).2 ⟨a, mem_img.2 dvd_rfl, e⟩)).trans
      ((ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top sum).trans (ENNReal.ofReal_sub _ (norm_nonneg _)).symm).le⟩
  linarith [h (this.trans k)]

variable [Consts K F₁] (tower : ∀ a, emb F₁ F (emb K F₁ a) = emb K F a)
include tower

theorem Close.extend (h : Close K δ r A B) : Close F₁ δ r A B := by
  obtain ⟨p, y, n, l⟩ := h
  refine ⟨p, y, n, le_trans (by simp) ((Rk_image_le (Y' := span F₁ᵐᵒᵖ B ⊔ ideal F₁ y) (emb K F₁ : K →+* F₁) (.id F) (by simp [tower]) A fun z m => ?_).trans l)⟩
  obtain ⟨a, i, b, j, rfl⟩ := Submodule.mem_sup.1 m
  exact Submodule.add_mem_sup (by simpa using map_mem_span (emb K F₁ : K →+* F₁) (.id F) (by simp [tower]) i) j

theorem Generates.rich (h : Generates K n η A P) (p : 0 < n) (f : A.Finite) : KeepsDimension F₁ n (excess F₁ n A ∅ - η) P := fun δ r k => by
  obtain ⟨-, u, v, e⟩ := (exists_constantOfNorm K n).choose_spec p
  have := (h.2.extend tower).trans k
  rw [thin, ← tower] at this
  have := (this.of_const (u := (emb K F₁ <| u ·)) (v := (emb K F₁ <| v ·)) (by simpa using congrArg (emb K F₁) e) f).excess (by simpa using k.1)
  rw [mul_add, mul_div_cancel₀ _ (by positivity)] at this; linarith

theorem Generates.exists_rep (h : Generates K n η A P') (k : Generates K n η B P) (p : 0 < n) (q : 0 < η) (l : Close F₁ η (n * η) (tens {z} A) (od '' B)) :
    ∃ ζ, Close F₁ (2 * η / n) (2 * η) {ev z * od P' - od P * x ζ} ∅ := by
  obtain ⟨g, e⟩ := exists_assoc
  have assoc (A B C : Set F) : (g • ·) '' tens (tens A B) C = tens A (tens B C) := by
    simp only [tens_eq, image_image2]; exact image2_assoc fun a b c => by simp only [map_mul, smul_mul', (e _).1, (e _).2.1, (e _).2.2, mul_assoc]
  have := (l.const (emb K F₁ (exists_constantOfNorm K n).choose)).copy g
  rw [← one_tens, assoc, assoc, tower, (by simp : ∀ a, ‖emb K F₁ a‖ = ‖a‖), ((exists_constantOfNorm K n).choose_spec p).1, inv_mul_cancel_left₀ (by positivity)] at this
  have := ((((Close.refl _).mono (tens_subset_span subset_span h.1) subset_span).extend tower).trans this).trans ((k.2.tens_right finite_one).comm.extend tower)
  rw [tens_pair, one_tens, image_singleton] at this
  exact (this.weaken (le_of_eq (by ring)) le_rfl).exists_sub (by linarith)

theorem KeepsDimension.pull (h : KeepsDimension F₁ n ρ P) {a : F₁} (e : P * x a = P) (k : Close F₁ δ' r' E ∅) (l : Close K δ r Z Z') {S S' : Set F₁}
    (left : ∀ ξ ∈ S, a ∣ ξ ∧ ∃ z ∈ Z, z - P * x ξ ∈ span F₁ᵐᵒᵖ E) (right : ∀ z ∈ Z', ∃ ξ ∈ S', a ∣ ξ ∧ z - P * x ξ ∈ span F₁ᵐᵒᵖ E) :
    Close K (‖a‖ - ρ + r' + n * (δ' + δ)) r S S' := by
  obtain ⟨p, y, small, l⟩ := l
  obtain ⟨w, rank, ker⟩ := h.kernel e k y
  let L : F₁ →ₗ[Kᵐᵒᵖ] F := ⟨⟨(P * x ·), by simp [mul_add]⟩, by simp [mul_assoc, tower]⟩
  let J : Submodule Kᵐᵒᵖ F := ⟨(span F₁ᵐᵒᵖ E ⊔ ideal F₁ y).1, fun c z m => by
    simpa [tower] using Submodule.smul_mem (span F₁ᵐᵒᵖ E ⊔ ideal F₁ y) (.op (emb K F₁ c.unop)) m⟩
  let Y := (span Kᵐᵒᵖ S' ⊓ ideal K a).map L ⊔ J
  refine ⟨p, w, by grw [rank, small], ?_⟩
  calc _ ≤ Rk (span Kᵐᵒᵖ S) (span Kᵐᵒᵖ S ⊓ Y.comap L) := Rk.anti_right fun ξ ⟨i, m⟩ => by
        obtain ⟨_, ⟨ξ', j, rfl⟩, z, m, e⟩ := Submodule.mem_sup.1 m
        refine Submodule.mem_sup.2 ⟨ξ', j.1, ξ - ξ', ker _ (dvd_sub (span_le (p := ideal K a).2 (left · · |>.1) i) j.2) ?_, add_sub_cancel ..⟩
        change L (ξ - ξ') ∈ J; rwa [map_sub, ← e, add_sub_cancel_left]
    _ ≤ Rk (span Kᵐᵒᵖ Z ⊔ Y) Y := by
        rw [Rk.self_inf, ← Rk.map_left]
        refine Rk.mono_left ((Submodule.map_span_le ..).2 fun ξ m => ?_)
        obtain ⟨-, z, i, j⟩ := left ξ m
        exact sub_sub_cancel z (L ξ) ▸ Submodule.sub_mem_sup (subset_span i) (Submodule.mem_sup_right (Submodule.mem_sup_left j))
    _ ≤ _ := by
        rw [sup_comm, Rk.self_sup]
        refine (Rk.anti_right (sup_le (span_le.2 fun z m => ?_) fun z (m : y ∣ z) =>
          Submodule.mem_sup_right (T := J) (Submodule.mem_sup_right (T := ideal F₁ y) m))).trans l
        obtain ⟨ξ, i, d, j⟩ := right z m
        exact Submodule.mem_sup.2 ⟨_, ⟨ξ, ⟨subset_span i, d⟩, rfl⟩, _, Submodule.mem_sup_left j, add_sub_cancel ..⟩

theorem stage [Fintype ι] {z P' : ι → F} {ζ : ι → F₁} {A : ι → Set F} {B : ι → Set F₁} {a : F₁} {S S' : Finset ι} (p : 0 < n) (fin : ∀ k, (B k).Finite)
    (rich : KeepsDimension F₁ n (‖a‖ - η) P) (e : P * x a = P) (gen : ∀ k, Generates K n η (A k) (P' k))
    (rep : ∀ k, a ∣ ζ k ∧ Close F₁ (η / n) η {ev (z k) * od (P' k) - P * x (ζ k)} ∅)
    (l : Close K δ (n * r) (⋃ k ∈ S, tens {z k} (tens (A k) (x '' B k))) (⋃ k ∈ S', tens {z k} (tens (A k) (x '' B k)))) :
    Close K (δ + (3 * Fintype.card ι + 1) * η) r (⋃ k ∈ S, tens {ζ k} (B k)) (⋃ k ∈ S', tens {ζ k} (B k)) := by
  classical
  obtain ⟨g, g₁, g₂, g₃⟩ := exists_swap GaussianFoundations.TestsBoundedBy.odd ((GaussianFoundations.TestsBoundedBy.odd.trans GaussianFoundations.TestsBoundedBy.odd).trans GaussianFoundations.TestsBoundedBy.even) fun _ _ => (even_ne_odd _ _).symm
  have swap (z a b c : F) : g • (ev (ev z * od (ev a * od b)) * od c) = ev (ev z * od (ev a * od c)) * od b := by
    have h₁ : g • ev (ev z) = ev (ev z) := by
      simp only [ev, moveHom_apply, move_move']; exact smul_move (fun s => g₃ (GaussianFoundations.TestsBoundedBy.even (GaussianFoundations.TestsBoundedBy.even s))
        (fun _ => (even_ne_odd _ _).symm) fun _ => GaussianFoundations.TestsBoundedBy.even.injective.ne (even_ne_odd _ _).symm) _
    have h₂ : g • ev (od (ev a)) = ev (od (ev a)) := by
      simp only [ev, od, moveHom_apply, move_move']; exact smul_move (fun s => g₃ (GaussianFoundations.TestsBoundedBy.even (GaussianFoundations.TestsBoundedBy.odd (GaussianFoundations.TestsBoundedBy.even s)))
        (fun _ => (even_ne_odd _ _).symm) fun _ => GaussianFoundations.TestsBoundedBy.even.injective.ne (GaussianFoundations.TestsBoundedBy.odd.injective.ne (even_ne_odd _ _).symm)) _
    have h₃ : g • ev (od (od b)) = od b := by simp only [ev, od, moveHom_apply, move_move']; exact smul_move g₂ _
    have h₄ : g • od c = ev (od (od c)) := by simp only [ev, od, moveHom_apply, move_move']; exact smul_move g₁ _
    simp only [map_mul, smul_mul', h₁, h₂, h₃, h₄, mul_assoc, (commute_evenEmbedding_oddEmbedding (od (od c)) b).eq]
  have eq (z : F) (A B : Set F) : (g • ·) '' thin K n (tens {z} (tens A B)) = tens (tens {z} (thin K n A)) B := by
    simp only [thin, tens_eq, image2_singleton_left, image2_singleton_right, image_image2, image2_image_left, swap]
  have one := (l.thin p).copy g
  simp only [thin.eq_1 K n (iUnion _), iUnion_tens, image_iUnion] at one
  simp only [← thin.eq_1, eq] at one
  have two (k) : Close K (η / n) 0 (⋃ _ : k ∈ S', tens (tens {z k} (thin K n (A k))) (x '' B k)) (⋃ k ∈ S', tens (tens {z k} {P' k}) (x '' B k)) := by
    by_cases m : k ∈ S'
    · exact ((((gen k).2.tens_right (finite_singleton _)).comm).tens_right ((fin k).image _)).subset (iUnion_subset fun _ => le_rfl) (subset_iUnion₂_of_subset k m le_rfl)
    · exact ((Close.refl _).subset (by simp [m]) le_rfl).weaken (gen k).2.nonneg le_rfl
  have three := (one.trans (.iUnion two)).mono (A' := ⋃ k ∈ S, tens (tens {z k} {P' k}) (x '' B k)) (iUnion₂_subset fun k m =>
    (tens_subset_span (tens_subset_span subset_span (gen k).1) subset_span).trans (Submodule.span_mono (subset_iUnion₂_of_subset k m le_rfl))) subset_span
  have near (k b) : ev a ∣ ev (ζ k) * od b ∧ ev (ev (z k) * od (P' k)) * od (x b) - ev P * x (ev (ζ k) * od b) ∈
      span F₁ᵐᵒᵖ (⋃ k, {ev (ev (z k) * od (P' k) - P * x (ζ k))}) := by
    refine ⟨(map_dvd ev (rep k).1).mul_right _, ?_⟩
    convert Submodule.smul_mem _ (MulOpposite.op (od b)) (subset_span ((mem_iUnion (s := fun k => {ev (ev (z k) * od (P' k) - P * x (ζ k))})).2 ⟨k, rfl⟩)) using 1
    simp only [smul_eq, MulOpposite.unop_op, map_mul, map_sub, map_ev, map_oddEmbedding, sub_mul, mul_assoc]
  refine ((rich.move GaussianFoundations.TestsBoundedBy.even).pull tower (a := ev a) (by rw [map_ev]; exact (map_mul ev ..).symm.trans (congrArg ev e))
    (.iUnion fun k => (Close.move_single GaussianFoundations.TestsBoundedBy.even).2 (rep k).2) three ?_ ?_).weaken (le_of_eq (by rw [norm_hom]; field_simp; ring)) (by simp)
  all_goals simp only [tens_pair, mem_iUnion₂, mem_tens]
  · rintro _ ⟨k, m, _, rfl, b, i, rfl⟩; exact ⟨(near k b).1, _, ⟨k, m, _, rfl, _, ⟨b, i, rfl⟩, rfl⟩, (near k b).2⟩
  · rintro _ ⟨k, m, _, rfl, _, ⟨b, i, rfl⟩, rfl⟩; exact ⟨_, ⟨k, m, _, rfl, b, i, rfl⟩, near k b⟩

end FormsAsCovers.Blur.True
