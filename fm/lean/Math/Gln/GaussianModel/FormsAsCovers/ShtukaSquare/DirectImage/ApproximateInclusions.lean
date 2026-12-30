import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Automorphisms

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {K F F' J J' ι σ : Type} [OpField K] [OpField F] [OpField F'] [Consts K F] [Consts K F'] {A A' B B' V : Set F} {δ δ' r r' v v' ε μ : ℝ}

theorem tens_single (s : F) (A) : tens {s} A = (ev s * ·) '' (od '' A) := by simp [tens_eq, image_image]
theorem tens_pair (s s' : F) : tens {s} {s'} = {ev s * od s'} := by simp [tens_eq]
theorem iUnion_tens {ι : Sort*} (A : ι → Set F) (B) : tens (⋃ i, A i) B = ⋃ i, tens (A i) B := by simp only [tens_eq, image2_iUnion_left]

namespace Close

theorem mono (h : Close K δ r A B) (a : A' ⊆ span Kᵐᵒᵖ A) (b : B ⊆ span Kᵐᵒᵖ B') : Close K δ r A' B' :=
  ⟨h.1, h.2.imp fun _ h => ⟨h.1, (Rk.mono (span_le.2 a) (sup_le_sup_right (span_le.2 b) _)).trans h.2⟩⟩

theorem subset (h : Close K δ r A B) (a : A' ⊆ A) (b : B ⊆ B') : Close K δ r A' B' := h.mono (a.trans subset_span) (b.trans subset_span)

theorem refl (A : Set F) : Close K 0 0 A A := ⟨le_rfl, 0, by simp⟩

theorem nonneg (h : Close K δ r A B) : 0 ≤ δ := h.2.elim fun _ h => (norm_nonneg _).trans h.1

theorem excess (h : Close K δ (μ * r) A B) (p : 0 ≤ r) : excess K μ A B ≤ r + δ := h.2.elim fun _ h => (excess_le p h.2).trans (by linarith [h.1])

theorem sup (h : Close K δ r A B) (k : Close K δ' r' A' (B ∪ A)) : Close K (δ + δ') (r + r') (A ∪ A') B :=
  ((k.union.trans h.union).subset (by grind) le_rfl).weaken (add_comm ..).le (add_comm ..).le

theorem iUnion [Fintype ι] {A : ι → Set F} (h : ∀ i, Close K δ r (A i) B) : Close K (Fintype.card ι * δ) (Fintype.card ι * r) (⋃ i, A i) B := by
  classical
  suffices ∀ S : Finset ι, Close K (S.card * δ) (S.card * r) (⋃ i ∈ S, A i) B by simpa using this .univ
  intro S
  induction S using Finset.induction with
  | empty => simpa using (refl B).subset (empty_subset _) le_rfl
  | insert i S n k => simpa [n, add_mul, union_comm] using k.sup ((h i).subset le_rfl subset_union_left)

theorem lmul (h : Close K δ r A B) (s : F) : Close K δ r ((s * ·) '' A) ((s * ·) '' B) := by
  obtain ⟨p, y, n, l⟩ := h
  refine ⟨p, s * y, (rank_mul_le_right ..).trans n, (Rk.mono (Submodule.map_span (Variety.lmul K s) A).ge ?_).trans ((Rk.map_le ..).trans l)⟩
  rw [Submodule.map_sup, Submodule.map_span]
  exact sup_le_sup_left (Submodule.map_le_iff_le_comap.2 fun _ => mul_dvd_mul_left s) _

theorem hom (h : Close K δ r A B) (φ : F →ₒ F') (c : ∀ a, φ (emb K F a) = emb K F' a) : Close K δ r (φ '' A) (φ '' B) := by
  obtain ⟨p, y, n, l⟩ := h
  refine ⟨p, φ y, by simpa, (Rk_image_le (.id K) (φ : F →+ F') (by simp [c]) A fun x m => ?_).trans l⟩
  obtain ⟨a, i, b, j, rfl⟩ := Submodule.mem_sup.1 m
  rw [map_add]; exact Submodule.add_mem_sup (map_mem_span (.id K) (φ : F →+ F') (by simp [c]) i) (map_dvd φ j)

theorem tens (h : Close K δ r A B) (k : Close K δ' r' V ∅) : Close K (δ + δ') (r' * r) (tens A V) (tens B V) := by
  obtain ⟨p, y, n, l⟩ := h; obtain ⟨p', y', n', l'⟩ := k
  obtain ⟨u, a, b, k⟩ := exists_ideal_sup K (ev y) (od y')
  rw [norm_hom, norm_hom] at k; rw [Submodule.span_empty, bot_sup_eq] at l'
  refine ⟨by positivity, u, by linarith, (Rk_tens_le (fun x m v i => ?_) (fun x v m => Submodule.mem_sup_right (b ?_)) l').trans
    ((mul_le_mul_right l _).trans (ENNReal.ofReal_mul p').ge)⟩
  · obtain ⟨c, m', d, j, rfl⟩ := Submodule.mem_sup.1 m
    rw [map_add, add_mul]; exact Submodule.add_mem_sup (ev_mul_mem (fun _ m => subset_span (mul_mem_tens m i)) m') (a ((map_dvd ev j).mul_right _))
  · rw [commute_evenEmbedding_oddEmbedding]; exact (map_dvd od m).mul_right _

theorem comm (h : Close K δ r (Variety.tens A A') (Variety.tens B B')) : Close K δ r (Variety.tens A' A) (Variety.tens B' B) := by
  let g : 𝔖 := GaussianFoundations.TestsBoundedBy.halves.permCongr (.sumComm ..)
  have a (s : F) : g • ev s = od s := smul_move (by simp [g, GaussianFoundations.TestsBoundedBy.even, GaussianFoundations.TestsBoundedBy.odd]) s
  have b (s : F) : g • od s = ev s := smul_move (by simp [g, GaussianFoundations.TestsBoundedBy.even, GaussianFoundations.TestsBoundedBy.odd]) s
  have e (A A' : Set F) : (g • ·) '' Variety.tens A A' = Variety.tens A' A := by
    simp only [tens_eq, image_image2, smul_mul', a, b]; exact image2_comm fun _ _ => (commute_evenEmbedding_oddEmbedding ..).symm
  simpa only [e] using h.copy g

theorem tens₂ (h : Close K δ r A B) (k : Close K δ r' A' B') (b : Close K δ v B ∅) (b' : Close K δ v' B' ∅) :
    Close K (5 * δ) ((r' + v') * r + v * r') (Variety.tens A A') (Variety.tens B B') := ((h.tens (k.trans b')).trans (k.tens b).comm).weaken (by linarith) le_rfl

theorem const (h : Close K δ r A B) (e : K) : Close K (‖e‖ * δ) (‖e‖ * r) (Variety.tens A {emb K F e}) (Variety.tens B {emb K F e}) := by
  obtain ⟨p, y, n, l⟩ := h
  have apart : ev y ⫫ od (emb K F e) := (lies_move _ (Nominal.lies _)).apart (lies_move _ (Nominal.lies _)) (by simpa using disjoint_halves)
  refine ⟨by positivity, ev y * od (emb K F e), by rw [apart.rank_mul, norm_hom, norm_hom, show ‖emb K F e‖ = ‖e‖ by simp, mul_comm]; gcongr,
    (Rk_tens_le (Z := ⊥) (r := ‖e‖) (fun x m v i => ?_) (by simp) ?_).trans ((mul_le_mul_right l _).trans (ENNReal.ofReal_mul (norm_nonneg _)).ge)⟩
  · obtain ⟨c, m', _, ⟨d, rfl⟩, rfl⟩ := Submodule.mem_sup.1 m
    rw [map_add, add_mul]
    exact Submodule.add_mem_sup (ev_mul_mem (fun _ m => subset_span (mul_mem_tens m i)) m') ⟨ev d, by rw [map_mul, (commute_evenEmbedding_oddEmbedding ..).right_comm, i]⟩
  · obtain ⟨q, reg⟩ := OpField.regular e
    exact rank_quasi_mul reg ▸ Rk_span_le_norm (by rw [smul_eq, MulOpposite.unop_op, ← map_mul, ← mul_assoc, reg]; simp)

end Close

variable [Fintype σ] [Serves K F] {d : ℕ} [NeZero d] [Nonempty σ] {U : Ultrafilter J} {U' : Ultrafilter J'} {X : Tower K F U σ d} {X' : Tower K F U' σ d} [Fintype ι]

theorem Tower.Above.uniform_one (h : X.Above X') (t : σ → ℚ) (a : ι → σ → ℚ) (p : 0 < ε) : ∀ᶠ n in U', ∀ᶠ i in U, ∀ (s : F) (g : ι → F) (δ r),
    Close K δ (X'.κ n * r) (tens {s} (X'.pad t n)) (X'.row g a n) → Close K (δ + ε) (X.κ i * (X.v / X'.v * r + ε)) (tens {s} (X.pad t i)) (X.row g a i) := by
  have v := X.v_pos; have v' := X'.v_pos
  obtain ⟨B, m⟩ := h.exists_meter
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt (half_pos p) (Fintype.card ι)
  obtain ⟨e, c, le⟩ := ((h.controls m t (half_pos p)).and (eventually_all.2 fun j => m.le (a j) q)).exists
  filter_upwards [c, eventually_all.2 le] with n c le
  filter_upwards [c, eventually_all.2 le] with i ⟨w, nw, c⟩ le s g δ r ⟨z, y, ny, l⟩
  have κ1 : (0 : ℝ) < X'.κ n := Nat.cast_pos.2 (X'.κ_pos n)
  rw [mul_nonneg_iff_of_pos_left κ1] at z
  have one : Close K (δ + ε / 2) (X.κ i * (X.v / X'.v * r + ε / 2)) (tens {ev s} (X.pad t i)) (tens (X'.row g a n) (B e i)) := by
    obtain ⟨u, yu, wu, nu⟩ := exists_ideal_sup K (ev y) (ev (ev s) * w)
    have sp (s : F) (A) : span Kᵐᵒᵖ (tens {s} A) = (span Kᵐᵒᵖ (od '' A)).map (lmul K (ev s)) := by rw [tens_single, Submodule.map_span]; rfl
    refine ⟨by positivity, u, by rw [norm_hom] at nu; linarith [rank_mul_le_right (ev (ev s)) w], ?_⟩
    rw [sp, Rk.map_left] at l ⊢
    rw [← Rk.self_inf] at l
    have f := (X.finite t i).image od
    rw [ENNReal.le_ofReal_iff_toReal_le (ne_top f le_rfl) (by positivity)]
    replace l : rk _ _ / X'.κ n ≤ r := (div_le_iff₀' κ1).2 (ENNReal.toReal_le_of_le_ofReal (by positivity) l)
    refine le_trans (rk_mono f le_rfl le_rfl (sup_le ?_ fun x k => Submodule.mem_sup_right (wu (mul_dvd_mul_left _ k))))
      ((c (_ ⊓ (span Kᵐᵒᵖ (X'.row g a n) ⊔ ideal K y).comap (lmul K (ev s))) inf_le_left).trans (by gcongr))
    rw [← Submodule.map_le_iff_le_comap, ← times_map]
    exact (times_mono (Submodule.map_le_iff_le_comap.2 inf_le_right)).trans ((times_sup ..).trans_le (sup_le_sup (times_span ..).le ((times_ideal dvd_rfl).trans yu)))
  have two : excess K (X.κ i) (tens (X'.row g a n) (B e i)) (X.row (ev <| g ·) a i) < ε / 2 := by
    rw [row, iUnion_tens]
    refine (excess_iUnion ..).trans_lt ((Finset.sum_le_card_nsmul _ _ η fun j _ => ?_).trans_lt (by simpa using small))
    refine (excess_mono le_rfl (subset_of_eq ?_) (subset_iUnion_of_subset j (tens_single ..).ge)).trans ((excess_lmul (ev (ev (g j))) ..).trans (le j).le)
    rw [tens_single]; simp only [tens_eq, image_image2, image2_image_left, map_mul, mul_assoc]
  obtain ⟨γ, eq⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.even ((countable_range g).insert s)
  have back {s : F} (e : ev s = γ • s) (A) : (GaussianFoundations.TestsBoundedBy.spare γ⁻¹ • ·) '' tens {ev s} A = tens {s} A := by
    have a (γ : 𝔖) (s : F) : GaussianFoundations.TestsBoundedBy.spare γ • ev s = ev (γ • s) := (move_smul _ (by simp) s).symm
    have b (γ : 𝔖) (s : F) : GaussianFoundations.TestsBoundedBy.spare γ • od s = od s := smul_move (by simp) s
    rw [e]; simp only [tens_single, image_image, smul_mul', a, b, inv_smul_smul]
  have := (one.trans (.of_excess (by simp) two)).copy (GaussianFoundations.TestsBoundedBy.spare γ⁻¹)
  simp only [row, image_iUnion, back (eq s (.inl rfl)), fun j => back (eq (g j) (.inr ⟨j, rfl⟩))] at this
  exact this.weaken (by linarith) (by linarith)

theorem Tower.Above.uniform (h : X.Above X') (a : ι → σ → ℚ) (p : 0 < ε) : ∀ᶠ n in U', ∀ᶠ i in U, ∀ (g : ι → F) (S S' : Finset ι) (δ r),
    Close K δ (X'.κ n * r) (⋃ k ∈ S, tens {g k} (X'.pad (a k) n)) (⋃ k ∈ S', tens {g k} (X'.pad (a k) n)) →
      Close K (S.card * (δ + ε)) (X.κ i * (X.v / X'.v * r + S.card * ε)) (⋃ k ∈ S, tens {g k} (X.pad (a k) i)) (⋃ k ∈ S', tens {g k} (X.pad (a k) i)) := by
  classical
  have v := X.v_pos; have v' := X'.v_pos
  filter_upwards [eventually_all.2 fun k => h.uniform_one (a k) a p] with n h
  filter_upwards [eventually_all.2 h] with i h g S
  have κ1 : (0 : ℝ) < X'.κ n := Nat.cast_pos.2 (X'.κ_pos n)
  induction S using Finset.induction with
  | empty =>
    intro S' δ r l
    have := (mul_nonneg_iff_of_pos_left κ1).1 l.1
    exact ((Close.refl _).subset (by simp) le_rfl).weaken (by simp) (by positivity)
  | insert k S new ind =>
    rintro S' δ r ⟨z, y, ny, l⟩
    rw [Finset.set_biUnion_insert, Submodule.span_union, Rk.sup_left, ← sup_assoc, ← Submodule.span_union, ← Finset.set_biUnion_insert k S' fun k => tens {g k} (X'.pad (a k) n)] at l
    obtain ⟨f₁, f₂⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top l)
    replace l := ENNReal.toReal_le_of_le_ofReal z l
    rw [ENNReal.toReal_add f₁ f₂, ← div_le_iff₀' κ1, add_div] at l
    have mk {A B : Set F} (f : Rk (span Kᵐᵒᵖ A) (span Kᵐᵒᵖ B ⊔ ideal K y) ≠ ∞) :
        Close K δ (X'.κ n * ((Rk (span Kᵐᵒᵖ A) (span Kᵐᵒᵖ B ⊔ ideal K y)).toReal / X'.κ n)) A B :=
      ⟨by positivity, y, ny, by rw [mul_div_cancel₀ _ κ1.ne', ENNReal.ofReal_toReal f]⟩
    have one := (h k (g k) (fun k => if k ∈ S' then g k else 0) _ _ ((mk f₁).subset le_rfl (iUnion₂_subset fun k m =>
      subset_iUnion_of_subset k (by simp [m])))).mono (B' := ⋃ k ∈ S', tens {g k} (X.pad (a k) i)) subset_span <| iUnion_subset fun k => by
        dsimp only; split_ifs with m
        exacts [fun _ i => subset_span (mem_biUnion m i), tens_subset.2 (by simp)]
    have two := ind _ _ _ (mk f₂)
    rw [Finset.set_biUnion_insert k S' fun k => tens {g k} (X.pad (a k) i), union_comm] at two
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem new]
    refine (one.sup two).weaken (by push_cast; linarith) ?_
    grw [← l]; push_cast; linarith

end FormsAsCovers.Blur.True
