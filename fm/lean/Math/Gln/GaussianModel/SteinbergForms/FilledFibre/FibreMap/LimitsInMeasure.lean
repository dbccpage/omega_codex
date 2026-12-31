import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.OuterMeasure

noncomputable section

namespace SteinbergForms.Filling.Map
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Lin.Sub MeasureTheory
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {G ι κ : Type} [Group G] {ε δ : ℝ} {D : Divisor n}

variable [Finite ι] [Finite κ] {A B : Y.Pt → K.Sub ι} {f : Y.Pt → K.Map κ ι}

theorem exists_perm [Fintype ι] [Fintype κ] (h : Y.IsMatrix D f) (g) : ∃ f' : Y.Pt → K.Map κ ι, Y.IsMatrix D f' ∧ ∀ y, (f' y).range = perm g (f y).range := by
  obtain ⟨a, m, e⟩ := h
  refine ⟨fun y => (perm g).onMap (f y), ⟨a.map (g • ·), fun _ _ => Y.perm_mem g (m ..), fun y => ?_⟩, fun y => ?_⟩
  · beta_reduce; rw [← e, Bop.perm_toMap]; rfl
  · simp [Lin.Map.range]

def IsRange (A : Y.Pt → K.Sub ι) : Prop :=
  ∃ (_ : Fintype ι) (D : _) (κ : Type) (_ : Fintype κ) (f : Y.Pt → K.Map κ ι), Y.IsMatrix D f ∧ A = fun y => (f y).range

namespace IsRange

theorem out [i : Fintype ι] : IsRange A → ∃ (D : _) (κ : Type) (_ : Fintype κ) (f : Y.Pt → K.Map κ ι), Y.IsMatrix D f ∧ A = fun y => (f y).range :=
  fun ⟨j, h⟩ => by obtain rfl := Subsingleton.elim i j; exact h

theorem range [Fintype ι] [Fintype κ] (h : Y.IsMatrix D f) : IsRange fun y => (f y).range := ⟨_, _, _, _, _, h, rfl⟩

theorem image [Fintype ι] [Fintype κ] {f : Y.Pt → K.Map ι κ} (h : Y.IsMatrix D f) (a : IsRange A) : IsRange fun y => (f y).image (A y) := by
  obtain ⟨_, _, _, g, k, rfl⟩ := a.out; simpa only [Lin.Map.range, Lin.Map.image_comp] using range (h.comp k)

theorem sup (a : IsRange A) (b : IsRange B) : IsRange fun y => A y ⊔ B y := by
  obtain ⟨_, D, _, _, f, h, rfl⟩ := a
  obtain ⟨E, _, _, g, k, rfl⟩ := b.out
  refine ⟨_, _, _, _, _, (h.mono le_sup_left).copair (k.mono le_sup_right), funext fun y => ?_⟩
  ext z; simp only [Lin.Map.mem_image, Lin.Sub.mem_sup, Lin.Map.copair_apply]
  exact ⟨fun ⟨_, ⟨x, _, a⟩, _, ⟨z, _, b⟩, e⟩ => ⟨Sum.elim x z, trivial, by simpa [a, b]⟩, fun ⟨x, _, e⟩ => ⟨_, ⟨_, trivial, rfl⟩, _, ⟨_, trivial, rfl⟩, e⟩⟩

protected theorem perm (g) : IsRange A → IsRange fun y => perm g (A y) := by
  rintro ⟨_, _, _, _, f, h, rfl⟩
  obtain ⟨_, k, e⟩ := exists_perm h g
  simpa only [e] using range k

theorem const (X : K.Sub ι) : IsRange fun _ : Y.Pt => X := by
  cases nonempty_fintype ι
  obtain ⟨f, e⟩ := FilledFibreForms.exists_act_ball (M := lat X) (by within)
  have : f.range = X := by simpa using congr(span $e)
  exact this ▸ range (.const (e ▸ by within))

theorem rk_mem : IsRange A → (fun y => rk (A y)) ∈ ranks Y := by
  rintro ⟨_, D, _, _, f, ⟨a, m, e⟩, rfl⟩
  obtain ⟨r, b, h, q⟩ := Y.exists_rank_eq fun i j => ⟨D, m i j⟩
  simpa only [← e, q] using! (ranks Y).smul_mem r (rank_mem h)

theorem exc_mem_ranks (a : IsRange A) (b : IsRange B) : (fun y => exc (A y) (B y)) ∈ ranks Y := sub_mem (a.sup b).rk_mem b.rk_mem

theorem dist_mem (a : IsRange A) (b : IsRange B) : (fun y => dist (A y) (B y)) ∈ ranks Y := by
  simpa only [dist_eq_excess_add_excess] using! add_mem (a.exc_mem_ranks b) (b.exc_mem_ranks a)

end IsRange

theorem exists_ample (Y : Fibre n K) (D : Filling.Divisor n) : ∃ E : Filling.Divisor n, D ≤ E ∧ E.Ample := by
  have := Y.gauss.neZero
  have p : (0 : Divisor n) ≤ Divisor.std n 1 := Divisor.std_nonneg (w := 1) fun _ => zero_le_one
  refine ⟨D ⊔ 0 + Divisor.std n 1, le_sup_left.trans (le_add_of_nonneg_right p), ?_⟩
  exact Divisor.Ample.add_left (D := D ⊔ 0) Divisor.ample_std (Divisor.deg_nonneg (D := D ⊔ 0) le_sup_right)

theorem IsRange.preimage [Fintype ι] [Fintype κ] (a : IsRange A) (h : Y.IsMatrix D f) (e : 0 < ε) : ∃ B, IsRange B ∧ Small ε fun y => dist (B y) ((f y).preimage (A y)) := by
  obtain ⟨E, _, _, g, k, q⟩ := a.out
  obtain ⟨F, l, p⟩ := exists_ample Y (D ⊔ E)
  obtain ⟨t, c, t0⟩ := ((Frames.List.Spanned.cost_eventually_mul_one_add_inv_pow_sub_one_le n (Nat.card ι) (mul_pos e e)).and (eventually_gt_atTop 0)).exists
  obtain ⟨_, _, u, m, d⟩ := ((q ▸ Frames.List.Spanned.range (k.mono (le_sup_right.trans l)) : Y.gauss.Spanned F 0 A).preimage
    (h.mono (le_sup_left.trans l)) p t0).exists_isMatrix
  refine ⟨_, .range m, .of_mean ?_ (fun _ => dist_nonneg) e (by linarith)⟩
  have x := ((IsRange.range m).image h).exc_mem_ranks a
  convert sub_mem (sub_mem (add_mem (add_mem x x) (const_mem (rk (⊤ : K.Sub κ)))) ((IsRange.range h).exc_mem_ranks a)) (IsRange.range m).rk_mem using 2 with y
  simp only [Pi.sub_apply, Pi.add_apply, ← FilledFibreForms.excess_preimage₄ (f y)]
  simp only [dist_eq_excess_add_excess, exc, top_sup_eq, sup_comm (Lin.Map.preimage _ _)]; ring

def Algebraic (A : Y.Pt → K.Sub ι) : Prop := ∀ ε > 0, ∃ B, IsRange B ∧ Small ε fun y => dist (B y) (A y)

theorem quotRank_mem_Icc_card {K : Lin} [Tensor K] (X Z : K.Sub ι) : exc X Z ∈ Set.Icc (0 : ℝ) (Nat.card ι) := ⟨exc_nonneg .., (excess_le_rk₂ ..).trans (rk_le_card _)⟩

theorem dist_excess_le₂ {K : Lin} [Tensor K] (X Z X' Z' : K.Sub ι) : dist (exc X Z) (exc X' Z') ≤ dist X X' + dist Z Z' := by
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩ <;> linarith [excess_triangle₄ X X' Z, excess_triangle₄ X' Z' Z, excess_triangle₄ X' X Z', excess_triangle₄ X Z Z', dist_eq_excess_add_excess X X',
    dist_eq_excess_add_excess Z Z', exc_nonneg X X', exc_nonneg X' X, exc_nonneg Z Z', exc_nonneg Z' Z]

theorem IsRange.algebraic (h : IsRange A) : Algebraic A := fun _ e => ⟨A, h, .of_le e.le (by simp [e.le])⟩

namespace Algebraic

theorem of_near (h : ∀ ε > 0, ∃ B, Algebraic B ∧ Small ε fun y => dist (B y) (A y)) : Algebraic A := fun _ e =>
  have ⟨_, b, s⟩ := h _ (half_pos e); have ⟨_, c, t⟩ := b _ (half_pos e); ⟨_, c, t.halves s fun _ => dist_triangle ..⟩

theorem congr (a : Algebraic A) (h : A =ᶠ[ae (outer Y)] B) : Algebraic B := fun ε e =>
  (a ε e).imp fun _ => .imp_right (·.mono_ae (h.mono fun _ h => by rw [h]))

theorem const (X : K.Sub ι) : Algebraic fun _ : Y.Pt => X := (IsRange.const X).algebraic

protected theorem perm (a : Algebraic A) (g) : Algebraic fun y => perm g (A y) := fun ε e => have ⟨_, b, s⟩ := a ε e; ⟨_, b.perm g, by simpa⟩

theorem image [Fintype ι] [Fintype κ] {f : Y.Pt → K.Map ι κ} (a : Algebraic A) (h : Y.IsMatrix D f) : Algebraic fun y => (f y).image (A y) :=
  of_near fun ε e => have ⟨_, b, s⟩ := a ε e; ⟨_, (b.image h).algebraic, s.mono fun _ => Lin.Map.dist_image_le ..⟩

theorem preimage [Fintype ι] [Fintype κ] {f : Y.Pt → K.Map κ ι} (a : Algebraic A) (h : Y.IsMatrix D f) : Algebraic fun y => (f y).preimage (A y) :=
  of_near fun _ e => have ⟨_, b, s⟩ := a _ (half_pos e); have ⟨_, c, t⟩ := b.preimage h (half_pos e)
    ⟨_, c.algebraic, t.halves s fun _ => (dist_triangle ..).trans (add_le_add le_rfl (Lin.Map.dist_preimage_le ..))⟩

protected theorem map (a : Algebraic A) (f : Mat ι κ) : Algebraic fun y => (A y).map f := by
  cases nonempty_fintype ι; cases nonempty_fintype κ
  exact congr (image a (.ofMat f)) (.of_forall (by simp))

protected theorem comap (a : Algebraic A) (f : Mat κ ι) : Algebraic fun y => (A y).comap f := by
  cases nonempty_fintype ι; cases nonempty_fintype κ
  exact congr (preimage a (.ofMat f)) (.of_forall (by simp))

theorem inf (a : Algebraic A) (b : Algebraic B) : Algebraic fun y => A y ⊓ B y := of_near fun ε e => by
  obtain ⟨_, ⟨_, _, _, _, f, h, rfl⟩, s⟩ := a ε e
  exact ⟨_, image (preimage b h) h, s.mono fun y => by grw [Lin.Map.image_preimage, dist_inf_inf]; simp⟩

protected theorem pi {A : Y.Pt → κ → K.Sub ι} (h : ∀ k, Algebraic (A · k)) : Algebraic fun y => .pi (A y) := by
  have this (s : Finset κ) : Algebraic fun y => s.inf fun k => (A y k).comap (.pull (k, ·)) := by
    induction s using Finset.cons_induction with
    | empty => exact const ⊤
    | cons k s _ ih => simp only [Finset.inf_cons]; exact inf (Algebraic.comap (h k) _) ih
  exact this _

theorem exists_mem_ranks_near_exc (a : Algebraic A) (b : Algebraic B) (e : 0 < ε) :
    ∃ ρ ∈ ranks Y, (∀ y, ρ y ∈ Set.Icc (0 : ℝ) (Nat.card ι)) ∧ Small ε fun y => dist (ρ y) (exc (A y) (B y)) :=
  have ⟨_, a, s⟩ := a _ (half_pos e); have ⟨_, b, t⟩ := b _ (half_pos e)
  ⟨_, a.exc_mem_ranks b, fun _ => quotRank_mem_Icc_card .., s.halves t fun _ => dist_excess_le₂ ..⟩

variable {v w : Weight Y.Pt}

theorem mean_exc_eq_of_typical (a : Algebraic A) (b : Algebraic B) (h : Typical v) (k : Typical w) : v (fun y => exc (A y) (B y)) = w fun y => exc (A y) (B y) :=
  eq_of_forall_dist_le fun δ d => by
    obtain ⟨ε, e, l⟩ := exists_pos_mul_lt (half_pos d) (1 + Nat.card ι)
    obtain ⟨ρ, m, i, s⟩ := exists_mem_ranks_near_exc a b e
    have := bdd m
    have key {w} (h : Typical w) : |Y.gauss.mean ρ - w fun y => exc (A y) (B y)| ≤ δ / 2 := by
      grw [← h.mean_eq m, ← w.map_sub, w.abs_le, ← l]
      exact s.mean_le h (by positivity) (fun y => by simpa using Real.dist_le_of_mem_Icc (i y) (quotRank_mem_Icc_card ..)) (by simp only [Real.dist_eq]; fun_prop)
    refine abs_sub_le_iff.2 ⟨?_, ?_⟩ <;> linarith [abs_le.1 (key h), abs_le.1 (key k)]

theorem mean_dist (a : Algebraic A) (b : Algebraic B) (h : Typical v) (k : Typical w) : v (fun y => dist (A y) (B y)) = w fun y => dist (A y) (B y) := by
  simp only [dist_eq_excess_add_excess, Weight.map_add, mean_exc_eq_of_typical a b h k, mean_exc_eq_of_typical b a h k]

theorem small (a : Algebraic A) (b : Algebraic B) (t : Typical Y.gauss.mean) (e : 0 < ε) (l : (Y.gauss.mean fun y => dist (A y) (B y)) ≤ ε * ε) :
    Small (3 * ε) fun y => dist (A y) (B y) := by
  obtain ⟨δ, d, c⟩ := exists_pos_mul_lt (mul_pos e e) (1 + (Nat.card ι + Nat.card ι))
  obtain ⟨⟨A', a, u⟩, B', b, v⟩ := And.intro (a _ (lt_min d (half_pos e))) (b _ (lt_min d (half_pos e)))
  have le (X Z : K.Sub ι) : dist X Z ≤ Nat.card ι + Nat.card ι := (dist_eq_excess_add_excess X Z).trans_le (add_le_add (quotRank_mem_Icc_card X Z).2 (quotRank_mem_Icc_card Z X).2)
  have x := (u.weaken (min_le_left ..)).mean_le t (by positivity) fun y => le (A' y) (A y)
  have z := (v.weaken (min_le_left ..)).mean_le t (by positivity) fun y => le (B' y) (B y)
  have tri := Y.gauss.mean.mono fun y => dist_triangle4_right (A' y) (B' y) (A y) (B y)
  rw [Weight.map_add, Weight.map_add] at tri
  have := Small.of_mean (ε := 2 * ε) (a.dist_mem b) (fun _ => dist_nonneg) (by positivity) (by linarith [mul_pos e e])
  exact (((u.add v).add this).weaken (by linarith [min_le_right δ (ε / 2)])).mono fun y => by linarith [dist_triangle4_left (A' y) (B' y) (A y) (B y)]

end Algebraic

theorem outer_move (T : Y.Toric G) (g S) : outer Y (T.move g ⁻¹' S) ≤ outer Y S := by
  refine (OuterMeasure.le_ofFunction (μ := (outer Y).map (T.move g))).2 (fun S => le_iInf fun ⟨ρ, m, p, l⟩ => ?_) S
  have e := mean_eq (v := Y.gauss.mean.map (T.move g)) (fun _ ⟨_, m⟩ => T.rank_move m g) m
  exact (measure_mono_ae (μ := outer Y) (s := T.move g ⁻¹' S) (ae_le_large ((T.tendsto_move g).eventually l))).trans ((outer_le (move_mem T g m) (fun _ => p _) one_pos).trans_eq (by rw [div_one, ← e]; rfl))

theorem tendsto_move (T : Y.Toric G) (g) : Tendsto (T.move g) (ae (outer Y)) (ae (outer Y)) := fun S m =>
  nonpos_iff_eq_zero.1 ((outer_move T g Sᶜ).trans_eq m)

protected theorem Algebraic.move (a : Algebraic A) (T : Y.Toric G) (g) : Algebraic (A ∘ T.move g) := fun ε e => by
  obtain ⟨_, ⟨_, _, _, _, f, ⟨a, m, q⟩, rfl⟩, s⟩ := a ε e
  exact ⟨_, .range (f := f ∘ T.move g) ⟨a.map (· ∘ T.move g), fun _ _ => T.move_mem g (m ..), fun _ => q _⟩, s.1, (outer_move T g _).trans s.2⟩

def algebraicFunctions₂ {Ω : Lin} [Tensor Ω] (φ : Y.Pt → SitedFieldEmbedding Ω K) : SubField Ω where
  Mem X := Algebraic (φ · X)
  top := by simp [Algebraic.const]
  inf a b := by simp only [Hom.map_inf]; exact Algebraic.inf a b
  map a := by simp only [Hom.map_map]; exact Algebraic.map a _
  comap a := by simp only [Hom.map_comap]; exact Algebraic.comap a _
  closed _ _ := isClosed_of_closure_subset fun X h => Algebraic.of_near fun ε e =>
    have ⟨Z, a, d⟩ := Metric.mem_closure_iff.1 h ε e; ⟨_, a, .of_le e.le fun _ => by simpa [dist_comm] using d.le⟩
  perm_mem g _ a := by simp only [SitedFieldEmbedding.map_perm]; exact Algebraic.perm a g

end SteinbergForms.Filling.Map
