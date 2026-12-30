import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.Remez

noncomputable section

namespace SteinbergForms.Filling.Map
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg)

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {Ω K : Lin} [Tensor Ω] [Tensor K] [ValuedField K] {Y : Fibre n K} {G ι κ : Type} [Group G] [Fintype ι] {ε δ w w' : ℝ}
  {A : Y.Pt → K.Sub ι} {D : Filling.Divisor n}

theorem std_le {u : Fin 2 → ℝ} (l : ∀ k, u k ≤ w) : std n u ≤ w • std n 1 := by
  rw [← map_smul, Filling.Divisor.std_apply, Filling.Divisor.std_apply]; gcongr; simpa using l _

theorem spanned_std (h : Y.gauss.Spanned D ε A) (l : ∀ k, deg D k ≤ w) (e : ε ≤ δ) : Y.gauss.Spanned (w • std n 1) δ A := by
  obtain ⟨u, v, i, -⟩ := Y.exists_unit (D := std n (deg D) - D) (by simp) Set.countable_empty
  obtain ⟨κ, _, a, m, d⟩ := h
  classical
  refine ⟨κ, ‹_›, a.map (· * u), fun j k => Y.forms_mono (std_le l) (Y.mul_mem' (m j k) i.1.1), le_of_eq_of_le (Weight.congr_ae _ ?_) (d.trans e)⟩
  filter_upwards [Y.gauss.ae_le i.3] with y (h : u y * v y = 1)
  have l (a : Matrix ι κ (Bop K)) (c) : (Bop.toMap (a.map (· * c))).range ≤ (Bop.toMap a).range := by
    rw [show a.map (· * c) = a * Matrix.diagonal (fun _ : κ => c) by ext1; simp, Bop.toMap_mul, Lin.Map.range, Lin.Map.image_comp]
    exact Lin.Map.image_mono _ le_top
  congr 1
  exact (l (a.map (· y)) (u y)).antisymm (by simpa [Function.comp_def, mul_assoc, h] using l ((a.map (· y)).map (· * u y)) (v y))

omit [NeZero n] in
theorem spanned_perm (h : Y.gauss.Spanned D ε A) (g) : Y.gauss.Spanned D ε fun y => perm g (A y) := by
  obtain ⟨_, _, f, m, d⟩ := h.exists_isMatrix
  obtain ⟨_, k, e⟩ := exists_perm m g
  exact .of_le k (fun y => by rw [e, Emb.dist_eq]) d

theorem Algebraic.spanned {T : Y.Toric G} (a : Algebraic A) (L : IsLoeb T) (h : Y.gauss.Spanned (w • std n 1) ε A) : T.Spanned w ε A := by
  obtain ⟨_, _, f, m, d⟩ := h.exists_isMatrix
  exact ⟨_, _, f, m, fun b r g => ((IsRange.range m).algebraic.mean_dist a ((L b r).move T g) L.gauss).trans_le d⟩

theorem Algebraic.exists_spanned {T : Y.Toric G} (a : Algebraic A) (L : IsLoeb T) (e : 0 < ε) : ∃ w > 0, T.Spanned w ε A := by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (1 + (Nat.card ι + Nat.card ι))
  obtain ⟨B, b, s⟩ := a δ d
  obtain ⟨D, _, _, f, m, rfl⟩ := b.out
  obtain ⟨w, w0, le⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun k => eventually_ge_atTop (deg D k))).exists
  exact ⟨w, w0, a.spanned L (spanned_std (.of_le m (fun _ => le_rfl) (s.mean_le L.gauss (by positivity)
    fun _ => (dist_eq_excess_add_excess ..).trans_le (add_le_add (quotRank_mem_Icc_card ..).2 (quotRank_mem_Icc_card ..).2))) le l.le)⟩

omit [NeZero n] in
theorem toMap_unit (a : Matrix Unit Unit (Bop K)) : Bop.toMap a = Bop.val (a () ()) := by ext; simp [Bop.toMap_apply]

omit [NeZero n] in
theorem range_row [Fintype κ] (a : Matrix Unit κ (Bop K)) : (Bop.toMap a).range = Finset.univ.sup fun j => (Bop.val (a () j)).range := by
  classical
  refine le_antisymm (fun _ m => ?_) (Finset.sup_le fun j _ _ m => ?_) <;> obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 m
  · convert sum_mem (t := .univ) fun j m => Finset.le_sup (f := fun j => (Bop.val (a () j)).range) m (Lin.Map.mem_image.2 ⟨fun _ => x j, trivial, rfl⟩)
    ext; simp [Bop.toMap_apply]
  refine Lin.Map.mem_image.2 ⟨Pi.single j (x ()), trivial, funext fun _ => ?_⟩
  rw [Bop.toMap_apply, Fintype.sum_eq_single j fun i n => by simp [n, ← Pi.zero_def]]; simp

omit [NeZero n] in
theorem exists_form {A : Y.Pt → K.Sub Unit} (h : Y.gauss.Spanned D ε A) (l : ε < δ) : ∃ a ∈ Y.forms D, (Y.gauss.mean fun y => dist (Bop.val (a y)).range (A y)) ≤ δ := by
  obtain ⟨κ, _, a, m, d⟩ := h
  obtain ⟨c, h⟩ := Y.gauss.exists_column (b := (0 : Matrix Unit Unit _)) (fun i j => ⟨D, m i j⟩) (fun _ _ => zero_mem _) (sub_pos.2 l)
  have e (y) : Bop.val ((∑ j, a () j * fun _ => c j () : Y.Pt → Bop K) y) = Bop.toMap (a.map (· y) * c) := by simp [toMap_unit, Matrix.mul_apply]
  refine ⟨∑ j, a () j * fun _ => c j (), sum_mem fun j _ => Y.mul_mem' (m ..) (Y.const_mem _), ?_⟩
  refine (Weight.mono _ (g := fun y => rk (Bop.toMap (a.map (· y))).range - rk (Bop.toMap (a.map (· y) * c)).range + dist (Bop.toMap (a.map (· y))).range (A y))
    fun y => ?_).trans (by simp [toMap_unit ((0 : Matrix Unit Unit (Y.Pt → Bop K)).map _), -Matrix.map_zero, rk_le_one] at h ⊢; linarith)
  have le : (Bop.toMap (a.map (· y) * c)).range ≤ (Bop.toMap (a.map (· y))).range := by
    rw [Bop.toMap_mul, Lin.Map.range, Lin.Map.image_comp]; exact Lin.Map.image_mono _ le_top
  rw [e]
  exact (dist_triangle ..).trans (add_le_add (by rw [dist_eq_excess_add_excess, excess_eq_zero₂.2 le, excess_of_ge₂ le, zero_add]) le_rfl)

variable {J : Type*} {K : J → Lin} [∀ j, Tensor (K j)] [∀ j, ValuedField (K j)] {Y : ∀ j, Fibre n (K j)} (φ : ∀ j, (Y j).Pt → SitedFieldEmbedding Ω (K j)) (t : J → ℝ)

def Uniform (X : Ω.Sub ι) : Prop := ∀ ε > 0, ∃ w > 0, ∀ j, (Y j).gauss.Spanned ((t j * w) • std n 1) ε (φ j · X)

variable {t} (pos : ∀ j, 0 < t j)

def uniform : Class Ω where
  Mem {ι} _ X := ∀ _ : Fintype ι, Uniform φ t X
  top _ _ e := ⟨1, one_pos, fun j => by simpa using spanned_std (Y := Y j) (w := t j) (.const ⊤) (by simp [(pos j).le]) e.le⟩
  inf {ι _ X Z} a b i ε e := by
    have p : 0 < ε / 3 := by positivity
    obtain ⟨⟨u, u0, a⟩, v, v0, b⟩ := And.intro (a i _ p) (b i _ p)
    obtain ⟨s, c, s0⟩ := ((Frames.List.Spanned.cost_eventually_mul_one_add_inv_pow_sub_one_le n (Nat.card ι) p).and (eventually_gt_atTop 0)).exists
    refine ⟨(1 + s) * (u + v), by positivity, fun j => ?_⟩
    have z := pos j
    simp only [Hom.map_inf]
    exact spanned_std ((spanned_std (w := t j * (u + v)) (a j) (by simp [z, v0.le]) le_rfl).inf (spanned_std (b j) (by simp [z, u0.le]) le_rfl)
      (Filling.Divisor.ample_std.smul (by positivity)) s0) (by simp [mul_left_comm]) (by linarith)
  map {ι _ _ _ f X} a _ ε e := by
    have i := Fintype.ofFinite ι
    exact (a i ε e).imp fun w => .imp_right fun a j => by simpa using (a j).map f
  comap {κ ι _ _ f X} a _ ε e := by
    have i := Fintype.ofFinite ι
    obtain ⟨u, u0, a⟩ := a i _ (half_pos e)
    obtain ⟨s, c, s0⟩ := ((Frames.List.Spanned.cost_eventually_mul_one_add_inv_pow_sub_one_le n (Nat.card ι) (half_pos e)).and (eventually_gt_atTop 0)).exists
    refine ⟨s * u, by positivity, fun j => ?_⟩
    have z := mul_pos (pos j) u0
    simp only [Hom.map_comap]
    simp only [← Lin.Map.preimage_ofMat]
    exact spanned_std ((a j).preimage ((Forms.IsMatrix.ofMat f).mono (by simpa using std_le (n := n) (u := 0) fun _ => z.le))
      (Filling.Divisor.ample_std.smul z) s0) (by simp [mul_left_comm]) (by linarith)

theorem closed_uniform : (uniform φ pos).Closed := fun _ _ => isClosed_of_closure_subset fun X h i ε e => by
  obtain ⟨Z, a, d⟩ := Metric.mem_closure_iff.1 h _ (half_pos e)
  exact (a i _ (half_pos e)).imp fun w => .imp_right fun a j => add_halves ε ▸ (a j).near (by simpa [dist_comm] using d.le)

include pos in
theorem uniform_of_adjoin {Q : Type*} {k : SubField Ω} {B : Q → Ω.Sub Unit} (gen : k.adjoin B = ⊤)
    (const : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, k X → ∀ j, ∃ C, ∀ y, φ j y X = C) (h : ∀ q, Uniform φ t (B q)) (X : Ω.Sub ι) : Uniform φ t X := by
  refine SubField.adjoin_le_class (closed_uniform φ pos) (fun _ _ X m _ ε e => ⟨1, one_pos, fun j => ?_⟩) (fun g q i ε e => ?_) (gen.ge (X := X) trivial) _
  · obtain ⟨C, q⟩ := const m j
    simpa [q] using spanned_std (Y := Y j) (w := t j) (.const C) (by simp [(pos j).le]) e.le
  obtain rfl := Subsingleton.elim i PUnit.fintype
  exact (h q ε e).imp fun w => .imp_right fun a j => by simpa using spanned_perm (a j) g

end SteinbergForms.Filling.Map
