import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.RowSpans
import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.ShortCokernels
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.LatticeLength

noncomputable section
namespace SteinbergForms.Leaf.Setting
open GaussianFoundations Maass RankTwoForms ValuedField Filter MeasureTheory MulOpposite Labelled
open SteinbergRankThree (Bop AdicField ordOp ordBlocks ordLat ordLen FiniteMod Ordinary OrdOver scalarOp Entries)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open scoped NNReal Pointwise Matrix

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} {Γ G J J' : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] (L : Setting K n Γ G) [Fintype J] [Fintype J']

def extend (s : Stage) (q : ∀ i, (Pt n → Cl) → L.Idx i → Cl) : Test n L.Idx := Classical.epsilon fun p => ∀ᶠ i in σ.𝒰,
  (∀ f : s.bdd n, p.app i f = q i f) ∧ ∀ c ∉ box n s.2, ∀ f ∈ s.fns n, p.app i (Shtuka.mono c * f) = 0

def read (s : Stage) (q : ∀ i, (Pt n → Cl) → L.Idx i → Cl) : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K := .mulLeft _ (L.cut s.2 .univ) ∘ₗ L.test (L.extend s q)

variable {L} {φ : L.Fun} {Z : Set G} {s : Stage} {A : σ → Set (Pt n → Cl)} {Λ M : σ → Submodule s.1.int (Pt n → Cl)} {f : ∀ i, L.Idx i → Pt n → Cl} {c : Bop K}
  {q : ∀ i, (Pt n → Cl) → L.Idx i → Cl}

theorem read_apply : L.read s q φ = L.cut s.2 .univ * L.test (L.extend s q) φ := rfl

theorem read_ofRow (a : IsTest s q) (b : IsRow s f) : L.read s q (L.ofRow s f) = (ordOp K L.chart fun i => .of fun u v => q i (f i v) u) * L.cut s.2 .univ := by
  have e := (Classical.epsilon_spec a.exists_extension).and b.mem_bdd
  refine (((hasSum_test_labelledRow b 1 (L.extend s q)).mul_right (L.cut s.2 .univ)).mul_left (L.cut s.2 .univ)).tsum_eq.symm.trans ((tsum_eq_single 1 fun u z => ?_).trans ?_)
  · split; swap; · simp
    by_cases k : L.expo u ∈ box n s.2
    · rw [pair, (commute_cut _).symm.right_comm]; simp only [← mul_assoc, cut_move_cut ⟨‹_›, k⟩ z, zero_mul]
    rw [turn_eq ‹_›, pair_eq_zero (q := L.extend s q) (e.mono fun i h v => h.1.2 _ k _ (h.2 v).1)]; simp
  · rw [turn_one, show L.pair (L.extend s q) f = ordOp K L.chart fun i => .of fun u v => q i (f i v) u from
      SteinbergRankThree.ordOp_congr _ (e.mono fun i h => Matrix.ext fun u v => congrFun (h.1.1 ⟨_, h.2 v⟩) u)]
    simp [L.label.move_one, (commute_cut _).left_comm, ← cut_inter]

theorem read_only (m : MeasurableSet Z) : L.read s q (L.only Z φ) = L.cut s.2 Z * L.read s q φ := by
  simp [read_apply, test_only m, ← mul_assoc, cut_part m, ← cut_inter m]

theorem read_left (o : c.On L.sitesᶜ) : L.read s q (L.left c φ) = c * L.read s q φ := by simp only [read_apply, test_left o, (commute_label o on_cut).left_comm]

theorem norm_map_le (h : φ ∈ L.span s A) (P : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K) {r : ℝ≥0} (b : ∀ f, IsRow s f → (∀ᶠ i in σ.𝒰, ∀ u, f i u ∈ A i) → ‖P (L.ofRow s f)‖ ≤ r) : ‖P φ‖ ≤ r :=
  span_induction h (by simp) (fun _ _ => by simpa using norm_add_le') fun f x a k l => by simpa using norm_mul_le_of_le (b f a k) l

theorem norm_read_le (h : φ ∈ L.span s A) (a : IsTest s q) {r : ℝ≥0} (b : ∀ᶠ i in σ.𝒰, ∀ f ∈ A i, f ∈ s.bdd n → ∀ u, ‖q i f u‖₊ ≤ r ^ σ.N i) :
    ‖L.read s q φ‖ ≤ r := norm_map_le h _ fun f k m => by
  rw [read_ofRow a k]; refine (norm_mul_le_of_le (SteinbergRankThree.norm_ordOp_le _ r.2 ?_) norm_cut).trans (mul_one _).le
  filter_upwards [b, k.mem_bdd, m] with i b k m u v using b _ (m v) (k v) u

theorem sum_mem_span {f : J → L.Row} (h : ∀ j, IsRow s (f j)) {a : ∀ i, Matrix (J × L.Idx i) (J' × L.Idx i) Cl} (o : OrdOver s.1 a)
    (m : ∀ᶠ i in σ.𝒰, ∀ v, ∑ u, a i u v • f u.1 i u.2 ∈ A i) {y : J' → Bop K} (l : ∀ k, ‖y k‖ ≤ 1) :
    ∑ j, op ((ordBlocks K L.chart a *ᵥ y) j) • L.ofRow s (f j) ∈ L.span s A := by
  simp only [Matrix.mulVec, dotProduct, Finset.op_sum, Finset.sum_smul, op_mul, mul_smul]; rw [Finset.sum_comm]
  refine sum_mem fun k _ => ?_
  have b (j) := o.ordinary.submatrix (fun _ u => (j, u)) fun _ v => (k, v)
  have r (j) := (h j).matrix (b j) (o.2.mono fun _ h _ _ => h _ _)
  rw [← Finset.smul_sum]; convert smul_ofRow_mem (L := L) (A := A) (.sum (T := .univ) r) (m.mono fun i m v => by simpa [Fintype.sum_prod_type] using m (k, v)) (l k)
  rw [ofRow_sum _ r]; exact Finset.sum_congr rfl fun j _ => (ofRow_mul (h j) (b j)).symm

theorem mem_span_reads (h : φ ∈ L.span s (Λ ·)) {q : J' → _} (a : ∀ k, IsTest s (q k)) {c : σ → Cl} (o : SteinbergRankThree.OrdScalar c) (m : ∀ i, c i ∈ s.1)
    (b : ∀ k, ‖scalarOp K c * L.read s (q k) φ‖ ≤ 1) : φ ∈ L.span s fun i => {f ∈ Λ i | ∀ k u, ‖c i * q k i f u‖₊ ≤ 1} := by
  classical
  obtain ⟨J, _, f, x, H, rfl⟩ := mem_span_iff.1 h
  choose r Λf l using H
  let T i : Matrix (J' × L.Idx i) (J × L.Idx i) Cl := c i • .of fun u v => q u.1 i (f v.1 i v.2) u.2
  have e (k j) := (a k).ordOver (r j)
  have t : OrdOver s.1 T := .smul ⟨(Ordinary.blocks fun k j => (e k j).ordinary).1, (eventually_all.2 fun p : J' × J => (e p.1 p.2).2).mono fun _ h u v => h (u.1, v.1) _ _⟩ o m
  obtain ⟨U, u⟩ := Filter.skolem.1 (t.2.mono fun i h => Coef.exists_threshold h)
  have key {J'' : Type} [Fintype J''] (V : ∀ i, Matrix (J × L.Idx i) (J'' × L.Idx i) Cl) (v : ∀ᶠ i in σ.𝒰, Entries s.1.int (V i) ∧ Entries s.1.int (T i * V i)) (y) :=
    sum_mem_span (A := fun i => {f ∈ Λ i | ∀ k u, ‖c i * q k i f u‖₊ ≤ 1}) (y := y) r (.of_int (v.mono fun _ h => h.1)) <| by
      choose p e using fun k => (a k).exists_extension
      filter_upwards [v, eventually_all.2 Λf, eventually_all.2 e, (IsRow.prod r).mem_bdd] with i v m e b w
      refine ⟨sum_mem fun u _ => (Λ i).smul_mem ⟨_, v.1 u w⟩ (m _ _), fun k u => le_of_eq_of_le ?_ (v.2 (k, u) w).2⟩
      rw [← (e k).1 ⟨∑ u, V i u w • f u.1 i u.2, sum_mem fun u _ => (s.bdd n).smul_mem (b u) ⟨_, (v.1 u w).1⟩⟩]; congr 1
      simp [fun u => (e k).1 ⟨_, b u⟩, T, Matrix.mul_apply, Finset.mul_sum, mul_comm, mul_left_comm]
  let y j := L.cut s.2 .univ * x j
  convert add_mem (key U (u.mono fun _ h => ⟨h.1, h.2.2.1⟩) (ordBlocks K L.chart T *ᵥ y) fun k => _)
    (key (fun i => 1 - U i * T i) (u.mono fun _ h => ⟨.sub .one h.2.1, by simpa only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc] using h.2.2.2⟩) y
      fun j => by simpa using norm_mul_le_of_le norm_cut (l j)) using 1
  · have u := (OrdOver.of_int (u.mono fun _ h => h.1)).ordinary
    simp only [← Finset.sum_add_distrib, ← add_smul, ← op_add, ← Pi.add_apply (_ *ᵥ _)]
    rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec, ← SteinbergRankThree.ordBlocks_mul _ u t.ordinary, ← SteinbergRankThree.ordBlocks_add _ (u.mul t.ordinary) (.sub .one (u.mul t.ordinary))]
    simp [SteinbergRankThree.ordBlocks_one, L.chart_one, y, mul_smul, cut_ofRow]
  · convert b k using 2
    simp only [map_sum, map_smul, read_ofRow (a _) (r _), Finset.mul_sum, op_smul_eq_mul, ← mul_assoc, ← SteinbergRankThree.ordOp_smul _ o (e _ _).ordinary]
    simp only [mul_assoc]; rfl

theorem _root_.SteinbergForms.Leaf.Labelled.Gauge.norm_inv_mul {r c} (g : Gauge (σ := σ) r c) {x : Bop K} (l : ‖x‖ ≤ r) : ‖(scalarOp K fun i => (c i)⁻¹) * x‖ ≤ 1 :=
  (norm_mul_le_of_le (g.norm_inv_le K) l).trans inv_mul_le_one

theorem mem_span_read (h : φ ∈ L.span s (Λ ·)) (a : IsTest s q) {r : ℝ≥0} (p : 0 < r) (b : ‖L.read s q φ‖ ≤ r) :
    φ ∈ L.span s fun i => {f ∈ Λ i | ∀ u, ‖q i f u‖₊ ≤ r ^ σ.N i} := by
  obtain ⟨c, g⟩ := exists_gauge σ p
  refine mem_span_mono (mem_span_reads h (fun _ : Unit => a) g.ord_inv (fun i => inv_mem (g.mem i _)) fun _ => g.norm_inv_mul b) (.of_forall fun i f h => ?_)
  exact ⟨h.1, fun u => le_trans (by simpa [inv_mul_le_iff₀ (nnnorm_pos.2 (g.ne i))] using h.2 () u) (g.le i)⟩

variable (s) in
def hull (f : J → L.Row) (i : σ) : Submodule s.1.int (Pt n → Cl) :=
  ⟨(Submodule.span s.1.field (.range fun p : J × L.Idx i => f p.1 i p.2)).toAddSubmonoid, fun c _ => Submodule.smul_mem (R := s.1.field) _ ⟨c, c.2.1⟩⟩

omit [Fintype J] in
theorem mem_hull (f : J → L.Row) (j i u) : f j i u ∈ hull s f i := Submodule.subset_span (R := s.1.field) ⟨(j, u), rfl⟩

theorem exists_tests_of_isWide {f : J → L.Row} (h : ∀ j, IsRow s (f j)) (o : IsWide (n := n) s (M ·)) : ∃ q : J → _,
    (∀ j, IsTest s (q j) ∧ ∀ᶠ i in σ.𝒰, ∀ f ∈ M i, ∀ u, ‖q j i f u‖₊ ≤ 1) ∧ ∀ (Λ : σ → Submodule s.1.int _) c, Λ ≤ hull s f → SteinbergRankThree.OrdScalar c → (∀ i, c i ∈ s.1) →
      ∀ φ ∈ L.span s (Λ ·), (∀ j, ‖scalarOp K c * L.read s (q j) φ‖ ≤ 1) → φ ∈ L.span s fun i => {f ∈ Λ i | c i • f ∈ M i} := by
  obtain ⟨p, k⟩ := (IsRow.prod h).exists_test o
  have t (j) := IsTest.of_polar (p := fun i u => p i (j, u)) o (k.mono fun _ h _ => h.1 _)
  refine ⟨_, fun j => ⟨t j, k.mono fun _ h f m u => ((h.1 _).2 f m).2⟩, fun Λ c l o m φ a b => mem_span_mono (mem_span_reads a t o m b) (k.mono fun i k g h => ?_)⟩
  exact ⟨h.1, k.2 _ (Submodule.smul_mem (R := s.1.field) _ ⟨_, m i⟩ (l i h.1)) fun u => (congrArg norm ((p i u).map_smul ⟨_, m i⟩ g)).trans_le (h.2 u.1 u.2)⟩

theorem mem_span_of_read (h : φ ∈ L.span s (Λ ·)) (o : IsWide (n := n) s (M ·))
    (b : ∀ q, IsTest s q → (∀ᶠ i in σ.𝒰, ∀ f ∈ M i, ∀ u, ‖q i f u‖₊ ≤ 1) → ‖L.read s q φ‖ ≤ 1) : φ ∈ L.span s fun i => Λ i ∩ M i := by
  obtain ⟨J, _, f, x, k, e⟩ := mem_span_iff.1 h
  obtain ⟨q, t, m⟩ := exists_tests_of_isWide (fun j => (k j).1) o
  exact span_mono (by simp +contextual) <| m (Λ ⊓ hull s f) _ inf_le_right (.const 1) (fun _ => one_mem _) φ
    (mem_span_iff.2 ⟨J, _, f, x, fun j => ⟨(k j).1, (k j).2.1.mono fun i h u => ⟨h u, mem_hull (s := s) f j i u⟩, (k j).2.2⟩, e⟩) fun j => by simpa using b _ (t j).1 (t j).2

theorem mem_span_inf (h : φ ∈ L.span s (Λ ·)) (k : φ ∈ L.span s (M ·)) (o : IsWide (n := n) s (M ·)) : φ ∈ L.span s fun i => Λ i ∩ M i :=
  mem_span_of_read h o fun _ t b => norm_read_le (r := 1) k t (b.mono fun _ b f m _ => by simpa using b f m)

omit [AdicField σ K] in
theorem exists_mulVec_eq {a : Matrix J J' (Bop K)} {x : J → Bop K} (h : (Bop.toMap (.of fun j (_ : Unit) => x j)).act (ball 0) ≤ (Bop.toMap a).act (ball 0)) :
    ∃ y, (∀ j, ‖y j‖ ≤ 1) ∧ a *ᵥ y = x := by
  obtain ⟨c, l, e⟩ := SteinbergRankThree.exists_comp_of_act_le h
  have d (j : J') : SteinbergRankThree.Divisible 0 ((Lin.Map.ofMat (.pull fun _ : Unit => j)).comp c) := by
    rw [SteinbergRankThree.Divisible, act_comp]; grw [l]; rw [act_ofMat]; exact map_ball_le ..
  refine ⟨fun j => .mk _ ⟨0, d j⟩, fun j => Bop.norm_le_one_iff.2 (d j), funext fun j => Bop.ext ?_⟩
  ext v
  simpa [Bop.toMap_apply, Matrix.mulVec, dotProduct, Function.comp_def] using congr($e v j)

theorem exists_shrinks_only (h : φ ∈ L.span s (Λ ·)) (o : IsWide (n := n) s (M ·)) (m : MeasurableSet Z) {ε : ℝ}
    (l : ∀ᶠ i in σ.𝒰, FiniteMod (Λ i) (M i) ∧ ordLen (Λ i) (M i) ≤ ε * σ.N i ^ (2 * n)) :
    ∃ x : Bop K, Shrinks x (ε * (L.cut s.2 Z).rank) ∧ op x • L.only Z φ ∈ L.span s fun i => Λ i ∩ M i := by
  obtain ⟨J, _, f, x, H, rfl⟩ := mem_span_iff.1 h
  choose r Λf b using H
  let T i := (Fintype.linearCombination Cl fun p : J × L.Idx i => f p.1 i p.2).restrictScalars s.1.int
  let X i := s.1.cube (J × L.Idx i) 1
  let Y i := X i ⊓ (M i).comap (T i)
  have X' : SteinbergRankThree.IsOrdLat X := SteinbergRankThree.isOrdLat_cube
  have Y' : SteinbergRankThree.IsOrdLat Y := X'.inf _
  have TX : ∀ᶠ i in σ.𝒰, X i ≤ (Λ i).comap (T i) := (eventually_all.2 Λf).mono fun i m v k =>
    (Λ i).sum_mem fun u _ => (Λ i).smul_mem ⟨v u, Coef.mem_int'.2 (by simpa using k u)⟩ (m u.1 u.2)
  have d : SteinbergRankThree.DiscreteMod X Y := by
    obtain ⟨⟨C, r⟩, c, p, o⟩ := And.intro (IsRow.prod r).capped o
    obtain ⟨δ, p, l⟩ := exists_pos_mul_lt p C
    obtain ⟨e, -, z, k⟩ := s.1.exists_norm_le (ε := δ) p
    refine SteinbergRankThree.IsFull.discreteMod (.inf (SteinbergRankThree.isFull_cube fun _ => one_ne_zero) ((SteinbergRankThree.isFull_pow z).mono ((r.and o).mono fun i h v m => ?_))) X' Y'
    have w (u) := (h.1 u).smul (r' := δ ^ σ.N i) (m u).1 ((m u).2.trans (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) k _))
    refine h.2 (∑ u, v u • f u.1 i u.2) (sum_mem fun u _ => (w u).1) fun z => ?_
    rw [Finset.sum_apply]; exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun u _ => by grw [(w u).2 z, ← l, mul_comm, mul_pow]
  have short : len (ordLat K L.chart X) (ordLat K L.chart Y) ≤ ε := le_of_tendsto (SteinbergForms.Length.tendsto_len_ordLat _ X' Y' d) <| by
    filter_upwards [l, TX, σ.tendsto_N.eventually_ge_atTop 1] with i l t p
    have z := nonneg_of_mul_nonneg_left ((SteinbergRankThree.ordLen_nonneg ..).trans l.2) (by positivity)
    rw [L.chart_one, Bop.rank_one, one_mul, L.card_idx, Nat.cast_pow, ← pow_succ', div_le_iff₀ (by positivity), SteinbergRankThree.ordLen_inf, ← SteinbergRankThree.ordLen_map]
    grw [SteinbergRankThree.ordLen_mono (Submodule.map_le_iff_le_comap.2 t) le_rfl l.1, l.2]; gcongr; exacts [mod_cast p, by omega]
  have w := SteinbergRankThree.ordLat_within (K := K) L.chart X' Y' d
  obtain ⟨y, k, e⟩ := Shrinks.exists_le (a := Bop.toMap (.of fun j (_ : Unit) => L.cut s.2 Z * x j))
    (X := ordLat K L.chart X ⊓ (sub (Bop.val (L.cut s.2 Z)).range).pow J) (le_inf (by
      rw [SteinbergRankThree.ordLat_cube (t := 0) _ L.chart_one (fun _ => one_mem _) (by simp)]
      exact Bop.act_toMap_le fun j _ => by simpa using norm_mul_le_of_le norm_cut (b j)) fun v h => by
      obtain ⟨v, -, rfl⟩ := (mem_act _).1 h
      simp [Lin.Sub.mem_pow, Bop.onMap_toMap_apply]) (inf_le_left.trans_within w)
  rw [SteinbergRankThree.len_inf_pow (SteinbergRankThree.lies_ordLat ..) (SteinbergRankThree.lies_ordLat ..) w (by have := on_cut (L := L) (k := s.2) (Z := Z); have := L.disjoint; sites), mul_comm] at k
  refine ⟨y, k.mono (mul_le_mul_of_nonneg_right short (Bop.rank_nonneg _)), ?_⟩
  obtain ⟨a, o, c⟩ := Y'.exists_columns
  rw [SteinbergRankThree.ordLat_eq _ o c, Bop.lattice, ← act_comp, show Bop.val y = _ from (Bop.toMap_unit (.of fun _ _ => y)).symm, ← Bop.toMap_mul] at e
  obtain ⟨v, l, e⟩ := exists_mulVec_eq (a := ordBlocks K L.chart a) (x := fun j => L.cut s.2 Z * x j * y) (le_of_eq_of_le (by congr 2; ext1; simp [Matrix.mul_apply]) e)
  simpa [e, Finset.smul_sum, only_ofRow m, mul_smul] using sum_mem_span (A := fun i => Λ i ∩ M i) r o
    ((c.and TX).mono fun i h v => have m := h.1 ▸ s.1.col_mem (a i) v; ⟨h.2 m.1, m.2⟩) l

theorem exists_shrinks (h : φ ∈ L.span s (Λ ·)) (o : IsWide (n := n) s (M ·)) {ε : ℝ}
    (l : ∀ᶠ i in σ.𝒰, FiniteMod (Λ i) (M i) ∧ ordLen (Λ i) (M i) ≤ ε * σ.N i ^ (2 * n)) : ∃ x : Bop K, Shrinks x ε ∧ op x • φ ∈ L.span s (M ·) := by
  obtain ⟨x, a, b⟩ := exists_shrinks_only h o .univ l
  obtain ⟨i, l, p⟩ := (l.and (σ.tendsto_N.eventually_ge_atTop 1)).exists
  rw [only_univ] at b
  exact ⟨x, a.mono (mul_le_of_le_one_right (nonneg_of_mul_nonneg_left ((SteinbergRankThree.ordLen_nonneg ..).trans l.2) (by positivity)) (Bop.rank_le_one _)),
    span_mono (by simp +contextual) b⟩

end SteinbergForms.Leaf.Setting
