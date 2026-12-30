import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.FractionPlurisubharmonicity

noncomputable section
namespace SteinbergForms.Filling.Irreducible
open Maass SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Cells Chow
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt zeta)

section
open Matrix Local.Lengths
open Local (IsInt ApproxAnnihilates small)
open Fintype (card)
variable [SteinbergRankThree.Datum] {σ : Scale} {n : ℕ} {ι : Type} {κ : σ → Type} [∀ i, Fintype (κ i)]

structure Measures (s : Leaf.Stage) (Ω P I : Set (Pt n)) (Θ : ℝ) (f : ∀ i, κ i → Pt n → Cl) (G : ∀ i, Matrix (κ i) (κ i) Cl) : Prop where
  fixes : s.Fixes (· ∈ I)
  piece : s.Fixes (· ∈ P)
  mem (i u v) : G i u v ∈ s.1.int
  lift : ∃ (h : ∀ i, κ i → Pt n → Cl) (M c : ℝ), ∀ i u, s.Analytic Ω (h i u) ∧ Val Ω (M * σ.N i) (h i u) ∧ Val P (-c) (h i u) ∧
    Val I (Θ * σ.N i - c) (f i u - ∑ v, G i v u • h i v)
  test : ∃ q : ∀ i, κ i → (Pt n → Cl) →ₗ[Cl] Cl, ∀ i u, (∀ v, q i u (f i v) = G i u v) ∧
    ∀ g, s.Analytic Ω g → q i u g ∈ s.1 ∧ (Val I (Θ * σ.N i) g ∨ Val P 0 g → ‖q i u g‖ ≤ 1)

set_option maxHeartbeats 600000 in
theorem exists_measures [NeZero n] [Fintype ι] {V Ω : Set (Pt n)} {P} {ρ : Pt n → ι → _} {u : ι → ℝ} (h : Pieces V (Cells.integral V) P ρ) (aff : Leaf.Affinoid Ω) (sub : ∀ y ∈ V, P y ⊆ Ω)
    (pos : ∀ j, 0 < u j) : ∀ᶠ k in atTop, ∀ {𝕜₀} {κ : σ → Type} [∀ i, Fintype (κ i)] {f : ∀ i, κ i → Pt n → Cl},
      (∀ i v, Leaf.Stage.Analytic (𝕜₀, k) Ω (f i v) ∧ ∀ y ∈ V, Val (P y) 0 (f i v)) → (∀ i, σ.N i ^ (2 * n - 1) ≤ card (κ i)) → ∀ Θ θ,
      ∃ (μ : σ → Type) (_ : ∀ i, Fintype (μ i)) (A : V → ∀ i, Matrix (μ i) (κ i) Cl), Tight (analyticOn V) (weak (analyticOn V)) θ A ∧
        ∀ y : V, ∃ 𝕜 ≥ 𝕜₀, ∃ G, (∀ i, Under i 0 (A y i) (G i) ∧ Under i 0 (G i) (A y i)) ∧
          Measures (𝕜, k) Ω (P y) (Cells.inner (P y) (ρ y) fun j => (ℓ : ℝ) ^ (-u j)) Θ f G := by
  classical
  have r0 (j) := Real.rpow_pos_of_pos Local.Lengths.ell_pos (-u j)
  obtain ⟨ε, ⟨e1, le⟩, e0⟩ := ((((eventually_le_nhds one_pos).and (eventually_all.2 fun j => eventually_le_nhds (r0 j))).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨Z, agree, charts⟩ := h.exists_charts e0 one_pos
  filter_upwards [charts, h.regular_snd aff sub] with k ⟨X, _⟩ reg 𝕜₀ κ _ f hf many Θ θ
  let _ := X.fintype
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (X.C ε) ell_gt
  have p : 0 < ε ∧ ε ≤ 1 ∧ X.C ε ≤ (ℓ : ℝ) ^ (c : ℝ) ∧ ∀ j, (ℓ : ℝ) ^ (-u j) ∈ Icc ε 1 :=
    ⟨e0, e1, by simpa using hc.le, fun j => ⟨le j, Real.rpow_le_one_of_one_le_of_nonpos ell_gt.le (by linarith [pos j])⟩⟩
  have ex (y : V) := (X.split y y.2).toExpands
  have eq (y : V) : (Cells.inner (P y) (ρ y) fun j => (ℓ : ℝ) ^ (-u j)) = depths (P y) (fun j z => Z j (y, z)) u :=
    sep_ext_iff.2 fun z m => forall_congr' fun j => by have := agree y y.2 j z (.inl m); have := le j; grind
  obtain ⟨b, hb⟩ := (eventually_all.2 fun j => (tendsto_natCast_atTop_atTop.const_mul_atTop (pos j)).eventually_ge_atTop (Θ + max θ 0)).exists
  let F (i : σ) : Finset (ι →₀ ℕ) := (Fintype.piFinset fun _ => .range (b * σ.N i)).map Finsupp.equivFunOnFinite.symm.toEmbedding
  have out {t} (o : t ≤ max θ 0) (i J) (m : J ∉ F i) : Θ * σ.N i + t * σ.N i ≤ wt u J := by
    obtain ⟨j, l⟩ : ∃ j, b * σ.N i ≤ J j := by simpa [F] using m
    have := pos j
    grw [wt, ← Finset.single_le_sum (fun j _ => mul_nonneg (pos j).le (J j).cast_nonneg) (Finset.mem_univ j), ← l, ← add_mul, o, hb j]; simp [mul_assoc]
  let ψ (y : V) (i : σ) (x : X.ν × F i) := weighted c (Θ * σ.N i) (X.c y) u x.1 x.2
  let e (y : V) (i : σ) (x : X.ν × F i) := lowMon c (Θ * σ.N i) (fun j z => Z j (y, z)) (fun a z => X.β a (y, z)) u x.1 x.2
  have lev (y : V) {𝕜 g} (a : Leaf.Stage.Analytic (𝕜, k) Ω g) : g ∈ ofLevel k (P y) := mem_ofLevel.2 ⟨𝕜, a.subset (sub y y.2)⟩
  have rat (y : V) : ∀ᶠ 𝕜 in atTop, 𝕜₀ ≤ 𝕜 ∧ (∀ i x g, Leaf.Stage.Analytic (𝕜, k) Ω g → ψ y i x g ∈ 𝕜) ∧ ∀ i x v, ψ y i x (f i v) ∈ 𝕜.int := by
    filter_upwards [(ex y).rational, eventually_ge_atTop 𝕜₀] with 𝕜 r l
    have (i x g) (a : Leaf.Stage.Analytic (𝕜, k) Ω g) : ψ y i x g ∈ 𝕜 := mul_mem (above_mem ..) (r g (a.subset (sub y y.2)) ..)
    exact ⟨l, this, fun i x v => ⟨this _ _ _ ((hf i v).1.mono ⟨l, le_rfl⟩), (weighted_le (ex y) p (lev y (hf i v).1) (lev y (hf i v).1)
      (fun z m => (hf i v).2 y y.2 z m) (fun _ _ => by simp only [sub_self, Pi.zero_apply, norm_zero]; positivity) ..).trans (by simp)⟩⟩
  refine ⟨fun i => X.ν × F i, inferInstance, fun y i => .of fun x v => ψ y i x (f i v), ⟨fun y => (rat y).exists.imp fun _ h => h.2.2, fun i x v => ?_,
    ⟨card X.ν * b ^ card ι + 1, by positivity, fun i => ?_⟩, _, eventually_pieces h (𝒜 := analyticOn V) (fun a => mem_analyticOn a.1.2) r0, fun δ d => ?_⟩, fun y => ?_⟩
  · exact Subalgebra.smul_mem _ (mem_analyticOn (regular_integral V ▸ X.regular (reg _ (mem_ofLevel.2 ⟨_, (hf i v).1⟩)) x.1 x.2)) _
  · grw [← many i, ← Nat.le_add_right (card X.ν * _) 1, ← h.card]; simp [F, mul_pow, mul_assoc]
  · filter_upwards [((tendsto_natCast_atTop_atTop.comp σ.tendsto_N).const_mul_atTop d).eventually_ge_atTop ((c : ℝ) + 1)] with i (big : _ ≤ δ * σ.N i) y m v s l dies x
    have app (y x) : (Matrix.of (fun x v => ψ y i x (f i v)) *ᵥ v) x = ψ y i x (∑ j, v j • f i j) := by simp [mulVec, dotProduct, mul_comm]
    have mem (y) := sum_mem (t := .univ) fun j _ => Subalgebra.smul_mem _ (lev y (hf i j).1) (v j)
    obtain ⟨a, b⟩ := val_lowMon (t := s * σ.N i) (ex y.2) p (out le_sup_left i) (mem _) (val_sum (fun j => (norm_le_pi_norm v j).trans l) fun j z m => (hf i j).2 _ y.2.2 z m)
      fun x => by simpa only [app, small, neg_mul] using dies x
    rw [app, small, neg_mul]
    exact weighted_le (ex y.1) p (mem _) (ring_le_ofLevel _ (sum_mem fun x _ => Subalgebra.smul_mem _ (lowMon_mem (ex y.2) x.1 x.2) _))
      (fun z j => (a z (m.1 j)).trans rpow_le) (fun z j => (b z ((eq _).le (m.2 ((eq _).ge j)))).trans rpow_le) ..
  obtain ⟨𝕜, ⟨⟨l, rat, int⟩, fix⟩, aZ, aβ⟩ := (((rat y).and (ex y).fixes).and ((eventually_all.2 fun j => ring_le_ofLevel Ω ((ex y).Z_mem j)).and
    (eventually_all.2 fun a => ring_le_ofLevel Ω ((ex y).β_mem a)))).exists
  have bd {g} (a : Leaf.Stage.Analytic (𝕜, k) Ω g) : ∀ᶠ M : ℝ in atTop, ∀ z ∈ Ω, ‖g z‖ ≤ (ℓ : ℝ) ^ M :=
    let ⟨C, l⟩ := a.exists_le; ((tendsto_rpow_atTop_of_base_gt_one _ ell_gt).eventually_ge_atTop (C : ℝ)).mono fun _ h z m => le_trans (l z m) h
  obtain ⟨M, M0, bZ, bβ⟩ := ((eventually_ge_atTop 0).and ((eventually_all.2 fun j => (tendsto_id.atTop_mul_const (pos j)).eventually (bd (aZ j))).and
    (eventually_all.2 fun a => bd (aβ a)))).exists
  choose a d ha hd inv using fun i => Sheets.Zeros.exists_rows (a := .of fun x v => ψ y i x (f i v)) (int i)
  have one (i v x) : ‖d i x v‖ ≤ (ℓ : ℝ) ^ (0 : ℝ) := by rw [Real.rpow_zero]; exact (hd i x v).2
  have back (i) := under_mul (c := d i) (fun u v => (hd i u v).2) i (a i * Matrix.of fun x v => ψ y i x (f i v))
  simp only [inv] at back
  refine ⟨𝕜, l, fun i => (a i * Matrix.of fun x v => ψ y i x (f i v) :), fun i => ⟨under_mul (c := a i) (fun u v => (ha i u v).2) i _, back i⟩,
    ?_, fix, fun i => Sheets.Zeros.entry_mul_mem (ha i) (int i), ⟨fun i v => ∑ x, d i x v • e y i x, -(c + 1 + M * Θ + M), c + 1, fun i v => ⟨?_, ?_, ?_, ?_⟩⟩,
    fun i v => ∑ x, a i v x • ψ y i x, fun i v => ⟨by simp [mul_apply], fun g m => ?_⟩⟩
  · rw [eq]; intro τ z w o
    refine propext ((and_congr_left' (fix o).to_iff).trans (and_congr_right fun m => forall_congr' fun j => ?_))
    have := ((aZ j).subset (sub y y.2)).indicator_mem fix o
    rw [indicator_of_mem m, indicator_of_mem ((fix o).mpr m)] at this
    simp [this]
  · refine sum_mem (S := ofStage (𝕜, k) Ω) fun x _ => Leaf.Stage.Analytic.mul (.const (hd i x v).1) ?_
    simp only [e, lowMon]; split
    exacts [.mul (.const (inv_mem (above_mem ..))) (.mul (prod_mem (S := ofStage (𝕜, k) Ω) fun j _ => (aZ j).pow _) (aβ _)), .const (zero_mem _)]
  · exact val_sum (f := e y i) (t := -(c + 1 + (M * (Θ * σ.N i) + M))) (one i v)
      (fun x z m => (norm_lowMon (Z := fun j z => Z j (y, z)) (β := fun a z => X.β a (y, z)) (u := u) M0 (bZ · z m) (bβ x.1 z m) x.2).trans rpow_le)
      (by nlinarith [Nat.one_le_cast (α := ℝ).2 (σ.N_pos i), c.cast_nonneg (α := ℝ)])
  · exact val_sum (f := e y i) (t := -(c + 1)) (one i v) fun x z m => (norm_lowMon (Z := fun j z => Z j (y, z)) (β := fun a z => X.β a (y, z))
      (le_refl 0) (by simpa using ((ex y).Z_le · z m)) (by simpa using (ex y).β_le _ z m) _).trans rpow_le
  · rw [eq]
    convert (val_lowMon (t := 0) (ex y) p (out le_sup_right i) (lev y (hf i v).1) (fun z m => ((hf i v).2 y y.2 z m).trans rpow_le)
      fun x => by rw [neg_zero, Real.rpow_zero]; exact (int i x v).2).2 using 2
    · ring
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; congr! 1 with x
    rw [← Finset.sum_smul]; congr 1; exact (Finset.sum_congr rfl fun _ _ => mul_comm ..).trans congr($(inv i) x v)
  · rw [LinearMap.sum_apply, eq]
    refine ⟨sum_mem fun x _ => mul_mem (ha ..).1 (rat i x g m), fun b => dot_le zero_le_one (fun x => (ha i v x).2) fun x => ?_⟩
    obtain b | b := b; swap
    · exact (weighted_le (ex y) p (lev y m) (lev y m) b (fun _ _ => by simp only [sub_self, Pi.zero_apply, norm_zero]; positivity) ..).trans (by simp)
    exact (weighted_le (t := 0) (ex y) p (lev y m) (zero_mem _) (fun _ _ => by simp) (by simpa using b) ..).trans (by simp)
end

open GaussianFoundations RankTwoForms ValuedField MeasureTheory MulOpposite
open SteinbergRankThree.Bop (IsProj Deep)
open SteinbergForms.Leaf (Setting IsRow pw)
open scoped NNReal Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} {Γ G Λ : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} {s : Leaf.Stage} {Ω Y I O : Set (Pt n)} {t δ Θ : ℝ} {φ : L.Fun} {R : Set Site}

theorem exists_low_rows {D : ℝ} (a : φ.Near Ω fun _ => pw D) (sub : Y ⊆ Ω) (fix' : s.Fixes (· ∈ Y)) (b : Low φ univ Y t) (l : t ≤ D) (p : 0 < δ) (o : φ.On Rᶜ) (c : R.Countable) (d : Disjoint R L.sites)
    (fix : s.Fixes (· ∈ Ω)) (lev : L.level ≤ s.2) : ∃ (J : Type) (_ : Fintype J) (f : J → _) (x : J → Bop K),
      (∀ j, (IsRow s (f j) ∧ ∀ i u, s.Analytic Ω (f j i u) ∧ Val Y 0 (f j i u)) ∧ Deep (t - δ) (x j) ∧ (x j).On Rᶜ) ∧
        Low (φ - ∑ j, op (x j) • L.ofRow s (f j)) univ Ω D := by
  classical
  obtain ⟨χ, a, e, o⟩ := exists_analytic a o c d
  have k : Low (op (Bop.power K (δ - t)).1 • χ) univ Y δ := by simpa using Low.mul_deep (b.sub (Low.of_le e le_rfl sub l)) (.power (δ - t))
  obtain ⟨J, _, f, x, h, eq⟩ := (o.smul (Bop.on_power _ (δ - t))).exists_sum c d
    (k.mem_inf fix' lev p (Λ := fun _ => ⟨(ofStage s Ω).toAddSubmonoid, fun c _ => Leaf.Stage.Analytic.mul (.const c.2.1)⟩) ((a.smul (Bop.power K (δ - t)).1).mem_span fix))
  let g (j i) := if ∀ u, s.Analytic Ω (f j i u) ∧ Val Y 0 (f j i u) then f j i else 0
  have same (j) : ∀ᶠ i in σ.𝒰, f j i = g j i := (h j).2.1.mono fun i h => (ite_eq_left fun u => ⟨(h u).1, zero_mul (σ.N i : ℝ) ▸ val_iff.2 (h u).2⟩).symm
  have rows (j) : IsRow s (g j) := ⟨(h j).1.mem.mp ((same j).mono fun _ e => e ▸ id), (h j).1.bdd.imp fun _ h => h.mp ((same j).mono fun _ e => e ▸ id)⟩
  have congr (j) : L.ofRow s (f j) = L.ofRow s (g j) := by
    obtain ⟨r, e⟩ := (rowGraph L s).sub_mem (x := (f j, L.ofRow s (f j))) (y := (g j, L.ofRow s (g j))) ⟨(h j).1, rfl⟩ ⟨rows j, rfl⟩
    exact sub_eq_zero.1 (e.symm.trans (Setting.Fun.le_ofRow r ((same j).mono fun i e => by simp [e])).eq_zero)
  refine ⟨J, ‹_›, g, (x · * (Bop.power K (δ - t))⁻¹.1), fun j => ⟨⟨rows j, fun i => ?_⟩, (Bop.deep_zero_iff.2 (h j).2.2.1).mul (.power_inv _),
    (h j).2.2.2.mul ((Bop.on_power ..).of_mul_eq_one (Units.mul_inv _))⟩, ?_⟩
  · simp only [g]; split; exacts [‹_›, fun _ => ⟨.const (zero_mem _), fun _ _ => by simp⟩]
  simp only [op_mul, mul_smul, ← Finset.smul_sum, ← congr, ← eq]
  rwa [smul_smul, ← op_mul, Units.mul_inv, op_one, one_smul]

variable [NeZero n] [Fintype Λ] {P : CellParameters G} {S : Shape} {D : Discs S} {Z : Set Site} {μ : ℝ} {x : G × Pt n} {F : Set (Matrix.SpecialLinearGroup (Fin n) ℚ_[ℓ])}
  {f : Λ → ∀ i, L.Idx i → Pt n → Cl} {M : ∀ i, Matrix (Λ × L.Idx i) (Λ × L.Idx i) Cl}

variable (h : Measures s Ω O I Θ (fun i (p : Λ × _) => f p.1 i p.2) M) (c : Cell L P D Z μ x) (r : ∀ l, IsRow s (f l) ∧ ∀ i u, s.Analytic Ω (f l i u))
  (sub : P.ball x.2 S.wide ⊆ Ω) (fits : Cells.Fits P S Y F) (mem : x.2 ∈ Y)

include h r sub fits mem in
theorem Measures.exists_factor (fix : s.Fixes (· ∈ Ω)) (o : S.tube x.2 P.loss D.outer ⊆ O) (i : S.tube x.2 P.depth D.inner ⊆ I) : ∃ m : Λ → Bop K, (∀ k, Deep 0 (m k) ∧ (m k).On Z) ∧
    ∀ l, Deep (Θ - (1 - P.err) * P.depth) (c.core * (c.read (L.ofRow s (f l)) - ∑ k, m k * block L M k l)) := by
  obtain ⟨g, B, b, e⟩ := h.lift
  have row (k) := isRow_cut (L := L) (f := fun i u => g i (k, u)) fix fun i u => ⟨(e ..).1, (e ..).2.1⟩
  have ord (k l) : Ordinary fun i => .of fun u v => M i (k, u) (l, v) := .of_int s.1 fun _ _ _ => h.mem ..
  refine ⟨fun k => c.read (L.ofRow s fun i u => Ω.indicator (g i (k, u))), fun k => ⟨c.deep (low_ofRow (row k) b <| .of_forall fun i u z m => ?_),
    c.on_read subset_rfl Setting.Fun.on_ofRow⟩, fun l => ?_⟩
  · simpa [sub (fits.tube_subset mem _ D.outer_le m)] using (e i (k, u)).2.2.1 z (o m)
  have mul (k) := isRow_mul (row k) (ord k l) (.of_forall fun _ _ _ => (h.mem ..).1)
  let w (k i v) := ∑ u, Matrix.of (fun u v => M i (k, u) (l, v)) u v • Ω.indicator (g i (k, u))
  obtain ⟨diff, val⟩ : (f l - ∑ k, w k, L.ofRow s (f l) - ∑ k, L.ofRow s (w k)) ∈ rowGraph L s :=
    (rowGraph L s).sub_mem (x := (f l, L.ofRow s (f l))) (y := (∑ k, w k, ∑ k, L.ofRow s (w k))) ⟨(r l).1, rfl⟩ (by rw [prod_mk_sum]; exact sum_mem fun k _ => ⟨mul k, rfl⟩)
  have this (k : Λ) : c.read (L.ofRow s fun i u => Ω.indicator (g i (k, u))) * block L M k l = c.read (L.ofRow s (w k)) := by
    rw [Setting.ofRow_mul (row k) (ord k l), map_smul]; rfl
  dsimp only at val; simp only [this, ← map_sum, ← map_sub, ← val]
  have eq (i u) : EqOn (f l i u - ∑ v, M i v (l, u) • g i v) ((f l - ∑ k, w k) i u) Ω := fun z m => by simp [w, m, Fintype.sum_prod_type]
  exact c.deep_core (Setting.Fun.analytic_ofRow diff (.of_forall fun i u => ((((r l).2 i u).sub (sum_mem (S := ofStage s Ω) fun v _ =>
    Leaf.Stage.Analytic.mul (.const (h.mem ..).1) (e ..).1)).congr (eq i u)).subset sub))
    (low_ofRow diff b <| .of_forall fun j u z m => eq j u (sub (fits.tube_subset mem _ D.inner_lt.le m)) ▸ (e j (l, u)).2.2.2 z (i m))

include h r fits mem in
theorem Measures.exists_cofactor (fix : s.Fixes (· ∈ Ω)) (lev : L.level ≤ s.2) (i : I ⊆ S.tube x.2 (P.depth - P.loss) D.inner) (low : Low c.lift univ O (-(4 * P.loss)))
    {y : Λ → Bop K} (tame : Tamed P D x.2 t (∑ l, op (y l) • L.ofRow s (f l))) (sZ : L.sites ⊆ Z) (k) : ∃ m : Bop K, m.On Z ∧ Deep (-(5 * P.loss)) m ∧
      Deep (t + P.depth - 5 * P.loss - Θ) (∑ l, block L M k l * (L.cut s.2 (x.1 • P.leaves.supp) * y l) - m * c.read (∑ l, op (y l) • L.ofRow s (f l))) := by
  classical
  obtain ⟨q, e⟩ := h.test
  have m := measurable_supp L P x.1
  obtain ⟨p, test, same⟩ := Leaf.exists_test (fun _ => (ofStage s Ω).toSubmodule) (fun i f (u : L.Idx i) => q i (k, u) f) (isWide_below s I Θ)
    (.of_forall fun i f a => ⟨fun _ _ => by ext; simp, fun _ _ => by ext; simp, fun u => ((e ..).2 f a).imp_right fun h l => h (.inl (val_iff.2 l))⟩)
  refine ⟨L.cut s.2 (x.1 • P.leaves.supp) * L.read s p c.lift, (Setting.on_cut.mono (subset_union_left.trans sZ)).mul ((c.on_lift.read s p).mono (union_subset le_rfl sZ)),
    (Bop.deep_zero_iff.2 Setting.norm_cut).mul (t := -(5 * P.loss)) ?_, ?_⟩
  · have := Setting.norm_read_le (r := 1) ((low.mul_deep (.power (5 * P.loss))).mem_inf (s := 0) h.piece lev (by linarith [P.loss_pos])
      (Λ := fun _ => ⟨(ofStage s Ω).toAddSubmonoid, fun c _ => Leaf.Stage.Analytic.mul (.const c.2.1)⟩) (((c.analytic Ω).smul (Bop.power K (5 * P.loss)).1).mem_span fix)) test
      (same.mono fun i h f a _ u => by rw [h.1 f a.1, one_pow]; exact ((e ..).2 f a.1).2 (.inr (zero_mul (σ.N i : ℝ) ▸ val_iff.2 a.2)))
    simpa using (Bop.deep_zero_iff.2 this).mul (.power_inv (5 * P.loss)) le_rfl
  rw [Deep, ← power_coe]
  refine le_of_eq_of_le (congrArg _ ?_) (Setting.Fun.IsBoundedByPow.read (r := pw (t + P.depth - 5 * P.loss - Θ)) (w := fun _ => pw Θ)
    ((c.low_sub fits mem tame).mono inter_subset_left i fun _ _ => by rw [← Leaf.pw_add, sub_add_cancel]) m h.fixes (fun _ _ _ o => by simp only [indicator, h.fixes o])
    ⟨_, Leaf.negPower_pos Θ, fun _ _ => le_rfl⟩ lev test (same.mono fun i h f _ => h.2 f))
  generalize c.read _ = a
  simp only [map_sub, mul_sub, map_sum, map_smul, op_smul_eq_mul, Finset.mul_sum, Setting.read_ofRow test (r _).1, mul_assoc, (Setting.commute_cut _).left_comm]
  congr! 3 with l
  · exact ordOp_congr _ (same.mono fun i h => by ext u v; simp only [Matrix.of_apply, h.1 _ ((r l).2 i v)]; exact ((e ..).1 (l, v)).symm)
  · rw [← mul_assoc, ← Setting.cut_inter m .univ, inter_univ]

end SteinbergForms.Filling.Irreducible
