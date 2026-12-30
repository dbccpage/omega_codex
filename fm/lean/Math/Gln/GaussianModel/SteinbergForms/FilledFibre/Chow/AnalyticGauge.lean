import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.WeightedCoefficients
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.RowCompression

noncomputable section
namespace SteinbergForms.Filling.Chow
open Maass SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Cells Matrix Local.Lengths
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt zeta)
open Local (IsInt ApproxAnnihilates small)
open Fintype (card)
open scoped Kronecker
variable [SteinbergRankThree.Datum] {σ : Scale} {n : ℕ} {S ι : Type} {κ κ' μ μ' : σ → Type} [∀ i, Fintype (κ i)] [∀ i, Fintype (κ' i)] [∀ i, Fintype (μ i)]
  {𝒜 : Subalgebra Cl (S → Cl)} {𝓤 : Filter (S × S)} {θ : ℝ}

variable (𝒜 𝓤 θ) in
structure Tight (A : S → ∀ i, Matrix (μ i) (κ i) Cl) : Prop where
  int (y : S) : IsInt (A y)
  mem (i u v) : (A · i u v) ∈ 𝒜
  few : ∃ c > 0, ∀ i, card (μ i) ≤ c * card (κ i)
  slow : ∃ U ∈ 𝓤, ∀ ε > (0 : ℝ), ∀ᶠ i in σ.𝒰, ∀ p ∈ U, ∀ v s, ‖v‖ ≤ small (s - θ) i → ApproxAnnihilates (A p.2 i) (small s i) v → ApproxAnnihilates (A p.1 i) (small (s - ε) i) v

theorem Margins.kronecker {A : S → ∀ i, Matrix (μ' i) (κ' i) Cl} {B : S → ∀ i, Matrix (μ i) (κ i) Cl} (h : Margins 𝒜 𝓤 θ A) (k : Tight 𝒜 𝓤 θ B) :
    Margins 𝒜 𝓤 θ fun y i => A y i ⊗ₖ B y i := by
  refine ⟨fun y => isInt_kronecker (h.int y) (k.int y), fun i u v => mul_mem (h.mem ..) (k.mem ..), fun ε p => ?_⟩
  obtain ⟨⟨c, q, few⟩, U, u, b⟩ := And.intro k.few k.slow
  obtain ⟨V, v, a⟩ := h.slow (ε / 2 / c) (by positivity)
  refine ⟨_, inter_mem u v, ?_⟩
  filter_upwards [a, b _ (half_pos p)] with i ⟨E, e, a⟩ b
  refine ⟨E ×ˢ .univ, ?_, fun y m v s l d x o => ?_⟩
  · grw [Finset.card_product, Finset.card_univ, few i, Nat.cast_mul, e, half_le_self p.le]; apply le_of_eq; simp only [Fintype.card_prod, Nat.cast_mul]; field_simp
  have bd {t} {m : Type} [Fintype m] {v : m → Cl} := pi_norm_le_iff_of_nonneg (x := v) (small_gt t i).le
  have := approxKernel_kronecker_iff_left.1 (approxKernel_kronecker_iff_right.2 fun u => b y m.1 _ s (bd.2 fun _ => dot_le (small_gt ..).le (entry_le (h.int _) i u) fun _ => bd.1 l _) (approxKernel_kronecker_iff_right.1 d u)) x.2
  refine le_of_eq_of_le (congrArg _ ?_) ((a y m.2 _ _ (bd.2 fun _ => dot_le (small_gt ..).le (entry_le (k.int _) i _) fun _ =>
    (bd.1 l _).trans (small_le_small (by linarith) i)) this x.1 (by simpa using o)).trans (small_le_small ?_ i))
  · simp [mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  · linarith [div_le_self (half_pos p).le (Nat.one_le_cast.2 q)]

structure Gauges (s : Leaf.Stage) (Ω P I : Set (Pt n)) (Θ : ℝ) (f : ∀ i, κ i → Pt n → Cl) (G : ∀ i, Matrix (κ i) (κ i) Cl) : Prop where
  fixes : s.Fixes (· ∈ I)
  mem (i u v) : G i u v ∈ s.1.int
  lift : ∃ (h : ∀ i, κ i → Pt n → Cl) (M c : ℝ), ∀ i u, s.Analytic Ω (h i u) ∧ Val Ω (M * σ.N i) (h i u) ∧ Val P (-c) (h i u) ∧
    Val I (Θ * σ.N i - c) (f i u - ∑ v, G i v u • h i v)
  test : ∃ q : ∀ i, κ i → (Pt n → Cl) →ₗ[Cl] Cl, ∀ i u, (∀ v, q i u (f i v) = G i u v) ∧
    ∀ g, s.Analytic Ω g → q i u g ∈ s.1 ∧ (Val I (Θ * σ.N i) g → ‖q i u g‖ ≤ 1)

theorem val_sum [Fintype ι] {Y : Set (Pt n)} {f : ι → _} {v : ι → Cl} {s t r : ℝ} (h : ∀ j, ‖v j‖ ≤ (ℓ : ℝ) ^ s) (k : ∀ j, Val Y t (f j)) (l : r + s ≤ t := by linarith) :
    Val Y r (∑ j, v j • f j) := fun z m => by
  rw [Finset.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => (norm_mul_le ..).trans (mul_le_rpow (h j) (k j z m))

theorem under_mul {l m k : Type} [Fintype m] [Fintype k] {c : Matrix l m Cl} (h : ∀ u v, ‖c u v‖ ≤ 1) (i : σ) (a : Matrix m k Cl) : Under i 0 a (c * a) :=
  fun _ s d => (add_zero s).symm ▸ approxKernel_mul_iff.2 fun u => dot_le (small_gt ..).le (h u) d

set_option maxHeartbeats 600000 in
theorem exists_gauge [NeZero n] [Fintype ι] {V Ω : Set (Pt n)} {P} {ρ : Pt n → ι → _} {u : ι → ℝ} (h : Pieces V (Cells.integral V) P ρ) (aff : Leaf.Affinoid Ω) (sub : ∀ y ∈ V, P y ⊆ Ω)
    (pos : ∀ j, 0 < u j) : ∀ᶠ k in atTop, ∀ {𝕜₀} {κ : σ → Type} [∀ i, Fintype (κ i)] {f : ∀ i, κ i → Pt n → Cl},
      (∀ i v, Leaf.Stage.Analytic (𝕜₀, k) Ω (f i v) ∧ Val Ω 0 (f i v)) → (∀ i, σ.N i ^ (2 * n - 1) ≤ card (κ i)) → ∀ Θ θ,
      ∃ (μ : σ → Type) (_ : ∀ i, Fintype (μ i)) (A : V → ∀ i, Matrix (μ i) (κ i) Cl), Tight (analyticOn V) (weak (analyticOn V)) θ A ∧
        ∀ y : V, ∃ 𝕜 ≥ 𝕜₀, ∃ G, (∀ i, Under i 0 (A y i) (G i) ∧ Under i 0 (G i) (A y i)) ∧
          Gauges (𝕜, k) Ω (P y) (Cells.inner (P y) (ρ y) fun j => (ℓ : ℝ) ^ (-u j)) Θ f G := by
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
      (fun z m => (hf i v).2 z (sub y y.2 m)) (fun _ _ => by simp only [sub_self, Pi.zero_apply, norm_zero]; positivity) ..).trans (by simp)⟩⟩
  refine ⟨fun i => X.ν × F i, inferInstance, fun y i => .of fun x v => ψ y i x (f i v), ⟨fun y => (rat y).exists.imp fun _ h => h.2.2, fun i x v => ?_,
    ⟨card X.ν * b ^ card ι + 1, by positivity, fun i => ?_⟩, _, eventually_pieces h (𝒜 := analyticOn V) (fun a => mem_analyticOn a.1.2) r0, fun δ d => ?_⟩, fun y => ?_⟩
  · exact Subalgebra.smul_mem _ (mem_analyticOn (regular_integral V ▸ X.regular (reg _ (mem_ofLevel.2 ⟨_, (hf i v).1⟩)) x.1 x.2)) _
  · grw [← many i, ← Nat.le_add_right (card X.ν * _) 1, ← h.card]; simp [F, mul_pow, mul_assoc]
  · filter_upwards [((tendsto_natCast_atTop_atTop.comp σ.tendsto_N).const_mul_atTop d).eventually_ge_atTop ((c : ℝ) + 1)] with i (big : _ ≤ δ * σ.N i) y m v s l dies x
    have app (y x) : (Matrix.of (fun x v => ψ y i x (f i v)) *ᵥ v) x = ψ y i x (∑ j, v j • f i j) := by simp [mulVec, dotProduct, mul_comm]
    have mem (y) := sum_mem (t := .univ) fun j _ => Subalgebra.smul_mem _ (lev y (hf i j).1) (v j)
    obtain ⟨a, b⟩ := val_lowMon (t := s * σ.N i) (ex y.2) p (out le_sup_left i) (mem _) (val_sum (fun j => (norm_le_pi_norm v j).trans l) fun j z m => (hf i j).2 z (sub _ y.2.2 m))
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
    ?_, fun i => Sheets.Zeros.entry_mul_mem (ha i) (int i), ⟨fun i v => ∑ x, d i x v • e y i x, -(c + 1 + M * Θ + M), c + 1, fun i v => ⟨?_, ?_, ?_, ?_⟩⟩,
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
    convert (val_lowMon (t := 0) (ex y) p (out le_sup_right i) (lev y (hf i v).1) (fun z m => ((hf i v).2 z (sub y y.2 m)).trans rpow_le)
      fun x => by rw [neg_zero, Real.rpow_zero]; exact (int i x v).2).2 using 2
    · ring
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; congr! 1 with x
    rw [← Finset.sum_smul]; congr 1; exact (Finset.sum_congr rfl fun _ _ => mul_comm ..).trans congr($(inv i) x v)
  · rw [LinearMap.sum_apply, eq]
    refine ⟨sum_mem fun x _ => mul_mem (ha ..).1 (rat i x g m), fun b => dot_le zero_le_one (fun x => (ha i v x).2) fun x => ?_⟩
    exact (weighted_le (t := 0) (ex y) p (lev y m) (zero_mem _) (fun _ _ => by simp) (by simpa using b) ..).trans (by simp)

end SteinbergForms.Filling.Chow
