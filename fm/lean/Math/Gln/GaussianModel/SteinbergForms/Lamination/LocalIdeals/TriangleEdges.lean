import Gln.GaussianModel.SteinbergForms.Lamination.NormalCrossings
import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.PowerOfIdealSum
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.CellKernels
noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal Pointwise
open Finset

section
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H ι : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  [OpensMeasurableSpace H] (L : Cuts K P H) {ε : ℝ}

theorem IsAxes.exists_grid [Fintype ι] {θ : ι → P → ℝ≥0} (h : IsAxes θ univ fun _ (_ : σ) (_ : H) => (1 : ℝ≥0)) (o : 0 < ε) (M : ι → ℝ) :
    ∃ E : Finset (ι → ℝ), ∀ s (A : L.Sub), L.only .univ s = s → (∀ β ∈ E, ∀ a ≥ 0, (∀ n, 0 < β n ∧ β n ≤ a n + ε) →
      (∀ T : Set ι, (∀ n ∈ T, β n < M n) → s ∉ ⨆ n ∈ T, L.vanishTo (θ n) (β n)) → (L.vanish fun i _ => monomial θ univ a i) ≤ A) → s ∈ A := by
  classical
  let E := (Iic fun n => ⌊M n / ε⌋₊).image fun k n => (k n + 1) * ε
  refine ⟨E, fun s A e k => ?_⟩
  have := h.mem_iSup (.const 1) {x ∈ (univ : Finset (Set ι)) ×ˢ E | s ∈ ⨆ n ∈ x.1, L.vanishTo (θ n) (x.2 n)} Prod.fst Prod.snd
    (mem_vanish_one.2 e) fun x m => by simpa only [mem_univ, true_and] using (mem_filter.1 m).2
  refine map_mem_biSup 1 this fun a ⟨p, l⟩ x m => ?_
  have b : (fun n => ((min ⌊a n / ε⌋₊ ⌊M n / ε⌋₊ : ℕ) + 1) * ε) ∈ E := mem_image.2 ⟨fun n => min _ _, mem_Iic.2 fun _ => min_le_right .., rfl⟩
  have lt (x) : x < (⌊x / ε⌋₊ + 1) * ε := (div_lt_iff₀ o).1 (Nat.lt_floor_add_one _)
  refine k _ b a p (fun n => ⟨by positivity, ?_⟩) (fun T u v => ?_) (by simpa using m)
  · grw [min_le_left, add_one_mul, (le_div_iff₀ o).1 (Nat.floor_le (div_nonneg (p n) o.le))]
  obtain ⟨n, -, t, l⟩ := l _ (mem_filter.2 ⟨mk_mem_product (mem_univ T) b, by exact v⟩)
  have u := u n t
  obtain e | e := min_choice ⌊a n / ε⌋₊ ⌊M n / ε⌋₊ <;> simp only [e] at l u
  exacts [(lt _).not_ge l, (lt _).not_gt u]

variable {L} in
theorem vanish_mul_le_sup {θ η η' : P → ℝ≥0} (x : IsIdeal η) (y : IsIdeal η') (h : ∀ z, θ z ≤ η z ⊔ η' z) {a b t u} (p : 0 ≤ a) (q : 0 ≤ b)
    (l : t ≤ a ∨ t + u < a + b) : (L.vanish fun i _ z => η z ^ expo a i * θ z ^ expo b i) ≤ L.vanishTo η t ⊔ L.vanishTo η' u := by
  obtain l | l := l
  · exact le_sup_of_le_left ((vanish_mono (.of_forall fun _ _ z => mul_le_of_le_one_right' (pow_le_one' ((h z).trans (sup_le (x.1 z) (y.1 z))) _))).trans
      (vanishTo_anti x.1 l))
  refine le_trans (vanish_mono ((scaledExponent_add p q).mono fun i e _ z => ?_)) (vanishTo_le_sup x y (fun _ => le_rfl) (add_nonneg p q) l)
  rw [e, pow_add]; gcongr; exacts [le_sup_left, h z]

theorem isIdeal_gap {m 𝕜} {φ χ : P → Hs m} (a : IsFn 𝕜 φ) (b : IsFn 𝕜 χ) : IsIdeal fun z => gap (φ z) (χ z) :=
  ⟨by simp, 𝕜, fun z => canon (φ z) * canon (χ z), by simp, ((nef_canon 𝕜).comp a).mul ((nef_canon 𝕜).comp b), ((nef_gap 𝕜).comp (a.prodMk b) :)⟩

end

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V : Type}

namespace Edge
variable (x : V ⊕ LeafGroup × Hs₂) (u v : V) (δ ε : D'ˣ)

theorem addr_mul (g) : addr ⟨x, v⟩ (ε * δ) g = addr ⟨.inl u, v⟩ ε g * addr ⟨x, u⟩ δ g := by simp [addr, shift, mul_assoc]

theorem dist_mul_le (j z) : dist ⟨x, v⟩ (ε * δ) j z ≤ dist ⟨x, u⟩ δ j z ⊔ dist ⟨.inl u, v⟩ ε j z := by
  simpa [dist, base, mul_smul] using gap_triangle (unitMat ε j • unitMat δ j • x.elim z Prod.snd j) (unitMat ε j • z u j) (z v j)

theorem dist_le_mul (j z) : dist ⟨.inl u, v⟩ ε j z ≤ dist ⟨x, u⟩ δ j z ⊔ dist ⟨x, v⟩ (ε * δ) j z := by
  simpa [dist, base, mul_smul, gap_comm (z u j)] using gap_triangle (unitMat ε j • z u j) (unitMat ε j • unitMat δ j • x.elim z Prod.snd j) (z v j)

theorem dist_le_right (j z) : dist ⟨x, u⟩ δ j z ≤ dist ⟨.inl u, v⟩ ε j z ⊔ dist ⟨x, v⟩ (ε * δ) j z := by
  simpa [dist, base, mul_smul, gap_comm (z v j), or_comm] using gap_triangle (unitMat ε j • unitMat δ j • x.elim z Prod.snd j) (z v j) (unitMat ε j • z u j)

variable [Fintype V]

theorem isIdeal (e : Edge V) (δ j) : IsIdeal (e.dist δ j) :=
  isIdeal_gap ((isFn_apply j).comp (isFn_pair_smul e.exists_isFn.choose_spec _)) ((isFn_apply (A := fun _ => Hs m) j).comp (isFn_apply (A := fun _ => Hs₂) e.tip))

theorem fine_ker {e : Edge V} {L : Cuts K (V → Hs₂) (V → LeafGroup)} {ψ : Cell 𝔾} {s} (h : s ∈ e.ker L ψ) (δ t) :
    ∀ᶠ Z in L.fine, (e.addr δ Z.pt, t) ∈ ψ → L.only Z.set s ∈ L.boxIdeal (e.dist δ) t :=
  (fine_mem (ψ.isOpen.preimage ((e.continuous_addr δ).prodMk (continuous_const (y := t)))).measurableSet).mono fun Z a b =>
    mem_ker.1 h δ t _ Z.measurable fun g o => (a g o).2 b

end Edge

theorem IsForest.exists_grid [Fintype V] [DecidableEq V] {e f : Edge V} (h : IsForest ![e, f]) (L : Cuts K (V → Hs₂) (V → LeafGroup)) (δ ε) {η} (o : 0 < η) (t : Width) :
    ∃ E : Finset (Width × Width), ∀ s (A : L.Sub), L.only .univ s = s → (∀ β ∈ E, ∀ a ≥ (0 : Width), ∀ b ≥ (0 : Width), β.1.Pos → β.2.Pos →
      (∀ j, β.1 j ≤ a j + η ∧ β.2 j ≤ b j + η) → (β.1 ≤ t → s ∉ L.boxIdeal (e.dist δ) β.1) → (β.2 ≤ t → s ∉ L.boxIdeal (f.dist ε) β.2) →
      (β.1 ≤ t → β.2 ≤ t → s ∉ L.boxIdeal (e.dist δ) β.1 ⊔ L.boxIdeal (f.dist ε) β.2) →
        ∃ j, (L.vanish fun i _ z => e.dist δ j z ^ expo (a j) i * f.dist ε j z ^ expo (b j) i) ≤ A) → s ∈ A := by
  classical
  obtain ⟨E, k⟩ := (h.isAxes ![δ, ε] univ (f := fun _ (_ : σ) (_ : V → LeafGroup) => (1 : ℝ≥0)) fun _ _ _ => rfl).exists_grid L o fun n => t n.2 + 1
  refine ⟨E.image fun β => (curry β 0, curry β 1), fun s A u l => k s A u fun β mem a p b out => ?_⟩
  replace out (S : Set (Fin 2)) (l : ∀ k ∈ S, curry β k ≤ t) : s ∉ ⨆ k ∈ S, L.boxIdeal ((![e, f] k).dist (![δ, ε] k)) (curry β k) := fun h =>
    out (Prod.fst ⁻¹' S) (fun n h => (l _ h n.2).trans_lt (lt_add_one _)) (by
      revert h; refine SetLike.le_def.1 (iSup₂_le fun k mem => iSup_le fun j => ?_) (x := s); exact le_iSup₂_of_le (k, j) mem le_rfl)
  obtain ⟨j, l⟩ := l (curry β 0, curry β 1) (mem_image_of_mem _ mem) (curry a 0) (fun j => p (0, j)) (curry a 1) (fun j => p (1, j)) (fun j => (b (0, j)).1)
    (fun j => (b (1, j)).1) (fun j => ⟨(b (0, j)).2, (b (1, j)).2⟩) (fun x => by simpa using out {0} (by simpa)) (fun x => by simpa using out {1} (by simpa))
    fun x y => by simpa only [_root_.iSup_insert, _root_.iSup_singleton, Matrix.cons_val] using out {0, 1} (by simp [x, y])
  refine le_trans (vanish_mono (.of_forall fun i _ z => ?_)) l
  rw [monomial, Fintype.prod_prod_type_right]
  exact (prod_le_prod_of_subset_of_le_one (subset_univ {j}) fun _ _ _ => prod_le_one fun _ _ => pow_le_one' (Edge.dist_le_one ..) _).trans (by simp)

end SteinbergForms.Lam
