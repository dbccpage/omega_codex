import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.ReadersInOneOperator
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.JetDualBases

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField ordOp Ordinary)
open SteinbergRankThree.Bop
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (p_pos p_rpow_pos p_rpow_le)
open scoped NNReal
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} {s t : ℝ} {Y V : Set (Pt n)} {A B : Set G} {φ : L.Fun} {u : Bop K} {k : Leaf.Stage}

theorem power_coe (t : ℝ) : (pw t : ℝ) = (ℓ : ℝ) ^ (-t) := by rw [pw, NNReal.coe_rpow, Real.rpow_neg_eq_inv_rpow]; rfl
theorem deep_iff_power : Deep t u ↔ ‖u‖₊ ≤ pw t := by rw [Deep, ← power_coe]; rfl
theorem val_iff {f} {N : ℕ} : Val Y (t * N) f ↔ ∀ z ∈ Y, ‖f z‖₊ ≤ pw t ^ N := by simp only [Val, negPower_pow, ← power_coe]; rfl

theorem tendsto_power_left (t : ℝ) : Tendsto pw (𝓝[<] t) (𝓝 (pw t)) := NNReal.tendsto_coe.1 <| by
  simp only [power_coe]; exact (((Real.continuous_const_rpow p_pos.ne').comp continuous_neg).tendsto t).mono_left nhdsWithin_le_nhds

theorem deep_of_forall_lt (h : ∀ s < t, Deep s u) : Deep t u :=
  deep_iff_power.2 (ge_of_tendsto (tendsto_power_left t) (eventually_nhdsWithin_of_forall fun s l => deep_iff_power.1 (h s l)))

abbrev Low (φ : L.Fun) (A : Set G) (Y : Set (Pt n)) (t : ℝ) : Prop := φ.IsBoundedByPow A Y fun _ => pw t

theorem Low.of_le (h : Low φ A Y s) (a : B ⊆ A) (b : V ⊆ Y) (l : t ≤ s := by linarith) : Low φ B V t :=
  h.mono (inter_subset_left.trans a) b fun _ _ => negPower_anti l

theorem Low.mul_deep (h : Low φ A Y s) (k : Deep t u) : Low (op u • φ) A Y (t + s) :=
  (h.smul u).mono inter_subset_left .rfl fun _ _ => by grw [pw_add, deep_iff_power.1 k]

theorem Low.of_forall_lt (h : ∀ s < t, Low φ A Y s) : Low φ A Y t := .of_forall_pos fun _ p =>
  let ⟨s, a, b⟩ := (((tendsto_power_left t).eventually_le_const (lt_add_of_pos_right _ p)).and self_mem_nhdsWithin).exists
  (h s b).mono inter_subset_left .rfl fun _ _ => a

theorem isWide_below (k : Leaf.Stage) (Y : Set (Pt n)) (t) : IsWide (σ := σ) (n := n) k fun i => below k.1 Y fun _ => pw t ^ σ.N i :=
  ⟨_, negPower_pos t, .of_forall fun _ _ _ h z _ => h z⟩

theorem fixes_indicator {α} [Zero α] (h : k.Fixes (· ∈ Y)) (c : α) : k.Fixes (Y.indicator fun _ => c) := fun _ _ _ e => by
  classical simp only [indicator_apply, show (_ ∈ Y) = (_ ∈ Y) from h e]

theorem Low.mem_inf (h : Low φ univ Y t) (f : k.Fixes (· ∈ Y)) (l : L.level ≤ k.2) (p : s < t) {Λ : σ → Submodule k.1.int (Pt n → Cl)}
    (m : φ ∈ L.span k (Λ ·)) : φ ∈ L.span k fun i => (Λ i ⊓ below k.1 Y fun _ => pw s ^ σ.N i : Submodule ..) :=
  mem_span_inf m (add_tsub_cancel_of_le (negPower_anti p.le) ▸ h.mem_span f (fixes_indicator f _) (tsub_pos_of_lt (powNeg_lt_powNeg_iff.2 p))) (isWide_below ..)

theorem le_ofRow_mul {f : ∀ i, L.Idx i → Pt n → Cl} {w : Pt n → ℝ≥0} (r : IsRow k f) (c : ℝ) (h : ∀ᶠ i in σ.𝒰, ∀ u, ∀ z ∈ Y, ‖f i u z‖ ≤ c * w z ^ σ.N i) :
    (L.ofRow k f).IsBoundedByPow A Y w := by
  obtain ⟨j, l⟩ := pow_unbounded_of_one_lt c ell_gt
  have z : (ℓ : Cl) ^ j ≠ 0 := by simp
  have R : IsRow k fun i u => (ℓ : Cl) ^ j • f i u := ⟨r.mem.mono fun _ m u => (k.fns n).smul_mem (m u) (ℓ ^ j), r.bdd.imp fun _ b => b.mono fun _ b u z =>
    (nnnorm_mul ..).trans_le (mul_le_of_le_one_of_le (mod_cast IsUltrametricDist.nnnorm_natCast_le_one Cl (ℓ ^ j)) (b u z))⟩
  have o : Ordinary fun i => ((ℓ : Cl) ^ j)⁻¹ • (1 : Matrix (L.Idx i) (L.Idx i) Cl) := by fun_prop
  have := (Fun.le_ofRow (L := L) (Z := A) (Y := Y) (w := w) R (h.mono fun i h u z m => by
    simpa [← NNReal.coe_le_coe, Local.norm_p, inv_mul_le_iff₀ (pow_pos p_pos j)] using (h u z m).trans (by gcongr : _ ≤ (ℓ : ℝ) ^ j * w z ^ σ.N i))).smul
      (ordOp K L.chart fun i => ((ℓ : Cl) ^ j)⁻¹ • 1)
  rw [← ofRow_mul R o] at this
  simpa [Matrix.one_apply, z] using this.mono (w := w) inter_subset_left .rfl fun _ _ => mul_le_of_le_one_left' (NNReal.coe_le_coe.1
    (SteinbergRankThree.norm_ordOp_le_one (C := ‖((ℓ : Cl) ^ j)⁻¹‖) _ (.of_forall fun i u v => by by_cases e : u = v <;> simp [e])))

theorem low_ofRow {f : ∀ i, L.Idx i → Pt n → Cl} (r : IsRow k f) (κ : ℝ) (h : ∀ᶠ i in σ.𝒰, ∀ u, Val Y (t * σ.N i - κ) (f i u)) : Low (L.ofRow k f) A Y t :=
  le_ofRow_mul r ((ℓ : ℝ) ^ κ) (h.mono fun i h u z m => (h u z m).trans_eq (by rw [← NNReal.coe_pow, negPower_pow, power_coe, ← Real.rpow_add p_pos]; ring_nf))

theorem isRow_add {ι : σ → Type} {f g : ∀ i, ι i → Pt n → Cl} (h : IsRow k f) (h' : IsRow k g) : IsRow k (f + g) :=
  let ⟨⟨A, a⟩, B, b⟩ := And.intro h.bdd h'.bdd
  ⟨(h.mem.and h'.mem).mono fun _ m u => add_mem (m.1 u) (m.2 u), max A B, (a.and b).mono fun _ m u z =>
    (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le ((m.1 u z).trans (by gcongr; simp)) ((m.2 u z).trans (by gcongr; simp)))⟩

variable (L k) in
def rowGraph : AddSubgroup ((∀ i, L.Idx i → Pt n → Cl) × L.Fun) :=
  have z : IsRow k (0 : ∀ i, L.Idx i → Pt n → Cl) := ⟨by simp, 0, by simp⟩
  have o : L.ofRow k 0 = 0 := by simpa using ofRow_add (L := L) z z
  { carrier := {p | IsRow k p.1 ∧ L.ofRow k p.1 = p.2}
    zero_mem' := ⟨z, o⟩
    add_mem' a b := ⟨isRow_add a.1 b.1, (ofRow_add a.1 b.1).trans congr($(a.2) + $(b.2))⟩
    neg_mem' {p} a :=
      have : IsRow k (-p.1) := ⟨by simpa using a.1.mem, by simpa using a.1.bdd⟩
      ⟨this, eq_neg_of_add_eq_zero_left (by rw [← a.2, Prod.fst_neg, ← ofRow_add this a.1, neg_add_cancel, o])⟩ }

theorem isRow_mul {f : ∀ i, L.Idx i → Pt n → Cl} {a : ∀ i, Matrix (L.Idx i) (L.Idx i) Cl} (h : IsRow k f) (o : Ordinary a)
    (m : ∀ᶠ i in σ.𝒰, ∀ u v, a i u v ∈ k.1) : IsRow k fun i v => ∑ u, a i u v • f i u := by
  obtain ⟨⟨A, p, a⟩, B, b⟩ := And.intro o.exists_le h.bdd
  refine ⟨(h.mem.and m).mono fun _ m v => sum_mem fun u _ => (k.fns n).smul_mem (m.1 u) ⟨_, m.2 u v⟩, A.toNNReal * B, (a.and b).mono fun _ m v z => ?_⟩
  rw [Finset.sum_apply, mul_pow]
  exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun u _ => nnnorm_mul_le_of_le (NNReal.coe_le_coe.1 (by simpa [p.le] using m.1 u v)) (m.2 u z)

theorem Split.fixes_depths {ι : Type} [Fintype ι] {Z : ι → _} {m} (X : Split k Y Z m) (u) : k.Fixes (· ∈ depths Y Z u) := fun τ y z e => by
  have this (x) : ‖τ x‖ = ‖x‖ := (spectralNorm_eq_of_equiv (τ.restrictScalars ℚ_[ℓ]) x).symm
  simp only [depths, inner, mem_ofPred, show (z ∈ Y) = (y ∈ Y) from X.fixes e, fun i => k.polynomials_le_functions (X.Z_mem i) e, this]

end SteinbergForms.Filling.Cells
