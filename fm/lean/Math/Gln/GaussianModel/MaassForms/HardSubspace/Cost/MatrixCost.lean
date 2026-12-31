import Gln.GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.LimitingComplexity
import Gln.GaussianModel.MaassForms.HardSubspace.Cost.Product
import Gln.GaussianModel.MaassForms.HardSubspace.Cost.EntryOperators
import Gln.GaussianModel.MaassForms.HardSubspace.Cost.RowExcess

noncomputable section
namespace Maass.HardSubspace₂.MatrixWeightRulesCost
open GaussianFoundations.Cost GaussianFoundations.Cube.CubeVolumes Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
open Matrix (fromBlocks blockDiagonal)
variable {K A ι α β α' β' : Type} [Field K] [CharZero K] [Ring A] [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
  (Φ : Coeffs K A) (T : Letters ι) (q : ℝ) (v : AbsoluteValue K ℝ) (ε : ℝ) {x y δ : ℝ} {m : Matrix α β (Entry A ι)}

def Within (m : Matrix α β (Entry A ι)) (x : ℝ) : Prop := LinearExpansionBound v T q ((matrices ι Φ).base ε) (fun n => log (card (Index ι Φ n)) + x) (arr Φ m)

def raw : MatFun (Entry A ι) := fun _ _ _ _ m => least (Within Φ T q v ε m)

variable {Φ T q v ε}

namespace Within

theorem mono (h : Within Φ T q v ε m x) (l : x ≤ y) : Within Φ T q v ε m y := LinearExpansionBound.le h fun _ => by linarith

theorem unmarginalisedWeight_le_exp (h : Within Φ T q v ε m x) : raw Φ T q v ε m ≤ exp x := least_le fun _ _ => h.mono (by linarith)

theorem zero (h : ∀ i j, m i j = 0) : Within Φ T q v ε m x := LinearExpansionBound.zero fun _ => Matrix.ext (by simp [h])

theorem one [DecidableEq α] : Within Φ T q v ε (1 : Matrix α α _) (log (card α)) := by
  rcases isEmpty_or_nonempty α with _ | _
  · exact zero isEmptyElim
  exact (LinearExpansionBound.one fun n => α × Index ι Φ n).weaken (by simp [Real.log_mul, add_comm]) (eventually_one_eq_arr Φ)

theorem left (h : Within Φ T q v ε m x) {f : Matrix α' α (Entry A ι)} (k : ∀ i j g, (matrices ι Φ).Tiny v ε (1 * g.2.toAdd + y) ((f i j).coeff g)) (hδ : 0 < δ) :
    Within Φ T q v ε (f * m) (x + (y + δ)) :=
  let ⟨_, hE⟩ := exists_arr_support_subset Φ f
  (LinearExpansionBound.left h y hδ hE fun _ p => (Coeffs.eventually_hasCoefficientBound_entry k p).mono fun _ h _ _ => h _ _ _ _ _).weaken (fun _ => (add_assoc ..).le) (eventually_arr_mul Φ f m)

theorem right (h : Within Φ T q v ε m x) (hε : 0 < ε) {f : Matrix β β' (Entry A ι)} (k : ∀ i j, f i j ∈ rightOrder Φ T q v ε) (hδ : 0 < δ) :
    Within Φ T q v ε (m * f) (x + δ) := by
  classical
  choose N w l e c hw hc k using fun p : β × β' => rightOrder_sum hε (k p.1 p.2)
  refine (LinearExpansionBound.right h (L := Σ p, Fin (N p)) (C := fun n => β' × Index ι Φ n) (E := Finset.univ.image fun u : Σ p, Fin (N p) => e u.1 u.2)
    (fun u => w u.1 u.2) (fun u => l u.1 u.2) (fun _ => hw _ _)
    (fun n g => if (g.2.1.1, g.2.2.1) = g.1.1 then single (e _ g.1.2) (Φ.val (c _ g.1.2) _ g.2.1.2 g.2.2.2) else 0) hδ (fun n g => ?_) (fun δ p => ?_)
    fun _ _ _ => rfl).weaken (fun _ => (add_assoc ..).le) ?_
  · split_ifs
    exacts [Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_image.2 ⟨g.1, Finset.mem_univ _, rfl⟩)), by simp]
  · filter_upwards [eventually_all.2 fun u : Σ p, Fin (N p) => hc _ u.2 δ p] with n h g
    obtain ⟨r⟩ := ‹Nonempty ι›
    split_ifs
    · intro a; by_cases z : a = e _ g.1.2
      · simpa [z, sub_eq_add_neg, add_assoc] using h g.1 (g.2.1.2, r) (g.2.2.2, r)
      · simp [z]
    · simp [HasCoefficientBound]
  · filter_upwards [eventually_arr_mul Φ m f, op_term (ι := ι) Φ, eventually_all.2 fun p => op_sum Φ .univ fun u => term ((w p u).map fun z : ℤ => z * c p u) 1 (e p u),
      (matrices ι Φ).ev <| eventually_all.2 fun p => eventually_all.2 fun u => eventually_all.2 fun r => eventually_all.2 fun s =>
        (Φ.val_mul (w p u r s) (c p u)).and (val_int Φ (w p u r s))] with n a b d z
    refine .trans (congrArg (arr Φ m n * ·) (Matrix.ext fun i j => ?_)) a
    rw [arr_apply_eq_op, k (i.1.1, j.1.1), d, Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_eq_single (i.1.1, j.1.1) fun _ h => by simp [h.symm]]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [b, Matrix.map_apply, (z ..).1, (z ..).2, ← zsmul_eq_mul, Matrix.smul_apply]
    simp [AddMonoidAlgebra.intCast_def, mul_comm]

theorem part (h : Within Φ T q v ε m x) (f : α' → Option α) (g : β' → Option β) :
    Within Φ T q v ε (.of fun i j => (f i).elim 0 fun i => (g j).elim 0 (m i)) x := by
  rcases isEmpty_or_nonempty (α × β) with e | ⟨⟨i₀, j₀⟩⟩
  · refine zero fun i j => ?_
    rw [Matrix.of_apply]
    rcases f i with _ | i <;> rcases g j with _ | j <;> first | rfl | exact e.elim (i, j)
  · refine LinearExpansionBound.pull h fun n => ⟨fun j => (g j.1).isSome, fun i => (f i.1).isSome, fun j => ((g j.1).getD j₀, j.2), fun i => ((f i.1).getD i₀, i.2), Matrix.ext fun i j => ?_⟩
    rcases h : f i.1.1 with _ | _ <;> rcases k : g j.1.1 with _ | _ <;> simp [pull, h, k]

theorem add {m' : Matrix α' β' (Entry A ι)} (h : Within Φ T q v ε m x) (k : Within Φ T q v ε m' y) : Within Φ T q v ε (fromBlocks m 0 0 m') (log (exp x + exp y)) :=
  (LinearExpansionBound.add (h.part (Sum.getLeft? (β := α')) (Sum.getLeft? (β := β'))) (k.part Sum.getRight? Sum.getRight?)).weaken (fun _ => le_rfl) <|
    .of_forall fun n => Matrix.ext <| by rintro ⟨⟨i | i, _⟩, _⟩ ⟨⟨j | j, _⟩, _⟩ <;> simp

theorem copies {z : Matrix α' β' (Entry A ι)} (h : Within Φ T q v ε (fromBlocks m 0 0 z) x) (r : ℕ+) :
    Within Φ T q v ε (fromBlocks (blockDiagonal fun _ : Fin r => shift (Matrix ι ι A) Empty (log (r : ℕ)) • m) 0 0 z) x := by
  refine (LinearExpansionBound.inflate h (M' := fun n => flat (fromBlocks (blockDiagonal fun _ : Fin r => (single (log (r : ℕ)) 1 : Pol K) • m.map (op Φ n)) 0 0 (z.map (op Φ n))))
    (fun b : Bool => if b then r else 1) (fun _ i => i.1.isLeft) (fun _ i => i.1.isLeft) (fun _ i => (i.1.map Prod.fst id, i.2))
    (fun _ i => (i.1.map Prod.fst id, i.2)) (fun _ i => i.1.elim (·.2) 0) (fun _ i => i.1.elim (·.2) 0) ?_ ?_ ?_ ?_).weaken (fun _ => le_rfl)
    ((eventually_arr_shift_mul Φ m fun _ => log (r : ℕ)).mono fun n h => Matrix.ext ?_)
  · rintro n ⟨⟨i | i, _⟩, _⟩ ⟨⟨j | j, _⟩, _⟩ <;> simp
  · rintro n ⟨i | i, _⟩ <;> simp
  · rintro n ⟨i | i, _⟩ <;> simp
  · rintro n ⟨⟨i | i, _⟩, _⟩ ⟨⟨j | j, _⟩, _⟩ <;> simp [flat, ← AddMonoidAlgebra.one_def]
    by_cases e : i.2 = j.2 <;> simp [Matrix.blockDiagonal_apply, Fin.val_inj, e]
  · simp only [arr_apply_eq_op, Prod.forall, Matrix.of_apply] at h
    rintro ⟨⟨i | i, _⟩, _⟩ ⟨⟨j | j, _⟩, _⟩ <;> simp [flat]
    by_cases e : i.2 = j.2 <;> simp [Matrix.blockDiagonal_apply, e, h]

end Within

theorem exists_within (hv : Φ.Bounded v) (hε : 0 < ε) : ∃ x, Within Φ T q v ε m x := by
  classical
  obtain ⟨y, hy⟩ : ∃ y, ∀ i k, ∀ g ∈ (m i k).coeff.support, (matrices ι Φ).Tiny v ε (1 * g.2.toAdd + y) ((m i k).coeff g) := by
    refine (eventually_all.2 fun i => eventually_all.2 fun k => (Finset.eventually_all _).2 fun g _ => ?_).exists (f := atTop)
    obtain ⟨r, h⟩ := bounded_matrices hv ((m i k).coeff g)
    exact (eventually_ge_atTop (ε * r - g.2.toAdd)).mono fun y hy => (h.tiny hε).mono (by linarith)
  refine ⟨_, m.mul_one ▸ Within.one.left (f := m) (y := y) (fun i k g => ?_) one_pos⟩
  by_cases h : (m i k).coeff g = 0
  exacts [h ▸ .zero, hy i k g (by simpa)]

theorem isRaw (hv : Φ.Bounded v) (hε : 0 < ε) : IsPreColengthFunction (leftOrder ι Φ v ε) (rightOrder Φ T q v ε) (raw Φ T q v ε) where
  shift_mem h := Subring.subset_closure (.inl ⟨1, _, small_one (div_nonneg h hε.le), by rw [map_one]; rfl⟩)
  one := Within.one.unmarginalisedWeight_le_exp.trans (by simp)
  left f m k := least_mono (exists_within hv hε) fun x h δ p =>
    (h.left (y := 0) (fun i j => by simpa using Coeffs.tiny_of_int hε (leftOrder_le (k i j))) p).mono (by simp)
  right m a k := least_mono (exists_within hv hε) fun x h δ => h.right hε k
  tri a x b := le_least (exists_within hv hε) fun x h => Within.unmarginalisedWeight_le_exp <| by
    refine LinearExpansionBound.graded h (Sum.elim 0 1) (fun _ => Prod.fst) (fun _ i => Sum.elim 0 1 i.1) ?_ ?_ <;> rintro n ⟨⟨i | i, _⟩, _⟩ ⟨⟨j | j, _⟩, _⟩ <;> simp
  add a b := sub_le_iff_le_add.1 <| le_least (exists_within hv hε) fun x h => sub_le_comm.1 <| le_least (exists_within hv hε) fun y k =>
    sub_le_iff_le_add'.2 <| (h.add k).unmarginalisedWeight_le_exp.trans_eq (Real.exp_log (by positivity))
  smul e m := le_least (exists_within hv hε) fun x h => by
    rw [← le_div_iff₀' (by positivity), ← Real.exp_sub]
    exact Within.unmarginalisedWeight_le_exp <| (LinearExpansionBound.smul h e).weaken (fun _ => by linarith) ((eventually_arr_shift_mul Φ m fun _ => e).mono fun n h => Matrix.ext fun i j => (h i j).symm)
  copies r a z p := le_least (exists_within hv hε) fun x h => (h.copies ⟨r, p⟩).unmarginalisedWeight_le_exp

theorem card_mul_raw_zero_le_sum {P : Type} [Fintype P] {V : P → AbsoluteValue K ℝ} (h : Φ.Covers V) (hε : 0 < ε) :
    card P * raw Φ T q (zero K) 1 m ≤ ∑ p, raw Φ T q (V p) ε m := by
  have := h.nonempty
  obtain ⟨O, hO, hΦ⟩ := h.integral
  obtain ⟨E, hE⟩ := exists_arr_support_subset Φ m
  refine le_of_forall_pos_le_add fun η hη => ?_
  have (p : P) : ∃ x, Within Φ T q (V p) ε m x ∧ exp x < raw Φ T q (V p) ε m + η / card P := by
    by_contra! hn
    exact (le_least (exists_within (h.bounded p) hε) hn).not_gt (lt_add_of_pos_right _ (by positivity))
  choose x h1 h2 using this
  have key : raw Φ T q (zero K) 1 m ≤ exp (∑ p, (card P : ℝ)⁻¹ • x p) := by
    refine Within.unmarginalisedWeight_le_exp (LinearExpansionBound.product hO h1 (fun n => by simp [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]) ?_ hE rfl rfl)
    filter_upwards [eventually_all.2 fun a => eventually_all.2 fun c => (m a c).coeff.support.eventually_all.2 fun g _ =>
      eventually_all.2 fun r => eventually_all.2 fun s => (matrices ι Φ).ev (hΦ ((m a c).coeff g r s))] with n h a c e
    simp only [arr_apply_eq_op, op, Coeffs.rep, Matrix.of_apply, Coeffs.coeff_entry]
    exact sum_mem fun g hg => by split_ifs; exacts [h _ _ g hg _ _ _ _, zero_mem _]
  have := key.trans (convexOn_exp.map_sum_le (by simp) (by simp) (by simp))
  rw [← Finset.smul_sum, smul_eq_mul, le_inv_mul_iff₀ (by positivity)] at this
  refine this.trans ((Finset.sum_le_sum fun p _ => (h2 p).le).trans ?_)
  simp [Finset.sum_add_distrib, mul_div_cancel₀]

theorem raw_compare_shift_rows (hε : 0 < ε) (b : α → ℝ) (h : ∀ i k, m i k ∈ sizeLe ι Φ v (b i)) :
    raw Φ T q v ε m ≤ raw Φ T q (zero K) 1 (.of fun i k => shift _ _ (-(ε * b i)) * m i k) := by
  refine least_mono (exists_within Φ.bounded_zero one_pos) fun x hx δ hδ => ?_
  let m' : Matrix α β (Entry A ι) := .of fun i k => shift _ _ (-(ε * b i)) * m i k
  obtain ⟨E, hE⟩ := exists_arr_support_subset Φ m'
  have t (i k) : ∀ g, (matrices ι Φ).Tiny v ε (ε * b i) ((m i k).coeff g) := by
    refine AddSubgroup.closure_induction ?_ (fun _ => .zero) (fun _ _ _ _ h h' g => (h g).add (h' g)) (fun _ _ h g => (h g).neg) (h i k)
    rintro _ ⟨a, e, h, rfl⟩ g
    by_cases e : g = (1, .ofAdd e) <;> simp [term, e, (small_matrix h).tiny hε, Coeffs.Tiny.zero]
  have h1 := LinearExpansionBound.product (P := Unit) (O := ⊤) (Q' := (matrices ι Φ).base ε) (V := fun _ => zero K) (x := fun n => log (card (Index ι Φ n)) + x)
    (fun a _ h => by simp [GaussianFoundations.Cost.zero_apply h]) (fun _ => hx) (by simp) (.of_forall fun _ _ _ _ => trivial) hE rfl rfl
  refine (h1.compare (v := v) (M₁ := fun n => .of fun a c => single (ε * b a.1.1) 1 * arr Φ m' n a c) hδ (ε * b ·) (fun _ => Prod.fst) (fun _ _ _ => rfl) hE fun δ hδ =>
    ((matrices ι Φ).eventually_hasCoefficientBound_entry (m := m') (θ := 0) (y := (ε * b ·)) (fun i k g => by simpa [m', shift, term] using t i k _) hδ).mono fun _ h _ _ => h _ _ _ _ _).weaken
    (fun _ => (add_assoc ..).le) ((eventually_arr_shift_mul Φ m fun i => -(ε * b i)).mono fun n h => Matrix.ext fun _ _ => ?_)
  rw [Matrix.of_apply, h]; simp [← mul_assoc, ← AddMonoidAlgebra.one_def]

end Maass.HardSubspace₂.MatrixWeightRulesCost
