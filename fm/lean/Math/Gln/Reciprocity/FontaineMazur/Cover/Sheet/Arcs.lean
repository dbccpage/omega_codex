import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Window
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.BaseDivisors
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts
import Gln.Reciprocity.FontaineMazur.WeilPairing.QuadraticForm

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

theorem exists_mul_contact_le (P : PrimeDepths Λ) (E : Bundle Λ) {D D' : ℝ → ℝ} (hD : Weil.Regular D) (hD' : Weil.Regular D')
    (h0 : 0 ≤ D) (h0' : 0 ≤ D') (apart : ∀ v, D v = 0 ∨ D' v = 0) : ∃ C, ∀ d (S : (Pt OneSheet → ℝ) → E.Sub),
    IsWeakCurve P.line d S → Weil.deg (D + D') ≤ d → ∀ u δ, 0 ≤ δ →
      d * contact δ (S (base (translate u D))) (S (base (translate u D'))) ≤ C * exp u := by
  refine ⟨Weil.Q D + Weil.Q D' + Weil.deg D * Weil.wt D' + Weil.deg D' * Weil.wt D, fun d S hS le u δ hδ => ?_⟩
  have := hS.isNeutral
  have pos := hS.pos
  rw [Weil.deg_add hD hD'] at le
  have a := hS.degGE_base (hD.translate u) (fun v => h0 (v - u)) (by rw [Weil.deg_translate]; linarith [Weil.deg_nonneg h0'])
  have b := hS.degGE_base (hD'.translate u) (fun v => h0' (v - u)) (by rw [Weil.deg_translate]; linarith [Weil.deg_nonneg h0])
  have reg := (hD.add hD').translate u
  have nonneg : 0 ≤ translate u (D + D') := fun v => add_nonneg (h0 (v - u)) (h0' (v - u))
  have c := hS.slopesLE_bot_base reg nonneg
  have c := c.bound c.finDeg_right bot_le le_rfl
  have v := hS.val_base reg.integrable nonneg
  have e : S (base (translate u (D + D'))) = S (base (translate u D)) ⊓ S (base (translate u D')) :=
    hS.map_add (isDivisor_base (fun v => h0 (v - u)) (hD.translate u).integrable)
      (isDivisor_base (fun v => h0' (v - u)) (hD'.translate u).integrable) fun _ => apart _
  have l := liouville a.1 b.1 hδ
  have n := Bundle.IsNeutral.deg_nonpos (a.1.sup b.1)
  rw [Weil.deg_translate, Weil.deg_add hD hD', max_eq_left (by linarith)] at v
  rw [Weil.wt_translate, Weil.wt_add hD hD', Bundle.Sub.deg_bot, Bundle.val_bot] at c
  rw [← e] at l
  have a := a.2
  have b := b.2
  simp only [← neg_div, div_le_iff₀ pos, BaseCurve.exactHeight, Weil.deg_translate, Weil.wt_translate, Weil.Q_translate] at a b
  linear_combination d * l + d * n + d * c + a + b - exp u * (Weil.wt D + Weil.wt D') * v

namespace Window

variable (w : Window) {n m : ℕ} {I J : Finset ℕ} {f f' : ℕ → ℝ} {v : ℝ}

def stairs (n : ℕ) (I : Finset ℕ) (f : ℕ → ℝ) : ℝ → ℝ := ∑ m ∈ I, f m • w.block n m

def notchedDivisor (n : ℕ) (I : Finset ℕ) (f : ℕ → ℝ) : ℝ → ℝ := w.cap - w.stairs n I fun m => w.order - f m

theorem stairs_of_block (h : w.block n m v ≠ 0) : w.stairs n I f v = if m ∈ I then f m else 0 := by
  simpa [stairs] using w.sum_mul_block f I h

theorem exists_of_stairs (h : w.stairs n I f v ≠ 0) : ∃ m ∈ I, w.block n m v ≠ 0 := by
  contrapose! h
  simp +contextual [stairs, h]

theorem regular_stairs (n I f) : Weil.Regular (w.stairs n I f) := .sum _ fun m _ => (w.regular_block n m).smul _

theorem isDivisor_stairs (n I) (h : ∀ m, 0 ≤ f m) : BaseCurve.IsDivisor (w.stairs n I f) :=
  ⟨Finset.sum_nonneg fun m _ => smul_nonneg (h m) (w.block_nonneg n m), (w.regular_stairs ..).integrable⟩

@[simp] theorem notchedDivisor_empty : w.notchedDivisor n ∅ f = w.cap := by simp [notchedDivisor, stairs]

@[simp] theorem notchedDivisor_singleton : w.notchedDivisor n {m} f = w.notch n m (f m) := by simp [notchedDivisor, stairs, notch]

theorem notchedDivisor_add : w.notchedDivisor n I (fun m => f m + f' m) = w.notchedDivisor n I f + w.stairs n I f' := by
  simp only [notchedDivisor, stairs, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]; abel

theorem notchedDivisor_cases (hn : 0 < n) (v : ℝ) :
    (∃ m < n, w.block n m v ≠ 0 ∧ ∀ I f, w.notchedDivisor n I f v = if m ∈ I then f m else w.order) ∨
      ∀ I ⊆ Finset.range n, ∀ f, w.notchedDivisor n I f v = 0 := by
  by_cases h : w.cap v = 0
  · refine .inr fun I sub f => ?_
    rw [notchedDivisor, Pi.sub_apply, h, zero_sub, neg_eq_zero]
    by_contra ne
    obtain ⟨m, hm, ne⟩ := w.exists_of_stairs ne
    exact w.order_pos.ne (h.symm.trans (w.cap_of_block_ne_zero (Finset.mem_range.1 (sub hm)) ne))
  · obtain ⟨m, lt, ne⟩ := w.exists_block hn h
    refine .inl ⟨m, lt, ne, fun I f => ?_⟩
    rw [notchedDivisor, Pi.sub_apply, w.stairs_of_block ne, w.cap_of_block_ne_zero lt ne]
    split_ifs <;> ring

theorem isDivisor_notchedDivisor (hn : 0 < n) (sub : I ⊆ Finset.range n) (h : ∀ m, 0 ≤ f m) :
    BaseCurve.IsDivisor (w.notchedDivisor n I f) := by
  refine ⟨fun v => ?_, (w.regular_cap.sub (w.regular_stairs ..)).integrable⟩
  obtain ⟨m, -, -, e⟩ | e := w.notchedDivisor_cases hn v
  · rw [e]; split_ifs; exacts [h m, w.order_pos.le]
  · exact (e I sub f).ge

theorem notchedDivisor_le_cap (h : ∀ m, f m ≤ w.order) : w.notchedDivisor n I f ≤ w.cap :=
  sub_le_self _ (w.isDivisor_stairs n I fun m => sub_nonneg.2 (h m)).nonneg

theorem deg_notchedDivisor (n I f) :
    Weil.deg (w.notchedDivisor n I f) = w.order * w.width - ∑ m ∈ I, (w.order - f m) * (w.width / n) := by
  rw [notchedDivisor, Weil.deg_sub w.regular_cap (w.regular_stairs ..), stairs,
    Weil.deg_sum _ fun m _ => (w.regular_block n m).smul _]
  simp [Weil.deg_smul]

structure Fits (P : PrimeDepths Λ) (n : ℕ) (d : ℝ) (S : (Pt OneSheet → ℝ) → E.Sub) : Prop extends
    IsWeakCurve P.line d S where
  count_pos : 0 < n
  lt : w.order * w.width < d

theorem zero_mem_Icc : (0 : ℝ) ∈ Icc 0 w.order := ⟨le_rfl, w.order_pos.le⟩

variable {w} {d : ℝ} {S : (Pt OneSheet → ℝ) → E.Sub}

namespace Fits

variable (h : w.Fits P n d S) (hI : I ⊆ Finset.range n) (hJ : J ⊆ Finset.range n) (hf : ∀ m, f m ∈ Icc 0 w.order)
include h

theorem val_cap : d * val (S (base w.cap)) = d - w.order * w.width := by
  rw [h.val_base w.regular_cap.integrable w.cap_nonneg, w.deg_cap, max_eq_left (sub_nonneg.2 h.lt.le)]

include hI hf

theorem isDivisor : IsDivisor (base (w.notchedDivisor n I f) : Pt OneSheet → ℝ) :=
  (w.isDivisor_notchedDivisor h.count_pos hI fun m => (hf m).1).base

theorem cap_le : S (base w.cap) ≤ S (base (w.notchedDivisor n I f)) :=
  h.anti (h.isDivisor hI hf) w.isDivisor_cap.base (base_mono (w.notchedDivisor_le_cap fun m => (hf m).2))

theorem val_sub : d * (val (S (base (w.notchedDivisor n I f))) - val (S (base w.cap))) =
    ∑ m ∈ I, (w.order - f m) * (w.width / n) := by
  rw [mul_sub, h.val_cap, h.val_of_admissible (h.isDivisor hI hf) (.of_le_base
    (base_mono (w.notchedDivisor_le_cap fun m => (hf m).2)) w.regular_cap.integrable (w.deg_cap ▸ h.lt)), deg_base, deg_notchedDivisor]
  ring

include hJ

theorem le_zero (sub : I ⊆ J) : S (base (w.notchedDivisor n I f)) ≤ S (base (w.notchedDivisor n J fun _ => 0)) := by
  refine h.anti (h.isDivisor hJ fun _ => w.zero_mem_Icc) (h.isDivisor hI hf) (base_mono fun v => ?_)
  obtain ⟨m, -, -, e⟩ | e := w.notchedDivisor_cases h.count_pos v
  · have := hf m; rw [e, e]; grind
  · rw [e I hI, e J hJ]

theorem union : S (base (w.notchedDivisor n (I ∪ J) f)) = S (base (w.notchedDivisor n I f)) ⊔ S (base (w.notchedDivisor n J f)) := by
  have le (I) := base_mono (K := OneSheet) (w.notchedDivisor_le_cap (n := n) (I := I) fun m => (hf m).2)
  rw [← h.map_inf_of_admissible (h.isDivisor hI hf) (h.isDivisor hJ hf)
    (.of_le_base (sup_le (le I) (le J)) w.regular_cap.integrable (w.deg_cap ▸ h.lt)), ← base_inf]
  congr 2; ext v
  obtain ⟨m, -, -, e⟩ | e := w.notchedDivisor_cases h.count_pos v
  · have := hf m; simp only [Pi.inf_apply, e]; grind
  · simp [e I hI, e J hJ, e _ (Finset.union_subset hI hJ)]

theorem inf_eq (disj : Disjoint I J) : S (base (w.notchedDivisor n I f)) ⊓ S (base (w.notchedDivisor n J f)) = S (base w.cap) := by
  rw [← h.map_sup (h.isDivisor hI hf) (h.isDivisor hJ hf), ← base_sup, ← w.notchedDivisor_empty (n := n) (f := f)]
  congr 2; ext v
  obtain ⟨m, -, -, e⟩ | e := w.notchedDivisor_cases h.count_pos v
  · have := hf m; have : m ∈ I → m ∉ J := (Finset.disjoint_left.1 disj ·); simp only [Pi.sup_apply, e]; grind
  · rw [Pi.sup_apply, e I hI, e J hJ, e _ (Finset.empty_subset _), max_self]

theorem contact_le (disj : Disjoint I J) {δ : Λ} (hδ : 0 ≤ δ) :
    contact δ (S (base (w.notchedDivisor n I f))) (S (base (w.notchedDivisor n J f))) ≤
      contact δ (S (base (w.notchedDivisor n I fun _ => 0))) (S (base (w.notchedDivisor n (Finset.range n \ I) fun _ => 0))) := by
  have := contact_le_of_le hδ (h.le_zero hI hI hf subset_rfl)
    (h.le_zero hJ Finset.sdiff_subset hf (Finset.subset_sdiff.2 ⟨hJ, disj.symm⟩))
  rwa [h.inf_eq hI hJ hf disj, h.inf_eq hI Finset.sdiff_subset (fun _ => w.zero_mem_Icc) Finset.disjoint_sdiff, sub_self,
    mul_zero, add_zero] at this

end Fits

variable (w) in
theorem notchedDivisor_move (u : ℝ) (n I f) : (w.move u).notchedDivisor n I f = translate u (w.notchedDivisor n I f) := by
  ext v; simp [notchedDivisor, stairs, cap_move, block_move]

variable (w) in
theorem notchedDivisor_add_compl (hn : 0 < n) (hI : I ⊆ Finset.range n) (v : ℝ) :
    w.notchedDivisor n I (fun _ => 0) v + w.notchedDivisor n (Finset.range n \ I) (fun _ => 0) v = w.cap v ∧
      (w.notchedDivisor n I (fun _ => 0) v = 0 ∨ w.notchedDivisor n (Finset.range n \ I) (fun _ => 0) v = 0) := by
  rw [← w.notchedDivisor_empty (n := n) (f := 0)]
  obtain ⟨m, lt, -, e⟩ | e := w.notchedDivisor_cases hn v
  · simp only [e]; grind
  · simp [e I hI, e _ Finset.sdiff_subset, e _ (Finset.empty_subset _), -notchedDivisor_empty]

variable (w) in
theorem exists_contact_le (P : PrimeDepths Λ) (E : Bundle Λ) (lt : m < n) : ∃ C, ∀ u d (S : (Pt OneSheet → ℝ) → E.Sub),
    (w.move u).Fits P n d S → ∀ J ⊆ Finset.range n, m ∉ J → ∀ f : ℕ → ℝ, (∀ m, f m ∈ Icc 0 w.order) → ∀ δ, 0 ≤ δ →
      d * contact δ (S (base ((w.move u).notchedDivisor n {m} f))) (S (base ((w.move u).notchedDivisor n J f))) ≤ C * exp u := by
  have hn : 0 < n := by omega
  have sub : {m} ⊆ Finset.range n := by simpa
  have reg (I f) : Weil.Regular (w.notchedDivisor n I f) := w.regular_cap.sub (w.regular_stairs ..)
  obtain ⟨C, hC⟩ := exists_mul_contact_le P E (reg ..) (reg ..) (w.isDivisor_notchedDivisor hn sub fun _ => le_rfl).nonneg
    (w.isDivisor_notchedDivisor hn Finset.sdiff_subset fun _ => le_rfl).nonneg fun v => (w.notchedDivisor_add_compl hn sub v).2
  refine ⟨C, fun u d S h J hJ hm f hf δ hδ => le_trans ?_ (hC d S h.toIsWeakCurve ?_ u δ hδ)⟩
  · rw [← notchedDivisor_move, ← notchedDivisor_move]
    exact mul_le_mul_of_nonneg_left (h.contact_le sub hJ hf (by simpa) hδ) h.pos.le
  · exact ((congrArg Weil.deg (funext fun v => (w.notchedDivisor_add_compl hn sub v).1)).trans w.deg_cap).trans_le h.lt.le

def arc (n q a : ℕ) : Finset ℕ := {m ∈ Finset.range n | m % q = a}

theorem arc_subset (n q a : ℕ) : arc n q a ⊆ Finset.range n := Finset.filter_subset ..

variable {p q m' : ℕ} {j : ℤ} (period : log p = q * (w.width / n))
include period

theorem point_shift (e : (m' : ℤ) = m + j * q) : w.point n m' = w.point n m + j * log p := by
  have : (m' : ℝ) = m + j * q := mod_cast e
  simp only [point, period, this]; ring

theorem shift_of_blocks (h : w.block n m v ≠ 0) (h' : w.block n m' (v + j * log p) ≠ 0) : (m' : ℤ) = m + j * q := by
  simp only [block_ne_zero, point, period, Nat.cast_add_one] at h h'
  have a : (m' : ℝ) < m + j * q + 1 := lt_of_mul_lt_mul_right (by linarith [h.2, h'.1]) (w.mesh_nonneg n)
  have b : (m + j * q : ℝ) < m' + 1 := lt_of_mul_lt_mul_right (by linarith [h.1, h'.2]) (w.mesh_nonneg n)
  have a : (m' : ℤ) < m + j * q + 1 := mod_cast a
  have b : (m + j * q : ℤ) < m' + 1 := mod_cast b
  omega

theorem Fits.relVal_le_sum_arcs (h : w.Fits P n d S) (hp : p.Prime) (hq : 0 < q) (t : Tensor E W T) {δ : Λ} {c : ℝ}
    (hδ : 0 ≤ δ) (le : δ ≤ c • P p) {Y : T.Lat} (hY : (t.left (S (base w.cap))).red δ ≤ Y) : relVal T.o Y ≤
      ∑ a ∈ Finset.range q, relVal ((t.left (S (base (w.notchedDivisor n (arc n q a) fun _ => 0)))).red δ) Y := by
  have zero (m : ℕ) := w.zero_mem_Icc
  have apart (a) : contact δ (S (base (w.notchedDivisor n (arc n q a) fun _ => 0)))
      (S (base (w.notchedDivisor n (Finset.range n \ arc n q a) fun _ => 0))) = 0 := by
    refine contact_eq_zero_of_le_smul (P.nonneg p) hδ le ?_
    have := h.unramified_base (L := 0) hp ⟨le_rfl, integrable_zero ..⟩
      (w.isDivisor_notchedDivisor h.count_pos (arc_subset n q a) fun _ => le_rfl)
      (w.isDivisor_notchedDivisor h.count_pos (Finset.sdiff_subset (t := arc n q a)) fun _ => le_rfl) one_pos fun v j => by
        obtain ⟨m, lt, ne, e⟩ | e := w.notchedDivisor_cases h.count_pos v
        swap; exact .inl (e _ (arc_subset n q a) _)
        obtain ⟨m', lt', ne', e'⟩ | e' := w.notchedDivisor_cases h.count_pos (v + j * log p)
        swap; exact .inr (e' _ Finset.sdiff_subset _)
        have : m' % q = m % q := by zify; simp [shift_of_blocks period ne ne']
        rw [e, e']
        by_cases ha : m % q = a <;> simp [arc, lt, lt', this, ha]
    simpa only [zero_add, one_smul] using this
  have key (b : ℕ) : relVal ((t.left (S (base (w.notchedDivisor n {m ∈ Finset.range n | m % q < b} fun _ => 0)))).red δ) Y ≤
      ∑ a ∈ Finset.range b, relVal ((t.left (S (base (w.notchedDivisor n (arc n q a) fun _ => 0)))).red δ) Y := by
    induction b with
    | zero => simpa using relVal_nonpos_iff.2 hY
    | succ b ih =>
      have e : {m ∈ Finset.range n | m % q < b + 1} = arc n q b ∪ {m ∈ Finset.range n | m % q < b} := by
        ext; simp [arc]; omega
      have c := (h.contact_le (arc_subset n q b) (Finset.filter_subset (· % q < b) _) zero
        (Finset.disjoint_filter.2 fun _ _ => by omega) hδ).trans (apart b).le
      rw [e, h.union (arc_subset n q b) (Finset.filter_subset _ _) zero, SupHomClass.map_sup, Finset.sum_range_succ]
      refine (relVal_red_sup_le hδ ..).trans ?_
      rw [t.contact_left]
      linarith [mul_nonpos_of_nonneg_of_nonpos W.dim_nonneg c]
  have e : (w.notchedDivisor n (Finset.range n) fun _ => 0) = 0 := by simp [notchedDivisor, stairs, w.cap_eq_sum h.count_pos]
  simpa [Nat.mod_lt _ hq, e, h.map_zero, Bundle.Sub.red_top hδ] using key q

omit period in
variable (w) in
def along (n q : ℕ) (g β : K) (D : Pt K → ℝ) (m : ℕ) : ℝ := D ⟨w.point n m, g ^ (m / q) * β⟩

theorem Fits.red_arc_le (h : w.Fits P n d S) (hp : p.Prime) (hq : 0 < q) (hj : j ≠ 0) {δ : ℝ} (hδ : 0 < δ) {g : K}
    {L D D' : Pt K → ℝ} (hL : 0 ≤ L) (hD : w.Holds D) (hD' : 0 ≤ D') (dom : Dominates (Pt.frob p g ^ j) δ D D') (a β) :
    (S (base (w.notchedDivisor n (arc n q a) (w.along n q g β (L + D))))).red (δ • P p) ≤
      (S (base (w.notchedDivisor n (arc n q a) (w.along n q g β (L + D'))))).red (δ • P p) := by
  have e (D) : w.along n q g β (L + D) = fun m => w.along n q g β L m + w.along n q g β D m := rfl
  rw [e, e, notchedDivisor_add, notchedDivisor_add]
  refine h.fermat_base hp (w.isDivisor_notchedDivisor h.count_pos (arc_subset n q a) fun _ => hL _)
    (w.isDivisor_stairs _ _ fun _ => hD.nonneg _) (w.isDivisor_stairs _ _ fun _ => hD' _) hj hδ fun v pos => ?_
  obtain ⟨m, mem, ne⟩ := w.exists_of_stairs pos.ne'
  rw [w.stairs_of_block ne, if_pos mem] at pos ⊢
  have le := dom _ pos
  have inside := hD.mem _ (lt_of_lt_of_le (add_pos pos (by positivity)) le).ne'
  rw [← w.point_self h.count_pos] at inside
  simp only [Pt.mul_u, Pt.zpow_u, Pt.frob_u, point, period] at inside
  have a₁ : (0 : ℝ) < m + j * q := lt_of_mul_lt_mul_right (by linarith [inside.1]) (w.mesh_nonneg n)
  have a₂ : (m + j * q : ℝ) < n := lt_of_mul_lt_mul_right (by linarith [inside.2]) (w.mesh_nonneg n)
  have a₁ : (0 : ℤ) < m + j * q := mod_cast a₁
  have a₂ : (m + j * q : ℤ) < n := mod_cast a₂
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, (m' : ℤ) = m + j * q := ⟨_, Int.toNat_of_nonneg a₁.le⟩
  have shift := point_shift period hm'
  rw [block_ne_zero, point_succ] at ne
  have ne' : w.block n m' (v + j * log p) ≠ 0 := by
    rw [block_ne_zero, point_succ, shift]; constructor <;> linarith [ne.1, ne.2]
  have mem' : m' ∈ arc n q a := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by
    rw [← (Finset.mem_filter.1 mem).2]; zify; simp [hm']⟩
  have power : ((m' / q : ℕ) : ℤ) = j + (m / q : ℕ) := by
    push_cast; rw [hm', Int.add_mul_ediv_right _ _ (by omega), add_comm]
  have pt : Pt.frob p g ^ j * ⟨w.point n m, g ^ (m / q) * β⟩ = ⟨w.point n m', g ^ (m' / q) * β⟩ := by
    ext
    · simp [shift, add_comm]
    · rw [← zpow_natCast g (m' / q), power, zpow_add, zpow_natCast]; simp [mul_assoc]
  rw [pt, Pt.frequency_mk, Pt.frequency_mk] at le
  rw [w.stairs_of_block ne', if_pos mem']
  refine le_trans ?_ le
  unfold along
  gcongr <;> linarith [ne.1]

end Window

end FontaineMazurTheory.Cover.Sheet
