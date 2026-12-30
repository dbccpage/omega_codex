import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.FractionAction

noncomputable section
namespace SteinbergForms.Filling.Stage
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {a p U : Bop K} {θ Θ ε δ η ρ : ℝ} {R S Z : Set Site} {α A : Type} [Fintype α] [Fintype A]
  {k : ℕ} {π J t q z : α → Bop K}

theorem len_add_depth (r : a.rank ≤ ρ) (θ) (p : 0 ≤ δ) : a.len (θ + δ) ≤ a.len θ + δ * ρ := by
  have := (a.len_sub_len_mem (le_add_of_nonneg_right (a := θ) p)).2
  rw [add_sub_cancel_left] at this
  linarith [mul_le_mul_of_nonneg_left ((a.count_le_rank (θ + δ)).trans r) p]

def total (π : α → Bop K) (θ : ℝ) (z : α → Bop K) : ℝ := ∑ j, (π j).rank * (z j).len θ

theorem Blocks.total_le (o : Blocks S π) (r : (∑ j, π j).rank ≤ ρ) {x y : ℝ} (h : ∀ j, x * (q j).len θ ≤ y * (z j).len θ + ε) (p : 0 ≤ ε) :
    x * total π θ q ≤ y * total π θ z + ρ * ε := by
  grw [← r, o.rank_sum]
  simp only [total, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by linarith [mul_le_mul_of_nonneg_left (h j) (π j).rank_nonneg]

structure OnCells (S : Set Site) (J q : α → Bop K) : Prop where
  off (j) : (q j).On Sᶜ
  deep (j) : Deep 0 (q j)
  mul (j) : J j * q j = q j

omit [Fintype α] in
theorem OnCells.mul_right (h : OnCells S J q) (o : a.On Sᶜ) (d : Deep 0 a) : OnCells S J (q · * a) :=
  ⟨fun j => (h.off j).mul o, fun j => (h.deep j).mul d, fun j => by rw [← mul_assoc, h.mul]⟩

omit [Fintype α] in
theorem OnCells.rank_le (h : OnCells S J q) (r : ∀ j, (J j).rank ≤ ρ) (j) : (q j).rank ≤ ρ := h.mul j ▸ (rank_mul_le_left ..).trans (r j)

structure OnList (S Z : Set Site) (ρ : ℝ) (π : α → Bop K) (p : Bop K) : Prop extends Blocks S π where
  rank : (∑ j, π j).rank ≤ ρ
  off : p.On Zᶜ
  int : Deep 0 p
  eq : (∑ j, π j) * p = p

variable {X : Type}

variable (K X) in
structure BlockJetReading where
  Idx : Type
  [fintype : Fintype Idx]
  pt : Idx → X
  block : Idx → Bop K
  jets : Bop K

attribute [instance] BlockJetReading.fintype

namespace BlockJetReading
variable (l : BlockJetReading K X)

protected abbrev total (θ : ℝ) (z : X → Bop K) : ℝ := total l.block θ fun j => z (l.pt j)

abbrev times (z : X → Bop K) : Bop K := (mix l.block fun j => z (l.pt j)) * l.jets

abbrev Valid (S Z : Set Site) (ρ : ℝ) : Prop := OnList S Z ρ l.block l.jets
abbrev Cells (S : Set Site) (J q : X → Bop K) : Prop := OnCells S (fun j => J (l.pt j)) fun j => q (l.pt j)

end BlockJetReading

section
variable (S Z : Set Site) (J : X → Bop K) (c : Bop K → Bop K) (μ ρ Θ δ ε θ : ℝ) (q : X → Bop K)

structure Above (l : BlockJetReading K X) (p : Bop K) : Prop where
  list : l.Valid S Z ρ
  cells : l.Cells S J q
  int : Deep 0 p
  le (y) : y.On Zᶜ → Deep 0 y → μ * (p * y).len θ ≤ l.total θ (q · * c y) + μ * (6 * ε * Θ * ρ)

structure Below (e : X → Bop K) (l m : BlockJetReading K X) : Prop where
  list : l.Valid S Z ρ
  cells : l.Cells S J e
  frame : m.Valid S Z ρ
  onFrame : m.Cells S J q
  pure : m.jets.On S
  fills : (∑ j, m.block j).rank - m.jets.count δ ≤ ε * ρ
  le (y) : y.On Zᶜ → Deep 0 y → (m.times q * c y).len θ ≤ (l.times e * y).len θ + μ * (4 * ε * Θ * ρ)

end

theorem Trivial.exists_sample {B : Type} [Finite B] {J t : X → Bop K} (τ : Trivial Z J t U δ (ε * U.rank)) {C : Copies k U 1} (oC : C.On Z)
    (one : k * U.rank = 1) (rJ : ∀ x, (J x).rank ≤ U.rank) (d : Disjoint S Z) (cS : S.Countable) (cZ : Z.Countable) (cR : R.Countable) {c : Bop K → Bop K}
    (hc : ∀ y, y.On Zᶜ → Deep 0 y → (c y).On Sᶜ ∧ Deep 0 (c y)) {θ : A → ℝ} {q e : A → X → Bop K} {l m : A → BlockJetReading K X}
    {θ' : B → ℝ} {q' : B → X → Bop K} {l' : B → BlockJetReading K X} {p : B → Bop K} (h : ∀ a, Below S Z J c U.rank ρ Θ δ ε (θ a) (q a) (e a) (l a) (m a))
    (h' : ∀ b, Above S Z J c U.rank ρ Θ ε (θ' b) (q' b) (l' b) (p b)) (hθ : ∀ a, 0 < θ a ∧ θ a + δ ≤ Θ) (hθ' : ∀ b, 0 < θ' b ∧ θ' b + δ ≤ Θ)
    {N : ℕ} (big : Fintype.card A * (1 + ε) < N * η) (lN : N ≤ k) (pe : 0 < ε) (pρ : 0 < ρ) (pΘ : 0 < Θ) (small : δ ≤ ε * Θ) :
    ∃ (v : Bop K) (s : Fin N → Bop K), (v.On Sᶜ ∧ Deep 0 v ∧ v * U = v) ∧ (∀ i, (s i).On ((R ∪ S) \ Z)ᶜ ∧ Deep 0 (s i) ∧ s i * U = s i) ∧
      (∀ b, (p b).len (θ' b) ≤ (l' b).total (θ' b) (fun x => τ.form C x (q' b x * v)) + (η + 8 * ε) * Θ * ρ) ∧
      ∀ a, (m a).total (θ a) (fun x => τ.form C x (q a x * v)) ≤
        len (Finset.univ.sup fun i => ((l a).times fun x => τ.form C x (e a x * s i)).lattice) (ball (θ a)) + 9 * ε * Θ * ρ := by
  have pμ : 0 < U.rank := U.rank_nonneg.lt_of_ne' fun z => by simp [z] at one
  have pN : (0 : ℝ) < N := N.cast_nonneg.lt_of_ne' (left_ne_zero_of_mul (big.trans_le' (c := 0) (by positivity)).ne')
  have pδ := τ.nonneg
  have up {x y z : ℝ} (l : x ≤ y + U.rank * z) : k * x ≤ k * y + z := by grw [l, mul_add, ← mul_assoc, one, one_mul]
  choose T sT cT oT using fun a => (h a).list.off.exists_countable
  have dΦ (a) := ((h a).list.deep (h a).cells.deep).mul (θ := 0) (h a).list.int
  obtain ⟨G, y, D, oD, oy, dy, ly, hall⟩ := exists_trim (k := N) (θ := θ) cZ ((cR.union cS).union (Set.countable_iUnion cT)) τ.on_unit τ.proj dΦ
    (by grw [lN, one]) (fun a => (hθ a).1) (show 0 < U.rank * (ε * ρ) by positivity)
  obtain ⟨oc, dc⟩ := hc y oy dy
  have hq (b) := (h' b).cells.mul_right oc dc
  obtain ⟨v, ov, dv, vu, gen⟩ := exists_section (q := fun x : Σ b, (l' b).Idx => q' x.1 ((l' x.1).pt x.2) * c y) (θ := (θ' ·.1)) cS (fun x => (hq x.1).off _)
    (τ.on_unit.mono d.subset_compl_left) τ.proj (fun x => (hq x.1).deep _) (fun x => (hq x.1).rank_le (fun _ => rJ _) _) (fun x => (hθ' x.1).1) (mul_pos pμ pe)
  refine ⟨c y * v, D.v, ⟨oc.mul ov, dc.mul dv, by rw [mul_assoc, vu]⟩, fun i => ⟨(oD i).1.mono (Set.compl_subset_compl.2
    (Set.sdiff_subset_sdiff_left Set.subset_union_left)), D.deep_v i, D.v_mul i⟩, fun b => ?_, fun a => ?_⟩ <;> simp only [← mul_assoc _ (c y)]
  · have H := h' b; obtain ⟨pθ, le⟩ := hθ' b
    have hv := (hq b).mul_right ov dv
    have A : y.colen (θ' b) ≤ η * Θ * ρ := by
      have := (ly (θ' b)).trans (Finset.sum_le_sum (g := fun _ => (1 + ε) * (U.rank * Θ * ρ)) fun a _ => by
        obtain ⟨p, l⟩ := hθ a
        grw [(dΦ a).len_le p.le, sub_zero, count_le_rank, rank_mul_le_left, (h a).list.rank_le (h a).cells.off ((h a).cells.rank_le fun _ => rJ _),
          (h a).list.rank, show θ a ≤ Θ by linarith]
        linarith)
      grw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc _ (1 + ε), big] at this
      exact le_of_mul_le_mul_left (this.le.trans_eq (by ring)) (by positivity)
    have E := H.list.total_le (q := fun j => q' b ((l' b).pt j) * c y) (z := fun j => τ.form C ((l' b).pt j) (q' b ((l' b).pt j) * c y * v)) (θ := θ' b) (x := k)
      (y := 1) (ε := 2 * ε * Θ) H.list.rank (fun j => by
        have x := τ.le_len_form C (hv.mul j) (by rw [mul_assoc, vu]) (hv.deep j) pθ.le
        have z := up (z := Θ * ε) ((gen ⟨b, j⟩).trans (add_le_add_right (by grw [show θ' b ≤ Θ by linarith]; linarith) _))
        have := up (x := (θ' b + δ) * (ε * U.rank)) (y := 0) (z := Θ * ε) (by grw [le]; linarith)
        linarith) (by positivity)
    have B := up (H.le y oy dy)
    rw [← mul_assoc, one] at B
    linarith [H.int.len_le_mul (θ' b) y]
  have H := h a; obtain ⟨pθ, le⟩ := hθ a
  have hv := (H.onFrame.mul_right oc dc).mul_right ov dv
  have op : (l a).jets.On (Z ∪ ((R ∪ S ∪ ⋃ a, T a) \ Z)ᶜ)ᶜ := (oT a).mono fun s m => by simp [sT a m |> Set.notMem_of_mem_compl, show ∃ i, s ∈ T i from ⟨a, m⟩]
  have A := (τ.comap (l a).pt).len_le_span (M := Finset.univ.sup fun i => ((l a).times fun x => τ.form C x (e a x * D.v i)).lattice) H.list.toBlocks d oC oD op
    (Set.disjoint_compl_right_iff_subset.2 fun s m => ⟨.inl (.inr m), d.notMem_of_mem_left m⟩) H.list.int H.cells.off H.cells.deep H.cells.mul
    (by simp [lattice_within]) (fun i => Finset.le_sup_of_le (Finset.mem_univ i) le_rfl) pθ.le
  have B := H.frame.le_len hv.off hv.deep (U := U) (fun j => by rw [mul_assoc, vu]) cZ d τ.on_unit H.frame.off H.frame.eq pθ.le δ
  grw [len_add_depth ((rank_mul_le_left ..).trans (H.frame.rank_le hv.off (hv.rank_le fun _ => rJ _))) _ pδ, ← mix_mul _ _ v, ← mix_mul, mul_assoc _ (c y),
    mul_assoc _ (c y * v), ← (H.pure.commute (oc.mul ov) disjoint_compl_right).eq, ← mul_assoc, ← mul_assoc _ (c y),
    dv.len_mul_right (θ := θ a) (t := θ a), H.le y oy dy, hall a, H.fills, H.frame.rank, small] at B
  replace B := up (x := (m a).total (θ a) (q a · * c y * v)) (y := ((l a).times (e a) * G).len (θ a)) (z := 7 * ε * Θ * ρ)
    (B.trans (by linarith [mul_le_mul_of_nonneg_right (show θ a ≤ Θ by linarith) (show 0 ≤ U.rank * (ε * ρ) by positivity)]))
  have E := H.frame.total_le (q := fun j => τ.form C ((m a).pt j) (q a ((m a).pt j) * c y * v)) (z := fun j => q a ((m a).pt j) * c y * v) (θ := θ a) (x := 1)
    (y := k) (ε := ε * Θ) H.frame.rank (fun j => by
      grw [one_mul, τ.len_form_le]
      exact up (by grw [len_add_depth (hv.rank_le (fun _ => rJ _) j) _ pδ, small]; linarith)) (by positivity)
  have := up (x := (θ a + δ) * ((∑ j, (l a).block j).rank * (ε * U.rank))) (y := 0) (z := ε * Θ * ρ) (by grw [H.list.rank, le]; linarith)
  linarith

namespace Trivial
variable {J t q : X → Bop K} {l : BlockJetReading K X} (τ : Trivial Z J t U δ (ε * U.rank)) (rJ : ∀ x, (J x).rank ≤ U.rank) (d : Disjoint S Z) (v : l.Valid S Z ρ)
  (pθ : 0 ≤ θ) (le : θ + 2 * δ ≤ Θ) (pe : 0 ≤ ε) (small : δ ≤ ε * Θ)
include τ rJ d v pθ le pe small

theorem le_len_times {y : Bop K} (o : y.On Zᶜ) (i : Deep 0 y) : U.rank * (l.jets * y).len θ ≤ (l.times t * y).len θ + U.rank * (2 * ε * Θ * ρ) := by
  have pδ := τ.nonneg; have := U.rank_nonneg; have := (rank_nonneg _).trans v.rank; have : 0 ≤ Θ := by linarith
  have B := (τ.comap l.pt).le_len v.toBlocks d (v.off.mul o) (v.int.mul i) (by rw [← mul_assoc, v.eq]) pθ
  grw [len_add_depth ((rank_mul_le_left ..).trans (v.rank_le (fun j => (τ.on_frame _).mono d.subset_compl_left) fun j =>
    (τ.mul_frame _ ▸ rank_mul_le_left (J (l.pt j)) (t (l.pt j))).trans (rJ _))) _ pδ, v.rank, show θ + δ ≤ Θ by linarith, small, ← mul_assoc] at B
  linarith

theorem len_le_times {a b : Bop K} (c : Z.Countable) (f : Fills Z l.block δ (ε * ρ) p) (k : l.Cells S J q) (x : Deep 0 a) (z : Deep 0 b)
    (h : ∀ u w, Deep 0 u → Deep 0 w → l.times q * u = (mix l.block fun j => t (l.pt j)) * p * w → Deep Θ (a * u - b * w)) {y : Bop K} (i : Deep 0 y) :
    (a * y).len θ ≤ (l.times q * y).len θ + U.rank * (4 * ε * Θ * ρ) := by
  have pδ := τ.nonneg; have := U.rank_nonneg; have := (rank_nonneg _).trans v.rank; have : 0 ≤ Θ := by linarith
  have B := (τ.comap l.pt).len_le (q := l.jets * y) v.toBlocks d c f k.off k.mul (x.mul i) z ((v.deep k.deep).mul (v.int.mul i le_rfl)) pθ
    fun u w s t e => (h (y * u) w (i.mul s) t (by simpa only [BlockJetReading.times, mul_assoc] using e)).mono.of_eq (by rw [mul_assoc])
  grw [len_add_depth ((rank_mul_le_left ..).trans (v.rank_le k.off (k.rank_le fun _ => rJ _))) _ (by positivity), v.rank, le, small, ← mul_assoc] at B
  linarith

end Trivial

end SteinbergForms.Filling.Stage
