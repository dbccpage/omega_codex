import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.PoincareSeries

noncomputable section

namespace SteinbergRankThree.Bundles

open Half Lam Set Filter MeasureTheory
open scoped NNReal

variable [Datum] {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  [IsLamination P Γ H] {δ ε : H → P → ℝ} {A : Set (H × P)} {p : Polarisation P Γ} {μ ν : Line P Γ H}

section
variable [LeafAction P Γ] {W : Set H} (C : Colouring p W)

theorem _root_.SteinbergRankThree.Lam.Colouring.isUnitFn (c γ) : IsUnitFn (C.net.θ c γ) :=
  ((p.line H).unit γ).mul ((C.peak c).choose_spec.isUnitFn.comp (LeafAction.isFn _))

theorem _root_.SteinbergRankThree.Lam.Colouring.lt_of_lt {c γ z} (h : Real.logb ℓ (p.ω z) - 1 < lg (C.net.θ c γ z)) : (ℓ : ℝ≥0)⁻¹ * p.ω z < ‖C.net.θ c γ z‖₊ := by
  simpa only [rpow_logNorm ((C.isUnitFn c γ).3 z), NNReal.rpow_sub_one ell_pos.ne', rpow_logb (p.pos z), div_eq_inv_mul] using ell_rpow_strictMono h

def _root_.SteinbergRankThree.Lam.Colouring.sectionSystem : BasePointFreeSections P Γ H := by
  refine ⟨p.line H, C.m, fun c => ⟨p.line H, Γ, C.net.Z c, C.net.θ c, C.net.measurable c, C.isUnitFn c, fun _ z => ?_,
    fun γ => (C.net.permutes γ).imp fun _ h => h c, fun R T D d => ?_, fun a b x y => C.net.apart a b (C.lt_of_lt x) (C.lt_of_lt y)⟩, fun _ => rfl, fun x => ?_⟩
  · exact (logb_le_iff (nnnorm_pos.2 ((C.isUnitFn c _).3 z)) (p.pos z)).2 (C.net.le c _ z)
  · obtain ⟨S, l⟩ := p.ample.isTrop.exists_le R
    refine Finite.subset (C.net.small c R d (NNReal.rpow_pos (p := T - S - 1) ell_pos)) fun γ ⟨n, z, m, k⟩ h => ?_
    replace h : _ ≤ _ * p.ω z := h n z m
    rw [← rpow_logNorm ((C.isUnitFn c γ).3 z), ← rpow_logb (p.pos z), ← NNReal.rpow_add ell_pos.ne'] at h
    linarith [ell_rpow_strictMono.le_iff_le.1 h, le_of_abs_le (l z m)]
  · exact (C.net.cover x.1 x.2).imp fun _ => .imp fun _ => .imp_right (congrArg fun r : ℝ≥0 => Real.logb ℓ r)

theorem nef_line (p : Polarisation P Γ) : (p.line H).Nef := ⟨(nonempty_colouring H p).some.2.sectionSystem, rfl⟩

end

variable (H p) in
def powers : AddSubmonoid (Line P Γ H) where
  carrier := {ν | ν.Nef ∧ ∃ k : ℕ, ∀ γ z, ν.factor γ z = p.factor γ z ^ k}
  zero_mem' := ⟨.zero, 0, by simp⟩
  add_mem' := fun ⟨a, k, e⟩ ⟨b, l, f⟩ => ⟨a.add b, k + l, by simp [e, f, pow_add]⟩

theorem line_mem_powers [LeafAction P Γ] (p : Polarisation P Γ) : p.line H ∈ powers H p := ⟨nef_line p, 1, by simp⟩

omit [IsLamination P Γ H] in
theorem tame_of_mem_powers : ν ∈ powers H p → ν.Tame p := fun ⟨n, k, e⟩ => ⟨⟨0, k, .zero, by simpa⟩, ν, 0, n, by simp⟩

variable (p) in
private def Good (δ : H → P → ℝ) : Prop := IsVertical Γ δ ∧ ∃ ν ∈ powers H p, (ν + vert Γ δ).Nef

section
omit [IsLamination P Γ H]

private theorem Good.zero : Good p fun (_ : H) (_ : P) => 0 := ⟨.zero, 0, zero_mem _, by simpa using .zero⟩

private theorem Good.of_eq [LeafAction P Γ] {n : ℕ} (a : μ.Nef) (b : ν.Nef) (e : μ.factor = (n • p.line H).factor) (f : ν.factor = (n • p.line H).factor) :
    Good p (μ - ν).log := ⟨Line.isVertical (by simp [e, f]), ν, ⟨b, n, by simp [f]⟩, by rw [Line.vert_log (by simp [e, f])]; simpa⟩

private theorem Good.sub : Good p δ → Good p ε → Good p fun g z => δ g z - ε g z := fun ⟨a, μ, h, k⟩ ⟨b, ν, l, m⟩ =>
  ⟨a.sub b, μ + _, add_mem h ⟨m, by simpa using l.2⟩, by convert k.add l.1 using 1; rw [vert_sub a b]; abel⟩

private theorem Good.sup : Good p δ → Good p ε → Good p fun g z => δ g z ⊔ ε g z := fun ⟨a, _, h, k⟩ ⟨b, _, l, m⟩ =>
  ⟨a.sup b, _, add_mem h l, .sup a b (by rw [add_right_comm]; exact k.add l.1) (by rw [add_assoc]; exact h.1.add m)⟩

private theorem Good.inf (a : Good p δ) (b : Good p ε) : Good p fun g z => δ g z ⊓ ε g z := by
  simpa [neg_sup] using Good.zero.sub ((Good.zero.sub a).sup (Good.zero.sub b))

end

private theorem good_of_nonneg (h : IsVertical Γ δ) (p : Polarisation P Γ) (pos : ∀ g z, 0 ≤ δ g z) : Good p δ := by
  lamination_instances P Γ H
  obtain ⟨C, R, c, cover⟩ := exists_bounded P Γ H
  obtain ⟨θ, d, s⟩ := exists_isDominantUnit p R
  obtain ⟨R', r⟩ := s.bounded (-1)
  obtain ⟨θ', d', s'⟩ := exists_isDominantUnit p R'
  obtain ⟨R'', r'⟩ := s'.bounded (-1)
  obtain ⟨N, le⟩ := h.exists_le
  obtain ⟨n, Z, -, rfl, k⟩ := exists_fine_partition ((fine_alone P Γ H R').and ((fine_alone P Γ H R'').and (h.step R').fine)) c subset_rfl c.measurableSet
  have o := nef_line (H := H) p
  have this j : ∃ φ, Good p φ ∧ φ ≤ δ ∧ ∀ g ∈ Z j, ∀ z ∈ region P R, δ g z ≤ φ g z := by
    obtain ⟨m, ⟨x, i⟩, a, a', same⟩ := k j
    have ext {ψ} (t : TropPoly ψ) : ∃ φ, Good p φ ∧ ∀ g ∈ Z j, ∀ z ∈ region P R', φ g z = ψ z := by
      induction t with
      | unit t =>
        obtain ⟨u, t, rfl⟩ := t
        have {u} := s'.exists_sect (u := u) r' c (subset_iUnion Z j) m a' o .zero
        obtain ⟨_, ⟨_, n, e, h, -⟩, _, n', e', h', -⟩ := ((this t).and (this .one)).exists
        rw [zero_add] at e e'
        exact ⟨_, .of_eq n n' e e', by simp +contextual [h, h']⟩
      | sub _ _ a b => obtain ⟨_, a, e⟩ := a; obtain ⟨_, b, f⟩ := b; exact ⟨_, a.sub b, by simp +contextual [e, f]⟩
      | sup _ _ a b => obtain ⟨_, a, e⟩ := a; obtain ⟨_, b, f⟩ := b; exact ⟨_, a.sup b, by simp +contextual [e, f]⟩
    obtain ⟨ψ, t, e⟩ := h.trop x R'
    obtain ⟨φ, t, f⟩ := ext t
    replace f g a z b : φ g z = δ g z := (f g a z b).trans ((e b).symm.trans (congrFun (same x i g a) ⟨z, b⟩))
    obtain ⟨M, ⟨b, n, e, big, out⟩, l⟩ := ((s.exists_sect r c (subset_iUnion Z j) m a o .zero .one).and (eventually_ge_atTop N)).exists
    rw [zero_add] at e out
    refine ⟨_, t.inf (.of_eq n (o.nsmul M) e rfl), fun g z => ?_, fun g a z b => le_inf (f g a z (r z (by linarith [s.one_le z b]))).ge ?_⟩
    · obtain e | ⟨γ, a, b⟩ := out g z
      · exact inf_le_of_right_le (by simp [e, pos])
      · exact inf_le_of_left_le (by rw [← t.1.smul γ, f _ a _ b, h.smul])
    · grw [le_of_abs_le (le g z), l]
      simpa [(big g a z b).2, s.lg_eq, mul_add] using le_mul_of_one_le_right M.cast_nonneg (s.one_le z b)
  choose φ t l e using this
  convert Finset.sup'_induction Finset.univ_nonempty (Option.elim · 0 φ) (p := Good p) (fun _ a _ => a.sup) fun j _ => j.rec .zero t
  refine le_antisymm (fun g z => ?_) (Finset.sup'_le _ _ fun j _ => j.rec pos l)
  obtain ⟨γ, a, b⟩ := cover g z
  obtain ⟨j, a⟩ := mem_iUnion.1 a
  grw [← h.smul γ, e j _ a _ b, (t j).1.smul]
  exact Finset.le_sup' (Option.elim · 0 φ) (Finset.mem_univ (some j)) g z

theorem Line.Tame.exists_nef (t : μ.Tame p) : ∃ ν ∈ powers H p, (ν + μ).Nef := by
  lamination_instances P Γ H
  obtain ⟨κ, k, n, e⟩ := t.2
  replace e γ z : (μ + k • p.line H - κ).factor γ z = 1 := by simp [← e]
  have h := isVertical e
  obtain ⟨-, ν, m, o⟩ := (good_of_nonneg (h.sup .zero) p fun _ _ => le_sup_right).sub (good_of_nonneg (h.neg.sup .zero) p fun _ _ => le_sup_right)
  simp only [max_zero_sub_max_neg_zero_eq_self, vert_log e] at o
  exact ⟨_, add_mem m (nsmul_mem (line_mem_powers p) k), by convert o.add n using 1; abel⟩

theorem exists_nef_add {ι : Type*} [Finite ι] {μ : ι → Line P Γ H} (h : ∀ c, (μ c).Tame p) : ∃ ν ∈ powers H p, ∀ c, (ν + μ c).Nef := by
  classical
  have := Fintype.ofFinite ι
  choose ν a b using fun c => (h c).exists_nef
  refine ⟨∑ c, ν c, sum_mem fun c _ => a c, fun c => ?_⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ c), add_assoc]; exact .add (.sum fun c _ => (a c).1) (b c)

namespace Map

variable {P' Γ' H' : Type} [Leaf P'] [Group Γ'] [MulAction Γ' P'] [TopologicalSpace H'] [MeasureSpace H'] [MulAction Γ' H'] [LeafAction P Γ]
  (f : Map P' Γ' H' P Γ H) {p' : Polarisation P' Γ'} (h : (f.line (p.line H)).Tame p')
include h
omit [IsLamination P Γ H]

theorem tame (t : μ.Tame p) : (f.line μ).Tame p' :=
  have k {μ : Line P Γ H} : μ.Under p → (f.line μ).Under p' := fun ⟨_, k, a, e⟩ =>
    let ⟨_, l, b, e'⟩ := (h.nsmul k).1; ⟨_, l, (f.nef a).add b, by simp [← e', ← e, mul_assoc]⟩
  ⟨k t.1, k t.2⟩

theorem trivialOn : μ.TrivialOn p A → (f.line μ).TrivialOn p' (f.pt ⁻¹' A) := fun ⟨s, t, a, b, e, u, v⟩ =>
  ⟨f.sect s, f.sect t, f.tame h a, f.tame h b, by simp [e], preimage_mono u, preimage_mono v⟩

end Map

variable (H) in
theorem fine_trivialOn (p : Polarisation P Γ) (R) : ∀ᶠ Z in fine H, ∀ μ : Line P Γ H, μ.Tame p → ∀ l ∈ unitLogs P,
    μ.TrivialOn p {x | x.1 ∈ Z ∧ x.2 ∈ region P R ∧ μ.log x.1 x.2 = l x.2} := by
  lamination_instances P Γ H
  obtain ⟨θ, d, s⟩ := exists_isDominantUnit p R
  obtain ⟨R', r⟩ := s.bounded (-1)
  have this x : ∀ᶠ Z in (nhds x).smallSets, ∃ U : Set H, Z ⊆ U ∧ IsCompact U ∧ Alone P Γ R' U := by
    obtain ⟨U, o, m, h⟩ := exists_apart P Γ R' x
    obtain ⟨C, n, s, c⟩ := local_compact_nhds (o.mem_nhds m)
    exact eventually_smallSets.2 ⟨C, n, fun _ l => ⟨C, l, c, fun γ g a b => h γ g (s a) (s b)⟩⟩
  filter_upwards [fine_nhds ⟨∅, by simp [Alone]⟩ this]
  rintro Z ⟨U, l, c, a⟩ μ tm _ ⟨u, i, rfl⟩
  obtain ⟨ν, pw, n'⟩ := tm.exists_nef
  have {μ u} := s.exists_sect (μ := μ) (u := u) r c subset_rfl c.measurableSet a (nef_line p)
  obtain ⟨N, ⟨t, n, e, h, -⟩, t', n', e', h', -⟩ := ((this n' i).and (this pw.1 .one)).exists
  have big := tame_of_mem_powers (nsmul_mem (line_mem_powers (H := H) p) N)
  have f γ z : (μ - (t.line - t'.line)).factor γ z = 1 := by simp [e, e']; field_simp [ν.ne_zero, μ.ne_zero, p.factor_ne_zero]
  convert ((Line.isVertical f).trivialOn p (A := {x | x.1 ∈ Z ∧ x.2 ∈ region P R ∧ μ.log x.1 x.2 = lg (u x.2)}) fun x ⟨a, b, k⟩ => ?_).add (ν := t.line - t'.line)
    ⟨t, t', (((tame_of_mem_powers pw).add tm).add big).congr (congrFun₂ e), ((tame_of_mem_powers pw).add big).congr (congrFun₂ e'),
      by simp, fun x m => (h _ (l m.1) _ m.2.1).1, fun x m => (h' _ (l m.1) _ m.2.1).1⟩
  · simp [Line.vert_log f]
  · simp [k, h _ (l a) _ b, h' _ (l a) _ b]

end SteinbergRankThree.Bundles
