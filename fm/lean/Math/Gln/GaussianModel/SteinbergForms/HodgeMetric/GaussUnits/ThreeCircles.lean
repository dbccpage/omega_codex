import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.NearlyPlurisubharmonic
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.EqualMass
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.ThetaConfiguration

noncomputable section

namespace SteinbergForms.Atom

open Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Potential Filling.Schwarz Filling.Cells
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups Pointwise NNReal

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {B P Q W : Set (Pt n)} {x : Pt n} {s ε : ℝ}

theorem exists_size {ρ : Pt n → ℝ} (h : IsSize (univ : Set Unit) Empty.elim fun _ => ρ) (b : Leaf.Bounded W) (p : 0 < ε) :
    ∃ g, Analytic W g ∧ ∀ z ∈ W, max ‖g z‖ ε = max (ρ z) ε := by
  have ⟨R, l, _, _, k⟩ := b
  obtain ⟨f, m, e⟩ := h R l ε p
  obtain ⟨g, m, near⟩ := m.2 ε p
  refine ⟨fun z => g ((), z), ?_, fun z i => .trans ?_ (e ((), z) ⟨trivial, (k z i).1⟩)⟩
  · refine Algebra.adjoin_le (S := (analytic W).comap (AlgHom.pi fun z => Pi.evalAlgHom _ _ ((), z))) ?_ m
    rintro _ (⟨⟨⟩, _⟩ | ⟨f, m, rfl⟩)
    exact Filling.Chow.polyAlg_le b.tame m
  have := near ((), z) ⟨trivial, (k z i).1⟩
  rw [← norm_toC (g _)]
  refine eq_of_forall_ge_iff fun r => ?_
  simp only [max_le_iff]; refine and_congr_left fun l => ?_
  lift r to ℝ≥0 using p.le.trans l
  exact nn_le_iff (this.trans l)

def Between (P Q : Set (Pt n)) (s K : ℝ) (x : Pt n) : Prop := ∃ U ⊆ P, x ∈ U ∧ ∃ w ∈ logs U, s ≤ w x ∧ (∀ z ∈ U, w z ∈ Icc 0 K) ∧
  ∀ f, ∀ ε > 0, (Affinoid U → NearSub U ε f) → ∃ z ∈ U, (w z = 0 ∨ w z = K ∧ z ∈ Q) ∧ f x ≤ f z + 3 * ε

theorem chamber {ι : Type} [Finite ι] {ρ : ι → Pt n → ℝ} {K : ℚ} (h : Pieces (univ : Set Unit) Empty.elim (fun _ => P) fun _ => ρ) (b : Leaf.Bounded P)
    (m : x ∈ P) (l : ∀ i, ρ i x ≤ pw s) (o : s ≤ K) (p : (0 : ℝ) < K) (q : ∀ z ∈ P, (∀ i, ρ i z ≤ pw K) → z ∈ Q) : Between P Q s K x := by
  by_cases! deep : ∀ i, ρ i x ≤ pw K
  · exact ⟨P, le_rfl, m, _, const_mem_logs K, o, by simp [p.le], fun f ε e _ => ⟨x, m, .inr ⟨rfl, q x m deep⟩, by linarith⟩⟩
  obtain ⟨k, deep⟩ := deep
  have : Nonempty ι := ⟨k⟩
  obtain ⟨W, sub, e⟩ := Edge.exists_of_bounded b
  obtain ⟨J, _, φ, size, sel⟩ := h.select
  obtain ⟨eq, lt⟩ := sel () trivial
  have one : (pw K : ℝ) < 1 := powNeg_lt_one_iff.2 p
  choose Z an hZ using fun i => exists_size (h.size i) e.1.1 (ε := pw K) (negPower_pos _)
  choose F bn hF using fun j => exists_size (ρ := φ j ()) (size j) e.1.1 (ε := pw K) (negPower_pos _)
  obtain ⟨j, top⟩ := Finite.exists_max fun i => ‖Z i x‖
  have mem := eq ▸ m
  have big : pw K < ‖Z j x‖ := by have := hZ k x (sub m); have := top k; grind
  have same : ‖Z j x‖ = ρ j x := by have := hZ j x (sub m); grind
  let C := {z | z ∈ P → ‖Z j z‖₊ = pw (0 : ℚ) ∨ ‖Z j z‖₊ = pw K}
  have w₁ := Walled.all (S := P) (B := C) (a := fun i z => ‖F i z‖₊) ⟨_, e, by simp⟩ (fun i => ⟨.of_analytic (bn i), .pw 0, .const (negPower_pos _)⟩)
    fun z w _ i e m => by have := hF i z w; have := lt z m i; replace e : ‖F i z‖ = 1 := (by simpa using congrArg NNReal.toReal e); grind
  have w₂ := w₁.all (a := fun (_ : Unit) z => ‖Z j z‖₊) (fun _ => ⟨.of_analytic (analytic_mono₂ (an j) (sep_subset ..)), .pw 0, .const (negPower_pos _)⟩) fun _ _ _ _ e _ => .inl e
  have w₃ := w₂.ge (b := fun (_ : Unit) z => ‖Z j z‖₊) (fun _ => K) (fun _ => .of_analytic (analytic_mono₂ (an j) fun _ m => m.1.1)) fun _ _ _ e _ => .inr e
  set U := {z ∈ {z ∈ {z ∈ {z ∈ W | ∀ i, ‖F i z‖₊ ≤ pw (0 : ℚ)} | ∀ _ : Unit, ‖Z j z‖₊ ≤ pw (0 : ℚ)} | ∀ _ : Unit, pw K ≤ ‖Z j z‖₊} |
    ∀ i : {i // i ≠ j}, ‖Z i z‖₊ ≤ ‖Z j z‖₊} with hU
  have le {z} (u : z ∈ U) (i) : ρ i z ≤ ‖Z j z‖ :=
    le_sup_left.trans ((hZ i z u.1.1.1.1).ge.trans (max_le ((eq_or_ne i j).elim (· ▸ le_rfl) (u.2 ⟨i, ·⟩)) (u.1.2 ())))
  have UP : U ⊆ P := fun z u => eq ▸ ⟨fun i => le_sup_left.trans ((hF i z u.1.1.1.1).ge.trans (max_le (by simpa using! u.1.1.1.2 i) one.le)),
    fun i => (le u i).trans (by simpa using! u.1.1.2 ())⟩
  have xU : x ∈ U := ⟨⟨⟨⟨sub m, fun i => by simpa using! le_sup_left.trans ((hF i x (sub m)).le.trans (max_le (mem.1 i) one.le))⟩,
    fun _ => by simpa using! same.trans_le (mem.2 j)⟩, fun _ => big.le⟩, fun i => top i⟩
  have pos {z} (u : z ∈ U) := (negPower_pos _).trans_le (u.1.2 ())
  refine ⟨U, UP, xU, _, neg_mem (mem_logs (.of_analytic (analytic_mono₂ (an j) fun _ m => m.1.1.1.1)) ⟨_, negPower_pos K, fun _ u => u.1.2 ()⟩),
    le_neg.2 (log_negPower ▸ log_le_log₂ (pos xU) (same.trans_le (l j))),
    fun z u => ⟨neg_nonneg.2 (log_nonpos_of_le_one (by simpa using u.1.1.2 ())), neg_le.2 (neg_le_log₂ (u.1.2 ()))⟩, fun f ε e s => ?_⟩
  obtain ⟨z, u, c, l⟩ := face w₃ (fun i => ⟨.of_analytic (analytic_mono₂ (an _) fun _ m => m.1.1.1), .of_analytic (analytic_mono₂ (an j) fun _ m => m.1.1.1), _, negPower_pos K,
    fun _ u => u.2 ()⟩) ((Finite.card_subtype_lt (x := j) (by simp)).trans_le (by have := h.card; omega)) hU UP e s xU
  exact ⟨z, u, (c (UP u)).imp (fun e => by simp [e]) fun e => ⟨by simp [e], q z (UP u) fun i => (le u i).trans e.le⟩, l⟩

theorem circles (b : Leaf.Bounded B) : ∀ᶠ a in atTop, ∀ᶠ C : ℝ in atTop, ∀ K : ℕ, 0 < K → ∀ᶠ r in 𝓝[>] 0, ∀ y ∈ B, ∀ s ∈ Icc (0 : ℝ) K, ∀ x ∈ shell a y (s + C),
    ‖x.base - y.base‖ ≤ r → ∀ δ > 0, Between {z ∈ shell a y 0 | ‖z.base - x.base‖ ≤ δ} (shell a y K) s K x := by
  obtain ⟨𝒜, f, -, cov, k⟩ := exists_atlas b
  have := f.to_subtype
  obtain ⟨d, tame, d0⟩ := ((tame_thick b.tame).and self_mem_nhdsWithin).exists
  filter_upwards [eventually_all.2 fun j : 𝒜 => (k j j.2).2.2, shell_small b.tame d0] with a c small
  replace c := fun j => (c j).some
  filter_upwards [eventually_all.2 fun j => (c j).le, eventually_ge_atTop 0] with C le C0 K K0
  filter_upwards [(eventually_all.2 fun j => (c j).mem_shell K), eventually_all.2 fun j => Ioo_mem_nhdsGT (Local.p_rpow_pos (-(c j).M))]
    with r inner M y m s o x i near δ δ0
  obtain ⟨j, u, v⟩ := cov y m
  replace v := subset_of_around (k j u).1 v
  lift j to 𝒜 using u
  obtain ⟨N, big, tiny⟩ := ((eventually_ge_atTop (c j).M).and
    (tendsto_natCast_atTop_atTop.eventually (Local.eventually_rpow_le one_pos (lt_min δ0 (M j).1)))).exists
  have base {z} (h : z ∈ piece a N x.base ((c j).ρ y) y) := le_min_iff.1 ((mul_pow_le_one.1 (h.2 none)).trans tiny.1)
  have low (k) : sizes N x.base ((c j).ρ y) k x ≤ pw s := by cases k; simp [sizes]; exact coe_power₂ s ▸ le j y v s x i _
  obtain ⟨U, sub, h⟩ := chamber (K := K) (Q := shell a y K) ((c j).pieces (Z := (univ : Set Unit)) (v := Empty.elim) (z := fun _ => y) big
    ⟨⟨nofun, fun _ _ _ => ⟨∅, by simp⟩⟩, fun _ _ => .const _, b.tame.mono (by simpa)⟩ (fun _ _ => v) (.const x.base)
    fun _ _ => (norm_sub_rev ..).trans_le (near.trans (M j).2.le)) ((bounded_of_tame tame).subset fun z h => ⟨y, m, small y m _ z h.1⟩)
    ⟨antitone_shell _ _ (by linarith [o.1]) i, fun k => (low k).trans (negPower_le_one.2 o.1)⟩ low (by simpa using o.2) (by simpa) fun z h l =>
      inner j y v z h.1 (by simpa using (IsUltrametricDist.norm_add_le_max ..).trans (max_le (base h).2 near)) K le_rfl fun i => by simpa [coe_power₂] using! l (some i)
  exact ⟨U, fun z m => ⟨(sub m).1, (base (sub m)).1⟩, by simpa using h⟩

end SteinbergForms.Atom
