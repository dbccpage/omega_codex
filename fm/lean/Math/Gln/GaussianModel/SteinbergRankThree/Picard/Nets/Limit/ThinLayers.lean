import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Koszul.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Main

noncomputable section

namespace SteinbergRankThree.Lam.Label

open GaussianFoundations Maass RankTwoForms Half Picard Filter MeasureTheory Finset
open scoped NNReal ENNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  [Group Γ] [MulAction Γ P] [MulAction Γ H] (L : Label K P Γ H) {μ ν l A B : Picard.Line P Γ H} {u : ℝ} {h : ℕ} {q : Fin h → σ → H → P → Cl}

def line (u : ℝ) (μ : Picard.Line P Γ H) : L.Sub := L.T (μ.cocycle u) (μ.weight u)

def layer (u : ℝ) (μ ν : Picard.Line P Γ H) : ℝ≥0∞ := dim ((L.line u μ).map (L.line u ν).mkQ)

variable [IsLamination P Γ H] [LeafAction P Γ] {p : Polarisation P Γ}

theorem map_line_le {f} (k : IsSect 0 l u f) (ν) : (L.line u ν).map (L.times f) ≤ L.line u (ν + l) := Submodule.map_le_iff_le_comap.2 fun s m => by
  rw [← add_zero ν] at m
  simp only [line, Line.add_cocycle, Line.add_weight] at m ⊢
  exact k.times_mem_T ((ν.isNef u).1.mul (Line.isNef ..).1) m

section

variable (net : IsNet l u q) (pos : 0 < u) (wide : ν.Wide p)

include net pos wide

theorem koszul_line {S s} (m : s ∈ L.line u (ν + #S • l + l)) (e : kos (L.times <| q ·) (Pi.single S s) = 0) :
    s ∈ ⨆ c ∈ S, (L.line u (ν + #S • l)).map (L.times (q c)) := by
  obtain ⟨x, k, e⟩ := net.koszul_of_eq pos pos L (wide.isWide pos) (j := fun k => (ν + k • l + l).cocycle u) (τ := fun k => (ν + k • l + l).weight u)
    (fun k => by rw [succ_nsmul, ← add_assoc, Line.add_cocycle]) e (fun k => .of_forall fun i g z => by simp [Line.weight]; ring)
    (fun _ => Line.keeps_weight _ _) fun I => by rw [Pi.single_apply]; split; exacts [‹I = S› ▸ m, zero_mem _]
  rw [← Pi.single_eq_same (M := fun _ => L.Fun) S s, ← e]
  exact kos_mem fun c n => Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem n (Submodule.mem_map_of_mem
    (by rw [← card_erase_add_one n, succ_nsmul, ← add_assoc]; exact k _)))

theorem dim_line_le : dim (L.line u (ν + l)) ≤ h * dim (L.line u (ν + l + l)) := by
  rw [← dim_map_eq (f := .pi (L.times <| q ·)) fun s m e => by
    simpa using L.koszul_line net pos wide (S := ∅) (s := s) (by simpa) (funext fun I => sum_eq_zero fun c _ => by
      rw [Pi.single_apply]; split <;> simp [show L.times (q c) s = 0 from congrFun e c])]
  calc _ ≤ dim (⨆ c : Fin h, (L.line u (ν + l + l)).map (.single _ (fun _ => L.Fun) c)) := dim_mono <| by
        rw [Submodule.iSup_map_single]; rintro _ ⟨s, m, rfl⟩ c -; exact L.map_line_le (net.power c).1 _ ⟨s, m, rfl⟩
    _ ≤ _ := ((dim_iSup_le _).trans (sum_le_sum fun _ _ => dim_map_le ..)).trans (by simp)

theorem layer_le (μ) : L.layer u (ν + h • l + l) (μ + l) ≤ h * L.layer u (ν + h • l) μ := by
  have : L.line u (ν + h • l + l) ≤ ⨆ c, (L.line u (ν + h • l)).map (L.times (q c)) := fun s m => by
    simpa using L.koszul_line net pos wide (S := univ) (s := s) (by simpa) (funext fun I => sum_eq_zero fun c _ => by
      simp [Pi.single_eq_of_ne (ne_of_mem_of_not_mem' (mem_univ c) (notMem_erase c I)).symm])
  grw [layer, Submodule.map_mono this, Submodule.map_iSup, dim_iSup_le]
  refine (sum_le_card_nsmul _ _ (L.layer u (ν + h • l) μ) fun c _ => ?_).trans (by simp)
  rw [← Submodule.map_comp]
  exact dim_map_le_dim_map fun x _ e => by simpa using L.map_line_le (net.power c).1 μ ⟨x, by simpa using e, rfl⟩

end

variable (K) in
theorem exists_layer_le (w : l.Wide p) : ∃ h : ℕ, ∀ L : Label K P Γ H, ∀ u > 0, ∀ ν μ, Line.Wide ν p → ∀ x, ∀ a > 0, (h + 1) * a ≤ x →
    L.layer u (ν + (x + a) • l) (μ + (x + a) • l) ≤ h * L.layer u (ν + x • l) (μ + x • l) ∧
      dim (L.line u (ν + x • l)) ≤ h * dim (L.line u (ν + (x + a) • l)) := by
  refine (w.exists_isNet σ).imp fun h k L u pos ν μ w x a o le => ?_
  obtain ⟨_, q⟩ := k (a * u) (by positivity)
  rw [← IsNet.nsmul_iff o] at q
  obtain ⟨x, rfl⟩ := exists_add_of_le le
  constructor
  · convert L.layer_le q pos (w.add_right ((a + x) • l)) (μ + ((h + 1) * a + x) • l) using 1
    exacts [congrArg₂ _ (by module) (by module), congrArg (h * L.layer u · _) (by module)]
  · convert L.dim_line_le q pos (w.add_right ((h * a + x) • l)) using 1
    exacts [congrArg (dim <| L.line u ·) (by module), congrArg (fun μ => h * dim (L.line u μ)) (by module)]

variable (K) in
theorem exists_layer (a : A.Wide p) (b : B.Wide p) (e : A.factor = B.factor) (le : ∀ g z, A.ω g z ≤ B.ω g z) : ∃ C > 0, ∃ D : ℕ,
    ∀ L : Label K P Γ H, ∀ u > 0, ∀ n > 0, ∀ ν μ, μ = ν + (C * n : ℕ) • (A + B) → n * L.layer u (μ + B) (μ + A) ≤ D * dim (L.line u (μ + B)) := by
  obtain ⟨⟨h, f⟩, k, g⟩ := And.intro (exists_layer_le K a) (exists_layer_le K b)
  refine ⟨h + k + 2, by omega, h * k * (h * k), ?_⟩
  rintro L u pos n n0 ν _ rfl
  obtain ⟨m, eq, c, d⟩ : ∃ m, (h + k + 2) * n = m + n ∧ (h + 1) * n ≤ m ∧ (k + 1) * n ≤ m := ⟨(h + k + 1) * n, by ring, by gcongr; omega, by gcongr; omega⟩
  have r (X) : ν + (m + n) • (A + B) + X = ν + X + (m + n) • A + (m + n) • B := by rw [smul_add]; abel
  rw [eq, r, r]
  replace f (y : ℕ) := f L u pos _ (ν + A + y • B) ((b.add_left ν).add_right (y • B))
  replace g (x : ℕ) := g L u pos _ (ν + A + x • A) ((b.add_left ν).add_right (x • A))
  simp only [add_right_comm _ (_ • B) (_ • A)] at f
  have add (x y : ℕ) : dim (L.line u (ν + B + (x + 1) • A + y • B)) + L.layer u (ν + B + x • A + (y + 1) • B) (ν + A + x • A + (y + 1) • B) =
      dim (L.line u (ν + B + x • A + (y + 1) • B)) := by
    rw [show ν + B + (x + 1) • A + y • B = ν + A + x • A + (y + 1) • B by simp only [succ_nsmul]; abel, add_comm (dim _), layer,
      ← dim_quot_add (L.line u (ν + B + _ + _)), inf_of_le_right]
    exact inf_le_inf (le_of_eq (congrArg _ (by ext; simp [e]))) (Submodule.span_mono fun _ l => Cuts.Le.trans l fun i g z => by
      simp only [Line.weight, Line.add_ω]; gcongr; apply le)
  have sum (x y : ℕ) (s : x + y = n) : y * L.layer u (ν + B + (m + n) • A + (m + n) • B) (ν + A + (m + n) • A + (m + n) • B) ≤
      h * k * dim (L.line u (ν + B + (m + x) • A + (m + y - 1) • B)) := by
    induction y generalizing x with
    | zero => simp
    | succ y ih =>
      have i := (f (m + n) (m + x) (y + 1) y.succ_pos (by grw [← c, ← le_self_add (b := x)]; gcongr; omega)).1
      have j := (g (m + x) (m + y) (x + 1) x.succ_pos (by grw [← d, ← le_self_add (b := y)]; gcongr; omega)).1
      have t := add (m + x) (m + y - 1)
      rw [show m + x + (y + 1) = m + n by omega] at i; rw [show m + y + (x + 1) = m + n by omega] at j; rw [Nat.sub_add_cancel (by nlinarith)] at t
      rw [Nat.cast_succ, add_one_mul, ← add_assoc m, Nat.add_sub_cancel, ← t, mul_add]
      exact add_le_add (ih (x + 1) (by omega)) (by grw [i, j, mul_assoc])
  have j := (g (m + n) (m + n - 1) 1 one_pos (Nat.le_sub_of_add_le (by nlinarith))).2
  rw [Nat.sub_add_cancel (by omega)] at j
  grw [sum 0 n n.zero_add, add_zero, (f _ m n n0 c).2, j]; simp [mul_assoc]

end SteinbergRankThree.Lam.Label
