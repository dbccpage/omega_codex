import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.AlmostAdditiveSeries

noncomputable section
namespace SteinbergForms.Abelian.Torus.Power.Host
open NumberField PowerSeries
open scoped NNReal
set_option linter.unusedSectionVars false

variable {V ι κ M : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [Field M] [NumberField M] [IsCMField M]
  {A : Torus V ι} [A.Algebraic] {α : A.Power κ M} {φ : Qbar →+* Qbar} {P : QPlace} {σ : M →+* Qbar} {β β' γ γ' δ δ' : ℕ → Qbar}
  {H : α.Host P} {k : κ} {C : ℝ≥0} {Q Q' : MvPowerSeries ι Qbar}

theorem _root_.SteinbergForms.Abelian.Germ.coeff_one_pull {σ R : Type} [CommRing R] (x : Germ σ ι R) (f : MvPowerSeries ι R) (a) :
    (x.pull f).coeff (.single a 1) = ∑ i, f.coeff (.single i 1) * (x i).coeff (.single a 1) := by
  classical
  obtain ⟨y, e⟩ : ∃ y : Germ ι Unit R, y () = f - .C f.constantCoeff := ⟨⟨fun _ => f - .C f.constantCoeff, by simp⟩, rfl⟩
  have := congrFun₂ (y.jacobian_comp x) () a
  simp only [Matrix.mul_apply, Germ.jacobian_apply, Germ.comp_apply, e] at this
  simpa [MvPowerSeries.coeff_C] using this

variable (H φ k C Q σ β γ) in
def Pairs : Prop := ∃ x, H.X.coeffs x = α.curve φ P σ (H.b k) β ∧ ∀ j, P.v (coeff (P.p ^ j) (H.X.ev x Q) - γ j / P.p ^ α.steps φ σ j) ≤ C

theorem exists_pairs (g : β ∈ α.good φ P σ 0) (H : α.Host P) (k C Q) : ∃ γ, H.Pairs φ σ β γ k C Q :=
  let ⟨x, _, e⟩ := (H.mem_good k).1 g; ⟨fun j => coeff (P.p ^ j) (H.X.ev x Q) * P.p ^ α.steps φ σ j, x, e, by simp [P.prime.ne_zero]⟩

namespace Pairs

theorem good (h : H.Pairs φ σ β γ k C Q) : β ∈ α.good φ P σ 0 := let ⟨x, e, _⟩ := h; good_anti zero_le ((H.mem_good k).2 (e ▸ H.X.coeffs_mem x))

theorem scale (h : H.Pairs φ σ β γ k C Q) (c : P.ring) : H.Pairs φ σ (fun j => c.1 ^ P.p ^ j * β j) (fun j => c.1 ^ P.p ^ j * γ j) k C Q := by
  obtain ⟨x, e, h⟩ := h
  refine ⟨H.X.law.change (.scale c) x, ?_, fun j => ?_⟩
  · rw [curve_eq_mul (β := β) (μ := fun _ d => c.1 ^ d) fun _ _ _ => rfl, ← e]; ext; simp [Model.coeffs, Law.IsLog.pt_change, Germ.coeff_scale]
  · simpa [Model.ev, Germ.comp_pull, Germ.coeff_scale, mul_div_assoc, ← mul_sub] using mul_le_mul' (P.v_le (c ^ P.p ^ j)) (h j)

variable (q : H.X.IsQuasi C Q)
include q

theorem sub (h : H.Pairs φ σ β γ k C Q) (h' : H.Pairs φ σ β' γ' k C Q) : H.Pairs φ σ (β - β') (γ - γ') k C Q := by
  obtain ⟨x, e, h⟩ := h; obtain ⟨y, e', h'⟩ := h'
  refine ⟨x - y, by simp [e, e'], fun j => le_of_eq_of_le (congrArg P.v ?_) (P.v.map_sub_le (P.v.map_sub_le (h j) (h' j)) (q.add (x - y) y (.single () (P.p ^ j))))⟩
  rw [map_sub (MvPowerSeries.coeff _), map_add, sub_add_cancel]; simp only [coeff, Pi.sub_apply]; ring

theorem near (m : ℕ) (h : H.Pairs φ σ β γ k C Q) (h' : H.Pairs φ σ β' γ' k C Q) (l : ∀ j, β' j = m * β j) (j) :
    P.v (γ' j - m * γ j) ≤ C * P.v P.p ^ α.steps φ σ j := by
  obtain ⟨x, e, h⟩ := h; obtain ⟨y, e', h'⟩ := h'
  obtain rfl : y = ∑ _ ∈ .range m, x := Model.coeffs_injective (by rw [map_sum, e, e', ← map_sum]; congr 1; ext; simp [l])
  rw [← div_le_iff₀ (pow_pos P.v_p_pos _), ← map_pow, ← map_div₀]
  refine le_of_eq_of_le (congrArg P.v ?_)
    (P.v.map_add_le (P.v.map_sub_le (P.v.map_sum_le (s := .range m) fun _ _ => h j) (h' j)) (q.sum (.range m) (fun _ => x) (.single () (P.p ^ j))))
  simp only [map_sub, map_sum]; simp [coeff]; ring

theorem succ (h : H.Pairs φ σ β γ k C Q) : H.Pairs φ (φ.comp σ) (fun j => β (j + 1)) (fun j => γ (j + 1)) k C Q := by
  have g := h.good
  obtain ⟨x, e, h⟩ := h
  obtain ⟨y, -, e'⟩ := (H.mem_good k).1 (good_shift g 1)
  let s := Finset.range (P.p ^ α.steps φ σ 1)
  let z := H.X.law.change (.pow P.p) y
  have d : H.X.coeffs (∑ _ ∈ s, x - z) = α.curve φ P σ (H.b k) (Pi.single 0 (P.p * β 0)) := by
    rw [map_sub, map_sum, e, ← map_sum, sub_eq_iff_comm, ← map_sub, curve_spread (β' := fun j => β (j + 1)) (by rintro ⟨i, rfl⟩; simp [s]) (by simp [s]), ← turn_one, ← e']
    ext; simp [z, Model.coeffs, Law.IsLog.pt_change, Germ.coeff_pow_pull, Model.spread]
  have r : H.X.law.mapPt P.res (∑ _ ∈ s, x - z) = 0 := Law.Pt.ext <| Germ.ext fun i => eq_of_deep fun n => by
    have := (H.mem_good k).1 (good_defect g n)
    rw [← d, Model.curves, AddSubgroup.mem_map_iff_mem Model.coeffs_injective] at this
    exact sub_mem (this i) (zero_mem _)
  rw [map_sub, sub_eq_zero] at r
  refine ⟨y, e', fun j => le_of_eq_of_le (congrArg P.v ?_) (P.v.map_sub_le (P.v.map_add_le (P.v.map_sum_le (s := s) fun _ _ => h (j + 1))
    (q.sum s (fun _ => x) (.single () (P.p ^ (j + 1))))) (q.congr _ _ (congrArg Law.Pt.germ r) (.single () (P.p ^ (j + 1)))))⟩
  have : coeff (P.p ^ j) (H.X.ev y Q) = coeff (P.p ^ (j + 1)) (H.X.ev z Q) := by
    simp [z, Model.ev, Germ.comp_pull, Germ.coeff_pow_pull, pow_succ, P.prime.ne_zero]
  simp only [map_sub, map_sum, this, α.steps_add φ j 1]
  simp [coeff, s]; field_simp [P.p_ne_zero]; ring

theorem shift (h : H.Pairs φ σ β γ k C Q) (l) : H.Pairs φ (turn φ l σ) (fun j => β (j + l)) (fun j => γ (j + l)) k C Q := by
  induction l generalizing σ β γ with
  | zero => exact h
  | succ l ih => exact ih (h.succ q)

theorem le (h : H.Pairs φ σ β γ k C Q) (j) : P.v (γ j) ≤ C := by
  obtain ⟨x, -, h⟩ := h.shift q j
  have : P.v (coeff 1 (H.X.ev x Q)) ≤ C := by
    exact (congrArg P.v (Germ.coeff_one_pull _ Q ())).trans_le (P.v.map_sum_le fun i _ => by simpa using mul_le_mul' (q.lin i) (P.v_le _))
  simpa using P.v.map_sub_le this (h 0)

theorem det (q' : H.X.IsQuasi C Q') (a : H.Pairs φ σ β γ k C Q) (b : H.Pairs φ σ β δ k C Q') (a' : H.Pairs φ σ β' γ' k C Q) (b' : H.Pairs φ σ β' δ' k C Q')
    (s : P.Separates M) (f : P.Frobenius 1 φ) (j) : P.v (γ j * δ' j - γ' j * δ j) ≤ C * C / P.v P.p * P.v P.p ^ α.steps φ σ j := by
  induction j generalizing σ β β' γ γ' δ δ' with
  | zero =>
    simpa using (P.v.map_sub_le ((map_mul ..).trans_le (mul_le_mul' (a.le q 0) (b'.le q' 0))) ((map_mul ..).trans_le (mul_le_mul' (a'.le q 0) (b.le q' 0)))).trans
      (le_div_self zero_le P.v_p_pos P.v_lt.le)
  | succ j ih =>
    rw [steps_add]
    obtain ⟨i, rfl⟩ | n := em (σ ∈ Set.range α.type)
    swap; · rw [steps_one, ite_eq_right n, zero_add]; exact ih (a.succ q) (b.succ q') (a'.succ q) (b'.succ q')
    rw [steps_type, pow_add, pow_one, ← mul_assoc, div_mul_cancel₀ _ P.v_p_pos.ne', mul_assoc]
    have key {β β' γ γ' δ δ'} (a : H.Pairs φ (α.type i) β γ k C Q) (b : H.Pairs φ (α.type i) β δ k C Q') (a' : H.Pairs φ (α.type i) β' γ' k C Q)
        (b' : H.Pairs φ (α.type i) β' δ' k C Q') (z : β' 0 = 0) :
        P.v (γ (j + 1) * δ' (j + 1) - γ' (j + 1) * δ (j + 1)) ≤ C * (C * P.v P.p ^ α.steps φ (turn φ 1 (α.type i)) j) := by
      obtain ⟨x, u⟩ := exists_pairs (good_div a'.good z one_pos) H k C Q
      obtain ⟨y, w⟩ := exists_pairs (good_div a'.good z one_pos) H k C Q'
      have e j : β' (j + 1) = P.p * (β' (j + 1) / P.p) := (mul_div_cancel₀ _ P.p_ne_zero).symm
      refine le_of_eq_of_le (congrArg P.v ?_) (P.v.map_add_le (P.v.map_sub_le ((map_mul ..).trans_le (mul_le_mul' (a.le q (j + 1)) (w.near q' _ (b'.succ q') e j)))
        ((map_mul ..).trans_le (mul_le_mul' (b.le q' (j + 1)) (u.near q _ (a'.succ q) e j))))
        ((map_mul P.v (P.p : Qbar) _).trans_le ((mul_le_mul' le_rfl (ih (a.succ q) (b.succ q') u w)).trans_eq ?_)))
      exacts [by ring, by rw [turn_one]; field_simp [P.v_p_pos.ne']]
    obtain ⟨θ, -, t⟩ := H.exists_top s f i
    obtain ⟨x, u⟩ := exists_pairs t.mem H k C Q
    obtain ⟨y, w⟩ := exists_pairs t.mem H k C Q'
    obtain ⟨c, e, -⟩ := H.exists_ratio s f t a.good
    obtain ⟨c', e', -⟩ := H.exists_ratio s f t a'.good
    refine le_of_eq_of_le (congrArg P.v ?_) (P.v.map_sub_le (key a b (a'.sub q (u.scale c')) (b'.sub q' (w.scale c')) (by simp [e']))
      ((map_mul ..).trans_le ((mul_le_of_le_one_left' (P.v_le (c' ^ P.p ^ (j + 1)))).trans (key u w (a.sub q (u.scale c)) (b.sub q' (w.scale c)) (by simp [e])))))
    simp; ring

end Pairs
end SteinbergForms.Abelian.Torus.Power.Host
