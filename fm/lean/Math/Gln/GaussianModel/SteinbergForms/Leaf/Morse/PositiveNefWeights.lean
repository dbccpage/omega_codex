import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Basic
namespace SteinbergForms.Leaf.Morse
open SteinbergRankThree.Half (Cl)
open Filter
open scoped NNReal
noncomputable section
variable [SteinbergRankThree.Datum] {n : ℕ} {Y V : Set (Pt n)} {z : Pt n} {f : Pt n → Cl}

variable (Y) in
structure Block where
  gens : Finset (Pt n → Cl)
  nonempty : gens.Nonempty
  analytic : ∀ f ∈ gens, Analytic Y f
  pos : ∃ c > (0 : ℝ≥0), ∀ z ∈ Y, c ≤ gens.sup (‖· z‖₊)

namespace Block
variable (b : Block Y)

def wt (z : Pt n) : ℝ≥0 := b.gens.sup (‖· z‖₊)

theorem wt_pos (h : z ∈ Y) : 0 < b.wt z := let ⟨_, p, l⟩ := b.pos; p.trans_le (l z h)

theorem le_wt (f : b.gens) (z) : ‖f.1 z‖₊ ≤ b.wt z := Finset.le_sup (f := fun f : Pt n → Cl => ‖f z‖₊) f.2

theorem exists_top (z) : ∃ f : b.gens, ‖f.1 z‖₊ = b.wt z := let ⟨f, m, e⟩ := b.gens.exists_mem_eq_sup b.nonempty (‖· z‖₊); ⟨⟨f, m⟩, e.symm⟩

theorem exists_of (t : Finset (Pt n → Cl)) (h : ∀ f ∈ t, Analytic Y f) {c : ℝ≥0} (p : 0 < c) :
    ∃ b : Block Y, t ⊆ b.gens ∧ ∀ z, c ≤ t.sup (‖· z‖₊) → b.wt z = t.sup (‖· z‖₊) := by
  classical
  obtain ⟨a, o, l⟩ := NormedField.exists_norm_lt Cl (r := c) p
  refine ⟨⟨insert (fun _ => a) t, by simp, Finset.forall_mem_insert .. |>.2 ⟨(Leaf.analytic Y).algebraMap_mem a, h⟩, ‖a‖₊, o, by simp⟩, by simp, fun z k => ?_⟩
  exact Finset.sup_insert.trans (max_eq_right (le_trans l.le k))
end Block

variable {W : Finset (Block Y)} {d e : W → ℤ}

def wt (d : W → ℤ) (z : Pt n) : ℝ≥0 := ∏ b, b.1.wt z ^ d b

theorem wt_pos (h : z ∈ Y) : 0 < wt d z := Finset.prod_pos fun b _ => zpow_pos (b.1.wt_pos h) _

@[simp] theorem wt_zero : wt (0 : W → ℤ) z = 1 := by simp [wt]

theorem wt_add (h : z ∈ Y) : wt (d + e) z = wt d z * wt e z := by simp [wt, zpow_add₀ (Block.wt_pos _ h).ne', Finset.prod_mul_distrib]

variable (W) in
abbrev Chart := ∀ b : W, b.1.gens

variable (W) in
def top (z : Pt n) : Chart W := fun b => (b.1.exists_top z).choose

namespace Chart
variable (π : Chart W)

def set : Set (Pt n) := {z ∈ Y | ∀ b, ‖(π b).1 z‖₊ = b.1.wt z}

def mono (d : W → ℤ) (z : Pt n) : Cl := ∏ b, (π b).1 z ^ d b

theorem mem_top (h : z ∈ Y) : z ∈ (top W z).set := ⟨h, fun b => (b.1.exists_top z).choose_spec⟩

variable {π}

theorem ne_zero (h : z ∈ π.set) (b) : (π b).1 z ≠ 0 := nnnorm_pos.1 (h.2 b ▸ b.1.wt_pos h.1)

theorem nnnorm_mono (h : z ∈ π.set) : ‖π.mono d z‖₊ = wt d z := by simp [mono, wt, nnnorm_prod, h.2]

theorem mono_ne (h : z ∈ π.set) : π.mono d z ≠ 0 := nnnorm_pos.1 (nnnorm_mono h ▸ wt_pos h.1)

theorem mono_add (h : z ∈ π.set) : π.mono (d + e) z = π.mono d z * π.mono e z := by simp [mono, zpow_add₀ (ne_zero h _), Finset.prod_mul_distrib]

theorem mono_le : ‖π.mono 1 z‖₊ ≤ wt (1 : W → ℤ) z := by
  simp only [mono, wt, nnnorm_prod, Pi.one_apply, zpow_one]; gcongr; exact Block.le_wt ..

theorem mem_of_le (h : z ∈ Y) (l : wt (1 : W → ℤ) z ≤ ‖π.mono 1 z‖₊) : z ∈ π.set := ⟨h, fun b => (Block.le_wt ..).eq_of_not_lt fun k => by
  have o := (wt_pos h).trans_le l
  simp only [mono, wt, nnnorm_prod, Pi.one_apply, zpow_one] at l o
  exact l.not_gt (Finset.prod_lt_prod₀ (fun b m => pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.1 o.ne' b m)) (fun _ _ => Block.le_wt ..) ⟨b, by simp, k⟩)⟩

variable (π) {s : Stage}

variable (W s) in
def Has : Prop := ∀ b ∈ W, ∀ f ∈ b.gens, s.Analytic Y f

variable (W) in
theorem eventually_has : ∀ᶠ s in atTop, Has W s := by
  simp only [Has, eventually_all_finset]
  exact fun b _ f m => let ⟨s, h⟩ := b.analytic f m; (eventually_ge_atTop s).mono fun _ => h.mono

theorem Has.inv (h : Has W s) (b) : s.Analytic π.set (π b).1⁻¹ :=
  let ⟨_, p, l⟩ := b.1.pos; ((h b b.2 _ (π b).2).subset fun _ => And.left).inv p fun z m => (l z m.1).trans (m.2 b).ge

theorem analytic_prod {ι : Type} [Fintype ι] {f : ι → Pt n → Cl} (h : ∀ i, s.Analytic V (f i)) : s.Analytic V fun z => ∏ i, f i z :=
  Finset.prod_fn _ f ▸ Finset.prod_induction _ _ (fun _ _ => .mul) (.const (one_mem _)) fun i _ => h i

theorem Has.mono (h : Has W s) (d) : s.Analytic π.set (π.mono d) := analytic_prod fun b => by
  obtain ⟨k, e | e⟩ := (d b).eq_nat_or_neg
  exacts [(((h b b.2 _ (π b).2).subset fun _ => And.left).pow k).congr fun _ _ => by simp [e], ((h.inv π b).pow k).congr fun _ _ => by simp [e]]

theorem analytic_mono (d) : Analytic π.set (π.mono d) := (eventually_has W).exists.imp fun _ h => h.mono π d

theorem analytic_nat (d : W → ℕ) : Analytic Y (π.mono (d ·)) :=
  (eventually_has W).exists.imp fun _ h => analytic_prod fun b => ((h b b.2 _ (π b).2).pow (d b)).congr fun _ _ => by simp
end Chart

theorem wt_le (d : W → ℤ) : ∃ C > 0, ∀ z ∈ Y, wt d z ≤ C := by
  choose C h using fun π : Chart W => (π.analytic_mono d).choose_spec.exists_le
  obtain ⟨D, l⟩ := Finite.exists_le C
  exact ⟨D + 1, by positivity, fun z m => by grw [← Chart.nnnorm_mono (Chart.mem_top m), h _ z (Chart.mem_top m), l]; simp⟩

theorem le_wt (d : W → ℤ) : ∃ c > 0, ∀ z ∈ Y, c ≤ wt d z := by
  obtain ⟨C, p, h⟩ := wt_le (-d)
  exact ⟨C⁻¹, inv_pos.2 p, fun z m => by grw [inv_le_iff_one_le_mul₀ p, ← h z m, ← wt_add m]; simp⟩

variable [NeZero n]

theorem Chart.set_eq (π : Chart W) : π.set = {z ∈ Y | ∀ ρ : Chart W, ‖ρ.mono 1 z‖₊ ≤ ‖π.mono 1 z‖₊} := Set.ext fun _ =>
  ⟨fun h => ⟨h.1, fun _ => mono_le.trans (nnnorm_mono h).ge⟩, fun h => mem_of_le h.1 ((nnnorm_mono (mem_top h.1)).ge.trans (h.2 _))⟩

theorem Chart.affinoid (π : Chart W) (h : Affinoid Y) : Affinoid π.set := by
  obtain ⟨c, p, l⟩ := le_wt (1 : W → ℤ)
  rw [set_eq]
  exact h.sep (π.analytic_nat 1) (analytic_nat · 1) p fun z m k => (l z m).trans (nnnorm_mono (π.set_eq.superset ⟨m, k⟩)).ge

def weight (d : Block Y →₀ ℤ) (z : Pt n) : ℝ≥0 := d.prod (·.wt z ^ ·)

omit [NeZero n] in
theorem wt_eq {d : Block Y →₀ ℤ} (h : d.support ⊆ W) : wt (fun b : W => d b) z = weight d z :=
  (W.prod_coe_sort fun b => b.wt z ^ d b).trans (d.prod_of_support_subset h (·.wt z ^ ·) (by simp)).symm

omit [NeZero n] in
theorem weight_sub (h : z ∈ Y) (d e : Block Y →₀ ℤ) : weight (d - e) z = weight d z / weight e z := by
  refine eq_div_of_mul_eq (wt_eq le_rfl ▸ (wt_pos h).ne') ?_
  rw [weight, weight, ← Finsupp.prod_add_index' (by simp) fun b => zpow_add₀ (b.wt_pos h).ne', sub_add_cancel]; rfl

theorem exists_blocks {w} (h : Vertical w) (a : Affinoid Y) : ∃ b c : Block Y, (∀ z ∈ Y, weight (.single b 1 - .single c 1) z = w z) ∧ (1 ≤ w → c.gens ⊆ b.gens) := by
  classical
  obtain ⟨s, u, v, ⟨t, ht, hu⟩, ⟨r, hr, hv⟩, c, p, h⟩ := h Y a
  obtain ⟨b, -, hb⟩ := Block.exists_of r (fun f m => ⟨s, hr f m⟩) p
  have B (z) (m : z ∈ Y) : b.wt z = v z := by rw [hb z (hv z m ▸ (h z m).2.1), hv z m]
  obtain ⟨a, l, ha⟩ := Block.exists_of (t ∪ b.gens.filter fun _ => 1 ≤ w) (Finset.forall_mem_union.2 ⟨fun f m => ⟨s, ht f m⟩, fun f m => b.analytic f (Finset.mem_filter.1 m).1⟩) p
  refine ⟨a, b, fun z m => ?_, fun o f m => l (by simp [m, o])⟩
  have : (t ∪ b.gens.filter fun _ => 1 ≤ w).sup (‖· z‖₊) = u z := by
    rw [Finset.sup_union, ← hu z m, max_eq_left_iff, Finset.sup_le_iff]
    intro f i
    obtain ⟨i, o⟩ := Finset.mem_filter.1 i
    exact (b.le_wt ⟨f, i⟩ z).trans ((B z m).trans_le ((one_le_div (p.trans_le (h z m).2.1)).1 ((h z m).2.2 ▸ o z)))
  rw [weight_sub m]; simp [weight, ha z (this ▸ (h z m).1), this, B z m, (h z m).2.2, -Finset.filter_const]

end
end SteinbergForms.Leaf.Morse
