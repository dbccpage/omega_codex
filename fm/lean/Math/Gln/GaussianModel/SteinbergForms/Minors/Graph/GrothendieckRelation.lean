import Gln.GaussianModel.SteinbergForms.Minors.Currents.UnitMultiples

noncomputable section
namespace SteinbergForms.Minors
open SteinbergRankThree.Half Finset
open SteinbergRankThree.Bundles (IsUnitFn)
open scoped NNReal

variable [Datum] {ι P α : Type} [Fintype ι] [Leaf P]

section Weights
variable {ε ρ τ : P → ℝ≥0}

def Lesser (ε ρ : P → ℝ≥0) : Prop := ∀ R, Ratio R ρ ∧ Dom R ρ ε

def Alike (ε ρ : P → ℝ≥0) : Prop := Lesser ε ρ ∧ ∀ R, Dom R ε ρ

theorem Lesser.zero : Lesser ε 0 := fun _ => ⟨.of_nef .zero, .of_le (by simp)⟩

theorem Lesser.sup (h : Lesser ε ρ) (k : Lesser ε τ) : Lesser ε (ρ ⊔ τ) := fun R => ⟨(h R).1.sup (k R).1, (h R).2.sup (k R).2⟩

theorem Lesser.mul (h : Lesser ε ρ) (k : Trop τ) : Lesser ε (ρ * τ) := fun R => ⟨(h R).1.mul (k.2 R), by simpa using (h R).2.mul (k.2 R).dom⟩

theorem Trop.inv (h : Trop ρ) : Trop ρ⁻¹ := ⟨fun z => inv_pos.2 (h.1 z), fun R => (h.2 R).inv h.1⟩

theorem Trop.alike (h : Trop ρ) : Alike 1 ρ := ⟨fun R => ⟨h.2 R, (h.2 R).dom⟩, fun R => (h.inv.2 R).dom.imp fun _ l z r =>
  (inv_le_iff_one_le_mul₀ (h.1 z)).1 (by simpa using l z r)⟩

theorem Alike.sup (h : Alike ε ρ) (k : Lesser ε τ) : Alike ε (ρ ⊔ τ) := ⟨h.1.sup k, fun R => (h.2 R).trans (.of_le fun _ => le_sup_left)⟩

theorem Alike.mul (h : Alike ε ρ) (k : Trop τ) : Alike ε (ρ * τ) := ⟨h.1.mul k, fun R => by simpa using (h.2 R).mul (k.alike.2 R)⟩

end Weights

section Dual
variable {N : Row m → ℝ≥0} {s : Row m →ₗ[ℚ_[ℓ]] Cl} {C μ ν : ℝ≥0} {i : Fin m} {a : Row m}

def HasNorm (N : Row m → ℝ≥0) (s : Row m →ₗ[ℚ_[ℓ]] Cl) (i : Fin (m + 1)) (μ : ℝ≥0) : Prop :=
  ∀ K, μ ≤ K ↔ ∀ a : Row m, (∀ j < i, a j = 0) → ‖s a‖₊ ≤ K * N a

theorem HasNorm.unique {i} (h : HasNorm N s i μ) (k : HasNorm N s i ν) : μ = ν := eq_of_forall_ge_iff fun K => (h K).trans (k K).symm

theorem HasNorm.sub_le (h : HasNorm N s i.succ μ) (n : IsNorm C N) (p : a ∈ pivots i.castSucc) (e : N a = root N i.castSucc) {b : Row m}
    (z : ∀ j < i.castSucc, b j = 0) : ‖s b - b i.castSucc • s a‖₊ ≤ μ * N b := by
  grw [← map_smul, ← map_sub, (h μ).1 le_rfl _ fun j l => ?_, n.sub, n.smul, e, n.mul_root_le z, max_self]
  obtain rfl | l := (Fin.le_castSucc_iff.2 l).eq_or_lt; exacts [by simp [p.1], by simp [p.2 j l, z j l]]

theorem HasNorm.step (h : HasNorm N s i.succ μ) (n : IsNorm C N) (p : a ∈ pivots i.castSucc) (e : N a = root N i.castSucc) :
    HasNorm N s i.castSucc (μ ⊔ ‖s a‖₊ / N a) := fun K => by
  rw [max_le_iff, div_le_iff₀ (e ▸ n.root_pos _)]
  refine ⟨fun l b z => ?_, fun l => ⟨(h K).2 fun b z => l b fun j l => z j (l.trans i.castSucc_lt_succ), l a p.2⟩⟩
  grw [← sub_add_cancel (s b) (b i.castSucc • s a), IsUltrametricDist.nnnorm_add_le_max, h.sub_le n p e z, nnnorm_smul, l.1, l.2, mul_left_comm, e,
    n.mul_root_le z, max_self]

theorem HasNorm.sup_eq (h : HasNorm N s i.succ μ) (k : HasNorm N s i.castSucc ν) (n : IsNorm C N) (p : a ∈ pivots i.castSucc) :
    μ * N a ⊔ ‖s a‖₊ = μ * N a ⊔ ν * root N i.castSucc := by
  obtain ⟨b, q, e⟩ := n.exists_eq i.castSucc
  rw [SteinbergRankThree.Picard.Relations.sup_nnnorm_eq (h.sub_le n q e p.2), k.unique (h.step n q e), max_mul, e, div_mul_cancel₀ _ (n.root_pos _).ne', ← max_assoc,
    ← mul_max, max_eq_left (root_le p), p.1, one_smul]

end Dual

namespace Germ
variable (o : Germ ι) {A B C : Set (ι → Hs₂)} {c d : o.R} {E E' : Lines ι} {ε ρ τ : (ι → Hs₂) → ℝ≥0} {f : (ι → Hs₂) → Cl}

def Trivial (A : Set (ι → Hs₂)) (x : o.R) : Prop := ∃ E E' ρ τ c d f, o.Has E ρ c ∧ o.Has E' τ d ∧ IsFn ⊥ f ∧ (E' = 0 ∨ IsUnitFn f) ∧ x = c - d ∧
  ∀ z, ‖f z‖₊ * τ z ≤ ρ z ∧ (z ∈ o.star → z ∈ A → ‖f z‖₊ * τ z = ρ z)

def vanishing (A : Set (ι → Hs₂)) : Ideal o.R := .span {x | ∃ (α : Type) (_ : Fintype α) (B : α → _) (c : α → _),
  (∀ a, o.Trivial (B a) (c a)) ∧ (∀ z ∈ o.star, z ∈ A → ∃ a, z ∈ B a) ∧ ∏ a, c a = x}

variable {o}

theorem Trivial.mem (h : o.Trivial A c) : c ∈ o.vanishing A := Ideal.subset_span ⟨Unit, inferInstance, _, _, fun _ => h, by simp, by simp⟩

theorem vanishing_eq_top (h : ∀ z ∈ o.star, z ∉ A) : o.vanishing A = ⊤ :=
  (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨Empty, inferInstance, nofun, nofun, nofun, by simpa, by simp⟩)

theorem mul_vanishing (a : c ∈ o.vanishing A) (b : d ∈ o.vanishing B) (s : ∀ z ∈ C, z ∈ A ∨ z ∈ B) : c * d ∈ o.vanishing C := by
  refine ((Ideal.span_mul_span ..).trans_le (Ideal.span_mono ?_)) (Ideal.mul_mem_mul a b)
  rintro _ ⟨_, ⟨α, _, A, c, h, a, rfl⟩, _, ⟨β, _, B, d, k, b, rfl⟩, rfl⟩
  exact ⟨α ⊕ β, inferInstance, Sum.elim A B, Sum.elim c d, Sum.rec h k, fun z t m => Sum.exists.2 ((s z m).imp (a z t) (b z t)), by simp⟩

theorem eq_zero_of_vanishing (h : c ∈ o.vanishing .univ) : c = 0 := by
  refine (Ideal.span_le (I := ⊥)).2 ?_ h
  rintro _ ⟨α, _, B, x, h, cover, rfl⟩
  choose E E' ρ τ c d f h k fn u e l using h
  rw [funext e]; exact prod_eq_zero h k fn u fun z s => ⟨fun a => (l a z).1, (cover z s trivial).imp fun a => (l a z).2 s⟩

variable (has : ∀ {ρ}, Alike ε ρ → o.Has E ρ (o.cl ρ))
include has

theorem sub_vanishing (h : Alike ε ρ) (k : Alike ε τ) (e : ∀ z ∈ o.star, z ∈ A → ρ z = τ z) : o.cl ρ - o.cl τ ∈ o.vanishing A := by
  have t {ρ τ} (h : Alike ε ρ) (k : Alike ε τ) (e : ∀ z ∈ o.star, z ∈ A → ρ z = τ z) : o.Trivial A _ :=
    ⟨_, _, _, _, _, _, _, has (h.sup k.1), has k, IsUnitFn.one.1, .inr .one, rfl, by simp +contextual [e]⟩
  simpa [sup_comm] using sub_mem (t h k e).mem (t k h fun z s m => (e z s m).symm).mem

theorem add_vanishing (h : Alike ε ρ) (k : Trop τ) (fn : IsFn ⊥ f) (l : Lesser ε (‖f ·‖₊)) (e : ∀ z ∈ o.star, z ∈ A → ‖f z‖₊ = ρ z * τ z) :
    o.cl ρ + o.cl τ ∈ o.vanishing A := by
  have t : o.Trivial A _ := ⟨_, _, _, _, _, _, f, has ((h.mul k).sup l), .one, fn, .inl rfl, rfl, by simp +contextual [e]⟩
  rw [← ((has h).mul k.has).cl]
  simpa using! add_mem (sub_vanishing has (h.mul k) ((h.mul k).sup l) (by simp +contextual [e])) t.mem

theorem grothendieck {N : _ → Row m → ℝ≥0} {s : _ → Row m →ₗ[ℚ_[ℓ]] Cl} {K} (n : ∀ z ∈ o.star, IsNorm K (N z)) (trop : ∀ a ≠ 0, Trop (N · a))
    (roots : ∀ i, Trop fun z => root (N z) i) (fn : ∀ a, IsFn ⊥ (s · a)) (small : ∀ a, Lesser ε (‖s · a‖₊)) (zero : ∀ z, s z lastRow = 0)
    (h : Alike ε ρ) (e : ∀ z ∈ o.star, z ∈ A → HasNorm (N z) (s z) 0 (ρ z)) :
    ∏ j : Fin m, (o.cl ρ + o.cl fun z => root (N z) j.castSucc) ∈ o.vanishing A := by
  classical
  suffices ∀ i, (∃ μ, Lesser ε μ ∧ ∀ z ∈ o.star, HasNorm (N z) (s z) i (μ z)) ∧ ∀ ρ A, Alike ε ρ →
      (∀ z ∈ o.star, z ∈ A → HasNorm (N z) (s z) i (ρ z) ∧ (i = .last m → ρ z ≠ 0)) →
      ∏ j : Fin m with i ≤ j.castSucc, (o.cl ρ + o.cl fun z => root (N z) j.castSucc) ∈ o.vanishing A by
    simpa using (this 0).2 ρ A h fun z s a => ⟨e z s a, by simp [NeZero.ne m]⟩
  clear h e
  refine Fin.reverseInduction ?_ fun i ⟨⟨μ, less, old⟩, ih⟩ => ?_
  · have k (z) : HasNorm (N z) (s z) (.last m) 0 := fun _ => iff_of_true zero_le fun a h => by
      rw [show a = a (.last m) • lastRow from funext (Fin.lastCases (by simp [lastRow]) fun j => by simp [lastRow, h _ j.castSucc_lt_last])]; simp [zero]
    exact ⟨⟨0, .zero, fun z _ => k z⟩, fun ρ A _ e => by simp [vanishing_eq_top fun z s a => (e z s a).2 rfl ((e z s a).1.unique (k z))]⟩
  obtain ⟨S, sub, best⟩ := exists_pivots K i.castSucc
  let τ (S : Finset (Row m)) := S.sup fun a z => ‖s z a‖₊ / N z a
  have t {S : Finset _} (h : ↑S ⊆ pivots i.castSucc) : Lesser ε (τ S) :=
    sup_induction .zero (fun _ a _ b => a.sup b) fun a k => (small a).mul (trop a (ne_zero_of_pivots (h k))).inv
  have new (z) (m : z ∈ o.star) : HasNorm (N z) (s z) i.castSucc (μ z ⊔ τ S z) := by
    obtain ⟨a, mem, e⟩ := best _ (n z m)
    have k := (old z m).step (n z m) (sub mem) e
    convert k using 1; simp only [τ, Finset.sup_apply]
    exact le_antisymm (max_le le_sup_left (Finset.sup_le fun b p => NNReal.div_le_of_le_mul ((k _).1 le_rfl b (sub p).2)))
      (sup_le_sup_left (le_sup (f := fun a => ‖s z a‖₊ / N z a) mem) _)
  refine ⟨⟨_, less.sup (t sub), new⟩, fun ρ A h e => ?_⟩
  have key {z a} (m k) (p : a ∈ _) := (old z m).sup_eq (e z m k).1 (n z m) p
  have p := single_mem_pivots i.castSucc
  generalize (Pi.single i.castSucc 1 : Row m) = b at p
  let δ (z) := ρ z * root (N z) i.castSucc / N z b / ℓ
  have low : Alike ε (δ ⊔ μ) := (((h.mul (roots _)).mul (trop b (ne_zero_of_pivots p)).inv).mul
    (Trop.inv ⟨fun _ => ell_pos, fun R => by simpa using Ratio.of_isTrop .one R⟩)).sup less
  have a : (o.cl ρ - o.cl (δ ⊔ μ)) * (o.cl ρ + o.cl fun z => root (N z) i.castSucc) ∈ o.vanishing A := by
    rw [← sub_add_sub_cancel _ (o.cl (δ ⊔ μ ⊔ τ S)), add_mul]
    refine add_mem (Ideal.mul_mem_right _ _ (sub_vanishing has h (low.sup (t sub)) fun z m k => ?_)) ?_
    · simp only [Pi.sup_apply, sup_assoc, ← (e z m k).1.unique (new z m), right_eq_sup]
      exact (div_le_self zero_le one_lt_ell.le).trans (NNReal.div_le_of_le_mul (by grw [root_le p]))
    clear new best
    induction S using Finset.induction_on with
    | empty => simp [τ]
    | insert a S _ k =>
      have ⟨q, r⟩ := Set.insert_subset_iff.1 (coe_insert a S ▸ sub)
      rw [← sub_add_sub_cancel _ (o.cl (δ ⊔ μ ⊔ τ S)), add_mul]
      refine add_mem (mul_vanishing (A := {z | ‖s z a‖₊ ≤ μ z * N z a}) (B := {z ∈ A | μ z * N z a < ‖s z a‖₊})
        (sub_vanishing has (low.sup (t sub)) (low.sup (t r)) fun z _ l => ?_) (add_vanishing has h (roots _) (fn a) (small a) fun z m ⟨k, l⟩ => ?_)
        fun z k => (le_or_gt ‖s z a‖₊ (μ z * N z a)).imp_right (⟨k, ·⟩)) (k r)
      · have := NNReal.div_le_of_le_mul l; simp only [τ, sup_insert, Pi.sup_apply]
        rw [← max_assoc, max_eq_left (le_sup_of_le_right this)]
      · have e := max_eq_right l.le ▸ key m k q
        exact e.trans (max_eq_right (left_lt_sup.1 (e ▸ l) |> le_of_not_ge))
  have b := mul_vanishing (add_vanishing (A := {z ∈ A | μ z ≤ δ z}) has h (roots i.castSucc) (fn b) (small b) fun z m ⟨k, l⟩ => by
    have e := key m k p
    replace l : μ z * N z b ≤ ρ z * root (N z) i.castSucc / ℓ := mul_le_of_le_div₀ zero_le zero_le (div_right_comm (α := ℝ≥0) .. ▸ l)
    obtain q | q := eq_zero_or_pos (ρ z * root (N z) i.castSucc)
    · rw [q, zero_div, nonpos_iff_eq_zero] at l; rw [l, q] at e; simpa [q] using e
    · replace l := l.trans_lt (div_lt_self q one_lt_ell); rw [max_eq_right l.le] at e
      exact (max_eq_right (left_lt_sup.1 (e ▸ l) |> le_of_not_ge)).symm.trans e)
    (ih _ {z | δ z < μ z} low fun z m (l : δ z < μ z) => by simpa [l.le] using ⟨old z m, fun _ => l.ne_bot⟩) (C := A) fun z k => (le_or_gt ..).imp_left (⟨k, ·⟩)
  obtain ⟨c, e⟩ := Polynomial.sub_dvd_eval_sub (o.cl ρ) (o.cl (δ ⊔ μ)) (∏ j : Fin m with i.succ ≤ j.castSucc, (.X + .C (o.cl fun z => root (N z) j.castSucc)))
  simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at e
  rw [show univ.filter (i.castSucc ≤ Fin.castSucc ·) = insert i (univ.filter (i.succ ≤ Fin.castSucc ·)) by ext; simp [le_iff_eq_or_lt (a := i), eq_comm],
    prod_insert (by simp)]
  convert add_mem (Ideal.mul_mem_right c _ a) b using 1
  linear_combination (o.cl ρ + o.cl fun z => root (N z) i.castSucc) * e

end Germ
end SteinbergForms.Minors
