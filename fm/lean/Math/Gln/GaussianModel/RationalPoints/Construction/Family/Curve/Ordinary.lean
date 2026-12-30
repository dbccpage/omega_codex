import Gln.GaussianModel.RationalPoints.Construction.Family.Curve.PointConditions
import Gln.GaussianModel.RationalPoints.Construction.Family.Defs
import Gln.GaussianModel.RationalPoints.Scalars.OrdinarySubspaces

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Lin.Sub Module
open scoped Matrix
variable {k : Type} [Field k] {ι κ Ω : Type} [Finite ι] [Finite κ] {L : Lin} [Module k L.M] [Linear k L]

variable (k L) in
def Ordinary : Class L := sInf {P | P.HasScalars k}

instance : (Ordinary k L).HasScalars k := ⟨fun a => Class.sInf_apply.2 fun _ h => h.mem a⟩

theorem ordinary_le_class (P : Class L) [h : P.HasScalars k] : Ordinary k L ≤ P := sInf_le h

theorem ordinary_iff_ofSpace {N : L.Sub κ} : Ordinary k L N ↔ ∃ E : Submodule k (κ → k), ofSpace L E = N := by
  refine ⟨fun h => ?_, fun ⟨E, e⟩ => e ▸ Class.ofSpace _ E⟩
  let P : Class L := ⟨fun N => ∃ E : Submodule k _, ofSpace L E = N, ⟨⊤, by simp⟩, fun ⟨E, e⟩ ⟨F, f⟩ => ⟨E ⊓ F, by simp [e, f]⟩,
    fun {_ _ _ _ f _} ⟨E, e⟩ => ⟨E.map (actₗ k (f.toK k)), by simp [e]⟩, fun {_ _ _ _ f _} ⟨E, e⟩ => ⟨E.comap (actₗ k (f.toK k)), by simp [e]⟩⟩
  exact Class.sInf_apply.1 h P ⟨fun a => ⟨_, (ofSpace_ker (scalarMatrixOf k fun x (_ : Unit) => x (.inr ()) - a • x (.inl ()))).trans (by
    ext; simp [funext_iff, sub_eq_zero])⟩⟩

theorem ordinary_smul_mem {N : L.Sub κ} (h : Ordinary k L N) {x} (m : x ∈ N) (g : Dual k L.M) (y : L.M) : (fun a => g (x a) • y) ∈ N := by
  obtain ⟨E, rfl⟩ := ordinary_iff_ofSpace.1 h; exact smul_mem_ofSpace (mem_ofSpace.1 m g) y

variable (L) in
def hyperplane (c : κ → k) : L.Sub κ := scalarKer (.of fun _ : Unit => c)

theorem mem_hyperplane [Fintype κ] {c : κ → k} {x} : x ∈ hyperplane L c ↔ ∑ a, c a • x a = 0 := by simp [hyperplane, funext_iff, act_apply]

section
variable {E : L.Sub κ} {c : κ → Ω → k} {u : Ω} (o : Ordinary k L E) (n : ¬E ≤ hyperplane L (c · u))
include o n

theorem exists_unit_vector [Fintype κ] : ∃ v : κ → k, (∀ y, (v · • y) ∈ E) ∧ ∀ y : L.M, ∑ a, c a u • v a • y = y := by
  obtain ⟨x, m, n⟩ := SetLike.not_le_iff_exists.1 n
  obtain ⟨g, e⟩ := Projective.exists_dual_eq_one k (mem_hyperplane.not.1 n)
  exact ⟨_, ordinary_smul_mem o m g, fun y => by simp_all [smul_smul, ← Finset.sum_smul]⟩

theorem left_sup_tens (N : L.Sub ι) : (E ⊓ hyperplane L (c · u)).left ι ⊔ E.tens N = E.left ι ⊓ N.scalarComap (evalAt ι c u) := by
  have := Fintype.ofFinite κ
  obtain ⟨v, m, e⟩ := exists_unit_vector o n
  refine le_antisymm (sup_le (fun x h => ?_) fun x h => ⟨h.1, ?_⟩) fun x h => ?_
  · simp_all [act_evalAt, mem_hyperplane]
  · simpa [act_evalAt, Finset.sum_fn] using sum_mem (t := .univ) fun a _ => smul_mem N (c a u) ((mem_tens.1 h).2 a)
  · let y := act (evalAt ι c u) x
    refine Lin.Sub.mem_sup.2 ⟨x - fun p => v p.1 • y p.2, mem_left.2 fun i => ⟨sub_mem (H := E) (mem_left.1 h.1 i) (m (y i)), mem_hyperplane.2 ?_⟩, fun p => v p.1 • y p.2,
      mem_tens.2 ⟨fun i => m (y i), fun a => smul_mem N (v a) h.2⟩, sub_add_cancel x _⟩
    simp [smul_sub, e, y, act_evalAt]

theorem eq_left_sup_tens {T : L.Sub (κ × ι)} (lo : (E ⊓ hyperplane L (c · u)).left ι ≤ T) (hi : T ≤ E.left ι) :
    T = (E ⊓ hyperplane L (c · u)).left ι ⊔ E.tens (T.scalarMap₂ (evalAt ι c u)) := by
  rw [left_sup_tens o n, scalarComap_scalarMap, inf_comm, sup_inf_assoc_of_le _ hi, inf_comm, ← left_sup_tens o n, left_eq_sup]
  exact sup_le lo fun x h => (funext fun p => congrFun ((mem_tens.1 h).2 p.1) p.2 : x = 0) ▸ zero_mem T

theorem rk_left_sup_tens [Ranked L] (N : L.Sub ι) :
    rk ((E ⊓ hyperplane L (c · u)).left ι ⊔ E.tens N) = Nat.card ι * rk (E ⊓ hyperplane L (c · u)) + rk N := by
  have := Fintype.ofFinite κ
  obtain ⟨v, m, e⟩ := exists_unit_vector o n
  rw [left_sup_tens o n, ← rk_kexact (evalAt ι c u), scalarMap_inf_scalarComap, inf_assoc, ← scalarComap_inf, ← left_sup_tens o n,
    top_unique (a := (E.left ι).scalarMap₂ _) fun y _ => mem_scalarMap.2 ⟨fun p => v p.1 • y p.2, mem_left.2 fun i => m (y i), by simp [act_evalAt, e]⟩]
  simp

theorem rk_inf_hyperplane [Ranked L] : rk (E ⊓ hyperplane L (c · u)) + 1 = rk E := by
  have := Fintype.ofFinite κ
  obtain ⟨v, m, e⟩ := exists_unit_vector o n
  rw [← rk_kexact (.of fun _ : Unit => (c · u)) E, top_unique (a := E.scalarMap₂ _) fun y _ => mem_scalarMap.2 ⟨_, m (y ()), by ext; simp [act_apply, e]⟩]
  simp [hyperplane]

end

variable [Ground k] [Uncountable k] [Ranked L] {X : Type} [Variety k X] {F : X → L.Sub κ}

theorem IsFamily.exists_range (h : IsFamily F) (o : ∀ᶠ p in general X, Ordinary k L (F p)) :
    ∃ (n : ℕ) (A : X → Matrix κ (Fin n) k), Rational A ∧ ∀ᶠ p in general X, F p = Lin.Sub.scalarMap₂ (A p) ⊤ := by
  obtain ⟨μ, _, N, A, n, a, near⟩ := h.exists_mem o one_half_pos
  have := Fintype.ofFinite μ
  obtain ⟨E, rfl⟩ := ordinary_iff_ofSpace.1 n
  obtain ⟨f, -, e⟩ := exists_matrix_range E
  refine ⟨_, fun p => A p * f, a.mono fun p h i j => .sum _ fun _ _ => (h ..).mul (.const _), ?_⟩
  filter_upwards [o, near] with p o near
  obtain ⟨G, g⟩ := ordinary_iff_ofSpace.1 o
  rw [← scalarMap_scalarMap, ← ofSpace_range, e, ← inf_eq_sup]
  refine eq_of_le_of_rk_le inf_le_sup ?_
  rw [dist_eq_rk] at near
  simp only [← g, ← ofSpace_map, ← ofSpace_sup, ← ofSpace_inf, rk_ofSpace] at near ⊢
  exact Nat.cast_le.2 (Nat.le_of_lt_succ ((Nat.cast_lt (α := ℝ)).1 (by push_cast; linarith)))

theorem IsFamily.exists_hyperplanes (h : IsFamily F) (o : ∀ᶠ p in general X, Ordinary k L (F p)) :
    ∃ (n : ℕ) (B : X → Matrix κ (Fin n) k), Rational B ∧ ∀ᶠ p in general X, F p = Lin.Sub.inter fun j => hyperplane L (B p · j) := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨m, A, a, e⟩ := h.exists_range o
  obtain ⟨n, B, b, e'⟩ := ((IsFamily.const (X := X) (⊥ : L.Sub _)).isFamily_scalarComap (A := fun p => (A p)ᵀ) (a.mono fun _ h _ _ => h ..)).exists_range
    (.of_forall fun _ => by in_class)
  refine ⟨n, B, b, ?_⟩
  filter_upwards [e, e'] with p e e'
  rw [← scalarKer, ← ofSpace_ker, ← ofSpace_range, le_antisymm_iff, ofSpace_le_ofSpace, ofSpace_le_ofSpace, ← le_antisymm_iff] at e'
  have r {n} (A : Matrix κ (Fin n) k) v : v ∈ perp (LinearMap.range (actₗ k A)) ↔ act Aᵀ v = 0 := by
    simp [act_eq_mulVec, dotProduct_comm _ v, Matrix.dotProduct_mulVec, dotProduct_eq_zero_iff, Matrix.mulVec_transpose]
  ext x
  rw [e, ← ofSpace_range, mem_ofSpace, ← perp_perp (A := LinearMap.range _), show perp (LinearMap.range _) = _ from (Submodule.ext (r (A p))).trans e']
  simp only [r, mem_inter, mem_hyperplane, ← forall_dual_apply_eq_zero_iff k (V := L.M)]
  simp [funext_iff, act_apply]; exact forall_comm

namespace Fam

structure Hyper (c : κ → X → k) (E' E : (Fam X L).Sub κ) : Prop where
  fibre : ∀ᶠ p in general X, Ordinary k L (E.fibre p) ∧ ¬E.fibre p ≤ hyperplane L (c · p) ∧ E'.fibre p = E.fibre p ⊓ hyperplane L (c · p)

variable {E' E : (Fam X L).Sub κ} {c : κ → X → k}

theorem exists_hyper (o' : (Ordinary k L).fam X E') (o : (Ordinary k L).fam X E) (l : E' < E) :
    ∃ c H, (∀ᶠ p in general X, ∀ a, RegularAt (c a) p) ∧ Hyper c H ⊤ ∧ Hyper c (E ⊓ H) E ∧ E' ≤ H := by
  obtain ⟨n, B, b, e⟩ := (isFamily E').exists_hyperplanes o'
  have f j := fibre_of ((IsFamily.const (X := X) (⊥ : L.Sub Unit)).isFamily_scalarComap (A := fun p => .of fun _ => (B p · j)) (b.mono fun _ h _ _ => h ..))
  let H j := of fun p => hyperplane L (B p · j)
  obtain rfl : E' = inter H := eq_iff.2 (by filter_upwards [e, fibre_inter H, eventually_all.2 f] with p a b c; rw [a, b]; exact congrArg _ (funext c).symm)
  obtain ⟨j, n⟩ : ∃ j, ¬E ≤ H j := not_forall.1 fun h => l.not_ge (Finset.le_inf fun j _ => h j)
  have : ∀ᶠ p in general X, (H j).fibre p = hyperplane L (B p · j) ∧ ¬E.fibre p ≤ hyperplane L (B p · j) := by
    filter_upwards [f j, eventually_excess_fibre_eq E (H j)] with p (a : (H j).fibre p = _) c
    rw [a] at c; exact ⟨a, fun l => n (excess_eq_zero₂.1 (c ▸ excess_eq_zero₂.2 l))⟩
  refine ⟨fun a p => B p a j, H j, b.mono fun _ h _ => h .., ⟨?_⟩, ⟨?_⟩, fun _ m => mem_inter.1 m j⟩
  · filter_upwards [this, fibre_top X κ L] with p a b; rw [b]; exact ⟨Class.top _, fun l => a.2 (le_top.trans l), by simp [a.1]⟩
  · filter_upwards [this, Class.fam_apply.1 o, fibre_inf E (H j)] with p a o b using ⟨o, a.2, a.1 ▸ b⟩

theorem exists_graph {A : X → Matrix κ ι k} (a : Rational A) : ∃ G : (Fam X L).Sub (ι ⊕ κ), (Ordinary k L).fam X G ∧
    ∀ᶠ p in general X, ∀ x, x ∈ G.fibre p ↔ (act (A p) fun i => x (.inl i)) = fun i => x (.inr i) := by
  classical
  have f := fibre_of ((IsFamily.const (X := X) (⊥ : L.Sub κ)).isFamily_scalarComap (A := fun p => (A p).fromCols (-1 : Matrix κ κ k)) (a.mono fun _ h _ => Sum.rec (h _) fun _ => .const _))
  exact ⟨_, f.mono fun _ e => e ▸ Class.kcomap _ (Class.bot _), f.mono fun p e x => by simp [e, add_neg_eq_zero]⟩

namespace Hyper
variable (h : Hyper c E' E)
include h

theorem le : E' ≤ E := le_iff.2 (h.fibre.mono fun _ h => h.2.2.trans_le inf_le_left)
theorem ordinary : (Ordinary k L).fam X E' := h.fibre.mono fun _ h => h.2.2 ▸ Class.inf _ h.1 (Class.kcomap _ (Class.bot _))

theorem rk_eq : rk E' + 1 = rk E := eventually_const (f := general X).1 <| by
  filter_upwards [h.fibre, fibre_rk E, fibre_rk E'] with p h a b; rw [← a, ← b, h.2.2, rk_inf_hyperplane h.1 h.2.1]

theorem fibre_tens (Y : (Fam X L).Sub ι) : ∀ᶠ p in general X, (E'.left ι ⊔ E.tens Y).fibre p = (E.fibre p).left ι ⊓ (Y.fibre p).scalarComap (evalAt ι c p) := by
  filter_upwards [h.fibre, fibre_sup (E'.left ι) (E.tens Y), fibre_left ι E', Fam.fibre_tens E Y] with p h a b c
  rw [a, b, c, h.2.2, left_sup_tens h.1 h.2.1]

end Hyper
end Fam
end GaussianFoundations.Points.Construction
