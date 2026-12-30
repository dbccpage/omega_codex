import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Formal.Polymatroid
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.FieldExtension

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Maass Set Equiv
open GaussianFoundations.Laurent (Op)
open scoped Pointwise Matrix

variable {K : Lin} [Tensor K] {G : DimGroup} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {B : Base K G ι} {S T : Set (Op K)} {X Y E : Gen K}
  {x y : Op K} {v w : ι → Width} {U : Set Site} {n : ℕ} {r : ℝ} {t : Stem K ι}

set_option linter.unusedSectionVars false

theorem Length.le_iff {k : SubField K} {ℓ : Length k} : ℓ.IsBoundedAbove S r ↔ ℓ.Bdd (ones S) ∧ ℓ.size (ones S) ≤ r :=
  ⟨fun h => size_le fun _ l => h fun q => l ⟨q, rfl⟩, fun h _ _ _ m => (h.1.le (range_subset_iff.2 m)).trans h.2⟩

theorem Length.size_map {k : SubField K} {ℓ : Length k} {a : Type} [Fintype a] {φ : Op K → Op K}
    (h : ∀ {b : Type} [Fintype b] (f : Matrix a b (Op K)), ℓ (f.map φ) = ℓ f) (S : Set (a → Op K)) : ℓ.size ((φ ∘ ·) '' S) = ℓ.size S :=
  (size_image zero_le_one fun f _ => (h f).trans (one_mul _).symm).trans (one_mul _)

namespace Base
variable (B)

def cl (S : Set (Op K)) : AddSubgroup (Op K) where
  carrier := {x | ∀ n, (fun _ => x) ∈ (B.len n).cl (ones S)}
  zero_mem' _ := Length.sum_mem_cl (v := Empty.elim) nofun
  add_mem' {x y} h k n := by simpa using! Length.sum_mem_cl (v := ![fun _ => x, fun _ => y]) (Fin.forall_fin_two.2 ⟨h n, k n⟩)
  neg_mem' {x} h n := by
    convert Length.mulVec_mem (f := row fun _ : Unit => x) (z := -1) (range_subset_iff.2 fun _ => h n) fun _ => op_neg op_one; simp [Matrix.mulVec]

variable {B}

theorem subset_cl : S ⊆ B.cl S := fun _ m _ => Length.subset_cl m

theorem ones_subset (h : S ⊆ B.cl T) (n) : ones S ⊆ (B.len n).cl (ones T) := fun _ m => h m n

theorem cl_le : B.cl S ≤ B.cl T ↔ S ⊆ B.cl T := ⟨subset_cl.trans, fun h _ m n => Length.cl_subset (ones_subset h n) (m n)⟩

theorem mul_mem_cl (m : y ∈ B.cl S) (h : ∀ s ∈ S, x * s ∈ B.cl T) : x * y ∈ B.cl T := (cl_le (S := x • S)).2 (smul_set_subset_iff.2 h) fun n => by
  rw [ones_smul]; exact Length.image_cl _ le_rfl ⟨_, m n, by ext1; simp [Matrix.mulVec]⟩

theorem mul_const_mem (m : x ∈ B.cl S) (c : B.const y.graph) : x * y ∈ B.cl S := fun n => by
  convert Length.mulVec_mem (f := row fun _ : Unit => x) (range_subset_iff.2 fun _ => m n) fun _ => c; simp [Matrix.mulVec]

theorem map_mem_cl {φ : Op K → Op K} (h : ∀ n {b : Type} [Fintype b] (f : Matrix Unit b (Op K)), B.len n (f.map φ) = B.len n f) (m : x ∈ B.cl S) :
    φ x ∈ B.cl (φ '' S) := fun n =>
  have ⟨T, s, f, l⟩ := m n
  ⟨(φ ∘ ·) '' T, image_subset_iff.2 fun _ m => ⟨_, s m, rfl⟩, f.image _, by rwa [← Length.size_map (h n), ← Length.size_map (h n) T, image_insert_eq] at l⟩

theorem smul_mem_cl (g : Perm Site) : g • x ∈ B.cl (g • X).ops ↔ x ∈ B.cl X.ops :=
  have h (g : Perm Site) {x} {X : Gen K} : x ∈ B.cl X.ops → g • x ∈ B.cl (g • X).ops := map_mem_cl fun n _ _ => (B.len n).smul g
  ⟨fun m => by simpa using h g⁻¹ m, h g⟩

theorem cl_twist (h : ∀ s ∈ X.ops, x * s ∈ B.cl Y.ops) (o : On E.sitesᶜ x.graph) (d : Disjoint Y.sites E.sites) : ∀ s ∈ (X * E).ops, x * s ∈ B.cl (Y * E).ops := by
  rw [mul_comm X, mul_comm Y]
  rintro _ ⟨-, e, m, s, n, rfl⟩
  exact (commute (E.on m) o).left_comm s ▸ mul_mem_cl (h s n) fun _ k => subset_cl ⟨d.symm, mul_mem_mul m k⟩

end Base

theorem Family.sum {α β : Type} [Fintype α] [Fintype β] {s : α → Stem K ι} {t : β → Stem K ι} (a : Family B.twigs s) (b : Family B.twigs t)
    (d : Disjoint (∏ a, (s a).gen).sites (∏ a, (t a).gen).sites) : Family B.twigs (Sum.elim s t) := ⟨Sum.rec a.mem b.mem, by
  simp [Gen.sites_prod] at d
  rintro (p | p) (q | q) n
  exacts [a.disjoint (by simpa using n), d _ _, (d _ _).symm, b.disjoint (by simpa using n)]⟩

namespace IsStar

theorem one : IsStar B.twigs 1 0 := ⟨Empty, inferInstance, Empty.elim, ⟨nofun, nofun⟩, by simp, by simp⟩

theorem isStar_of_mem_twigs (m : t ∈ B.twigs) : IsStar B.twigs t.gen t.wide := ⟨Unit, inferInstance, fun _ => t, ⟨fun _ => m, Subsingleton.pairwise⟩, by simp, by simp⟩

variable (h : IsStar B.twigs X w)
include h

theorem mul (k : IsStar B.twigs Y v) (d : Disjoint X.sites Y.sites) : IsStar B.twigs (X * Y) (w + v) := by
  obtain ⟨⟨α, _, s, a, rfl, rfl⟩, β, _, t, b, rfl, rfl⟩ := And.intro h k
  exact ⟨α ⊕ β, inferInstance, _, a.sum b d, Fintype.prod_sum_type _, Fintype.sum_sum_type _⟩

theorem smul (g : Perm Site) : IsStar B.twigs (g • X) w := by
  obtain ⟨α, _, s, a, rfl, rfl⟩ := h
  exact ⟨α, ‹_›, _, ⟨fun p => B.smul_mem g (a.mem p), fun _ _ n => (disjoint_image_iff g.injective).2 (a.disjoint n)⟩, Finset.smul_prod'.symm, rfl⟩

theorem induction {p : Gen K → (ι → Width) → Prop} (one : p 1 0)
    (mul : ∀ t ∈ B.twigs, ∀ X w, IsStar B.twigs X w → Disjoint t.gen.sites X.sites → p X w → p (t.gen * X) (t.wide + w)) : p X w := by
  obtain ⟨α, _, t, a, rfl, rfl⟩ := h
  refine And.right (a := IsStar B.twigs (∏ a, (t a).gen) (∑ a, (t a).wide)) ?_
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => exact ⟨.one, one⟩
  | cons q s n i =>
    have d : Disjoint (t q).gen.sites (∏ a ∈ s, (t a).gen).sites := by simpa [Gen.sites_prod] using fun b m => a.disjoint (ne_of_mem_of_not_mem m n).symm
    rw [Finset.prod_cons, Finset.sum_cons]; exact ⟨(isStar_of_mem_twigs (a.mem q)).mul i.1 d, mul _ (a.mem q) _ _ i.1 d i.2⟩

theorem nonneg : 0 ≤ w := h.induction (p := fun _ w => 0 ≤ w) le_rfl fun _ m _ _ _ _ => add_nonneg (Pi.single_nonneg.2 (B.twig m).1)

theorem exists_unit : ∃ x ∈ X.ops, IsUnit x := h.induction (p := fun X _ => ∃ x ∈ X.ops, IsUnit x) (by simp) fun _ m _ _ _ d ⟨_, n, u⟩ =>
  ⟨_, ⟨d, mul_mem_mul (B.twig m).2.1 n⟩, (isUnit_of_norm (B.twig m).2.2.ge).mul u⟩

theorem volume_root_add_pos (n) : 0 < widthVolume G (root n + w) := Finset.prod_pos fun j _ => G.vol_pos (Width.Pos.add (fun _ => Nat.one_div_pos_of_nat) (h.nonneg j))

theorem le (n) : (B.len n).IsBoundedAbove X.ops (widthVolume G (root n + w)) := fun {_ _ y} m => by
  have := h.volume_root_add_pos n
  grw [B.len_le (x := row y) n (0 : Matrix Unit Unit _) h fun _ q => .inr (m q), Matrix.zero_mul, Length.zero, matrixRank_eq_zero_iff _ |>.2 rfl, marking₂, rk_le_one]; simp

theorem bdd (n) : (B.len n).Bdd (ones X.ops) := (Length.le_iff.1 (h.le n)).1

theorem size (n) : (B.len n).size (ones X.ops) = widthVolume G (root n + w) :=
  have ⟨_, _, _, m, l⟩ := B.vols_le n h
  (Length.le_iff.1 (h.le n)).2.antisymm (l.trans ((h.bdd n).le (range_subset_iff.2 m)))

theorem subset_cl {y : κ → Op K} (m : ∀ q, y q ∈ X.ops) (l : widthVolume G (root n + w) ≤ B.len n (row y)) : ones X.ops ⊆ (B.len n).cl (ones (range y)) := fun _ k =>
  cols_row y ▸ ⟨_, le_rfl, finite_range _, ((h.bdd n).subset (insert_subset k (range_subset_iff.2 m))).2.trans (by rwa [h.size, Length.size_cols])⟩

theorem subset_iff : S ⊆ B.cl X.ops ↔ ∀ n, (B.len n).IsBoundedAbove (S ∪ X.ops) (widthVolume G (root n + w)) := by
  refine ⟨fun l n => Length.le_iff.2 (h.size n ▸ (h.bdd n).of_cl (Base.ones_subset (union_subset l Base.subset_cl) n)), fun k x i n => ?_⟩
  obtain ⟨_, _, y, m, l⟩ := B.vols_le n h
  obtain ⟨b, k⟩ := Length.le_iff.1 (k n)
  exact ⟨cols (row y), range_subset_iff.2 m, finite_range _,
    (b.subset (insert_subset (.inl i) (range_subset_iff.2 (.inr <| m ·)))).2.trans (k.trans (by rwa [Length.size_cols]))⟩

end IsStar

namespace Base

variable (B) in
theorem exists_star (p : 0 ≤ w) (u : U.Countable) : ∃ X, IsStar B.twigs X w ∧ Disjoint U X.sites := by
  rw [← Finset.univ_sum_single w]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact ⟨1, .one, by simp⟩
  | cons j s n h =>
    obtain ⟨⟨X, h, d⟩, t, m, rfl, e⟩ := And.intro h (B.existsMemFactorWidthEq j (p j))
    obtain ⟨g, k⟩ := Site.exists_disjoint t.gen.countable (u.union X.countable)
    rw [disjoint_union_left] at k
    rw [Finset.sum_cons, ← e]; exact ⟨_, ((IsStar.isStar_of_mem_twigs m).smul g).mul h k.2.symm, k.1.union_right d⟩

theorem mem_of_two {s} (ms : s ∈ B.twigs) (mt : t ∈ B.twigs) (h : IsStar B.twigs X w) (d : Disjoint s.gen.sites t.gen.sites)
    (ds : Disjoint s.gen.sites X.sites) (dt : Disjoint t.gen.sites X.sites) (a : s.unit * x ∈ B.cl (s.gen * X).ops) (b : t.unit * x ∈ B.cl (t.gen * X).ops) :
    x ∈ B.cl X.ops := by
  classical
  refine (h.subset_iff (S := {x})).2 (fun n => ?_) rfl
  obtain ⟨⟨-, us, ns⟩, -, ut, nt⟩ := And.intro (B.twig ms) (B.twig mt)
  have c := commute (s.gen.on us) (On.compl (t.gen.on ut) d)
  have side {t} (m : t ∈ B.twigs) (d : Disjoint t.gen.sites X.sites) (y : Op K) :=
    have k := (IsStar.isStar_of_mem_twigs m).mul h d
    have l := k.size n ▸ (k.bdd n).of_cl (ones_subset le_rfl n)
    (ones_smul y (B.cl (t.gen * X).ops) ▸ l.1.image (row fun _ : Unit => y) :
      (B.len n).Bdd (ones (y • (B.cl (t.gen * X).ops : Set (Op K)))) ∧ (B.len n).size (ones (y • (B.cl (t.gen * X).ops : Set (Op K)))) ≤ _).imp_right (le_trans · l.2)
  obtain ⟨⟨b₁, l₁⟩, b₂, l₂⟩ := And.intro (side mt dt s.unit) (side ms ds t.unit)
  have sub {t : Stem K ι} {y : Op K} (u : t.unit ∈ t.gen.ops) (d : Disjoint t.gen.sites X.sites) (m : t.unit * x ∈ B.cl (t.gen * X).ops) :
      ones ((y * t.unit) • ({x} ∪ X.ops)) ⊆ ones (y • (B.cl (t.gen * X).ops : Set (Op K))) := fun _ ⟨z, k, e⟩ =>
    ⟨t.unit * z, k.elim (· ▸ m) fun k => subset_cl ⟨d, mul_mem_mul u k⟩, (mul_assoc ..).symm.trans e⟩
  have key := b₁.union_le b₂ (sub ut dt b) (c.eq ▸ sub us ds a)
  obtain ⟨u, e⟩ := ((isUnit_of_norm ns.ge).mul (isUnit_of_norm nt.ge)).exists_left_inv
  have low := (b₁.subset (sub ut dt b)).1.image (row fun _ : Unit => u)
  rw [← ones_smul, smul_smul, e, one_smul] at low
  rw [Length.le_iff]; refine low.imp_right fun low => ?_
  obtain ⟨α, _, r, f, rfl, rfl⟩ := h
  obtain ⟨κ, _, y, m, l⟩ := B.regular (t := Sum.elim ![s, t] r) (s := Finset.univ.disjSum ∅) (u := .univ) n
    ⟨by simp [ms, mt, f.mem], by have := f.disjoint; simp [Gen.sites_prod] at ds dt; simpa [Pairwise, d, d.symm, ds, dt, (ds _).symm, (dt _).symm]⟩ (Finset.subset_univ _)
  replace l := l.trans ((b₁.union b₂).le (range_subset_iff.2 fun q => by
    obtain ⟨p | p, i, z, k, e⟩ := m q
    swap; simp at i
    rw [show Finset.univ.erase (Sum.inl p : _ ⊕ α) = Finset.disjSum {p + 1} .univ by ext (q | q) <;> simp; omega, Finset.prod_disjSum, Finset.prod_singleton] at k
    fin_cases p; exacts [.inl ⟨z, subset_cl k, e⟩, .inr ⟨z, subset_cl k, e⟩]))
  rw [show (Finset.univ.disjSum ∅ : Finset (Fin 2 ⊕ α)) = insert (.inl 0) (insert (.inl 1) ∅) by ext (q | q) <;> simp; omega, diff_insert _ _ (by simp),
    diff_insert _ _ (by simp), diff_insert _ _ (by simp)] at l
  simp only [diff_empty, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val] at l
  ring_nf at l l₁ l₂ ⊢; linarith

theorem depth (e : IsStar B.twigs E v) (h : IsStar B.twigs X w) (d : Disjoint E.sites X.sites) (o : On E.sitesᶜ x.graph)
    (m : ∀ s ∈ E.ops, s * x ∈ B.cl (E * X).ops) : x ∈ B.cl X.ops := by
  revert x X w
  refine e.induction (p := fun E _ => ∀ {X : Gen K} {x : Op K} {w}, IsStar B.twigs X w → Disjoint E.sites X.sites → On E.sitesᶜ x.graph →
    (∀ s ∈ E.ops, s * x ∈ B.cl (E * X).ops) → x ∈ B.cl X.ops) (by simp) fun t mt E v e de ih X x w h d o m => ?_
  rw [Gen.sites_mul] at d o
  refine ih h (by sites) (by sites) fun s n => ?_
  have dt : Disjoint t.gen.sites (E * X).sites := by rw [Gen.sites_mul]; sites
  have a : t.unit * (s * x) ∈ B.cl (t.gen * (E * X)).ops := by simpa only [mul_assoc] using m _ ⟨de, mul_mem_mul (B.twig mt).2.1 n⟩
  obtain ⟨W, l, c, q⟩ := On.exists_countable (S := t.gen.sitesᶜ) (op_mul (y := x) (On.compl (E.on n) de) (by sites))
  obtain ⟨g, f, j⟩ := exists_perm_disjoint ((E * X).countable.union c) t.gen.countable t.gen.countable (by sites)
  have fix := Gen.smul_eq fun s m => f s (.inl m)
  exact mem_of_two mt (B.smul_mem g mt) (e.mul h (by sites)) j dt (fix ▸ (disjoint_image_iff g.injective).2 dt) a
    (by rwa [← smul_mem_cl g, smul_mul', smul_mul' g t.unit, fix, smul_op (On.inr q) f] at a)

end Base
end SteinbergForms.Twigs
