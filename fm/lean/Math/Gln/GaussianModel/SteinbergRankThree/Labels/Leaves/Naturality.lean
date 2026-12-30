import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.Pencil
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.Defs

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms Half Filter Matrix Lin.Sub
open Maass.Reduction.ValuationRanks.Valuations (diag_mem)
open scoped Kronecker

namespace Bop
variable {K : Lin} [Tensor K] [ValuedField K] {Y : K.Sub (Unit ⊕ Unit)} {a b w : Bop K} {S : Set Site}

def Related (Y : K.Sub (Unit ⊕ Unit)) (a b : Bop K) : Prop := ∀ x, Y.Rel (a.val x) (b.val x)

namespace Related

theorem sum {α : Type} (s : Finset α) {a b : α → Bop K} (h : ∀ k, Related Y (a k) (b k)) : Related Y (∑ k ∈ s, a k) (∑ k ∈ s, b k) := fun x => by
  induction s using Finset.cons_induction with
  | empty => exact .zero
  | cons k s _ ih => simpa using (h k x).add ih

theorem mul_right (h : Related Y a b) (w) : Related Y (a * w) (b * w) := fun _ => h _

theorem map {Y' : K.Sub (Unit ⊕ Unit)} (h : Related Y a b) (l : ∀ y ∈ Y, Reduction.ValuationRanks.Valuations.diag _ w.val y ∈ Y') :
    Related Y' (w * a) (w * b) := fun x => by
  rw [Lin.Sub.Rel]; convert l _ (h x); ext (_ | _) <;> simp [Reduction.ValuationRanks.Valuations.diag_apply]

theorem mul_left (h : Related Y a b) (y : On Sᶜ Y) (o : w.On S) : Related Y (w * a) (w * b) :=
  have : On S w.val.graph := o
  h.map fun _ => diag_mem (by sites)

theorem rk_le (h : Related Y a b) (c : K.Map Unit Unit) : rk (c * a.val - b.val).range ≤ dist c.graph Y := by
  let k := c.comp (.ofMat .fst) - Lin.Map.ofMat (.snd : Mat (Unit ⊕ Unit) Unit)
  have e : k.ker = c.graph := by ext; simp [k, Lin.Map.mem_graph, sub_eq_zero]
  refine (rk_mono (?_ : _ ≤ k.image Y)).trans (by rw [k.rk_image, e, dist_comm]; exact excess_le_dist₂ ..)
  intro _ m
  obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 m
  exact Lin.Map.mem_image.2 ⟨_, h x, by simp [k]⟩

end Related
end Bop

variable [Datum] {σ : Scale} {P κ : Type} [Leaf P] [Finite κ] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {U V W : σ → Type}

theorem ordOp_tens_right_comm (T : Chart U) (R : Chart V) (R' : Chart W) (d₁ d₂ d₃ d₄) (a : ∀ i, Matrix ((U i × V i) × W i) ((U i × V i) × W i) Cl) :
    (ordOp K ((T.tens R' d₁).tens R d₂) fun i => (a i).submatrix (fun p => ((p.1.1, p.2), p.1.2)) fun p => ((p.1.1, p.2), p.1.2)) =
      ordOp K ((T.tens R d₃).tens R' d₄) a := by
  let p (i) : (U i × W i) × V i ≃ (U i × V i) × W i := ⟨fun p => ((p.1.1, p.2), p.1.2), fun p => ((p.1.1, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩
  refine Bop.ext (ordMap_of_links (K := K) (R' := (T.tens R' d₁).tens R d₂) (R := (T.tens R d₃).tens R' d₄) p (fun i u v x y => ?_) a)
  have s : ((T.tens R' d₁).tens R d₂).sites = ((T.tens R d₃).tens R' d₄).sites := Finset.union_right_comm ..
  have e (x u c) : Set.EqOn x (((T.tens R' d₁).tens R d₂).emb i u c) ((T.tens R d₃).tens R' d₄).sites ↔
      Set.EqOn x (((T.tens R d₃).tens R' d₄).emb i (p i u) ((c.1.1, c.2), c.1.2)) ((T.tens R d₃).tens R' d₄).sites := forall₂_congr fun s m => by
    have := Finset.disjoint_left.1 (Finset.disjoint_union_left.1 d₄).2
    simp only [Chart.tens, Finset.piecewise, Finset.mem_union, Finset.mem_coe, p, Equiv.coe_fn_mk] at m ⊢; grind
  simp only [Chart.Links, s, e]
  exact and_congr_right' ⟨fun ⟨c, h⟩ => ⟨_, h⟩, fun ⟨c, h⟩ => ⟨((c.1.1, c.2), c.1.2), h⟩⟩

variable [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem exists_exchange {T : Chart V} {R R' : Chart U} (t : ordMap K T (fun _ => 1) = 1) (o : ordMap K R' (fun _ => 1) = 1) (d : Disjoint R.sites R'.sites)
    (d₁ d₂) : ∃ s : Bop K, s.On (R.tens R' d).sites ∧ ‖s‖ ≤ 1 ∧ ∀ a, Ordinary a →
      ordOp K (T.tens R d₁) a * s = s * ordOp K (T.tens R' d₂) a ∧ ordOp K (T.tens R d₁) a = s * ordOp K (T.tens R' d₂) a * s := by
  have d₃ : Disjoint (T.tens R d₁).sites R'.sites := Finset.disjoint_union_left.2 ⟨d₂, d⟩
  let e (i) : Equiv.Perm ((V i × U i) × U i) := ⟨fun p => ((p.1.1, p.2), p.1.2), fun p => ((p.1.1, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩
  refine ⟨ordOp K (R.tens R' d) fun _ => submatrix 1 Prod.swap id, on_ordOp .., norm_ordOp_le_one (C := 1) _ (.of_forall fun _ _ _ => ?_), fun a h => ?_⟩
  · rw [submatrix_apply, one_apply]; split <;> simp
  have s : (ordOp K (R.tens R' d) fun _ => submatrix 1 Prod.swap id) = ordOp K ((T.tens R d₁).tens R' d₃) fun i => submatrix 1 (e i) id := by
    have d₄ : Disjoint T.sites (R.tens R' d).sites := Finset.disjoint_union_right.2 ⟨d₁, d₂⟩
    rw [← ordOp_one_kronecker t d₄, ← ordOp_tens_assoc T R R' d₁ d₃]
    congr 1; ext; simp [e, one_apply, Prod.ext_iff]; grind
  have x := ordOp_kronecker_one o d₃ h
  have y := (ordOp_tens_right_comm (K := K) T R' R d₁ d₃ d₂ (Finset.disjoint_union_left.2 ⟨d₁, d.symm⟩) _).trans (ordOp_kronecker _ _ _ h .one)
  have z (m) : ordOp K (R.tens R' d) m * ordOp K (T.tens R' d₂) a = ordOp K (R.tens R' d) m * (ordOp K (T.tens R' d₂) a * ordOp K R fun _ => 1) := by
    rw [commute_ordOp _ R (Finset.disjoint_union_left.2 ⟨d₁, d.symm⟩), ← mul_assoc, ← ordOp_kronecker_one o d .one]; simp
  rw [z, ← y, ← x, s]
  change _ = _ * ordOp K _ (fun i => (a i ⊗ₖ 1).submatrix (e i) (e i)) ∧ _ = _ * ordOp K _ (fun i => (a i ⊗ₖ 1).submatrix (e i) (e i)) * _
  rw [← ordOp_mul _, ← ordOp_mul _, ← ordOp_mul _]
  have k (i u v) : e i u = v ↔ u = e i v := (e i).eq_symm_apply.symm
  have l (i) (m : Matrix _ ((V i × U i) × U i) Cl) : submatrix (1 : Matrix _ _ Cl) (e i) id * m = m.submatrix (e i) id := by ext; simp [mul_apply, one_apply]
  constructor <;> congr 1 <;> ext <;> simp only [l] <;> simp [mul_apply, -kroneckerMap_apply, one_apply, k] <;> rfl

omit [∀ i, DecidableEq (U i)] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem ordOp_of_not_hasChart (n : ¬HasChart U) (T : Chart V) (R : Chart U) (d) {a} (h : Ordinary a) : ordMap K (T.tens R d) a = 0 := by
  classical
  have e : ∀ᶠ i in σ.𝒰, ¬Nonempty (U i × R.Copy i) := Ultrafilter.eventually_not.2 fun h =>
    n ⟨⟨R.sites.card, h.mono fun i ⟨_, c⟩ => (Fintype.card_le_of_injective (fun u (s : R.sites) => R.emb i u c s) fun u v e =>
      (R.inj fun s m => congrFun e ⟨s, m⟩).1).trans (by simpa using Nat.pow_le_pow_left (σ.base_le i) _)⟩, h.mono fun _ h => h.map (·.1)⟩
  let b (i) := if Nonempty (U i × R.Copy i) then a i else 0
  have z : ∀ᶠ i in σ.𝒰, 0 = b i := e.mono fun _ h => by simp only [b, h, ite_false]
  rw [← ordMap_zero (T.tens R d), ordMap_congr _ z, ordMap_eq _ h, ordMap_eq _ (Ordinary.zero.congr z)]
  congr 1; funext i x y
  refine dite_congr rfl (fun ⟨p, _, c, _⟩ => ?_) fun _ => rfl
  simp only [b, Nonempty.intro (p.1.2, c.2), ite_true]

namespace Formula
variable {R : Chart V} {R' : Chart U} {μ ν : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl}

omit [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem Within.compl_tens {F : Formula κ P K} (w : F.Within (↑R.sites)ᶜ) (w' : F.Within (↑R'.sites)ᶜ) (d) : F.Within (↑(R.tens R' d).sites)ᶜ := by
  rw [Chart.tens_sites, Finset.coe_union, Set.compl_union]; exact ⟨Set.subset_inter w.chart w'.chart, On.inter w.expr w'.expr⟩

omit [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem onSpace_kronecker_one {F : Formula κ P K} {d} (w : F.Within (↑(R.tens R' d).sites)ᶜ) (o : ordMap K R' (fun _ => 1) = 1) (h : Acts μ) :
    (F.onSpace (R.tens R' d) fun i f => μ i f ⊗ₖ 1) = F.onSpace R μ := by
  have d₁ : Disjoint (R.tens R' d).sites F.chart.sites := Finset.disjoint_right.2 fun _ m => w.chart m
  obtain ⟨d₂, d₃⟩ := Finset.disjoint_union_left.1 d₁
  have d₄ : Disjoint (R.tens F.chart d₂).sites R'.sites := Finset.disjoint_union_left.2 ⟨d, d₃.symm⟩
  have e (j) : ordOp K ((R.tens R' d).tens F.chart d₁) (actOn (fun i f => μ i f ⊗ₖ 1) (F.mat j)) = ordOp K (R.tens F.chart d₂) (actOn μ (F.mat j)) := by
    rw [← ordOp_kronecker_one o d₄ (h.ordinary (F.analytic j)), ← ordOp_tens_right_comm R F.chart R' d d₁]; rfl
  simp only [onSpace, dite_eq_left d₁, dite_eq_left d₂, ← val_ordOp, e]

theorem related_onSpace {F : Formula (Unit ⊕ Unit) P K} {g : ∀ i, Matrix (V i) (V i) Cl} {a b : Bop K} (w : F.Within (↑R.sites)ᶜ) (o : Ordinary g)
    (h : Acts μ) (k : Acts ν) (e : ∀ᶠ i in σ.𝒰, ∀ f, μ i f * g i = g i * ν i f) (r : a.Related (F.onSpace R ν) b) :
    (ordOp K R g * a).Related (F.onSpace R μ) (ordOp K R g * b) := r.map fun y m => by
  have d : Disjoint R.sites F.chart.sites := Finset.disjoint_right.2 fun _ m => w.chart m
  have c (j) : ordOp K (R.tens F.chart d) (actOn μ (F.mat j)) * ordOp K R g = ordOp K R g * ordOp K (R.tens F.chart d) (actOn ν (F.mat j)) := by
    have x := h.ordinary (F.analytic j)
    have y := k.ordinary (F.analytic j)
    rw [← ordOp_kronecker_one F.chart_one d o, ← ordOp_mul _ x, ← ordOp_mul _ (o.kronecker .one) y]
    refine ordOp_congr _ (e.mono fun i e => ?_)
    ext u v
    simpa [mul_apply, Fintype.sum_prod_type, actOn, one_apply] using congr($(e fun z => F.mat j z i u.2 v.2) u.1 v.1)
  rw [onSpace, dite_eq_left d] at m ⊢
  obtain ⟨x, s, m⟩ := mem_relImage.1 m
  refine mem_relImage.2 ⟨Reduction.ValuationRanks.Valuations.diag _ (ordMap K R g) x, mem_sigma.2 fun u => ?_, ?_⟩
  · have s := Lin.Map.mem_graph.1 (mem_sigma.1 s u)
    simpa [Lin.Map.mem_graph, Reduction.ValuationRanks.Valuations.diag_apply, s] using congr(Bop.val $(c (F.expr.g u)) fun i => x ⟨u, .inl i⟩)
  · rw [Lin.Sub.Rel]
    convert diag_mem (X := F.expr.K) (τ := ordMap K R g) (by sites [w.expr, on_ordMap (K := K) R g]) m using 1
    · rfl
    ext (_ | _) <;> simp [Reduction.ValuationRanks.Valuations.diag_apply]

end Formula
end SteinbergRankThree
