import Gln.GaussianModel.Foundations.Statement.Inertia
import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.OperatorGaloisTheory

noncomputable section
namespace GaussianFoundations.Laurent
open Lin.Sub Function Op
open Galois (SubField SitedFieldEmbedding PartialFieldEmb)
open Inertia (Rich)

section
variable {L : Lin} {x y e : Op L}

theorem Op.graph_of_inverse (h : x * y = 1) (k : y * x = 1) : y.graph = x.graph.relSymm := rel_ext fun v w => by
  simp only [rel_graph, rel_relSymm]; constructor <;> intro e <;> rw [← e, ← mul_apply] <;> simp [h, k]

theorem Op.graph_of_idem (i : e * e = e) : e.graph = e.range.comap .snd ⊓ e.ker.comap (.fst - .snd) := rel_ext fun v w => by
  rw [rel_graph, rel_inf, rel_comap_snd, mem_range_idem i]
  simp only [Lin.Sub.Rel, mem_comap, mem_ker, Mat.sub_app, Mat.pull_app, Pi.sub_apply, Sum.elim_inl, Sum.elim_inr, map_sub, sub_eq_zero]
  exact ⟨fun h => by simp [← h, idem_apply i], fun h => h.2.trans h.1⟩

def opsOf (P : Class L) : Subring (Op L) :=
  have m (n : ℤ) (f : Mat Unit Unit) (h : ∀ v : Unit → L.M, f.app v () = n • v ()) : P (n : Op L).graph := by
    rw [show (n : Op L).graph = relOfMat f from rel_ext (by simp [unit_fun_eq, h])]; exact P.comap P.bot
  have mul {x y : Op L} (a : P x.graph) (b : P y.graph) : P (x * y).graph := graph_mul ▸ P.relComp a b
  { carrier := {x | P x.graph}
    mul_mem' := mul
    add_mem' := fun a b => by simpa only [Set.mem_ofPred, graph_add] using! P.relComp (P.comap P.bot) (P.relComp (P.relProd a b) (P.comap P.bot))
    one_mem' := by simpa using m 1 1
    zero_mem' := by simpa using m 0 0
    neg_mem' := fun a => by simpa using mul (m (-1) (-1) (by simp)) a }

variable [Ranked L]

theorem Op.rank_add_le (x y : Op L) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := (rk_mono range_add_le).trans (rk_sup_le ..)
theorem Op.rank_le_left (x y : Op L) : ‖x * y‖ ≤ ‖x‖ := rk_mono range_mul_le

theorem Op.rank_le_right (x y : Op L) : ‖x * y‖ ≤ ‖y‖ := by
  simpa only [rk_ker, sub_le_sub_iff_left] using rk_mono (show y.ker ≤ (x * y).ker from fun _ => by simp +contextual)

end

variable {F L L' : Lin} [Tensor F] [Tensor L] [Tensor L'] {ι A R R' : Type} [Finite ι] [Ring A] [OpField R] [OpField R']

instance [Products F] : Rich F := ⟨Products.out.rich⟩

theorem rich_lin_of_rich [Complete L] {N : SubField L} (h : N.Rich) : Rich N.lin := ⟨.of_image N.incl (N.range_incl.symm ▸ h : N.incl.range.Rich)⟩

theorem Op.exists_map [Complete L] (σ : SitedFieldEmbedding L L') {y : Op L'} (h : σ.range y.graph) : ∃ x : Op L, x.map σ.toHom = y := by
  obtain ⟨Γ, -, e⟩ := h
  obtain ⟨x, rfl⟩ := (exists_graph (Γ := Γ)).2 ⟨σ.eq_iff.1 (by simp [e]), σ.eq_iff.1 (by simp [e])⟩
  exact ⟨x, graph_inj.1 (by simpa using e)⟩

namespace Rich
variable [Rich F]

variable (F) in
theorem exists_matrix_units (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ E : ι → ι → Op F, (∀ i j k l, E i j * E k l = if j = k then E i l else 0) ∧ ∑ i, E i i = 1 := by
  obtain ⟨Φ, p, -⟩ := (Inertia.Rich.out (F := F)).packings ι
  choose w r using fun a : F.M => p.packs.target fun _ => a
  change ∀ a, Φ.Rel _ _ at r
  have u {x y} (h : Φ.Rel x y) a : w a = x ↔ a = y () := by simpa [sub_eq_zero, unit_fun_eq] using p.packs.zero_iff ((r a).sub h)
  have inj : Injective w := fun _ b => (u (r b) _).1
  let W := AddMonoidHom.mk' w fun a b => (u ((r a).add (r b)) _).2 rfl
  have unit (i j : ι) : ∃ E : Op F, ∀ a, W (E a) = fun k => if k = i then W a j else 0 := by
    let f : Mat ι ι := .of fun x k => if k = i then x j else 0
    have t a : ∃ y, Φ.Rel (f.app (w a)) y := (p.packs.source _).2 <| mem_pow.2 fun k => by
      have := mem_pow.1 ((p.packs.source _).1 ⟨_, r a⟩) j
      by_cases k = i <;> simp [f, *]
    obtain ⟨E, g⟩ := (exists_graph (Γ := Φ.relComp ((relOfMat f).relComp Φ.relSymm))).2
      ⟨top_unique fun v _ => mem_map_fst.2 ((t (v ())).imp fun y h => by simpa using ⟨_, r (v ()), h⟩), bot_unique fun y h => by
        obtain ⟨x, a, b⟩ : ∃ x, Φ.Rel x 0 ∧ Φ.Rel (f.app x) y := by rw [← relImage_bot, mem_relImage] at h; simpa using h
        exact (p.packs.zero_iff b).1 (by rw [(p.packs.zero_iff a).2 rfl, map_zero])⟩
    refine ⟨E, fun a => (t a).elim fun y h => ((u h _).2 (rel_graph (v := fun _ => a) |>.1 ?_)).trans (Mat.of_app ..)⟩
    rw [g]; simpa using ⟨_, r a, h⟩
  choose E e using unit
  change Injective W at inj
  refine ⟨E, fun i j k l => Op.ext fun a => inj ?_, Op.ext fun a => inj (by ext; simp [e])⟩
  by_cases h : j = k <;> ext <;> simp [e, h]

theorem exists_partialFieldEmb_graph_eq_of_rich [Complete L'] (a : A →+* Op L) (b : A →+* Op L') (k : Op F →+* A) (r : ∀ x, ‖b x‖ = ‖a x‖)
    (e : ∀ (g : Sym) x, a (k (g • x)) = g • a (k x) ∧ b (k (g • x)) = g • b (k x)) (c : ∀ (g : Sym) x, ∃ y, g • a x = a y ∧ g • b x = b y) :
    ∃ σ : PartialFieldEmb (generated a) L', ∀ x, σ (a x).graph = (b x).graph := by
  classical
  obtain ⟨m, h⟩ := exists_matching a b fun {ι κ} _ _ M => by
    obtain ⟨E, m, s⟩ := exists_matrix_units F (Option (κ ⊕ ι))
    obtain ⟨g, p⟩ := exists_apart_copy (E none none) fun k i => (a (M k i), b (M k i))
    replace p k i := apart_prod.1 ((p.symm.apply k).apply i).symm
    have key {L : Lin} [Tensor L] (a : A →+* Op L) (e : ∀ (g : Sym) x, a (k (g • x)) = g • a (k x)) (p : ∀ k i, g • E none none ⫫ a (M k i)) :
        1 - ‖a (flat (fun i j => k (g • E i j)) M)‖ = (Fintype.card κ + 1 + rk (null fun k i => a (M k i))) * ‖a (k (g • E none none))‖ ∧
          ‖a (k (g • E none none))‖ ≠ 0 := by
      let φ := (a.comp k).comp (MulSemiringAction.toRingHom Sym (Op F) g)
      rw [map_flat]
      refine ⟨rank_flat (E := fun i j => φ (E i j)) (fun _ _ _ _ => by simp only [← map_mul, m, apply_ite φ, map_zero])
        (by rw [← map_sum, s, _root_.map_one]) fun j i => ((p j i).of fun _ h => (e ..).symm.trans (congrArg (a ∘ k) h)).symm, fun z => ?_⟩
      have z : φ (E none none) = 0 := let _ := normed (L := L); norm_eq_zero.1 z
      have z i : φ (E i i) = 0 := by rw [show E i i = E i none * E none none * E none i by simp [m], map_mul, map_mul, z]; simp
      simpa [z, ← rk_range] using congrArg (‖φ ·‖) s
    have p₁ := key a (fun g x => (e g x).1) fun k i => (p k i).1
    have p₂ := (key b (fun g x => (e g x).2) fun k i => (p k i).2).1
    simpa [r, p₁.1, p₁.2] using p₂.symm
  obtain ⟨φ, p⟩ := m.exists_pEmb (P := (⊥ : Class L).adjoin fun x => (a x).graph) (Class.adjoin_le.2 ⟨bot_le, fun x => ⟨_, h x⟩⟩)
  have v x : φ.closure (a x).graph = (b x).graph := (φ.closure_apply (Class.adjoin_self _ (fun x => (a x).graph) x)).trans (p (h x))
  choose y c d using c
  have self := Class.span_self ⊥ fun x => (a x).graph
  have l := generated_le_class (x := a) (Class.closed_span ⊥ fun x => (a x).graph) fun g x => c g x ▸ self _
  refine ⟨⟨φ.closure.restrict l, fun g X x => ?_⟩, v⟩
  have s := (Class.Closed.preimage (Class.closed_span ⊥ fun x => (a x).graph) (perm g)).span_le (C := ⊥) (A := fun x => (a x).graph) |>.2
    ⟨bot_le, fun x => by simpa [← c] using self (y g x)⟩
  refine PartialRankEmbedding.ext_span (φ.closure.comp ((perm g).toPartialRankEmbedding _) s) ((perm g).compPEmb φ.closure)
    (fun X h => ((bot_le : ⊥ ≤ PHom.equalizer _ _) h).2) (fun x => ?_) (l x)
  show φ.closure (perm g _) = perm g (φ.closure _)
  rw [v, ← graph_smul, ← graph_smul, c, d, v]

variable [Complete F]

instance : ComplementedLattice (F.Sub ι) := ⟨exists_isCompl_of_richOperatorField Inertia.Rich.out⟩

theorem exists_extension {c : F.Sub (Unit ⊕ Unit)} (d : Disjoint c (.ker .fst)) : ∃ y : Op F, c ≤ y.graph := by
  obtain ⟨Γ, l, h⟩ := d.exists_isCompl
  obtain ⟨y, rfl⟩ := (exists_graph (Γ := Γ)).2 ⟨top_unique fun v _ => by
      obtain ⟨a, m, b, z, e⟩ := mem_sup.1 (h.sup_eq_top.ge (mem_top (x := Sum.elim v 0)))
      exact ⟨a, m, by simpa [mem_bot.1 (mem_comap.1 z), -Mat.pull_app] using (congrArg Mat.fst.app e).trans (Mat.pull_app ..)⟩,
    bot_unique fun w m => unit_fun_eq.2 (by simpa using congrFun (h.inf_eq_bot.le (mem_inf.2 ⟨mem_comap.1 m, by simp [unit_fun_eq]⟩)) (.inr ()))⟩
  exact ⟨y, l⟩

theorem regular (x : Op F) : ∃ y, x * y * x = x := by
  obtain ⟨c, d, s⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_left : x.graph.relSymm ⊓ .ker .fst ≤ _)
  obtain ⟨y, l⟩ := exists_extension (c := c) (by rw [disjoint_iff, ← d.eq_bot, inf_right_comm, inf_eq_right.2 (le_sup_right.trans s.le)])
  refine ⟨y, Op.ext fun a => ?_⟩
  obtain ⟨u, ⟨-, z⟩, v, m, e⟩ := mem_sup.1 (s.ge (x := Sum.elim (fun _ => x a) fun _ => a) (rel_relSymm.2 (rel_graph.2 rfl)))
  have p := mem_iff_rel.1 (l m); have q := mem_iff_rel.1 ((le_sup_right.trans s.le) m)
  have z : u (.inl ()) = 0 := by simpa [unit_fun_eq] using (z : u ∈ (Lin.Sub.ker .fst : F.Sub (Unit ⊕ Unit)))
  have e : v (.inl ()) = x a := by simpa [z] using congrFun e (.inl ())
  simp only [rel_graph, rel_relSymm, e] at p q; simp [p, q]

theorem mem_of_graphs {P : Class F} (h : ∀ x : Op F, P x.graph) (X : F.Sub ι) : P X := by
  have := Fintype.ofFinite ι
  obtain ⟨Y, c⟩ := exists_isCompl X
  obtain ⟨A, a⟩ := exists_matrix (Γ := Y.comap .snd ⊓ X.comap (.fst - .snd))
    (fun v => by simpa [Lin.Sub.Rel, Pi.sub_def] using mem_sup_iff_sub.1 (c.symm.sup_eq_top.ge (mem_top (x := v))))
    fun w k => c.symm.inf_eq_bot.le (by simpa [Lin.Sub.Rel, Pi.sub_def] using k)
  rw [show X = null A by ext v; simpa [Lin.Sub.Rel, Pi.sub_def] using a v 0]
  exact null_mem fun _ _ => h _

theorem fEmb_ext {σ τ : SitedFieldEmbedding F L} (h : ∀ x : Op F, σ x.graph = τ x.graph) : σ = τ :=
  SitedFieldEmbedding.ext fun _ _ => mem_of_graphs (P := (SubField.equalizer σ τ).toClass) h

theorem le_of_graphs [Complete L] {N N' : SubField L} (h : N.Rich) (l : ∀ x : Op L, N x.graph → N' x.graph) : N ≤ N' := fun _ _ _ m => by
  have := rich_lin_of_rich h
  obtain ⟨X, rfl⟩ := N.exists_incl m
  exact mem_of_graphs (P := (N'.preimage N.incl).toClass) (fun x => by simpa using l (x.map N.incl.toHom)) X

end Rich

def _root_.GaussianFoundations.Galois.SubField.ops (N : SubField (lin R)) : Subring R := (opsOf N.toClass).comap (toOp R).toRingHom

def _root_.GaussianFoundations.Galois.SitedFieldEmbedding.ops (φ : SitedFieldEmbedding F (lin R)) : Op F →+* R := (ofOp R).toRingHom.comp (mapHom φ.toHom)

variable {N : SubField (lin R)} {φ : SitedFieldEmbedding F (lin R)} {x : Op F} {y z : R}

theorem mem_ops : y ∈ N.ops ↔ N (toOp R y).graph := .rfl
theorem toOp_ops : toOp R (φ.ops x) = x.map φ.toHom := toOp_ofOp _
theorem graph_ops : (toOp R (φ.ops x)).graph = φ x.graph := by simp [toOp_ops]
theorem ops_eq_iff : φ.ops x = y ↔ φ x.graph = (toOp R y).graph := by rw [← graph_ops, Op.graph_inj, (toOp R).injective.eq_iff]
theorem ops_injective : Injective φ.ops := fun _ _ h => by simpa [graph_ops] using ops_eq_iff.1 h
@[simp] theorem rank_ops : ‖φ.ops x‖ = ‖x‖ := by rw [← (toOp R).rank_map, toOp_ops]; simp [← rk_range]
@[simp] theorem ops_smul (g : Sym) : φ.ops (g • x) = g • φ.ops x := ops_eq_iff.2 (by simp [graph_ops])
@[simp] theorem ops_comp (σ : R →ₒ R') : (σ.toLin.comp φ).ops x = σ (φ.ops x) := ops_eq_iff.2 (by rw [SitedFieldEmbedding.comp_apply, ← graph_ops, σ.toLin_graph])

theorem mem_range_ops [Complete F] : y ∈ φ.range.ops ↔ ∃ x, φ.ops x = y :=
  ⟨fun h => (exists_map φ h).imp fun _ e => (toOp R).injective (toOp_ops.trans e), fun ⟨_, e⟩ => ⟨_, trivial, ops_eq_iff.1 e⟩⟩

theorem isClosed_ops (N : SubField (lin R)) : IsClosed (N.ops : Set R) := (N.closed _).preimage (continuous_graph.comp (toOp R).continuous)

theorem inverse_mem_ops (m : y ∈ N.ops) (h : y * z = 1) (k : z * y = 1) : z ∈ N.ops := by
  rw [mem_ops, graph_of_inverse (x := toOp R y) (by rw [← map_mul, h, _root_.map_one]) (by rw [← map_mul, k, _root_.map_one])]; exact N.comap m

end GaussianFoundations.Laurent
