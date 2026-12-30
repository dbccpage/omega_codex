import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.MiddleFibre
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.RationalForms
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.SingleFibre
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.TwinSeparation

noncomputable section

namespace SteinbergForms.Canonical.Model.Const

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filling Filter _root_.SteinbergForms.Cover _root_.SteinbergForms.Canonical.Labels
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {Γ P : Type} [Group Γ] {G : DimGroup}
  [MulAction G P] {X : Variety K G P} {T : Y.Toric Γ} {var : X.Var} {φ : Mapped T var} {k k₀ : SubField K} {A : Y.Pt → K.Sub ι} {Z : Y.Pt → Bool}

def sides (Z : Y.Pt → Bool) : Set (Set Y.Pt) := .range fun p => {y | Z y = p}

theorem mem_emb {A : K.Sub ι} (m : var.field A) : ((exprs X φ.pt).closure Y.gauss.mean).Mem (φ.emb · A) := by
  refine ⟨(exists_on A).imp fun _ h => ⟨h.1, fun y => (φ.emb y).on m h.2⟩, fun ε p => ?_⟩
  obtain ⟨_, N, ψ, R, t, c, d⟩ := var.exists_expr_fits m univ_mem p
  refine ⟨_, ⟨_, inferInstance, fun i => ⟨_, N i, ψ i, (t i).2.1, rfl⟩, R, rfl⟩, Weight.le_const _ fun y => ?_⟩
  have b := var.field_block (t · |>.1) ψ
  rw [← (φ.emb y).dist_eq m (var.field.relImage (var.const_le c) b), PHom.map_relImage _ (var.const_le c) b, dist_comm, Frame.block,
    PHom.map_pi _ fun i => var.field_K (t i).1 _] at d
  simpa only [← φ.emb_K (φ.generic y) (t _).1, φ.emb_const y c] using! d.le

theorem PiecewiseExpression.tells (F : Framed Y X φ.pt) (dim : G.m + 1 = n) (sep : ∀ p, (exprs X φ.pt).Separates Y.gauss.mean {y | Z y = p}) (a : PiecewiseExpression φ k (sides Z) A) :
    (Framed.target Y X φ.pt dim).Tells A := by
  classical
  refine FunctionFieldWithConstants.Mem.tells (𝓐 := (exprs X φ.pt).closure Y.gauss.mean) ?_ fun h => FunctionFieldWithConstants.Mem.isFun ⟨h.1, fun ε p => (h.2 ε p).imp fun _ => And.imp_left ?_⟩
  · have sep p : ((exprs X φ.pt).closure Y.gauss.mean).Separates Y.gauss.mean {y | Z y = p} := fun θ t ε e =>
      (sep p θ t ε e).imp fun _ => And.imp_left fun ⟨κ, f, A, m, e⟩ => ⟨κ, f, A, m.closure _, e⟩
    induction a with
    | of a =>
      refine FunctionFieldWithConstants.Mem.piecewise ?_
      induction a
      exacts [FunctionFieldWithConstants.const _ _, mem_emb ‹_›, FunctionFieldWithConstants.inf _ ‹_› ‹_›, FunctionFieldWithConstants.map _ _ ‹_›, FunctionFieldWithConstants.comap _ _ ‹_›]
    | ite m =>
      obtain ⟨p, rfl⟩ := m
      convert FunctionFieldWithConstants.piecewise_ite (sep p) (by simpa [Set.compl_def, Bool.eq_not_iff] using sep !p) (FunctionFieldWithConstants.const _ _) (FunctionFieldWithConstants.const _ _); assumption
    | inf _ _ a b => exact FunctionFieldWithConstants.inf _ a b
    | map f _ a => exact FunctionFieldWithConstants.map _ f a
    | comap f _ a => exact FunctionFieldWithConstants.comap _ f a
  rintro ⟨κ, _, B, R, rfl⟩
  exact ⟨κ, ‹_›, fun k => ⟨B k, let ⟨N, ψ, f, e⟩ := (B k).2; ⟨Framed.stalk N, ψ, ⟨⟨N, ⟨X.subset_full f.mem, F.algebraic f.mem⟩, rfl⟩, f.small, f.wide⟩, e⟩⟩, R, rfl⟩

theorem side_mem (h : φ.Contains k k₀) (σ) {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {V : ValuedPow 𝒰 1 K} {v : SteinbergRankThree.Limit.Scaled V} (L : (constant Y v).Limit) (p) :
    (if L.side (fun _ => Z) · = p then 1 else 0) ∈ ring L (nearly (sides Z) h σ) := by
  refine ⟨0, fun _ => (if Z · = p then 1 else 0), .of_forall fun _ => by beta_reduce; split_ifs; exacts [.one, .zero], .of_forall fun x => ?_,
    Nearly.seq _ fun _ => ⟨open Classical in fun _ y => if y ∈ {y | Z y = p} then Lin.Map.graph 1 else Lin.Map.graph 0,
      by convert PiecewiseExpression.ite (φ := φ) (𝒮 := sides Z) ⟨p, rfl⟩ (Class.HasMap.one (P := k.toClass)) (Class.HasMap.zero (P := k.toClass)),
      fun _ => Y.gauss.mean.le_const fun y => by by_cases e : Z y = p <;> simp [e]⟩⟩
  have e : ∀ᶠ i in 𝒰, Z (L.pt x i) = L.side (fun _ => Z) x := by
    cases h : L.side (fun _ => Z) x <;> simpa [Sequence.Limit.side, Ultrafilter.frequently_iff_eventually] using h
  have g : Goes V (fun _ => if L.side (fun _ => Z) x = p then 1 else 0) (if L.side (fun _ => Z) x = p then 1 else 0) := by split_ifs; exacts [.one, .zero]
  obtain ⟨t, l⟩ := g.le
  exact Canonical.Limit.tends_of_rank g (Canonical.Limit.tame (t := t) ((e.and l).mono fun _ h => by simpa only [h.1] using h.2))
    (tendsto_const_nhds.congr' (e.mono fun _ e => by simp [e]))

end SteinbergForms.Canonical.Model.Const
