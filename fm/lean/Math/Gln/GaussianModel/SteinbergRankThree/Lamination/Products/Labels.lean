import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Mixtures
import Gln.GaussianModel.SteinbergRankThree.Labels.Jets.CauchyBounds

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Function Set Matrix
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P]

theorem _root_.SteinbergRankThree.IsTame.mixes {R : Chart fun i => Jet P (σ.N i)} {S} {c : P → Bop K} (h : IsTame R S c) (ρ) :
    Mixes R S (fun i => (fun f z => jetMul (σ.N i) z f) '' Integral ⊥ (region P ρ)) c := fun _ _ _ R' d _ z Λ s k l => by
  refine h.spanned R' d z ρ k (.of_forall ?_) (l.mono (.of_forall fun i v m => ⟨_, ⟨1, one_mem _, rfl⟩, v, m, by simp⟩))
  rintro i f a _ ⟨_, ⟨g, b, rfl⟩, v, m, rfl⟩
  exact ⟨_, ⟨_, mul_mem a b, rfl⟩, v, m, by simp [← mul_kronecker_mul, Pi.mul_def, jetMul_mul a.1 b.1]⟩

variable [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]

namespace Cuts

variable (L : Cuts K P H)

def allSites : Set Site := L.sites ∪ L.chart.sites

theorem countable_allSites : L.allSites.Countable := L.countable.union (Finset.countable_toSet _)

theorem cut_on_allSites (Z) : (L.cut Z).On L.allSites := (L.on_cut Z).mono subset_union_left

structure Part where
  op : Bop K
  sites : Set Site
  countable : sites.Countable
  disjoint : Disjoint L.allSites sites
  on_op : op.On sites
  idem : op * op = op
  norm_le : ‖op‖ ≤ 1
  rank_pos : 0 < op.rank

theorem Part.mul_mul {L : Cuts K P H} (e : L.Part) {y : Bop K} (o : y.On L.allSites) (x) : x * e.op * (y * e.op) = x * y * e.op := by
  rw [(o.commute e.on_op e.disjoint).symm.mul_mul_mul_comm, e.idem]

end Cuts

namespace Label

def of [IsFoliation P Γ H] {Z₀ : Set H} (L : Labelling P K Γ Z₀) (o : IsOpen Z₀) (b : IsCompact (closure Z₀)) (n : Z₀.Nonempty) : Label K P Γ H :=
  haveI t := IsFoliation.transversal (P := P) (Γ := Γ) (H := H)
  haveI a := (IsFoliation.leafAction (P := P) (Γ := Γ) (H := H)).isFn
  haveI := IsFoliation.openPos (P := P) (Γ := Γ) (H := H)
  haveI := t.borel; haveI := t.finite
  haveI p : 0 < volume.real Z₀ := ENNReal.toReal_pos (o.measure_ne_zero _ n) (measure_ne_top_of_subset subset_closure b.measure_ne_top)
  haveI e (γ : Γ) (z : P) : (ordOp K L.chart fun i => jetPull (σ.N i) (γ⁻¹ • ·) (γ • z)) *
      ((ordOp K L.chart fun i => jetPull (σ.N i) (γ • ·) z) * L.move γ z) = L.move γ z := by
    have h (n) := jetPull_inverse (n := n) (z := γ • z) (a γ⁻¹) (a γ) (by simp)
    rw [inv_smul_smul] at h
    simp only [← mul_assoc, ← ordOp_mul _ (ordinary_jetPull (a _) _) (ordinary_jetPull (a _) _), h, L.chart_one, one_mul]
  { Idx i := Jet P (σ.N i)
    deg _ := .subtype _
    deg_lt _ u v := (u.1.le_degree v).trans_lt u.2
    exists_deg _ d l := ⟨⟨d, l⟩, rfl⟩
    chart := L.chart
    chart_one := L.chart_one
    window := Z₀
    isOpen_window := o
    bounded := b
    nonempty := n
    sites := L.sites
    countable := L.countable
    disjoint := L.disjoint
    cut := L.cut
    cut_window := by
      rw [← union_compl_self Z₀, L.isCut.union o.measurableSet o.measurableSet.compl disjoint_compl_right, left_eq_add, ← Bop.rank_eq_zero,
        L.isCut.rank_eq o.measurableSet.compl]
      simp [Measure.real, ProbabilityTheory.cond_apply o.measurableSet]
    cut_inter := L.isCut.inter
    cut_union := L.isCut.union
    on_cut := L.on_cut
    norm_cut := L.norm_cut
    unit := (Fintype.card (Var P)).factorial / volume.real Z₀
    unit_pos := div_pos (by positivity) p
    rank_cut m := by
      refine (((SteinbergRankThree.tendsto_card_jet (P := P)).comp σ.tendsto_N).const_mul _).mono_right (congrArg 𝓝 ?_).le
      rw [L.isCut.rank_eq m, measureReal_def (ProbabilityTheory.cond ..), ProbabilityTheory.cond_apply o.measurableSet, inter_comm]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def]; field_simp
    move := L.move
    on_move γ z := e γ z ▸ ((on_ordOp ..).mono subset_union_right).mul ((L.tame γ).on z)
    move_one z := (L.move_one z).trans L.isCut.univ.symm
    move_cut := L.move_cut
    move_mul := L.move_mul
    cut_move := by simp [L.isCut.univ]
    tame γ R := by
      have h := ((L.tame γ).mixes R).ord_mul fun z => ordinary_jetPull (a γ⁻¹) (γ • z)
      simp only [e] at h
      refine h.mono le_rfl ?_
      rintro i _ ⟨_, ⟨f, m, rfl⟩, rfl⟩
      refine ⟨f, m, fun 𝕜 g k z => ?_⟩
      have e := jetPull_mulVec (n := σ.N i) (z := γ • z) (a γ⁻¹) ((m.1.mono bot_le).mul k)
      rwa [inv_smul_smul, ← jetMul_mulVec m.1 k, mulVec_mulVec] at e }

variable (L : Label K P Γ H)

abbrev shrink (e : L.Part) : Label K P Γ H :=
  { L with
    sites := L.sites ∪ e.sites
    countable := L.countable.union e.countable
    disjoint := L.disjoint.union_left (e.disjoint.mono_left subset_union_right).symm
    cut Z := L.cut Z * e.op
    cut_window := by rw [L.cut_window]
    cut_inter m m' := by rw [e.mul_mul (L.cut_on_allSites _), L.cut_inter m m']
    cut_union m m' d := by rw [L.cut_union m m' d, add_mul]
    on_cut Z := ((L.on_cut Z).mono subset_union_left).mul (e.on_op.mono subset_union_right)
    norm_cut Z := (norm_mul_le_of_le (L.norm_cut Z) e.norm_le).trans_eq (one_mul 1)
    unit := L.unit * e.op.rank
    unit_pos := mul_pos L.unit_pos e.rank_pos
    rank_cut m := by rw [(L.cut_on_allSites _).rank_mul e.on_op e.disjoint]; exact ((L.rank_cut m).mul_const _).congr fun _ => by ring
    move γ z := L.move γ z * e.op
    on_move γ z := ((L.on_move γ z).mono (by grind)).mul (e.on_op.mono (by grind))
    move_one z := by rw [L.move_one]
    move_cut γ z Z m := by rw [e.mul_mul (L.cut_on_allSites _), e.mul_mul (L.on_move ..), L.move_cut _ _ m]
    move_mul γ δ z := by rw [e.mul_mul (L.cut_on_allSites _), e.mul_mul (L.on_move ..), L.move_mul]
    cut_move γ z := by rw [e.mul_mul (L.on_move ..), L.cut_move]
    tame γ R := (L.tame γ R).mul_const e.on_op (e.disjoint.mono_left subset_union_right).symm e.norm_le }

def copy (g : Equiv.Perm Site) : Label K P Γ H :=
  { L with
    chart := L.chart.move g
    chart_one := by rw [← perm_ordOp, L.chart_one, smul_one]
    sites := g '' L.sites
    countable := L.countable.image g
    disjoint := by simpa using (disjoint_image_iff g.injective).2 L.disjoint
    cut Z := g • L.cut Z
    cut_window := by rw [L.cut_window]
    cut_inter m m' := by rw [L.cut_inter m m', smul_mul']
    cut_union m m' d := by rw [L.cut_union m m' d, smul_add]
    on_cut Z := (L.on_cut Z).perm g
    norm_cut Z := by simpa using L.norm_cut Z
    rank_cut m := by simpa using L.rank_cut m
    move γ z := g • L.move γ z
    on_move γ z := by simpa [image_union] using (L.on_move γ z).perm g
    move_one z := by rw [L.move_one]
    move_cut γ z Z m := by simp only [← smul_mul', L.move_cut _ _ m]
    move_mul γ δ z := by simp only [← smul_mul', L.move_mul]
    cut_move γ z := by simp only [← smul_mul', L.cut_move]
    tame γ R := (L.tame γ R).perm g }

theorem in_copy (g : Equiv.Perm Site) {Λ} {s : P → Bop K} : (L.copy g).In Λ (fun z => g • s z) ↔ L.In Λ s :=
  forall₄_congr fun A (q : P → ∀ i, Matrix (L.Idx i) (L.Idx i) Cl) _ _ => by
    conv_rhs => rw [← Bop.norm_perm g]; simp only [Finset.smul_sum, smul_mul', perm_ordOp]
    rfl

def copyFun (g : Equiv.Perm Site) : L.Fun ≃+ (L.copy g).Fun where
  toFun s := ⟨fun z => g • s z, s.2.imp fun _ h R => (h R).imp fun _ => (L.in_copy g).2⟩
  invFun s := ⟨fun z => g⁻¹ • s z, s.2.imp fun _ h R => (h R).imp fun _ h => (L.in_copy g).1 (by simp only [smul_inv_smul]; exact h)⟩
  left_inv _ := DFunLike.ext _ _ fun _ => inv_smul_smul ..
  right_inv _ := DFunLike.ext _ _ fun _ => smul_inv_smul ..
  map_add' _ _ := DFunLike.ext _ _ fun _ => smul_add g ..

end Label

end SteinbergRankThree.Lam
