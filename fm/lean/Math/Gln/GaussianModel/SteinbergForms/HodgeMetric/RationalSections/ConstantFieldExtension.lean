import Gln.GaussianModel.SteinbergForms.HodgeMetric.Monomials.Defs
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.NearlyRationalLattices

noncomputable section

namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Lin.Sub Frac
open SteinbergRankThree (Bop)
open HodgeMetricFramesVote (Approx)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)]
  {Γ P ι : Type} [Group Γ] [Finite ι] {G : DimGroup} [MulAction G P] {V : Variety K G P} {T : Y.Toric Γ} {v : V.Var} {k k₀ : SubField K}

theorem Frac.exists_hasGraph {A : ℕ → Y.Pt → K.Sub (Unit ⊕ Unit)} {ε : ℕ → ℝ} (h : ∀ i, Approx Y {Y.gauss.mean} (A i)) (p : ∀ i, 0 < ε i) (bd : Bdd ε) (z : ultrafilterLimitMean 𝒰 ε = 0)
    (l : ∀ᶠ i in 𝒰, (Y.gauss.mean fun y => |rk (A i y) - 1|) ≤ ε i ∧ (Y.gauss.mean fun y => 1 - rk ((A i y).map .fst)) ≤ ε i) :
    ∃ x : Frac Y 𝒰, (val x).HasGraph A := by
  choose x d using fun i => (h i).exists_col (p i)
  have near : Near 𝒰 (fun _ => Y.gauss.mean) (fun i y => ratio ((x i (.inl ())).1 y) ((x i (.inr ())).1 y)) A := by
    have q (i y) : (HodgeMetricFramesVote.col (x i · |>.1) y).range = ratio ((x i (.inl ())).1 y) ((x i (.inr ())).1 y) := congrArg Lin.Map.range (by ext _ (_ | _) <;> simp)
    simp only [q] at d
    exact ⟨(joint_le 𝒰 _ (by exact l.mono fun i l => (d i).trans (add_le_add l.1 le_rfl)) (g := fun i => ε i + 3 * ε i)).trans (by simp [z])⟩
  have u : IsUnit (of 𝒰 (x · (.inl ()))) := by
    have a := (near.map .fst).rk_eq
    have b := joint_le 𝒰 (fun _ => Y.gauss.mean) (f := fun p => 1 - rk ((A p.1 p.2).map .fst)) (l.mono fun _ => And.right)
    simp only [ratio_fst] at a
    rw [isUnit_iff_norm, norm_def, val_of, Rand.of_apply, Rand.norm_mk, a]; simpa [z] using b
  exact ⟨of 𝒰 (x · (.inr ())) * (of 𝒰 (x · (.inl ())))⁻¹, (hasGraph_iff u (by rw [mul_assoc, inv_mul u, mul_one])).2 near⟩

namespace Mapped
variable (φ : Mapped T v)

structure Contains (k k₀ : SubField K) : Prop extends Rational.Ground k k₀ where
  const : v.const ≤ k
  kernel {M} (y ψ) : M ∈ v.frames → k (M.K (φ.pt y) ψ)

inductive Formula (k : SubField K) : ∀ {ι : Type} [Finite ι], (Y.Pt → K.Sub ι) → Prop
  | const {ι : Type} [Finite ι] {X : K.Sub ι} : k X → Formula k fun _ => X
  | emb {ι : Type} [Finite ι] {X : K.Sub ι} : v.field X → Formula k (φ.emb · X)
  | inf {ι : Type} [Finite ι] {A B : Y.Pt → K.Sub ι} : Formula k A → Formula k B → Formula k fun y => A y ⊓ B y
  | map {ι κ : Type} [Finite ι] [Finite κ] {A : Y.Pt → K.Sub ι} (f : Mat ι κ) : Formula k A → Formula k fun y => (A y).map f
  | comap {ι κ : Type} [Finite ι] [Finite κ] {A : Y.Pt → K.Sub ι} (f : Mat κ ι) : Formula k A → Formula k fun y => (A y).comap f

variable {φ} {A : Y.Pt → K.Sub ι}

theorem Contains.emb_mem (h : φ.Contains k k₀) (y) {X : K.Sub ι} (x : v.field X) : k (φ.emb y X) := (k.closed ι).closure_subset <| Metric.mem_closure_iff.2 fun ε p => by
  obtain ⟨_, a, -⟩ := v.exists_values x (on_univ X)
  obtain ⟨_, F, ψ, R, m, c, d, -⟩ := v.exists_expr_values a p
  have b := v.field_block (m · |>.1) ψ
  rw [← (φ.emb y).dist_eq x (v.field.relImage (v.const_le c) b), PHom.map_relImage _ (v.const_le c) b, φ.emb_const y c] at d
  refine ⟨_, k.relImage (h.const c) ?_, d⟩
  simpa [Frame.block, v.field_K, φ.emb_K (φ.generic y), m] using k.pi fun i => h.kernel y (ψ i) (m i).1

theorem Formula.mem (a : φ.Formula k A) (h : φ.Contains k k₀) (y) : k (A y) := by
  induction a with
  | const x => exact x
  | emb x => exact h.emb_mem y x
  | inf _ _ a b => exact k.inf a b
  | map _ _ a => exact k.map a
  | comap _ _ a => exact k.comap a

theorem Formula.approx (a : φ.Formula k A) : Approx Y φ.good A := by
  induction a with
  | @const ι _ X _ => cases nonempty_fintype ι; exact .const' X
  | emb x => exact φ.approx x
  | inf _ _ a b => exact a.inf b
  | @map ι κ _ _ _ f _ a => cases nonempty_fintype ι; cases nonempty_fintype κ; exact a.map f
  | @comap ι κ _ _ _ f _ a => cases nonempty_fintype ι; cases nonempty_fintype κ; exact a.comap f

protected theorem Formula.perm (a : φ.Formula k A) (g) : φ.Formula k fun y => perm g (A y) := by
  induction a with
  | const x => exact .const (k.perm_mem g x)
  | emb x => simpa only [(φ.emb _).map_perm g x] using Formula.emb (φ := φ) (v.field.perm_mem g x)
  | inf _ _ a b => simpa only [Hom.map_inf] using a.inf b
  | map f _ a => simpa only [Hom.map_map] using a.map f
  | comap f _ a => simpa only [Hom.map_comap] using a.comap f

variable (φ 𝒰 k) in
def IsOver (x : Frac Y 𝒰) : Prop := ∃ A, (∀ i, φ.Formula k (A i)) ∧ (val x).HasGraph A

theorem IsOver.mul_add {x y : Frac Y 𝒰} : φ.IsOver 𝒰 k x → φ.IsOver 𝒰 k y → φ.IsOver 𝒰 k (x * y) ∧ φ.IsOver 𝒰 k (x + y) := fun ⟨_, a, p⟩ ⟨_, b, q⟩ => by
  refine ⟨⟨_, fun i => ?_, (p.mul_add q).1⟩, _, fun i => ?_, (p.mul_add q).2⟩ <;> simp only [addRel, relComp, relSymm, reindex, relProd] <;>
    repeat' with_reducible first | exact a i | exact b i | apply Formula.map | apply Formula.comap | apply Formula.inf
  all_goals exact .const (by rw [← Lin.Map.graph_ofMat]; exact Class.HasMap.ofMat _)

theorem isOver_of_rational {x} : x ∈ φ.rational 𝒰 → φ.IsOver 𝒰 k x := by
  rintro ⟨⟨f, X, _, h, e⟩, rfl⟩; exact ⟨_, fun i => .emb (h i), φ.dominant.hasGraph h e⟩

variable (φ 𝒰 k)

def rationalOver : Subring (Frac Y 𝒰) where
  carrier := {x | φ.IsOver 𝒰 k x}
  zero_mem' := isOver_of_rational (zero_mem _)
  one_mem' := isOver_of_rational (one_mem _)
  neg_mem' h := by simpa using ((isOver_of_rational (neg_mem (one_mem _))).mul_add h).1
  add_mem' h k := (h.mul_add k).2
  mul_mem' h k := (h.mul_add k).1

theorem const_mem_rationalOver {c : ℕ → Bop K} (h : ∀ i, k (Bop.val (c i)).graph) : const Y 𝒰 c ∈ φ.rationalOver 𝒰 k :=
  ⟨_, fun i => .const (h i), by rw [val_const]; exact Rand.hasGraph_mk.2 .rfl⟩

theorem isRationals : φ.IsRationals (φ.rationalOver 𝒰 k) where
  le _ := isOver_of_rational
  inv := by
    rintro x ⟨A, a, h⟩ u
    obtain ⟨c, f, w, e⟩ := x.exists_denom
    refine ⟨_, fun i => (a i).comap (.pull Sum.swap), (hasGraph_iff (e ▸ u.mul w) (f := c) (by rw [← e, ← mul_assoc, inv_mul u, one_mul])).2 ?_⟩
    convert ((hasGraph_iff w e).1 h).comap (.pull Sum.swap) using 3
    ext; simp [ratio, funext_iff, and_comm]
  smul g := by
    rintro x ⟨A, a, h⟩
    obtain ⟨c, f, u, e⟩ := x.exists_denom
    exact ⟨_, fun i => (a i).perm g, (hasGraph_iff (c := g • c) (f := g • f) (by simpa [← smul_of]) (by simp [← smul_of, ← e])).2
      (((hasGraph_iff u e).1 h).of_le fun i y => by simp [ratio_smul])⟩
  diag {x} h := by
    choose A a h using h
    let d (k) (p : ℕ × Y.Pt) := dist (Bop.val ((val (x k)).out p.1 p.2)).graph (A k p.1 p.2) / 2
    filter_upwards [diag_out x, slow_joint (fun _ => Y.gauss.mean) d fun k p => ⟨by positivity, div_le_one_of_le₀ ((dist_le_card ..).trans (by simp)) two_pos.le⟩] with κ e t
    refine ⟨fun i => A (κ i) i, fun _ => a _ _, e ▸ Rand.hasGraph_mk.2 ⟨?_⟩⟩
    simp only [d, Weight.div_const] at t
    linarith [le_of_tendsto' t fun i => div_nonpos_of_nonpos_of_nonneg (h (κ i)).le two_pos.le]

end Mapped
end SteinbergForms.Cover
