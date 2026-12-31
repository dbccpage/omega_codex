import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.LargePrime.WideFrame
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Line

noncomputable section
namespace RankTwoForms.Integers.Jensen.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Frobenius Legs.Exact Polynomial Filter
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q Q' : Width τ}

def powers (Ψ : Frame W Q) (e : ∀ n, Fin (Q n) → ℕ) (l : Fld) : L.Map Unit Unit := act W Ψ.chart fun n => .diagonal fun u => l ^ e n u

def Low (e : ∀ n, Fin (Q n) → ℕ) : Prop := ∃ N, Short N ∧ ∀ n u, e n u ≤ N n

theorem low_fin [Q.Linear] (e : ∀ n, Fin (Q' n) → Fin (Q n)) : Low fun n u => e n u := ⟨Q, Width.Linear.short, fun _ _ => Fin.is_le'⟩

theorem Low.admissible {e : ∀ n, Fin (Q n) → ℕ} : Low e → ∀ l : Fld, Adic.Admissible fun n => Matrix.diagonal fun u => l ^ e n u
  | ⟨_, s, h⟩, l => Digits.ite (Digits.pow l (e := fun n u _ => e n u) s fun n u _ => h n u)

theorem powers_mul (Ψ : Frame W Q) {e e'} (h : Low e) (h' : Low e') (l l') :
    powers Ψ e l * powers Ψ e' l' = act W Ψ.chart fun n => .diagonal fun u => l ^ e n u * l' ^ e' n u := by
  simpa [powers] using (op_mul _ Ψ.chart (h.admissible l) (h'.admissible l')).symm

variable [Sheaves L] [Places L] (F : Points.Far W) [F.Principal] [Countable F.I] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

def Val (f : F.I → L.Map ι κ) (g : F.K.Res.Map ι κ) : Prop := ValuedField.red (F.limit.lim fun i => (f i).graph) = g.graph

namespace Val
variable {F} {f f' : F.I → L.Map ι κ} {g g' : F.K.Res.Map ι κ}

theorem iff : Val F f g ↔ ValuedField.red.comp F.limit.point (ultralimitMap F.𝒰 f).graph = g.graph := by rw [← ultralimit_graph]; rfl

theorem reduces : Val F f g ↔ Reduction.Reduces (ValuedField.red.comp F.limit.point).toSpec (ultralimitMap F.𝒰 f) g := iff.trans
  ⟨fun h => ⟨_, fun _ _ => Lin.Map.rel_graph, fun _ _ => h ▸ Lin.Map.rel_graph⟩,
    fun r => Lin.Sub.rel_ext fun x y => (r.rel_iff (fun _ _ => Lin.Map.rel_graph) x y).trans Lin.Map.rel_graph.symm⟩

theorem comp {f' : F.I → L.Map μ ι} {g'} (h : Val F f g) (k : Val F f' g') : Val F (fun i => (f i).comp (f' i)) (g.comp g') := by
  simp only [reduces, ultralimitMap_comp] at *; exact h.comp k

theorem mul {f f' : F.I → L.Map ι ι} {g g'} (h : Val F f g) (k : Val F f' g') : Val F (fun i => f i * f' i) (g * g') := h.comp k

theorem mat (a : Mat ι κ) : Val F (fun _ => .ofMat a) (.ofMat a) := by rw [reduces, ultralimitMap_ofMat]; exact .mat a

theorem one : Val F (fun _ => (1 : L.Map ι ι)) 1 := by simpa only [Lin.Map.ofMat_one] using mat (F := F) (1 : Mat ι ι)

theorem unique (h : Val F f g) (k : Val F f' g') (e : ∀ᶠ i in F.𝒰, f i = f' i) : g = g' :=
  Lin.Map.graph_injective (h.symm.trans ((congrArg _ (F.limit.lim_congr (e.mono fun _ => congrArg _))).trans k))

theorem lies (h : Val F f g) {S} (k : ∀ i, On S (f i).graph) : On S g.graph := by rw [← h]; exact ValuedField.red.on (F.limit.on_lim (.of_forall k))

protected theorem column {κ : Type} [Fintype κ] {f : F.I → κ → L.Map Unit Unit} {g : κ → _} (h : ∀ k, Val F (f · k) (g k)) : Val F (fun i => column (f i)) (column g) := by
  rw [iff, ← spec_column fun k => iff.1 (h k)]; simp only [column, ultralimitMap_comp, ultralimitMap_ofMat, Orbits.ultralimitMap_tuple]

theorem sum {κ : Type} [Fintype κ] {f : F.I → κ → L.Map Unit Unit} {g : κ → _} (h : ∀ k, Val F (f · k) (g k)) : Val F (fun i => ∑ k, f i k) (∑ k, g k) := by
  have sum {L : Lin} (e : κ → L.Map Unit Unit) : ∑ k, e k = (Lin.Map.ofMat (.of fun x _ => ∑ k, x k)).comp (column e) := by ext; simp
  simp only [sum]; exact (mat _).comp (.column h)

end Val

theorem exists_val (Ψ : Frame W Q) {a : F.I → ∀ n, Matrix _ _ Qbar} (h : Entries F.Integral fun i => a i.1 i.2) : ∃ g, Val F (fun i => Ψ.act (a i)) g :=
  let ⟨𝒜, l, _⟩ := F.exists_isLimit (F.width Q).poly (fun _ => Ψ) fun _ => rfl
  ⟨_, (congrArg _ (l.act h).symm).trans (𝒜.red_act h)⟩

def IsUnitAt (l : F.I → Fld) : Prop := (∀ᶠ i in F.𝒰, l i ≠ 0) ∧ (fun i => datum.emb (l i)) ∈ F.integralSequences ∧ (fun i => datum.emb (l i)⁻¹) ∈ F.integralSequences

omit [Countable F.I] in
theorem isUnitAt_const {l : Fld} (h : l ≠ 0) : IsUnitAt F fun _ => l := ⟨.of_forall fun _ => h, F.const_mem _, F.const_mem _⟩

theorem powers_const (l : Qbar) : Powers F.Integral l := fun _ => F.integral_pow (F.const_mem l)

theorem exists_unit (Ψ : Frame W Q) {e} (h : Low e) {l} (unit : IsUnitAt F l) :
    ∃ u : (F.K.Res.Map Unit Unit)ˣ, Val F (fun i => powers Ψ e (l i)) u.1 ∧ ∀ Y, On Ψ.sitesᶜ Y → u.1.preimage Y = Y := by
  have val {l : F.I → Fld} (int : (fun i => datum.emb (l i)) ∈ F.integralSequences) : ∃ g, Val F (fun i => powers Ψ e (l i)) g := by
    simp only [powers, ← frame_act Ψ (h.admissible _)]
    obtain ⟨N, ⟨c, s⟩, le⟩ := h
    refine exists_val F Ψ (.of_fun (fun i (k : Bool × ℕ) => if k.1 then datum.emb (l i.1) ^ k.2 else 0) (fun i k => k.2 ≤ N i.2)
      (.of_forall fun i u v => ⟨(u = v, e _ u), le .., by by_cases u = v <;> simp [*]⟩) fun k b => SumClosed.ite (fun _ => F.integral_pow int ?_) fun _ => SumClosed.zero)
    exact (((Width.Linear.short (Q := F.low)).mul c).mono (Orbits.eventually_along.2 (.of_forall fun _ => s))).mono b
  obtain ⟨f, a⟩ := val unit.2.1
  obtain ⟨g, b⟩ := val unit.2.2
  have one {x y : Fld} (k : x * y = 1) : powers Ψ e x * powers Ψ e y = 1 := by simpa [powers_mul Ψ h h, ← mul_pow, k] using (Factor.of Ψ).full
  have ne := unit.1
  have le {l : F.I → Fld} {g Y} (v : Val F (fun i => powers Ψ e (l i)) g) (o : On Ψ.sitesᶜ Y) : g.image Y ≤ Y := Lin.Map.image_le_iff.2 fun _ m =>
    Lin.Map.mem_preimage.2 (mem_of_rk_tens (Tensor.rk_tens (v.lies fun _ => on_chart _ (h.admissible _)) o) m)
  exact ⟨⟨f, g, (a.mul b).unique .one (ne.mono fun _ n => one (mul_inv_cancel₀ n)), (b.mul a).unique .one (ne.mono fun _ n => one (inv_mul_cancel₀ n))⟩, a,
    fun Y o => preimage_eq _ (le a o) (le b o)⟩

namespace Wide
variable {Φ : Frame W Q} {C : Frame W Q'} {m : ℕ} [NeZero m] (w : Wide Φ m C)

omit [NeZero m] in
theorem exists_val_unit (k l) : ∃ g, Val F (fun _ => w.unit k l) g :=
  let ⟨a, h, e⟩ := w.exists_act k l; e ▸ exists_val F C (a := fun _ => a) (F.entries_integral_snd (.of_zero_one h))

def far : F.K.Res.Map Unit (Fin m) := column fun k => (w.exists_val_unit F 0 k).choose

theorem val_far : Val F (fun _ => w.split) (w.far F) := .column fun k => (w.exists_val_unit F 0 k).choose_spec

theorem splits_far : Splits w.digits.sites (w.far F) := Units.splits (e := fun k l => (w.exists_val_unit F k l).choose)
  (have v (k l) := (w.exists_val_unit F k l).choose_spec
  ⟨fun k l => (v k l).lies fun _ => w.units.lies k l, fun k l k' l' => by
    split; exact ((v ..).mul (v ..)).unique (v ..) (by simp [w.units.mul, *])
    exact (((v ..).mul (v ..)).unique (.mat 0) (by simp [w.units.mul, *])).trans Lin.Map.ofMat_zero,
    (Val.sum fun k => v k k).unique .one (.of_forall fun _ => w.units.sum)⟩) 0

variable {F}

theorem exists_intertwined {α : F.I → τ → Type} [∀ i n, DecidableEq (α i n)] {R : ∀ i, Chart (α i)} (d : ∀ i, Disjoint C.chart.sites (R i).sites)
    (d' : ∀ i, Disjoint Φ.chart.sites (R i).sites) {b : ∀ i n, Matrix (Fin (Q' n) × α i n) _ Fld} (h : ∀ i, Adic.Admissible (b i)) {g : F.K.Res.Map (Fin m) (Fin m)}
    {e : Fin m → Fin m → _} (val : ∀ k l, Val F (fun i => act W (Φ.chart.tens (R i) (d' i)) fun n =>
      (b i n).submatrix (fun u => ((index w.width n).symm (k, u.1), u.2)) fun u => ((index w.width n).symm (l, u.1), u.2)) (e k l))
    (sum : ∀ x k, g x k = ∑ l, e k l (fun _ => x l) ()) : ∃ f, Val F (fun i => act W (C.chart.tens (R i) (d i)) (b i)) f ∧ (w.far F).comp f = g.comp (w.far F) := by
  have unit (k l) := (w.exists_val_unit F k l).choose_spec
  have row (k) := Val.sum fun l => (val k l).mul (unit 0 l)
  simp only [← w.unit_mul_tens (d _) _ (h _)] at row
  have all := Val.sum fun k => (unit k 0).mul (row k)
  simp only [← mul_assoc (w.unit _ _), w.units.mul, ite_true, ← Finset.sum_mul, w.units.sum, one_mul] at all
  refine ⟨_, all, DFunLike.ext _ _ fun y => funext fun k => ?_⟩
  simpa [sum, far] using congr($(((unit 0 k).mul all).unique (row k) (by simp)) y ())

variable {P : F.Polys} (w : Wide P.frame m C) [Q'.Linear]

theorem val_oper {T} (h : IsOper F.Integral T) : Val F (fun i => P.frame.oper ι κ fun n => T (i, n)) (P.low.res.oper ι κ T) :=
  (congrArg _ (P.isLimit_low.oper h).symm).trans (P.low.red_oper h)

theorem isOper_dilate {l : F.I → Qbar} (h : l ∈ F.integralSequences) : IsOper F.Integral fun i p => p.comp (Polynomial.C (l i.1) * X) :=
  .of_monomials (fun _ => ⟨by simp, by simp⟩) fun _ s => by simpa [mul_pow] using (Planes.IsPoly.const (F.integral_pow h s)).mul (.X_pow s)

theorem _root_.RankTwoForms.Integers.Jensen.Far.preimage_comm (c : F.I → ℤ) (l : Qbar) (J) :
    (P.low.res.affine κ l 0).preimage ((P.low.res.oper κ κ fun i p => p.comp (Polynomial.C (c i.1 : Qbar) * X)).preimage J) =
      (P.low.res.oper κ κ fun i p => p.comp (Polynomial.C (c i.1 : Qbar) * X)).preimage ((P.low.res.affine κ l 0).preimage J) := by
  have op := isOper_dilate (F.int_mem c)
  ext x; simp only [Lin.Map.mem_preimage]
  rw [P.low.res.oper_affine op (powers_const F l) .zero, Acts.affine, P.low.res.oper_oper (.affine (powers_const F l) .zero) op fun _ p => by
    simp +contextual [degree_le_iff_coeff_zero, coeff_eq_zero_of_degree_lt, -map_intCast]]
  simp [comp_assoc, mul_left_comm]

theorem preimage_dilate {l f} (unit : IsUnitAt F l) (h : Val F (fun i => powers C (fun _ u => u.rev) (l i)) f) (J) :
    f.preimage ((w.far F).preimage J) = (w.far F).preimage ((P.low.res.oper _ _ fun i p => p.comp (Polynomial.C (datum.emb (l i.1)) * X)).preimage J) := by
  rw [← Lin.Map.preimage_comp, ← Lin.Map.preimage_comp, ((w.val_far F).comp h).unique ((val_oper (isOper_dilate unit.2.1)).comp (w.val_far F)) (.of_forall fun i => DFunLike.ext _ _
    (w.split_act (d := fun _ n => l i ^ n) (by simp [mul_pow]) ((low_fin fun _ => Fin.rev).admissible _)))]

theorem preimage_scaling {l : F.I → ℤ} (unit : ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ l i) (J) :
    (ValuedField.red (F.limit.lim fun i => (powers C (fun _ u => u) (l i)).graph)).relPreimage
      ((w.far F).preimage ((P.low.res.oper _ _ fun i p => p.comp (Polynomial.C (l i.1 : Qbar) * X)).preimage J)) = (w.far F).preimage J := by
  replace unit : IsUnitAt F (l ·) := ⟨unit.mono fun i n z => n (by simp [Int.cast_eq_zero.1 z]), by simpa using F.int_mem l, by simpa using F.inv_mem unit⟩
  simp only [← map_intCast datum.emb]
  obtain ⟨u, a, -⟩ := exists_unit F C (low_fin fun _ u => u) unit
  obtain ⟨v, b, -⟩ := exists_unit F C (low_fin fun _ => Fin.rev) unit
  obtain ⟨S, c, o⟩ := exists_on ((w.far F).preimage J)
  obtain ⟨Z, d⟩ := Frame.exists_fresh Q' W (c.union C.finite.countable)
  have low : Low (Q := Q') fun n _ => Q' n - 1 := ⟨Q', Width.Linear.short, by simp⟩
  obtain ⟨z, s, fix⟩ := exists_unit F Z low unit
  rw [a, ← w.preimage_dilate unit b, ← Lin.Map.preimage, ← Lin.Map.preimage_comp, (b.comp a).unique s (.of_forall fun i => ?_),
    fix _ (On.compl o (d.mono_left Set.subset_union_left).symm)]
  have d := d.mono_left Set.subset_union_right
  refine ((powers_mul C (low_fin _) (low_fin _) ..).trans (.trans ?_ ((Factor.of C).act_left (.of Z) d (low.admissible (l i))).symm)).trans
    (.trans ?_ ((Factor.of C).act_right (.of Z) d (low.admissible (l i)))) <;> congr! 2 with n
  · congr! 2 with u; rw [← pow_add, Fin.val_rev]; congr 1; omega
  · simp [← Matrix.smul_one_eq_diagonal, Matrix.smul_kronecker, Matrix.kronecker_smul]

end Wide
end RankTwoForms.Integers.Jensen.Far
