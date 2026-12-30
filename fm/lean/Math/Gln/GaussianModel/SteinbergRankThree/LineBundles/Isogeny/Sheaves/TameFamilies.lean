import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.GenericRank
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology
variable {K : Lin} [Ranked K] [Scalars K] {P Q ι κ : Type} [Finite ι] [Finite κ] [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q]

def Entire {ι κ : Type} (A : P → Matrix κ ι ℂ) : Prop := ∀ k i, Differentiable ℂ (A · k i)

namespace Entire
variable {ι κ μ : Type} {A A' : P → Matrix κ ι ℂ}

protected theorem const (A : Matrix κ ι ℂ) : Entire fun _ : P => A := fun _ _ => differentiable_const _

protected theorem add (a : Entire A) (b : Entire A') : Entire fun x => A x + A' x := fun k i => (a k i).add (b k i)

protected theorem sub (a : Entire A) (b : Entire A') : Entire fun x => A x - A' x := fun k i => (a k i).sub (b k i)

protected theorem smul {g : P → ℂ} (a : Entire A) (d : Differentiable ℂ g) : Entire fun x => g x • A x := fun k i => d.mul (a k i)

protected theorem mul [Fintype ι] {B : P → Matrix ι μ ℂ} (a : Entire A) (b : Entire B) : Entire fun x => A x * B x := fun k j =>
  Differentiable.fun_sum fun i _ => (a k i).mul (b i j)

protected theorem fromRows {B : P → Matrix μ ι ℂ} (a : Entire A) (b : Entire B) : Entire fun x => (A x).fromRows (B x) := Sum.rec a b

protected theorem diagonal [DecidableEq ι] {g : P → ι → ℂ} (d : ∀ i, Differentiable ℂ (g · i)) : Entire fun x => .diagonal (g x) := fun k i => by
  by_cases e : k = i <;> simp [e, d]

protected theorem comp {φ : Q → P} (a : Entire A) (d : Differentiable ℂ φ) : Entire fun z => A (φ z) := fun k i => (a k i).comp d

end Entire

def IsFormula (U : P → K.Sub ι) : Prop := ∃ (m n : ℕ) (X : K.Sub (Fin m)) (A : P → Matrix (Fin m) (Fin n) ℂ) (f : Mat (Fin n) ι),
  Entire A ∧ ∀ x, U x = (comapC (A x) X).map f

namespace IsFormula
variable {U U' : P → K.Sub ι}

theorem intro {μ ν : Type} [Fintype μ] [Fintype ν] (X : K.Sub μ) {A : P → Matrix μ ν ℂ} (a : Entire A) (f : Mat ν ι)
    (h : ∀ x w, w ∈ U x ↔ ∃ v, matAct (A x) v ∈ X ∧ f.app v = w) : IsFormula U := by
  let e := Fintype.equivFin μ
  let e' := Fintype.equivFin ν
  refine ⟨_, _, X.reindex e, _, f.comp (.pull e'), ((Entire.const (Mat.pull e.symm).toC).mul a).mul (.const (Mat.pull e').toC), fun x => ?_⟩
  ext; rw [h, e'.injective.surjective_comp_right.exists]; simp [matAct_mul, -matAct_apply, Function.comp_def]

protected theorem const (X : K.Sub ι) : IsFormula fun _ : P => X :=
  let := Fintype.ofFinite ι
  intro X (.const (1 : Mat ι ι).toC) (1 : Mat ι ι) (by simp)

protected theorem map (h : IsFormula U) (g : Mat ι κ) : IsFormula fun x => (U x).map g :=
  let ⟨m, n, X, A, f, a, e⟩ := h
  ⟨m, n, X, A, g.comp f, a, by simp [e, Lin.Sub.map_map]⟩

theorem inf_comapC [Fintype ι] [Fintype κ] {V : P → K.Sub κ} {B : P → Matrix κ ι ℂ} (h : IsFormula U) (h' : IsFormula V) (b : Entire B) :
    IsFormula fun x => U x ⊓ comapC (B x) (V x) := by
  obtain ⟨m, n, X, A, f, a, e⟩ := h
  obtain ⟨m', n', X', A', f', a', e'⟩ := h'
  refine intro ((X.prod X').prod ⊥) (((a.mul (.const Mat.fst.toC)).fromRows (a'.mul (.const Mat.snd.toC))).fromRows
    ((b.mul (.const (f.comp .fst).toC)).sub (.const (f'.comp .snd).toC))) (f.comp .fst) fun x w => ?_
  rw [(Equiv.sumArrowEquivProdArrow _ _ _).symm.surjective.exists]
  simp [e, e', matAct_mul, matAct_sub, -matAct_apply, -Pi.sub_apply, sub_eq_zero]
  grind

protected theorem inf (h : IsFormula U) (h' : IsFormula U') : IsFormula fun x => U x ⊓ U' x := by
  let := Fintype.ofFinite ι
  simpa using h.inf_comapC h' (.const (Mat.toC 1))

protected theorem comapC [Fintype ι] [Fintype κ] {A : P → Matrix ι κ ℂ} (h : IsFormula U) (a : Entire A) : IsFormula fun x => comapC (A x) (U x) := by
  simpa using (IsFormula.const ⊤).inf_comapC h a

protected theorem comap (h : IsFormula U) (f : Mat κ ι) : IsFormula fun x => (U x).comap f := by
  let := Fintype.ofFinite ι; let := Fintype.ofFinite κ
  simpa using h.comapC (.const f.toC)

protected theorem comp {φ : Q → P} (h : IsFormula U) (d : Differentiable ℂ φ) : IsFormula fun z => U (φ z) :=
  let ⟨m, n, X, _, f, a, e⟩ := h
  ⟨m, n, X, _, f, a.comp d, fun _ => e _⟩

theorem exists_rk (h : IsFormula U) : ∃ r, ∀ᶠ x in generic P, rk (U x) = r := by
  obtain ⟨m, n, X, A, f, a, e⟩ := h
  obtain ⟨r, h⟩ := exists_rk_comapC X a
  let := Fintype.ofFinite ι
  obtain ⟨s, k⟩ := exists_rk_comapC (X.prod ⊥) (a.fromRows (.const f.toC))
  refine ⟨r - s, ?_⟩
  filter_upwards [h, k] with x h k
  rw [← h, ← k, e, ← rk_exact f (comapC (A x) X), eq_sub_iff_add_eq']
  congr 2; ext; simp [-matAct_apply]

end IsFormula

variable (K P) in
def Tame : Families fun _ : P => K where
  Mem U := ∀ ε > 0, ∃ U', IsFormula U' ∧ ∀ᶠ x in generic P, dist (U x) (U' x) ≤ ε
  top _ p := ⟨_, .const ⊤, by simp [p.le]⟩
  inf h h' ε p := by
    obtain ⟨V, f, d⟩ := h _ (half_pos p)
    obtain ⟨V', f', d'⟩ := h' _ (half_pos p)
    exact ⟨_, f.inf f', by filter_upwards [d, d'] with x _ _ using (dist_inf_inf ..).trans (by linarith)⟩
  map h ε p := let ⟨_, f, d⟩ := h ε p; ⟨_, f.map _, d.mono fun _ => (dist_map_le ..).trans⟩
  comap h ε p := let ⟨_, f, d⟩ := h ε p; ⟨_, f.comap _, d.mono fun _ => (dist_comap_le ..).trans⟩

theorem IsFormula.tame {U : P → K.Sub ι} (h : IsFormula U) : Tame K P U := fun _ p => ⟨_, h, by simp [p.le]⟩

namespace Tame
variable {U U' : P → K.Sub ι}

theorem const (X : K.Sub ι) : Tame K P fun _ => X := (IsFormula.const X).tame

protected theorem inf (h : Tame K P U) (h' : Tame K P U') : Tame K P fun x => U x ⊓ U' x := (Tame K P).inf h h'

protected theorem sup (h : Tame K P U) (h' : Tame K P U') : Tame K P fun x => U x ⊔ U' x := (Tame K P).sup h h'

protected theorem pi {U : P → κ → K.Sub ι} (h : ∀ k, Tame K P (U · k)) : Tame K P fun x => .pi (U x) := (Tame K P).pi h

theorem of_approx (h : ∀ ε > 0, ∃ U' : P → K.Sub ι, Tame K P U' ∧ ∀ᶠ x in generic P, dist (U x) (U' x) ≤ ε) : Tame K P U := fun ε p => by
  obtain ⟨V, t, d⟩ := h _ (half_pos p)
  obtain ⟨V', f, d'⟩ := t _ (half_pos p)
  exact ⟨_, f, by filter_upwards [d, d'] with x _ _ using (dist_triangle _ (V x) _).trans (by linarith)⟩

theorem congr (h : Tame K P U) (e : U =ᶠ[generic P] U') : Tame K P U' := of_approx fun _ p => ⟨_, h, e.mono fun _ e => by simp [e, p.le]⟩

protected theorem comapC [Fintype ι] [Fintype κ] {A : P → Matrix ι κ ℂ} (h : Tame K P U) (a : Entire A) : Tame K P fun x => comapC (A x) (U x) :=
  fun ε p => let ⟨_, f, d⟩ := h ε p; ⟨_, f.comapC a, d.mono fun _ => (dist_comapC_le ..).trans⟩

protected theorem graphC [Fintype ι] [Fintype κ] {A : P → Matrix κ ι ℂ} (a : Entire A) : Tame K P fun x => graphC K (A x) :=
  congr (Tame.comapC (const ⊥) ((a.mul (.const Mat.fst.toC)).sub (.const Mat.snd.toC))) <| .of_forall fun x => rel_ext fun v w => by
    rw [rel_graphC]; simp [Lin.Sub.Rel, matAct_sub, matAct_mul, sub_eq_zero]

protected theorem mapC [Fintype ι] [Fintype κ] {A : P → Matrix κ ι ℂ} (h : Tame K P U) (a : Entire A) : Tame K P fun x => mapC (A x) (U x) := by
  have := Tame.graphC (K := K) a
  simp only [← relImage_graphC, relImage]; in_families

theorem comp {φ : Q → P} (h : Tame K P U) (d : Differentiable ℂ φ) (s : φ.Surjective) : Tame K Q fun z => U (φ z) :=
  fun ε p => let ⟨_, f, k⟩ := h ε p; ⟨_, f.comp d, (tendsto_generic d s).eventually k⟩

theorem exists_seq (h : Tame K P U) : ∃ V : ℕ → P → K.Sub ι, (∀ n, IsFormula (V n)) ∧ ∀ᶠ x in generic P, ∀ n, dist (U x) (V n x) ≤ 1 / (n + 1) := by
  choose V f d using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  exact ⟨V, f, eventually_countable_forall.2 d⟩

theorem curry {U : P × Q → K.Sub ι} (h : Tame K (P × Q) U) : ∀ᶠ x in generic P, Tame K Q fun z => U (x, z) := by
  obtain ⟨V, f, d⟩ := exists_seq h
  filter_upwards [generic_curry d] with x d ε p
  obtain ⟨n, l⟩ := exists_nat_one_div_lt p
  exact ⟨_, (f n).comp (φ := (x, ·)) (by fun_prop), d.mono fun _ d => (d n).trans l.le⟩

theorem along {v : Q → P} (h : Tame K P U) (d : Differentiable ℂ v) : ∀ᶠ x in generic P, Tame K Q fun z => U (x + v z) :=
  have t := comp (φ := fun z : P × Q => z.1 + v z.2) h (by fun_prop) fun x => ⟨(x - v 0, 0), by simp⟩
  (curry t :)

theorem exists_rk (h : Tame K P U) : ∃ r, ∀ᶠ x in generic P, rk (U x) = r := by
  obtain ⟨V, f, d⟩ := exists_seq h
  choose r e using fun n => (f n).exists_rk
  refine ⟨limUnder atTop r, ?_⟩
  filter_upwards [d, eventually_countable_forall.2 e] with x d e
  refine (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)).limUnder_eq.symm
  rw [dist_comm, ← e]; exact (abs_rk_sub_le ..).trans (d n)

theorem exists_eventually_exc_eq₂ (h : Tame K P U) (h' : Tame K P U') : ∃ r, ∀ᶠ x in generic P, exc (U x) (U' x) = r := by
  obtain ⟨r, a⟩ := exists_rk (Tame.sup h h')
  obtain ⟨s, b⟩ := exists_rk h'
  exact ⟨r - s, by filter_upwards [a, b] with x a b; rw [exc, a, b]⟩

theorem exists_dist (h : Tame K P U) (h' : Tame K P U') : ∃ r, ∀ᶠ x in generic P, dist (U x) (U' x) = r := by
  obtain ⟨r, a⟩ := exists_eventually_exc_eq₂ h h'
  obtain ⟨s, b⟩ := exists_eventually_exc_eq₂ h' h
  exact ⟨r + s, by filter_upwards [a, b] with x a b; rw [dist_eq_excess_add_excess, a, b]⟩

theorem of_tendsto [FiniteDimensional ℂ P] {V : ℕ → P → K.Sub ι} (h : ∀ n, Tame K P (V n))
    (t : ∀ᶠ x in generic P, Tendsto (V · x) atTop (𝓝 (U x))) : Tame K P U := of_approx fun ε p => by
  choose r e using fun n m => exists_dist (h m) (h n)
  have k : ∀ᶠ x in generic P, ∀ n, Tendsto (r n) atTop (𝓝 (dist (U x) (V n x))) := eventually_countable_forall.2 fun n => by
    filter_upwards [t, eventually_countable_forall.2 (e n)] with x t e using (t.dist tendsto_const_nhds).congr e
  obtain ⟨a, t, s⟩ := (t.and k).exists
  obtain ⟨n, l⟩ := (Metric.tendsto_nhds.1 t ε p).exists
  exact ⟨_, h n, k.mono fun x k => by rw [tendsto_nhds_unique (k n) (s n), dist_comm]; exact l.le⟩

end Tame
