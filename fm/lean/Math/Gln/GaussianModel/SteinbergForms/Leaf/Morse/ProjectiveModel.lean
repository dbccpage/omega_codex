import Gln.GaussianModel.SteinbergForms.Leaf.Morse.PositiveNefWeights
import Gln.GaussianModel.SteinbergForms.Leaf.Morse.LiftingObstruction
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Generators
import Gln.GaussianModel.Ramanujan.Variety.Constructions
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.Integers
namespace SteinbergForms.Leaf.Morse
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter RamanujanBound RamanujanBound.Variety MvPolynomial
open scoped NNReal Topology
noncomputable section

theorem map_rescale {k σ ι R : Type} [CommRing k] [Fintype ι] [DecidableEq ι] [Field R] {b : σ → ι} (φ ψ : MvPolynomial σ k →+* R) {l : ι → R} (n : ∀ i, l i ≠ 0)
    (hC : ∀ c, φ (C c) = ψ (C c)) (hX : ∀ g, φ (X g) = l (b g) * ψ (X g)) {a} {d : ι → ℤ} (h : IsWeightedHomogeneous (fun g => Pi.single (b g) 1) a d) :
    φ a = (∏ i, l i ^ d i) * ψ a := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ p q => simp [p, q, mul_add]
  | monomial m c e =>
    subst e
    induction m using Finsupp.induction with
    | zero => simp [hC]
    | single_add g k m _ _ ih =>
      simp only [monomial_single_add, map_mul, map_pow, ih, hX, map_add, Finsupp.weight_single, Pi.add_apply, zpow_add₀ (n _), Finset.prod_mul_distrib]
      simp [Pi.single_apply]; ring

variable [SteinbergRankThree.Datum] {n : ℕ} {Y V : Set (Pt n)} {z : Pt n} {f g : Pt n → Cl} {W : Finset (Block Y)} {d e : W → ℤ} {π : Chart W}

instance : DecidableEq (Block Y) := Classical.decEq _

def triv (d : W → ℤ) (z : Y) : Cl := (top W z).mono d z

@[simp] theorem nnnorm_triv (z : Y) : ‖triv d z‖₊ = wt d z := Chart.nnnorm_mono (Chart.mem_top z.2)
@[simp] theorem triv_ne (z : Y) : triv d z ≠ 0 := Chart.mono_ne (Chart.mem_top z.2)
theorem triv_add (z : Y) : triv (d + e) z = triv d z * triv e z := Chart.mono_add (Chart.mem_top z.2)
@[simp] theorem triv_zero (z : Y) : triv (0 : W → ℤ) z = 1 := by simp [triv, Chart.mono]

def nrm (d : W → ℤ) : (Pt n → Cl) →+ Y → Cl := .mk' (fun f z => f z / triv d z) fun _ _ => funext fun _ => add_div ..

theorem nrm_apply (z : Y) : nrm d f z = f z / triv d z := rfl
theorem nnnorm_nrm (z : Y) : ‖nrm d f z‖₊ = ‖f z‖₊ / wt d z := by simp [nrm_apply]
theorem nrm_mul : nrm (d + e) (f * g) = nrm d f * nrm e g := funext fun z => by simp [nrm_apply, triv_add, mul_div_mul_comm]

variable (W) in
abbrev Var := Σ b : W, b.1.gens

variable (W) in
structure Model where
  s : Stage
  has : Chart.Has W s
  κ : Type
  [finite : Finite κ]
  t : κ → Pt n → Cl
  spans : s.Spans Y t

attribute [instance] Model.finite

namespace Model
variable (M : Model W)

def k := MvPolynomial M.κ M.s.1.int
instance : CommRing M.k := inferInstanceAs (CommRing (MvPolynomial ..))
instance : IsNoetherianRing M.k := inferInstanceAs (IsNoetherianRing (MvPolynomial ..))

def ground : M.k →+* Pt n → Cl := eval₂Hom ((Pi.constRingHom ..).comp M.s.1.int.subtype) M.t

abbrev X := spaces M.k (Sigma.fst : Var W → W)

def eval (y : Var W → Pt n → Cl) : M.X.A →+* Pt n → Cl := eval₂Hom M.ground y
def raw := M.eval (·.2.1)
def loc (π : Chart W) := M.eval fun g => g.2.1 / (π g.1).1

def var (g : Var W) : M.X.Form := ⟨Pi.single g.1 1, MvPolynomial.X g, isWeightedHomogeneous_X M.k (fun g : Var W => (Pi.single g.1 1 : W → ℤ)) g⟩

@[simp] theorem eval_var (y g) : M.eval y (M.var g).val = y g := eval₂Hom_X' ..
theorem eval_C (y c) : M.eval y (C c) = M.ground c := eval₂Hom_C ..

def units (π : Chart W) : Submonoid M.X.Form := .closure (.range fun b => M.var ⟨b, π b⟩)

theorem var_mem (b) : M.var ⟨b, π b⟩ ∈ M.units π := Submonoid.subset_closure ⟨b, rfl⟩

theorem eval_induction {P : (Pt n → Cl) → Prop} {y} (c : ∀ c ∈ M.s.1.int, P fun _ => c) (t : ∀ j, P (M.t j)) (v : ∀ g, P (y g))
    (add : ∀ f g, P f → P g → P (f + g)) (mul : ∀ f g, P f → P g → P (f * g)) (a) : P (M.eval y a) := by
  let S : Subsemiring (Pt n → Cl) := ⟨⟨⟨{f | P f}, mul _ _⟩, c 1 (one_mem _)⟩, add _ _, c 0 (zero_mem _)⟩
  exact eval₂_mem (s := S) (fun _ _ => eval₂_mem (s := S) (fun _ _ => c _ (Subtype.mem _)) t) v

theorem analytic_modelFunction (a) : M.s.Analytic Y (M.raw a) :=
  M.eval_induction (fun _ h => .const h.1) M.spans.analytic (fun g => M.has _ g.1.2 _ g.2.2) (fun _ _ => .add) (fun _ _ => .mul) a

theorem analytic_loc (a) : M.s.Analytic π.set (M.loc π a) :=
  M.eval_induction (fun _ h => .const h.1) (fun j => (M.spans.analytic j).subset fun _ => And.left)
    (fun g => ((M.has _ g.1.2 _ g.2.2).subset fun _ => And.left).mul (M.has.inv π g.1)) (fun _ _ => .add) (fun _ _ => .mul) a

theorem loc_le (h : z ∈ π.set) (a) : ‖M.loc π a z‖₊ ≤ 1 :=
  M.eval_induction (P := (‖· z‖₊ ≤ 1)) (fun _ h => h.2) (M.spans.le · z h.1) (fun g => by simpa [h.2] using div_le_one_of_le₀ (g.1.1.le_wt g.2 z) zero_le)
    (fun _ _ a b => (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le a b)) (fun _ _ a b => (nnnorm_mul ..).trans_le (mul_le_one' a b)) a

theorem raw_eq_mono_mul_loc (h : z ∈ π.set) {a} (m : a ∈ M.X.deg d) : M.raw a z = π.mono d z * M.loc π a z :=
  map_rescale ((Pi.evalRingHom _ z).comp M.raw) ((Pi.evalRingHom _ z).comp (M.loc π)) (Chart.ne_zero h)
    (fun c => congrFun ((M.eval_C _ c).trans (M.eval_C _ c).symm) z)
    (fun g => show M.eval _ (M.var g).val z = _ * M.eval _ (M.var g).val z by simp [mul_div_cancel₀ _ (Chart.ne_zero h _)]) m

variable {M}

theorem map_units {R : Type} [CommRing R] {φ : M.X.A →+* R} (h : ∀ b, φ (M.var ⟨b, π b⟩).val = 1) {t} (m : t ∈ M.units π) : φ t.val = 1 := by
  induction m using Submonoid.closure_induction with
  | mem _ m => obtain ⟨b, rfl⟩ := m; exact h b
  | one => simp
  | mul _ _ _ _ a b => simp [a, b]

theorem loc_units (h : z ∈ π.set) {t} (m : t ∈ M.units π) : M.loc π t.val z = 1 :=
  map_units (φ := (Pi.evalRingHom _ z).comp (M.loc π)) (by simp [loc, Chart.ne_zero h]) m

variable (M)

def monomial (π : Chart W) (e : W → ℕ) : M.X.Form := ∏ b, M.var ⟨b, π b⟩ ^ e b

theorem monomial_mem (e) : M.monomial π e ∈ M.units π := prod_mem fun b _ => Submonoid.pow_mem _ (M.var_mem b) _

theorem deg_monomial (e) : (M.monomial π e).deg = fun b => (e b : ℤ) := by
  rw [monomial, Form.deg_prod]
  change ∑ b, e b • (Pi.single b 1 : W → ℤ) = _
  ext; simp [Pi.single_apply, -Finset.univ_eq_attach]

theorem exists_form (π : Chart W) (d : M.X.G) (p : M.X.A) : ∃ t ∈ M.units π, ∃ a ∈ M.X.deg (t.deg + d),
    ∀ {R : Type} [CommRing R] (φ : M.X.A →+* R), (∀ t ∈ M.units π, φ t.val = 1) → φ a = φ p := by
  let S : Subsemiring M.X.A :=
    { carrier := {p | ∃ t ∈ M.units π, ∃ a ∈ M.X.deg t.deg, ∀ {R : Type} [CommRing R] (φ : M.X.A →+* R), (∀ t ∈ M.units π, φ t.val = 1) → φ a = φ p}
      zero_mem' := ⟨1, one_mem _, 0, zero_mem _, by simp⟩
      one_mem' := ⟨1, one_mem _, 1, M.X.one_mem, by simp⟩
      add_mem' := fun ⟨s, hs, a, ha, e⟩ ⟨t, ht, b, hb, q⟩ => ⟨s * t, Submonoid.mul_mem _ hs ht, _, add_mem (M.X.mul_mem ha t.mem rfl) (M.X.mul_mem s.mem hb rfl),
        fun φ m => by simp [e φ m, q φ m, m s hs, m t ht]⟩
      mul_mem' := fun ⟨s, hs, a, ha, e⟩ ⟨t, ht, b, hb, q⟩ => ⟨s * t, Submonoid.mul_mem _ hs ht, _, M.X.mul_mem ha hb rfl, fun φ m => by simp [e φ m, q φ m]⟩ }
  obtain ⟨t, ht, a, ha, e⟩ : p ∈ S := MvPolynomial.induction_on (motive := (· ∈ S)) p
    (fun c => ⟨1, one_mem _, _, SetLike.algebraMap_mem_graded M.X.deg c, fun _ _ => rfl⟩) (fun _ _ => S.add_mem)
    fun _ g h => S.mul_mem h ⟨_, M.var_mem g.1, _, (M.var g).mem, fun _ _ => rfl⟩
  refine ⟨t * M.monomial π fun b => (-d b).toNat, Submonoid.mul_mem _ ht (M.monomial_mem _), _, M.X.mul_mem ha (M.monomial π fun b => (d b).toNat).mem ?_,
    fun φ m => by simp [e φ m, m _ (M.monomial_mem _)]⟩
  rw [Form.deg_mul, add_assoc, deg_monomial, deg_monomial]
  exact congrArg _ (funext fun b => show ((d b).toNat : ℤ) = (-d b).toNat + d b by omega)

def ev : M.X.A →+* Y → Cl := .pi fun z => (Pi.evalRingHom _ z.1).comp (M.loc (top W z))

theorem ev_eq {a} (m : a ∈ M.X.deg d) : M.ev a = nrm d (M.raw a) :=
  funext fun z => eq_div_of_mul_eq (triv_ne z) ((mul_comm ..).trans (M.raw_eq_mono_mul_loc (Chart.mem_top z.2) m).symm)

theorem nnnorm_ev {z : Y} (h : z.1 ∈ π.set) (t : M.X.Form) : ‖M.ev t.val z‖₊ = ‖M.loc π t.val z‖₊ := by
  rw [M.ev_eq t.mem, nnnorm_nrm, M.raw_eq_mono_mul_loc h t.mem, nnnorm_mul, Chart.nnnorm_mono h, mul_div_cancel_left₀ _ (wt_pos z.2).ne']

theorem exists_chart (x : M.X.Point) : ∃ π : Chart W, ∀ b, (M.var ⟨b, π b⟩).val ∉ x.ideal := by
  refine Classical.skolem (p := fun (b : W) (g : b.1.gens) => (M.var ⟨b, g⟩).val ∉ x.ideal).1 fun b => ?_
  by_contra! h
  refine x.relevant (Ideal.prod_le_inf.trans ((Finset.inf_le (Finset.mem_univ b)).trans (Ideal.span_le.2 ?_)))
  rintro _ ⟨⟨_, g⟩, rfl, rfl⟩; exact h g

def layer : Layer Cl Y M.X where
  ev := M.ev
  le a z := M.loc_le (Chart.mem_top z.2) a
  F d := .map (nrm d) ⟨⟨⟨{f | M.s.Analytic Y f}, .add⟩, .const (zero_mem _)⟩, fun h => zero_sub (_ : Pt n → Cl) ▸ (Stage.Analytic.const (zero_mem _)).sub h⟩
  mul_mem := by rintro _ _ _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩; exact ⟨_, Stage.Analytic.mul a b, nrm_mul⟩
  ev_mem t := ⟨_, M.analytic_modelFunction _, (M.ev_eq t.mem).symm⟩
  charts := .range M.units
  cover x := let ⟨π, h⟩ := M.exists_chart x
    ⟨_, ⟨π, rfl⟩, fun _ m => Submonoid.closure_induction (Set.forall_mem_range.2 h) x.ideal.one_notMem (fun _ _ _ _ => x.isPrime.mul_notMem) m⟩
  irr := Set.forall_mem_range.2 fun π => ⟨∏ b, M.var ⟨b, π b⟩, prod_mem fun b _ => M.var_mem b, by
    rw [Form.val_prod]; exact Ideal.prod_mem_prod fun b _ => Ideal.subset_span ⟨⟨b, π b⟩, rfl, rfl⟩⟩
  unit z := ⟨_, ⟨top W z, rfl⟩, fun t m => (congrArg (‖·‖₊) (loc_units (Chart.mem_top z.2) m)).trans nnnorm_one⟩

@[simp] theorem layer_ev : M.layer.ev = M.ev := rfl

class Good : Prop where
  dense (π : Chart W) : ∃ c > (0 : ℝ≥0), ∀ f, M.s.Analytic π.set f → (∀ z ∈ π.set, ‖f z‖₊ ≤ c) → ∀ ε > (0 : ℝ≥0), ∃ a, ∀ z ∈ π.set, ‖f z - M.loc π a z‖₊ ≤ ε
  onto (π : Chart W) (𝔪 : Ideal M.X.A) : 𝔪.IsMaximal → (∀ a, (∀ z ∈ π.set, ‖M.loc π a z‖₊ < 1) → a ∈ 𝔪) → ∃ z ∈ π.set, ∀ a ∈ 𝔪, ‖M.loc π a z‖₊ < 1

def Near (d : W → ℤ) (f : Pt n → Cl) : Prop := ∀ π : Chart W, ∃ g, M.s.Analytic π.set g ∧ ∀ z ∈ π.set, ‖f z - g z‖₊ < wt d z

variable {M}

theorem Near.of (h : M.s.Analytic Y f) : M.Near d f := fun _ => ⟨f, h.subset fun _ => And.left, fun _ m => by simpa using wt_pos m.1⟩

theorem Near.exists_le (h : M.Near d f) : ∃ C, ∀ z ∈ Y, ‖f z‖₊ ≤ C * wt d z := by
  choose g a h using h
  choose C k using fun π => (a π).exists_le
  obtain ⟨D, l⟩ := Finite.exists_le C
  obtain ⟨c, p, w⟩ := le_wt d
  refine ⟨1 + D / c, fun z m => ?_⟩
  grw [← sub_add_cancel (f z) (g (top W z) z), nnnorm_add_le, h _ z (Chart.mem_top m), k _ z (Chart.mem_top m), l, one_add_mul]
  gcongr; grw [← w z m, div_mul_cancel₀ _ p.ne']

variable [NeZero n] (aff : Affinoid Y)
include aff

theorem Near.eventually (h : M.Near d f) {t : M.X.Form} (l : ∀ z : Y, wt d z ≤ ‖f z‖₊ → ‖M.ev t.val z‖₊ < 1) {ε : ℝ≥0} (p : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ z : Y, wt d z ≤ ‖f z‖₊ → ‖M.ev t.val z‖₊ ^ m ≤ ε := by
  suffices ∀ π : Chart W, ∀ᶠ m : ℕ in atTop, ∀ z : Y, z.1 ∈ π.set → wt d z ≤ ‖f z‖₊ → ‖M.ev t.val z‖₊ ^ m ≤ ε from
    (eventually_all.2 this).mono fun m h z => h _ z (Chart.mem_top z.2)
  intro π
  obtain ⟨g, a, h⟩ := h π
  have iff (z) (m : z ∈ π.set) : ‖π.mono d z‖₊ ≤ ‖g z‖₊ ↔ wt d z ≤ ‖f z‖₊ := by
    have a := IsUltrametricDist.nnnorm_add_le_max (f z - g z) (g z)
    have b := IsUltrametricDist.nnnorm_add_le_max (-(f z - g z)) (f z)
    rw [nnnorm_neg, neg_sub] at b; rw [sub_add_cancel] at a b
    have := h z m
    rw [Chart.nnnorm_mono m]; grind
  obtain ⟨c, o, w⟩ := le_wt d
  obtain ⟨q, lt, k⟩ := ((π.affinoid aff).sep ⟨_, a⟩ (fun _ : Unit => π.analytic_mono d) o fun z m k => (w z m.1).trans (Chart.nnnorm_mono m ▸ k ())).exists_lt
    ⟨_, (M.analytic_loc (π := π) t.val).subset fun _ => And.left⟩ fun z m => M.nnnorm_ev (z := ⟨z, m.1.1⟩) m.1 t ▸ l _ ((iff z m.1).1 (m.2 ()))
  filter_upwards [(NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one lt).eventually_le_const p] with j e z m b
  grw [M.nnnorm_ev m, k z ⟨m, fun _ => (iff z m).2 b⟩, e]

theorem Near.kill (h : M.Near d f) (l : ∀ z ∈ π.set, ‖f z‖₊ < wt d z) : ∃ t ∈ M.units π, t.val • M.layer.cls (nrm d f) = 0 := by
  obtain ⟨C, b⟩ := h.exists_le
  obtain ⟨m, k⟩ := (h.eventually aff (t := M.monomial π 1) (ε := (C + 1)⁻¹) (fun z k => by
    rw [M.ev_eq (Form.mem _), nnnorm_nrm, div_lt_one (wt_pos z.2), deg_monomial]
    exact lt_of_not_ge fun h => (l z (Chart.mem_of_le z.2 (h.trans (by simp [monomial, raw, Chart.mono])))).not_ge k) (by positivity)).exists
  refine ⟨_, Submonoid.pow_mem _ (M.monomial_mem 1) m, (M.layer.smul_cls _).trans (M.layer.cls_eq_zero.2 fun z => ?_)⟩
  rw [Pi.mul_apply, nnnorm_mul, nnnorm_nrm]
  obtain o | o := le_total (wt d z) ‖f z‖₊
  · grw [Form.val_pow, map_pow, Pi.pow_apply, nnnorm_pow, layer_ev, k z o, (div_le_iff₀ (wt_pos z.2)).2 (b z z.2)]
    exact inv_mul_le_one_of_le₀ le_self_add zero_le
  · exact mul_le_one' (M.layer.le ..) (div_le_one_of_le₀ o zero_le)

variable (M) [M.Good]

theorem exists_denominator (C : ℝ≥0) : ∃ c ∈ M.layer.F 0, ∀ (d : M.X.G) f, M.Near d f → (∀ z ∈ Y, ‖f z‖₊ ≤ C * wt d z) →
    ∀ U ∈ M.layer.charts, ∃ t ∈ U, ∃ a ∈ M.X.deg (t.deg + d), t.val • M.layer.cls (nrm d f) = a • M.layer.cls c := by
  choose c p dense using Good.dense (M := M)
  obtain ⟨e, he, o, small⟩ : ∃ e ∈ M.s.1, e ≠ 0 ∧ ∀ π, ‖e‖₊ * (C + 1) ≤ c π := by
    obtain ⟨j, h⟩ := (eventually_all.2 fun π => ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (inv_lt_one_of_one_lt₀ SteinbergRankThree.Half.one_lt_ell)).mul_const
      (C + 1)).eventually_le_const ((zero_mul _).trans_lt (p π))).exists
    exact ⟨ℓ ^ j, _root_.pow_mem (natCast_mem ..) _, by simp [NeZero.ne], by simpa using h⟩
  refine ⟨nrm (0 : W → ℤ) fun _ => e⁻¹, ⟨_, Stage.Analytic.const (inv_mem he), rfl⟩, fun d f h b => Set.forall_mem_range.2 fun π => ?_⟩
  obtain ⟨g, an, l⟩ := h π
  obtain ⟨w, pos, hw⟩ := le_wt d
  obtain ⟨F, hF⟩ := dense π (fun z => e * (g z / π.mono d z))
    ((Stage.Analytic.const he).mul (an.mul ((M.has.mono π d).inv pos fun z m => (Chart.nnnorm_mono m).symm ▸ hw z m.1))) (fun z m => by
      grw [← small π, nnnorm_mul, nnnorm_div, Chart.nnnorm_mono m]; gcongr
      grw [div_le_iff₀ (wt_pos m.1), ← sub_sub_cancel (f z) (g z), nnnorm_sub_le, l z m, b z m.1, add_one_mul]) _ (half_pos (nnnorm_pos.2 o))
  obtain ⟨t, ht, a, ha, q⟩ := M.exists_form π d F
  have q (z) (m : z ∈ π.set) : M.loc π a z = M.loc π F z := q ((Pi.evalRingHom _ z).comp (M.loc π)) fun _ => loc_units m
  have le {z x} (m : z ∈ Y) (l : ‖x‖₊ < wt d z) : ‖M.raw t.val z * x‖₊ < wt (t.deg + d) z := by
    grw [M.raw_eq_mono_mul_loc (Chart.mem_top m) t.mem, nnnorm_mul, nnnorm_mul, M.loc_le (Chart.mem_top m), mul_one, Chart.nnnorm_mono (Chart.mem_top m)]
    exact (mul_lt_mul_of_pos_left l (wt_pos m)).trans_eq (wt_add m).symm
  have : M.Near (t.deg + d) (M.raw t.val * f - M.raw a * fun _ => e⁻¹) := fun ρ => let ⟨g, an, l⟩ := h ρ
    ⟨_, (((M.analytic_modelFunction t.val).subset fun _ => And.left).mul an).sub (((M.analytic_modelFunction a).subset fun _ => And.left).mul (.const (inv_mem he))),
      fun z m => by simpa only [Pi.sub_apply, Pi.mul_apply, sub_sub_sub_cancel_right, mul_sub] using le m.1 (l z m)⟩
  obtain ⟨r, hr, k⟩ := this.kill aff (π := π) fun z m => by
    have := Chart.mono_ne (d := d) m
    rw [show (M.raw t.val * f - M.raw a * fun _ => e⁻¹ : Pt n → Cl) z = M.raw t.val z * (f z - g z) +
        π.mono (t.deg + d) z * ((e * (g z / π.mono d z) - M.loc π F z) / e) by
      simp only [Pi.sub_apply, Pi.mul_apply]
      rw [M.raw_eq_mono_mul_loc m t.mem, M.raw_eq_mono_mul_loc m ha, loc_units m ht, q z m, show π.mono (t.deg + d) z = _ from Chart.mono_add m]; field_simp; ring]
    refine (IsUltrametricDist.nnnorm_add_le_max ..).trans_lt (max_lt (le m.1 (l z m)) ?_)
    rw [nnnorm_mul, Chart.nnnorm_mono m, nnnorm_div]
    exact mul_lt_of_lt_one_right (wt_pos m.1) ((div_lt_one (nnnorm_pos.2 o)).2 ((hF z m).trans_lt (half_lt_self (nnnorm_pos.2 o))))
  refine ⟨r * t, Submonoid.mul_mem _ hr ht, _, M.X.mul_mem r.mem ha (add_assoc ..).symm, ?_⟩
  have A : nrm (t.deg + d) (M.raw t.val * f) = M.layer.ev t.val * nrm d f := nrm_mul.trans (congrArg (· * _) (M.ev_eq t.mem).symm)
  have B : nrm (t.deg + d) (M.raw a * fun _ => e⁻¹) = M.layer.ev a * nrm (0 : W → ℤ) fun _ => e⁻¹ := by rw [layer_ev, M.ev_eq ha, ← nrm_mul, add_zero]
  rw [map_sub, map_sub, A, B, ← Layer.smul_cls, ← Layer.smul_cls, smul_sub, sub_eq_zero] at k
  rwa [Form.val_mul, mul_smul, mul_smul]

theorem divisor {u : W → ℤ} (h : ∀ z ∈ Y, 1 ≤ wt u z) : M.layer.Divisor u (nrm u 1) where
  le z := by simpa [nnnorm_nrm] using inv_le_one_of_one_le₀ (h z z.2)
  ne := by simp [nrm_apply]
  mem := ⟨_, Stage.Analytic.const (one_mem _), rfl⟩
  inv_mem := ⟨1, Stage.Analytic.const (one_mem _), funext fun z => eq_inv_of_mul_eq_one_left <|
    (congrFun (nrm_mul (d := -u) (e := u)) z).symm.trans (by simp [nrm_apply])⟩
  finite := by
    obtain ⟨C, -, l⟩ := wt_le u
    refine (M.exists_denominator aff C).imp fun c => .imp_right ?_
    rintro k d _ ⟨f, a, rfl⟩ b
    refine k d f (.of a) fun z m => ?_
    have := b ⟨z, m⟩
    rw [nnnorm_mul, nnnorm_nrm, nnnorm_nrm, div_mul_div_comm, div_le_one (mul_pos (wt_pos m) (wt_pos m))] at this
    grw [← l z m]; simpa

theorem mem_loc (h : M.Near d f) : M.layer.cls (nrm d f) ∈ M.layer.loc d := fun U m => by
  obtain ⟨C, l⟩ := h.exists_le
  obtain ⟨c, hc, k⟩ := M.exists_denominator aff C
  obtain ⟨t, ht, a, ha, e⟩ := k d f h l U m
  exact ⟨t, ht, _, M.layer.mul_mem' (M.layer.ev_mem ⟨_, a, ha⟩) hc (add_zero _), e⟩

omit aff [NeZero n] [M.Good] in
theorem exists_analytic (h : M.layer.cls (nrm d f) ∈ M.layer.loc d) (π : Chart W) : ∃ g, M.s.Analytic π.set g ∧ ∀ z ∈ π.set, ‖f z - g z‖₊ ≤ wt d z := by
  obtain ⟨t, ht, _, ⟨g, a, rfl⟩, e⟩ := h _ ⟨π, rfl⟩
  obtain ⟨w, pos, hw⟩ := le_wt t.deg
  refine ⟨_, (Stage.Analytic.subset a fun _ => And.left).mul ((M.has.mono π t.deg).inv pos fun z m => (Chart.nnnorm_mono m).symm ▸ hw z m.1), fun z m => ?_⟩
  rw [Layer.smul_cls, Layer.cls_eq] at e
  have n := Chart.mono_ne (d := t.deg) m
  rw [← div_le_one (wt_pos m.1), ← nnnorm_triv ⟨z, m.1⟩, ← nnnorm_div, ← one_mul ‖_‖₊]
  nth_rw 1 [← show ‖π.mono t.deg z / triv t.deg ⟨z, m.1⟩‖₊ = 1 by simp [Chart.nnnorm_mono m, (wt_pos m.1).ne']]
  rw [← nnnorm_mul]
  convert e ⟨z, m.1⟩ using 2
  simp only [layer_ev, M.ev_eq t.mem, Pi.mul_apply, Pi.inv_apply, nrm_apply, M.raw_eq_mono_mul_loc m t.mem, loc_units m ht]
  erw [triv_add]; field_simp

end Model
end
end SteinbergForms.Leaf.Morse
