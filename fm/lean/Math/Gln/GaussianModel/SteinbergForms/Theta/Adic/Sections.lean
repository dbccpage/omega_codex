import Gln.GaussianModel.SteinbergForms.Theta.Torus.MonomialJetHeight
import Gln.GaussianModel.SteinbergForms.Theta.Torus.ZeroEstimate
import Gln.GaussianModel.SteinbergForms.Theta.OrdinaryConfigurations.Main

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology GaussianFoundations Maass Abelian Matrix MvPowerSeries
open SteinbergRankThree (AdicAction Ordinary)
open SteinbergRankThree.Half (Cl Coef)
open Fintype (card)
open scoped ComplexOrder

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} {σ : Scale} {κ μ : σ → Type} {Λ : Submodule ℤ V} [Λ.IsLattice ℚ]
  {L X X' : Matrix ι ι ℂ} {H H' : σ → Matrix ι ι ℂ} {F f g : ∀ i, κ i → V → MvPowerSeries ι Qbar} {v w : ℝ}

theorem ker_zero_map {K : Lin} : (0 : K.Map Unit Unit).ker = ⊤ := by ext; simp

omit [Fintype ι] in
theorem mem_above {ω : ι → ℝ} {ν f} : f ∈ above ω ν ↔ ∀ d, Finsupp.weight ω d < ν → coeff d f = 0 := .rfl

theorem one_mem_Θ : 1 ∈ A.Θ Λ 0 := by
  have s a : shift (0 : Matrix ι ι ℂ) a 1 = 1 := by ext; simp [herm]
  refine A.mem_Θ.2 ⟨1, ⟨differentiable_const _, fun _ _ => s _⟩, fun a => ?_⟩
  rw [Torus.jet, s, Pi.one_apply, map_one]
  exact (HasTaylor.taylor_eq fun z => by classical convert hasSum_single (0 : ι →₀ ℕ) _ <;> simp +contextual [coeff_one]).symm

theorem exists_smul_jet (r : A.Rational X) {a b : V} (h : a - b ∈ Λ) : ∃ c : Qbar, ∀ F ∈ A.Θ Λ X, F b = c • F a :=
  ⟨_, fun _ m => by simpa using congr($(A.translate_eq r m h) b).symm⟩

variable (κ) in
structure Sized [∀ i, Fintype (κ i)] (g : ℕ) (v : ℝ) : Prop where
  pos : 0 < v
  tendsto : Tendsto (fun i => (card (κ i) / σ.N i ^ g : ℝ)) σ.𝒰 (𝓝 v)

namespace Sized
variable [∀ i, Fintype (κ i)] [∀ i, Fintype (μ i)] {g : ℕ} (h : Sized κ g v)
include h

theorem nonempty : ∀ᶠ i in σ.𝒰, Nonempty (κ i) := (h.2.eventually_ne h.1.ne').mono fun _ n => not_isEmpty_iff.1 fun _ => n (by simp)

theorem poly : σ.Poly fun i => card (κ i) := ⟨g + 1, by
  filter_upwards [h.2.eventually_le_const (lt_add_one v), σ.tendsto_cast.eventually_ge_atTop (v + 1)] with i a b
  have := σ.N_pos i
  exact mod_cast (div_le_iff₀' (by positivity)).1 (a.trans b)⟩

theorem ratio (k : Sized μ g w) : Tendsto (fun i => (card (κ i) / card (μ i) : ℝ)) σ.𝒰 (𝓝 (v / w)) :=
  (h.2.div k.2 k.1.ne').congr fun i => div_div_div_cancel_right₀ (by simp [(σ.N_pos i).ne']) ..

end Sized

namespace Polarised
variable (y : Polarised A)

def Sec (H : Matrix ι ι ℂ) : Submodule Qbar (V → MvPowerSeries ι Qbar) := (A.Θ y.Λ H).map (y.pull.compLeft V).toLinearMap

theorem mul_mem_sec {f g} : f ∈ y.Sec X → g ∈ y.Sec X' → f * g ∈ y.Sec (X + X') := by
  rintro ⟨f, a, rfl⟩ ⟨g, b, rfl⟩; exact ⟨_, A.mul_mem_Θ a b, map_mul (y.pull.compLeft V) f g⟩

def framed (F : ∀ i, κ i → V → MvPowerSeries ι Qbar) (i u a) := y.pull (F i u a)

def vanishingCombinations [∀ i, Fintype (κ i)] (F : ∀ i, κ i → V → MvPowerSeries ι Qbar) (a : V × ℝ) (i : σ) : Submodule Qbar (κ i → Qbar) :=
  (y.ideal (a.2 * σ.N i)).comap (Fintype.linearCombination Qbar fun u => F i u a.1)

theorem mem_vanishingCombinations [∀ i, Fintype (κ i)] {a i x} : x ∈ y.vanishingCombinations F a i ↔ ∑ u, x u • F i u a.1 ∈ y.ideal (a.2 * σ.N i) := .rfl

theorem ideal_anti : Antitone y.ideal := fun _ _ l _ m => y.pull_mem_above.1 (above_anti l (y.pull_mem_above.2 m))

theorem antitone_kernels [∀ i, Fintype (κ i)] (a i) : Antitone fun ν => y.vanishingCombinations F (a, ν) i := fun _ _ l => Submodule.comap_mono (y.ideal_anti (by gcongr))

variable [SteinbergRankThree.Datum] (num : Qbar →+* Cl)

def rows (f : ∀ i, κ i → V → MvPowerSeries ι Qbar) (a : V × ℝ) := jetRows num y.weight a.2 fun i u => f i u a.1

structure Sections (H : σ → Matrix ι ι ℂ) (f : ∀ i, κ i → V → MvPowerSeries ι Qbar) : Prop where
  mem : ∀ᶠ i in σ.𝒰, ∀ u, f i u ∈ y.Sec (H i)
  mild (a) : Mild num fun i u => f i u a

variable {y num}
namespace Sections
variable (h : y.Sections num H f)
include h

theorem comp (e : ∀ i, μ i → κ i) : y.Sections num H fun i v => f i (e i v) := ⟨h.1.mono fun _ h _ => h _, fun a => (h.2 a).comp e⟩

theorem mul (k : y.Sections num H' g) : y.Sections num (fun i => H i + H' i) fun i u => f i u * g i u :=
  ⟨(h.1.and k.1).mono fun _ h u => y.mul_mem_sec (h.1 u) (h.2 u), fun a => (h.2 a).mul (k.2 a)⟩

theorem sum {α : σ → Type} (s : ∀ i, μ i → Finset (α i)) (e : ∀ i, μ i → α i → κ i) : y.Sections num H fun i v => ∑ k ∈ s i v, f i (e i v k) :=
  ⟨h.1.mono fun _ h _ => sum_mem fun _ _ => h _, fun a => (h.2 a).of_mem (.of_forall fun _ _ h _ => by rw [Finset.sum_apply]; exact sum_mem fun _ _ => h _)⟩

theorem elim {g : ∀ i, μ i → _} (k : y.Sections num H g) : y.Sections num H fun i => Sum.elim (f i) (g i) :=
  ⟨(h.1.and k.1).mono fun _ h => Sum.forall.2 h, fun a => ((h.2 a).and (k.2 a)).mono fun _ h => (h.1.and h.2).mono fun _ h => Sum.forall.2 h⟩

theorem smul {c : ∀ i, κ i → Qbar} {𝕜 : Coef} {C : ℝ} (k : ∀ᶠ i in σ.𝒰, ∀ u, c i u ∈ disc num 𝕜 (C * σ.N i)) : y.Sections num H fun i u => c i u • f i u :=
  ⟨h.1.mono fun _ h _ => Submodule.smul_mem _ _ (h _), fun a => by
    simp only [Pi.smul_apply, smul_eq_C_mul]
    exact .mul (.of (𝕜 := 𝕜) (ρ := 0) C (k.mono fun _ k u => grows_monomial (by simpa using k u))) (h.2 a)⟩

theorem exists_basis [∀ i, Finite (κ i)] : ∃ (r : σ → ℕ) (e : ∀ i, Fin (r i) → κ i) (T : ∀ i, Matrix (Fin (r i)) (κ i) Qbar),
    (∀ i, LinearIndependent Qbar (f i ∘ e i)) ∧ (Ordinary fun i => (T i).map num) ∧ ∀ i v, f i v = ∑ u, T i u v • f i (e i u) := by
  choose r e c indep l s using fun i => exists_select ((NormedField.toAbsoluteValue Cl).comp num.injective) (f i) (Set.finite_range _)
  obtain ⟨B, b⟩ := (h.2 0).exists
  refine ⟨r, e, fun i => (Matrix.of (c i))ᵀ, indep, .of_le (r := 1) B.1 ?_, s⟩
  filter_upwards [h.1, b] with i m b u v
  let k := B.1.field.toSubfield.comap num
  obtain ⟨p, q⟩ := (Algebra.linearMap k Qbar).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have lin (x) (z : k) : (p (x * z)).1 = p x * z := by rw [mul_comm, mul_comm _ z.1]; exact congr($(p.map_smul z x).1)
  obtain ⟨G, n, t⟩ := sub_mem (m v) (sum_mem (t := .univ) fun u _ => Submodule.smul_mem _ (p (c i v u)).1 (m (e i u)))
  obtain ⟨Q, -, inv⟩ := y.exists_inverse
  have z : y.pull (G 0) = 0 := congr($t 0).trans <| sub_eq_zero.2 <| MvPowerSeries.ext fun d => by
    refine congr(($q ⟨_, (b v d).1⟩).1).symm.trans ((congrArg (fun F => (p (coeff d (F 0))).1) (s i v)).trans ?_)
    simp [fun x u => lin x ⟨_, (b u d).1⟩]
  rw [A.eq_zero_of_jet n (a := 0) (by rw [← inv (G 0), z, map_zero]), map_zero, eq_comm, sub_eq_zero, s i v] at t
  exact ⟨show c i v u ∈ k from Fintype.linearIndependent_iffₛ.1 (indep i) _ _ t u ▸ Subtype.prop _, (l i v u).trans (by simp)⟩

end Polarised.Sections

namespace Monomials
variable (h : Monomials A Λ H F) (y : Polarised A)
include h

theorem mem : ∀ᶠ i in σ.𝒰, ∀ u, F i u ∈ A.Θ Λ (H i) ∧ H i ∈ classes A Λ := by
  obtain ⟨s, C, -, a, h⟩ := h
  filter_upwards [h] with i h u
  obtain ⟨m, h, -, e, f⟩ := h u
  rw [← e, ← f]; clear e f
  induction m using Multiset.induction with
  | empty => exact ⟨one_mem_Θ, zero_mem _⟩
  | cons x m ih =>
    rw [Multiset.forall_mem_cons] at h
    simpa using ⟨A.mul_mem_Θ (a x h.1).2 (ih h.2).1, add_mem ⟨(a x h.1).1.1.1, (a x h.1).1.2⟩ (ih h.2).2⟩

variable [A.Algebraic]

theorem mild [SteinbergRankThree.Datum] (num a) (φ : MvPowerSeries ι Qbar →* MvPowerSeries ι Qbar) (c : ∀ f, Converges num f → Converges num (φ f)) : Mild num fun i u => φ (F i u a) :=
  let ⟨_, C, f, s, h⟩ := h
  .prod f (fun x m => c _ (converges_jet num (s x m).1 (s x m).2 a)) C (h.mono fun _ h u => (h u).imp fun _ ⟨a, b, _, e⟩ =>
    ⟨a, b, by simp [← e, Pi.multiset_prod_apply, map_multiset_prod]⟩)

theorem mild_framed [SteinbergRankThree.Datum] (num a) : Mild num fun i u => y.framed F i u a := h.mild num a y.pull fun _ c => c.pull (.ofMatrix _)

variable [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

theorem exists_rows (a) : ∃ m : ∀ i, Matrix (κ i) (κ i) Qbar, Adm m ∧ (∀ᶠ i in σ.𝒰, y.vanishingCombinations F a i = LinearMap.ker (m i).mulVecLin) ∧
    ∀ [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [Complete K] [AdicAction σ K] (num) {R : Chart κ}, Full K R →
      rowKer (y.rows num (y.framed F) a) K R = rowKer (fun i => (m i).map num) K R := by
  classical
  obtain ⟨u, x, adm, unit, pres, c⟩ := y.exists_adm h a.1 a.2
  obtain ⟨m, k, e⟩ := adm.low
  have t : ∀ᶠ i in σ.𝒰, y.vanishingCombinations F a i = LinearMap.ker (m i).mulVecLin := e.mono fun i e => e ▸ Submodule.ext fun v => by
    have (f : MvPowerSeries ι Qbar) : u i * f ∈ above y.weight (a.2 * σ.N i) ↔ f ∈ above y.weight (a.2 * σ.N i) :=
      ⟨fun h => by simpa [← mul_assoc] using mul_above y.weight_pos (unit i).unit⁻¹.1 h, mul_above y.weight_pos _⟩
    rw [y.mem_vanishingCombinations, ← y.pull_mem_above, ← this, ← pres]
    simp [mem_above, funext_iff, mulVec, dotProduct, Finset.mul_sum, mul_comm (v _)]
  refine ⟨m, k, t, fun {_ K _ _ _} num R f => le_antisymm (.trans (Controls.rowKer_le ?_) (adm.rowKer_le f num (k.isRows _) (e.mono fun _ => le_of_eq))) ?_⟩
  · have n := f.nonempty
    exact (((leads_self₂ num y.weight a.2 _).mul y.weight_pos (g := fun i _ => u i) ((c num).1.of_mem (n.mono fun _ n _ h _ => h n.some))).pull y.weight_pos (c num).2
      fun _ _ _ => (pres ..).2).rows (.of_forall fun i d => ⟨(), d, fun _ => (ite_eq_left ((Set.Finite.mem_toFinset _).1 d.2)).symm⟩)
  have r := (h.mild_framed y num a.1).isRows y.weight_pos a.2
  have e : jetRows num y.weight a.2 (y.framed F · · a.1) =
      fun i => (Matrix.of fun d u => if Finsupp.weight y.weight d < a.2 * σ.N i then coeff d (y.pull (F i u a.1)) else 0).map num := by
    ext; simp [jetRows, apply_ite num, Polarised.framed]
  rw [Polarised.rows]; rw [e] at r ⊢
  refine k.rowKer_le f num r (t.mono fun i t => t ▸ fun v m => funext fun d => ?_)
  simpa [mulVec, dotProduct, mul_comm (v _), Polarised.pull] using y.mem_ideal.1 (y.mem_vanishingCombinations.1 m) d

theorem low (a) : Low (y.vanishingCombinations F a) := (h.exists_rows y a).imp fun _ => .imp_right And.left

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [Complete K] [AdicAction σ K] {R : Chart κ}

theorem tendsto_rk (num) (f : Full K R) (a) :
    Tendsto (fun i => (Module.finrank Qbar (y.vanishingCombinations F a i) / card (κ i) : ℝ)) σ.𝒰 (𝓝 (rk (rowKer (y.rows num (y.framed F) a) K R))) :=
  let ⟨_, k, e, t⟩ := h.exists_rows y a; t num f ▸ k.tendsto_rk f num e

theorem map_config {L : Lin} [World L] {W : AllFields σ L} (j : AdicEmb W K) (γ) (f : IsFull W R) :
    (Config.ofSubspaces W γ R (y.vanishingCombinations F)).map j.toSitedFieldEmbedding = .ofRows K R (y.rows (j.num.comp γ) (y.framed F)) :=
  Config.ext rfl (funext fun a => let ⟨_, k, e, t⟩ := h.exists_rows y a; (j.map_admissibleCommonKer f k e).trans (t _ (j.full f)).symm)

end Monomials

namespace Classes
variable {y : Polarised A} (c : Classes A y.Λ L H)
include c

theorem exists_eventually_kernels_eq_bot [∀ i, Fintype (κ i)] (z : 0 ≤ w) (p : (w • y.pol - L).PosSemidef) (m : ∀ᶠ i in σ.𝒰, ∀ u, F i u ∈ A.Θ y.Λ (H i))
    (indep : ∀ᶠ i in σ.𝒰, LinearIndependent Qbar (F i)) (a) : ∃ ν, ∀ᶠ i in σ.𝒰, y.vanishingCombinations F (a, ν) i = ⊥ := by
  obtain ⟨R, r⟩ := y.exists_covers
  refine ⟨32 * (w + 1) * R + 1, ?_⟩
  filter_upwards [m, indep, c.1, c.eventually_le (w := w + 1) y.posDef.1 (by convert y.posDef.add_posSemidef p using 1; module)] with i m indep c l
  have := σ.N_pos i
  refine eq_bot_iff.2 fun x h => funext (Fintype.linearIndependent_iff.1 indep x ?_)
  have s := sum_mem (t := .univ) fun u _ => Submodule.smul_mem _ (x u) (m u)
  refine r.eq_zero (ν := (32 * (w + 1) * R + 1) * σ.N i) (by positivity) l s (by rify at this; linarith) a fun b k => ?_
  obtain ⟨t, e⟩ := exists_smul_jet (c.2.rational c.1) (Λ := y.Λ) (a := a) (b := a + b) (by simpa)
  exact e _ s ▸ Submodule.smul_mem _ t (by simpa using y.mem_vanishingCombinations.1 h)

theorem exists_invertible [A.Algebraic] [SteinbergRankThree.Datum] (p : L.PosDef) (num) {t : Set V} (fin : t.Finite) : ∃ u : σ → V → MvPowerSeries ι Qbar,
    y.Sections num H (fun i (_ : Unit) => u i) ∧ ∀ a ∈ t, ∃ v : σ → _, Mild num (fun i (_ : Unit) => v i) ∧ ∀ᶠ i in σ.𝒰, v i * u i a = 1 :=
  let ⟨u, m, h⟩ := c.exists_unit p fin.toFinset
  ⟨fun i a => y.pull (u i a), ⟨m.mem.mono fun _ h _ => ⟨_, (h ()).1, rfl⟩, m.mild_framed y num⟩, fun a k => ⟨fun i => (y.pull (u i a))⁻¹,
    m.mild num a ⟨⟨fun f => (y.pull f)⁻¹, by simp⟩, by simp [mul_comm]⟩ fun _ c => (c.pull (.ofMatrix _)).inv,
    h.mono fun _ h => MvPowerSeries.inv_mul_cancel _ (by simpa [Polarised.pull] using h a (by simpa))⟩⟩

end Classes

namespace Polarised.Basis
variable {y : Polarised A} (b : y.Basis σ w) (h : 0 < w)

theorem mem : ∀ᶠ i in σ.𝒰, ∀ u, b.sec i u ∈ A.Θ y.Λ (b.cls i) := b.monomials.mem.mono fun _ h u => (h u).1

theorem sections [A.Algebraic] [SteinbergRankThree.Datum] (num) : y.Sections num b.cls (y.framed b.sec) := ⟨b.mem.mono fun _ h u => ⟨_, h u, rfl⟩, b.monomials.mild_framed y num⟩

include h

theorem sized : Sized (fun i => Fin (b.dim i)) (card ι) (A.vol y.Λ (w • y.pol)) := ⟨A.vol_pos (y.posDef.smul h), by simpa [Torus.vol_smul] using b.tendsto_dim⟩

theorem classes : Classes A y.Λ (w • y.pol) b.cls := ⟨by filter_upwards [b.monomials.mem, (b.sized h).nonempty] with i m n using (m n.some).2, b.tendsto_cls⟩

theorem exists_bot (a) : ∃ ν, ∀ᶠ i in σ.𝒰, y.vanishingCombinations b.sec (a, ν) i = ⊥ := (b.classes h).exists_eventually_kernels_eq_bot h.le (by simpa using .zero) b.mem b.indep a

end SteinbergForms.Theta.Polarised.Basis
