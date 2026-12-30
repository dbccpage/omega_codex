import Gln.GaussianModel.SteinbergForms.Leaf.Morse.ProjectiveModel
import Gln.GaussianModel.SteinbergForms.Leaf.Morse.CodimensionThreePoles
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Dimension
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Length
import Mathlib.RingTheory.Jacobson.Artinian
namespace SteinbergForms.Leaf.Morse
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter RamanujanBound RamanujanBound.Variety MvPolynomial
open scoped NNReal Topology
noncomputable section
variable [SteinbergRankThree.Datum] {x y : ℂ_[ℓ]}

def valuationIntegers₄ : ValuationSubring ℂ_[ℓ] := NormedField.valuation.valuationSubring

def Res := IsLocalRing.ResidueField valuationIntegers₄
instance : Field Res := inferInstanceAs (Field (IsLocalRing.ResidueField _))

def residue : valuationIntegers₄ →+* Res := IsLocalRing.residue _

def res (x : ℂ_[ℓ]) : Res := if h : ‖x‖₊ ≤ 1 then residue ⟨x, h⟩ else 0

theorem res_coe (x : valuationIntegers₄) : res x = residue x := dite_eq_left x.2

theorem res_eq_zero (h : ‖x‖₊ ≤ 1) : res x = 0 ↔ ‖x‖₊ < 1 := by
  rw [res_coe ⟨x, h⟩]; exact (IsLocalRing.residue_eq_zero_iff _).trans (Valuation.mem_maximalIdeal_iff ..)

theorem res_ne_zero (h : ‖x‖₊ ≤ 1) : res x ≠ 0 ↔ ‖x‖₊ = 1 := by rw [Ne, res_eq_zero h, h.not_lt_iff_eq]

theorem res_mul (h : ‖x‖₊ ≤ 1) (k : ‖y‖₊ ≤ 1) : res (x * y) = res x * res y := by
  rw [res_coe ⟨x, h⟩, res_coe ⟨y, k⟩, ← map_mul, ← res_coe]; rfl

theorem res_div (h : ‖x‖₊ ≤ 1) (k : ‖y‖₊ = 1) : res (x / y) = res x / res y :=
  eq_div_of_mul_eq ((res_ne_zero k.le).2 k) (by rw [← res_mul (by simpa [k]) k.le, div_mul_cancel₀ _ (nnnorm_pos.1 (k ▸ one_pos))])

theorem res_congr (h : ‖x‖₊ ≤ 1) (l : ‖x - y‖₊ < 1) : ‖y‖₊ ≤ 1 ∧ res x = res y := by
  have k : y ∈ valuationIntegers₄ := sub_sub_cancel x y ▸ sub_mem (show x ∈ valuationIntegers₄ from h) (show x - y ∈ valuationIntegers₄ from l.le)
  refine ⟨k, ?_⟩
  rw [res_coe ⟨x, h⟩, res_coe ⟨y, k⟩, ← sub_eq_zero, ← map_sub, ← res_coe]; exact (res_eq_zero l.le).2 l

theorem nnnorm_up (c : Cl) : ‖toC c‖₊ = ‖c‖₊ := NNReal.eq (norm_toC c)

instance : CharP Res ℓ := (CharP.charP_iff_prime_eq_zero Fact.out).2 <| by
  have : ‖(ℓ : ℂ_[ℓ])‖₊ < 1 := by rw [← map_natCast (toC (K := Cl)), nnnorm_up, SteinbergRankThree.Half.nnnorm_ell]; exact Rigid.inv_ell_lt
  rw [← map_natCast residue, ← res_coe]; exact (res_eq_zero this.le).2 this

instance : Algebra (ZMod ℓ) Res := ZMod.algebra ..

theorem Indep.free {P : Type} {𝒰 : Ultrafilter P} {r} {u : Fin r → P → Res} (h : Indep ℓ 𝒰 u) {t : Fin r → P → ℂ_[ℓ]}
    (e : ∀ i, ∀ᶠ z in 𝒰, ‖t i z‖₊ ≤ 1 ∧ res (t i z) = u i z) : Free (𝒰 : Filter P) t := fun F n => by
  filter_upwards [eventually_all.2 e, Ultrafilter.eventually_not.2 (mt (h _) n)] with z e n
  obtain ⟨a, p, q⟩ : ∃ a : valuationIntegers₄, a = aeval (t · z) F ∧ residue a = aeval u (F.map (Int.castRingHom (ZMod ℓ))) z := by
    clear * - e
    induction F using MvPolynomial.induction_on with
    | C c => exact ⟨c, by simp⟩
    | add _ _ a b => obtain ⟨⟨a, p, q⟩, b, r, s⟩ := And.intro a b; exact ⟨a + b, by simp only [map_add, Pi.add_apply, ← p, ← q, ← r, ← s]; simp⟩
    | mul_X _ i a =>
      obtain ⟨a, p, q⟩ := a
      exact ⟨a * ⟨_, (e i).1⟩, by rw [map_mul, aeval_X, ← p]; rfl, by simp only [map_mul, Pi.mul_apply, q, map_X, aeval_X, ← (e i).2, res_coe ⟨_, (e i).1⟩]⟩
  exact (congrArg (‖·‖₊) (p.trans (congrArg (eval₂Hom · _ F) (Subsingleton.elim ..)))).symm.trans ((res_ne_zero a.2).1 (by rwa [res_coe, q]))

theorem finite_range {𝕜 : SteinbergRankThree.Half.Coef} {R : Type} [CommRing R] (φ : 𝕜.int →+* R) (h : (ℓ : R) = 0) : Finite φ.range := by
  have : Finite (𝕜.int ⧸ Ideal.span {(ℓ : 𝕜.int)}) := Nat.finite_of_card_ne_zero (Nat.cast_ne_zero.1 (one_pos.trans 𝕜.one_lt_residues).ne')
  exact .of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective (.span {(ℓ : 𝕜.int)})
    (fun _ m => Subtype.ext (by obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1 m; simp [h])) φ.rangeRestrict_surjective)

namespace Model
variable {n : ℕ} {Y S : Set (Pt n)} {W : Finset (Block Y)} {d u : W → ℤ} (M : Model W) {𝒰 : Ultrafilter Y}

theorem ev_le (a z) : ‖toC (M.ev a z)‖₊ ≤ 1 := (nnnorm_up _).trans_le (M.layer.le a z)

def red : M.X.A →+* Y → Res := .pi fun z => residue.comp (((toC (K := Cl)).toRingHom.comp ((Pi.evalRingHom _ z).comp M.ev)).codRestrict valuationIntegers₄ (M.ev_le · z))

theorem red_eq (a z) : M.red a z = res (toC (M.ev a z)) := (res_coe ⟨_, M.ev_le a z⟩).symm

theorem red_eq_zero {a z} : M.red a z = 0 ↔ ‖M.ev a z‖₊ < 1 := by rw [red_eq, res_eq_zero (M.ev_le a z), nnnorm_up]

theorem red_ne_zero {a z} : M.red a z ≠ 0 ↔ ‖M.ev a z‖₊ = 1 := by rw [red_eq, res_ne_zero (M.ev_le a z), nnnorm_up]

variable (S) in
abbrev reduction : Reduction Res Y M.X := ⟨{z | z.1 ∈ S}, M.red⟩

theorem nnnorm_var (g z) : ‖M.ev (M.var g).val z‖₊ = ‖g.2.1 z‖₊ / g.1.1.wt z := by
  rw [M.ev_eq (M.var g).mem, nnnorm_nrm, raw, eval_var]; simp [var, wt, Pi.single_apply, -Finset.univ_eq_attach]

variable (W 𝒰) in
theorem _root_.SteinbergForms.Leaf.Morse.Chart.along : ∃ π : Chart W, ∀ᶠ z : Y in 𝒰, z.1 ∈ π.set :=
  Ultrafilter.eventually_exists_iff.1 (.of_forall fun z => ⟨_, Chart.mem_top z.2⟩)

theorem exists_surjective : ∃ θ : MvPolynomial (Var W ⊕ M.κ) M.s.1.int →+* M.X.A, Function.Surjective θ ∧ ∀ y F z, M.eval y (θ F) z = aeval (Sum.elim y M.t · z) F := by
  refine ⟨(sumAlgEquiv M.s.1.int (Var W) M.κ).toRingHom, (sumAlgEquiv ..).surjective, fun y F z => ?_⟩
  change eval₂Hom (eval₂Hom ((Pi.constRingHom ..).comp M.s.1.int.subtype) M.t) y (sumAlgEquiv _ _ _ F) z = _
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ a b => simp only [map_add, Pi.add_apply, a, b]
  | mul_X _ i a => simp only [map_mul, Pi.mul_apply, a]; cases i <;> simp

variable [NeZero n]

theorem good (h : M.s.Affinoid Y) : M.Good := by
  have mono (ρ : Chart W) : M.s.Analytic Y (ρ.mono 1) := Chart.analytic_prod fun b => by simpa using M.has b b.2 _ (ρ b).2
  obtain ⟨c, p, l⟩ := le_wt (1 : W → ℤ)
  have low (π : Chart W) (z m k) := (l z m).trans (Chart.nnnorm_mono (π.set_eq.superset ⟨m, k⟩)).ge
  obtain ⟨θ, onto, e⟩ := M.exists_surjective
  have spans (π : Chart W) : M.s.Spans π.set (Sum.elim (fun g : Var W => g.2.1 / (π g.1).1) M.t) := by
    have k := M.spans.sep h (mono π) mono p fun z m => .inr ⟨_, (l z m).trans (Chart.nnnorm_mono (Chart.mem_top m)).ge⟩
    rw [← π.set_eq] at k
    refine ⟨fun j => (M.analytic_loc (θ (.X j))).congr fun z _ => by simp [loc, e], fun j z m => by simpa [loc, e] using M.loc_le m (θ (.X j)),
      k.dense.imp fun c => .imp_right fun k f a b ε p => ?_⟩
    obtain ⟨F, k⟩ := k f a b ε p
    refine ⟨bind₁ (Sum.elim (fun ρ => ∏ b, .X (.inl ⟨b, ρ b⟩)) (.X <| .inr ·)) F, fun z m => ?_⟩
    rw [aeval_bind₁]; convert k z m using 5; funext j; cases j <;> simp [Chart.mono]
  refine ⟨fun π => (spans π).dense.imp fun c => .imp_right fun k f a b ε p => ?_, fun π 𝔪 _ k => ?_⟩
  · simpa only [onto.exists, loc, e] using k f a b ε p
  have a := h.sep (mono π) mono p (low π)
  rw [← π.set_eq] at a
  simp only [onto.forall, loc, e] at k ⊢
  exact a.exists_point (spans π) (Ideal.comap_isMaximal_of_surjective θ onto (K := 𝔪)) k

theorem exists_ultrafilter [M.Good] {R : Type} [Field R] (π : Chart W) (φ : M.X.A →+* R) (h : ∀ a, (∀ z ∈ π.set, ‖M.loc π a z‖₊ < 1) → φ a = 0) :
    ∃ 𝒰 : Ultrafilter Y, ∀ a, ∀ᶠ z : Y in 𝒰, z.1 ∈ π.set ∧ (‖M.loc π a z‖₊ < 1 ↔ φ a = 0) := by
  have := RingHom.ker_isPrime φ
  let q := Ideal.Quotient.mk (RingHom.ker φ)
  have zero {a} : q a = 0 ↔ φ a = 0 := Ideal.Quotient.eq_zero_iff_mem
  have jac : IsJacobsonRing (M.X.A ⧸ RingHom.ker φ) := by
    obtain ⟨θ, onto, -⟩ := M.exists_surjective
    let ψ := (q.comp θ).comp C
    have := finite_range ψ (map_natCast q ℓ ▸ zero.2 (h _ fun z _ => by simpa using Rigid.inv_ell_lt))
    have t : (ψ.range.subtype.comp ψ.rangeRestrict).FiniteType :=
      RingHom.FiniteType.comp_surjective (g := q.comp θ) (f := algebraMap M.s.1.int _) (RingHom.finiteType_algebraMap.2 inferInstance) (Ideal.Quotient.mk_surjective.comp onto)
    exact t.of_comp_finiteType.isJacobsonRing
  let T (g : (RingHom.ker φ).primeCompl) := {z : Y | z.1 ∈ π.set ∧ (∀ a, φ a = 0 → ‖M.loc π a z‖₊ < 1) ∧ 1 ≤ ‖M.loc π g z‖₊}
  have : (⨅ g, 𝓟 (T g)).NeBot := by
    have le (a b) : 𝓟 (T (a * b)) ≤ 𝓟 (T a) := principal_mono.2 fun z ⟨m, k, l⟩ => ⟨m, k, l.trans (by simpa using mul_le_of_le_one_right' (M.loc_le m b))⟩
    refine iInf_neBot_of_directed' (fun a b => ⟨a * b, le a b, mul_comm b a ▸ le b a⟩) fun g => principal_neBot_iff.2 ?_
    have : q g ∉ (⊥ : Ideal _).jacobson := by rw [jac.out Ideal.isRadical_bot]; exact mt zero.1 g.2
    simp only [Ideal.jacobson, Ideal.mem_sInf, not_forall] at this
    obtain ⟨𝔪, ⟨-, _⟩, o⟩ := this
    have max := Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective (K := 𝔪)
    have mem {a} (h : φ a = 0) : a ∈ 𝔪.comap q := by simp [zero.2 h]
    obtain ⟨z, m, k⟩ := Good.onto π _ max fun a l => mem (h a l)
    obtain ⟨a, b, i, e⟩ := max.exists_inv o
    refine ⟨⟨z, m.1⟩, m, fun a h => k a (mem h), not_lt.1 fun l => ?_⟩
    have := Rigid.add_lt ((nnnorm_mul ..).trans_lt ((mul_le_of_le_one_left' (M.loc_le m a)).trans_lt l)) (k b i)
    rw [← Pi.mul_apply, ← Pi.add_apply, ← map_mul, ← map_add, e] at this; simp at this
  obtain ⟨𝒰, l⟩ := Ultrafilter.exists_le (⨅ g, 𝓟 (T g))
  simp only [le_iInf_iff, le_principal_iff] at l
  refine ⟨𝒰, fun a => ?_⟩
  by_cases o : φ a = 0
  exacts [mem_of_superset (l 1) fun z m => ⟨m.1, iff_of_true (m.2.1 a o) o⟩, mem_of_superset (l ⟨a, o⟩) fun z m => ⟨m.1, iff_of_false m.2.2.not_gt o⟩]

variable (aff : Affinoid Y)
include aff

theorem points_eq [M.Good] {b c : W} (sub : c.1.gens ⊆ b.1.gens) (hu : ∀ z ∈ Y, wt u z = b.1.wt z / c.1.wt z) (hS : ∀ z ∈ Y, z ∈ S ↔ 1 < wt u z) :
    (M.reduction S).points = M.layer.zeros (nrm u 1) := by
  have norm (z) : ‖nrm u 1 z‖₊ = (wt u z)⁻¹ := by simp [nnnorm_nrm]
  refine Set.ext fun x => ⟨fun ⟨𝒰, o⟩ t l => (o.iff t).2 (o.mem.mono fun z m =>
    M.red_eq_zero.2 ((l z).trans_lt (norm z ▸ inv_lt_one_of_one_lt₀ ((hS z z.2).1 m)))), fun h => ?_⟩
  obtain ⟨π, hπ⟩ := M.exists_chart x
  obtain ⟨R, _, φ, ker⟩ : ∃ (R : Type) (_ : Field R) (φ : M.X.A →+* R), ∀ {a}, φ a = 0 ↔ a ∈ x.ideal :=
    ⟨x.ideal.ResidueField, _, algebraMap .., Ideal.algebraMap_residueField_eq_zero⟩
  have ne (b) := mt ker.1 (hπ b)
  obtain ⟨ψ, hC, hX⟩ : ∃ ψ : M.X.A →+* R, (∀ c, ψ (C c) = φ (C c)) ∧ ∀ g, ψ (M.var g).val = φ (M.var g).val / φ (M.var ⟨g.1, π g.1⟩).val :=
    ⟨eval₂Hom (φ.comp C) _, eval₂Hom_C _ _, eval₂Hom_X' _ _⟩
  have form (t : M.X.Form) : ψ t.val = 0 ↔ t.val ∈ x.ideal := by
    rw [← ker, show φ t.val = _ * ψ t.val from map_rescale φ ψ ne (fun c => (hC c).symm)
      (fun g => show φ (M.var g).val = _ * ψ (M.var g).val by rw [hX, mul_div_cancel₀ _ (ne _)]) t.mem]
    exact (mul_eq_zero_iff_left (Finset.prod_ne_zero_iff.2 fun b _ => zpow_ne_zero _ (ne b))).symm
  have one (t) : t ∈ M.units π → ψ t.val = 1 := map_units fun b => (hX _).trans (div_self (ne b))
  obtain ⟨𝒰, k⟩ := M.exists_ultrafilter π ψ fun p l => by
    obtain ⟨t, -, a, ha, e⟩ := M.exists_form π 0 p
    obtain ⟨C, pos, bd⟩ := wt_le u
    let r : M.X.Form := M.monomial π 1 * ⟨_, a, ha⟩
    obtain ⟨m, k⟩ := ((Near.of (M := M) (d := 0) (.const (one_mem _))).eventually aff (t := r) (fun z _ => by
      rw [Form.val_mul, map_mul, Pi.mul_apply, nnnorm_mul]
      by_cases m : z.1 ∈ π.set
      · refine (mul_le_of_le_one_left' (M.layer.le ..)).trans_lt ?_
        rw [M.nnnorm_ev m]; exact (congrArg (‖·‖₊) (e ((Pi.evalRingHom _ z.1).comp (M.loc π)) fun _ => loc_units m)).trans_lt (l z m)
      refine (mul_le_of_le_one_right' (M.layer.le ..)).trans_lt ?_
      rw [M.ev_eq (Form.mem _), nnnorm_nrm, div_lt_one (wt_pos z.2), deg_monomial]
      exact lt_of_not_ge fun h => m (Chart.mem_of_le z.2 (h.trans (by simp [monomial, raw, Chart.mono])))) (inv_pos.2 pos)).exists
    have := (form r).2 (x.isPrime.mem_of_pow_mem m (h (r ^ m) fun z => by
      rw [norm, layer_ev, Form.val_pow, map_pow, Pi.pow_apply, nnnorm_pow]; exact (k z (by simp)).trans (inv_anti₀ (wt_pos z.2) (bd z z.2))))
    rwa [Form.val_mul, map_mul, one _ (M.monomial_mem 1), one_mul, e ψ one] at this
  have iff (t : M.X.Form) : t.val ∈ x.ideal ↔ ∀ᶠ z in 𝒰, M.red t.val z = 0 :=
    eventually_const.symm.trans (eventually_congr ((k t.val).mono fun z m => by rw [red_eq_zero, M.nnnorm_ev m.1, m.2, form]))
  refine ⟨𝒰, ?_, iff⟩
  filter_upwards [k 0, (iff _).1 (h (M.var ⟨b, π c, sub (π c).2⟩) fun z => by
    grw [layer_ev, nnnorm_var, norm, hu z z.2, inv_div, ← c.1.le_wt (π c)])] with z m l
  rw [red_eq_zero, nnnorm_var, div_lt_one (b.1.wt_pos z.2), m.1.2] at l
  exact (hS z z.2).2 (by rwa [hu z z.2, one_lt_div (c.1.wt_pos z.2)])

omit aff [NeZero n] in
theorem proper (h : (M.reduction S).points = M.layer.zeros (nrm u 1)) (l : ∀ j, ∀ z ∈ S, ‖M.t j z‖₊ < 1) : (M.reduction S).Proper where
  upper := h ▸ fun _ _ l m t k => l (m t k)
  finite := fun x ⟨𝒰, o⟩ => by
    let q := Ideal.Quotient.mk (x.ideal.comap (algebraMap M.k M.X.A))
    have zero {a} (h : ∀ z ∈ S, ‖M.ground a z‖₊ < 1) : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 <| (o.iff ⟨0, _, SetLike.algebraMap_mem_graded _ a⟩).2 <|
      o.mem.mono fun z m => M.red_eq_zero.2 (congr(‖$(M.eval_C _ a) z‖₊).trans_lt (h z m))
    let ψ : M.s.1.int →+* _ := q.comp C
    have := finite_range ψ (map_natCast q ℓ ▸ zero fun z _ => by simpa using Rigid.inv_ell_lt)
    have (a : MvPolynomial M.κ M.s.1.int) : q a ∈ ψ.range := a.induction_on (motive := (· ∈ ψ.range.comap q)) (fun c => ⟨c, rfl⟩) (fun _ _ => Subring.add_mem _)
      fun _ j h => Subring.mul_mem _ h ⟨0, ψ.map_zero.trans (zero fun z m => congr(‖$(eval₂Hom_X' _ M.t j) z‖₊).trans_lt (l j z m)).symm⟩
    exact .of_surjective ψ.range.subtype (Ideal.Quotient.mk_surjective.forall.2 fun a => ⟨⟨_, this a⟩, rfl⟩)

theorem not_indep {r} (l : 2 * n ≤ r) (m : (M.reduction S).set ∈ 𝒰) (f : Fin r → Y → Res) (h : ∀ i, (M.reduction S).Reg 𝒰 0 (f i)) : ¬Indep ℓ 𝒰 f := fun I => by
  choose s t d o e using h
  obtain ⟨π, hπ⟩ := Chart.along W 𝒰
  let T := ∏ i, t i
  have V := (π.affinoid aff).sep ⟨_, M.analytic_loc T.val⟩ (fun _ : Unit => (analytic π.set).one_mem) one_pos fun z _ k => by simpa using k ()
  have free := I.free (t := fun i z => toC (M.loc π (s i).val z / M.loc π (t i).val z)) fun i => by
    filter_upwards [hπ, o i, m] with z c o m
    have k := (nnnorm_up _).trans (M.red_ne_zero.1 o)
    have : M.loc π (s i).val z / M.loc π (t i).val z = M.ev (s i).val z / M.ev (t i).val z := by
      simp only [M.ev_eq (Form.mem _), nrm_apply, M.raw_eq_mono_mul_loc c (Form.mem _), d i, add_zero]
      rw [div_div_div_cancel_right₀ (triv_ne z), mul_div_mul_left _ _ (Chart.mono_ne c)]
    rw [this, map_div₀, nnnorm_div, k, div_one, res_div (M.ev_le ..) k, ← red_eq, ← red_eq]
    exact ⟨M.ev_le .., div_eq_of_eq_mul o ((e i z m).trans (mul_comm ..))⟩
  refine l.not_gt (Nat.card_fin r ▸ V.bounded.card_lt (l := .map (↑) (𝒰 : Filter Y)) (t := fun i => M.loc π (s i).val / M.loc π (t i).val) ?_
    (fun i => ⟨_, ((M.analytic_loc _).subset fun _ => And.left).mul (((M.analytic_loc _).subset fun _ => And.left).inv one_pos fun z m => ?_)⟩)
    fun F k => (free F k).mono fun z h => ?_)
  · refine mem_map.2 ?_
    filter_upwards [hπ, eventually_all.2 o] with z c o
    exact ⟨c, fun _ => by rw [← M.nnnorm_ev c, M.red_ne_zero.1 (by simpa [T, Finset.prod_eq_zero_iff] using o)]; simp⟩
  · obtain ⟨c, e⟩ : t i ∣ T := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact le_trans (by simpa [e] using m.2 ()) (mul_le_of_le_one_right' (M.loc_le m.1 c.val))
  · refine (nnnorm_up _).symm.trans (.trans (congrArg _ ?_) h)
    exact (map_aeval _ (toC (K := Cl)).toRingHom F).trans (congrArg (eval₂Hom · _ F) (Subsingleton.elim ..))

end Model
end
end SteinbergForms.Leaf.Morse
