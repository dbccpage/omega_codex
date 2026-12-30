import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Defs
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Limits

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Filter

section General
variable {σ ι κ : Type} {R K : Type*} [CommRing R] [CommRing K]

namespace Germ

def scale (c : R) : Germ Unit Unit R := ⟨fun _ => c • X (), by simp⟩

theorem coeff_scale (c : R) (f : PowerSeries R) (d) : PowerSeries.coeff d ((scale c).pull f) = c ^ d * PowerSeries.coeff d f := by
  rw [← PowerSeries.coeff_rescale, PowerSeries.rescale_eq_subst, pull_eq]; rfl

@[simp] theorem map_scale (j : R →+* K) (c) : (scale c).map j = scale (j c) := by ext1; simp [scale, smul_eq_C_mul]
@[simp] theorem scale_one : scale (1 : R) = .id := by ext1; simp [scale]

theorem coeff_pow_pull (q : ℕ) [NeZero q] (f : PowerSeries R) (d) :
    PowerSeries.coeff d ((pow q).pull f) = if q ∣ d then PowerSeries.coeff (d / q) f else 0 := PowerSeries.coeff_expand q (NeZero.ne q) f

def ofCoeffs (y : ι → ℕ → R) : Germ Unit ι R := ⟨fun i => PowerSeries.mk fun d => if d = 0 then 0 else y i d, fun _ => rfl⟩

theorem coeff_ofCoeffs (y : ι → ℕ → R) (i d) : PowerSeries.coeff d (ofCoeffs y i) = if d = 0 then 0 else y i d :=
  PowerSeries.coeff_mk d fun d => if d = 0 then 0 else y i d
@[simp] theorem constantCoeff_curve (x : Germ Unit ι R) (i) : PowerSeries.constantCoeff (x i) = 0 := x.const i

theorem exists_lift {S : Subring K} (x : Germ σ ι K) (h : ∀ i d, coeff d (x i) ∈ S) : ∃ y : Germ σ ι S, y.map S.subtype = x :=
  ⟨⟨fun i d => ⟨_, h i d⟩, fun i => Subtype.ext (x.const i)⟩, rfl⟩

end Germ

theorem forall_unit {P : (Unit →₀ ℕ) → Prop} : (∀ d, P d) ↔ ∀ d, P (.single () d) := ⟨fun h _ => h _, fun h d => d.unique_single ▸ h _⟩

theorem mem_deep_unit {f : PowerSeries R} {n} : f ∈ deep Unit R n ↔ ∀ d < n, PowerSeries.coeff d f = 0 := by
  rw [mem_deep, forall_unit]; simp [PowerSeries.coeff]

namespace Law
variable [Finite ι] (G : Law ι R)

variable (σ) in
def deepPt (n : ℕ) : AddSubgroup (G.Pt σ) where
  carrier := {x | ∀ i, x.germ i ∈ deep σ R n}
  zero_mem' := by simp
  add_mem' {x y} a b i := by simpa using! Germ.pull_mem_deep (x := x.germ.pair y.germ) (Sum.rec a b) (mem_deep_one.2 (G.add.constantCoeff_apply i))
  neg_mem' a i := by simpa using! Germ.pull_mem_deep a (mem_deep_one.2 (G.neg.constantCoeff_apply i))

def IsLog (j : R →+* K) (L : MvPowerSeries ι K) : Prop := (G.add.map j).pull L = (Germ.proj .inl).pull L + (Germ.proj .inr).pull L

variable {G} {j : R →+* K} {L : MvPowerSeries ι K} (h : G.IsLog j L)

def IsLog.pt : G.Pt σ →+ MvPowerSeries σ K := .mk' (fun x => (x.germ.map j).pull L) fun x y => by
  simpa [← Germ.comp_pull, Pt.germ_add, sum] using congrArg ((x.germ.map j).pair (y.germ.map j)).pull h

theorem IsLog.pt_apply (x : G.Pt σ) : h.pt x = (x.germ.map j).pull L := rfl

theorem IsLog.pt_change [Finite κ] (z : Germ σ κ R) (x) : h.pt (G.change z x) = (z.map j).pull (h.pt x) := by simp [pt_apply, Germ.comp_pull]

end Law
end General

namespace Model
variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] {A : Torus V ι} {B : Torus W κ}
  {Λ : Submodule ℤ V} {Λ' : Submodule ℤ W} {P : QPlace} (X : Model A Λ P) {Y : Model B Λ' P} {n m : ℕ} {y μ : ι → ℕ → Qbar}

theorem isLog (i) : X.law.IsLog P.ring.subtype (X.log i) := X.log_add i

def coeffs : X.law.Pt Unit →+ ι → ℕ → Qbar := .mk' (fun x i d => PowerSeries.coeff d ((X.isLog i).pt x)) fun _ _ => by ext; simp

theorem coeffs_apply (x i d) : X.coeffs x i d = PowerSeries.coeff d (X.log.comp (x.germ.map P.ring.subtype) i) := rfl

theorem ofCoeffs_coeffs (x) : Germ.ofCoeffs (X.coeffs x) = X.log.comp (x.germ.map P.ring.subtype) :=
  Germ.ext fun i => PowerSeries.ext fun d => by simp +contextual [Germ.coeff_ofCoeffs, coeffs_apply, -Germ.comp_apply]

theorem coeffs_one (x i) : X.coeffs x i 1 = ∑ k, jacobian X.log i k * (jacobian x.germ k ()).1 :=
  congr($(Germ.jacobian_comp X.log (x.germ.map P.ring.subtype)) i ())

def curves (n : ℕ) : AddSubgroup (ι → ℕ → Qbar) := (((X.law.map P.res).deepPt Unit n).comap (X.law.mapPt P.res)).map X.coeffs

theorem coeffs_mem (x) : X.coeffs x ∈ X.curves 1 := ⟨x, fun i => mem_deep_one.2 (Germ.constantCoeff_apply ..), rfl⟩

variable {X}

theorem curves_anti (h : m ≤ n) : X.curves n ≤ X.curves m := AddSubgroup.map_mono fun _ a i => deep_anti h (a i)

theorem mem_curves : y ∈ X.curves n ↔ (∀ i, y i 0 = 0) ∧ ∀ i d, PowerSeries.coeff d (X.log.inv.comp (.ofCoeffs y) i) ∈ P.ring ∧
    (d < n → P.v (PowerSeries.coeff d (X.log.inv.comp (.ofCoeffs y) i)) < 1) := by
  classical
  refine ⟨?_, fun ⟨z, h⟩ => ?_⟩
  · rintro ⟨x, h, rfl⟩
    rw [ofCoeffs_coeffs, ← Germ.comp_assoc, Germ.inv_comp X.isUnit_jacobian, Germ.id_comp]
    exact ⟨by simp [coeffs_apply, -Germ.comp_apply], fun i d => ⟨Subtype.prop _, fun l => P.res_eq_zero.1 (mem_deep_unit.1 (h i) d l)⟩⟩
  · obtain ⟨x, e⟩ := (X.log.inv.comp (.ofCoeffs y)).exists_lift (S := P.ring) fun i => forall_unit.2 fun d => (h i d).1
    rw [← e] at h
    refine ⟨⟨x⟩, fun i => mem_deep_unit.2 fun d l => P.res_eq_zero.2 ((h i d).2 l), funext₂ fun i d => ?_⟩
    rw [coeffs_apply, e, ← Germ.comp_assoc, Germ.comp_inv X.isUnit_jacobian, Germ.id_comp, Germ.coeff_ofCoeffs]; simp +contextual [z]

theorem mem_curves_of_tends {I : Type*} {l : Filter I} [l.NeBot] {x : I → ι → ℕ → Qbar} (h : ∀ a, x a ∈ X.curves n)
    (t : ∀ i d, P.Tends l (x · i d) (y i d)) : y ∈ X.curves n := by
  have a (e : ι →₀ ℕ) : ∀ d, P.Tends l (fun a => PowerSeries.coeff d ((Germ.ofCoeffs (x a)).mono e)) (PowerSeries.coeff d ((Germ.ofCoeffs y).mono e)) := by
    induction e using exponent_induction with
    | zero => exact fun d => .of_eq (by simp)
    | step e i k =>
      simp only [Germ.mono_add, Germ.mono_single, pow_one, PowerSeries.coeff_mul, Germ.coeff_ofCoeffs]
      exact fun d => .sum _ fun j => (k _).mul (by split_ifs; exacts [.const, t ..])
  have b i d : P.Tends l (fun a => PowerSeries.coeff d (X.log.inv.comp (.ofCoeffs (x a)) i)) (PowerSeries.coeff d (X.log.inv.comp (.ofCoeffs y) i)) := by
    simp only [Germ.comp_apply, PowerSeries.coeff, Germ.coeff_pull]
    exact .sum _ fun e => .mul .const (a e d)
  simp only [mem_curves] at h ⊢
  refine ⟨fun i => ?_, fun i d => ⟨(b i d).mem_ring fun a => ((h a).2 i d).1, fun l => (b i d).v_lt fun a => ((h a).2 i d).2 l⟩⟩
  by_contra z
  exact ((t i 0).v_lt (ε := P.v (y i 0)) fun a => by simpa [(h a).1] using P.v.pos_iff.2 z).false

def spread (q : ℕ) (y : ι → ℕ → Qbar) (i : ι) (d : ℕ) : Qbar := if q ∣ d then y i (d / q) else 0

theorem spread_mem (q : ℕ) [NeZero q] : spread q y ∈ X.curves (q * n) ↔ y ∈ X.curves n := by
  have z := NeZero.ne q
  have e : Germ.ofCoeffs (spread q y) = (Germ.ofCoeffs y).comp (.pow q) := Germ.ext fun i => PowerSeries.ext fun d => by
    simp only [Germ.comp_apply, Germ.coeff_pow_pull, Germ.coeff_ofCoeffs, spread]
    obtain ⟨d, rfl⟩ | h := em (q ∣ d) <;> simp [*]
  simp only [mem_curves, e, ← Germ.comp_assoc, Germ.comp_apply _ (.pow q), Germ.coeff_pow_pull]
  refine and_congr (by simp [spread]) (forall_congr' fun i => ⟨fun h d => by simpa [z, z.pos] using h (q * d), fun h d => ?_⟩)
  obtain ⟨d, rfl⟩ | k := em (q ∣ d)
  exacts [by simpa [z, z.pos] using h d, by simp [k]]

theorem Lifts.coeffs {T ψ} (h : X.Lifts Y T ψ) (x) : Y.coeffs ⟨ψ.comp x.germ⟩ = fun k d => ∑ i, T k i * X.coeffs x i d := by
  ext k d
  rw [coeffs_apply, Germ.map_comp, ← Germ.comp_assoc, h, Germ.comp_assoc, Germ.ofMatrix_comp_apply]; simp [coeffs_apply]

theorem Lifts.mem_curves {T ψ} (h : X.Lifts Y T ψ) (a : y ∈ X.curves n) : (fun k d => ∑ i, T k i * y i d) ∈ Y.curves n := by
  obtain ⟨x, a, rfl⟩ := a
  exact ⟨_, fun k => by simpa using Germ.pull_mem_deep a (mem_deep_one.2 ((ψ.map P.res).constantCoeff_apply k)), h.coeffs x⟩

theorem coeffs_injective : Function.Injective X.coeffs := fun x y e => open Classical in
  Law.Pt.ext (Germ.map_injective P.ring.subtype_injective (Germ.comp_cancel X.isUnit_jacobian (by simp only [← ofCoeffs_coeffs, e])))

theorem Lifts.mem_two {T ψ} {q : ℕ} [NeZero q] (h : X.Lifts X T ψ) (f : ψ.map P.res = .pow q) (a : y ∈ X.curves 0)
    (b : (fun k d => ∑ i, T k i * y i d) ∈ X.curves (q + 1)) : y ∈ X.curves 2 := by
  obtain ⟨x, -, rfl⟩ := a
  obtain ⟨x', b, e⟩ := b
  obtain rfl := coeffs_injective (e.trans (h.coeffs x).symm)
  refine ⟨x, fun i => ?_, rfl⟩
  have : (x.germ i).map P.res ^ q ∈ deep Unit _ (q + 1) := by simpa [f] using b i
  rw [mem_deep_iff, ← PowerSeries.order_eq_order, PowerSeries.order_pow, PowerSeries.order_eq_order] at this
  by_contra l
  have l : ((x.germ i).map P.res).order ≤ 1 := Order.le_of_lt_add_one (not_le.1 (mt mem_deep_iff.2 l))
  have := this.trans (nsmul_le_nsmul_right l q)
  rw [nsmul_one, Nat.cast_le] at this; omega

variable (X) in
def mult : Subring (ι → ℕ → Qbar) where
  carrier := {μ | (∀ i d, P.v (μ i d) ≤ 1) ∧ ∀ n, ∀ y ∈ X.curves n, μ * y ∈ X.curves n}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' a b := ⟨fun i d => P.v.map_add_le (a.1 i d) (b.1 i d), fun n y h => add_mul _ _ y ▸ add_mem (a.2 n y h) (b.2 n y h)⟩
  neg_mem' := by simp
  mul_mem' a b := ⟨fun i d => P.v.integer.mul_mem (a.1 i d) (b.1 i d), fun n y h => mul_assoc _ _ y ▸ a.2 n _ (b.2 n y h)⟩

theorem inv_mem_mult (h : μ ∈ X.mult) : (fun i d => if P.v (μ i d) = 1 then (μ i d)⁻¹ else 0) ∈ X.mult :=
  ⟨fun i d => by dsimp only; split_ifs <;> simp [*], fun n y a => mem_curves_of_tends (fun k : ℕ => (pow_mem h (k.factorial - 1)).2 n y a)
    fun i d => (QPlace.tends_pow_pred (h.1 i d)).mul .const⟩

theorem mem_curves_of_smul {k : ℕ} (c : k.Coprime P.p) (h : (k : Qbar) • y ∈ X.curves n) : y ∈ X.curves n := by
  have e := P.v_natCast_eq.2 c
  have z : (k : Qbar) ≠ 0 := fun z => by simp [z] at e
  convert (inv_mem_mult (natCast_mem X.mult k)).2 n _ h
  ext; simp [e, inv_mul_cancel_left₀ z]

theorem pow_mem_mult (c : P.ring) : (fun _ d => c.1 ^ d) ∈ X.mult := by
  refine ⟨fun _ d => P.v_le (c ^ d), ?_⟩
  rintro n _ ⟨x, h, rfl⟩
  exact ⟨X.law.change (.scale c) x, fun i => by simpa using (Germ.scale (P.res c)).pull_deep (h i), by
    ext; simp [coeffs, Law.IsLog.pt_change, Germ.coeff_scale]⟩

open Classical in
variable (X) in
def Cuts (S : ι → ℕ → Prop) : Prop := (fun i d => if S i d then 1 else 0) ∈ X.mult

theorem Cuts.not {S} (h : X.Cuts S) : X.Cuts (¬S · ·) := by
  unfold Cuts; convert sub_mem (one_mem _) h using 1
  ext i d; by_cases h : S i d <;> simp [h]

theorem cuts_small (h : μ ∈ X.mult) : X.Cuts fun i d => P.v (μ i d) < 1 := by
  unfold Cuts; convert sub_mem (one_mem _) (mul_mem h (inv_mem_mult h)) using 1
  ext i d
  obtain l | e := (h.1 i d).lt_or_eq
  exacts [by simp [l, l.ne], by simp [e, show μ i d ≠ 0 from fun z => by simp [z] at e]]

theorem cuts_forall {I : Type} {S : I → ι → ℕ → Prop} (h : ∀ a, X.Cuts (S a)) : X.Cuts fun i d => ∀ a, S a i d := by
  refine ⟨fun i d => by dsimp only; split_ifs <;> simp, fun n y m => mem_curves_of_tends (l := atTop)
    (fun s : Finset I => (prod_mem (t := s) fun a _ => h a).2 n y m) fun i d => .mul (.of_eq ?_) .const⟩
  by_cases k : ∀ a, S a i d
  · simp [k]
  · obtain ⟨a, z⟩ := not_forall.1 k
    filter_upwards [eventually_ge_atTop {a}] with s l
    simp only [Finset.prod_apply, k, ite_false]; exact Finset.prod_eq_zero (i := a) (by simpa using l) (by simp [z])

theorem cuts_typical : X.Cuts fun _ d => ∃ j, P.p ^ j = d := by
  have a (q : {q : ℕ // q.Prime ∧ q ≠ P.p}) : X.Cuts fun _ d => q.1 ∣ d := by
    have : NeZero (q.1 : P.Res) := ⟨by rw [Ne, CharP.cast_eq_zero_iff _ P.p, Nat.prime_dvd_prime_iff_eq P.prime q.2.1]; exact q.2.2.symm⟩
    obtain ⟨c, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot P.Res q
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective c
    convert cuts_small (sub_mem (pow_mem_mult (X := X) c) (one_mem _)) using 3 with i d
    rw [← h.pow_eq_one_iff_dvd]; simpa using P.res_eq_res (x := c ^ d) (y := 1)
  convert cuts_forall fun q => (a q).not using 3 with i d
  refine ⟨by rintro ⟨j, rfl⟩ q h; exact q.2.2 (Nat.prime_eq_prime_of_dvd_pow q.2.1 P.prime h), fun h => ⟨_, (Nat.eq_prime_pow_of_unique_prime_dvd ?_
    fun {q} a b => by_contra fun c => h ⟨q, a, c⟩ b).symm⟩⟩
  obtain ⟨q, l, a⟩ := Nat.exists_infinite_primes (P.p + 1)
  rintro rfl; exact h ⟨q, a, by omega⟩ (dvd_zero _)

theorem defect_mem (h : y ∈ X.curves 0) (n) : (fun i d => (if P.p ∣ d then 0 else P.p : Qbar) * y i d) ∈ X.curves n := by
  classical
  obtain ⟨x, -, rfl⟩ := h
  obtain ⟨ζ, r⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar P.p
  let O := P.v.valuationSubring
  let j : P.ring →+* O := P.ring.subtype.codRestrict O P.v_le
  let z : O := ⟨ζ, P.v_le_of_isIntegral (r.isIntegral P.prime.pos)⟩
  let x' := X.law.mapPt j x
  let δ := ∑ k ∈ Finset.range P.p, (x' - (X.law.map j).change (.scale (z ^ k)) x')
  have a {L} (l : (X.law.map j).IsLog O.subtype L) d :
      PowerSeries.coeff d (l.pt δ) = (if P.p ∣ d then 0 else P.p : Qbar) * PowerSeries.coeff d (l.pt x') := by
    simp only [δ, map_sum, map_sub, l.pt_change, Germ.map_scale, Germ.coeff_scale, map_pow, pow_right_comm _ _ d, Finset.sum_sub_distrib, ← Finset.sum_mul]
    simp only [← r.pow_eq_one_iff_dvd]
    split_ifs with e
    · simp [z, e]
    · rw [show O.subtype z = ζ from rfl, geom_sum_eq e, pow_right_comm _ d]; simp [r.pow_eq_one]
  have e : Germ.ofCoeffs (fun i d => (if P.p ∣ d then 0 else P.p : Qbar) * X.coeffs x i d) = X.log.comp (δ.germ.map O.subtype) :=
    Germ.ext fun i => PowerSeries.ext fun d => (Germ.coeff_ofCoeffs ..).trans ((ite_eq_right_iff.2 (by simp +contextual)).trans (a (X.isLog i) d).symm)
  rw [mem_curves, e, ← Germ.comp_assoc, Germ.inv_comp X.isUnit_jacobian, Germ.id_comp]
  have small {w : O} : IsLocalRing.residue O w = 0 ↔ P.v w < 1 := (IsLocalRing.residue_eq_zero_iff _).trans P.v.mem_maximalIdeal_iff
  refine ⟨by simp, fun i d => ⟨P.mem_ring.2 ⟨Subtype.prop (PowerSeries.coeff d (δ.germ i)), fun σ s => ?_⟩, fun _ => small.1 ?_⟩⟩
  · have f : σ.comp P.ring.subtype = P.ring.subtype := RingHom.ext fun w => (P.mem_ring.1 w.2).2 σ s
    have : (δ.germ.map O.subtype).map σ = δ.germ.map O.subtype :=
      Germ.comp_cancel (z := X.log.map σ) (X.isUnit_jacobian.map σ.mapMatrix) <| Germ.ext fun i => PowerSeries.ext fun d => by
        have l : X.law.IsLog P.ring.subtype (X.log.map σ i) := by
          simpa [Germ.map_pull, Germ.map_map, f, Law.IsLog] using congrArg (MvPowerSeries.map σ) (X.log_add i)
        have : l.pt x = ((X.isLog i).pt x).map σ := by simp [Law.IsLog.pt_apply, Germ.map_pull, Germ.map_map, f]
        rw [← Germ.map_comp]
        refine (congrArg σ (a (X.isLog i) d)).trans (((map_mul ..).trans ?_).trans (a l d).symm)
        exact congrArg₂ _ (by simp [apply_ite σ]) congr(PowerSeries.coeff d $this.symm)
    exact congr(PowerSeries.coeff d ($this i))
  · have : CharP (IsLocalRing.ResidueField O) P.p := (CharP.charP_iff_prime_eq_zero P.prime).2 (by simpa using (small (w := P.p)).2 P.v_lt)
    have one : IsLocalRing.residue O z = 1 := frobenius_inj _ P.p (by
      simp only [frobenius_def, ← map_pow, show z ^ P.p = 1 from Subtype.ext r.pow_eq_one, map_one])
    have : (X.law.map j).mapPt (IsLocalRing.residue O) δ = 0 :=
      (map_sum ..).trans (Finset.sum_eq_zero fun k _ => by rw [map_sub, sub_eq_zero]; ext1; simp [one])
    exact congr(PowerSeries.coeff d (($this).germ i))

end Model
end SteinbergForms.Abelian
