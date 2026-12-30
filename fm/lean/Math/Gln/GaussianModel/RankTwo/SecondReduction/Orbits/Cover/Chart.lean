import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.Arcs
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.DigitsBasis
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Moduli

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations Maass Planes Filter Polynomial Topology RankTwoForms.Integers.Orbits RankTwoForms.Integers.Orbits.Cover
open GaussianFoundations.Motives (Qbar)
open Angle (Jordan tile node jordan_tile jordan_univ volume_tile)
open MeasureTheory (volume)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Far W} [F.Principal] [Countable F.I] {a b α : F.I → Qbar} {s : Set Angle} {t ε : ℝ}
  {κ κ' : Type} [Finite κ] [Finite κ'] {f m : F.scale → Qbar[X]} {T : F.scale → Qbar[X] → Qbar[X]}

omit [Sheaves L] [Places L] in
theorem isOper_digits_at (p q c) : IsOper (W.Integral (W.primes.div p)) fun _ => digits q c := isOper_digits fun _ B n s h =>
  integral_int_at (B := B.natAbs) _ s (.of_forall fun i => (h i).trans (by simpa using le_abs_self (B ^ n i)))

omit [Countable F.I] in
theorem two_le_q (i) : 2 ≤ (F.q i : ℕ) := (F.prime_q i).two_le

theorem isMonic_high (h : IsMonic F.Integral F.low m t) : IsMonic F.Integral F.high (fun i => expand _ (F.q i.1) (m i)) t :=
  h.expand_seq (q := fun i : F.scale => F.q i.1) fun _ => rfl

theorem Polys.rem_high (P : F.Polys) (h : IsMonic F.Integral F.low m t) :
    (P.low.rem κ m = P.high.rem κ fun i => expand _ (F.q i.1) (m i)) ∧ P.low.res.rem κ m = P.high.res.rem κ fun i => expand _ (F.q i.1) (m i) :=
  P.oper_eq h.rem (isMonic_high h).rem fun i j _ l => (expand_div_mod l (h.monic i) j).2

variable (F) in
structure Chart extends F.Polys where
  c : F.I → ℤ
  unit : ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ c i

namespace Chart
variable (P : F.Chart)

def u (i : F.I) : Qbar[X] := coord (F.q i) (P.c i)

abbrev Φ (i : F.scale) : Qbar[X] → Qbar[X] := ofDigitBasis (F.q i.1) (P.c i.1)

abbrev Ψ (i : F.scale) : Qbar[X] → Qbar[X] := digits (F.q i.1) (P.c i.1)

theorem u_mem : P.u ∈ F.bases := by
  have x {n} := linear_pow_mem (F := F) (one_mem _) (zero_mem _) (n := n)
  convert mul_mem (C_mem_bases (F.inv_mem P.unit)) (sub_mem (@x 1 fun i => (F.q i).2) (x fun _ => le_rfl))
  ext1; simp [u, coord]

theorem c_ne : ∀ᶠ i : F.scale in F.scale.𝒰, P.c i.1 ≠ 0 := eventually_along.2 (P.unit.mono fun _ h => .of_forall fun _ e => h (by simp_all))

theorem degree_Φ (i p) : (P.Φ i p).degree ≤ p.degree := degree_ofDigitBasis _ (two_le_q _)

theorem degree_Ψ (i p) : (P.Ψ i p).degree ≤ p.degree := degree_digits ..

theorem isOper_Φ : IsOper F.Integral P.Φ :=
  isOper_along_of_le (fun _ => LinearMap.isLinear _) (P.unit.mono fun i h => by
    unfold Φ; exact isOper_ofDigitBasis (q := F.q i) (c := P.c i) (powers_inv_int (p := F.p i) h)) P.degree_Φ

theorem isOper_Ψ : IsOper F.Integral P.Ψ :=
  isOper_along_of_le (fun _ => LinearMap.isLinear _) (.of_forall fun i => by unfold Ψ; exact isOper_digits_at (F.p i) (F.q i) (P.c i)) P.degree_Ψ

theorem run_Ψ_Φ (y) : P.high.res.run P.Ψ (P.high.res.run P.Φ y) = y := by
  rw [Acts.run_run _ P.isOper_Ψ P.isOper_Φ, Acts.run_congr _ (P.isOper_Ψ.comp P.isOper_Φ) .id (P.c_ne.mono fun _ h _ => digits_ofDigitBasis _ (two_le_q _) h), Acts.run_id]

theorem run_Φ_Ψ (y) : P.high.res.run P.Φ (P.high.res.run P.Ψ y) = y := by
  rw [Acts.run_run _ P.isOper_Φ P.isOper_Ψ, Acts.run_congr _ (P.isOper_Φ.comp P.isOper_Ψ) .id (P.c_ne.mono fun _ h _ => ofDigitBasis_digits _ (two_le_q _) h), Acts.run_id]

variable (κ) in
def toZ : (κ → F.K.Res.M) →+ P.high.res.Whole := (P.high.res.run P.Φ).comp (P.high.res.emb κ)

variable (κ) in
def toU : P.high.res.Whole →+ κ → F.K.Res.M := (P.high.res.proj κ).comp (P.high.res.run P.Ψ)

@[simp] theorem toU_toZ (x) : P.toU κ (P.toZ κ x) = x := by simp [toU, toZ, run_Ψ_Φ]

theorem toZ_eq (x) : P.toZ κ x = P.high.res.emb κ (P.high.res.oper κ κ P.Φ x) := (Acts.emb_oper_of_le _ P.isOper_Φ P.degree_Φ x).symm

theorem toU_emb (x) : P.toU κ' (P.high.res.emb κ x) = P.high.res.oper κ κ' P.Ψ x := Acts.proj_run _ P.isOper_Ψ x

theorem toZ_Ψ (x) : P.toZ κ (P.high.res.oper κ κ P.Ψ x) = P.high.res.emb κ x := by
  rw [toZ, AddMonoidHom.comp_apply, Acts.emb_oper_of_le _ P.isOper_Ψ P.degree_Ψ, run_Φ_Ψ]

theorem surjective_Φ : Function.Surjective (P.high.res.oper κ κ P.Φ) := fun x => ⟨_, P.high.res.emb_injective ((P.toZ_eq _).symm.trans (P.toZ_Ψ x))⟩

variable (κ κ' T) in
def conj : F.K.Res.Map κ κ' := P.high.res.oper κ κ' fun i p => P.Ψ i (T i (P.Φ i p))

theorem conj_apply (h : IsOper F.Integral T) (x) : P.conj κ κ' T x = P.toU κ' (P.high.res.run T (P.toZ κ x)) := by
  rw [conj, ← Acts.proj_run _ (P.isOper_Ψ.comp (h.comp P.isOper_Φ)), ← Acts.run_run _ P.isOper_Ψ (h.comp P.isOper_Φ), ← Acts.run_run _ h P.isOper_Φ]; rfl

theorem on_conj (h : IsOper F.Integral T) : On P.low.sites (P.conj κ κ' T).graph := P.sites_high ▸ P.high.on_res_oper (P.isOper_Ψ.comp (h.comp P.isOper_Φ))

theorem toZ_conj (h : IsOper F.Integral T) (d : ∀ i p, (T i p).degree ≤ p.degree) (x) : P.toZ κ (P.conj κ κ T x) = P.high.res.run T (P.toZ κ x) := by
  rw [P.conj_apply h, P.toZ_eq x, ← Acts.emb_oper_of_le _ h d, toU_emb, toZ_Ψ]

theorem injective_subst {k : Qbar} (z : k ≠ 0) (h : b ∈ F.integralSequences) : Function.Injective (P.conj κ κ (F.subst (fun _ => k) b)) := fun x y e => by
  have o := isOper_subst (F.const_mem k) h
  have i := F.const_mem (k : Qbar)⁻¹
  have o' := isOper_subst i (neg_mem (mul_mem i h))
  have r w : P.high.res.run _ (P.high.res.run _ w) = w := (Acts.run_run _ o' o w).trans <| .trans (by
    congr 2; ext1; ext1
    simp only [subst, comp_assoc, add_comp, mul_comp, C_comp, X_comp, mul_add, ← mul_assoc, ← C_mul]; simp [z]) (Acts.run_id _ w)
  have := congrArg (P.toZ κ) e
  rw [P.toZ_conj o degree_subst, P.toZ_conj o degree_subst] at this
  rw [← P.toU_toZ x, ← r (P.toZ κ x), this, r, toU_toZ]

variable (κ a s ε) in
def arc : F.K.Res.Sub κ := (P.high.res.oper κ κ P.Φ).preimage (P.high.res.rem κ (F.modulus a (F.arc 0 s) ε)).ker

theorem mem_arc (h : a ∈ F.integralSequences) (l : Jordan s) (z : 0 ≤ ε) {x} : x ∈ P.arc a s ε κ ↔ P.toZ κ x ∈ P.zeros a s ε := by
  rw [toZ_eq, Acts.emb_mem_ideal _ (isMonic_arc h l z)]; exact Lin.Map.mem_preimage

theorem on_arc (h : a ∈ F.integralSequences) (l : Jordan s) (z : 0 ≤ ε) : On P.low.sites (P.arc a s ε κ) :=
  P.sites_high ▸ (P.high.on_res_oper P.isOper_Φ).preimage ((P.high.on_res_oper (isMonic_arc h l z).rem).preimage (Class.bot _))

theorem rk_preimage_Φ (Y : F.K.Res.Sub κ) : rk ((P.high.res.oper κ κ P.Φ).preimage Y) = rk Y := by
  rw [Lin.Map.rk_preimage, (Lin.Map.surjective_iff _).1 P.surjective_Φ, excess_of_ge₂ le_top]; simp

theorem rk_arc (h : a ∈ F.integralSequences) (l : Jordan s) (z : 0 ≤ ε) (k : ε * volume.real s ≤ Nat.card κ) : rk (P.arc a s ε κ) = Nat.card κ - ε * volume.real s :=
  (P.rk_preimage_Φ _).trans (Acts.rk_ker_rem' _ (isMonic_arc h l z) k)

variable (a α) in
def Over : Prop := α ∈ F.integralSequences ∧ F.Solves a fun i => -(P.c i * α i)

theorem over_zero : P.Over 0 0 := ⟨zero_mem _, by simpa using! Solves.int (F := F) 0⟩

variable {P} in
theorem Over.divides (h : P.Over a α) : F.Divides (F.equation a (F.arc 0 s)) (P.u - fun i => C (α i)) := by
  refine divides_of_eval h.2.1 (fun _ _ h _ => RayPrime.not_dvd_of_mem_arc h) (sub_mem P.u_mem (C_mem_bases h.1)) ?_
  filter_upwards [h.2.eventually, P.unit] with i e c j _
  obtain ⟨y, m, e⟩ := e j
  have z : (P.c i : Qbar) ≠ 0 := fun e => c (by simp_all)
  refine ⟨_, neg_mem (mul_mem (F.mem_integersAtPrime.2 (powers_inv_int c)) m), ?_⟩
  simp only [Pi.sub_apply, u, coord, eval_sub, eval_mul, eval_C, eval_X, eval_pow]
  rw [← neg_sub _ (a i + intEmb j), e]; field_simp; ring

variable {P} in
theorem Over.ker_le (h : P.Over a α) (l : Jordan s) (z : 0 ≤ ε) :
    (P.low.res.rem κ fun i => (X - C (α i.1)) ^ F.low.len ε i).ker ≤ P.arc a s ε κ := fun x m => by
  have q ε (z : 0 ≤ ε) := isMonic_pow (R := F.Integral) (c := fun i => α i.1) (fun n s => by simpa only [C_pow] using Planes.IsPoly.const (F.integral_pow h.1 s)) (F.low.ratio_len z)
  rw [(P.rem_high (q ε z)).2, ← Acts.emb_mem_ideal _ (isMonic_high (q ε z))] at m
  refine (P.mem_arc h.2.1 l z).2 <| h.divides.run_mem P.toPolys (m := fun i => expand _ (F.q i) (X - C (α i))) (t := 1) h.2.1 (F.density_arc 0 l)
    (sub_mem P.u_mem (C_mem_bases h.1)) P.isOper_Φ P.degree_Φ (fun ε z => by simpa only [map_pow, mul_one] using! isMonic_high (q ε z)) (fun i n p => ?_) z
    (by simpa only [map_pow] using! m)
  rw [← map_pow, Φ, ofDigitBasis_expand_mul _ _ (two_le_q _)]; simp [u]

theorem isMonic_power (z : 0 ≤ ε) : IsMonic F.Integral F.high (fun i => expand _ (F.q i.1) (X ^ F.low.len ε i)) ε := isMonic_high (.X_pow (F.low.ratio_len z))

theorem Φ_smul (z : 0 ≤ ε) (y) : P.high.res.run P.Φ (P.high.res.smul (fun i : F.scale => expand _ (F.q i.1) (X ^ F.low.len ε i)) y) =
    P.high.res.smul (F.pow P.u ε) (P.high.res.run P.Φ y) := Acts.run_smul _ P.isOper_Φ (isMonic_power z).poly (isPoly_pow P.u_mem ε)
  (.of_forall fun i p => by rw [Φ, ofDigitBasis_expand_mul _ _ (two_le_q _), X_pow_comp]; rfl) y

theorem raise_eq (z : 0 ≤ ε) (x) : P.low.res.raise κ κ' ε x = P.toU κ' (P.high.res.smul (F.pow P.u ε) (P.toZ κ x)) := by
  have o := IsOper.mul (isMonic_power (F := F) z).poly
  simp only [toU, toZ, AddMonoidHom.comp_apply]
  rw [← P.Φ_smul z, run_Ψ_Φ, Acts.smul, Acts.proj_run _ o, Acts.raise, (P.oper_eq (.mul (.X_pow (F.low.short_len ε))) o fun i j r _ => ?_).2]
  simp only [map_mul, map_pow, expand_X]; ring

theorem mem_deep_iff (z : 0 ≤ ε) {x} : x ∈ P.low.res.deep κ ε ↔ P.toZ κ x ∈ P.high.res.ideal (F.pow P.u ε) := by
  rw [Acts.deep, Acts.cut_eq, (P.rem_high (.X_pow (F.low.ratio_len z))).2, ← Acts.emb_mem_ideal _ (isMonic_power z)]
  refine ⟨fun ⟨w, e⟩ => ⟨_, (P.Φ_smul z w).symm.trans (congrArg _ e)⟩, fun ⟨w, e⟩ => ⟨P.high.res.run P.Ψ w, ?_⟩⟩
  rw [← P.run_Φ_Ψ w, ← P.Φ_smul z] at e
  exact Function.LeftInverse.injective P.run_Ψ_Φ e

theorem arc_eq_deep (z : 0 ≤ ε) (l : ε ≤ Nat.card κ) : P.arc 0 .univ ε κ = P.low.res.deep κ ε :=
  (eq_of_le_of_rk_le (by simpa [Acts.deep, Acts.cut_eq] using P.over_zero.ker_le (κ := κ) jordan_univ z)
    (by rw [P.rk_arc (zero_mem _) jordan_univ z (by simpa), Acts.rk_deep _ z, min_eq_left l]; simp)).symm

theorem zeros_eq (z : 0 ≤ ε) : P.zeros 0 .univ ε = P.high.res.ideal (F.pow P.u ε) := AddSubgroup.ext fun y => by
  obtain ⟨n, ⟨x, rfl⟩, l⟩ := ((P.high.res.exists_emb y).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop ε)).exists
  rw [← toZ_Ψ, ← P.mem_deep_iff z, ← P.mem_arc (zero_mem _) jordan_univ z, P.arc_eq_deep z (by simpa)]

theorem ideal_le_zeros {m} (l : Jordan s) (z : 0 ≤ ε) (k : ε ≤ m) : P.high.res.ideal (F.pow P.u m) ≤ P.zeros 0 s ε :=
  P.zeros_eq (z.trans k) ▸ P.zeros_le (zero_mem _) jordan_univ l s.subset_univ z k

theorem ideal_anti {m} (z : 0 ≤ ε) (k : ε ≤ m) : P.high.res.ideal (F.pow P.u m) ≤ P.high.res.ideal (F.pow P.u ε) :=
  P.zeros_eq z ▸ P.ideal_le_zeros jordan_univ z k

theorem sub_toZ_mem (y) : y - P.toZ κ (P.toU κ y) ∈ P.high.res.ideal (F.pow P.u (Nat.card κ)) := by
  have z : (0 : ℝ) ≤ Nat.card κ := by positivity
  obtain ⟨w, e⟩ := P.high.res.sub_rem_mem (isMonic_power z) (P.high.res.run P.Ψ y)
  refine ⟨_, (P.Φ_smul z w).symm.trans ?_⟩
  have k (i : F.scale) : expand Qbar (F.q i.1) (X ^ F.low.len (Nat.card κ) i) = X ^ (Nat.card κ * F.high i) := by
    rw [map_pow, expand_X, ← pow_mul, Width.len_nat, mul_left_comm]; rfl
  rw [e]; simp only [map_sub, run_Φ_Ψ, toZ, toU, AddMonoidHom.comp_apply, Acts.emb_proj, k]

theorem toZ_toU_mem {I : AddSubgroup _} (h : P.high.res.ideal (F.pow P.u (Nat.card κ)) ≤ I) {y} : P.toZ κ (P.toU κ y) ∈ I ↔ y ∈ I := by
  rw [← I.add_mem_cancel_left (h (P.sub_toZ_mem y)), sub_add_cancel]

theorem toU_mem_deep (z : 0 ≤ ε) (k : ε ≤ Nat.card κ) {y} : P.toU κ y ∈ P.low.res.deep κ ε ↔ y ∈ P.high.res.ideal (F.pow P.u ε) :=
  (P.mem_deep_iff z).trans (P.toZ_toU_mem (P.ideal_anti z k))

theorem toU_eq_zero {y} : P.toU κ y = 0 ↔ y ∈ P.high.res.ideal (F.pow P.u (Nat.card κ)) := by
  rw [← P.toU_mem_deep (κ := κ) (by positivity) le_rfl, Acts.deep_eq_bot _ le_rfl, Lin.Sub.mem_bot]

theorem toU_mem_arc (l : Jordan s) (z : 0 ≤ ε) (k : ε ≤ Nat.card κ) {y} : P.toU κ y ∈ P.arc 0 s ε κ ↔ y ∈ P.zeros 0 s ε :=
  (P.mem_arc (zero_mem _) l z).trans (P.toZ_toU_mem (P.ideal_le_zeros l z k))

end Chart
end RankTwoForms.Points.Far
