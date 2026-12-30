import Gln.GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.TwistPair
import Gln.GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.Defs
import Gln.GaussianModel.SteinbergForms.Automorphic.Main
import Gln.GaussianModel.Foundations.Motives.Conductors.EulerFactors
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.InducedCharacters

noncomputable section
namespace SteinbergForms.Actual.Linear
open Filter Finset Analysis Analysis.Standard
open GaussianFoundations.Ideles (Place pnorm Class eventually_norm_nat)
open GaussianFoundations.HeckeCharacters₂ (Power)
open Automorphic.Local (powerSum values)
open SteinbergRankThree.Statement (charAt)
open RamanujanBound.Statement (IsCuspForm HasSatake)

section
variable {E : Type} [Field E] [NumberField E] {N : ℕ}

theorem exists_modulus {P : Place E → Prop} (h : ∀ᶠ v in cofinite, P v) : ∃ N ≠ 0, ∀ v, (pnorm v).Coprime N → P v :=
  (GaussianFoundations.Ideles.exists_nat_small (eventually_cofinite.1 h).toFinset fun _ => one_pos).imp fun _ => .imp_right fun l v c =>
    not_not.1 fun k => (l v ((eventually_cofinite.1 h).mem_toFinset.2 k)).ne (norm_nat_eq_one.2 c)

theorem eventually_coprime (ne : N ≠ 0) : ∀ᶠ v : Place E in cofinite, (pnorm v).Coprime N := (eventually_norm_nat E ne).mono fun _ => norm_nat_eq_one.1

instance infinite_place : Infinite (Place E) := ⟨fun _ => by
  obtain ⟨N, z, h⟩ := exists_modulus (E := E) (P := fun _ => False) (by simp)
  obtain ⟨p, l, prime⟩ := Nat.exists_infinite_primes (N + 1)
  have := Fact.mk prime.one_lt
  obtain ⟨𝔪, max, le⟩ := Ideal.exists_le_maximal (.span {(p : NumberField.RingOfIntegers E)}) fun e => by simpa using norm_congr (F := E) (M := p) (a := 0) (e ▸ trivial)
  let v : Place E := ⟨𝔪, max.isPrime, ne_bot_of_le_ne_bot (by simpa using prime.ne_zero) le⟩
  exact h v (((Nat.coprime_of_lt_prime z l prime).pow_left _).coprime_dvd_left ((Ideal.absNorm_dvd_absNorm_of_le le).trans (Ideal.absNorm_span_natCast p).dvd))⟩

structure IsTempered {k : ℕ} (φ : RamanujanBound.Cusp.GA k E → ℂ) (α : Place E → Fin k → ℂ) : Prop where
  cusp : IsCuspForm φ
  eigen : ∀ᶠ v in cofinite, HasSatake v φ (α v)
  norm : ∀ᶠ v in cofinite, ∀ i, ‖α v i‖ = 1

variable (E N) in
def away : Submodule ℂ (Power E → ℂ) where
  carrier := {b | ∃ c, powerSum c ∈ divided ∧ ∀ x, (pnorm x.1).Coprime N → c x = b x}
  zero_mem' := ⟨0, by convert divided.zero_mem; ext; simp [powerSum], by simp⟩
  add_mem' := fun ⟨b, m, h⟩ ⟨c, n, k⟩ => ⟨b + c, by convert add_mem m n; ext; simp [powerSum, mul_add, sum_add_distrib], fun x m => by simp [h x m, k x m]⟩
  smul_mem' := fun c _ ⟨b, m, h⟩ => ⟨c • b, by convert divided.smul_mem c m; ext; simp [powerSum, mul_sum, mul_left_comm c], fun x m => by simp [h x m]⟩

theorem away_congr {b c} (h : b ∈ away E N) (e : ∀ x, (pnorm x.1).Coprime N → b x = c x) : c ∈ away E N :=
  Exists.imp (fun _ => .imp_right fun k x c => (k x c).trans (e x c)) h

theorem away_zero {b} {q : ℕ} (h : b ∈ away E N) (ne : N ≠ 0) (z : ∀ᶠ v in cofinite, b (v, 1) = 0) (o : q.Coprime N) : powerSum b q = 0 := by
  obtain ⟨c, ⟨_, d⟩, e⟩ := h
  refine .trans (sum_congr rfl fun x m => ?_) (congrFun (d.eq_zero (zero_mem _) ?_) q)
  · rw [e x ((Nat.coprime_pow_left_iff x.2.pos ..).1 (GaussianFoundations.HeckeCharacters₂.mem_powers.1 m ▸ o :))]
  · simpa [powerSum] using eventually_primes (b := c) (b' := 0) ((z.and (eventually_coprime ne)).mono fun v k _ => (e (v, 1) k.2).trans k.1)

def chars (χ : Class E →ₜ* Circle) (x : Power E) : ℂ := charAt x.1 χ ^ (x.2 : ℕ)

end

section
variable [Rank] {φ : AdelicMatricesˣ → ℂ} {α : Place F → Fin n → ℂ} (h : IsTempered φ α)
include h

theorem IsTempered.isForm {S} (k : ∀ v ∉ S, HasSatake v φ (α v) ∧ ∀ i, ‖α v i‖ = 1) : IsForm S α φ :=
  ⟨⟨h.cusp.continuous, h.cusp.bounded, h.cusp.left⟩, fun v s g =>
    ⟨fun a b c => by simp only [map_mul, ← mul_assoc, (k v s).1.unramified b c], fun j a => by
      simp only [map_mul, ← mul_assoc]; exact congrFun ((RamanujanBound.Cusp.hasSatake_iff.1 (k v s).1).2 j) _⟩, fun v s => (k v s).2⟩

theorem IsTempered.exists_levels : ∃ B ≠ 0, ∀ N ≠ 0, B ∣ N → ∃ S, (∀ {v}, v ∉ S ↔ (pnorm v).Coprime N) ∧ IsForm S α φ ∧
    ∀ δ > 0, ∀ᶠ k in atTop, IsLevel S (2 * conductor * N ^ k) (N ^ k) ∧ ∀ v ∈ S, ‖((N ^ k : ℕ) : v.adicCompletion F)‖ < δ := by
  obtain ⟨B, z, good⟩ := exists_modulus ((h.eigen.and h.norm).and (GaussianFoundations.Ideles.eventually_unit (Automorphic.Tate.different F)))
  refine ⟨2 * conductor * B, by simp [z, conductor_ne_zero], fun N ne d => ?_⟩
  obtain ⟨S, mem⟩ : ∃ S : Finset (Place F), ∀ {v}, v ∉ S ↔ (pnorm v).Coprime N :=
    ⟨(eventually_cofinite.1 (eventually_coprime ne)).toFinset, (Set.Finite.mem_toFinset _).not_left⟩
  replace good (v s) := good v ((mem.1 s).coprime_dvd_right (dvd_of_mul_left_dvd d))
  replace d := dvd_of_mul_right_dvd d
  have small {δ : ℝ} (p : 0 < δ) : ∀ᶠ k in atTop, ∀ v ∈ S, ‖((N ^ k : ℕ) : v.adicCompletion F)‖ < δ := S.eventually_all.2 fun v s => by
    simp only [Nat.cast_pow, norm_pow]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ((GaussianFoundations.Ideles.norm_nat_le ..).lt_of_ne fun e => mem.2 (norm_nat_eq_one.1 e) s)).eventually_lt_const p
  refine ⟨S, mem, h.isForm fun v s => (good v s).1, fun δ p => ?_⟩
  filter_upwards [small p, small one_pos, eventually_ne_atTop 0] with k a b z
  exact ⟨⟨one_lt_pow₀ (Nat.le_of_dvd ne.bot_lt (dvd_of_mul_right_dvd d)) z, rfl, b,
    fun v s => ((mem.1 s).coprime_dvd_right d).mul_right ((mem.1 s).pow_right k), fun v s => (good v s).2⟩, a⟩

open scoped Classical in
theorem IsTempered.exists_pairs {b : Power F → ℂ} {A} (z : A ≠ 0) (twist : ∀ χ, b * chars χ ∈ away F A) : ∃ B ≠ 0, ∀ N ≠ 0, B ∣ N →
    ∀ {X : Type} [Finite X] (θ : X → Class F →ₜ* Circle), (∀ i v, (pnorm v).Coprime N → charAt v (θ i) ≠ 0) → ∀ y : Power F, (pnorm y.1).Coprime N →
      ∃ w : Power F → ℂ, w y ≠ 0 ∧ ∀ i, (fun x => chars (θ i) x * (w x * (∑ j, α x.1 j ^ (x.2 : ℕ) - b x))) ∈ away F N := by
  obtain ⟨B, ne, k⟩ := h.exists_levels
  refine ⟨A * B, mul_ne_zero z ne, fun N ne d X _ θ un y o => ?_⟩
  replace twist (χ) : b * chars χ ∈ away F N := Exists.imp (fun _ => .imp_right fun e x c => e x (c.coprime_dvd_right (dvd_of_mul_right_dvd d))) (twist χ)
  obtain ⟨S, mem, form, level⟩ := k N ne (dvd_of_mul_left_dvd d)
  obtain ⟨x, z⟩ := Function.ne_iff.1 h.cusp.ne_zero
  replace form (i) := form.twist fun v s => un i v (mem.1 s)
  choose δ pos narrow using fun i => (form i).exists_deep (x := x) (mul_ne_zero z (Circle.coe_ne_zero _))
  obtain ⟨k, ⟨l, -⟩, small, big⟩ := ((level 1 one_pos).and ((eventually_all.2 fun i => level _ (pos i)).and (eventually_gt_atTop (GaussianFoundations.HeckeCharacters₂.size y ^ 2)))).exists
  obtain ⟨η, χ, u, high⟩ := Standard.exists_deep F l.ne_zero
  obtain ⟨η', χ', u', far, shallow⟩ := exists_shallow F (one_lt_pow₀ (GaussianFoundations.Ideles.one_lt_pnorm y.1) y.2.ne_zero)
    (big.trans (Nat.lt_pow_self ((Nat.one_lt_pow_iff big.ne_bot).1 l.one)))
  have a (v s) := u.ne_zero (l.coprime v s)
  have a' (v) (s : v ∉ S) := u'.ne_zero ((mem.1 s).pow_right k)
  refine ⟨fun x => chars χ x * (1 - chars χ' x), mul_ne_zero (pow_ne_zero _ (a _ (mem.2 o))) (sub_ne_zero.2 (by rwa [chars, u'.eq (o.pow_right k), ← map_pow, ne_comm])), fun i => ?_⟩
  obtain ⟨t, p, ne⟩ := narrow i l (small i).2 a high _ (exists_schwartz one_pos) (fun _ => (Real.exp_pos _).le) (by simp [gauss])
  simp only [show ∀ u : Inf, gauss t u * gauss 1 u = gauss (t + 1) u by simp only [gauss, neg_add, add_mul, Real.exp_add, implies_true]] at ne
  have f := (form i).twist a
  refine away_congr (sub_mem (H := away F N) ⟨_, (l.mirrored f (add_pos p one_pos) ne a' shallow).divided fun x =>
    norm_sub_le_of_le (norm_traces f.norm x) (norm_traces (f.twist a').norm x), fun _ _ => rfl⟩ (sub_mem (twist (χ * θ i)) (twist (χ' * (χ * θ i))))) fun x c => ?_
  have s := mem.2 c
  have e := charAt_mul (a _ s) (un i _ c)
  simp only [Pi.sub_apply, Pi.mul_apply, traces, chars, s, ite_false, e, charAt_mul (a' _ s) (e.trans_ne (mul_ne_zero (a _ s) (un i _ c))), mul_pow, ← mul_sum]; ring

end

theorem powerSum_rat (b : Power ℚ → ℂ) (y : Power ℚ) : powerSum b (GaussianFoundations.HeckeCharacters₂.size y) = Real.log (pnorm y.1) * b y :=
  sum_eq_single_of_mem y (by simp) fun x m ne =>
    have e := (SteinbergRankThree.Full.place_rat x.1).1.pow_inj' (SteinbergRankThree.Full.place_rat y.1).1 x.2.ne_zero y.2.ne_zero (GaussianFoundations.HeckeCharacters₂.mem_powers.1 m)
    (ne (Prod.ext (SteinbergRankThree.Full.injective_pnorm_rat e.1) (PNat.coe_injective e.2))).elim

theorem log_ne (v : Place ℚ) : (Real.log (pnorm v) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.log_pos (GaussianFoundations.Ideles.one_lt_pnorm' v)).ne'

theorem exists_dirichlet {M : ℕ} [NeZero M] (η : DirichletCharacter ℂ M) : ∃ χ, ∀ v : Place ℚ, (pnorm v).Coprime M → charAt v χ ≠ 0 ∧ charAt v χ = η (pnorm v) := by
  obtain ⟨ψ, -, -, e⟩ := GaussianFoundations.Motives.Conductors.exists_dirichlet η
  refine ((GaussianFoundations.HeckeCharacters₂.sameCharacters ℚ).2.1 ψ).imp fun χ h v c => ?_
  have e : ψ.χ v.asIdeal = η (pnorm v) := by
    simpa [values] using mul_left_cancel₀ (log_ne v) (((Automorphic.Local.mangoldt_eq ψ _).trans (powerSum_rat _ (v, 1))).symm.trans (e _ (SteinbergRankThree.Full.place_rat v).1 c 1 one_pos))
  have ne := (((ZMod.isUnit_iff_coprime ..).2 c).map η).ne_zero
  rw [SteinbergRankThree.Analysis.charAt_eq fun ϖ => h.1 v ϖ (not_not.1 fun k => ne (e ▸ ψ.eq_zero _ k)), e]
  exact ⟨ne, rfl⟩

open Polynomial in
theorem eq_of_powerSum {s t : Multiset ℂ} (a : 0 ∉ s) (b : 0 ∉ t) (h : ∀ k : ℕ+, LanglandsGroupTheory.Forms.powerSum s k = LanglandsGroupTheory.Forms.powerSum t k) : s = t := by
  have (P : ℂ[X]) : (s.map fun x => P.eval x * x).sum = (t.map fun x => P.eval x * x).sum := by
    induction P using Polynomial.induction_on' with
    | add P Q a b => simp [add_mul, a, b]
    | monomial k c => simp only [eval_monomial, mul_assoc, Multiset.sum_map_mul_left]; exact congrArg _ (h k.succPNat)
  ext z
  obtain rfl | ne := eq_or_ne z 0
  · simp [a, b]
  replace := this (∏ y ∈ (s + t).toFinset.erase z, (X - C y))
  rw [Multiset.sum_map_eq_nsmul_single z, Multiset.sum_map_eq_nsmul_single z] at this
  · simpa [eval_prod, prod_eq_zero_iff, sub_eq_zero, ne] using this
  all_goals exact fun x n m => mul_eq_zero_of_left ((eval_prod ..).trans (prod_eq_zero (i := x) (by simp [n, m]) (by simp))) _

open LanglandsGroupTheory GaussianFoundations in
instance [KeepsPrimes] [KeepsSteps] [HasSteadyGenerators] [NoNewCovers] [CountablyMany] [HasNeutralRetraction] [ConstantsDecide] : NoExceptions where
  out {L _ _ Θ k} f β world l unit r near := by
    obtain _ | k := k; omega
    obtain ⟨_, _, W, carries⟩ := hasWeil ℚ Θ world
    obtain ⟨d, g, char, val⟩ := carries.char r
    obtain ⟨U, most, twist⟩ := exists_divided W (Submodule.subset_span ⟨_, char⟩)
    obtain ⟨A, z, good⟩ := exists_modulus (val.and most)
    obtain ⟨B, z, pairs⟩ := @IsTempered.exists_pairs ⟨k, ℚ⟩ f.φ f.α ⟨f.cusp, f.eigen, unit⟩ (fun x => Forms.powerSum (β x.1) x.2) A z fun χ =>
      have ⟨ψ, prim, e⟩ := SteinbergRankThree.Analysis.exists_primitive (F := ℚ) χ
      (twist ψ prim).imp fun b => .imp_right fun k x c => (k x (good _ c).2).trans (congrArg₂ (· * · ^ (x.2 : ℕ)) ((good _ c).1 x.2) (e x.1).symm)
    have key (y : Power ℚ) (M) (ne : M ≠ 0) (c : (pnorm y.1).Coprime (B * M))
        (h : ∀ᶠ w in cofinite, pnorm w ≡ HeckeCharacters₂.size y [MOD M] → (f.satake w).sum = (β w).sum) : Forms.powerSum (f.satake y.1) y.2 = Forms.powerSum (β y.1) y.2 := by
      have := NeZero.mk ne
      choose θ un val using exists_dirichlet (M := M)
      obtain ⟨w, o, mem⟩ : ∃ w : Power ℚ → ℂ, w y ≠ 0 ∧ ∀ i, (fun x => chars (θ i) x * (w x * (∑ j, f.α x.1 j ^ (x.2 : ℕ) - Forms.powerSum (β x.1) x.2))) ∈ away ℚ (B * M) :=
        pairs _ (mul_ne_zero z ne) (dvd_mul_right ..) θ (fun i v c => un i v c.coprime_mul_left_right) y c
      have sum (x : Power ℚ) (k : (pnorm x.1).Coprime M) : ∑ η : DirichletCharacter ℂ M, η (HeckeCharacters₂.size y : ZMod M)⁻¹ * chars (θ η) x =
          if (HeckeCharacters₂.size y : ZMod M) = HeckeCharacters₂.size x then (M.totient : ℂ) else 0 := by
        rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ ((ZMod.isUnit_iff_coprime (HeckeCharacters₂.size y) _).2 (c.coprime_mul_left_right.pow_left _))]
        simp only [chars, val _ _ k, HeckeCharacters₂.size, Nat.cast_pow, map_pow]
      have := away_zero (sum_mem (t := univ) fun η _ => Submodule.smul_mem _ (η (HeckeCharacters₂.size y : ZMod M)⁻¹) (mem η)) (mul_ne_zero z ne) (q := HeckeCharacters₂.size y) ?_ (c.pow_left _)
      · replace := (mul_eq_zero_iff_left (log_ne _)).1 ((powerSum_rat _ y).symm.trans this)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← sum_mul, sum y c.coprime_mul_left_right] at this
        simpa [ne, o, sub_eq_zero, Forms.powerSum, SteinbergForms.Statement.CuspForm.satake, -Fin.univ_val_map] using this
      filter_upwards [h, eventually_coprime ne] with v h c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← sum_mul, sum (v, 1) c]
      split_ifs with e
      · simp [Forms.powerSum, ← h (by simpa [HeckeCharacters₂.size] using (ZMod.natCast_eq_natCast_iff ..).1 e.symm), SteinbergForms.Statement.CuspForm.satake, -Fin.univ_val_map]
      · simp
    have trace : ∀ᶠ v in cofinite, (f.satake v).sum = (β v).sum := (near.and (eventually_coprime z)).mono fun v ⟨⟨M, o, h⟩, c⟩ => by
      simpa [Forms.powerSum] using key (v, 1) M (fun e => o (by simp [e])) (c.mul_right ((SteinbergRankThree.Full.place_rat v).1.coprime_iff_not_dvd.2 o)) (by simpa [HeckeCharacters₂.size] using h)
    obtain ⟨_, u⟩ := isUnitary_of_represents r
    filter_upwards [eventually_coprime z, unit, u] with v c a b
    refine eq_of_powerSum (fun m => ?_) (fun m => by simpa using b.2 0 m) fun j => key (v, j) 1 one_ne_zero (by simpa) (trace.mono fun _ e _ => e)
    obtain ⟨i, -, e⟩ := Multiset.mem_map.1 m
    simpa [e] using a i

end SteinbergForms.Actual.Linear
