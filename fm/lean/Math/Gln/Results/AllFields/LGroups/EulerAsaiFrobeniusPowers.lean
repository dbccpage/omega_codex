import Gln.Results.AllFields.LGroups.Statement
import Gln.Results.Clauses.GaloisRepresentations.LGroup.Representations
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.ArtinFormalism
import Gln.Reciprocity.LocalLanglands.WeilGroups.SatakeParameters
import Gln.Results.Clauses.AutomorphicForms.Transfer.FinitePlaces
import Gln.Results.Clauses.LFunctions.Poles.NormCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory FunctorialOperations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob satI)
open BaseChangeAndInduction (cjI ov)
namespace Euler

theorem sum_sq {n : ℕ} (x : Fin n → ℂ) : (∑ a, x a) * ∑ a, x a = ∑ a, x a * x a + 2 * ∑ p : Fin n × Fin n with p.1 < p.2, x p.1 * x p.2 := by
  have e (a b) : x a * x b = (if a = b then x a * x b else 0) + ((if a < b then x a * x b else 0) + if b < a then x b * x a else 0) := by
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt, mul_comm]
  rw [Finset.sum_mul_sum, Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => e a b, two_mul, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact congrArg (_ + ·) (congrArg (_ + ·) Finset.sum_comm)

theorem inert {n : ℕ} {α : Fin n → ℂ} {ε : ℂ} (sq : ε ^ 2 = 1) {S : Multiset ℂ} (even : ∀ j, (S.map (· ^ (2 * j))).sum = (∑ a, α a ^ j) * ∑ a, α a ^ j)
    (odd : ∀ j, (S.map (· ^ (2 * j + 1))).sum = ε * ∑ a, α a ^ (2 * j + 1)) (x : ℂ) :
    (S.map fun a => 1 - a * x).prod = (∏ a, (1 - ε * α a * x)) * ∏ a, ∏ b with a < b, (1 - α a * α b * x ^ 2) := by
  choose β b using fun p : Fin n × Fin n => IsAlgClosed.exists_pow_nat_eq (α p.1 * α p.2) two_pos
  let P : Finset (Fin n × Fin n) := {p | p.1 < p.2}
  obtain rfl : S = Finset.univ.val.map (fun a => ε * α a) + (P.val.map β + P.val.map fun p => -β p) := by
    refine FontaineMazurTheory.Automorphy.Poles.multiset_eq_of_sums fun m => ?_
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def, Finset.sum_map_val]
    obtain ⟨j, rfl | rfl⟩ := m.even_or_odd'
    · rw [even, sum_sq]
      simp only [pow_mul, neg_sq, b, mul_pow, sq, one_mul, two_mul (α := ℂ), pow_two (α _)]
      rfl
    · simp only [odd, (odd_two_mul_add_one j).neg_pow, Finset.sum_neg_distrib, add_neg_cancel, add_zero, mul_pow, Finset.mul_sum, pow_succ ε (2 * j), pow_mul ε, sq, one_pow, one_mul]
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Function.comp_def, Finset.prod_map_val, Finset.prod_filter, P]
  rw [← Finset.prod_mul_distrib, Fintype.prod_prod_type]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun d _ => ?_)
  split_ifs
  · rw [← b (c, d)]
    ring
  · exact one_mul 1

theorem split {S T U : Multiset ℂ} (h : ∀ j : ℕ, (S.map (· ^ j)).sum = (T.map (· ^ j)).sum * (U.map (· ^ j)).sum) : S = (T ×ˢ U).map fun a => a.1 * a.2 := by
  refine FontaineMazurTheory.Automorphy.Poles.multiset_eq_of_sums fun m => (h m).trans ?_
  clear h
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih => simp [add_mul, ih, mul_pow, Multiset.sum_map_mul_left]

structure Frobenius : Prop where
  fix : ∀ {k : Fld} [NumberField k] {g : GQ}, g ∈ Gal k ↔ ∀ a : 𝓞 k, g • algebraMap (𝓞 k) (𝓞 Qb) a = algebraMap (𝓞 k) (𝓞 Qb) a
  ex : ∀ {k : Fld} [NumberField k], ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, ∃ (g : Gal k) (𝔔 : Ideal (𝓞 Qb)), 𝔔.IsMaximal ∧
    𝔔.LiesOver v.asIdeal ∧ ∀ x : 𝓞 Qb, (g : GQ) • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔔
  sums : ∀ {k : Fld} [NumberField k] {A : Isob k}, AutomorphicTensorProduct.Unit A → ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, ∀ 𝔔 : Ideal (𝓞 Qb), 𝔔.IsMaximal → 𝔔.LiesOver v.asIdeal → ∀ g ∈ Gal k,
    (∀ x : 𝓞 Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔔) → ∀ m : ℕ, g⁻¹ ^ m ∈ WW k 𝔔 ∧ finiteParameterCharacter A 𝔔 (g⁻¹ ^ m) 1 = ((satI A v).map (· ^ m)).sum
  orbits : ∀ {k K : Fld} [NumberField k] [NumberField K] [Algebra k K], (∀ a : k, (algebraMap k K a : Qb) = a) → ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, ∀ 𝔔 : Ideal (𝓞 Qb),
    𝔔.IsMaximal → 𝔔.LiesOver v.asIdeal → ∀ g : Gal k, (∀ x : 𝓞 Qb, (g : GQ) • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔔) → ∃ W : Emb k K → AutomorphicTensorProduct.Pl K,
      (∀ w, w.under (𝓞 k) = v ↔ ∃ t, W t = w) ∧ ∀ t, ((t.out : GQ)⁻¹ • 𝔔).LiesOver (W t).asIdeal ∧ Nat.card {y // W y = W t} = (W t).asIdeal.inertiaDeg (𝓞 k) ∧
        ∀ m : ℕ, (t.out : GQ)⁻¹ * (g : GQ)⁻¹ ^ m * t.out ∈ Gal K ↔ (W t).asIdeal.inertiaDeg (𝓞 k) ∣ m

theorem factors (F : Frobenius) (L : LGroupGaloisRepresentationsTheorem) : AsaiFactors := fun k K _ _ h two => by
  obtain ⟨⟨⟨-, -, pr, -⟩, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, ex, -⟩, -, -, -, -, -, -, -, -, -, ⟨-, ind⟩, As, -⟩ := L
  have ix := (LGroupRepresentations.index_eq h).trans two
  have mul (a b : Gal k) : (a : GQ) * b ∈ Gal K ↔ ((a : GQ) ∈ Gal K ↔ (b : GQ) ∈ Gal K) := Subgroup.mul_mem_iff_of_index_two ix
  have cj (a b : Gal k) : (a : GQ)⁻¹ * b * a ∈ Gal K ↔ (b : GQ) ∈ Gal K := by
    have := mul a⁻¹ b
    rw [Subgroup.coe_inv, inv_mem_iff] at this
    refine (mul (a⁻¹ * b) a).trans ((iff_congr this .rfl).trans ?_)
    tauto
  obtain ⟨s, θ, η, C⟩ : ∃ s θ η, CycExt k K 2 s θ η := by
    refine (ex k K h).2 2 (.mk' (fun g => if (g : GQ) ∈ Gal K then 1 else .ofAdd 1) fun a b => ?_) (fun z => ?_) fun g => ?_
    · simp only [Subgroup.coe_mul, mul]
      by_cases x : (a : GQ) ∈ Gal K <;> by_cases y : (b : GQ) ∈ Gal K <;> simp only [x, y] <;> decide
    · obtain ⟨a, n, -⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.1 ix
      obtain rfl | rfl : z = 1 ∨ z = .ofAdd 1 := by revert z; decide
      exacts [⟨1, map_one _⟩, ⟨a, ite_eq_right n⟩]
    · exact ⟨fun e => by_contra fun n => absurd ((ite_eq_right n).symm.trans e) (by decide), fun m => ite_eq_left m⟩
  refine ⟨⟨s, θ, η, C⟩, fun B ε Y u y => ?_⟩
  have off : s ∉ Gal K := fun j => let ⟨_, x, e⟩ := C.hom; absurd (e.symm.trans ((x ⟨s, C.mem⟩).2 j)) (by decide)
  choose Y₀ u₀ _ l using fun ε => ind k K h ε B u (.inr two)
  have uY : AutomorphicTensorProduct.Unit Y := by
    rw [((l ε 0).1 Y).1 y, mul_zero, ofReal_zero, Multiset.map_congr rfl fun π _ => LFunctionPoles.twist_zero π, Multiset.map_id']
    exact u₀ ε
  obtain ⟨Z, z, -⟩ := ((pr K B).1 (cjI θ B)).1
  have ch := ((As k K s θ η C).2 B Z _ u z fun ε => ((l ε 0).1 _).2 rfl).2.2.2.2.2.2.2.1 ε
  rw [← ((l ε 0).1 Y).1 y] at ch
  lift s to Gal k using C.mem
  let _ := (incl h).toAlgebra
  filter_upwards [F.ex, F.orbits (k := k) (K := K) fun _ => rfl, F.sums uY, Transfer.Finite.unr_ae Y,
    (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).1 ((F.sums u).and (LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob B))] with v ⟨g, 𝔔, max, lies, frob⟩ o pY un pB q
  obtain ⟨W, onto, o⟩ := o 𝔔 max lies g frob
  have mem (w) : w ∈ ov h v ↔ ∃ t, W t = w := BaseChangeAndInduction.mem_placesOver₆.trans (BaseChangeAndInduction.placeUnder_eq_iff_comap₂.trans (.trans ⟨fun e => IsDedekindDomain.HeightOneSpectrum.ext e.symm, fun e => congrArg (·.asIdeal) e.symm⟩ (onto w)))
  have fac (z) : localLFactorInv Y v z = ((satI Y v).map fun a => 1 - a * q ^ (-z)).prod := by
    refine (LocalLanglandsTheory.Loc.L_unr un.1 z).trans ?_
    rw [un.2, (weil.phi (ptV k v)).2.2.2]
    rfl
  have dvd (t) (m : ℕ) : (W t).asIdeal.inertiaDeg (𝓞 k) ∣ m ↔ (g : GQ)⁻¹ ^ m ∈ Gal K := ((o t).2.2 m).symm.trans (cj t.out (g⁻¹ ^ m))
  have each (γ : Gal k) {f : ℕ} (e : (W γ).asIdeal.inertiaDeg (𝓞 k) = f) (m : ℕ) :
      finiteParameterCharacter B ((γ : GQ)⁻¹ • 𝔔) ((γ : GQ)⁻¹ * (g : GQ)⁻¹ ^ (f * m) * γ) 1 = ((satI B (W γ)).map (· ^ m)).sum := by
    have := (W γ).isPrime
    have : (W γ).asIdeal.LiesOver v.asIdeal := ⟨by rw [← (onto _).2 ⟨γ, rfl⟩]; rfl⟩
    obtain ⟨r, c⟩ := QuotientGroup.mk_out_eq_mul ((Gal K).subgroupOf (Gal k)) γ
    have p := ((pB _ ((mem _).2 ⟨γ, rfl⟩)).1 _ (WeilDeligneTheory.max_smul (γ : GQ)⁻¹ max) ⟨(o γ).1.over.trans (Ideal.ext fun a => by
      rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_inv_pointwise_smul_iff, Ideal.mem_inv_pointwise_smul_iff, c, Subgroup.coe_mul, mul_smul,
        F.fix.1 (Subgroup.mem_subgroupOf.1 r.2)])⟩ ((γ : GQ)⁻¹ * (g : GQ)⁻¹ ^ f * γ)⁻¹ (inv_mem ((cj γ (g⁻¹ ^ f)).2 ((dvd γ f).1 e.dvd))) (fun x => by
      have a : (γ : GQ) * ((γ : GQ)⁻¹ * (g : GQ)⁻¹ ^ f * γ)⁻¹ = (g : GQ) ^ f * γ := by group
      rw [Ideal.mem_inv_pointwise_smul_iff, smul_sub, smul_pow', ← mul_smul, a, mul_smul, ← Ideal.absNorm_pow_inertiaDeg v.asIdeal (W γ).asIdeal, e]
      exact System.pow_smul_sub_mem frob _ _) m).2
    have c := conj_pow (a := (γ : GQ)⁻¹) (b := (g : GQ)⁻¹ ^ f) (i := m)
    rw [inv_inv, ← pow_mul] at c
    rw [← c, ← p, inv_inv]
  have one {f} e m := each 1 (f := f) e m
  simp only [OneMemClass.coe_one, inv_one, one_mul, mul_one, one_smul] at one
  have sums (m) := (pY 𝔔 max lies g g.2 frob m).2.symm.trans (ch 𝔔 1 _ (pY 𝔔 max lies g g.2 frob m).1)
  have ne : ((1 : Gal k) : Emb k K) ≠ s := fun e => off (by simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.1 e)
  have all (t : Emb k K) : t = (1 : Gal k) ∨ t = s := or_iff_not_imp_left.2 fun n => ((Nat.card_eq_two_iff' _).1 ix).unique n ne.symm
  have eq : ov h v = {W (1 : Gal k), W s} := Finset.ext fun w => by
    rw [mem, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨t, e⟩ => (all t).imp (fun a => e.symm.trans (congrArg W a)) fun a => e.symm.trans (congrArg W a), fun a => a.elim (⟨_, ·.symm⟩) (⟨_, ·.symm⟩)⟩
  by_cases j : (g : GQ)⁻¹ ∈ Gal K
  · have f (t) := Nat.dvd_one.1 ((dvd t 1).2 (pow_mem j 1))
    refine .inl ⟨_, _, fun e => ne (congrArg Subtype.val ((Nat.card_eq_one_iff_unique.1 ((o s).2.1.trans (f s))).1.elim ⟨_, e⟩ ⟨_, rfl⟩)), eq, fun z => ?_⟩
    rw [fac, split (T := satI B (W (1 : Gal k))) (U := satI B (W s)) fun m => (sums m).trans (by rw [ite_eq_left (pow_mem j m), ← one (f _), ← each s (f _), one_mul]), Multiset.map_map]
    rfl
  · have sq : (g : GQ)⁻¹ ^ 2 ∈ Gal K := pow_two (g : GQ)⁻¹ ▸ (mul g⁻¹ g⁻¹).2 .rfl
    have ev (m) : (g : GQ)⁻¹ ^ (2 * m) ∈ Gal K := pow_mul (g : GQ)⁻¹ 2 m ▸ pow_mem sq m
    have f (t) := ((Nat.dvd_prime Nat.prime_two).1 ((dvd t 2).2 sq)).resolve_left fun e => j (pow_one (g : GQ)⁻¹ ▸ (dvd t 1).1 e.dvd)
    have e : W (1 : Gal k) = W s := by
      obtain ⟨⟨t, e⟩, n, -⟩ := (Nat.card_eq_two_iff' ⟨s, rfl⟩).1 ((o s).2.1.trans (f s))
      exact (all t).resolve_right (fun a => n (Subtype.ext a)) ▸ e
    obtain ⟨α, a⟩ : ∃ α : Fin (AutomorphicTensorProduct.rank B) → ℂ, satI B (W s) = Finset.univ.val.map α := by
      rw [← LocalLanglandsTheory.Dict.card_satake_eq_rank₄ compatibilityPrerequisites_holds.inn.glob (pB _ ((mem _).2 ⟨s, rfl⟩)).2]
      induction satI B (W s) using Quotient.inductionOn with | _ x => exact ⟨x.get, (congrArg _ x.ofFn_get).symm.trans (Fin.univ_val_map _).symm⟩
    refine .inr ⟨_, α, by rw [eq, e, Finset.pair_eq_singleton], a, fun z => ?_⟩
    rw [fac, ← mul_neg, cpow_ofNat_mul]
    refine inert (by rw [pow_two, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]) (fun m => (sums _).trans ?_) (fun m => (sums _).trans ?_) _
    · rw [ite_eq_left (ev m), one (f _), each s (f _), e, a, Multiset.map_map]
      rfl
    · rw [ite_eq_right fun i => j ((mul_mem_cancel_left (ev m)).1 (pow_succ (g : GQ)⁻¹ _ ▸ i)), ← pow_add, ← two_mul, mul_one, one (f _), e, a, Multiset.map_map]
      rfl

end Euler
end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
