import Gln.GaussianModel.RankTwo.BaseField.Existence.Takagi.PowerResidueSymbol
import Gln.GaussianModel.RankTwo.BaseField.Existence.Exponential

noncomputable section
namespace Takagi
open GaussianFoundations.Artin NumberField NumberField.Units Ideal Filter Module
open GaussianFoundations.HeckeCharacters₂ (above)
open scoped Classical
attribute [local instance] Ideal.Quotient.field
variable {K : Type} [Field K] [NumberField K] {n r N t : ℕ} [prime : Fact n.Prime] {ζ a b : 𝓞 K} {𝔭 : Ideal (𝓞 K)}

theorem mem_above (h : N ≠ 0) : 𝔭 ∈ above K N ↔ 𝔭.IsMaximal ∧ ↑N ∈ 𝔭 := by
  rw [above, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (by simpa), span_singleton_le_iff_mem]
  exact and_congr_left fun m => ⟨fun p => p.isMaximal (by rintro rfl; simp [h] at m), (·.isPrime)⟩

variable (K) in
private theorem exists_classes (h : r ≠ 0) : ∃ t : ℕ, t.Coprime r ∧ ∀ 𝔞 : Ideal (𝓞 K), 𝔞 ≠ ⊥ → ∃ 𝔟 : Ideal (𝓞 K), ↑t ∈ 𝔟 ∧ (𝔞 * 𝔟).IsPrincipal := by
  have : ∀ c : ClassGroup (𝓞 K), ∃ 𝔟, c * ClassGroup.mk0 𝔟 = 1 ∧ Away (2 * r) 𝔟.1 := ClassGroup.mk0_surjective.forall.2 fun 𝔞 => by
    have ne := nonZeroDivisors.coe_ne_zero 𝔞
    obtain ⟨x, e⟩ := IsDedekindDomain.exists_sup_span_eq (le_of_dvd (dvd_mul_right 𝔞.1 (span {↑(2 * r)}))) (mul_ne_zero ne (by simpa))
    obtain ⟨𝔟, k⟩ := dvd_iff_le.2 (le_sup_right.trans e.le)
    have w : Away (2 * r) 𝔟 := away_iff_isCoprime.2 (isCoprime_iff_sup_eq.2 (mul_left_cancel₀ ne (by rw [Ideal.mul_sup, ← k, sup_comm, e, mul_top])))
    exact ⟨⟨𝔟, mem_nonZeroDivisors_of_ne_zero (w.ne_bot (by omega))⟩, by rw [← map_mul]; exact (ClassGroup.mk0_eq_one_iff _).2 ⟨x, k.symm⟩, w⟩
  choose 𝔟 e w using this
  refine ⟨∏ c, (𝔟 c).1.absNorm, .prod_left fun c _ => (w c).dvd (by simp), fun 𝔞 ne => ?_⟩
  lift 𝔞 to nonZeroDivisors (Ideal (𝓞 K)) using mem_nonZeroDivisors_of_ne_zero ne
  exact ⟨𝔟 (.mk0 𝔞), mem_of_dvd _ (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))) (absNorm_mem _), (ClassGroup.mk0_eq_one_iff _).1 ((map_mul ..).trans (e _))⟩

open Polynomial in
private theorem exists_near {k : Type} [NormedField k] [IsUltrametricDist k] {ζ x : k} (z : IsPrimitiveRoot ζ n) (one : ‖x‖ = 1) :
    ∃ j : Fin n, ‖n * (x - ζ ^ j.1)‖ ≤ ‖x ^ n - 1‖ := by
  have e := X_pow_sub_C_eq_prod z prime.1.pos (one_pow n)
  obtain ⟨j, m, l⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty (Finset.nonempty_range_iff.2 prime.1.ne_zero) fun j => ∏ i ∈ (Finset.range n).erase j, (x - ζ ^ i)
  have d : n * x ^ (n - 1) = ∑ j ∈ .range n, ∏ i ∈ (Finset.range n).erase j, (x - ζ ^ i) := by
    simpa [derivative_X_pow, derivative_prod_finset, eval_finsetSum, eval_prod, -map_pow] using congr(eval x (derivative $e))
  replace e : x ^ n - 1 = ∏ i ∈ .range n, (x - ζ ^ i) := by simpa [eval_prod] using congr(eval x $e)
  refine ⟨⟨j, Finset.mem_range.1 m⟩, ?_⟩
  grw [e, ← Finset.prod_erase_mul _ _ m, norm_mul, norm_mul, ← l, ← d]; simp [one]

variable (K n) in
def germ : (Ideal (𝓞 K) → ZMod n) →ₗ[ZMod n] Germ (primes K) (ZMod n) := ⟨⟨(↑), fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable (z : IsPrimitiveRoot ζ n)
include z

open GaussianFoundations.Ideles in
private theorem card_roots (h : N ≠ 0) : Nat.card {u : (𝓞 K ⧸ span {(N : 𝓞 K)})ˣ // u ^ n = 1} ≤ n ^ ((above K N).card + finrank ℚ K) := by
  let R := {u : (𝓞 K ⧸ span {(N : 𝓞 K)})ˣ // u ^ n = 1}
  have : Nonempty R := ⟨1, one_pow _⟩
  choose x e using fun u : R => Ideal.Quotient.mk_surjective u.1.1
  let v (𝔭 : above K N) : Place K := have m := (mem_above h).1 𝔭.2; ⟨𝔭, m.1.isPrime, fun e => by simp [e, h] at m⟩
  have (u : R) (𝔭 : above K N) : ∃ j : Fin n, ‖algebraMap K ((v 𝔭).adicCompletion K) (n * (x u - ζ ^ j.1))‖ ≤ ‖(N : (v 𝔭).adicCompletion K)‖ := by
    obtain ⟨c, k⟩ : ↑N ∣ x u ^ n - 1 := mem_span_singleton.1 (Ideal.Quotient.eq.1 (by rw [map_pow, e]; exact congr($(u.2).1)))
    refine (exists_near (x := algebraMap K ((v 𝔭).adicCompletion K) (x u)) ((z.map_of_injective RingOfIntegers.coe_injective).map_of_injective (algebraMap K _).injective)
      ((norm_int_le ..).eq_of_not_lt fun l => (v 𝔭).isPrime.one_notMem ((Submodule.sub_mem_iff_right _ (pow_mem_of_mem _ ((norm_int_lt_iff ..).1 l) n prime.1.pos)).1
        (k ▸ mul_mem_right _ _ ((mem_above h).1 𝔭.2).2)))).imp fun j l => ?_
    replace k : algebraMap K ((v 𝔭).adicCompletion K) (x u) ^ n - 1 = N * algebraMap K _ c := by
      simpa only [map_sub, map_pow, map_one, map_mul, map_natCast] using congr(algebraMap K ((v 𝔭).adicCompletion K) (algebraMap _ K $k))
    grw [map_mul, map_natCast, map_sub, map_pow, l, k, norm_mul, norm_int_le _ c, mul_one]
  choose j near using this
  have (u u' : R) (e : j u = j u') : ↑N ∣ n * (x u - x u') := RayClassTheory.dvd_of_norm_le (mod_cast h) fun w => by
    by_cases m : ↑N ∈ w.asIdeal
    · obtain ⟨𝔭, rfl⟩ : ∃ 𝔭, v 𝔭 = w := ⟨⟨_, (mem_above h).2 ⟨w.isMaximal, m⟩⟩, rfl⟩
      convert (norm_sub_le_max ..).trans (max_le (near u 𝔭) (near u' 𝔭)) using 2
      · rw [← map_sub, e]; congr 1; push_cast; ring
      · exact map_natCast _ N
    · exact (norm_int_le ..).trans (not_lt.1 (mt (norm_int_lt_iff ..).1 m))
  choose c k using fun u => this u (Function.invFun j (j u)) Function.apply_invFun_apply.symm
  have card : Nat.card (𝓞 K ⧸ span {(n : 𝓞 K)}) = n ^ finrank ℚ K := (absNorm_span_natCast n).trans (by rw [RingOfIntegers.rank])
  have := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero _ prime.1.ne_zero))
  refine (Nat.card_le_card_of_injective (fun u => (j u, (c u : 𝓞 K ⧸ span {(n : 𝓞 K)}))) fun u u' same => Subtype.ext (Units.ext ?_)).trans_eq (by
    rw [Nat.card_prod, card]; simp [pow_add])
  obtain ⟨p, q⟩ := Prod.mk.inj same
  obtain ⟨y, q⟩ := mem_span_singleton.1 (Ideal.Quotient.eq.1 q)
  rw [← e, ← e, Ideal.Quotient.eq, mem_span_singleton]
  have k' := p ▸ k u
  exact ⟨y, mul_left_cancel₀ (Nat.cast_ne_zero.2 prime.1.ne_zero) (by linear_combination k' - k u' + N * q)⟩

theorem germ_mul (p : a ≠ 0) (q : b ≠ 0) : germ K n (symbol n ζ (a * b)) = germ K n (symbol n ζ a) + germ K n (symbol n ζ b) :=
  Germ.coe_eq.2 (((eventually_good p).and (eventually_good (n := n) q)).mono fun _ ⟨⟨m, w, p⟩, q⟩ => symbol_mul z m w p q.2.2)

theorem germ_pow (p : a ≠ 0) (j : ℕ) : germ K n (symbol n ζ (a ^ j)) = (j : ZMod n) • germ K n (symbol n ζ a) :=
  Germ.coe_eq.2 ((eventually_good p).mono fun _ ⟨m, w, p⟩ => symbol_pow z m w p j)

def symbols (S : Finset (Ideal (𝓞 K))) : Submodule (ZMod n) (Germ (primes K) (ZMod n)) where
  carrier := {g | ∃ a ≠ 0, (∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsMaximal → a ∈ 𝔭 → 𝔭 ∈ S) ∧ germ K n (symbol n ζ a) = g}
  zero_mem' := ⟨1, one_ne_zero, fun 𝔭 _ m => (𝔭.one_notMem m).elim, by simpa using germ_pow z one_ne_zero 0⟩
  add_mem' := fun ⟨a, p, h, e⟩ ⟨b, q, k, f⟩ => ⟨a * b, mul_ne_zero p q, fun _ m l => (m.isPrime.mem_or_mem l).elim (h _ m) (k _ m), e ▸ f ▸ germ_mul z p q⟩
  smul_mem' c _ := fun ⟨a, p, h, e⟩ => ⟨a ^ c.val, pow_ne_zero _ p, fun _ m l => h _ m (m.isPrime.mem_of_pow_mem _ l), by simp [germ_pow z p, e]⟩

private theorem independent_units : ∃ g : Fin (Units.rank K + 1) → _, (∀ i, g i ∈ symbols z ∅) ∧ LinearIndependent (ZMod n) g := by
  let σ : Additive (𝓞 K)ˣ →+ _ := .mk' (fun u => germ K n (symbol n ζ u.toMul)) fun _ _ => germ_mul z (Units.ne_zero _) (Units.ne_zero _)
  have root u (h : σ (.ofMul u) = 0) : ∃ b, b ^ n = u := let ⟨b, (e : _ = u.1)⟩ := exists_root z (Germ.coe_eq.1 h)
    ⟨((isUnit_pow_iff prime.1.ne_zero).1 (e ▸ u.isUnit)).unit, Units.ext e⟩
  obtain ⟨u, ne⟩ : ∃ u : torsion K, σ (.ofMul u) ≠ 0 := by
    by_contra! h
    have inj := (Finite.injective_iff_surjective (f := fun u : torsion K => u ^ n)).2 fun u =>
      let ⟨b, e⟩ := root _ (h u); ⟨⟨b, IsOfFinOrder.of_pow (e ▸ u.2) prime.1.ne_zero⟩, Subtype.ext e⟩
    lift ζ to (𝓞 K)ˣ using z.isUnit prime.1.ne_zero
    have z' := IsPrimitiveRoot.coe_units_iff.1 z
    exact z'.ne_one prime.1.one_lt congr($(@inj ⟨ζ, z'.isOfFinOrder prime.1.ne_zero⟩ 1 (Subtype.ext (by simpa using z'.1))).1)
  refine ⟨fun i => σ (.ofMul (Fin.cons (α := fun _ => (𝓞 K)ˣ) u (fundSystem K) i)), fun i => ⟨_, Units.ne_zero _, fun 𝔭 m l => (m.ne_top (eq_top_of_isUnit_mem _ l (Units.isUnit _))).elim, rfl⟩,
    Fintype.linearIndependent_iff.2 fun c h => ?_⟩
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at h
  obtain ⟨b, e⟩ := root (↑(u ^ (c 0).val) * ∏ i, fundSystem K i ^ ((c i.succ).val : ℤ)) (by
    simp only [zpow_natCast]; simpa [← Nat.cast_smul_eq_nsmul (ZMod n)] using h)
  obtain ⟨⟨v, m⟩, rfl, -⟩ := exist_unique_eq_mul_prod K b
  have := (exist_unique_eq_mul_prod K _).unique (y₁ := (u ^ (c 0).val, fun i => (c i.succ).val)) (y₂ := (v ^ n, fun i => m i * n)) e (by simp [mul_pow, zpow_mul, Finset.prod_pow])
  have zero (i : Fin _) : c i.succ = 0 := by simpa using congr((($this).2 i : ZMod n))
  exact Fin.cases (by simpa [zero, ne] using h) zero

private theorem exists_independent (S : Finset (Ideal (𝓞 K))) (h : ∀ 𝔭 ∈ S, 𝔭.IsMaximal) :
    ∃ g : Fin (Units.rank K + 1 + S.card) → _, (∀ i, g i ∈ symbols z S) ∧ LinearIndependent (ZMod n) g := by
  induction S using Finset.induction with
  | empty => exact independent_units z
  | insert 𝔭 S new ih => ?_
  obtain ⟨m, h⟩ := (Finset.forall_mem_insert ..).1 h
  obtain ⟨g, mem, free⟩ := ih h
  have p := prime_of_isPrime (NeZero.ne 𝔭) m.isPrime
  obtain ⟨a, ⟨ne, k, sub⟩, least⟩ := (measure fun a => multiplicity 𝔭 (span {a})).wf.has_min {a : 𝓞 K | a ≠ 0 ∧ a ∈ 𝔭 ∧ ∀ 𝔮 : Ideal _, 𝔮.IsMaximal → a ∈ 𝔮 → 𝔮 ∈ insert 𝔭 S} (by
    obtain ⟨a, (e : 𝔭 ^ _ = span {a})⟩ := (ClassGroup.mk0_eq_one_iff _).1 ((map_pow ClassGroup.mk0 ⟨𝔭, mem_nonZeroDivisors_of_ne_zero p.1⟩ _).trans pow_card_eq_one)
    exact ⟨a, fun h => pow_ne_zero _ p.1 (e.trans (by simpa)), pow_le_self Fintype.card_ne_zero (e.ge (mem_span_singleton_self a)),
      fun 𝔮 q l => Finset.mem_insert.2 (.inl (m.eq_of_le q.ne_top (IsPrime.le_of_pow_le (e.trans_le (by simpa)))).symm)⟩)
  rw [Finset.card_insert_of_notMem new]
  refine ⟨Fin.cons (germ K n (symbol n ζ a)) g, Fin.cases ⟨a, ne, sub, rfl⟩ fun i => (mem i).imp fun _ => .imp_right (.imp_left fun h _ m l => Finset.mem_insert_of_mem (h _ m l)),
    free.finCons fun l => ?_⟩
  obtain ⟨u, u0, old, e⟩ := neg_mem (Submodule.span_le.2 (Set.range_subset_iff.2 mem) l)
  obtain ⟨b, e⟩ := exists_root z (Germ.coe_eq.1 ((germ_mul z ne u0).trans (e ▸ add_neg_cancel _)))
  have b0 := ne_zero_pow prime.1.ne_zero (e ▸ mul_ne_zero ne u0)
  have bm := m.isPrime.mem_of_pow_mem n (e ▸ 𝔭.mul_mem_right u k)
  have fin {x : 𝓞 K} (h : x ≠ 0) : FiniteMultiplicity 𝔭 (span {x}) := .of_prime_left p (by simpa)
  refine least b ⟨b0, bm, fun 𝔮 q l => (q.isPrime.mem_or_mem (e ▸ 𝔮.pow_mem_of_mem l n prime.1.pos)).elim (sub _ q) fun l => Finset.mem_insert_of_mem (old _ q l)⟩ ?_
  have := multiplicity_mul p (span_singleton_mul_span_singleton a u ▸ fin (mul_ne_zero ne u0))
  rw [span_singleton_mul_span_singleton, ← e, ← span_singleton_pow, (fin b0).multiplicity_pow p,
    multiplicity_eq_zero_of_not_dvd (b := span {u}) fun d => new (old _ m (dvd_span_singleton.1 d))] at this
  exact (lt_mul_of_one_lt_left ((fin b0).le_multiplicity_of_pow_dvd (k := 1) (by simpa)) prime.1.one_lt).trans_eq this

private theorem count (N0 : N ≠ 0) (t0 : t ≠ 0) (cop : t.Coprime N) (classes : ∀ 𝔞 : Ideal (𝓞 K), 𝔞 ≠ ⊥ → ∃ 𝔟 : Ideal (𝓞 K), ↑t ∈ 𝔟 ∧ (𝔞 * 𝔟).IsPrincipal)
    {d m : ℕ} {e : Fin d → 𝓞 K} (sub : ∀ i (𝔭 : Ideal (𝓞 K)), 𝔭.IsMaximal → e i ∈ 𝔭 → 𝔭 ∈ above K t)
    (test : ∀ c : Fin d → ZMod n, c ≠ 0 → ∃ 𝔭 : Ideal (𝓞 K), 𝔭.IsMaximal ∧ Away n 𝔭 ∧ ↑N ∈ 𝔭 ∧ ∑ i, c i * symbol n ζ (e i) 𝔭 ≠ 0)
    {ψ : Fin m → _} (mem : ∀ i, ψ i ∈ chars K n N) (free : LinearIndependent (ZMod n) (germ K n ∘ ψ)) : m + d ≤ (above K t).card + ((above K N).card + finrank ℚ K) := by
  let Q := 𝓞 K ⧸ span {(N : 𝓞 K)}
  have : Finite Q := finiteQuotientOfFreeOfNeBot _ (by simpa)
  have unit (x : 𝓞 K) : IsUnit (x : Q) ↔ Away N (span {x}) := by
    rw [away_iff, isUnit_iff_exists_inv, Ideal.Quotient.mk_surjective.exists]
    simp only [mem_span_singleton, ← map_mul, Quotient.mk_eq_one_iff_sub_mem]
    exact ⟨fun ⟨_, h⟩ => ⟨_, dvd_mul_right .., h⟩, fun ⟨_, ⟨y, e⟩, h⟩ => ⟨y, e ▸ h⟩⟩
  let Y := Additive Qˣ →+ ZMod n
  have : Finite Y := DFunLike.finite _
  have small : finrank (ZMod n) Y ≤ (above K N).card + finrank ℚ K := by
    refine (Nat.pow_le_pow_iff_right prime.1.one_lt).1 (le_of_eq_of_le ?_ (card_roots z N0))
    have card (V : Type) [AddCommGroup V] [Module (ZMod n) V] [Module.Finite (ZMod n) V] : n ^ finrank (ZMod n) V = Nat.card V := by
      rw [natCard_eq_pow_finrank (K := ZMod n), Nat.card_zmod]
    have : Finite (ModN (Additive Qˣ) n) := Quotient.finite _
    rw [card, ← Nat.card_congr (ModN.liftEquiv'.trans (.subtypeUnivEquiv (p := fun f : Y => ∀ g, n • f g = 0) (by simp))), ← card, Subspace.dual_finrank_eq, card]
    exact AddSubgroup.index_range (f := (LinearMap.lsmul ℤ (Additive Qˣ) n).toAddMonoidHom)
  have (i : Fin m) : ∃ ρ : Y, ∀ (x : 𝓞 K) (u : Qˣ), u.1 = x → ρ (.ofMul u) = ψ i (span {x}) := by
    choose y k using fun u : Qˣ => Ideal.Quotient.mk_surjective u.1
    have w u := (unit _).1 (k u ▸ u.isUnit)
    have eq (x : 𝓞 K) (u : Qˣ) (h : u.1 = x) := (chars_congr (mem i) (w u) (mem_span_singleton.1 (Ideal.Quotient.eq.1 ((k u).trans h).symm))).symm
    exact ⟨.mk' (fun u => ψ i (span {y u.toMul})) fun _ _ => by rw [← (mem i).1 (w _) (w _), span_singleton_mul_span_singleton]; exact eq _ _ (by simp [k]), eq⟩
  choose ρ same using this
  have off {𝔟 : Ideal (𝓞 K)} (h : ↑t ∈ 𝔟) : Away N 𝔟 := (away_natCast cop).mono (by simpa)
  have w i : Away N (span {e i}) := away_iff_forall.2 fun 𝔭 m l => (off ((mem_above t0).1 (sub i 𝔭 m (by simpa using l))).2).notMem m.ne_top
  choose u eq using fun i => (unit _).2 (w i)
  let ev : Y →ₗ[ZMod n] Fin d → ZMod n := ⟨⟨fun f i => f (.ofMul (u i)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨s, right⟩ := ev.exists_rightInverse_of_surjective (by_contra fun ne => by
    obtain ⟨f, ne, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ne)
    obtain ⟨c, rfl⟩ := (dotProductEquiv _ _).surjective f
    obtain ⟨𝔭, m, w, l, ne⟩ := test c (by simpa using ne)
    let π := Ideal.Quotient.factor (𝔭.span_singleton_le_iff_mem.2 l)
    refine ne (.trans (Finset.sum_congr rfl fun i _ => congr(c i * index n _ (π $(eq i))).symm) (le ⟨.mk' (fun u => index n (ζ : 𝓞 K ⧸ 𝔭) (π u.toMul.1)) fun a b => ?_, rfl⟩))
    exact (congrArg _ (π.map_mul ..)).trans (index_mul (z.idealQuotient_mk (mt absNorm_eq_one_iff.1 m.ne_top) w) (a.toMul.isUnit.map π).ne_zero (b.toMul.isUnit.map π).ne_zero))
  have := LinearMap.finrank_le_finrank_of_injective (f := (Fintype.linearCombination (ZMod n) fun i => (fun 𝔭 : above K t => ψ i 𝔭, ρ i)).coprod (.prod 0 s)) <|
    (injective_iff_map_eq_zero _).2 fun ⟨c, v⟩ h => by
      obtain ⟨a, b⟩ : (∀ 𝔭 ∈ above K t, (∑ i, c i • ψ i) 𝔭 = 0) ∧ ∑ i, c i • ρ i + s v = 0 := by
        simpa [Fintype.linearCombination_apply, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, funext_iff] using h
      have char : ∑ i, c i • ψ i ∈ chars K n N := sum_mem fun i _ => Submodule.smul_mem _ _ (mem i)
      replace same (x : 𝓞 K) (u : Qˣ) (h : u.1 = x) : (∑ i, c i • ρ i) (.ofMul u) = (∑ i, c i • ψ i) (span {x}) := by simp [Y, same _ x u h]
      obtain rfl : v = 0 := funext fun i => by
        have := congr($b (.ofMul (u i)))
        rw [AddMonoidHom.add_apply, same _ _ (eq i), vanishes char (w i) fun 𝔭 m l => a _ (sub i 𝔭 m (by simpa using l)), zero_add] at this
        exact congr($right v i).symm.trans this
      rw [map_zero, add_zero] at b
      refine Prod.ext (funext (Fintype.linearIndependent_iff.1 free c ?_)) rfl
      simp only [Function.comp_apply, ← map_smul, ← map_sum]
      refine Germ.coe_eq.2 (eventually_inf_principal.2 ((eventually_away (Nat.pos_of_ne_zero N0)).mono fun 𝔭 w (_ : 𝔭.IsMaximal) => ?_))
      obtain ⟨𝔟, m, x, (e : _ = span {x})⟩ := classes 𝔭 (NeZero.ne 𝔭)
      obtain ⟨u, k⟩ := (unit x).2 (e ▸ w.mul (off m))
      have := char.1 w (off m)
      rw [e, ← same x u k, b, vanishes char (off m) fun 𝔮 q l => a _ ((mem_above t0).2 ⟨q, l m⟩), add_zero] at this
      exact this.symm
  grw [← small]; simpa using this

theorem exists_symbol [IsTotallyComplex K] {ψ} (r0 : r ≠ 0) (h : ψ ∈ chars K n r) : ∃ a ≠ 0, symbol n ζ a =ᶠ[primes K] ψ := by
  have two := prime.1.two_le
  have r1 : 1 < r * (n * (n - 1)) := one_lt_mul_of_le_of_lt (by omega) (one_lt_mul_of_lt_of_le two (by omega))
  obtain ⟨t, cop, classes⟩ := exists_classes K r1.pos.ne'
  have t0 : t ≠ 0 := fun e => r1.ne' ((Nat.coprime_zero_left _).1 (e ▸ cop))
  obtain ⟨g, mem, free⟩ := exists_independent z _ fun _ m => ((mem_above t0).1 m).1
  choose e _ sub eq using mem
  have (c : {c : _ → ZMod n // c ≠ 0}) : ∃ᶠ 𝔭 in primes K, ∑ i, c.1 i * symbol n ζ (e i) 𝔭 ≠ 0 := not_eventually.1 fun k =>
    c.2 (funext (Fintype.linearIndependent_iff.1 free c.1 (by simp only [← eq, ← map_smul, ← map_sum]; exact Germ.coe_eq.2 (k.mono (by simp)))))
  choose 𝔭 ne good w using fun c => ((this c).and_eventually ((eventually_good (n := n) one_ne_zero).and ((eventually_away (Nat.pos_of_ne_zero t0)).filter_mono inf_le_left))).exists
  obtain ⟨N, N0, cop, dvd, mem⟩ : ∃ N ≠ 0, t.Coprime N ∧ r * (n * (n - 1)) ∣ N ∧ ∀ c, ↑N ∈ 𝔭 c := ⟨_ * ∏ c, (𝔭 c).absNorm,
    mul_ne_zero r1.pos.ne' (Finset.prod_ne_zero_iff.2 fun c _ => mt absNorm_eq_zero_iff.1 ((good c).2.1.ne_bot two)), cop.mul_right (.prod_right fun c _ => (w c).symm), dvd_mul_right ..,
    fun c => mem_of_dvd _ (Nat.cast_dvd_cast ((Finset.dvd_prod_of_mem _ (Finset.mem_univ c)).mul_left _)) (absNorm_mem _)⟩
  suffices germ K n ψ ∈ symbols z (above K N) from this.imp fun _ => .imp_right (Germ.coe_eq.1 ·.2)
  by_contra no
  obtain ⟨g, all, free⟩ := exists_independent z _ fun _ m => ((mem_above N0).1 m).1
  replace free := free.finCons fun l => no (Submodule.span_le.2 (Set.range_subset_iff.2 all) l)
  choose a a0 bad eq using all
  choose j φ char same using fun i => exists_char z (a0 i) (r1.trans_le (Nat.le_of_dvd (by omega) dvd)) fun 𝔭 m l => (m.isPrime.mem_or_mem l).elim
    (𝔭.mem_of_dvd (by simpa [prime.1.pos] using Nat.cast_dvd_cast (α := 𝓞 K) (dvd_of_mul_left_dvd dvd))) fun l => ((mem_above N0).1 (bad i 𝔭 m l)).2
  have := count z (pow_ne_zero (∑ i, j i + 1) N0) t0 (cop.pow_right _) classes sub
    (fun c h => ⟨𝔭 ⟨c, h⟩, (good _).1, (good _).2.1, by rw [Nat.cast_pow]; exact pow_mem_of_mem _ (mem _) _ (Nat.succ_pos _), ne ⟨c, h⟩⟩) (ψ := Fin.cons ψ φ)
    (Fin.cases (chars_mono ((dvd_of_mul_right_dvd dvd).pow (by simp)) h) fun i =>
      chars_mono (pow_dvd_pow _ (Nat.le_succ_of_le (Finset.single_le_sum (by simp) (Finset.mem_univ i)))) (char i))
    (by rwa [Fin.comp_cons, show germ K n ∘ φ = g from funext fun i => (Germ.coe_eq.2 (same i)).trans (eq i)])
  have : (above K (N ^ (∑ i, j i + 1))).card ≤ (above K N).card := Finset.card_le_card fun 𝔭 l =>
    let ⟨m, l⟩ := (mem_above (pow_ne_zero _ N0)).1 l; (mem_above N0).2 ⟨m, m.isPrime.mem_of_pow_mem _ (Nat.cast_pow (α := 𝓞 K) .. ▸ l)⟩
  have := IsTotallyComplex.finrank K
  have := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  have : Units.rank K = Fintype.card (InfinitePlace K) - 1 := rfl
  omega

end Takagi
