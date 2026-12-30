import Gln.Motives.WeilConjectures.Dwork.Complex

open Finset Function Module MvPolynomial Sum Classical

noncomputable section
namespace Weil

variable {K N σ ρ : Type} {R k : Type*} [Field K] [CharZero K] [AddCommGroup N]
  [Module K N] [CommRing R] [CommRing k] {S : Set (Point k σ)} {T : System S} {ϖ : N ≃ₗ[K] N}
  {ν : Growth ϖ} {c : R →+* K} {𝔪 : Ideal R} {I : Finset (σ ⊕ T.ρ)}

theorem level_mem_levels {a} : level ∅ a ∈ T.levels ↔
    (∀ v, if v ∈ T.outside then v ∉ T.inside else v ∈ T.inside ↔ 0 ≤ a (inl v)) ∧
    ∀ j, if T.line j = 𝔻 then (if T.null j then 0 else 1) ≤ a (inr j) else a (inr j) < 0 := by
  simp [level, Box.mem_def]
  grind

theorem level_sub_mem (I a) :
    level ∅ (a - fun v ↦ if v ∈ I ∧ v.elim ⊤ T.null then 1 else 0) ∈ T.levels ↔
      level I a ∈ T.levels := by
  simp [level, Box.mem_def]
  grind (splits := 12)

def smallWords (B C : Set σ) : Set (σ →₀ ℕ) :=
  {m | ∃ u ∈ C, m u ≠ 0 ∧ (u ∉ B ∨ ↑m.support ⊆ B)}

theorem exists_point {B C : Set σ} {γ : ρ → MvPolynomial σ k}
    (large : ∀ s ∈ Ideal.span (.range γ), ¬↑(1 - s).support ⊆ smallWords B C) :
    ∃ x ∈ zeros γ, ∀ l, let R := if l ∈ B then x.O else ⊤
      x.val l ∈ R ∧ (l ∈ C → x.val l ∈ R.nonunits) := by
  let O := supported k B
  let J := Ideal.span (X (R := k) '' C)
  obtain ⟨𝔭, prime, le_𝔭, disjoint⟩ :=
      (Ideal.span (.range γ ∪ X '' (C \ B))).exists_le_prime_disjoint
      (O.toSubmonoid ⊓ MonoidHom.mker (Ideal.Quotient.mk J)) <| by
    simp only [Set.disjoint_left, Ideal.span_union, SetLike.mem_coe, Submodule.mem_sup,
      mem_ideal_span_X_image, ← eq_sub_iff_add_eq]
    rintro t ⟨_, mem, f, pole, rfl⟩ ⟨hO, hJ⟩
    refine large _ mem fun m hm ↦ ?_
    rw [← sub_add] at hm
    obtain hm | hm := mem_union.1 (support_add hm)
    ·
      grind [smallWords, mem_ideal_span_X_image.1 (Ideal.Quotient.eq.1 hJ.symm),
        mem_supported.1 (sub_mem O.one_mem hO), support_subset_vars_of_mem_support hm]
    ·
      grind [smallWords]
  let θ := algebraMap O 𝔭.ResidueField
  have proper : (J.comap O.val).map θ.rangeRestrict ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, Ideal.mem_map_iff_of_surjective _ θ.rangeRestrict_surjective]
    rintro ⟨n, hn, one⟩
    apply disjoint.notMem_of_mem_right ⟨(1 - n).2, Ideal.Quotient.eq.2 (by simpa)⟩
    simpa [← 𝔭.algebraMap_residueField_eq_zero] using! congr(1 - $one.1)
  obtain ⟨W, O_le, J_le⟩ := Ideal.image_subset_nonunits_valuationSubring _ proper
  rw [Ideal.span_le, Set.union_subset_iff, Set.range_subset_iff, Set.image_subset_iff] at le_𝔭
  refine ⟨⟨W, fun c ↦ O_le ⟨algebraMap k O c, rfl⟩, algebraMap (MvPolynomial σ k) _ ∘ X⟩,
    by simpa [aeval_algebraMap_apply] using le_𝔭.1, fun l ↦ ?_⟩
  split_ifs with hl
  ·
    let z : O := ⟨X l, Algebra.subset_adjoin (Set.mem_image_of_mem X hl)⟩
    exact ⟨O_le ⟨z, rfl⟩, fun hC ↦ J_le
      ⟨_, Ideal.mem_map_of_mem _ (x := z) (Ideal.subset_span (Set.mem_image_of_mem X hC)), rfl⟩⟩
  ·
    simpa [ValuationSubring.mem_nonunits_iff_or] using (le_𝔭.2 ⟨·, hl⟩)

variable [Fintype σ]

@[simp] theorem step_apply_eq_zero (b : step ν T.levels ∅) :
    ∀ a, level ∅ a ∉ T.levels → b.1 a = 0 :=
  b.2.2

variable (T ν c) (h : T.ρ → MvPolynomial σ R)

abbrev System.inverse : Set (σ ⊕ σ ⊕ T.ρ) := inr '' {v | v.elim (· ∈ T.outside) T.null}

abbrev System.bounded : Set (σ ⊕ σ ⊕ T.ρ) :=
  {l | l.elim (· ∈ T.inside) (·.elim (· ∈ T.outside) (T.line · = 𝔻))}

@[simps!] def System.exponent : (σ ⊕ σ ⊕ T.ρ →₀ ℕ) →+ σ ⊕ T.ρ → ℤ :=
  .mk' (fun m v ↦
    (if inr v ∈ T.inverse then -1 else 1) * m (inr v) + v.elim (m <| inl ·) fun _ ↦ 0) <| by
    intro a b
    funext v
    rcases v with v | v <;>
      simp only [Pi.add_apply, Finsupp.add_apply, Sum.elim_inl, Sum.elim_inr, Nat.cast_add] <;> ring

attribute [local grind =] System.exponent_apply Pi.sub_apply Pi.add_apply Prod.snd_add
  Finsupp.smul_apply Finsupp.support_subset_iff level_mem_levels

def System.laurent : MvPolynomial (σ ⊕ σ ⊕ T.ρ) R →+* End K (step ν T.levels ∅) :=
  .comp (AlgHom.toRingHom <| AddMonoidAlgebra.lift K _ _
    { toFun m := .restrict ((if level ∅ · ∈ T.levels then (1 : K) else 0) •
        .funLeft K N (· - T.exponent m.toAdd)) fun b hb ↦
          ⟨ν.move.along ((shift_mem (T.exponent m.toAdd)).2 hb.1) id, by simp +contextual⟩
      map_one' := by ext; simp +contextual
      map_mul' s t := by
        ext b a
        simp [← sub_sub, LinearMap.restrict]
        grind [step_apply_eq_zero] }) (map c)

@[simp] theorem laurent_monomial (m r b a) : (T.laurent ν c (monomial m r) b).1 a =
    (if level ∅ a ∈ T.levels then c r else 0) • b.1 (a - T.exponent m) := by
  rw [System.laurent, RingHom.comp_apply, map_monomial]
  simp [← single_eq_monomial]

def System.symbol (v : σ ⊕ T.ρ) : MvPolynomial (σ ⊕ σ ⊕ T.ρ) R :=
  let f := rename inl (v.elim X h)
  if inr v ∈ T.inverse ↔ v.isLeft then 1 - X (inr v) * f else X (inr v) - f

theorem laurent_symbol_inl (v : σ) : T.laurent ν c (T.symbol h (inl v)) = 0 := by
  ext
  by_cases hv : v ∈ T.outside
  all_goals
    simp [System.symbol, X, rename_monomial, hv, sub_eq_zero, ↓one_def, -monomial_zero']
    congr! 3
    grind

variable {T ν c h} {_ : TopologicalSpace N} [bounded : ∀ t, ν.space.ConvergesAt (0, 1) (c t)]
  (small : ∀ t ∈ 𝔪, t ≠ 0 → ν.space.ConvergesAt (1, 0) (c t))
  [IsTopologicalAddGroup N] [ContinuousConstSMul K N] [T2Space N] (b : step ν T.levels ∅)
  {ι : k →+* R ⧸ 𝔪} (same_image : ∀ j, (h j).map (Ideal.Quotient.mk 𝔪) = (T.h j).map ι)
  (no_solution : ∀ x, x ∉ S)

include no_solution in
theorem exists_small : ∃ s ∈ Ideal.span (.range (T.symbol T.h)),
    ↑(1 - s).support ⊆ smallWords T.bounded T.inverse := by
  by_contra! large
  obtain ⟨x, zero, bound⟩ := exists_point large
  let t v := x.val (inr v)
  let f v := aeval (x.val ∘ inl) (Sum.elim X T.h v)
  have symbol v : if inr v ∈ T.inverse ↔ v.isLeft then 1 = t v * f v else t v = f v := by
    simpa [System.symbol, apply_ite, ite_apply, aeval_rename, sub_eq_zero] using mem_zeros.1 zero v
  have inverse (R : ValuationSubring x.E) {y z} (eq : 1 = y * z) : y ∈ R.nonunits ↔ z ∉ R := by
    grind [R.mem_nonunits_iff_or]
  refine no_solution (x.proj inl) <| (T.mem _).2 ⟨fun j ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  ·
    trans f (inr j) ∈ ((T.line j).ring x).nonunits
    ·
      simp [f, Line.null]
    grind [cases Line]
  ·
    simpa [hv] using bound (inl v)
  ·
    simpa [f] using show f (inl v) ∉ x.O by grind

theorem le_size_of_small {m} (hm : m ∈ smallWords T.bounded T.inverse) (n : ℕ) (a) :
    let a' := a - T.exponent (n • m)
    level ∅ a' ∈ T.levels →
      n ≤ (size a).1 + (size a').2 ∧ (n ≤ (size a).1 ∨ (size a').1 ≤ (size a).1) := by
  intro a' _
  obtain ⟨_, ⟨u, _, rfl⟩, ne, line_or_bounded⟩ := hm
  have lower : a u + n ≤ a' u := by grind [Nat.le_mul_of_pos_right n ne.bot_lt]
  refine ⟨?_, line_or_bounded.imp ?_ fun _ ↦ sum_le_sum ?_⟩
  ·
    grind [le_size a u, le_size a' u]
  ·
    grind [le_size a u]
  ·
    grind

section

variable {n : MvPolynomial (σ ⊕ σ ⊕ T.ρ) R}
  (hn : ↑(n.map (Ideal.Quotient.mk 𝔪)).support ⊆ smallWords T.bounded T.inverse)
include small hn

theorem exp_term_mem {m} (term : m ∈ n.support) {b : _ × ℕ → N}
    (hb : b ∈ ν fun (a, k) ↦ size a + (0, k)) (box : ∀ i, level ∅ i.1 ∉ T.levels → b i = 0) :
    let B := fun ((a, k), (j : ℕ)) ↦ (dividedPower K j : K) • ϖ ^ (j : ℤ) •
      if j ≤ k ∧ level ∅ a ∈ T.levels then b (a - T.exponent (j • m), k - j) else 0
    (fun i ↦ ∑' j, c (n.coeff m) ^ j • B (i, j)) ∈ ν fun (a, k) ↦ size a + (0, k) := by
  intro B
  have disc : ν.space.ConvergesAt (if m ∈ smallWords T.bounded T.inverse then (0, 1) else (1, 0))
      (c (n.coeff m)) := by grind [coeff_map, Ideal.Quotient.eq_zero_iff_mem]
  let D := (size (T.exponent m)).2
  let M := 4 + D
  refine And.right <| disc.tsum_mem <| ν.smul _ <|
    ν.move.along hb _ M fun i ne ↦ ⟨if_pos (by simp_all), ?_⟩
  obtain ⟨⟨a, k⟩, j⟩ := i
  set a' := a - T.exponent (j • m)
  let p := (size a).1
  let p' := (size a').1
  let d := (size a).2
  let d' := (size a').2
  have cost : p' ≤ p + j * D ∧ d ≤ d' + j * D := by
    simpa using size_le (by simp [a'] : 1 • a - 1 • a' = j • T.exponent m)
  split_ifs with hm
  ·
    suffices p' ≤ M * (1 + p) ∧ d + k + j + j ≤ M * (1 + p + (d' + (k - j))) by simpa
    obtain ⟨le, order⟩ : j ≤ p + d' ∧ (j ≤ p ∨ p' ≤ p) := le_size_of_small hm j a (by grind)
    constructor
    ·
      grind [order.imp_left (Nat.mul_le_mul_right D)]
    ·
      grind [Nat.mul_le_mul_right D le]
  ·
    dsimp
    lia

theorem laurent_pow_mem :
    (fun (a, k) ↦ (T.laurent ν c (n ^ k) b).1 a) ∈ ν fun (a, k) ↦ size a + (0, k) := by
  rw [← dividedPower_smul_mem (·.2) 1, n.as_sum]
  refine n.support.induction_on' ?_ fun m F term _ hm ih ↦ ?_
  ·
    exact ν.move.along b.2.1 Prod.fst 1 fun (a, k) ↦ by cases k <;> simp [dividedPower]
  rw [sum_insert hm]
  convert exp_term_mem small hn term ih (by simp +contextual) with ⟨a, k⟩
  have choose j (le : j ≤ k) :
      (dividedPower K j * dividedPower K (k - j : ℕ) : K) = dividedPower K k * k.choose j := by
    simp [dividedPower, Nat.cast_choose, le, field, Nat.factorial_ne_zero, -Nat.cast_sub]
  rw [tsum_eq_sum (s := range (k + 1)) (by simp +contextual)]
  simp +contextual [add_pow, monomial_pow, choose, mem_range_succ_iff.1, smul_smul, smul_sum,
    ← Nat.cast_smul_eq_nsmul K, ← LinearEquiv.mul_apply, ← pow_add, -Nat.cast_sub,
    -CharP.cast_eq_zero]
  ac_rfl

theorem isUnit_one_sub_of_small : IsUnit (T.laurent ν c (1 - n)) := by
  rw [map_sub, map_one, n.as_sum]
  set φ := T.laurent ν c _
  have geometric (b) : let term a k := ((φ ^ k) b).1 a
      (∀ a, Summable (term a)) ∧ tsum ∘ term ∈ ν size := by
    simpa [φ, -map_sum] using (bounded 1).tsum_mem (by simpa using laurent_pow_mem small b hn)
  choose summable mem using geometric
  refine (End.isUnit_iff _).2 ⟨(injective_iff_map_eq_zero _).2 fun b hb ↦ ?_, fun b ↦ ?_⟩
  ·
    ext a
    simpa [End.pow_apply, iterate_fixed (sub_eq_zero.1 hb).symm, summable_const_iff]
      using summable b a
  use ⟨_, mem b, by simp +contextual⟩
  ext a
  refine sub_eq_of_eq_add (HasSum.zero_add ?_).tsum_eq
  simpa [pow_succ', φ, -ite_smul] using hasSum_sum fun e _ ↦ (summable ..).hasSum.const_smul _

end

include small same_image no_solution in
theorem exists_contraction : let Γ := koszul (T.laurent ν c ∘ T.symbol h)
    ∃ H, Γ * H + H * Γ = 1 ∧
      ∀ {z I}, (∀ J, #J = #I + 1 → J.toLeft = I.toLeft → z J = 0) → H z I = 0 := by
  obtain ⟨_, span, words⟩ := exists_small no_solution
  obtain ⟨g', rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 span
  choose g hg using fun v ↦ map_surjective _ Ideal.Quotient.mk_surjective ((g' v).map ι)
  let n := 1 - ∑ v, g v * T.symbol h v
  have image : n.map (Ideal.Quotient.mk 𝔪) = (1 - ∑ v, g' v * T.symbol T.h v).map ι := by
    simp [n, System.symbol, apply_ite, map_rename, same_image, hg]
  obtain ⟨u, hu⟩ : IsUnit (T.laurent ν c (1 - n)) :=
    isUnit_one_sub_of_small small (by grw [image, support_map_subset, words])
  refine ⟨contract fun v ↦ T.laurent ν c (v.elim 0 (g ∘ inr)) * u⁻¹, ?_,
    fun hz ↦ contract_mem (W := ⊥) (by simp +contextual [hz])⟩
  have comm {f f'} := (Commute.all f f').map (T.laurent ν c)
  refine (koszul_contract fun _ _ ↦ comm.mul_right (.units_inv_right (hu ▸ comm))).trans ?_
  ext : 3
  simpa [n, laurent_symbol_inl, mul_comm (g _), hu] using congr($u.mul_inv _)

variable (ϖ) in
@[simps! -isSimp]
def borel [Fintype ρ] (I : Finset (σ ⊕ ρ)) (null : ρ → Prop) :
    Series N (σ ⊕ ρ) ≃ₗ[K] Series N (σ ⊕ ρ) :=
  .funCongrLeft K N (.subRight fun v ↦ if v ∈ I ∧ v.elim ⊤ null then 1 else 0) ≪≫ₗ
    .piCongrRight fun a ↦
      (∏ j, dividedPower K (a (inr j) - if inr j ∈ I then 1 else 0)) • ϖ ^ ∑ j, a (inr j)

theorem borel_mem {b} : borel ϖ I T.null b ∈ step ν T.levels I ↔ b ∈ step ν T.levels ∅ := by
  let s (v) : ℤ := if v ∈ I ∧ v.elim ⊤ T.null then 1 else 0
  have growth : borel ϖ I T.null b ∈ ν size ↔ b ∈ ν size := by
    simp only [funext (borel_apply ϖ I _ b)]
    induction (univ : Finset T.ρ) using cons_induction with
    | empty =>
      simpa using! shift_mem s
    | cons j J hj ih =>
      let i : ℤ := if inr j ∈ I then 1 else 0
      have one : dividedPower K i = 1 := by aesop (add simp dividedPower)
      rw [← ih, iff_comm, ← dividedPower_smul_mem (fun _ ↦ i) 1,
        ← dividedPower_smul_mem (· (inr j) - i) 1 fun a ↦ by grind [le_size a (inr j)]]
      simp [hj, one, smul_smul, zpow_add, zpow_sub]
      rfl
  refine and_congr growth ((Equiv.subRight s).forall_congr fun _ ↦ ?_)
  simp [borel_apply, prod_ne_zero_iff, ← level_sub_mem I, s]

variable {P : MvPolynomial σ R}

theorem differential_borel {z : _ → step ν T.levels ∅}
    (hz : ∀ J, #J.toLeft < #I.toLeft → z J = 0) :
    differential T.levels ϖ ((lagrange P h).map c) (fun I ↦ borel ϖ I T.null (z I)) I =
      borel ϖ I T.null (koszul (T.laurent ν c ∘ T.symbol h) z I).1 := by
  ext a
  simp only [End.mul_apply, cut_apply, ← level_sub_mem I, koszul_apply, map_sum, Finset.sum_apply,
    Submodule.coe_sum]
  split_ifs with ha
  case neg => simp [borel_apply, ha]
  refine sum_congr rfl ?_
  rintro (v | j) hj
  ·
    have hz' (d : DecidableEq _) : z (@Finset.erase _ d I (inl v)) = 0 :=
      hz _ (card_lt_card ⟨toLeft_subset_toLeft (@erase_subset _ d _ _),
        fun hs ↦ @notMem_erase _ d _ _ (mem_toLeft.1 (hs (mem_toLeft.2 hj)))⟩)
    simp [hz']
  generalize z _ = b
  set y : σ ⊕ T.ρ := inr j
  let β := borel ϖ (I.erase y) T.null b
  let B f := borel ϖ I T.null (T.laurent ν c f b) a
  let s := if T.null j then 0 else 1
  have symbol : T.symbol h y = X (inr y) ^ (1 - s) - X (inr y) ^ s * rename inl (h j) := by
    aesop (add simp System.symbol)
  have euler_term : (a y : K) • β a = B (X (inr y) ^ (1 - s)) := by
    simp [β, B, X_pow_eq_monomial, borel_apply, Fintype.prod_eq_mul_prod_subtype_ne _ j, smul_smul,
      ← mul_assoc, ha, hj, y, -Finsupp.single_tsub]
    by_cases zero : a y = 0
    ·
      rw [zero, step_apply_eq_zero b (_ - T.exponent _) (by grind)]
      simp
    rw [mul_dividedPower zero]
    congr! 3
    ·
      grind
    ·
      grind
  have phase_term (f : MvPolynomial σ R) :
      ϖ (mul K (X y * rename inl (f.map c)) β a) = B (X (inr y) ^ s * rename inl f) := by
    refine f.induction_on' (fun m r ↦ ?_) (by simp +contextual [B])
    simp [β, B, X, monomial_pow, rename_monomial, borel_apply, ha, smul_comm (c r), y,
      m.mapDomain_of_notMem_range, Finsupp.single_apply, ← zpow_one_add, ← LinearEquiv.mul_apply]
    clear ha euler_term
    congr! 4
    ·
      grind
    ·
      simp [_root_.funext_iff, m.mapDomain_of_notMem_range, inl_injective]
      grind
  simp [symbol, nabla, map_lagrange, pderiv_inr_lagrange, euler_term, phase_term, β, B, y, -map_mul]

include small same_image no_solution in
theorem acyclic_system : (dwork ν T.levels ((lagrange P h).map c)).Acyclic := by
  refine (acyclic_subcomplex _).2 fun j x hx ↦ ?_
  obtain ⟨H, homotopy, H_zero⟩ := exists_contraction small same_image no_solution
  set Γ := koszul (T.laurent ν c ∘ T.symbol h)
  obtain ⟨n, low⟩ : ∃ n, ∀ I, #I.toLeft + n ≤ Fintype.card σ → x I = 0 :=
    ⟨Fintype.card σ + 1, by omega⟩
  induction n generalizing x with
  | zero => exact ⟨0, by simpa [_root_.funext_iff, eq_comm, card_le_univ] using low⟩
  | succ n ih =>
  obtain ⟨z, rfl⟩ := (LinearEquiv.piCongrRight (borel ϖ · T.null)).surjective x
  lift z to Finset (σ ⊕ T.ρ) → step ν T.levels ∅ using fun I ↦ borel_mem.1 (hx.1.1 I trivial)
  have hy : (fun I ↦ borel ϖ I T.null (H z I)) ∈ forms ν T.levels (j - 1) :=
    ⟨fun I _ ↦ borel_mem.2 (by simp),
      fun I hI ↦ by simpa using H_zero fun J _ _ ↦ by simpa using hx.1.2 J (by grind)⟩
  refine (Submodule.sub_mem_iff_left _ (Submodule.mem_map_of_mem hy)).1 <|
    ih _ (sub_mem hx ⟨differential_mem hy, differential_differential hy⟩) fun I hI ↦ ?_
  replace low J (lt : #J.toLeft < #I.toLeft) : z J = 0 := by simpa using low J (by omega)
  have zero : H (Γ z) I = 0 := H_zero fun J _ same ↦ by
    simpa using (differential_borel (same ▸ low)).symm.trans (congrFun hx.2 J)
  rw [Pi.sub_apply, differential_borel (by grind)]
  simpa [zero, sub_eq_zero] using congr($homotopy z I).symm

end Weil
