import Gln.Motives.WeilConjectures.Classical.Riesz
import Gln.Motives.WeilConjectures.Dwork.Frobenius
import Gln.Motives.WeilConjectures.Classical.CharacterSums

open Asymptotics Filter Finset Function Module Real Topology Classical
open scoped ENNReal lp NNReal

noncomputable section
namespace Weil
variable {K σ : Type} [NontriviallyNormedField K] [Fintype σ] [DecidableEq σ] {W : Box σ} {j : ℤ}

theorem nuclearAt_forms [CompleteSpace K] [IsUltrametricDist K] [IsAlgClosed K]
    {u : End K (Form K σ)} {c : Finset σ → ℝ≥0} {r r'}
    (hu : ∀ x I (C : ℝ≥0), (∀ a, ‖x I a‖ ≤ C * weight size r a) →
      ∀ a, ‖u x I a‖ ≤ c I * C * weight size r' a) (larger : r'.1 < r.1 ∧ r.2 < r'.2) :
    let B := forms (kothe K (pure r)) W j
    let ι := {(a, I) | level I a ∈ W ∧ #I = j}
    (∀ x ∈ B, u x ∈ B) → (∀ l : Kˣ, NuclearAt u l B) ∧ ∀ n ≠ 0, ∃ τ,
      HasSum (ι.indicator fun (a, I) ↦ (u ^ n) (Pi.single I (Pi.single a 1)) I a) τ ∧
      HasSum (fun l : Kˣ ↦ multiplicity u l B • l.1 ^ n) τ := by
  intro B ι stable
  obtain ⟨k, hk⟩ := NormedField.exists_one_lt_norm K
  choose t ne upper _ lower using fun a : σ → ℤ ↦
    rescale_to_shell hk (show 0 < weight size r a from exp_pos _) (one_ne_zero' K)
  let form (z : ℓ^∞(ι, K)) (I a) := if h : (a, I) ∈ ι then z ⟨_, h⟩ * t a else 0
  have bound (z I a) : ‖form z I a‖ ≤ ‖z‖₊ * weight size r a := by
    unfold form
    split_ifs
    · grw [norm_mul, lp.norm_apply_le_norm ENNReal.top_ne_zero, ← upper]
      simp
    · rw [norm_zero]
      positivity
  let e : B ≃ₗ[K] ℓ^∞(ι, K) :=
    { toFun y := ⟨fun i ↦ y.1 i.1.2 i.1.1 / t i.1.1, by
        obtain ⟨C, hC⟩ := isBigO_top.1 (isBigO_pi.2 fun I ↦ (mem_forms.1 y.2 I).1)
        refine memℓp_infty ⟨C * ‖k‖, Set.forall_mem_range.2 fun i ↦ ?_⟩
        grw [norm_div, div_eq_mul_inv, lower, norm_le_pi_norm (y.1 · _), hC]
        simp [field]⟩
      invFun z := ⟨form z, mem_forms.2 fun I ↦
        ⟨.of_const_mul_right (.of_norm_le (bound z I)), by simp +contextual [form, ι]⟩⟩
      map_add' _ _ := lp.ext (funext fun _ ↦ add_div ..)
      map_smul' _ _ := lp.ext (funext fun _ ↦ mul_div_assoc ..)
      left_inv y := forms_ext.2 (by simp +contextual [form, ne, ι])
      right_inv z := by simp [form, ne] }
  have unit (i : ι) :
      form (lp.single ∞ i 1) = t i.1.1 • Pi.single i.1.2 (Pi.single i.1.1 1) := by
    ext I a
    simp [form, Pi.single_apply, ite_apply, Subtype.ext_iff]
    grind
  let φ := e.conjRingEquiv (u.restrict stable)
  have rows (z i) : ‖φ z i‖ ≤ weight size (r' - r) i.1.1 * (‖k‖ * c i.1.2) * ‖z‖ :=
    (norm_div (u (form z) ..) _).trans_le <| by
      grw [div_eq_mul_inv, lower, hu _ _ _ (bound z _)]
      simp [sub_mul, exp_sub, field]
  have ratio : Summable fun a : σ → ℤ ↦ weight size (r' - r) a :=
    summable_weight (sub_neg.2 larger.1) (sub_pos.2 larger.2)
  have riesz := nuclearAt_of_rows _
    ((summable_mul_of_summable_norm ratio.norm (g := (‖k‖ * c ·)) .of_finite).subtype ι) rows
  have transfer (l) := nuclearAt_congr (f := B.subtype ∘ₗ e.symm) φ u l
    (by simp [φ, Semiconj]) (B.injective_subtype.comp e.symm.injective)
  have entry (n) (i : ι) : (φ ^ n) (lp.single ∞ i 1) i =
      (u ^ n) (Pi.single i.1.2 (Pi.single i.1.1 1)) i.1.2 i.1.1 := by
    simp [← map_pow, φ, End.pow_restrict _ stable, e, unit, ne]
  simpa [transfer, entry, ← hasSum_subtype_iff_indicator] using! riesz

variable {E : Type*} [Field E] [Fintype E]

theorem hasSum_diagonal {y : Series K σ} (hy : support y ⊆ Set.Ici 0) {τ : MulChar E K}
    (hτ : Injective τ) {s}
    (hs : HasSum (fun a ↦ ∑ x : σ → E, y a * τ (∏ v, x v ^ a v)) s) :
    let N : ℤ := 1 - Nat.card E
    HasSum (fun a ↦ (-1) ^ Fintype.card σ *
      ∑ I with level I a ∈ 𝔸.box, (-1) ^ #I * Nat.card E ^ #I * y (N • a)) s := by
  intro N
  have neg : N < 0 := by simpa [N] using Fintype.one_lt_card
  replace hs : HasSum (fun a ↦ y a * ∏ v,
      if -N ∣ a v then (Nat.card E : K) - if a v ≠ 0 then 1 else 0 else 0) s := by
    refine hs.congr_fun fun a ↦ ?_
    rw [← mul_sum, mul_eq_mul_left_iff, or_iff_not_imp_right]
    intro ne
    lift a to σ → ℕ using hy ne
    simp [← Fintype.prod_sum fun v x ↦ τ x ^ a v, sum_map_pow hτ, N, ← Int.natCast_dvd_natCast,
      Fintype.card_pos]
  refine (((smul_right_injective _ neg.ne).hasSum_iff fun a ha ↦ ?_).2 hs).congr_fun fun a ↦ ?_
  ·
    contrapose! ha
    exact ⟨(a · / N), funext (by simp_all [prod_ite_zero, Int.mul_ediv_cancel'])⟩
  rw [← sum_mul, ← mul_assoc, comp, mul_comm (y _), mul_eq_mul_right_iff, or_iff_not_imp_right]
  intro ne
  have le (v) : a v ≤ 0 := nonpos_of_mul_nonneg_right (hy ne v) neg
  have affine (I) : level I a ∈ 𝔸.box ↔ ∀ v ∉ I, a v ≠ 0 := forall_congr' (by grind [level])
  simp only [← neg_sub (ite ..), prod_ite_zero, prod_neg, prod_sub]
  simp [affine, sum_filter, neg.ne]

namespace Lifting
variable {F : Type*} [Field F] [L : Lifting K F] {P : MvPolynomial σ K} {G : MvPolynomial σ F}
  (hP : L.Lifts P G)
include hP

theorem Lifts.hom_pow (r : ℕ) :
    ((hP.hom W 0 1 hP).f j).hom ^ r = ((hP.hom W 0 r hP).f j).hom := by
  induction r with
  | zero =>
    simp [End.one_eq_id]
  | succ r ih =>
    rw [pow_succ, ih, ← hP.hom_comp hP hP]
    rfl

theorem Lifts.norm_φ_le (𝔞 : Line) : ∀ᶠ r in 𝓝[>] 0 ×ˢ 𝓝[>] 0, ∃ c : Finset σ → ℝ≥0,
    ∀ x I (C : ℝ≥0), (∀ a, ‖x I a‖ ≤ C * weight size r a) → ∀ a,
      ‖L.φ 𝔞.box P P (𝔞.pick 0 1) (𝔞.pick 1 0) x I a‖ ≤
        c I * C * weight size (r.1 / Nat.card F, Nat.card F * r.2) a := by
  unfold φ
  extract_lets m n
  apply ((hP.isExp _ _ hP).norm_le m n).mono
  rintro r ⟨c, schur⟩
  refine ⟨fun I ↦ ‖(n / m : K)‖₊ ^ #I * c, fun x I C hx a ↦ ?_⟩
  rw [End.mul_apply, cut_apply]
  split_ifs with mem
  · grw [twist_apply, Pi.smul_apply, norm_smul, (schur _ C hx a).1]
    have zero := size_eq_zero mem
    cases 𝔞 <;> simp [weight, m, n, zero, div_eq_inv_mul, mul_assoc] at zero ⊢
  · rw [norm_zero]
    positivity

theorem Lifts.riesz (𝔞 : Line) (j : ℤ) :
    let W := 𝔞.box
    let m := 𝔞.pick 0 1
    let n := 𝔞.pick 1 0
    let u := L.φ W P P m n
    let w := ((hP.hom W m n hP).f j).hom
    (∀ l : Kˣ, NuclearAt w l) ∧ ∀ k ≠ 0, ∃ τ,
      HasSum ({(a, I) | level I a ∈ W ∧ #I = j}.indicator fun (a, I) ↦
        (u ^ k) (Pi.single I (Pi.single a 1)) I a) τ ∧
      HasSum (fun l : Kˣ ↦ multiplicity w l • l.1 ^ k) τ := by
  intro W m n u w
  obtain ⟨e, he, bound⟩ := (nhdsGT_basis 0).prod_self.eventually_iff.1 (hP.norm_φ_le 𝔞)
  choose c bound using bound
  have larger (s : Set.Ioo 0 e × Set.Ioo 0 e) : ∀ᶠ p in 𝓝 (s, s),
      (p.1.1 / Nat.card F : ℝ) < p.2.1 ∧ p.2.2 < (Nat.card F * p.1.2 : ℝ) := by
    apply Eventually.and <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
      (by simp [div_lt_self, Finite.one_lt_card, s.1.2.1, s.2.2.1])
  let V (t : Set.Ioo 0 e × Set.Ioo 0 e) := forms (kothe K (pure (t.1, t.2))) W j
  have near (s) : ∀ᶠ p in 𝓝 (s, s), ∀ x ∈ V p.1, u x ∈ V p.2 := by
    filter_upwards [larger s] with p lt x hx
    refine (hP.isExp m n hP).filtered.cut_mem hx fun I ↦ ?_
    obtain ⟨C, hC⟩ := exists_le_weight (mem_forms.1 hx I).1
    exact .of_const_mul_right <| .of_norm_le fun a ↦
      (bound ⟨p.1.1.2, p.1.2.2⟩ x I C hC a).trans <| by
        dsimp only [weight]
        grw [lt.1, ← lt.2]
  choose nuclear trace using fun t ↦ nuclearAt_forms (bound ⟨t.1.2, t.2.2⟩)
    (larger t).self_of_nhds (near t).self_of_nhds
  have := Classical.inhabited_of_nonempty (Set.nonempty_Ioo_subtype he)
  have mem (x) : x ∈ forms L.growth W j ↔ ∀ᶠ t in atBot.curry atBot, x ∈ V t := by
    simp [V, mem_forms, kothe, eventually_curry_iff, ← map_coe_Ioo_atBot he]
  have limit (l : Kˣ) := NuclearAt.of_scale mem l.ne_zero near (nuclear · l) default
  have term (l) := nuclearAt_congr w u l (fun _ ↦ rfl) (Submodule.injective_subtype _)
  simpa [term, limit] using! trace default

omit hP
variable (E)

theorem trace_formula [Algebra F E] : ∃ χ : AddChar E K,
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {G : MvPolynomial σ F} M,
      L.eigenvalues 𝔸.box G 𝔸 = .of M →
      (-1) ^ Fintype.card σ * tr M (finrank F E) = ∑ x : σ → E, χ (G.aeval x - G.aeval 0) := by
  let := L.ι.toAlgebra
  obtain ⟨ι, τ, hτ⟩ := exists_teichmuller K E F
  let L' : Lifting K E := ⟨ι, τ, hτ, L.π, Algebra.ringChar_eq F E ▸ L.π_pow⟩
  have extend : L'.ι.comp (algebraMap F E) = L.ι := ι.comp_algebraMap
  have injective : Injective (τ.ringHomComp (Subring.subtype _)) :=
    Subtype.val_injective.comp (.of_comp (funext hτ ▸ ι.toRingHom.injective))
  refine L'.exists_addChar.imp fun χ value σ _ _ G M finite ↦ ?_
  have h := L.lifts G
  set P := L.lift G
  have lifts : L'.Lifts P (G.map (algebraMap F E)) :=
    h.imp (by simp +contextual [MvPolynomial.map_map, extend])
  have values : L'.HasValues (P - P.expand (Nat.card E)) fun x ↦ χ (G.aeval x - G.aeval 0) := by
    simpa [MvPolynomial.aeval_def] using value lifts
  set r := finrank F E
  choose nuclear t diagonal eigenvalues using h.riesz 𝔸
  have hopf : tr M r = ∑ j ∈ Icc (0 : ℤ) (Fintype.card σ), (-1) ^ j * t j r finrank_pos.ne' :=
    (hasSum_tr nuclear r finite fun _ ↦ subsingleton_forms).unique
      (hasSum_sum fun j _ ↦ (eigenvalues j r _).mul_left _)
  refine HasSum.unique (.mul_left _ ?_)
    (hasSum_diagonal values.nonneg injective (hasSum_sum fun x _ ↦ values.value x))
  rw [hopf]
  refine .congr_fun ((hasSum_sum fun j _ ↦ (diagonal j r finrank_pos.ne').mul_left _).prod_fiberwise
    fun _ ↦ hasSum_sum_of_ne_finset_zero (by simp +contextual)) fun a ↦ sum_congr rfl fun I mem ↦ ?_
  rw [mem_filter_univ] at mem
  let x : Form K σ := Pi.single I (Pi.single a 1)
  have power : (L.φ 𝔸.box P P 0 1 ^ r) x = L'.φ 𝔸.box P P 0 1 x := by
    simpa [End.pow_restrict _ _, φ, r, ← natCard_eq_pow_finrank] using! congr(($(h.hom_pow r)
      ⟨x, single_mem_forms (mem_step.2 ⟨single_mem_kothe, by grind⟩) rfl⟩).1)
  trans (-1) ^ #I * L'.φ 𝔸.box P P 0 1 x I a
  ·
    simp [x, φ, cut_apply, mem, kernel_single, sub_mul, mul_assoc]
  ·
    simp [← power, x, Set.indicator, mem, card_le_univ]

end Weil.Lifting
