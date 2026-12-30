import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.GradedInduction

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal
open Function Set Filter
open scoped Topology
open Submodule (span)
open Rees

variable [Datum] {P : Type} [Leaf P] {𝕜 : Coef} {Y : Set P} {𝓡 : Finset (P → ℝ≥0)} {s : Finset (P → Cl)} {τ ω : P → ℝ≥0} {f : P → Cl}
  {ι κ : Type} [Fintype ι] [Finite κ]

namespace Domain

theorem uniform (d : Domain 𝕜 Y) (h : ∀ ρ ∈ 𝓡, NefOn 𝕜 Y ρ) (F : Filter ℝ≥0) (τ : P → ℝ≥0) : ∀ᶠ C in F, ∀ σ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)),
    ∀ B, (∀ᶠ C in F, B ≤ C) → ∀ f ∈ Sec 𝕜 Y σ, f ∈ Sec 𝕜 Y (B • (σ * τ)) → f ∈ Sec 𝕜 Y (C • (σ * τ)) := by
  obtain ⟨A, M⟩ := d.exists_isModel
  filter_upwards [M.induction (s := ∅) .rfl h (by simp) (eqOn_refl ..) 1 (fun σ n f => n = 0 ∧ f ∈ Sec 𝕜 Y σ ∧ ∀ᶠ C in F, f ∈ Sec 𝕜 Y (C • (σ * τ)))
    (fun σ n f x => by simpa [x.1] using x.2.1) F (fun C σ _ f => f ∈ Sec 𝕜 Y (C • (σ * τ))) fun _ _ _ x => x.2.2] with C I σ m B l f a b
  obtain ⟨u, -, U, I⟩ := I σ m 0 f ⟨rfl, a, l.mono fun C l => Sec_mono .rfl (fun _ _ => mul_le_mul_left l _) b⟩ 2⁻¹ (by simp) (Sec 𝕜 Y (C • (σ * τ))) <| by
    rintro σ j g G ρ r rfl e a i c C q Q
    obtain rfl : r = 0 := by omega
    simpa [mul_assoc] using mul_mem_Sec (pow_le_Sec (span_le_Sec (by simp)) _ Q) (Integral.mul_mem_Sec (M.le i) (mul_mem_Sec C G))
  refine ⟨a.1, fun z m => ?_⟩
  have l : ‖-u z‖₊ < ‖(1 : Cl)‖₊ := by simpa using (U.2 z m).trans_lt two_inv_lt_one
  simpa only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, nnnorm_mul, sub_eq_add_neg (1 : Cl), IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm l.ne',
    ↓max_eq_left l.le, nnnorm_one, one_mul] using I.2 z m

theorem gap (d : Domain 𝕜 Y) (h : ∀ ρ ∈ 𝓡, NefOn 𝕜 Y ρ) :
    ∃ b < (1 : ℝ≥0), ∀ σ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), ∀ c < (1 : ℝ≥0), Sec 𝕜 Y (c • σ) ≤ Sec 𝕜 Y (b • σ) := by
  have := nhdsLT_neBot_of_exists_lt ⟨(0 : ℝ≥0), one_pos⟩
  obtain ⟨b, l, H⟩ := (eventually_mem_nhdsWithin.and (d.uniform h (𝓝[<] 1) 1)).exists
  simp only [mul_one] at H
  exact ⟨b, l, fun σ m c l f k => H σ m c (nhdsWithin_le_nhds (eventually_ge_nhds l)) f (Sec_mono .rfl (fun _ _ => mul_le_of_le_one_left' l.le) k) k⟩

theorem schwarz (d : Domain 𝕜 Y) (h : ∀ ρ ∈ 𝓡, NefOn 𝕜 Y ρ) : ∃ C : ℝ≥0, ∀ σ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), ∀ ρ ∈ 𝓡,
    ∀ (n : ℕ) (B ε : ℝ≥0), Sec 𝕜 Y (B • (σ * ρ ^ n)) ⊓ Sec 𝕜 Y (ε • σ) ≤ Sec 𝕜 Y ((ε * C ^ n) • (σ * ρ ^ n)) := by
  obtain ⟨C, H⟩ := (𝓡.eventually_all.2 fun ρ _ => d.uniform h atTop ρ).exists
  refine ⟨ℓ * C, fun σ m ρ r n B ε f => ?_⟩
  rintro ⟨a : f ∈ Sec .., b : f ∈ Sec ..⟩
  induction n generalizing B with
  | zero => simpa using b
  | succ n I =>
  obtain ⟨D, l⟩ := d.exists_le (h ρ r)
  have I := I (B * D) (Sec_mono .rfl (fun z m => by simp only [pow_succ, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; grw [← l z m]; exact le_of_eq (by ring)) a)
  rw [pow_succ, ← mul_assoc] at a ⊢; rw [pow_succ, ← mul_assoc σ]
  have H := H ρ r _ (mul_mem m (pow_mem (Submonoid.subset_closure r) n))
  generalize ε * (ℓ * C) ^ n = ε, σ * ρ ^ n = σ at I a H ⊢
  obtain rfl | p := eq_or_ne ε 0
  · simpa using I
  obtain ⟨k, lo, hi⟩ := NNReal.exists_mem_Ioc_zpow p one_lt_ell
  have fn : IsFn 𝕜 fun z => (ℓ : Cl) ^ (k + 1) * f z := (isFn_const (zpow_mem (natCast_mem ..) _)).mul b.1
  have e (x : Cl) y : ‖(ℓ : Cl) ^ (k + 1) * x‖₊ ≤ y ↔ ‖x‖₊ ≤ ℓ ^ (k + 1) * y := by
    rw [nnnorm_mul, nnnorm_zpow, nnnorm_ell, inv_zpow, inv_mul_le_iff₀ (zpow_pos ell_pos _)]
  have H := H (‖(ℓ : Cl) ^ (k + 1)‖₊ * B) (eventually_ge_atTop _) _ ⟨fn, fun z m => (e ..).2 ((I.2 z m).trans (mul_le_mul_left hi _))⟩
    ⟨fn, fun z m => (nnnorm_mul ..).trans_le ((mul_le_mul_right (a.2 z m) _).trans (mul_assoc ..).ge)⟩
  refine ⟨b.1, fun z m => ((e ..).1 (H.2 z m)).trans ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, zpow_add_one₀ ell_pos.ne', mul_assoc]; gcongr

theorem dense (d : Domain 𝕜 Y) (k : ∀ g ∈ s, IsFn 𝕜 g) (m : f ∈ Sec 𝕜 Y (maxNorm s)) {ε : ℝ≥0} (p : 0 < ε) :
    ∃ n : ℕ, ∃ g ∈ Sec 𝕜 univ fun z => (ℓ * height z) ^ n * maxNorm s z, f - g ∈ Sec 𝕜 Y fun z => ε * ‖f z‖₊ := by
  obtain ⟨A, M⟩ := d.exists_isModel
  obtain ⟨u, a, b⟩ := M.dense (fun z => one_le_mul one_lt_ell.le (one_le_height z)) (fun _ m => (M.le m).1.tame) k m p
  exact (Eventually.exists b).imp fun n b => ⟨_, b, by rw [one_sub_mul, sub_sub_cancel]; exact mul_mem_Sec a ⟨m.1, fun _ _ => le_rfl⟩⟩

theorem finite (d : Domain 𝕜 Y) (b : BddAbove (τ '' Y)) : ∃ t : Finset (P → Cl), (∀ g ∈ t, g ∈ Sec 𝕜 Y τ) ∧
    ∀ ε > (0 : ℝ≥0), Sec 𝕜 Y τ ≤ span 𝕜.int t * Sec 𝕜 Y 1 ⊔ Sec 𝕜 Y (ε • τ) := by
  classical
  obtain ⟨⟨A, M⟩, C, b⟩ := And.intro d.exists_isModel b
  obtain ⟨t, I⟩ := (M.induction (s := ∅) (𝓡 := ∅) .rfl (by simp) (by simp) (eqOn_refl ..) C (fun σ n f => n = 0 ∧ σ = 1 ∧ f ∈ Sec 𝕜 Y τ)
    (by rintro _ _ f ⟨rfl, rfl, h⟩; exact Sec_mono .rfl (fun z m => by simpa using b ⟨z, m, rfl⟩) h) atTop
    (fun (t : Finset _) σ _ f => σ = 1 ∧ f ∈ t.filter (· ∈ Sec 𝕜 Y τ)) fun _ _ f x => (eventually_ge_atTop {f}).mono (by simp [x])).exists
  refine ⟨t.filter (· ∈ Sec 𝕜 Y τ), by simp, fun ε p f h => (I 1 (one_mem _) 0 f ⟨rfl, rfl, h⟩ ε p _ ?_).elim fun u I => mem_sup I.2.1 h I.2.2⟩
  rintro _ j g ⟨rfl, G⟩ ρ m x y a i c C q Q
  obtain rfl := x.trans (mul_one _)
  obtain rfl : m = 0 := by omega
  have h := Integral.mul_mem_Sec (pow_le_Sec (span_le_Sec (by simp)) _ Q) (Integral.mul_mem_Sec (M.le i) C)
  convert Submodule.mul_mem_mul (Submodule.subset_span (Finset.mem_coe.2 G)) h using 1; ring

theorem generate (d : Domain 𝕜 Y) (h : ∀ ρ ∈ 𝓡, NefOn 𝕜 Y ρ) (k : ∀ g ∈ s, IsFn 𝕜 g) (e : EqOn (maxNorm s) ω Y) (b : BddAbove (τ '' Y)) :
    ∀ᶠ n : ℕ in atTop, ∀ σ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), ∀ m : ℕ, ∀ ε > (0 : ℝ≥0),
      Sec 𝕜 Y (τ * σ * ω ^ (n + m)) ≤ span 𝕜.int (s : Set (P → Cl)) ^ m * Sec 𝕜 Y (τ * σ * ω ^ n) ⊔ Sec 𝕜 Y (ε • (τ * σ * ω ^ (n + m))) := by
  obtain ⟨⟨A, M⟩, C, b⟩ := And.intro d.exists_isModel b
  filter_upwards [M.induction .rfl h k e C (fun σ n f => f ∈ Sec 𝕜 Y (τ * σ * ω ^ n))
    (fun σ n f h => Sec_mono .rfl (fun z m => (mul_assoc ..).trans_le (mul_le_mul_left (b ⟨z, m, rfl⟩) _)) h) atTop
    (fun N σ n f => n ≤ N ∧ f ∈ Sec 𝕜 Y (τ * σ * ω ^ n)) fun _ n _ x => (eventually_ge_atTop n).mono fun _ l => ⟨l, x⟩] with n I σ o m ε p f h
  refine (I σ o _ f h ε p _ ?_).elim fun u I => mem_sup I.2.1 h I.2.2
  rintro σ j g ⟨l, G⟩ ρ r rfl y a i c C q Q
  obtain ⟨n, rfl⟩ := exists_add_of_le l
  obtain rfl : r = m + n := by omega
  have Q := Submodule.mul_mem_mul Q (Integral.mul_mem_Sec (M.le i) (mul_mem_Sec C G))
  rw [submodule_pow_add, mul_assoc] at Q
  exact mul_le_mul_right (α := Submodule 𝕜.int (P → Cl)) (Submodule.mul_le.2 fun q Q g G => by
    convert mul_mem_Sec (pow_le_Sec ((span_le_Sec k).trans (Sec_congr e).le) _ Q) G using 2; ring) _ Q

theorem stable (d : Domain 𝕜 Y) (h : ∀ ρ ∈ 𝓡, NefOn 𝕜 Y ρ) {p : ι → P → Cl} (k : ∀ i, IsFn 𝕜 (p i))
    (e : ∀ z ∈ Y, Finset.univ.sup (‖p · z‖₊) = ω z) (M : (P → ℝ≥0) → Submodule 𝕜.int (κ → P → Cl)) (C : ℝ≥0)
    (b : ∀ σ, ∀ f ∈ M σ, ∀ S, f S ∈ Sec 𝕜 Y (C • σ)) (m : ∀ ρ σ, ∀ c ∈ Sec 𝕜 Y ρ, ∀ f ∈ M σ, c • f ∈ M (ρ * σ)) :
    ∀ᶠ n : ℕ in atTop, ∀ σ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), ∀ f ∈ M (σ * ω ^ (n + 1)), ∃ u ∈ Sec 𝕜 Y fun _ => (ℓ : ℝ≥0)⁻¹,
      ∃ g : ι → κ → P → Cl, (∀ i, g i ∈ M (σ * ω ^ n)) ∧ (1 - u) • f = ∑ i, p i • g i := by
  classical
  obtain ⟨A, N⟩ := d.exists_isModel
  have k : ∀ g ∈ Finset.univ.image p, IsFn 𝕜 g := by simpa
  have e : EqOn (maxNorm (Finset.univ.image p)) ω Y := fun z m => (Finset.sup_image ..).trans (e z m)
  filter_upwards [N.induction_pi .rfl h k e C (fun σ n f => f ∈ M (σ * ω ^ n)) (fun _ _ => b _)
    (Z := fun N σ n f => n ≤ N ∧ f ∈ M (σ * ω ^ n)) fun _ n _ x => (eventually_ge_atTop n).mono fun _ l => ⟨l, x⟩] with n I σ o f h
  let L : AddSubmonoid (κ → P → Cl) :=
    { carrier := {f | ∃ g : ι → κ → P → Cl, (∀ i, g i ∈ M (σ * ω ^ n)) ∧ f = ∑ i, p i • g i}, zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨f, a, c⟩ ⟨g, b, d⟩ => ⟨f + g, fun i => add_mem (a i) (b i), by simp [c, d, Finset.sum_add_distrib]⟩ }
  refine (I σ o _ f h L ?_ _ (inv_pos.2 ell_pos)).imp fun _ => And.right
  rintro σ j g ⟨l, G⟩ ρ r rfl y a i c C q Q
  obtain ⟨n, rfl⟩ := exists_add_of_le l
  obtain rfl : r = n + 1 := by omega
  rw [Submodule.pow_succ, Finset.coe_image, Finset.coe_univ, image_univ] at Q
  refine Submodule.mul_induction_on Q (fun q Q x X => ?_) fun x y a b => by simpa only [mul_add, add_smul] using add_mem a b
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 X
  have Q : q ∈ _ := pow_le_Sec ((span_le_Sec k).trans (Sec_congr e).le) n (by simpa using Q)
  refine ⟨fun i => x i • (a * (c * q)) • g, fun _ => Submodule.smul_mem _ _ ?_, ?_⟩
  · convert m _ _ _ (Integral.mul_mem_Sec (N.le i) (mul_mem_Sec C Q)) g G using 2; ring
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext S z; simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Subring.smul_def]; ring

end Domain
end SteinbergRankThree.Half
