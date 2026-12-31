import Gln.Motives.WeilConjectures.Dwork.TraceFormula

open Filter Finset MvPolynomial Classical

noncomputable section
namespace Weil
variable {K σ ι : Type} [NontriviallyNormedField K] [Fintype σ] [Fintype ι] {ϖ : Kˣ}
  {g : MvPolynomial σ K} {W : Box σ} {b f : Series K σ} {x : Multiplicative ℤ × Kˣ}

theorem nabla_eq_zero {y : Form K σ} (cycle : differential W ϖ g y = 0) (v a)
    (mem : level {v} a ∈ W) : nabla ϖ g v (y ∅) a = 0 := by
  simpa [cut_apply, koszul_apply, mem] using congr($cycle {v} a)

section
variable [CharZero K] {ν : Growth (ϖ : K ≃ₗ[K] K)}

theorem mult_dwork_eq_zero {φ : dwork ν W g ⟶ dwork ν W g} (known : mult φ ≠ ⊤)
    (hv : ∃ v, (W v).1 = 1) (hx : deg(x) ∉ Icc 1 (Fintype.card σ + 1 : ℤ)) : mult φ x = 0 := by
  rw [mult_eq_zero_iff known rfl (subsingleton_forms (by grind))]
  rintro ⟨y, hy⟩ cycle -
  refine Subtype.ext <| funext fun I ↦ eq_zero_of_nabla ϖ g fun a term ↦ hv.imp fun v _ ↦ ?_
  obtain ⟨rfl, mem⟩ : I = ∅ ∧ level I a ∈ W := by grind [mem_forms, card_le_univ I]
  exact ⟨by grind [level],
    nabla_eq_zero (by simpa [Subtype.ext_iff] using cycle) v a (by grind [level])⟩

theorem finite_homology {n : ℕ} (hn : g.totalDegree < n) {c : Kˣ} :
    Module.Finite K ((dwork ν 𝔸.box (g + C c.1 * ∑ v, X v ^ n)).homology 0) := by
  let box : Form K σ →ₗ[K] Set.Icc (-n : σ → ℤ) 0 → K := .funLeft K K (↑) ∘ₗ .proj ∅
  grw [← Module.rank_lt_aleph0_iff, rank_homology_subcomplex, quotientRank, rank_quotient_le]
  refine (Module.rank_lt_aleph0 ..).trans_le' <| LinearMap.rank_le_of_injective _ <|
    box.injective_domRestrict_iff.2 <| Submodule.disjoint_def.2 fun y ⟨hy, cycle⟩ box_zero ↦ ?_
  ext I a
  induction a using Nat.strongRecMeasure fun a : σ → ℤ ↦ (1 - ∑ v, a v).toNat with | _ a ih
  by_contra (ne : y I a ≠ 0)
  obtain ⟨mem, rfl⟩ : level I a ∈ 𝔸.box ∧ I = ∅ := by grind [mem_forms.1 hy I]
  have pole (w : σ) : a w ≤ 0 := by grind [level, mem w]
  obtain ⟨v, hv⟩ : ∃ v, a v < -n := by
    by_contra! le
    exact ne (congrFun box_zero ⟨a, le, pole⟩)
  have lower (e : σ → ℤ) (lt : ∑ w, a w < ∑ w, e w) : y ∅ e = 0 :=
    ih e (by grind [Fintype.sum_nonpos pole])
  have degree : ∀ m ∈ g.support, m.degree < n := fun _ hm ↦ (le_totalDegree hm).trans_lt hn
  let a' := a + Nat.cast ∘ Finsupp.single v n
  have rest : nabla ϖ g v (y ∅) a' = 0 := by
    simp +contextual [nabla_apply, lower, degree, a', sum_add_distrib, lt_sub_iff_add_lt, hn.pos,
      ← Nat.cast_sum, ← Finsupp.degree_eq_sum]
  have closed := nabla_eq_zero cycle v a' fun w ↦ by grind [level, Pi.add_apply, mem w]
  simpa [nabla, mul_add, mul_sum, C_mul_X_pow_eq_monomial, X_mul_pderiv_monomial, -pderiv_monomial,
    a', Finsupp.single_apply, hn.ne_zero, ne] using rest.trans closed.symm

end

variable (ι b) in
def cross : Series K (ι × σ) := fun a ↦ ∏ k, b (a.curry k)

theorem cross_mem (hb : b ∈ robba K size) : cross ι b ∈ robba K size := by
  refine radii.eventually_of_mem hb fun r hr ↦ ?_
  refine (Asymptotics.IsBigO.finsetProd fun _ _ ↦ hr.comp_tendsto tendsto_top).congr_right ?_
  simp [size, ← Real.exp_sum, Fintype.sum_prod_type, mul_sum]

theorem nabla_cross (v a) : nabla ϖ (∑ j, g.rename (j, ·)) v (cross ι b) a =
    nabla ϖ g v.2 b (a.curry v.1) * ∏ j ∈ {v.1}ᶜ, b (a.curry j) := by
  have exponent (m : σ →₀ ℕ) (j : ι) (v) :
      m.mapDomain (j, ·) v = if v.1 = j then m v.2 else 0 := by
    grind [m.mapDomain_apply_of_injective (Prod.mk_right_injective j), m.mapDomain_of_notMem_range]
  rw [g.as_sum]
  simp only [nabla, map_sum, rename_monomial, mul_sum, X_mul_pderiv_monomial, map_nsmul]
  unfold cross Function.curry
  simp +contextual [exponent, Fintype.prod_eq_mul_prod_compl v.1, sub_mul, sum_mul, mul_assoc,
    Pi.sub_def, prod_congr rfl]

protected theorem IsExp.cross (hf : IsExp ϖ g f) :
    IsExp ϖ (∑ k : ι, g.rename (k, ·)) (cross ι f) where
  mem := cross_mem hf.mem
  nonneg _ ne v := hf.nonneg _ (prod_ne_zero_iff.1 ne v.1 (mem_univ _)) v.2
  one := prod_eq_one fun _ _ ↦ hf.one
  horizontal := by simp [funext_iff, nabla_cross, hf.horizontal]

theorem IsExp.kernel_cross [CompleteSpace K] (hf : IsExp ϖ g f) (hb : b ∈ robba K size) (n : ℕ)
    [NeZero n] : kernel 1 n (cross ι f) (cross ι b) = cross ι (kernel 1 n f b) := by
  ext a
  have powers : Tendsto (fun s : Finset (σ → ℤ) ↦ Fintype.piFinset fun _ : ι ↦ s) atTop atTop :=
    tendsto_atTop_finset_of_monotone (by grind [Monotone]) fun c ↦ ⟨univ.image c, by simp⟩
  have product : HasSum (fun c : ι → σ → ℤ ↦ ∏ k, b (c k) * f (1 • a.curry k - n • c k))
      (kernel 1 n (cross ι f) (cross ι b) a) :=
    ((Equiv.curry ..).symm.hasSum_iff.2 (hf.cross.hasSum (cross_mem hb) a)).congr_fun
      fun _ ↦ prod_mul_distrib
  exact tendsto_nhds_unique (product.comp powers) <|
    (tendsto_finsetProd _ fun k _ ↦ hf.hasSum hb _).congr fun s ↦ prod_univ_sum ..

namespace Lifting.Lifts
variable {F : Type*} [Field F] [L : Lifting K F] {G : MvPolynomial σ F} (h : L.Lifts g G)
include h

theorem finite_eigenvalues :
    ∃ M, ∀ x, deg(x) = 0 → L.eigenvalues 𝔸.box G 𝔸 x = Mult.of M x := by
  obtain ⟨n, hn⟩ := exists_gt g.totalDegree
  have h' : L.Lifts (g + C L.π.1 * ∑ v, X v ^ n) G :=
    h.imp' (· + C ⟨_, L.norm_π_lt_one.le⟩ * ∑ v, X v ^ n) <| by
      simp +contextual [residue_eq_zero_iff_norm_lt_one.2, L.norm_π_lt_one]
  obtain ⟨M, -, hM⟩ := exists_card_eq (mult_ne_top (h'.riesz 𝔸 · |>.1))
    h'.ψ_φ (finite_homology hn)
  exact ⟨M, by simp +contextual [↓hM, h'.eigenvalues_eq]⟩

variable (low : deg(x) = 0)
include low

theorem eigenvalues_ne_zero_iff {Θ} (hΘ : IsExp L.π (g - g.expand (Nat.card F)) Θ) :
    L.eigenvalues 𝔸.box G 𝔸 x ≠ 0 ↔ ∃ b ∈ robba K size, (∃ a, b a ≠ 0) ∧
      (∀ a, x.2 * b a = if level ∅ a ∈ 𝔸.box then kernel 1 (Nat.card F) Θ b a else 0) ∧
      ∀ v a, level {v} a ∈ 𝔸.box → nabla L.π g v b a = 0 := by
  rw [h.eigenvalues_eq, Ne, mult_eq_zero_iff (mult_ne_top (h.riesz 𝔸 · |>.1)) low
    (subsingleton_forms (by simp))]
  simp +contextual [forms_ext, card_eq_one, φ, cut_apply, koszul_apply, hΘ.exponential_eq]
  constructor
  ·
    rintro ⟨y, cycle⟩
    exact ⟨y ∅, by grind [mem_forms]⟩
  ·
    rintro ⟨b, hb⟩
    have principal : b ∈ step (robba K) 𝔸.box ∅ := by grind [mem_step, x.2.ne_zero]
    use Pi.single ∅ b
    simpa [single_mem_forms principal] using by grind [mem_step]

variable (ι) in
theorem eigenvalues_sum_ne_zero (hx : L.eigenvalues 𝔸.box G 𝔸 x ≠ 0) :
    L.eigenvalues 𝔸.box (∑ k : ι, G.rename (k, ·)) 𝔸 (x ^ Fintype.card ι) ≠ 0 := by
  have h' : L.Lifts (∑ k : ι, g.rename (k, ·)) (∑ k : ι, G.rename (k, ·)) :=
    h.imp' (fun g₀ ↦ ∑ k, g₀.rename (k, ·)) (by simp +contextual [map_rename])
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, IsExp L.π (g - g.expand (Nat.card F)) Θ :=
    ⟨_, by simpa using h.isExp 0 1 h⟩
  rw [h'.eigenvalues_ne_zero_iff (by simp [low]) (by simpa [rename_expand] using hΘ.cross)]
  obtain ⟨b, mem, ⟨a, ne⟩, eigen, closed⟩ := (h.eigenvalues_ne_zero_iff low hΘ).1 hx
  refine ⟨_, cross_mem mem, ⟨a ∘ Prod.snd, ?_⟩, fun c ↦ ?_, fun v c hc ↦ ?_⟩
  ·
    exact prod_ne_zero_iff.2 fun _ _ ↦ ne
  ·
    simpa [hΘ.kernel_cross mem, cross, prod_mul_distrib, Box.mem_def, prod_ite_zero]
      using! Fintype.prod_congr _ _ fun k ↦ eigen (c.curry k)
  ·
    have factor : nabla L.π g v.2 b (c.curry v.1) = 0 :=
      closed _ _ fun w ↦ by grind [level, hc (v.1, w)]
    simp [nabla_cross, factor]

end Weil.Lifting.Lifts
