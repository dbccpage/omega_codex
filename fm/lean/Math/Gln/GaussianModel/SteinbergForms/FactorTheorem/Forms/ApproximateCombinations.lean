import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.Runge
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Factors

namespace SteinbergForms.Factor.Forms

open SteinbergRankThree.Half SteinbergRankThree.Lam Filter Finset
open scoped NNReal

noncomputable section

variable [SteinbergRankThree.Datum] {X P : Type} {𝕜 : Coef}

def Comb (C : Set (P → Cl)) (Λ : Set (X → P → Cl)) (M : Set X) (Y : Set P) (δ : ℝ≥0) (E : X → P → Cl) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (A : α → P → Cl) (G : α → X → P → Cl), (∀ a, A a ∈ C ∧ G a ∈ Λ) ∧
    ∀ x ∈ M, ∀ z ∈ Y, ‖E x z - ∑ a, A a z * G a x z‖₊ ≤ δ

namespace Comb

variable {C C' C'' : Set (P → Cl)} {Λ Λ' : Set (X → P → Cl)} {M M' : Set X} {Y : Set P} {δ δ' : ℝ≥0} {E E' : X → P → Cl}

theorem mono (h : Comb C Λ M Y δ E) (a : C ⊆ C') (b : Λ ⊆ Λ') (c : M' ⊆ M) (d : δ ≤ δ') : Comb C' Λ' M' Y δ' E :=
  let ⟨α, i, A, G, m, l⟩ := h
  ⟨α, i, A, G, fun k => ⟨a (m k).1, b (m k).2⟩, fun x m z r => (l x (c m) z r).trans d⟩

theorem congr (h : Comb C Λ M Y δ E) (e : ∀ x ∈ M, ∀ z, E' x z = E x z) : Comb C Λ M Y δ E' :=
  let ⟨α, i, A, G, m, l⟩ := h
  ⟨α, i, A, G, m, fun x m z r => e x m z ▸ l x m z r⟩

theorem small (h : ∀ x ∈ M, ∀ z ∈ Y, ‖E x z‖₊ ≤ δ) : Comb C Λ M Y δ E := ⟨Empty, inferInstance, 0, 0, by simp, by simpa⟩

theorem single {A} (a : A ∈ C) (b : E ∈ Λ) : Comb C Λ M Y δ fun x z => A z * E x z :=
  ⟨Unit, inferInstance, fun _ => A, fun _ => E, fun _ => ⟨a, b⟩, by simp⟩

theorem sum {α : Type} [Fintype α] {E : α → X → P → Cl} (h : ∀ a, Comb C Λ M Y δ (E a)) : Comb C Λ M Y δ fun x z => ∑ a, E a x z := by
  choose β _ A G m l using h
  refine ⟨Σ a, β a, inferInstance, fun a => A _ a.2, fun a => G _ a.2, fun _ => m .., fun x m z r => ?_⟩
  rw [Fintype.sum_sigma, ← sum_sub_distrib]; exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun a _ => l a x m z r

theorem add (h : Comb C Λ M Y δ E) (k : Comb C Λ M Y δ E') : Comb C Λ M Y δ fun x z => E x z + E' x z :=
  (sum (E := ![E, E']) (Fin.forall_fin_two.2 ⟨h, k⟩)).congr (by simp)

theorem trans (h : Comb C Λ M Y δ E) (k : ∀ G ∈ Λ, Comb C' Λ' M Y δ' G) (c : ∀ A ∈ C, (∀ B ∈ C', A * B ∈ C'') ∧ ∀ z ∈ Y, ‖A z‖₊ * δ' ≤ δ) :
    Comb C'' Λ' M Y δ E := by
  obtain ⟨α, _, A, G, m, l⟩ := h
  refine ((small l).add (sum (E := fun a x z => A a z * G a x z) fun a => ?_)).congr (by simp)
  obtain ⟨β, i, B, G, n, l⟩ := k _ (m a).2
  refine ⟨β, i, (A a * B ·), G, fun b => ⟨(c _ (m a).1).1 _ (n b).1, (n b).2⟩, fun x o z r => le_trans ?_ ((c _ (m a).1).2 z r)⟩
  simp only [Pi.mul_apply, mul_assoc]; grw [← mul_sum, ← mul_sub, nnnorm_mul, l x o z r]

end Comb

variable {ι : Type} [Fintype ι]

def tens (E : ι → X → P → Cl) (x : ι → X) (z : ι → P) : Cl := ∏ s, E s (x s) (z s)

theorem Comb.pi {C : ι → Set (P → Cl)} {Λ : ι → Set (X → P → Cl)} {M : ι → Set X} {Y : ι → Set P} {δ L : ℝ≥0} {E : ι → X → P → Cl} (o : δ ≤ 1)
    (p : 1 ≤ L) (h : ∀ s, Comb (C s) (Λ s) (M s) (Y s) δ (E s)) (b : ∀ s, ∀ x ∈ M s, ∀ z ∈ Y s, ‖E s x z‖₊ ≤ L) :
    Comb (outer '' .pi .univ C) (tens '' .pi .univ Λ) (.pi .univ M) (.pi .univ Y) ((ℓ * L) ^ Fintype.card ι * δ) (tens E) := by
  classical
  choose α _ A G m l using h
  refine ⟨∀ s, α s, inferInstance, fun a => outer fun s => A s (a s), fun a => tens fun s => G s (a s),
    fun a => ⟨⟨_, fun s _ => (m ..).1, rfl⟩, _, fun s _ => (m ..).2, rfl⟩, fun x i z r => ?_⟩
  obtain ⟨c, -, n, u, v⟩ := exists_norm_near (mul_pos ell_pos (one_pos.trans_le p))
  replace v : L ≤ ‖c‖₊ := le_of_mul_le_mul_left (v.trans_eq (mul_comm ..)) ell_pos
  simp only [outer, tens, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun s a => A s a (z s) * G s a (x s) (z s)]
  grw [← u, ← div_le_iff₀' (pow_pos (nnnorm_pos.2 n) _), ← nnnorm_pow, ← nnnorm_div, sub_div, ← card_univ, ← prod_const, ← prod_div_distrib, ← prod_div_distrib]
  refine nnnorm_prod_sub_le o fun s _ => ?_
  rw [← sub_div, nnnorm_div, nnnorm_div]
  exact ⟨div_le_one_of_le₀ ((b s _ (i s trivial) _ (r s trivial)).trans v) zero_le,
    (div_le_self zero_le (p.trans v)).trans (l s _ (i s trivial) _ (r s trivial))⟩

variable [Leaf P]

variable (𝕜) in
theorem exists_le_of_outer (R) {ω : ι → P → ℝ≥0} (nef : ∀ s, NefOn 𝕜 (region P R) (ω s)) : ∃ (C : ℝ≥0) (c : ℕ), ∀ φ : ((ι → P) → Cl) →ₗ[Cl] Cl,
    (∃ B, ∀ f ∈ Sec 𝕜 (region _ R) 1, ‖φ f‖₊ ≤ B) → ∀ (k : ι → ℕ) (δ),
      (∀ n ≤ k, (∀ s, k s ≤ n s + c) → ∀ x : ι → P → Cl, (∀ s, x s ∈ Sec 𝕜 (region P R) (ω s ^ n s)) → ‖φ (outer x)‖₊ ≤ δ) →
        ∀ f ∈ Sec 𝕜 (region (ι → P) R) fun z => ∏ s, ω s (z s) ^ k s, ‖φ f‖₊ ≤ C * δ := by
  classical
  obtain ⟨T, sub, mon⟩ := exists_le_of_monomials (ι → P) R
  obtain ⟨C, mon⟩ := mon 𝕜
  obtain ⟨A, M⟩ := (domain_region (P := ι → P) 𝕜 R).exists_isModel
  choose g fn eq using nef
  let G (s) := (g s).image fun f (z : ι → P) => f (z s)
  obtain ⟨t, gen⟩ := M.noetherian_one (s := G) (fun s => forall_mem_image.2 fun f m => (fn s f m).comp (isFn_apply s))
    (α := Σ k : ι → ℕ, Sec 𝕜 (region (ι → P) R) fun z => ∏ s, ω s (z s) ^ k s) (κ := Unit) (·.1) (fun a _ => a.2.1) fun a _ =>
      Sec_mono le_rfl (fun z r => by simp [← eq _ (mem_region_pi.1 r _), maxNorm, G, Function.comp_def]) a.2.2
  obtain ⟨d, u, a, den⟩ := exists_denom M (t.image (·.2.1)) (forall_mem_image.2 fun f _ => f.2.2.1)
  refine ⟨ℓ ^ d * C, t.sup (univ.sup ·.1), fun φ ⟨B, bd⟩ k δ h f m => ?_⟩
  refine ge_of_tendsto (((continuous_const_mul _).tendsto δ).mono_left (nhdsWithin_le_nhds (s := .Ioi δ))) (eventually_nhdsWithin_of_forall fun δ' l => ?_)
  have cont {p} (h : IsFn 𝕜 p) : ∃ B, ∀ f ∈ Sec 𝕜 (region (ι → P) R) 1, ‖φ (p * f)‖₊ ≤ B :=
    let ⟨n, l⟩ := h.exists_bound
    ⟨_, fun f m => linear_le φ (pow_pos ell_pos _) bd (mul_mem_Sec (ρ := fun _ => _) ⟨h, l R⟩ m)⟩
  let I : Submodule 𝕜.int _ := ⨅ f : Sec 𝕜 (region (ι → P) R) 1, smallFunctionalSubmodule 𝕜 (φ ∘ₗ .mulRight Cl f.1) (C * δ')
  have mem {p} : p ∈ I ↔ ∀ f ∈ Sec 𝕜 (region (ι → P) R) 1, ‖φ (p * f)‖₊ ≤ C * δ' := (Submodule.mem_iInf _).trans Subtype.forall
  have mul {a p} (x : a ∈ A) (y : p ∈ I) : a * p ∈ I := mem.2 fun f m => by
    rw [mul_comm a, mul_assoc]; exact mem.1 y _ (Integral.mul_mem_Sec (M.le x) m)
  have ideal (n) (x : n ≤ k) (y : ∀ s, k s ≤ n s + t.sup (univ.sup ·.1)) : Rees.ideal A G n ≤ I := by
    refine Submodule.mul_le.2 fun a i p j => mul i ?_
    have this (s : ι) : Submodule.span 𝕜.int (G s : Set ((ι → P) → Cl)) ^ n s ≤ .span _ ((fun (f : P → Cl) (z : ι → P) => f (z s)) '' Sec 𝕜 (region P R) (ω s ^ n s)) := by
      rw [Submodule.span_pow]; refine Submodule.span_mono ?_
      induction n s with
      | zero => rintro _ rfl; exact ⟨1, ⟨isFn_one, by simp⟩, rfl⟩
      | succ n ih =>
        rintro _ ⟨p, i', q, j', rfl⟩
        obtain ⟨⟨p, i, rfl⟩, q, j, rfl⟩ := And.intro (ih i') (mem_image.1 j')
        exact ⟨p * q, pow_succ (ω s) n ▸ mul_mem_Sec i ⟨fn s q j, fun z r => eq s r ▸ le_sup (f := fun g : P → Cl => ‖g z‖₊) j⟩, rfl⟩
    refine Submodule.span_le.2 (fun p i => ?_) (((prod_le_prod fun s _ => this s).trans_eq (Submodule.prod_span ..)) j)
    obtain ⟨v, i', rfl⟩ := (Set.mem_fintype_prod ..).1 i
    choose v o e using i'
    obtain rfl := funext e
    rw [prod_fn]
    refine mem.2 fun f m => mul_one C ▸ mon (φ ∘ₗ .mulLeft Cl (outer v)) (cont (isFn_outer (o · |>.1))) δ' (pos_of_gt l) (fun e => ?_) 1 one_pos f m
    obtain ⟨w, b, e⟩ : ∃ w : ι → P → Cl, (∀ s, w s ∈ Integral 𝕜 (region P R)) ∧ monomial T R e = outer w := by
      choose s w b k using fun g : T => mem_generators_pi.1 (sub g.2)
      refine ⟨fun a => ∏ g with s g = a, ((ℓ : Cl) ^ R • w g) ^ e g, fun a => prod_mem fun g _ => pow_mem (S := Integral ..) (smul_mem_sec (ρ := fun _ => ℓ ^ R)
        (pow_mem (natCast_mem ..) _) ⟨isFn_of_mem (b g), fun z r => mem_region.1 r _ (b g)⟩ fun _ _ => by simp [ell_pos.ne']) _, funext fun z => ?_⟩
      rw [monomial, ← prod_coe_sort, ← prod_fiberwise _ s]
      refine prod_congr rfl fun a _ => ?_
      simp only [Finset.prod_apply]; exact prod_congr rfl fun g m => by simp [congrFun (k g) z, (mem_filter.1 m).2]
    refine le_trans (le_of_eq ?_) ((h n x y (w * v) fun s => Integral.mul_mem_Sec (b s) (o s)).trans l.le)
    exact congrArg (‖φ ·‖₊) (funext fun z => by simp [e, outer, prod_mul_distrib, mul_comm])
  obtain ⟨v, b, e⟩ : ∃ v ∈ A, (1 - ℓ * v) * (ℓ ^ d * f) ∈ I := by
    obtain ⟨w, b, r, s, x, e, o⟩ := gen ⟨k, f, m⟩
    refine ⟨u + w - ℓ * u * w, sub_mem (add_mem a b) (mul_mem (mul_mem (natCast_mem ..) a) b), ?_⟩
    have : (1 - ℓ * u) * ℓ ^ d * ((1 - ℓ * w) * f) ∈ I := by
      rw [e (), mul_sum]
      refine sum_mem fun g i => ?_
      obtain ⟨n, e : k = _, o⟩ := o g i
      rw [mul_left_comm, mul_comm]
      exact mul (den _ (mem_image_of_mem _ (s i))) (ideal n (e ▸ le_self_add) (fun a => e ▸ Nat.add_le_add_left (le_sup_of_le (s i) (le_sup (mem_univ a))) _) o)
    convert this using 1; ring
  obtain ⟨B, bd⟩ := cont (p := ℓ ^ d * f) (((isFn_natCast ℓ).pow d).mul m.1)
  have (n : ℕ) : ∀ g ∈ Sec 𝕜 (region (ι → P) R) 1, ‖φ (ℓ ^ d * f * g)‖₊ ≤ C * δ' ⊔ (ℓ : ℝ≥0)⁻¹ ^ n * B := by
    induction n with
    | zero => exact fun g m => le_sup_of_le_right (by simpa using bd g m)
    | succ n ih =>
      intro g m
      rw [show ℓ ^ d * f * g = (1 - ℓ * v) * (ℓ ^ d * f) * g + (ℓ : Cl) • (ℓ ^ d * f * (v * g)) by ext; simp; ring, map_add, map_smul]
      refine nnnorm_add_le_of_le (le_sup_of_le_left (mem.1 e g m)) ?_
      grw [nnnorm_smul, ih _ (Integral.mul_mem_Sec (M.le b) m), nnnorm_ell, mul_max, pow_succ', mul_assoc _ _ B, mul_le_of_le_one_left' (a := C * δ') inv_ell_le]
  have := ge_of_tendsto' (tendsto_const_nhds.max ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (inv_lt_one_of_one_lt₀ one_lt_ell)).mul_const B))
    fun n => this n 1 ⟨isFn_one, by simp⟩
  rw [mul_one, show ℓ ^ d * f = (ℓ : Cl) ^ d • f from rfl] at this
  simpa [inv_mul_le_iff₀ (pow_pos ell_pos d), mul_assoc] using this

end

end SteinbergForms.Factor.Forms
