import Gln.GaussianModel.SteinbergForms.Minors.Nets.IntersectionNumbers
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Approximations
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Relations.SpecialFibreEquations

noncomputable section
namespace SteinbergForms.Minors.Nets
open Maass SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Picard SteinbergRankThree.Picard.Relations SteinbergForms.Lam Set Filter MvPolynomial Topology
open SteinbergRankThree.Bundles (fine)
open scoped NNReal

theorem finite_of_ultrafilters {α β : Type*} {C : Set α} (Z : β → Set α) (h : ∀ u : Ultrafilter α, C ∈ u → ∃ i, Z i ∈ u) :
    ∃ s : Finset β, ∀ g ∈ C, ∃ i ∈ s, g ∈ Z i :=
  ((ultrafilter_isClosed_basic C).isCompact.elim_finite_subcover _ (fun i => ultrafilter_isOpen_basic (Z i))
    fun u m => Set.mem_iUnion.2 (h u m)).imp fun s k g m => by simpa using @k (pure g) m

variable [Datum] {σ : Scale} {ι : Type} [Fintype ι] {A B : Set ((ι → LeafGroup) × (ι → Hs₂))} {v : ι → Fin 2 → Fin (m + 1)} {z : ι → Hs₂}

variable (σ A) in
inductive Primitive : Poly ι → Prop
  | add (μ ν : Lines ι) : Primitive (X (μ + ν) - X μ - X ν)
  | cover {n : ℕ} (ν μ : Fin n → Lines ι) (U : Fin n → Set _) : (∀ i, (ν i).1.Unit σ (μ i).1 (U i)) → A ⊆ ⋃ i, U i → Primitive (∏ i, (X (μ i) - X (ν i)))

variable (σ A) in
def ideal : Ideal (Poly ι) := .span {x | Primitive σ A x}

theorem ideal_le (s : ∀ x ∈ A, ∃ γ : ι → Γ, γ • x ∈ B) : ideal σ B ≤ ideal σ A := Ideal.span_mono fun
  | _, .add μ ν => .add μ ν
  | _, .cover ν μ _ u c => .cover ν μ _ (fun i => (u i).orbit) fun x m => let ⟨γ, m⟩ := s x m; mem_iUnion.2 ((mem_iUnion.1 (c m)).imp fun _ m => ⟨γ, m⟩)

variable (σ A) in
theorem exists_obeys : ∃ φ, Obeys σ (admissible ι) A φ ∧ ∀ μ : Lines ι, φ μ = Ideal.Quotient.mk (ideal σ A) (X μ) := by
  obtain ⟨φ, e⟩ : ∃ φ : PiLine ι → _, ∀ μ : Lines ι, φ μ = Ideal.Quotient.mk (ideal σ A) (X μ) := 
    ⟨Function.extend Subtype.val _ 0, Subtype.val_injective.extend_apply _ _⟩
  have z {x} (h : Primitive σ A x) : Ideal.Quotient.mk (ideal σ A) x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span h)
  exact ⟨φ, ⟨fun a b => by simpa [← e, sub_sub, sub_eq_zero] using z (.add ⟨_, a⟩ ⟨_, b⟩),
    fun a b u c => by simpa [← e] using z (.cover (fun i => ⟨_, a i⟩) (fun i => ⟨_, b i⟩) _ u c)⟩, e⟩

theorem nef_spread {y : Hs m} (h : y ∈ region _ 0) : Nef ⊥ (spread y) := fun R => by
  obtain ⟨S, fin, k⟩ := SteinbergForms.Lam.exists_finite_rows (m := m) R
  choose! r mem e using k
  replace fin : (r '' {a | ‖a‖ = 1}).Finite := fin.subset (image_subset_iff.2 mem)
  refine (NefOn.finsetSup (s := fin.toFinset ×ˢ .univ) (ρ := fun c (z : Hs m) => ‖z.vec c.2 * (z.form c.1)⁻¹‖₊) fun _ _ => IsFn.nefOn (by is_fn)).congr
    fun z p => eq_of_forall_ge_iff fun K => ?_
  have q (a : Fin (m + 1) → ℚ_[ℓ]) (u : ‖a‖ = 1) (i) : ‖z.vec i * (z.form (r a))⁻¹‖₊ ≤ K ↔ ‖z.vec i‖₊ ≤ K * ‖z.form a‖₊ := by
    rw [nnnorm_mul, nnnorm_inv, ← e a u z p, mul_inv_le_iff₀ (by simpa using norm_ne_zero_iff.1 (u ▸ one_ne_zero))]
  simp only [Finset.sup_apply, Finset.sup_le_iff, SteinbergForms.Lam.spread_le_iff, SteinbergForms.Lam.mem_region_zero.1 h]
  refine ⟨fun l a b => ?_, fun l (_, i) s => ?_⟩
  · obtain rfl | o := eq_or_ne a 0
    · simp
    obtain ⟨c, -, u⟩ := exists_norm_smul o
    have one : ‖c‖₊ * ‖a‖₊ = 1 := nnnorm_smul c a ▸ NNReal.eq u
    grw [z.nnnorm_form_le fun i => mul_le_mul' (nnnorm_le_pi_nnnorm b i) ((q _ u i).1 (l (_, i) (by simpa using ⟨_, u, rfl⟩))), map_smul, nnnorm_smul]
    exact le_of_eq (by linear_combination K * ‖z.form a‖₊ * ‖b‖₊ * one)
  · obtain ⟨a, u : _ = _, rfl⟩ := fin.mem_toFinset.1 (Finset.mem_product.1 s).1
    exact (q a u i).2 (by simpa [show ‖a‖₊ = 1 from NNReal.eq u, Pi.nnnorm_single] using l a (Pi.single i 1))

theorem nef_corner (k : Fin (m + 1)) : Nef ⊥ (spread (.corner k)) := by
  obtain ⟨γ, h⟩ := Hs.isVertex_corner k
  simpa using (nef_spread h).comp (Hs.isFn_smul isFn_id γ)

def bump (v : ι → Fin 2 → Fin (m + 1)) (z : ι → Hs₂) : ℝ≥0 :=
  (ℓ : ℝ≥0) ^ (-(2 * m + 1 : ℕ) : ℤ) * Finset.univ.sup fun c : ι × Fin 2 => spread (.corner (v c.1 c.2)) (z c.1 c.2) ^ (2 * (m + 1))

theorem nef_bump (v : ι → Fin 2 → Fin (m + 1)) : Nef ⊥ (bump v) := by
  convert (Nef.ell (-(2 * m + 1 : ℕ))).mul (.finsetSup (s := .univ) fun (c : ι × Fin 2) _ =>
    ((nef_corner (v c.1 c.2)).comp ((isFn_apply c.2).comp (isFn_apply (A := fun _ => Hs₂) c.1))).pow (2 * (m + 1)))
  exact funext fun _ => by simp only [bump, Pi.mul_apply, Finset.sup_apply, Pi.pow_apply]

theorem bump_le_iff {c} : bump v z ≤ c ↔ ∀ a i, spread (.corner (v a i)) (z a i) ^ (2 * (m + 1)) ≤ ℓ ^ (2 * m + 1) * c := by
  rw [bump, zpow_neg, inv_mul_le_iff₀ (zpow_pos ell_pos _), zpow_natCast]; simp only [Finset.sup_le_iff, Finset.mem_univ, true_imp_iff, Prod.forall]

theorem mem_star (h : bump v z ≤ 1) (a i) : z a i ∈ Hs.star (v a i) :=
  lt_of_pow_lt_pow_left₀ _ zero_le ((bump_le_iff.1 h a i).trans_lt (by rw [mul_one]; exact pow_lt_pow_right₀ one_lt_ell (by omega)))

theorem bump_subset (v : ι → Fin 2 → Fin (m + 1)) : {z | bump v z ≤ 1} ⊆ region _ 2 :=
  fun _ h => mem_region_pi.2 fun a => mem_region_pi.2 fun i => Hs.star_subset _ (mem_star h a i)

variable (ι) in
theorem exists_bump_le : ∃ C : Set (ι → LeafGroup), IsCompact C ∧ ∀ (g) (z : ι → Hs₂), ∃ γ : ι → Γ, γ • g ∈ C ∧ ∃ v, ℓ * bump v (γ • z) ≤ 1 := by
  obtain ⟨C, c, h⟩ := Γ.exists_compact_G (set_pi_mem_nhds (x := (1 : LocalSL)) finite_univ fun _ _ =>
    (Hs.isOpen_fixer (m := m) (R := 1) le_rfl).mem_nhds (one_mem _))
  refine ⟨_, isCompact_univ_pi fun _ => c.image G.continuous_toGc, fun g z => ?_⟩
  choose s v l using fun a i => (z a i).exists_spread_pow_le
  choose u e using fun a => G.toGc_surjective (g a)
  choose γ p q using fun a => h (u a) (s a)⁻¹
  refine ⟨γ, fun a _ => ⟨_, p a, by rw [map_mul, e]; rfl⟩, v, (le_div_iff₀' ell_pos).1 (bump_le_iff.2 fun a i => ?_)⟩
  rw [← Hs.spread_congr (Hs.mem_stab.1 (Hs.normStabiliser_le_stab (v a i) (q a i trivial))), show (γ • z) a i = Γ.toSL (γ a) i • z a i by rw [Hs.sl_smul, Γ.toGL_toSL]; rfl,
    Pi.mul_apply, mul_smul, SteinbergForms.Lam.spread_sl_smul, ← SteinbergForms.Lam.spread_sl_smul (s a i), Pi.inv_apply, smul_inv_smul, pow_mul']
  grw [l]; have := ell_pos; exact le_of_eq (by field_simp; ring)

theorem ideal_mono {Z W : Set (ι → LeafGroup)} (l : W ⊆ Z) {Y : Set (ι → Hs₂)} : ideal σ (Z ×ˢ Y) ≤ ideal σ (W ×ˢ Y) :=
  ideal_le fun x p => ⟨1, by rw [one_smul]; exact ⟨l p.1, p.2⟩⟩

variable (σ) in
theorem exists_mem_ideal {o : Germ ι} {x} (h : x ∈ o.ideal) : ∃ Z ∈ o.𝒰, MeasurableSet Z ∧ x ∈ ideal σ (Z ×ˢ {z | bump o.v z ≤ 1}) := by
  induction h using Submodule.span_induction with
  | zero => exact ⟨_, univ_mem, .univ, zero_mem _⟩
  | add _ _ _ _ a b =>
    obtain ⟨_, u, p, a⟩ := a; obtain ⟨_, v, q, b⟩ := b
    exact ⟨_, inter_mem u v, p.inter q, add_mem (ideal_mono inter_subset_left a) (ideal_mono inter_subset_right b)⟩
  | smul c _ _ a => exact a.imp fun _ h => ⟨h.1, h.2.1, Ideal.mul_mem_left _ c h.2.2⟩
  | mem _ r =>
    obtain ⟨μ, ν⟩ | ⟨μ, ν, f, fn, kind, h⟩ := r; · exact ⟨_, univ_mem, .univ, Ideal.subset_span (.add μ ν)⟩
    have S {k} (μ : Fin k → Lines ι) := eventually_all.2 fun i => ((μ i).1.step 2).fine
    obtain ⟨Z, u, meas, c, ⟨k, s, t⟩, g₀, m₀, h⟩ := o.exists_fine ((admissible_closed.relation (σ := σ) (domain_le_one (nef_bump _) (bump_subset o.v))
      (fun i => (μ i).2) (fun i => (ν i).2) fn kind).and ((S μ).and (S ν))) h
    refine ⟨Z, u, meas, ?_⟩
    obtain ⟨φ, ob, e⟩ := exists_obeys σ (Z ×ˢ {z | bump o.v z ≤ 1})
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [e] using k meas c (fun g a z b => by
      have s (i) : (μ i).1.ω g z = (μ i).1.ω g₀ z := congrFun (s i g a g₀ m₀) ⟨z, bump_subset _ b⟩
      have t (i) : (ν i).1.ω g z = (ν i).1.ω g₀ z := congrFun (t i g a g₀ m₀) ⟨z, bump_subset _ b⟩
      simp only [s, t]; exact h z (mem_star b)) φ ob

variable (σ) in
theorem exists_cuts {x : Germ ι → Poly ι} (h : ∀ o : Germ ι, o.res (x o) = 0) :
    ∃ (κ : Type) (_ : Fintype κ) (c : κ → Cut (admissible ι)), (∀ y, ∃ j, y ∈ (c j).core) ∧ ∀ j, ∃ o, x o ∈ ideal σ (c j).support := by
  have k (o : Germ ι) : ∃ Z ∈ o.𝒰, ∃ c : Cut (admissible ι), x o ∈ ideal σ c.support ∧
      ∀ (γ : ι → Γ) g z, γ • g ∈ Z → ℓ * bump o.v (γ • z) ≤ 1 → (g, z) ∈ c.core := by
    obtain ⟨W, w, meas, h⟩ := exists_mem_ideal σ (o.res_eq_zero.1 (h o))
    obtain ⟨Z, u, p, q, ⟨k, s⟩, g, a, b⟩ :=
      o.exists_fine ((admissible_closed.exists_cut (nef_bump _) (bump_subset o.v)).and (SteinbergRankThree.Bundles.fine_subset meas)) w
    obtain ⟨c, core, supp⟩ := k p q
    exact ⟨Z, u, c, ideal_le supp (ideal_mono (s g a b) h), core⟩
  choose Z u c mem core using k
  obtain ⟨C, cpt, cover⟩ := exists_bump_le ι
  choose S s using fun v => finite_of_ultrafilters (C := C) (fun o : {o : Germ ι // o.v = v} => Z o) fun 𝒰 p => ⟨⟨⟨𝒰, ⟨C, p, cpt⟩, v⟩, rfl⟩, u ⟨𝒰, _, v⟩⟩
  classical
  refine ⟨Σ v, S v, inferInstance, fun j => c j.2, fun (g, z) => ?_, fun _ => ⟨_, mem _⟩⟩
  obtain ⟨γ, p, v, l⟩ := cover g z
  obtain ⟨o, a, b⟩ := s v _ p
  exact ⟨⟨v, o, a⟩, core o γ g z b (o.2.symm ▸ l)⟩

end SteinbergForms.Minors.Nets
