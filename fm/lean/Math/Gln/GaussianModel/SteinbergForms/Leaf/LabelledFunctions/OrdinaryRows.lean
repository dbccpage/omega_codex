import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.Data

noncomputable section
namespace SteinbergForms.Leaf
open GaussianFoundations Maass RankTwoForms Filter
open SteinbergRankThree (Bop AdicField Ordinary OrdScalar scalarOp)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open scoped NNReal

variable {σ : Scale}

theorem Labelled.absorb (σ : Scale) (C R : ℝ≥0) {ε : ℝ≥0} (p : 0 < ε) : ∀ᶠ i in σ.𝒰, ∀ x w, x ≤ R ^ σ.N i → x ≤ C * w ^ σ.N i → x ≤ (w + ε) ^ σ.N i := by
  obtain ⟨δ, o, l⟩ := exists_pos_mul_lt p R
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt (lt_add_of_pos_right 1 o)).comp σ.tendsto_N).eventually_ge_atTop C] with i h x w a b
  obtain k | k := le_total R w
  · grw [a, k.trans le_self_add]
  · grw [b, h, Function.comp, ← mul_pow, ← l, ← k]; apply le_of_eq; ring

variable [SteinbergRankThree.Datum] {n : ℕ} {s t : Stage} {ι κ : σ → Type} {f g : ∀ i, ι i → Pt n → Cl} {c : σ → Cl} {r : ℝ≥0}

namespace Labelled

structure Gauge (r : ℝ≥0) (c : σ → Cl) : Prop where
  mem (i) (𝕜 : Coef) : c i ∈ 𝕜
  ne (i) : c i ≠ 0
  le (i) : ‖c i‖₊ ≤ r ^ σ.N i
  inv_le (i) : ‖(c i)⁻¹‖₊ ≤ ℓ * r⁻¹ ^ σ.N i

theorem exists_gauge (σ : Scale) (p : 0 < r) : ∃ c : σ → Cl, Gauge r c := by
  choose k a b using fun i => exists_mem_Ico_zpow (pow_pos p (σ.N i)) SteinbergRankThree.Half.one_lt_ell
  refine ⟨fun i => (ℓ : Cl)⁻¹ ^ k i, fun _ _ => zpow_mem (inv_mem (natCast_mem ..)) _, fun _ => zpow_ne_zero _ (by simp), by simpa using a, fun i => ?_⟩
  have := SteinbergRankThree.Half.ell_pos
  have := (b i).le
  rw [zpow_add_one₀ (by simp)] at this; rw [nnnorm_inv, nnnorm_zpow, nnnorm_inv, SteinbergRankThree.Half.nnnorm_ell, inv_inv, inv_pow]; field_simp; exact this

theorem eventually_mul_pow (σ : Scale) (C r : ℝ≥0) : ∀ᶠ i in σ.𝒰, C * r ^ σ.N i ≤ (2 * r) ^ σ.N i :=
  (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp σ.tendsto_N).eventually_ge_atTop C).mono fun _ h => by grw [h, mul_pow]; rfl

theorem ordScalar_of_le {𝕜 : Coef} (m : ∀ i, c i ∈ 𝕜) (h : ∀ᶠ i in σ.𝒰, ‖c i‖₊ ≤ r ^ σ.N i) : OrdScalar c :=
  OrdScalar.iff_ordinary.2 (.of_le (r := r) 𝕜 (h.mono fun i h _ _ => ⟨m i, h⟩))

namespace Gauge
variable (h : Gauge r c) (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K]
include h

theorem eventually_inv : ∀ᶠ i in σ.𝒰, ‖(c i)⁻¹‖₊ ≤ (2 * r⁻¹) ^ σ.N i := (eventually_mul_pow σ _ _).mono fun i => (h.inv_le i).trans
theorem ord : OrdScalar c := ordScalar_of_le (h.mem · ⊥) (.of_forall h.le)
theorem ord_inv : OrdScalar fun i => (c i)⁻¹ := ordScalar_of_le (fun i => inv_mem (h.mem i ⊥)) h.eventually_inv
theorem norm_le : ‖scalarOp K c‖ ≤ r := SteinbergRankThree.norm_ordOp_le _ r.2 (.of_forall fun i _ _ => by simpa using NNReal.coe_le_coe.2 (h.le i))
theorem norm_inv_le : ‖scalarOp K fun i => (c i)⁻¹‖ ≤ (r : ℝ)⁻¹ :=
  SteinbergRankThree.norm_ordOp_le_of_mul _ r⁻¹.2 ℓ (.of_forall fun i _ _ => by simpa using NNReal.coe_le_coe.2 (h.inv_le i))

end Gauge

structure Capped (s : Stage) (r : ℝ≥0) (f : Pt n → Cl) : Prop where
  mem : f ∈ s.fns n
  le (z) : ‖f z‖₊ ≤ r

namespace Capped
variable {f g : Pt n → Cl} {r' : ℝ≥0}

theorem bdd (h : Capped s r f) : f ∈ s.bdd n := ⟨h.1, r, h.2⟩
theorem mono (h : Capped s r f) (l : s ≤ t) : Capped t r f := ⟨Stage.functions_mono l h.1, h.2⟩
theorem mul (h : Capped s r f) (k : Capped s r' g) : Capped s (r * r') (f * g) := ⟨mul_mem h.1 k.1, fun z => (nnnorm_mul ..).trans_le (mul_le_mul' (h.2 z) (k.2 z))⟩
theorem smul {c : Cl} (h : Capped s r f) (m : c ∈ s.1) (l : ‖c‖₊ ≤ r') : Capped s (r' * r) (c • f) := mul ⟨(s.fns n).algebraMap_mem ⟨c, m⟩, fun _ => l⟩ h

end Capped

@[simp] theorem nnnorm_mono (c) (z : Pt n) : ‖Shtuka.mono c z‖₊ = 1 := NNReal.eq (z.norm_mono c)

theorem mono_mem_functions_of_norm_le {c : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : ∀ i j, ‖c i j‖ ≤ ℓ ^ s.2) : Shtuka.mono c ∈ s.fns n := s.polynomials_le_functions (Stage.mono_mem h)

theorem exists_comp_translate_mem_functions (s : Stage) (a b : Matrix (Fin n) (Fin n) ℚ_[ℓ]) : ∃ t ≥ s, ∀ f ∈ s.fns n, (fun z : Pt n => f (a • z.translate b)) ∈ t.fns n := by
  obtain ⟨t, h⟩ := s.exists_comp a b
  refine ⟨s ⊔ t, le_sup_left, fun f m τ y z k => ?_⟩
  obtain ⟨ρ, -, e⟩ := k.anti le_sup_left
  refine (m (τ := ρ) fun p => ?_).trans (e _)
  simpa [e] using ((h .univ (zeta s.2 p) (.of_polys (Stage.entry_mem_polys _ _ (by simp)))).mono le_sup_right).indicator_mem (fun _ _ _ _ => rfl) k

end Labelled

namespace IsRow
open Labelled

theorem capped (h : IsRow s f) : ∃ C : ℝ≥0, ∀ᶠ i in σ.𝒰, ∀ u, Capped s (C ^ σ.N i) (f i u) := 
  h.bdd.imp fun _ k => by filter_upwards [h.mem, k] with _ h k u using ⟨h u, k u⟩
theorem of_capped (r : ℝ≥0) (h : ∀ᶠ i in σ.𝒰, ∀ u, Capped s (r ^ σ.N i) (f i u)) : IsRow s f := ⟨h.mono fun _ h u => (h u).1, r, h.mono fun _ h u => (h u).2⟩
theorem mem_bdd (h : IsRow s f) : ∀ᶠ i in σ.𝒰, ∀ u, f i u ∈ s.bdd n := h.capped.elim fun _ h => h.mono fun _ h u => (h u).bdd
theorem mono (h : IsRow s f) (l : s ≤ t) : IsRow t f := ⟨h.1.mono fun _ h u => Stage.functions_mono l (h u), h.2⟩
theorem congr (h : IsRow s f) (e : ∀ᶠ i in σ.𝒰, f i = g i) : IsRow s g := h.capped.elim fun r h => of_capped r ((h.and e).mono fun _ h => h.2 ▸ h.1)
theorem comp (h : IsRow s f) (e : ∀ i, κ i → ι i) : IsRow s fun i u => f i (e i u) := h.capped.elim fun r h => of_capped r (h.mono fun _ h _ => h _)

theorem const {f} (h : f ∈ s.bdd n) : IsRow s fun i (_ : ι i) => f :=
  h.2.elim fun C k => of_capped _ ((eventually_mul_pow σ C 1).mono fun _ l _ => ⟨h.1, fun z => le_trans (by simpa using k z) l⟩)

theorem zero : IsRow s (0 : ∀ i, ι i → Pt n → Cl) := const (zero_mem _)

theorem eventually_le (h : IsRow s f) : ∀ᶠ C : ℝ≥0 in atTop, ∀ᶠ i in σ.𝒰, ∀ u z, ‖f i u z‖₊ ≤ C ^ σ.N i :=
  h.bdd.elim fun C h => (eventually_ge_atTop C).mono fun _ l => h.mono fun _ h _ _ => by grw [h, l]

theorem prod {J : Type} [Finite J] {f : J → ∀ i, ι i → Pt n → Cl} (h : ∀ j, IsRow s (f j)) : IsRow s fun i (p : J × ι i) => f p.1 i p.2 :=
  ⟨(eventually_all.2 fun j => (h j).1).mono fun _ h _ => h _ _,
    (eventually_all.2 fun j => (h j).eventually_le).exists.imp fun _ h => by filter_upwards [eventually_all.2 h] with _ h _ using h _ _⟩

theorem add (h : IsRow s f) (k : IsRow s g) : IsRow s (f + g) :=
  ⟨(h.1.and k.1).mono fun _ h u => add_mem (h.1 u) (h.2 u), (h.eventually_le.and k.eventually_le).exists.imp fun _ h =>
    (h.1.and h.2).mono fun _ h u z => (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (h.1 u z) (h.2 u z))⟩

theorem mul (h : IsRow s f) (k : IsRow s g) : IsRow s (f * g) := by
  obtain ⟨⟨a, h⟩, b, k⟩ := And.intro h.capped k.capped
  exact of_capped (a * b) ((h.and k).mono fun _ h u => mul_pow a b _ ▸ (h.1 u).mul (h.2 u))

theorem sub (h : IsRow s f) (k : IsRow s g) : IsRow s (f - g) := by
  convert h.add (k.mul (const (neg_mem (one_mem _)))) using 1; ext; simp [sub_eq_add_neg]

theorem sum {α : Type*} {T : Finset α} {f : α → ∀ i, ι i → Pt n → Cl} (h : ∀ j, IsRow s (f j)) : IsRow s (∑ j ∈ T, f j) :=
  T.sum_induction _ (IsRow s) (fun _ _ => add) zero fun j _ => h j

theorem smul (h : IsRow s f) (m : ∀ i, c i ∈ s.1) (l : ∀ᶠ i in σ.𝒰, ‖c i‖₊ ≤ r ^ σ.N i) : IsRow s fun i u => c i • f i u :=
  h.capped.elim fun b h => of_capped (r * b) ((h.and l).mono fun i h u => mul_pow r b _ ▸ (h.1 u).smul (m i) h.2)

theorem matrix [∀ i, Fintype (ι i)] {a : ∀ i, Matrix (ι i) (κ i) Cl} (h : IsRow s f) (o : Ordinary a) (m : ∀ᶠ i in σ.𝒰, ∀ u v, a i u v ∈ s.1) :
    IsRow s fun i v => ∑ u, a i u v • f i u := by
  obtain ⟨⟨r, p, l⟩, b, h⟩ := And.intro o.exists_le h.capped
  lift r to ℝ≥0 using p.le
  refine of_capped (r * b) ?_
  filter_upwards [l, h, m] with i l h m v
  have k (u) := (h u).smul (r' := r ^ σ.N i) (m u v) (l u v)
  exact ⟨sum_mem fun u _ => (k u).1, fun z => by rw [Finset.sum_apply, mul_pow]; exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun u _ => (k u).2 z⟩

theorem monomial {c : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : ∀ i j, ‖c i j‖ ≤ ℓ ^ s.2) : IsRow s fun i (_ : ι i) => Shtuka.mono c := const ⟨mono_mem_functions_of_norm_le h, 1, by simp⟩

theorem pull (h : IsRow s f) (a b : Matrix (Fin n) (Fin n) ℚ_[ℓ]) : ∃ t, IsRow t fun i u (z : Pt n) => f i u (a • z.translate b) :=
  (exists_comp_translate_mem_functions s a b).imp fun _ k => ⟨h.1.mono fun _ h u => k.2 _ (h u), h.2.imp fun _ h => h.mono fun _ h _ _ => h _ _⟩

end IsRow
end SteinbergForms.Leaf
