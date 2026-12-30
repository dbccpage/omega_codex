import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Rees

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal Topology
open Function Set Filter
open Submodule (span)

variable [Datum] {P : Type} [Leaf P] {𝕜 : Coef} {Y : Set P} {ρ σ τ ω Ω : P → ℝ≥0} {R : ℕ} {ι : Type*}

namespace Ideals

theorem add_le {a b : Cl} {c} (h : ‖a‖₊ ≤ c) (k : ‖b‖₊ ≤ c) : ‖a + b‖₊ ≤ c := (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le h k)
theorem sub_le {a b : Cl} {c} (h : ‖a‖₊ ≤ c) (k : ‖b‖₊ ≤ c) : ‖a - b‖₊ ≤ c := sub_eq_add_neg a b ▸ add_le h (by rwa [nnnorm_neg])

theorem sub_eq {a b : Cl} (h : ‖b‖₊ < ‖a‖₊) : ‖a - b‖₊ = ‖a‖₊ := by
  rw [sub_eq_add_neg, IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm (by simpa using h.ne'), nnnorm_neg, max_eq_left h.le]

theorem inv_lt : (ℓ : ℝ≥0)⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_ell
theorem inv_mul_le (a : ℝ≥0) : (ℓ : ℝ≥0)⁻¹ * a ≤ a := mul_le_of_le_one_left' inv_lt.le
theorem ell_ne : (ℓ : Cl) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero

theorem le_of_le_sup {a b : ℝ≥0} (h : a ≤ b ⊔ (ℓ : ℝ≥0)⁻¹ * a) : a ≤ b := by
  by_contra! l
  exact h.not_gt (max_lt l (mul_lt_of_lt_one_left (pos_of_gt l) inv_lt))

theorem span_le {s : Finset (P → Cl)} (h : ∀ g ∈ s, IsFn 𝕜 g) (e : EqOn (maxNorm s) ρ Y) : span 𝕜.int (s : Set (P → Cl)) ≤ Sec 𝕜 Y ρ :=
  Submodule.span_le.2 fun g m => ⟨h g m, fun z k => e k ▸ Finset.le_sup (f := fun g : P → Cl => ‖g z‖₊) m⟩

theorem mul_le : Sec 𝕜 Y ρ * Sec 𝕜 Y σ ≤ Sec 𝕜 Y (ρ * σ) := Submodule.mul_le.2 fun _ a _ b => mul_mem_Sec a b

theorem attains (h : NefOn 𝕜 Y ρ) {z} (m : z ∈ Y) : ∃ f ∈ Sec 𝕜 Y ρ, ‖f z‖₊ = ρ z := by
  obtain ⟨s, h, e⟩ := h
  obtain rfl | n := s.eq_empty_or_nonempty
  · exact ⟨0, zero_mem _, by simp [← e m, maxNorm]⟩
  obtain ⟨g, k, q⟩ := s.exists_mem_eq_sup n fun g => ‖g z‖₊
  exact ⟨g, span_le h e (Submodule.subset_span k), q.symm.trans (e m)⟩

theorem bounded (h : NefOn 𝕜 (region P R) ρ) : ∃ B, ∀ z ∈ region P R, ρ z ≤ B := by
  obtain ⟨s, h, e⟩ := h
  choose! n k using fun g m => (h g m).exists_bound
  exact ⟨s.sup fun g => ℓ ^ (n g * (R + 1)), fun z m => e m ▸ Finset.sup_mono_fun fun g i => k g i R z m⟩

theorem eventually_le (h : Nef 𝕜 ρ) (k : Nef 𝕜 σ) (p : ∀ z, 0 < σ z) (R) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ region P R, (ℓ : ℝ≥0)⁻¹ ^ n * ρ z ≤ σ z := by
  obtain ⟨B, b⟩ := bounded (h R)
  obtain ⟨c, c0, l⟩ := (domain_region 𝕜 R).exists_pos (k R) fun z _ => p z
  filter_upwards [((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one inv_lt).mul_const B).eventually_le_const (u := c) (by simpa)] with n q z m
  grw [b z m, q, l z m]

end Ideals
open Ideals

theorem Domain.nefOn_of_sup (d : Domain 𝕜 Y) (b : BddAbove (τ '' Y)) (h : ∀ z ∈ Y, ∀ B, (∀ f ∈ Sec 𝕜 Y τ, ‖f z‖₊ ≤ B) → τ z ≤ B) :
    NefOn 𝕜 Y τ := by
  obtain ⟨t, a, k⟩ := d.finite b
  refine ⟨t, fun g m => (a g m).1, fun z m => (Finset.sup_le fun g i => (a g i).2 z m).antisymm (le_of_le_sup (h z m _ fun f i => ?_))⟩
  obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 (k _ (inv_pos.2 ell_pos) i)
  have := Ideals.mul_le (mul_le_mul' (Ideals.span_le (fun g m => (a g m).1) (eqOn_refl _ Y)) le_rfl p)
  rw [mul_one] at this
  exact add_le (le_sup_of_le_left (this.2 z m)) (le_sup_of_le_right (q.2 z m))

theorem Nef.of_sup (n : Nef 𝕜 ρ) (l : τ ≤ ρ) (h : ∀ R, ∀ z ∈ region P R, ∀ B, (∀ f ∈ Sec 𝕜 (region P R) τ, ‖f z‖₊ ≤ B) → τ z ≤ B) :
    Nef 𝕜 τ := fun R =>
  have ⟨B, b⟩ := bounded (n R)
  (domain_region 𝕜 R).nefOn_of_sup ⟨B, forall_mem_image.2 fun z m => (l z).trans (b z m)⟩ (h R)

namespace Ideals

theorem coprime (h : Nef 𝕜 ρ) (k : Nef 𝕜 σ) (p : ∀ z, 0 < ρ z ⊔ σ z) (R) : ∃ u b : P → Cl, IsFn 𝕜 u ∧ IsFn 𝕜 b ∧
    ∀ z ∈ region P R, ‖u z‖₊ = 1 ∧ (ρ z = 0 → b z = u z) ∧ (σ z = 0 → b z = 0) := by
  classical
  obtain ⟨⟨s, hs, es⟩, t, ht, et⟩ := And.intro (h R) (k R)
  obtain ⟨n, g⟩ := ((domain_region 𝕜 R).generate (𝓡 := ∅) (s := s ∪ t) (ω := ρ ⊔ σ) (τ := 1) (by simp) (Finset.forall_mem_union.2 ⟨hs, ht⟩)
    (fun z m => Finset.sup_union.trans (congrArg₂ _ (es m) (et m))) ⟨1, forall_mem_image.2 fun _ _ => le_rfl⟩).exists
  have N := (h.sup k).pow (n + 1)
  obtain ⟨i, li⟩ := (eventually_le .one N (fun z => pow_pos (p z) _) R).exists
  obtain ⟨j, lj⟩ := (eventually_le N .one (fun z => one_pos) R).exists
  have l := ell_pos
  specialize g 1 (one_mem _) 1 ((ℓ : ℝ≥0)⁻¹ ^ (i + 1) * (ℓ : ℝ≥0)⁻¹ ^ j) (by positivity)
  rw [Submodule.pow_one] at g
  simp only [one_mul, Finset.coe_union, Submodule.span_union, Submodule.sup_mul] at g
  obtain ⟨_, m, v, hv, e⟩ := Submodule.mem_sup.1 (@g (fun _ => (ℓ : Cl) ^ i) ⟨by is_fn, by simpa using li⟩)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 m
  obtain ⟨fa, ha⟩ := mul_le (mul_le_mul' (span_le hs es) le_rfl ha)
  obtain ⟨fb, hb⟩ := mul_le (mul_le_mul' (span_le ht et) le_rfl hb)
  refine ⟨fun z => (a z + b z) / ℓ ^ i, fun z => b z / ℓ ^ i, by is_fn, by is_fn, fun z m => ⟨?_, fun q => ?_, fun q => ?_⟩⟩
  · rw [nnnorm_div, eq_sub_of_add_eq (show a z + b z + v z = ℓ ^ i from congrFun e z), sub_eq, div_self (by simp [l.ne'])]
    refine (hv.2 z m).trans_lt ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, nnnorm_pow, nnnorm_ell]
    exact (mul_le_of_le_one_right' (lj z m)).trans_lt (pow_lt_pow_right_of_lt_one₀ (by positivity) inv_lt i.lt_succ_self)
  · simp [show a z = 0 by simpa [q] using ha z m]
  · simp [show b z = 0 by simpa [q] using hb z m]

open Classical in
theorem lagrange [Fintype ι] {ρ : ι → P → ℝ≥0} (h : ∀ i, Nef 𝕜 (ρ i)) (d : ∀ i j z, ρ i z = 0 → ρ j z = 0 → i = j) (R) :
    ∃ (u : P → Cl) (b : ι → P → Cl), IsFn 𝕜 u ∧ (∀ i, IsFn 𝕜 (b i)) ∧
      ∀ z ∈ region P R, ‖u z‖₊ = 1 ∧ ∀ i j, ρ j z = 0 → b i z = if i = j then u z else 0 := by
  choose u b fu fb k using fun i => coprime (h i) (Nef.prod (s := .erase .univ i) fun j _ => h j) (fun z => by
    simp only [lt_sup_iff, pos_iff_ne_zero (a := ρ i z), Finset.prod_apply, or_iff_not_imp_left, not_not]
    exact fun e => Finset.prod_pos fun j m => pos_iff_ne_zero.2 fun q => Finset.ne_of_mem_erase m (d j i z q e)) R
  refine ⟨fun z => ∏ i, u i z, fun i z => b i z * ∏ j ∈ .erase .univ i, u j z, .prod fun i _ => fu i, fun i => (fb i).mul (.prod fun i _ => fu i),
    fun z m => ⟨by simp [(k _ z m).1], fun i j e => ?_⟩⟩
  dsimp only; split_ifs with q
  · rw [(k i z m).2.1 (q ▸ e), Finset.mul_prod_erase _ (u · z) (Finset.mem_univ i)]
  · rw [(k i z m).2.2 (by rw [Finset.prod_apply]; exact Finset.prod_eq_zero (i := j) (by simpa using Ne.symm q) e), zero_mul]

variable (𝕜) in
def Extends (Ω : P → ℝ≥0) (Z : ι → Set P) : Prop := ∀ i R, ∃ R', ∀ F ∈ Sec 𝕜 (Z i ∩ region P R') Ω, ∃ G ∈ Sec 𝕜 univ Ω,
  (∀ j ≠ i, ∀ z ∈ Z j, ‖G z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ * Ω z) ∧ ∀ z ∈ Z i ∩ region P R, ‖F z - G z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ * Ω z

theorem Extends.step [Fintype ι] {Z : ι → Set P} (h : Extends 𝕜 Ω Z) (e R : ℕ) :
    ∃ R', Sec 𝕜 (iUnion Z ∩ region P R') ((ℓ : ℝ≥0)⁻¹ ^ e • Ω) ≤
      Sec 𝕜 univ ((ℓ : ℝ≥0)⁻¹ ^ e • Ω) ⊔ Sec 𝕜 (iUnion Z ∩ region P R) ((ℓ : ℝ≥0)⁻¹ ^ (e + 1) • Ω) := by
  classical
  choose R' h using (h · R)
  refine ⟨Finset.univ.sup R', fun F ⟨f, b⟩ => ?_⟩
  have l := ell_pos
  choose G g p q using fun i => h i (F · / ℓ ^ e) ⟨by is_fn, fun z m => by
    rw [nnnorm_div, nnnorm_pow, nnnorm_ell, div_le_iff₀' (by positivity)]
    exact b z ⟨mem_iUnion_of_mem i m.1, region_mono (Finset.le_sup (Finset.mem_univ i)) m.2⟩⟩
  have k : IsFn 𝕜 fun z => ℓ ^ e * ∑ i, G i z := .mul (by is_fn) (.sum fun i _ => (g i).1)
  refine Submodule.mem_sup.2 ⟨_, ⟨k, fun z m => ?_⟩, _, ⟨f.sub k, fun z ⟨m, r⟩ => ?_⟩, by ext; simp⟩
  · rw [nnnorm_mul, nnnorm_pow, nnnorm_ell]
    exact mul_le_mul' le_rfl (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i _ => (g i).2 z m)
  obtain ⟨i, m⟩ := mem_iUnion.1 m
  rw [show F z - ℓ ^ e * ∑ i, G i z = ℓ ^ e * (F z / ℓ ^ e - G i z - ∑ j ∈ .erase .univ i, G j z) by
    have := ell_ne; rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]; field_simp; ring,
    nnnorm_mul, nnnorm_pow, nnnorm_ell, Pi.smul_apply, smul_eq_mul, pow_succ, mul_assoc]
  exact mul_le_mul' le_rfl (sub_le (q i z ⟨m, r⟩)
    (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun j n => p j i (Finset.ne_of_mem_erase n).symm z m))

theorem Extends.iterate [Fintype ι] {Z : ι → Set P} (h : Extends 𝕜 Ω Z) (e k R : ℕ) :
    ∃ R', Sec 𝕜 (iUnion Z ∩ region P R') ((ℓ : ℝ≥0)⁻¹ ^ e • Ω) ≤
      Sec 𝕜 univ ((ℓ : ℝ≥0)⁻¹ ^ e • Ω) ⊔ Sec 𝕜 (iUnion Z ∩ region P R) ((ℓ : ℝ≥0)⁻¹ ^ (e + k) • Ω) := by
  induction k generalizing R with
  | zero => exact ⟨R, le_sup_right⟩
  | succ k ih =>
    obtain ⟨R', a⟩ := h.step (e + k) R
    refine (ih R').imp fun _ b => b.trans (sup_le le_sup_left (a.trans (sup_le_sup_right (Sec_mono subset_rfl fun z _ => ?_) _)))
    exact mul_le_mul' (pow_le_pow_right_of_le_one' inv_lt.le le_self_add) le_rfl

theorem Extends.exact [Fintype ι] {ρ : ι → P → ℝ≥0} (h : Extends 𝕜 Ω fun i => {z | ρ i z = 0}) (N : Nef 𝕜 Ω) (p : ∀ z, 0 < Ω z)
    (n : ∀ i, Nef 𝕜 (ρ i)) (d : ∀ i j z, ρ i z = 0 → ρ j z = 0 → i = j)
    (r : ∀ i, ∃ π : P → P, IsFn 𝕜 π ∧ ∀ z, ρ i (π z) = 0 ∧ (ρ i z = 0 → π z = z)) (e R : ℕ) :
    ∃ R', ∀ F ∈ Sec 𝕜 ((⋃ i, {z | ρ i z = 0}) ∩ region P R') ((ℓ : ℝ≥0)⁻¹ ^ e • Ω), ∃ u : P → Cl, IsFn 𝕜 u ∧
      ∃ G ∈ Sec 𝕜 (region P R) ((ℓ : ℝ≥0)⁻¹ ^ e • Ω), ∀ z ∈ region P R, ‖u z‖₊ = 1 ∧ ∀ i, ρ i z = 0 → G z = u z * F z := by
  classical
  choose π fπ r using r
  obtain ⟨u, b, fu, fb, q⟩ := lagrange n d R
  choose S s using fun i => (fπ i).exists_mapsTo R
  obtain ⟨k, l⟩ := (eventually_all.2 fun i => eventually_le ((fb i).nef.mul (N.comp (fπ i))) N p R).exists
  refine (h.iterate e k (Finset.univ.sup S)).imp fun R' a F m => ?_
  obtain ⟨G, g, E, c, rfl⟩ := Submodule.mem_sup.1 (a m)
  refine ⟨u, fu, fun z => u z * G z + ∑ i, b i z * E (π i z), ⟨(fu.mul g.1).add (.sum fun i _ => (fb i).mul (c.1.comp (fπ i))), fun z m => ?_⟩,
    fun z m => ⟨(q z m).1, fun i o => by simp [(q z m).2 _ i o, (r i z).2 o, mul_add]⟩⟩
  refine add_le (by rw [nnnorm_mul, (q z m).1, one_mul]; exact g.2 z trivial) (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i _ => ?_)
  rw [nnnorm_mul, Pi.smul_apply, smul_eq_mul]
  grw [c.2 _ ⟨mem_iUnion_of_mem i (r i z).1, region_mono (Finset.le_sup (Finset.mem_univ i)) (s i m)⟩, ← l i z m]
  exact le_of_eq (by simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply]; ring)

variable (𝕜) in
structure Apart (ω σ : P → ℝ≥0) (e : ℕ) (g : ι → P → ℝ≥0) : Prop where
  nef_left : Nef 𝕜 ω
  nef_right : Nef 𝕜 σ
  pos (z) : 0 < ω z ∧ 0 < σ z
  nef (i) : Nef 𝕜 (σ * g i)
  le_one (i z) : g i z ≤ 1
  finite (R : ℕ) : {i | ∃ z ∈ region P R, g i z < 1}.Finite
  retract (i) : ∃ π : P → P, IsFn 𝕜 π ∧ ∀ z, g i (π z) = 0 ∧ (g i z = 0 → π z = z)
  extend : Extends 𝕜 (ω * σ) fun i => {z | g i z = 0}
  peak (y) : ∃ θ ∈ Sec 𝕜 univ ω, ‖θ y‖₊ = ω y ∧ {i | ∃ z, g i z < 1 ∧ (ℓ : ℝ≥0)⁻¹ ^ (e + 1) * ω z < ‖θ z‖₊}.Subsingleton
  schwarz (i R) : ∀ H ∈ Sec 𝕜 {z ∈ region P R | g i z < 1} ((ℓ : ℝ≥0)⁻¹ ^ (e + 1) • (ω * σ)), (∀ z ∈ region P R, g i z = 0 → H z = 0) →
    ∀ z ∈ region P R, g i z < 1 → ‖H z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ * (ω z * σ z * g i z)

variable {e : ℕ} {g : ι → P → ℝ≥0}

theorem Apart.small (h : Apart 𝕜 ω σ e g) (z) : (ℓ : ℝ≥0)⁻¹ ^ (e + 1) * ω z < ω z :=
  mul_lt_of_lt_one_left (h.pos z).1 (pow_lt_one₀ zero_le inv_lt e.succ_ne_zero)

theorem Apart.unique (h : Apart 𝕜 ω σ e g) {i j z} (a : g i z < 1) (b : g j z < 1) : i = j :=
  have ⟨_, _, q, s⟩ := h.peak z
  s ⟨z, a, q ▸ h.small z⟩ ⟨z, b, q ▸ h.small z⟩

theorem Apart.exact (h : Apart 𝕜 ω σ e g) (k R : ℕ) :
    ∃ R', ∀ F ∈ Sec 𝕜 {z ∈ region P R' | ∃ i, g i z = 0} ((ℓ : ℝ≥0)⁻¹ ^ k • (ω * σ)), ∃ u : P → Cl, IsFn 𝕜 u ∧
      ∃ G ∈ Sec 𝕜 (region P R) ((ℓ : ℝ≥0)⁻¹ ^ k • (ω * σ)), ∀ z ∈ region P R, ‖u z‖₊ = 1 ∧ ∀ i, g i z = 0 → G z = u z * F z := by
  let T := {i | ∃ z ∈ region P R, g i z < 1}
  have : Fintype T := (h.finite R).fintype
  have o (i z) : (σ * g i) z = 0 ↔ g i z = 0 := by simp [(h.pos z).2.ne']
  have := Extends.exact (𝕜 := 𝕜) (Ω := ω * σ) (ρ := fun i : T => σ * g i)
  simp only [o] at this
  refine (this (fun i R => (h.extend i R).imp fun _ a F m => (a F m).imp fun G b => ⟨b.1, fun j n => b.2.1 j (Subtype.coe_ne_coe.2 n), b.2.2⟩)
    (h.nef_left.mul h.nef_right) (fun z => mul_pos (h.pos z).1 (h.pos z).2) (h.nef ·)
    (fun i j z a b => Subtype.ext (h.unique (a.trans_lt one_pos) (b.trans_lt one_pos))) (h.retract ·) k R).imp fun R' a F m => ?_
  obtain ⟨u, f, G, b, c⟩ := a F ⟨m.1, fun z ⟨i, r⟩ => m.2 z ⟨r, (mem_iUnion.1 i).elim fun i q => ⟨i, q⟩⟩⟩
  exact ⟨u, f, G, b, fun z m => ⟨(c z m).1, fun i q => (c z m).2 ⟨i, z, m, q.trans_lt one_pos⟩ q⟩⟩

theorem Apart.nef_prod (h : Apart 𝕜 ω σ e g) : Nef 𝕜 fun z => ω z * σ z * ∏ᶠ i, g i z := by
  have one {i z} (l : ¬ g i z < 1) : g i z = 1 := (h.le_one i z).eq_of_not_lt l
  have single {i z} (l : g i z < 1) : ∏ᶠ i, g i z = g i z := finprod_eq_single _ _ fun j n => one fun k => n (h.unique k l)
  refine (h.nef_left.mul h.nef_right).of_sup
    (fun z => mul_le_of_le_one_right' (finprod_induction (· ≤ 1) le_rfl (fun _ _ => mul_le_one') (h.le_one · z))) fun R y m B hB => ?_
  obtain ⟨R', k⟩ := h.exact (e + 1) R
  obtain ⟨θ, t, ty, s⟩ := h.peak y
  obtain ⟨N, hN⟩ := s.finite.exists_finset
  have n : Nef 𝕜 fun z => σ z * ∏ i ∈ N, g i z := by
    obtain rfl | ⟨i, a⟩ := N.eq_empty_or_nonempty
    · simpa using h.nef_right
    · obtain rfl : N = {i} := Finset.eq_singleton_iff_unique_mem.2 ⟨a, fun j b => s ((hN j).1 b) ((hN i).1 a)⟩
      simp only [Finset.prod_singleton]; exact h.nef i
  obtain ⟨f, b, fy⟩ := attains (n (R ⊔ R')) (region_mono le_sup_left m)
  have far {i z} (a : i ∉ N) (m : z ∈ region P (R ⊔ R')) (l : g i z < 1) : ‖θ z * f z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (e + 1) * (ω z * σ z) := by
    rw [nnnorm_mul, ← mul_assoc]
    exact mul_le_mul' (not_lt.1 fun q => a ((hN i).2 ⟨z, l, q⟩))
      ((b.2 z m).trans (mul_le_of_le_one_right' (Finset.prod_le_one fun i _ => h.le_one i z)))
  have near {i z} (a : i ∈ N) (m : z ∈ region P (R ⊔ R')) (o : g i z = 0) : f z = 0 := by
    simpa [Finset.prod_eq_zero (f := (g · z)) a o] using b.2 z m
  obtain ⟨u, fu, G, c, q⟩ := k (fun z => θ z * f z) ⟨t.1.mul b.1, fun z ⟨m, i, o⟩ => by
    by_cases a : i ∈ N
    exacts [by simp [near a (region_mono le_sup_right m) o], far a (region_mono le_sup_right m) (o.trans_lt one_pos)]⟩
  have up {z} (m : z ∈ region P R) : z ∈ region P (R ⊔ R') := region_mono le_sup_left m
  have F : IsFn 𝕜 fun z => u z * (θ z * f z) - G z := (fu.mul (t.1.mul b.1)).sub c.1
  have main {z} (m : z ∈ region P R) (a : ∀ i, g i z < 1 → i ∈ N) :
      ∏ᶠ i, g i z = ∏ i ∈ N, g i z ∧ ‖G z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ * (ω z * σ z * ∏ᶠ i, g i z) := by
    refine ⟨finprod_eq_prod_of_mulSupport_subset _ fun i n => a i ((h.le_one i z).lt_of_ne n), ?_⟩
    by_cases l : ∃ i, g i z < 1
    · obtain ⟨i, l⟩ := l
      exact single l ▸ h.schwarz i R G ⟨c.1, fun z m => c.2 z m.1⟩ (fun z m o => by simp [(q z m).2 i o, near (a i l) (up m) o]) z m l
    · rw [finprod_eq_one_of_forall_eq_one fun i => one (not_exists.1 l i), mul_one]
      exact (c.2 z m).trans (mul_le_mul' (pow_le_of_le_one zero_le inv_lt.le e.succ_ne_zero) le_rfl)
  specialize hB _ ⟨F, fun z m => ?_⟩
  · by_cases! a : ∀ i, g i z < 1 → i ∈ N
    · refine sub_le ?_ ((main m a).2.trans (inv_mul_le _))
      dsimp only; rw [nnnorm_mul, (q z m).1, one_mul, nnnorm_mul, (main m a).1, mul_assoc]
      exact mul_le_mul' (t.2 z trivial) (b.2 z (up m))
    · obtain ⟨i, l, a⟩ := a
      dsimp only; rw [single l]
      refine (h.schwarz i R _ ⟨F, fun z m => sub_le ?_ (c.2 z m.1)⟩ (fun z m o => by simp [(q z m).2 i o]) z m l).trans (inv_mul_le _)
      rw [nnnorm_mul, (q z m.1).1, one_mul]; exact far a (up m.1) m.2
  obtain ⟨a, l⟩ := main m fun i l => (hN i).2 ⟨y, l, ty ▸ h.small y⟩
  refine le_of_le_sup (le_of_eq_of_le ?_ (add_le (le_sup_of_le_left hB) (le_sup_of_le_right l)))
  rw [sub_add_cancel, nnnorm_mul, (q y m).1, one_mul, nnnorm_mul, ty, fy, a, mul_assoc]

end Ideals
end SteinbergRankThree.Half
