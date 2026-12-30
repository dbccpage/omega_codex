import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Ideals.NefProduct
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Ideals.PeakLoci

noncomputable section
namespace SteinbergRankThree.Half.Ideals
open scoped NNReal MatrixGroups Topology Pointwise
open Function Set Filter
open Submodule (span)

variable [Datum] {𝕜 : Coef} {τ : Hs → ℝ≥0} {R : ℕ}

theorem growth {f : Hs → Cl} (h : IsFn 𝕜 f) : ∃ d : ℕ, ∀ z, ℓ ≤ height z → ‖f z‖₊ ≤ height z ^ d := by
  induction h using IsFn.induction with
  | const c _ => exact (pow_unbounded_of_one_lt ‖c‖₊ one_lt_ell).imp fun d h z l => by grw [← l, h]
  | coord i => exact ⟨1, fun z _ => by rw [pow_one]; exact coord_le_height z i⟩
  | wall a h => exact ⟨1, fun z _ => by rw [pow_one]; exact le_height (.inr ⟨a, h, rfl⟩) z⟩
  | add f g _ _ a b =>
    obtain ⟨⟨m, a⟩, n, b⟩ := And.intro a b
    exact ⟨m + n, fun z l => add_le ((a z l).trans (pow_le_pow_right' (by simp) le_self_add)) ((b z l).trans (pow_le_pow_right' (by simp) le_add_self))⟩
  | mul f g _ _ a b =>
    obtain ⟨⟨m, a⟩, n, b⟩ := And.intro a b
    exact ⟨m + n, fun z l => by grw [nnnorm_mul, a z l, b z l, pow_add]⟩

local notation "ω" => (canon ^ 2 : Hs → ℝ≥0)

variable (𝕜 R τ) in
def inside (n : ℕ) := Sec 𝕜 (region Hs R) (τ * ω ^ n) ⊓ Sec 𝕜 (region Hs R)ᶜ ((ℓ : ℝ≥0)⁻¹ • ω ^ n)
variable (𝕜) in
def slight (n : ℕ) := Sec 𝕜 (region Hs 1) ((ℓ : ℝ≥0)⁻¹ • ω ^ n)

theorem exists_mul_mem_inside_sup_slight (𝕜) : ∃ R ≥ 1, ∀ τ ≤ 1, ∀ k, ∀ t ∈ Sec 𝕜 (region Hs R) (τ * ω ^ k), ∀ᶠ n in atTop, ∀ f ∈ Sec 𝕜 (region Hs R) (ω ^ n),
    f * t ∈ inside 𝕜 τ R (n + k) ⊔ slight 𝕜 (n + k) := by
  obtain ⟨c, c0, h⟩ := ample_canon.runge
  obtain ⟨R, K, r, h⟩ := h 1 _ (inv_pos.2 ell_pos)
  obtain ⟨S, s⟩ := pow_unbounded_of_one_lt (K ^ 2) one_lt_ell
  refine ⟨R + S, by omega, fun τ τ1 k t ht => ?_⟩
  obtain ⟨d, hd⟩ := growth ht.1
  filter_upwards [h 𝕜 univ ∅ (subset_univ _) (by simp), eventually_ne_atTop 0,
    (tendsto_natCast_atTop_atTop.const_mul_atTop c0).eventually_ge_atTop ((2 * (d + 6 * k + 1) : ℕ) : ℝ)] with n h n0 big f hf
  obtain ⟨g, hg, e⟩ := h 1 (one_mem _) f (Sec_mono (region_mono le_self_add) (by simp) hf)
  simp only [Pi.one_apply, one_mul] at hg e
  refine Submodule.mem_sup.2 ⟨g * t, ⟨⟨hg.1.mul ht.1, fun z m => ?_⟩, hg.1.mul ht.1, fun z m => ?_⟩, (f - g) * t, ⟨e.1.mul ht.1, fun z m => ?_⟩, by ring⟩
  · grw [Pi.mul_apply, nnnorm_mul, hg.2 z trivial, ht.2 z m]; dsimp only
    grw [NNReal.rpow_le_one inf_le_left c0.le]; exact le_of_eq (by simp; ring)
  · rw [mem_compl_iff, mem_region_iff_height, not_le] at m
    have a : ℓ ≤ height z := (le_self_pow one_lt_ell.le (by omega)).trans m.le
    have b : K ^ 2 ≤ height z := s.le.trans ((pow_le_pow_right' one_lt_ell.le le_add_self).trans m.le)
    have p := height_pos z
    have u : ((1 ⊓ K / height z) ^ c) ^ n ≤ (height z)⁻¹ ^ (d + 6 * k + 1) := by
      rw [← NNReal.rpow_mul_natCast]
      refine le_trans (b := (1 ⊓ K / height z) ^ ((2 * (d + 6 * k + 1) : ℕ) : ℝ))
        (Real.rpow_le_rpow_of_exponent_ge' (NNReal.coe_nonneg _) (inf_le_left (α := ℝ≥0)) (Nat.cast_nonneg _) big) ?_
      grw [NNReal.rpow_natCast, pow_mul, inf_le_right, div_pow, b, sq, div_self_mul_self']
    have v : (height z)⁻¹ ^ 3 ≤ canon z := by rw [inv_pow]; exact inv_le_of_inv_le₀ (canon_pos z) (inv_canon_le z)
    grw [Pi.mul_apply, nnnorm_mul, hg.2 z trivial, hd z a]; dsimp only
    grw [mul_pow, u]
    calc _ = (height z)⁻¹ * (ω z ^ n * (((height z)⁻¹ ^ 3) ^ 2) ^ k) := by simp only [inv_pow]; field_simp; ring
      _ ≤ (ℓ : ℝ≥0)⁻¹ * (ω z ^ n * (canon z ^ 2) ^ k) := by grw [v, inv_anti₀ ell_pos a]
      _ = _ := by simp [pow_add]
  · grw [Pi.mul_apply, nnnorm_mul, e.2 z m, ht.2 z (region_mono (by omega) m), Pi.mul_apply, τ1 z, Pi.smul_apply, smul_eq_mul,
      pow_le_of_le_one zero_le inv_lt.le n0]
    exact le_of_eq (by simp; ring)

theorem exists_sections_mul_le_inside_sup_slight (𝕜) : ∃ R ≥ 1, ∀ τ ≤ 1, ∀ k, ∀ᶠ n in atTop,
    Sec 𝕜 (region Hs R) (ω ^ n) * Sec 𝕜 (region Hs R) (τ * ω ^ k) ≤ inside 𝕜 τ R (n + k) ⊔ slight 𝕜 (n + k) := by
  obtain ⟨R, r, h⟩ := exists_mul_mem_inside_sup_slight 𝕜
  refine ⟨R, r, fun τ τ1 k => ?_⟩
  obtain ⟨B, b⟩ := bounded (((nef_canon 𝕜).pow 2).pow k R)
  obtain ⟨t, a, g⟩ := (domain_region 𝕜 R).finite (τ := τ * ω ^ k) ⟨B, forall_mem_image.2 fun z m => mul_le_of_le_one_of_le (τ1 z) (b z m)⟩
  filter_upwards [t.eventually_all.2 fun f m => h τ τ1 k f (a f m)] with n h
  grw [g _ (inv_pos.2 ell_pos), Submodule.mul_sup]
  refine sup_le ?_ (le_sup_of_le_right (mul_le.trans (Sec_mono (region_mono r) fun z _ => ?_)))
  · grw [mul_comm _ (Sec 𝕜 (region Hs R) 1), ← mul_assoc, mul_le, mul_one, ← Submodule.span_eq (Sec _ _ _), Submodule.span_mul_span, Submodule.span_le]
    exact mul_subset_iff.2 fun f i g j => h g j f i
  · grw [Pi.mul_apply, Pi.smul_apply, Pi.mul_apply, τ1 z]; exact le_of_eq (by simp; ring)

theorem split (𝕜) : ∃ R, ∀ τ ≤ 1, ∀ᶠ n in atTop,
    Sec 𝕜 (region Hs R) (τ * ω ^ (n + n)) ≤ inside 𝕜 1 R n * inside 𝕜 τ R n ⊔ slight 𝕜 (n + n) := by
  obtain ⟨R, r, h⟩ := exists_sections_mul_le_inside_sup_slight 𝕜
  refine ⟨R, fun τ τ1 => ?_⟩
  obtain ⟨s, f, e⟩ := (nef_canon 𝕜).pow 2 R
  obtain ⟨k, g⟩ := ((domain_region 𝕜 R).generate (𝓡 := ∅) (τ := τ) (by simp) f e ⟨1, forall_mem_image.2 fun z _ => τ1 z⟩).exists
  have p (n : ℕ) : span 𝕜.int (s : Set (Hs → Cl)) ^ n ≤ Sec 𝕜 (region Hs R) (ω ^ n) := by
    induction n with
    | zero => exact Submodule.one_le.2 ⟨isFn_one, by simp⟩
    | succ n ih => exact (mul_le_mul' ih (span_le f e)).trans mul_le
  rw [← map_add_atTop_eq_nat k, eventually_map]
  filter_upwards [h 1 le_rfl k, h τ τ1 k] with n a b
  specialize g 1 (one_mem _) (n + k + n) _ (inv_pos.2 ell_pos)
  rw [mul_one, show k + (n + k + n) = n + k + (n + k) by omega] at g
  refine g.trans (sup_le ?_ (le_sup_of_le_right (Sec_mono (region_mono r) fun z _ => mul_le_mul' le_rfl (mul_le_of_le_one_left' (τ1 z)))))
  rw [one_mul] at a
  have := mul_le_mul' ((mul_le_mul' (p n) (p k)).trans a) ((mul_le_mul' (p n) le_rfl).trans b)
  refine le_of_eq_of_le (by ring) (this.trans ?_)
  generalize n + k = m
  have i {τ} (l : τ ≤ 1) : inside 𝕜 τ R m ⊔ slight 𝕜 m ≤ Sec 𝕜 (region Hs 1) (ω ^ m) :=
    sup_le (inf_le_left.trans (Sec_mono (region_mono r) fun z _ => mul_le_of_le_one_left' (l z))) (Sec_mono subset_rfl fun z _ => inv_mul_le _)
  have j : slight 𝕜 m * Sec 𝕜 (region Hs 1) (ω ^ m) ≤ slight 𝕜 (m + m) := mul_le.trans (by rw [smul_mul_assoc, ← pow_add]; rfl)
  rw [Submodule.sup_mul, Submodule.mul_sup, mul_comm _ (slight 𝕜 m), sup_assoc]
  exact sup_le_sup_left (sup_le ((mul_le_mul' le_rfl (le_sup_left.trans (i le_rfl))).trans j) ((mul_le_mul' le_rfl (i τ1)).trans j)) _

variable (𝕜) in
def thin (K : ℝ≥0) (n : ℕ) := Sec 𝕜 univ (fun z : Hs × Hs => canon z.1 ^ n * canon z.2 ^ n) ⊓
  Sec 𝕜 {z | K < spread z.1 z.2} fun z : Hs × Hs => (ℓ : ℝ≥0)⁻¹ * (canon z.1 ^ n * canon z.2 ^ n)

theorem inside_le {n f} (l : τ ≤ 1) (h : f ∈ inside 𝕜 τ R n) (z) : ‖f z‖₊ ≤ canon z ^ (2 * n) := by
  rw [pow_mul]
  by_cases m : z ∈ region Hs R
  exacts [(h.1.2 z m).trans (mul_le_of_le_one_left' (l z)), (h.2.2 z m).trans (inv_mul_le _)]

theorem extend_local (𝕜) : ∃ R K, ∀ Z : Set Hs, ∀ᶠ n in atTop, ∀ f ∈ Sec 𝕜 (region Hs R) fun z => (canon z ^ (2 * n)) ^ 2,
    (∀ z ∈ Z, ‖f z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ * (canon z ^ (2 * n)) ^ 2) → ∃ G ∈ thin 𝕜 K (2 * n),
    (∀ z, (z ∈ region Hs R → z ∈ Z) → ‖G (z, z)‖₊ ≤ (ℓ : ℝ≥0)⁻¹ * (canon z ^ (2 * n)) ^ 2) ∧
    ∀ z ∈ region Hs 1, ‖f z - G (z, z)‖₊ ≤ (ℓ : ℝ≥0)⁻¹ * (canon z ^ (2 * n)) ^ 2 := by
  classical
  obtain ⟨R, h⟩ := split 𝕜
  refine ⟨R, (ℓ ^ R * ℓ ^ R) ^ 2, fun Z => ?_⟩
  let τ (z) : ℝ≥0 := if z ∈ Z then (ℓ : ℝ≥0)⁻¹ else 1
  have l : τ ≤ 1 := fun z => ite_le_one inv_lt.le le_rfl
  filter_upwards [h τ l] with n h f a b
  have w (z) : (canon z ^ (2 * n)) ^ 2 = (canon z ^ 2) ^ (n + n) := by ring
  obtain ⟨g, m, e, s, rfl⟩ := Submodule.mem_sup.1 (@h f ⟨a.1, fun z m => by
    by_cases i : z ∈ Z
    · simpa [τ, i, w] using b z i
    · simpa [τ, i, w] using a.2 z m⟩)
  suffices ∃ G ∈ thin 𝕜 ((ℓ ^ R * ℓ ^ R) ^ 2) (2 * n), (∀ z, G (z, z) = g z) ∧
      ∀ z, (z ∈ region Hs R → z ∈ Z) → ‖G (z, z)‖₊ ≤ (ℓ : ℝ≥0)⁻¹ * (canon z ^ (2 * n)) ^ 2 from
    this.imp fun G k => ⟨k.1, k.2.2, fun z m => by simpa [k.2.1, w] using s.2 z m⟩
  refine Submodule.mul_induction_on m (fun u p v q => ?_) fun _ _ ⟨G, a, b, c⟩ ⟨H, d, e, f⟩ =>
    ⟨G + H, add_mem a d, by simp [b, e], fun z m => add_le (c z m) (f z m)⟩
  have F : IsFn 𝕜 fun z : Hs × Hs => u z.1 * v z.2 := (p.1.1.comp isFn_fst).mul (q.1.1.comp isFn_snd)
  have out {τ f z} (p : f ∈ inside 𝕜 τ R n) (m : z ∉ region Hs R) : ‖f z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ * canon z ^ (2 * n) := by rw [pow_mul]; exact p.2.2 z m
  refine ⟨_, ⟨⟨F, fun z _ => by grw [nnnorm_mul, inside_le le_rfl p, inside_le l q]⟩, F, fun z k => ?_⟩, fun _ => rfl, fun z k => ?_⟩
  · by_cases i : z.1 ∈ region Hs R
    · grw [nnnorm_mul, inside_le le_rfl p, out q fun j => not_le.2 (mem_ofPred.1 k) (by grw [spread_le_height, mem_region_iff_height.1 i, mem_region_iff_height.1 j]),
        mul_left_comm]
    · grw [nnnorm_mul, inside_le l q, out p i, mul_assoc]
  · grw [nnnorm_mul, inside_le le_rfl p, sq, mul_left_comm]; gcongr
    by_cases i : z ∈ region Hs R
    exacts [by simpa [τ, k i, pow_mul] using q.1.2 z i, out q i]

theorem extend_diagonal (𝕜) : ∃ K, ∃ n ≥ 3, ∀ R, ∃ R', ∀ f ∈ Sec 𝕜 (region Hs R') fun z => (canon z ^ n) ^ 2, ∃ G ∈ thin 𝕜 K n,
    ∀ z ∈ region Hs R, ‖f z - G (z, z)‖₊ ≤ (ℓ : ℝ≥0)⁻¹ * (canon z ^ n) ^ 2 := by
  obtain ⟨R, K, h⟩ := extend_local 𝕜
  obtain ⟨m, big, h⟩ := ((eventually_ge_atTop 2).and ((finite_crests R).powerset.eventually_all.2 fun S _ => h (⋃₀ S))).exists
  refine ⟨K, 2 * m, by omega, fun S => ?_⟩
  generalize 2 * m = n at h
  obtain ⟨T, t⟩ := exists_crests S
  suffices ∃ R', ∀ f ∈ Sec 𝕜 (region Hs R') fun z => (canon z ^ n) ^ 2, ∃ G ∈ thin 𝕜 K n,
      ∀ γ ∈ T, ∀ z ∈ crest γ, ‖f z - G (z, z)‖₊ ≤ (ℓ : ℝ≥0)⁻¹ * (canon z ^ n) ^ 2 from
    this.imp fun _ a f b => (a f b).imp fun G c => ⟨c.1, fun z m => (t z m).elim fun γ d => c.2 γ d.1 z d.2⟩
  clear t
  induction T using Finset.cons_induction with
  | empty => exact ⟨0, fun _ _ => ⟨0, zero_mem _, by simp⟩⟩
  | cons γ T _ ih =>
    obtain ⟨A, ih⟩ := ih
    obtain ⟨B, into⟩ := (Hs.isFn_smul (𝕜 := 𝕜) isFn_id γ⁻¹).exists_mapsTo R
    refine ⟨A ⊔ B, fun f ⟨ff, hf⟩ => ?_⟩
    obtain ⟨G, g, old⟩ := ih f ⟨ff, fun z m => hf z (region_mono le_sup_left m)⟩
    obtain ⟨j, fj, j0, e⟩ := exists_unit γ
    obtain ⟨fj, ij⟩ := fj 𝕜
    have fG := g.1.1
    obtain ⟨k, fk, q⟩ : ∃ k : Hs → Cl, IsFn 𝕜 k ∧ ∀ z, f z - G (z, z) = j z ^ n * j z ^ n * k (γ • z) :=
      ⟨fun z => (f (γ⁻¹ • z) - G (γ⁻¹ • z, γ⁻¹ • z)) / (j (γ⁻¹ • z) ^ n * j (γ⁻¹ • z) ^ n),
        IsFn.comp (g := fun z => (f z - G (z, z)) / (j z ^ n * j z ^ n)) (by is_fn) (by is_fn), fun z => by
          have := j0 z; simp only [inv_smul_smul]; field_simp⟩
    have tr (y z a c) : ‖j y ^ n * j z ^ n * a‖₊ ≤ c * (canon y ^ n * canon z ^ n) ↔ ‖a‖₊ ≤ c * (canon (γ • y) ^ n * canon (γ • z) ^ n) := by
      rw [← mul_le_mul_iff_right₀ (a := ‖j y ^ n * j z ^ n‖₊) (b := ‖a‖₊) (nnnorm_pos.2 (by simp [j0])), e y, e z]
      simp only [nnnorm_mul, nnnorm_pow]; ring_nf
    simp only [sq] at h hf old ⊢
    obtain ⟨H, m, keep, new⟩ := h ((fun δ => crest (δ * γ⁻¹) ∩ region Hs R) '' T) (image_subset_iff.2 fun _ _ => ⟨_, rfl⟩) k
      ⟨fk, (MulAction.surjective γ).forall.2 fun z m => by
        have := tr z z (k (γ • z)) 1
        rw [one_mul, one_mul, ← q] at this
        exact this.1 (sub_le (hf z (region_mono le_sup_right (by simpa using into m))) (g.1.2 _ trivial))⟩
      ((MulAction.surjective γ).forall.2 (by
        rintro z ⟨_, ⟨δ, a, rfl⟩, b, -⟩
        rw [← tr, ← q]; exact old δ a z (by simpa [mem_crest_mul] using b)))
    have fH := m.1.1
    have F : IsFn 𝕜 fun z : Hs × Hs => j z.1 ^ n * j z.2 ^ n * H (γ • z.1, γ • z.2) := by is_fn
    refine ⟨G + _, add_mem g ⟨⟨F, fun z _ => ?_⟩, F, fun z l => (tr ..).2 (m.2.2 _ (by simpa using l))⟩, (Finset.forall_mem_cons ..).2 ⟨fun z c => ?_, fun δ a z c => ?_⟩⟩
    · have := tr z.1 z.2 (H (γ • z.1, γ • z.2)) 1
      rw [one_mul, one_mul] at this
      exact this.2 (m.1.2 _ trivial)
    · rw [Pi.add_apply, ← sub_sub, q, ← mul_sub, tr]
      exact new _ (by simpa [mem_region_iff_height] using height_crest c)
    · rw [Pi.add_apply, ← sub_sub]
      exact sub_le (old δ a z c) ((tr ..).2 (keep _ fun r => ⟨_, ⟨δ, a, rfl⟩, by simpa [mem_crest_mul] using c, r⟩))

end SteinbergRankThree.Half.Ideals
