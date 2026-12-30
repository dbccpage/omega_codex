import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.Kernels
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.Mixture

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule

variable {R 𝔾 κ : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] {p q q' : Option κ → R} {w : Option κ → ℝ} {c e γ : R} {t T C ε : ℝ}

namespace Space
variable (Y : Space R)

def rels (q : Option κ → R) (w : Option κ → ℝ) (T : ℝ) : Submodule Y.Λ Y.Amb := ⨆ k : κ, Y.im (q k) (w none + T - w k)

def reach (q : Option κ → R) (w : Option κ → ℝ) (c : R) (T : ℝ) : Submodule Y.Λ Y.Amb := Y.rels q w T ⊔ Y.im (q none * c) T

theorem reach_eq (c T) : Y.reach q w c T = ⨆ i, Y.im (i.elim (q none * c) (q ·)) (w none + T - w i) := by simp [iSup_option, reach, rels, sup_comm]

theorem reach_le (m : ∀ i, q i ∈ sec R (w i)) (h : c ∈ consts R) (T) : Y.reach q w c T ≤ Y.Γ (w none + T) :=
  sup_le (iSup_le fun k => by simpa using Y.im_le (m k) (w none + T - w k)) (Y.im_le (mul_const_mem (m none) h) T)

theorem exists_corner [Finite κ] (h : Mixture 𝔾 p q) (h' : Mixture 𝔾 p q') (x : c ∈ consts R) (y : γ ∈ consts R) (e : R) : ∃ Q, Mixture 𝔾 p Q ∧ ∃ c' ∈ consts R, ∀ T,
    Y.G (Y.reach q w (c * e) T ⊔ Y.times (q none * (γ * e)) (Y.Γ T ⊓ (Y.rels q' w T).comap (Y.act (q' none * (c * e))))) ⊥ + Y.G (Y.reach q' w (c * e) T) ⊥ ≤
      2 * Y.G (Y.reach Q w (c' * e) T) ⊥ := by
  obtain ⟨E, u, k⟩ := exists_pair (Set.toFinite (Set.range q ∪ .range q' ∪ {c * e, γ * e})).countable
  have a (i) : Passes E (q i) := k _ (by simp)
  have b (i) : Passes E (q' i) := k _ (by simp)
  have pc : Passes E (c * e) := k _ (by simp)
  have pγ : Passes E (γ * e) := k _ (by simp)
  refine ⟨_, h.mix h' u a b, c + E 0 1 * γ, add_mem x (mul_mem (u.const ..) y), fun T => ?_⟩
  rw [add_mul, mul_assoc _ γ]
  generalize c * e = c, γ * e = γ at pc pγ
  have kept {q : Option κ → R} (a : ∀ i, Passes E (q i)) : Y.Kept E (Y.rels q w T) := .iSup fun i => (Y.kept_Γ u _).times (a i)
  generalize eq : Y.reach (fun i => E 0 0 * q i + E 1 1 * q' i) w (c + E 0 1 * γ) T = W
  have rel (i j) (k : κ) : Y.im ((E 0 0 * q k + E 1 1 * q' k) * E i j) (w none + T - w k) ≤ W :=
    eq ▸ le_sup_of_le_left (le_iSup_of_le k (Y.im_mul_const_le _ (u.const i j) _))
  have gen (i j) : Y.im ((E 0 0 * q none + E 1 1 * q' none) * (c + E 0 1 * γ) * E i j) T ≤ W := eq ▸ le_sup_of_le_right (Y.im_mul_const_le _ (u.const i j) _)
  have left {s} (a : Passes E s) (i j x) : s * (E i j * x) = E i j * (s * x) := Commute.left_comm (a i j) x
  simp only [add_mul, mul_add, mul_assoc, a _ _ _, b _ _ _, pc _ _, pγ _ _, left (a _), left (b _), u.mul'] at rel
  simp only [add_mul, mul_add, mul_assoc, pc _ _, pγ _ _, left (a _), left (b _)] at gen
  simp only [u.mul'] at gen
  have rel' (j) : Y.times (E 1 j) (Y.rels q' w T) ≤ W := by simpa [rels, times_iSup, ← times_mul] using rel 1 j
  refine Y.triangular u (((kept a).sup ((Y.kept_Γ u _).times ((a _).mul pc))).sup (((Y.kept_Γ u _).inf ((kept b).comap ((b _).mul pc))).times ((a _).mul pγ)))
    ((kept b).sup ((Y.kept_Γ u _).times ((b _).mul pc))) ?_ ?_ <;> simp only [reach, times_sup, sup_le_iff, ← times_mul]
  · refine ⟨⟨by simpa [rels, times_iSup, ← times_mul] using rel 0 0, by simpa using gen 0 0⟩, Y.times_le.2 fun ξ m => ?_⟩
    simpa [add_smul, mul_smul, u.mul'] using sub_mem (gen 1 0 ⟨ξ, m.1, rfl⟩) (rel' 0 ⟨_, m.2, rfl⟩)
  · refine ⟨by simpa [← times_mul, u.mul] using Y.times_mono (s := E 1 1) (rel' 1), by simpa [← times_mul, mul_add, u.mul'] using Y.times_mono (s := E 1 1) (gen 1 1)⟩

end Space

variable [Fintype κ] {Y : Geometry R}

theorem exists_mixture (sym : Y.Symmetric 𝔾) (strong : Y.Strong 𝔾) (hom : Y.Uniform 𝔾 C) (mem : ∀ i, p i ∈ sec R (w i)) (const : e ∈ consts R) (idem : e * e = e)
    (pos : 0 < t) {S : Finset ℝ} (le : ∀ T ∈ S, C * t ≤ T) (count : (Y.G (Y.im (p none) t) (Y.rels p w t)).toReal < Y.len (Y.im e t)) (pε : 0 < ε) :
    ∃ q, Mixture 𝔾 p q ∧ ∃ c ∈ consts R, ∀ T ∈ S, Y.G (Y.im (q none) T) (Y.reach q w (c * e) T) ≤ .ofReal ε := by
  obtain ⟨ρ, pρ, ρε, gap⟩ : ∃ ρ > 0, ρ < ε / 2 ∧ ρ * Y.len (Y.Γ t) < Y.len (Y.im e t) - (Y.G (Y.im (p none) t) (Y.rels p w t)).toReal :=
    ((eventually_lt_nhds (half_pos pε)).and ((Continuous.tendsto (by fun_prop) 0).eventually_lt_const (by simpa))).exists_gt
  choose! N gen using fun T m => hom (t := T - t) pos ((le T m).trans (by simp)) pρ
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt (half_pos pε) (S.sup N : ℕ)
  let P := {x : (Option κ → R) × R // Mixture 𝔾 p x.1 ∧ x.2 ∈ consts R}
  let ℓ (x : P) := ∑ T ∈ S, Y.len (Y.reach x.1.1 w (x.1.2 * e) T)
  have : Nonempty P := ⟨(_, 0), .base 1, zero_mem _⟩
  have sub {q c} (h : Mixture 𝔾 p q) (x : c ∈ consts R) := Y.reach_le (h.mem sym mem) (mul_mem x const)
  have bdd : BddAbove (.range ℓ) := ⟨_, Set.forall_mem_range.2 fun x => Finset.sum_le_sum fun T _ => Y.len_mono (sub x.2.1 x.2.2 T) le_rfl⟩
  obtain ⟨⟨⟨q, c⟩, h, x⟩, best⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ x, ℓ x) (half_pos pη))
  dsimp only at h x
  refine ⟨q, h, c, x, fun T m => ?_⟩
  have mq := h.mem sym mem
  obtain ⟨τ, sτ, b, sb, eq, big⟩ := exists_preimage strong const (q none * c) (fun k : κ => q k) (fun k => w none + t - w k) t
  have same : (Y.G (Y.im (q none) t) (Y.rels q w t)).toReal = (Y.G (Y.im (p none) t) (Y.rels p w t)).toReal := by
    have this {q : Option κ → R} (m : ∀ i, q i ∈ sec R (w i)) := Y.len_sup (le_sup_left.trans (Y.reach_le m const t)) (Y.im_le (m none) t)
    have a : Y.len (Y.rels q w t ⊔ Y.im (q none) t) = Y.len (Y.rels p w t ⊔ Y.im (p none) t) := by
      simpa [iSup_option, Space.rels, sup_comm] using h.len_eq sym strong mem (w none + t)
    have b : Y.len (Y.rels q w t) = Y.len (Y.rels p w t) := (h.comp some).len_eq sym strong (fun k => mem k) _
    linarith [this mem, this mq]
  have sσ := const_mul_mem const sτ
  obtain ⟨g, γ, gen⟩ := gen T m _ sσ <| (lt_of_mul_lt_mul_right (gap.trans_le (big.trans' (sub_le_sub_left (same ▸ ENNReal.toReal_mono (Y.ne_top (Y.im_le (mq none) t))
    (Y.G.mono_left ((Y.im_mul_const_le _ const t).trans (Y.im_mul_const_le _ x t)))) _))) (Y.len_nonneg _)).le
  have each (g : 𝔾) (γ : consts R) : Y.G (Y.times (q none) (Y.im (γ * g • (e * τ)) (T - t))) (Y.reach q w (c * e) T) ≤ .ofReal η := by
    obtain ⟨Q, hQ, c', x', block⟩ := Y.exists_corner (w := w) h (h.smul sym g) x γ.2 e
    have le (T A) : Y.times (q none * (γ * e)) (Y.Γ T ⊓ A) ≤ _ := (Y.times_mono inf_le_left).trans (Y.im_le (mul_const_mem (mq none) (mul_mem γ.2 const)) T)
    have gain (T) : (Y.G (Y.times (q none * (γ * e)) (Y.Γ T ⊓ (Y.rels (g • q) w T).comap (Y.act ((g • q) none * (c * e))))) (Y.reach q w (c * e) T)).toReal ≤
        2 * (Y.len (Y.reach Q w (c' * e) T) - Y.len (Y.reach q w (c * e) T)) := by
      have a := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (Y.ne_top (sub hQ x' T))) (block T)
      rw [ENNReal.toReal_add (Y.ne_top (sup_le (sub h x T) (le T _))) (Y.ne_top (sub (h.smul sym g) x T)), ENNReal.toReal_mul, ENNReal.toReal_ofNat] at a
      simp only [← Space.len.eq_1, Y.len_sup (sub h x T) (le T _)] at a
      have : Y.len (Y.reach (g • q) w (c * e) T) = Y.len (Y.reach q w (c * e) T) := by
        rw [Y.reach_eq, Y.reach_eq, ← strong.len g (s := fun i : Option κ => i.elim (q none * (c * e)) (q ·)) _ (Option.rec (mul_const_mem (mq _) (mul_mem x const)) (mq ·))]
        congr! 4 with (_ | k); simp [sym.const g x, sym.const g const]
      linarith
    refine le_trans (Y.G.mono_left ?_) ((ENNReal.le_ofReal_iff_toReal_le (Y.ne_top (le T _)) pη.le).2 ((gain T).trans <|
      (Finset.single_le_sum (fun T _ => ENNReal.toReal_nonneg.trans (gain T)) m).trans ?_))
    · rintro _ ⟨_, ⟨ξ, mξ, rfl⟩, rfl⟩
      have fix : e * g • (e * τ) = g • (e * τ) := by rw [smul_mul', sym.const g const, ← mul_assoc, idem]
      refine ⟨(g • (e * τ)) • ξ, ⟨add_sub_cancel t T ▸ Y.smul_mem (sym.sec g sσ) mξ, ?_⟩, by simp only [DistribSMul.toLinearMap_apply, ← mul_smul, mul_assoc, fix]⟩
      have : (g • q) none * (c * e) * g • (e * τ) = ∑ k : κ, g • q k * g • b k := by
        simp only [← smul_mul', ← Finset.smul_sum, ← eq, mul_assoc, fix]; rw [smul_mul' g (q none), smul_mul' g c, sym.const g x]; rfl
      change ((g • q) none * (c * e)) • (g • (e * τ)) • ξ ∈ Y.rels (g • q) w T
      rw [← mul_smul, this, Finset.sum_smul]
      exact sum_mem fun k _ => mem_iSup_of_mem k ⟨_, by rw [SetLike.mem_coe]; convert Y.smul_mem (sym.sec g (sb k)) mξ using 2; ring, (mul_smul ..).symm⟩
    · rw [← Finset.mul_sum, Finset.sum_sub_distrib]; linarith [le_ciSup bdd ⟨(Q, c'), hQ, x'⟩]
  grw [Y.G.triangle _ (Y.times (q none) (⨆ i, Y.im (γ i * g i • (e * τ)) (T - t))), ← add_halves ε, ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [add_sub_cancel] at gen
  refine add_le_add ((Y.G.map_le ..).trans (gen.trans (ENNReal.ofReal_le_ofReal ρε.le))) ?_
  grw [Y.times_iSup, Y.G.iSup_le_sum, Finset.sum_le_card_nsmul _ _ _ fun i _ => each (g i) (γ i), ← ENNReal.ofReal_nsmul, ← small, ← Finset.le_sup (f := N) m]
  simp

end FormsAsCovers.Blur
