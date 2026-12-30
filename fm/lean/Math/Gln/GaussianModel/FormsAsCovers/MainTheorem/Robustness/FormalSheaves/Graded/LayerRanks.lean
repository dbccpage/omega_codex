import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.TranslatePresentation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.MovingRows

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Grading
open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer hiding lies_inv
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {Λ R₂ K : Type} [Ring Λ] [OpField R₂] [OpField K] {d k : ℕ} [NeZero d] {X : Polarised K Unit d} {G : Gauge Λ} {a b t T u : ℚ} (M : Presentation X.Lim Λ k) (μ : ScaledLengthModel X)
  (𝓢 : Graded (ℚ × ℚ) R₂) (Φ : ℚ × ℚ → ℚ × ℚ → R₂ → X.Lim) (φ : ℚ × ℚ → ℚ × ℚ → R₂ → consts X.Lim) {x : X.Lim → R₂} {θ : X.Lim} {E : Set ((ℚ × ℚ) × R₂)} {D : ℚ × ℚ}
set_option maxHeartbeats 800000

structure Flattens : Prop where
  rep : IsRep 𝓢 φ
  mem {a b : ℚ × ℚ} {f : R₂} : f ∈ 𝓢.sec (b - a) → Φ a b f ∈ μ.𝓡.sec (b.1 - a.1)
  eq {D : ℚ × ℚ} {f : R₂} (t T : ℚ) : f ∈ 𝓢.sec D → φ ((t, T) - D) (t, T) f = μ.π (t - D.1) t (moveHom berth (Φ ((0, T) - D) (0, T) f))

variable (x a θ E) in
structure HasBlur : Prop where
  gen : x θ ∈ 𝓢.sec (0, a)
  rel (r i : Fin k) : moveHom relationSites (x (M.q r i)) ∈ 𝓢.sec (0, M.deg r)
  finite : E.Finite
  eqs : ∀ p ∈ E, p ∈ 𝓢.all ∧ 0 ≤ p.1.1

variable (x a θ T E) in
def kernel (t : ℚ) : Submodule Λ M.W :=
  (line M μ.π (Formal.blur x Φ M a θ T E).rel t).comap (M.const (μ.π t t (od (moveHom paritySiteEmbedding (moveHom berth (Φ ((0, T + a) - (0, a)) (0, T + a) (x θ)))))))

variable {M μ 𝓢 Φ φ}

theorem zero_le_len (P : Formal X.Lim k) : 0 ≤ P.len M G t :=
  Real.sInf_nonneg fun _ (h : ∀ᶠ _ in scaledLengthModels X, _) => let ⟨μ, l⟩ := h.exists; (div_nonneg ENNReal.toReal_nonneg μ.pos.le).trans l

theorem HasBlur.insert (h : HasBlur a M 𝓢 x θ E) {p} (m : p ∈ 𝓢.all) (pos : 0 ≤ p.1.1) : HasBlur a M 𝓢 x θ (insert p E) :=
  ⟨h.1, h.2, h.3.insert p, forall_mem_insert.2 ⟨⟨m, pos⟩, h.4⟩⟩

theorem blur_in (h : HasBlur a M 𝓢 x θ E) {𝓡} (full : HasConsts 𝓡) (mem : ∀ {a b f}, f ∈ 𝓢.sec (b - a) → Φ a b f ∈ 𝓡.sec (b.1 - a.1)) :
    ∀ y ∈ (Formal.blur x Φ M a θ T E).gen ∪ (Formal.blur x Φ M a θ T E).rel, 0 ≤ y.deg ∧ y.In 𝓡 := by
  have key {src D} {f : Fin k → R₂} (m : ∀ i, f i ∈ 𝓢.sec D) : (Row.direct Φ (T + a) src D f).In 𝓡 := fun _ i =>
    full.move _ (full.move _ (by simpa using mem (Graded.mem_sub (p := (D, _)) (m i) (0, T + a))))
  rintro _ (rfl | ⟨r, rfl⟩ | ⟨p, m, rfl⟩)
  exacts [⟨le_rfl, key fun _ => h.gen⟩, ⟨le_rfl, key (h.rel r)⟩, ⟨add_nonneg le_rfl (h.eqs p m).2, key fun _ => 𝓢.mul_mem h.gen (h.eqs p m).1⟩]

theorem blur_fits (h : HasBlur a M 𝓢 x θ E) (mem : ∀ {a b f}, f ∈ 𝓢.sec (b - a) → Φ a b f ∈ (sections _).sec (b.1 - a.1)) (p : 0 ≤ u) :
    (Formal.blur x Φ M a θ T E).Fits (sections _) u :=
  ⟨(finite_singleton _).union ((finite_range _).union (h.finite.image _)), blur_in h (fun _ m => by simpa [sections] using const_mem m) mem _,
    by rintro _ rfl; exact Set.mem_of_eq_of_mem (add_zero 0) ⟨le_rfl, p⟩⟩

namespace Flattens
variable [NeZero k] (f : Flattens μ 𝓢 Φ φ) (h : HasBlur a M 𝓢 x θ E)
include f

omit [NeZero k] in
theorem const_eq {s} (m : s ∈ 𝓢.sec D) (t T) : M.const (μ.π (t - D.1) t (od (moveHom paritySiteEmbedding (moveHom berth (Φ ((0, T) - D) (0, T) s))))) = constAction M (φ ((t, T) - D) (t, T) s) := by
  rw [f.eq t T m, constAction_eq μ (μ.full.move _ (by simpa using f.mem (Graded.mem_sub (p := (D, _)) m (0, T))))]

include h

theorem le_kernel : colon (constAction M) φ ((0, a), x θ) (fun D => ⨆ r, rowOf (constAction M) φ (0, M.deg r) (fun i => moveHom relationSites (x (M.q r i))) (fun _ => coeffs M r) D) (t, T) ⊔
    prods (constAction M) φ E ⊤ (t, T) ≤ kernel a T M μ Φ x θ E t := by
  have eq := f.const_eq (M := M) h.gen t (T + a)
  rw [sub_zero, show (t, T + a) - (0, a) = (t, T) by simp] at eq
  rw [kernel, eq, colon, Prod.mk_add_mk, add_zero]
  refine sup_le (Submodule.comap_mono (iSup_le fun r => le_iSup₂_of_le _ (.inl ⟨r, rfl⟩) (le_of_eq (congrArg (Submodule.map · _) ?_)))) (prods_le.2 fun p m ξ _ => ?_)
  · exact Finset.sum_congr rfl fun i _ => congrArg (· ∘ₗ _) (f.const_eq (h.rel r i) ..).symm
  refine Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (.inr ⟨p, m, rfl⟩) ⟨Pi.single 0 ξ, trivial, ?_⟩)
  dsimp only; rw [lin_apply, ← map_sum, Fintype.sum_pi_single', f.const_eq (𝓢.mul_mem h.gen (h.eqs p m).1), act_mul f.rep (by simpa using h.gen) (Graded.mem_sub (h.eqs p m).1 _), ← sub_sub]
  simp

theorem len_eq (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (l : t ≤ μ.τ) : .ofReal (μ.ν * (Formal.blur x Φ M a θ T E).len M G t) = G ⊤ (kernel a T M μ Φ x θ E t) := by
  refine (Formal.gauge_eq fin (blur_fits h (Graded.mem_of_le μ.is.le <| f.mem ·) le_rfl).finite.countable μ (blur_in h μ.full f.mem · · |>.2) ((sub_zero t).trans_le l)).symm.trans ?_
  unfold kernel Formal.blur; dsimp only
  rw [spans_line, spans_line, G.map_eq fun _ _ e => congrFun e (), line_plain, G.map_left, sub_zero, sub_zero]

end Flattens

theorem exists_source [NeZero k] {𝓓 σ} (h : IsBracket M G 𝓓 u σ) (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (i) (g : X.Lim → X.Lim) (c : (consts X.Lim)ˣ) {e : Fin k → ℚ} {N : Fin k → X.Lim}
    {top K ϑ s} {m ζ : ℝ≥0}
    (size : ∀ r, .ofReal X.tower.v⁻¹ * G (coeffs M r) ⊥ ≤ m) (mD : ∀ r, M.deg r ∈ Icc 0 b) (ma : a ∈ Icc 0 b) (lu : 3 * b ≤ u) (mt : ∀ t ∈ 𝓓, t ∈ Icc (3 * b) top)
    (slim : ∀ r : Fin k, IsSlim X.geometry.toSpace b top ζ (e r) ∧ N r ∈ μ.𝓡.sec (e r) ∧ IsUnit (N r : X.Lim)) (mq : ∀ r i, g (M.q r i) ∈ μ.𝓡.sec (M.deg r)) (mθ : g θ ∈ μ.𝓡.sec a)
    (ms : s ∈ μ.𝓡.sec (K - a)) (eq : ϑ = g θ * s) (cθ : IsScalar (g θ)) (cϑ : IsScalar ϑ) :
    ∃ A C, (Formal.mk (2 * b) A C).Fits (sections _) u ∧ (∀ x ∈ A ∪ C, Row.In x μ.𝓡) ∧
      rank M G 𝓓 (σ i) ⟨2 * b, A, C⟩ ≤ rank M G 𝓓 (σ i) (((Formal.image M a θ).along g).twist (2 * b + a)) + 2 * (𝓓.card * (m * (k * ζ))) ∧
      prods (constAction M) (evens μ.π) {(K, ϑ)} ⊤ ≤ line M μ.π A ∧ line M μ.π C ≤ rel (constAction M) μ.π (fun r => M.deg r + e r) (fun r i => od c.1.1 * g (M.q r i) * od (N r)) (coeffs M) := by
  have secs {a s} (m : s ∈ μ.𝓡.sec a) := Graded.mem_of_le μ.is.le m
  have pD (r) := And.intro (mD r).1 (slim r).1.low.1
  have mem (r i) : od c.1.1 * g (M.q r i) * od (N r) ∈ μ.𝓡.sec ((M.deg + e) r) :=
    μ.𝓡.mul_mem (zero_add (M.deg r) ▸ μ.𝓡.mul_mem (μ.full _ (moveConsts odd c.1).2) (mq r i)) (μ.full.move odd (slim r).2.1)
  obtain ⟨fits, le⟩ := rank_source (w := 2 * b) fin h i c pD (secs <| mq · ·) (fun r => secs (slim r).2.1) ma.1 (secs mθ) cθ (by constructor <;> linarith [ma.1, ma.2])
  refine ⟨_, _, fits, by rintro _ (rfl | ⟨r, rfl⟩) _ i; exacts [mθ, μ.full.move _ (mem r i)], le.trans (add_le_add (le_of_eq (congrArg _ ?_)) (mul_le_mul_of_nonneg_left
    ((Finset.sum_le_card_nsmul _ _ _ fun t i => len_narrow_rows fin pD (secs <| mq · ·) (fun r => secs (slim r).2.1) size fun r =>
      (slim r).1.onto _ ?_ _ (secs (slim r).2.1) (slim r).2.2).trans_eq (nsmul_eq_mul ..)) zero_le_two)), prods_line μ mθ ms eq cϑ, (line_constAction μ mem).le⟩
  · rw [Formal.image, along_plain]; simp [Formal.twist]
  · constructor <;> linarith [(mt t i).1, (mt t i).2, (mD r).1, (mD r).2]

end FormsAsCovers.Summit.Robustness.Grading
