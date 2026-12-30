import Gln.GaussianModel.LanglandsGroup.LowPoint.Twists
import Gln.GaussianModel.LanglandsGroup.LowPoint.Basic
import Gln.GaussianModel.Foundations.Limit.Extensions
import Gln.GaussianModel.Foundations.CurveSquare.Main

namespace LanglandsGroupTheory.Low
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules Filter Topology
open GaussianFoundations.Probe (Separate loss lenDist)

variable {L D D' : Lin} [World L] [Sheaves L] [Places L] [World D] [World D'] {Z : Flow} {φ ψ β χ Ψ : Z → ℝ} {𝒰 : Ultrafilter ℕ}

variable (Z) in
noncomputable def lowPointTranslation (n : ℕ) : Z := (Z.real (n ^ 2))⁻¹

theorem tendsto_sq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop

theorem eventually_apart (p : IsProfile φ) (q : IsProfile ψ) : ∀ᶠ n in atTop, ∀ m < n, Z.shift (lowPointTranslation Z n) φ ⊓ Z.shift (lowPointTranslation Z m) ψ = 0 := by
  obtain ⟨C, h⟩ := exists_pos_le p.compact
  obtain ⟨C', k⟩ := exists_pos_le q.compact
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (C + C')] with n large m l
  ext z
  suffices φ (z * Z.real (n ^ 2)) = 0 ∨ ψ (z * Z.real (m ^ 2)) = 0 by obtain e | e := this <;> simp [Flow.shift, lowPointTranslation, e, p.nonneg, q.nonneg]
  by_contra! e
  have a := (abs_le.1 (h _ e.1)).2
  have b := (abs_le.1 (k _ e.2)).1
  have : (m : ℝ) + 1 ≤ n := mod_cast l
  rw [Z.pos_mul, Z.pos_real] at a b; nlinarith [m.cast_nonneg (α := ℝ)]

theorem composes_shift (h : Composes β χ Ψ) (u : Z) : Composes β (Z.shift u χ) (Z.shift u Ψ) := fun σ τ p q => by
  simpa only [Flow.shift, mul_assoc] using h σ _ p q

theorem excessLength_inf {V : D.Div} {N K T : D.Sub Unit} (p : 0 ≤ V) (h : excessLength V N K = 0) (k : excessLength V K T = ddeg V * exc K T) :
    excessLength V (N ⊓ T) (K ⊓ T) = 0 := by
  rw [excessLength_eq_red p] at h k ⊢
  refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun z => excess_eq_zero₂.2 ?_)
  rw [mul_right_inj' z, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq] at k
  rw [eq_of_le_of_rk_le ((red V).inf_le K T) (by rw [Spec.rk_eq]; linarith)]
  exact ((red V).inf_le N T).trans (inf_le_inf_right _ (excess_eq_zero₂.1 ((mul_eq_zero.1 h).resolve_left z)))

variable (Λ : ModelUltralimit 𝒰 (fun _ => D) (fun _ => 1) D') {δ : Ext D D'}

variable {Λ} in
theorem tendsto_excessLength {X Y} {A B : D'.Sub Unit} (h : Λ.To X A) (k : Λ.To Y B) (V) :
    Tendsto (fun n => excessLength (Λ.term n V) (X n) (Y n)) 𝒰 (𝓝 (excessLength V A B)) := by
  simpa [excessLength] using ((h.prod k).tendsto_lenAt V (.fst + .snd)).sub ((Λ.tendsto_divisorDegree V).mul k.tendsto_rk)

theorem excessLength_of_separate (diag : ∀ X : D.Sub Unit, Λ.To (fun _ => X) (δ X)) {V N} (s : Separate fun n => Λ.term (n + N) V) (X Y : D.Sub Unit) :
    excessLength V (δ X) (δ Y) = ddeg V * exc X Y := by
  refine congrFun (Continuous.ext_on (Degrees.dense.prod Degrees.dense) (f := fun p : D.Sub Unit × D.Sub Unit => excessLength V (δ p.1) (δ p.2))
    (g := fun p => ddeg V * exc p.1 p.2) (by unfold excessLength; fun_prop) (by fun_prop) fun ⟨X, Y⟩ ⟨x, y⟩ => ?_) (X, Y)
  refine (sub_eq_zero.1 (tendsto_nhds_unique (((Λ.tendsto_divisorDegree V).mul_const _).sub (tendsto_excessLength (diag X) (diag Y) V)) ?_)).symm
  refine ((tendsto_add_atTop_iff_nat N).1 ?_).mono_left Λ.le_atTop
  refine (zero_div (2 : ℝ) ▸ (s.summable x y).tendsto_atTop_zero.div_const 2).congr fun n => ?_
  simp only [loss, Probe.lenDist_eq (s.nonneg n), excessLength_eq_red (s.nonneg n), dist_eq_two_mul_excess, Spec.rk_eq]; ring

namespace Twists
variable {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] (T : Twists D c) (Λ : ModelUltralimit 𝒰 (fun _ => D) (fun _ => 1) D')
  {X : L.Sub Unit} (F : Factor c.square) {w : ℝ}

noncomputable def value (X : L.Sub Unit) : D'.Sub Unit := Λ.lim fun n => T.ext (c.tr (lowPointTranslation Z n) X)

theorem to_value (a : c.Alg X) : Λ.To (fun n => T.ext (c.tr (lowPointTranslation Z n) X)) (T.value Λ X) ∧ Neutral (T.value Λ X) := by
  have cheap ε (p : 0 < ε) : ∀ᶠ n in 𝒰, ∃ B, Bdl B ∧ dist B (T.ext (c.tr (lowPointTranslation Z n) X)) ≤ ε ∧ ht B / 1 ≤ 0 + ε := by
    obtain ⟨B, ⟨r, b⟩, near⟩ := Constants.exists_regular_subbundle_near c.bdl (c.reg_of_alg a) p
    refine Λ.le_atTop ((((Real.tendsto_exp_atTop.comp tendsto_sq).inv_tendsto_atTop.mul_const (ht B)).eventually_le_const
      (show 0 * ht B < ε by simpa)).mono fun n l => ?_)
    obtain ⟨k, e⟩ := c.bundle_translate_and_height (c.reg_le_alg r) b (lowPointTranslation Z n)
    refine ⟨_, T.ext.bdl_iff.2 k, ?_, by rw [T.ext.ht_eq k, e]; simpa [lowPointTranslation] using l⟩
    rw [Emb.dist_eq, (c.tr _).dist_eq (c.reg_le_alg r) a, dist_comm]; exact near.le
  have h := Λ.to_lim fun ε p => ⟨_, cheap ε p⟩
  obtain ⟨b, l⟩ := (Λ.ht_le_iff h).2 cheap
  exact ⟨h, b, l.antisymm (Degrees.ht_nonneg b)⟩

theorem to_K (p : IsProfile ψ) : Λ.To (fun n => T.ext (F.K (Z.shift (lowPointTranslation Z n) ψ))) (T.value Λ (F.K ψ)) :=
  (T.to_value Λ (F.alg_K ψ)).1.congr (.of_forall fun _ => congrArg _ (F.tr_K p _))

noncomputable def divisor (ψ : Z → ℝ) : D'.Div :=
  Classical.epsilon fun V => (∀ n, Λ.term n V = T.V (Z.shift (lowPointTranslation Z n) ψ)) ∧ 0 ≤ V ∧ ddeg V = mass ψ

theorem divisor_spec (b : IsBump ψ) :
    (∀ n, Λ.term n (T.divisor Λ ψ) = T.V (Z.shift (lowPointTranslation Z n) ψ)) ∧ 0 ≤ T.divisor Λ ψ ∧ ddeg (T.divisor Λ ψ) = mass ψ :=
  Classical.epsilon_spec (Λ.exists_div_of_tendsto (fun n => T.nonneg (b.shift (lowPointTranslation Z n)))
    (by simp only [div_one]; exact ((T.tendsto b).comp tendsto_sq).mono_left Λ.le_atTop))

variable {Λ} (diag : ∀ X : D.Sub Unit, Λ.To (fun _ => X) (δ X))
include diag

theorem excessLength_divisor (b : IsBump ψ) (X Y : D.Sub Unit) : excessLength (T.divisor Λ ψ) (δ X) (δ Y) = mass ψ * exc X Y := by
  obtain ⟨term, -, degree⟩ := T.divisor_spec Λ b
  obtain ⟨N, h⟩ := eventually_atTop.1 (eventually_apart b.profile b.profile)
  have apart {m n} (l : m < n) := T.inf_eq (b.shift _) (b.shift _) (h (n + N) (by omega) (m + N) (by omega))
  refine degree ▸ excessLength_of_separate Λ diag (N := N) ⟨fun n => term _ ▸ T.nonneg (b.shift _), fun m n ne => ?_⟩ X Y
  obtain l | l := ne.lt_or_gt
  · simp only [term]; rw [inf_comm, apart l, map_zero]
  · simp only [term, apart l, map_zero]

theorem rk_value (p : IsProfile ψ) (l : w ≤ F.width) : F.width * rk (T.value Λ (F.K ψ) ⊓ δ (T.ext (F.T w))) = max (w - mass ψ) 0 := by
  have := ((T.to_K Λ F p).inf (diag (T.ext (F.T w)))).tendsto_rk.const_mul F.width
  simp only [← Hom.map_inf, Emb.rk_eq, F.rk_K_T (p.shift _) l, mass_shift] at this
  exact (tendsto_const_nhds_iff.1 this).symm

theorem value_inf (p : IsProfile Ψ) (q : IsProfile β) (m : w ≤ mass Ψ + mass β) (l : w ≤ F.width) :
    T.value Λ (F.K Ψ) ⊓ δ (T.ext (F.K β)) ⊓ δ (T.ext (F.T w)) = ⊥ := by
  refine le_bot_iff.1 ((((T.to_K Λ F p).inf (diag _)).inf (diag _)).le' Λ.to_bot (Λ.le_atTop ?_))
  filter_upwards [eventually_apart p q, eventually_gt_atTop 0] with n h z
  have e : Z.shift (lowPointTranslation Z n) Ψ ⊔ β = Z.shift (lowPointTranslation Z n) Ψ + β := by
    have := h 0 z
    rw [show Z.shift (lowPointTranslation Z 0) β = β by ext; simp [Flow.shift, lowPointTranslation]] at this
    rw [← inf_add_sup, this, zero_add]
  rw [← Hom.map_inf, ← Hom.map_inf, ← F.K_sup (p.shift _) q, e, F.K_inf_T_eq_bot ((p.shift _).add q) l (by rwa [mass_add (p.shift _) q, mass_shift]),
    Lax.map_bot]

theorem vanishes {k : ℕ} {g} (copy : ∀ ψ, F.K ψ = perm g (c.kernel k ψ)) (b : IsBump β) (x : IsBump χ) (q : IsBump Ψ) (co : Composes β χ Ψ)
    (m : mass Ψ < k) (w) : excessLength (T.divisor Λ χ) (T.value Λ (F.K Ψ) ⊓ δ (T.ext (F.T w))) (δ (T.ext (F.K β)) ⊓ δ (T.ext (F.T w))) = 0 := by
  obtain ⟨term, p, degree⟩ := T.divisor_spec Λ x
  refine excessLength_inf p (tendsto_nhds_unique (tendsto_excessLength (T.to_K Λ F q.profile) (diag _) _) (tendsto_const_nhds.congr fun n => ?_))
    (by rw [T.excessLength_divisor diag x, degree, δ.excess_hom_eq])
  rw [term, ← T.fermat b (x.shift (lowPointTranslation Z n)) (q.shift _) (composes_shift co _) (by rwa [mass_shift])]
  simp only [excessLength, copy, Ext.map_perm, ← (perm g).map_prod, lenAt_perm, Emb.rk_eq]

end Twists
end LanglandsGroupTheory.Low
