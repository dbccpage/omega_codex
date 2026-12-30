import Gln.GaussianModel.MaassForms.Variety.Degree.SystemHeight

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub MeasureTheory
noncomputable section

namespace Degree

theorem integral_abs_conv {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (i : Integrable (fun x => x) μ) (j : Integrable (fun x => x) ν)
    (D E : ℝ) : ∫ x, |x - (D + E)| ∂μ ∗ ν ≤ ν.real .univ * ∫ x, |x - D| ∂μ + μ.real .univ * ∫ x, |x - E| ∂ν := by
  have a : Integrable (fun p : ℝ × ℝ => |p.1 - D|) (μ.prod ν) := (i.sub (integrable_const D)).abs.comp_fst ν
  have b : Integrable (fun p : ℝ × ℝ => |p.2 - E|) (μ.prod ν) := (j.sub (integrable_const E)).abs.comp_snd μ
  rw [Measure.conv, integral_map (by fun_prop) (by fun_prop)]
  refine (integral_mono_of_nonneg (g := fun p => |p.1 - D| + |p.2 - E|) (.of_forall fun _ => abs_nonneg _) (a.add b)
    (.of_forall fun p => by simpa only [add_sub_add_comm] using abs_add_le _ _)).trans_eq ?_
  rw [integral_add a b, integral_fun_fst fun x => |x - D|, integral_fun_snd fun x => |x - E|]; rfl

variable {L : Lin} [World L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {B B' N : L.Sub κ} {t : ℝ}

theorem degree_le {X' X : L.Sub ι} {Y' Y : L.Sub μ} (p : Adds X' X Y' Y B N) (b : IsSubbundlePair B B') (l : B' ≤ N) (u u' : ℝ) :
    ht B - ht B' ≤ (u + u') * (rk B' - rk B) + (rk Y - rk Y') * h0 X' X (-u) + (rk X - rk X') * h0 Y' Y (-u') := by
  have := p.h0_le_add u (-(u + u'))
  rw [show u + -(u + u') = -u' by ring] at this
  linarith [le_h0 p.isSubbundlePair_tensor b.2 b.3 l (-(u + u'))]

theorem h0_add_h1 (s : IsSubbundlePair B N) (D : ℝ) : h0 B N (-D) + h1 B N (-D) = ∫ x, |x - D| ∂slopes B N := by
  have i := integrable_slopes s
  rw [h0_eq_integral s, h1_eq_integral s, ← integral_add (by exact (i.add (integrable_const _)).pos_part)
    (by exact (i.neg.sub (integrable_const _)).pos_part)]
  congr; ext; grind

theorem le_ht (n : Neutral N) (s : IsSubbundlePair B N) (s' : IsSubbundlePair B' N) (g : SlopesGe 0 ⊥ B (-t)) (D : ℝ) :
    D * (rk N - rk B - exc B' B) - h1 B N (-D) - t * exc B B' ≤ ht B' := by
  rw [exc, excess_eq_rank_sub_rank_inf₂]
  linarith [slopesGe_zero.1 g _ (Bdl.inf s.1 s'.1) bot_le inf_le_left, le_h1 s (Bdl.sup s'.1 s.1) le_sup_right (sup_le s'.3 s.3) (-D), n.2,
    sup_comm B B' ▸ ht_sup_add_inf s.1 s'.1]

variable {N A B N' A' B' : L.Sub Unit} {S : Set Site}

theorem kernel_mul {L : Lin} [Tensor L] {N A N' A' : L.Sub Unit} (n : On S N) (a : On S A) (n' : On Sᶜ N') (a' : On Sᶜ A') :
    N ⊓ N' ⊓ (A ⊔ A') = N ⊓ A ⊓ N' ⊔ N ⊓ (N' ⊓ A') := by
  refine (eq_of_le_of_rk_le (by apply sup_le <;> order) ?_).symm
  have e := excess_inf_sup_of_on_compl₂ n a n' a'
  have m := rk_sup_add_inf (N ⊓ A ⊓ N') (N ⊓ (N' ⊓ A'))
  have u := (On S).inf n a
  have u' := (On Sᶜ).inf n' a'
  rw [show N ⊓ A ⊓ N' ⊓ (N ⊓ (N' ⊓ A')) = N ⊓ A ⊓ (N' ⊓ A') by order, (On.indep_compl u u').rk_inf, (On.indep_compl u n').rk_inf,
    (On.indep_compl n u').rk_inf] at m
  simp only [excess_eq_rank_sub_rank_inf₂, (On.indep_compl n n').rk_inf] at e
  linarith

theorem dist_factor {L : Lin} [Tensor L] {N A B N' A' : L.Sub Unit} (n : On S N) (a : On S A) (b : On S B) (n' : On Sᶜ N') (a' : On Sᶜ A') :
    dist (N ⊓ N' ⊓ (B ⊔ A')) (N ⊓ N' ⊓ (A ⊔ A')) ≤ dist (N ⊓ B) (N ⊓ A) * exc N' A' := by
  have key {A B : L.Sub Unit} (a : On S A) (b : On S B) : exc (N ⊓ N' ⊓ (B ⊔ A')) (N ⊓ N' ⊓ (A ⊔ A')) ≤ exc (N ⊓ B) (N ⊓ A) * exc N' A' := by
    have p {X Y Z : L.Sub Unit} : exc (X ⊓ Y) (X ⊓ Z) = exc (X ⊓ Y) Z := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, show X ⊓ Y ⊓ (X ⊓ Z) = X ⊓ Y ⊓ Z by order]
    rw [p, p, kernel_mul n b n' a', ← excess_inf_sup_of_on_compl₂ ((On S).inf n b) a n' a']
    exact (excess_sup_le₂ ..).trans (by rw [excess_eq_zero₂ (a := N ⊓ (N' ⊓ A')) |>.2 (by order), add_zero])
  simpa only [dist_eq_excess_add_excess, add_mul] using add_le_add (key a b) (key b a)

theorem dist_mul {L : Lin} [Tensor L] {N A B N' A' B' : L.Sub Unit} {η η' : ℝ} (n : On S N) (a : On S A) (b : On S B) (n' : On Sᶜ N') (a' : On Sᶜ A')
    (b' : On Sᶜ B') (l : B ≤ N) (l' : B' ≤ N') (d : dist B (N ⊓ A) ≤ η * exc N A) (d' : dist B' (N' ⊓ A') ≤ η' * exc N' A') :
    dist (B ⊓ N' ⊔ N ⊓ B') (N ⊓ N' ⊓ (A ⊔ A')) ≤ (η + η' + η * η') * exc (N ⊓ N') (A ⊔ A') := by
  have p := dist_factor n a b n' b'
  have q := dist_factor (N' := N) (A' := A) n' a' b' (by rwa [compl_compl]) (by rwa [compl_compl])
  rw [kernel_mul n b n' b', inf_eq_right.2 l, inf_eq_right.2 l'] at p
  rw [inf_comm N' N, sup_comm B', sup_comm A', inf_eq_right.2 l'] at q
  have e : exc N' B' ≤ (1 + η') * exc N' A' := by
    linarith [excess_of_ge₂ l', excess_eq_rank_sub_rank_inf₂ N' A', (abs_le.1 (abs_rk_sub_le B' (N' ⊓ A'))).1]
  rw [excess_inf_sup_of_on_compl₂ n a n' a']
  linarith [dist_triangle (B ⊓ N' ⊔ N ⊓ B') (N ⊓ N' ⊓ (A ⊔ B')) (N ⊓ N' ⊓ (A ⊔ A')), mul_le_mul d e (exc_nonneg ..) (dist_nonneg.trans d),
    mul_le_mul_of_nonneg_right d' (exc_nonneg N A)]

end Degree

namespace Height
open Degree
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {h : Height k F} {X Y K : Sys Ω} {N A : Ω.Sub Unit} {B : h.L.Sub Unit} {Λ t t' η η' : ℝ}
  {μ ν : Measure ℝ}

structure Moved (h : Height k F) (N A : Ω.Sub Unit) (B : h.L.Sub Unit) (t η : ℝ) : Prop where
  source : k N
  kernel : F A
  pos : 0 < exc N A
  subq : IsSubbundlePair B (h.emb N)
  near : dist B (h.emb N ⊓ h.emb A) ≤ η * exc N A
  margin : SlopesGe 0 ⊥ B (-t)

def HasLaw (h : Height k F) (X : Sys Ω) (t η : ℝ) (μ : Measure ℝ) : Prop := ∃ N A B, h.Moved N A B t η ∧ sys N A = X ∧ slopes B (h.emb N) = μ

theorem Moved.perm (m : h.Moved N A B t η) (g) : h.Moved (perm g N) (perm g A) (perm g B) t η := by
  refine ⟨k.perm_mem g m.1, F.perm_mem g m.2, by simpa using m.pos, ?_, ?_, by simpa using m.margin.perm (isSubbundlePair_bot m.subq.1) g⟩
  · rw [h.emb.map_perm g (h.le m.1)]; exact m.subq.perm g
  · rw [h.emb.map_perm g (h.le m.1), h.emb.map_perm g m.2, ← Hom.map_inf, Emb.dist_eq, Emb.excess_hom_eq]; exact m.near

theorem Moved.rank (m : h.Moved N A B t η) : |rk (h.emb N) - rk B - exc N A| ≤ η * exc N A := by
  refine le_trans ?_ ((abs_rk_sub_le ..).trans m.near)
  rw [← h.emb.exc_apply_apply (h.le m.1) m.2, excess_eq_rank_sub_rank_inf₂, sub_sub_sub_cancel_left, abs_sub_comm]

theorem hasLaw_sys : h.HasLaw (sys N A) t η μ ↔ ∃ B, h.Moved N A B t η ∧ slopes B (h.emb N) = μ := by
  refine ⟨fun ⟨N', A', B, m, e, s⟩ => ?_, fun ⟨B, m, s⟩ => ⟨N, A, B, m, rfl, s⟩⟩
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e
  exact ⟨_, m.perm g, by rw [h.emb.map_perm g (h.le m.1), slopes_perm g m.subq, s]⟩

namespace HasLaw
variable (x : h.HasLaw X t η μ)
include x

theorem «over» : X.Over k F := by obtain ⟨N, A, B, m, rfl, -⟩ := x; exact Sys.over_sys.2 ⟨m.1, m.2, m.3⟩
theorem finite : IsFiniteMeasure μ := by obtain ⟨N, A, B, -, -, rfl⟩ := x; infer_instance
theorem integrable : Integrable (fun x => x) μ := by obtain ⟨N, A, B, m, -, rfl⟩ := x; exact integrable_slopes m.subq
theorem mass : |μ.real .univ - X.rank| ≤ η * X.rank := by obtain ⟨N, A, B, m, rfl, rfl⟩ := x; simpa [slopes_univ m.subq] using m.rank
theorem mass_le : μ.real .univ ≤ (1 + η) * X.rank := by linarith [le_of_abs_le x.mass]
theorem error_nonneg : 0 ≤ η := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans x.mass) x.over.pos

theorem nonneg : ∀ᵐ s ∂μ, 0 ≤ s := by
  obtain ⟨N, A, B, m, -, rfl⟩ := x; exact (slopesGe_iff_ae m.subq).1 (slopesGe_neutral (h.neutral m.1) _)

theorem mono (l : t ≤ t') (e : η ≤ η') : h.HasLaw X t' η' μ := by
  obtain ⟨N, A, B, m, s⟩ := x
  exact ⟨N, A, B, { m with near := m.near.trans (mul_le_mul_of_nonneg_right e m.pos.le), margin := m.margin.mono (neg_le_neg l) }, s⟩

theorem mul (y : h.HasLaw Y t η' ν) : h.HasLaw (X * Y) t (η + η' + η * η') (μ ∗ ν) := by
  obtain ⟨N, A, B, m, rfl, rfl⟩ := x
  obtain ⟨S, s, n, a, b⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on B)))
  obtain ⟨N', A', B', m', rfl, rfl, n', a', b'⟩ :
      ∃ N A B, h.Moved N A B t η' ∧ sys N A = Y ∧ slopes B (h.emb N) = ν ∧ On Sᶜ N ∧ On Sᶜ A ∧ On Sᶜ B := by
    obtain ⟨N, A, B, m, rfl, rfl⟩ := y
    obtain ⟨T, c, n, a, b⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on B)))
    obtain ⟨g, d⟩ := Site.exists_disjoint c s
    exact ⟨_, _, _, m.perm g, sys_perm .., by rw [h.emb.map_perm g (h.le m.1), slopes_perm g m.subq], On.compl (On.image n g) d,
      On.compl (On.image a g) d, On.compl (On.image b g) d⟩
  have f := h.le m.1
  have f' := h.le m'.1
  have o := h.on f n
  have o' := h.on f' n'
  have p := adds_inf m.subq m'.subq (On.indep_compl (Class.prod _ b o) (Class.prod _ b' o'))
  refine ⟨N ⊓ N', A ⊔ A', B ⊓ h.emb N' ⊔ h.emb N ⊓ B', ⟨k.inf m.1 m'.1, Class.sup _ m.2 m'.2, ?_, ?_, ?_, ?_⟩, (sys_mul n a n' a').symm, ?_⟩
  · rw [excess_inf_sup_of_on_compl₂ n a n' a']; exact mul_pos m.pos m'.pos
  · rw [h.emb.map_inf f f']; exact p.isSubbundlePair_tensor
  · rw [← h.emb.exc_apply_apply (F.inf f f') (Class.sup _ m.2 m'.2), h.emb.map_inf f f', h.emb.map_sup m.2 m'.2]
    exact dist_mul o (h.on m.2 a) b o' (h.on m'.2 a') b' m.subq.3 m'.subq.3 (h.emb.exc_apply_apply f m.2 ▸ m.near) (h.emb.exc_apply_apply f' m'.2 ▸ m'.near)
  · have u := adds_sub_sub m.subq.1 m'.subq.2 (On.indep_compl b o')
    have v := adds_sub_sub m.subq.2 m'.subq.1 (On.indep_compl o b')
    simpa using ((u.ge m.margin (slopesGe_neutral (h.neutral m'.1) _)).mono (add_zero _).ge).sup
      ((v.ge (slopesGe_neutral (h.neutral m.1) _) m'.margin).mono (zero_add _).ge) u.isSubbundlePair_tensor v.isSubbundlePair_tensor
  · rw [h.emb.map_inf f f', p.slopes_eq]

end HasLaw

theorem hasLaw_one (h : Height k F) (t : ℝ) : h.HasLaw 1 t 0 (.dirac 0) := by
  refine ⟨⊤, ⊥, ⊥, ⟨Class.top _, Class.bot _, by simp, isSubbundlePair_bot (by simp), by simp, .self _ _ _⟩, rfl, ?_⟩
  rw [PHom.map_top]
  exact slopes_eq (isSubbundlePair_bot Bdl.top) (integrable_dirac (by simp)) fun w => by simp [h0_neutral Neutral.bot Neutral.top]

theorem exists_hasLaw (h : Height k F) (x : X.Over k F) (l : 0 ≤ Λ) : ∃ η μ, h.HasLaw X Λ η μ ∧ (∀ᵐ s ∂μ, s ≤ Λ) ∧
    ∫ s, s ∂μ = (h.tilt X Λ - Λ * η) * X.rank ∧ Λ * η ≤ 2 * (h.tilt X Λ - h.tilt X (Λ / 2)) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 x
  obtain ⟨B, b, le, -, e⟩ := exists_tiltHt l (h.neutral n) (inf_le_left (b := h.emb A))
  have s : IsSubbundlePair B (h.emb N) := ⟨b, (h.neutral n).1, le⟩
  refine ⟨dist B (h.emb N ⊓ h.emb A) / exc N A, _, ⟨N, A, B, ⟨n, a, p, s, (div_mul_cancel₀ _ p.ne').ge, slopesGe_of_tiltHt l e⟩, rfl, rfl⟩,
    (slopesLe_iff_ae s).1 (slopesLe_of_tiltHt l e _), ?_, ?_⟩
  · rw [integral_slopes s, (h.neutral n).2, h.tilt_sys (h.le n) a, ← e, Sys.rank_sys]; field_simp; ring
  · simpa only [h.tilt_sys (h.le n) a, mul_div_assoc, sub_div] using div_le_div_of_nonneg_right (dist_of_tiltHt l b e) p.le

end Height
end
end Maass
