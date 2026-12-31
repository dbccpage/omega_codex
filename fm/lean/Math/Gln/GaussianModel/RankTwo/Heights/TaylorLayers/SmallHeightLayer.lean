import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.RankOneConstant
import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.ThinDiagonal
import Gln.GaussianModel.RankTwo.Square.Margins.Basic
import Gln.GaussianModel.RankTwo.Square.FarImages.LocalImages
import Gln.GaussianModel.RankTwo.Square.Margins.SmoothProfiles
import Gln.GaussianModel.RankTwo.Square.Kernels.TriangleRule
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace RankTwoForms.Heights.Thick
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology Square Maass Real
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {ι : Type} [Finite ι] {S : Set Site} {U : L.Sub ι} {P : SubField L}
  {χ φ g : Posn → ℝ} {ε η δ τ C R M H : ℝ} (F : Q.Factor)

section
variable (margin : ∀ {M φ}, Gentle (R + 1) M φ → Q.Margin φ (C * M) (C * M)) (c : Gentle R M χ) (w : C * M < F.width)
include margin c w

theorem exists_generators {G : Q.Factor} (d : Disjoint F.sites G.sites) (same : G.width = F.width) (e : 0 < ε) :
    ∃ ψ, ∀ᶠ α in thin, F.D G ψ ≤ F.K χ ⊔ G.K α ∧ (rk (F.K χ) - ε) * (1 - rk (G.K α)) ≤ exc (F.D G ψ) (G.K α) := by
  have g : Gentle (R + 1) _ (plateau (-R) R 1) := gentle_plateau one_pos (by linarith) le_rfl
  have v := F.width_pos
  obtain ⟨η, pos, wide, small⟩ := (((Continuous.tendsto' (f := fun η => C * (M + η * 1⁻¹ ^ 2)) (by fun_prop) 0 _ (by simp)).eventually_lt_const w).and
    ((Continuous.tendsto' (f := fun η => η * mass (plateau (-R) R 1)) (by fun_prop) 0 _ (by simp)).eventually_le_const (mul_pos v e))).exists_gt
  have gentle := (c.widen (by linarith)).add (g.smul pos.le)
  have sum := mass_add c.profile (g.profile.smul pos.le)
  set ψ := χ + η • plateau (-R) R 1
  have m := margin gentle
  refine ⟨ψ, ?_⟩
  filter_upwards [Factor.leading d.symm c.profile.adj (by have := c.continuous; unfold adj; fun_prop) gentle.isOpen.adj fun σ i => by
    have : (-σ).1 ∈ Set.Icc (-R) R := closure_minimal (t := (fun σ : Posn => (-σ).1) ⁻¹' Set.Icc (-R) R) (fun σ n => abs_le.1 (c.near (right_ne_zero_of_mul n)))
      (isClosed_Icc.preimage continuous_neg.fst) i
    simpa [adj, ψ, plateau_eq_one one_pos this, exp_pos], eventually_thin one_pos, eventually_mass_le (sub_pos.2 wide), eventually_mass_le v] with α lead t l l'
  refine ⟨by simpa [← Factor.D_symm d gentle.isOpen, sup_comm] using lead 0 0 0 0 .zero .zero, ?_⟩
  have := m.uniform wide.le le_rfl d le_rfl 0 α .zero t.1 (by rwa [mass_zero, zero_add, same])
  simp only [Factor.T_width, Factor.K_zero, pow_unit, inf_top_eq, zero_add, zero_mul, abs_nonpos_iff, sub_eq_zero] at this
  rw [G.corank_kernel_eq_mass_div_width t.1 (by linarith), ← mul_div_assoc, div_le_iff₀' G.width_pos, this]
  refine mul_le_mul_of_nonneg_right (le_of_mul_le_mul_left ?_ v) t.pos.le
  rw [mass_smul] at sum
  linarith [F.rk_K gentle.profile (m.mass_le.trans wide.le), F.rk_K c.profile ((margin (c.widen (by linarith))).mass_le.trans w.le)]

theorem exists_spectator [HasCopies L] (k : Θ.field ≤ P) (f : Q.Tame φ) (lt : F.K φ < F.K χ) (cS : S.Countable) (dS : Disjoint S F.sites) (e : 0 < ε) (e' : ε < 1) :
    ∃ s : Spectator P F.sites (F.K φ) (F.K χ) ε F.width, s.T.Countable ∧ Disjoint S s.T ∧ Disjoint S s.c.new := by
  obtain ⟨G, same, d⟩ : ∃ G : Q.Factor, G.width = F.width ∧ Disjoint (F.sites ∪ S) G.sites :=
    (Site.exists_disjoint F.countable (F.countable.union cS)).elim fun g d => ⟨F.copy g, rfl, d⟩
  obtain ⟨d, d'⟩ := Set.disjoint_union_left.1 d
  have m : 0 < exc (F.K χ) (F.K φ) := by rw [excess_of_ge₂ lt.le]; exact sub_pos.2 (rk_strictMono lt)
  obtain ⟨ψ, h⟩ := exists_generators F margin c w d same (mul_pos e m)
  obtain ⟨α, a, le, rank⟩ := ((eventually_isDiagonal Q G.width_pos).and (diagonals_le Q h)).exists
  have cork := G.corank_kernel_eq_mass_div_width a.toProfile a.small; have v := G.width_pos
  have b : 0 < 1 - rk (G.K α) := cork ▸ div_pos a.pos v
  have rich := Integers.rich (le_refl (constants L))
  obtain ⟨N, T, n, l, z, r, cT, dT, dT', o⟩ : ∃ (N : _) (T : Set Site), Neutral N ∧ N ≤ F.D G ψ ∧ (F.K φ ⊔ G.K α) ⊓ N = ⊥ ∧ rk N = exc (F.D G ψ) (F.K φ ⊔ G.K α) ∧
      T.Countable ∧ Disjoint (F.sites ∪ G.sites) T ∧ Disjoint S T ∧ On (F.sites ∪ G.sites ∪ T) N := by
    obtain ⟨N, n, l, z, -, r⟩ := rich.exists_compl_in (exchangeable_of_constants_le le_rfl (F.K φ ⊔ G.K α)) (F.neutral_D G ψ)
    obtain ⟨g, T, fix, h⟩ := exists_perm_fresh (F.countable.union G.countable) cS N
    refine ⟨_, T, (constants L).perm_mem g n, On.fixed (F.on_D G ψ) fix ▸ (perm g).mono l, ?_, by simpa, h⟩
    simpa only [Hom.map_inf, Hom.map_sup, Lax.map_bot, On.fixed (On.inl (F.on_K φ)) fix, On.fixed (On.inr (G.on_K α)) fix] using congr(perm g $z)
  have big : (1 - ε) * (exc (F.K χ) (F.K φ) * (1 - rk (G.K α))) ≤ rk N := by
    have := excess_triangle₄ (F.D G ψ) (F.K φ ⊔ G.K α) (G.K α)
    rw [excess_of_ge₂ (le_sup_right (a := F.K φ)), (On.indep (F.on_K φ) (G.on_K α) d).rk_sup] at this
    rw [excess_of_ge₂ lt.le] at rank ⊢; linarith
  rw [Set.union_assoc] at o
  obtain ⟨k', i, new⟩ := rich.exists_cancel (exchangeable_of_constants_le le_rfl ⊥) n
    (bot_lt_iff_ne_bot.2 (mt rk_eq_zero.2 ((mul_pos (sub_pos.2 e') (mul_pos m b)).trans_le big).ne')) (F.countable.union (G.countable.union cT)) (On _).bot o cS
  refine ⟨⟨G.sites ∪ T, G.K α, N, d.union_right (dT.mono_left Set.subset_union_left), lt, ⟨F.on_K _, F.on_K _, On.inl (G.on_K _)⟩,
    ⟨F.bundle_K f, F.bundle_K (margin (c.widen (by linarith))).tame, G.bundle_K a.tame⟩, P.sup (k (F.K_mem _)) (k (G.K_mem _)), fun _ _ _ n => k (Θ.neutral_mem n), ?_, n, k', i,
    l.trans le, by rwa [inf_comm], big⟩, G.countable.union cT, d'.union_right dT', new.symm⟩
  grw [G.ht_K_le a.tame, a.E_le, ← mass_adj, a.adj_eq, cork, ← same]; field_simp; linarith

end

variable (margin : ∀ τ ≥ 0, Q.Margin (τ • g) (C * τ) (C * τ)) (energy : √(Q.E g) ≤ C) (p : 0 < δ) (l : δ ≤ H) (w : 3 * (C * H) ≤ F.width)
  (f : Q.Tame φ) (le : φ ≤ δ • g) (small : √(Q.E φ) ≤ C * δ)
include margin energy p l w f le small

theorem ht_K_add_le (n : 0 ≤ τ) (b : τ ≤ H) : ht (F.K (τ • g + φ)) ≤ ht (F.K (τ • g)) + 2 * C * δ := by
  have c := (sqrt_nonneg _).trans energy; have v := F.width_pos; have m := margin τ n; have d := margin δ p.le
  have tame : Q.Tame g := by simpa using (margin 1 zero_le_one).tame
  have m₁ : mass (τ • g) ≤ C * H := by grw [m.mass_le, b]
  have m₂ : mass φ ≤ C * H := by grw [mass_mono f.profile d.tame.profile le, d.mass_le, l]
  have m₃ := (comass_mono f.profile d.tame.profile le).trans d.comass_le
  have sum := mass_add m.tame.profile f.profile
  have h₁ := F.ht_K (m.tame.add f) (by linarith); have h₂ := F.ht_K m.tame (by linarith)
  rw [sum, comass_add m.tame.profile f.profile] at h₁
  have e : √(Q.E (τ • g)) ≤ H * C := by grw [tame.E_smul n, sqrt_mul (sq_nonneg _), sqrt_sq n, energy, b]
  have hH := n.trans b
  have h₃ : Q.E (τ • g + φ) ≤ Q.E (τ • g) + C * δ * (3 * (C * H)) := by
    grw [(sqrt_le_iff.1 (m.tame.sqrt_E_add f)).2, add_sq, sq_sqrt m.tame.E_nonneg, e, small]
    linear_combination C ^ 2 * δ * l
  grw [w] at h₃
  have := m.tame.profile.mass_nonneg; have := m.tame.profile.comass_nonneg; have := f.profile.mass_nonneg; have := f.profile.comass_nonneg
  refine le_of_mul_le_mul_left ?_ v
  linear_combination h₁ - h₂ + h₃ + F.width * m₃ + (by positivity : 0 ≤ mass φ * comass (τ • g) + (mass (τ • g) + mass φ) * comass φ)

theorem exists_low_layer (u : Bdl U) : ∃ τ ∈ Set.Icc 0 H,
    ht (U ⊓ (F.K (τ • g)).pow ι ⊔ (F.K (τ • g + φ)).pow ι) - ht ((F.K (τ • g)).pow ι) ≤ (ht U / H + 5 * Nat.card ι * C) * δ := by
  have hH := p.trans_le l; have c := (sqrt_nonneg _).trans energy; have d := margin δ p.le
  obtain ⟨j, i, h⟩ := Finset.exists_le_of_sum_le (s := .range ⌈H / δ⌉₊) (g := fun _ => ht U / H * δ)
    (f := fun j : ℕ => ht (U ⊓ (F.K ((j * δ) • g)).pow ι) - ht (U ⊓ (F.K (((j + 1 : ℕ) * δ) • g)).pow ι)) (by simpa using div_pos hH p) <| by
    have := ht_nonneg u
    grw [Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ht_nonneg (Bdl.inf u (Bdl.pow (F.bundle_K (margin (⌈H / δ⌉₊ * δ) (by positivity)).tame))),
      ← Nat.le_ceil]
    simp; field_simp; rfl
  have n : 0 ≤ j * δ := by positivity
  have b : j * δ ≤ H := (le_div_iff₀ p).1 (Nat.lt_ceil.1 (Finset.mem_range.1 i)).le
  rw [Nat.cast_succ, add_one_mul, add_smul] at h
  generalize j * δ = τ at *
  have m := margin τ n
  have tame : Q.Tame g := by simpa using (margin 1 zero_le_one).tame
  have h₁ := ht_K_add_le F margin energy p l w f le small n b
  have h₂ := ht_K_add_le F margin energy p l w d.tame le_rfl (by grw [tame.E_smul p.le, sqrt_mul (sq_nonneg _), sqrt_sq p.le, energy, mul_comm]) n b
  have b₀ := F.bundle_K m.tame; have b₁ := F.bundle_K (m.tame.add f); have b₂ := F.bundle_K (m.tame.add d.tame)
  have l₁ := pow_mono (κ := ι) (F.K_add_le_left m.tame.profile f.profile)
  have l₂ := pow_mono (κ := ι) (F.K_anti (m.tame.add f).profile (m.tame.add d.tame).profile (by gcongr))
  have w₁ := mul_le_mul_of_nonneg_left b c; have w₂ := mul_le_mul_of_nonneg_left l c; have v := F.width_pos
  have slopes := m.slopes F (by linarith) le_rfl; rw [F.T_width, inf_top_eq] at slopes
  have rank : C * τ * (rk (F.K (τ • g)) - rk (F.K (τ • g + δ • g))) ≤ C * δ := by
    grw [← d.mass_le, ← F.width_mul_excess_kernel_add m.tame.profile d.tame.profile (by linarith [m.mass_le, d.mass_le]), ← excess_of_ge₂ (F.K_add_le_left m.tame.profile d.tame.profile)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by simp)
  refine ⟨τ, ⟨n, b⟩, ?_⟩
  generalize F.K (τ • g + δ • g) = Y₂ at *; generalize F.K (τ • g + φ) = Y₁ at *; generalize F.K (τ • g) = Y at *
  have h₃ := ht_sup_add_inf (X := U ⊓ Y.pow ι) (Y := Y₂.pow ι) (by in_class) (by in_class)
  have h₄ := ht_sup_add_inf (X := U ⊓ Y.pow ι ⊔ Y₂.pow ι) (Y := Y₁.pow ι) (by in_class) (by in_class)
  have h₅ := ht_pow_le (X := (U ⊓ Y.pow ι ⊔ Y₂.pow ι) ⊓ Y₁.pow ι) b₀ slopes (by in_class) (inf_le_of_right_le l₁)
  have h₆ := rk_mono (le_inf (le_sup_right (a := U ⊓ Y.pow ι)) l₂)
  rw [inf_assoc, inf_of_le_right (l₂.trans l₁)] at h₃; rw [sup_assoc, sup_of_le_right l₂] at h₄
  simp only [ht_pow b₀, ht_pow b₁, ht_pow b₂, rk_pow] at h₃ h₄ h₅ h₆ ⊢
  linear_combination h + h₃ + h₄ + h₅ + C * τ * h₆ + (Nat.card ι : ℝ) * (h₁ + h₂ + rank)

end RankTwoForms.Heights.Thick
