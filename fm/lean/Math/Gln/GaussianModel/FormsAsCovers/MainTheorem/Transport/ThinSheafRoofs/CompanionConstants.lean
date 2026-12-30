import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.UniformGrowthBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.OddSites
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.Defs
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.Main

noncomputable section
namespace FormsAsCovers.Summit.Transport.Seeds
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Set
open Grand.Limit (Divisors)
open FormsAsCovers.Sheaf.Growth (Edges)
open FormsAsCovers.Sheaf.Ring (Absorbs)
open UltraPower (diag)
open Rate (IsNarrowPolytope)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {ε η : ℝ}

theorem isDiffuse_wild (Y : X.Over) : Rate.Match.IsDiffuse (UltraPower Y.K late) (wild Y) := by
  intro ε pos κ _ V n Λ p rich few A
  let f : (κ → Y.C) →ₗ[Y.Cᵐᵒᵖ] Y.Fn := ⟨⟨fun c => ∑ a, MulOpposite.op (c a) • diag late (V a), by simp [add_smul, Finset.sum_add_distrib]⟩,
    by simp [mul_smul, Finset.smul_sum]⟩
  have e : Submodule.span Y.Cᵐᵒᵖ (diag late '' range V) = f.range := by
    ext; rw [← range_comp, Submodule.mem_span_range_iff_exists_fun, MulOpposite.op_surjective.comp_left.exists]; rfl
  obtain ⟨_, le, ⟨S, rfl⟩, near⟩ := Rk.exists_fg_near (X := (Mx.lin (.of A)).ker.map f) (Y := ⊥)
    (ne_top_of_le_ne_top (Rk_ne_top (Submodule.fg_range f) ⊥) (Rk.mono_left LinearMap.map_le_range)) (ENNReal.ofReal_pos.2 (show 0 < ε / 3 * Λ by positivity)).ne'
  obtain ⟨σ, mem, dvd⟩ := exists_sample Y.C S.finite_toSet
  have one : Rk f.range ((Mx.lin (.of A)).ker.map f) ≤ .ofReal (ε / 3 * Λ) := Submodule.map_top f ▸ (Rk.map_le ..).trans ((Rk.range_left _ ⊥).ge.trans
    ((Mx.Rk_img _).trans_le (ENNReal.ofReal_le_ofReal ((Mx.rk_le_rows _).trans (by simpa)))))
  have big : excess Y.C Λ (diag late '' range V) ∅ ≤ 2 * (ε / 3) + ‖σ‖ := excess_le (by positivity) <| e ▸ (Rk.triangle _ _ _).trans ((add_le_add one
    ((Rk.anti_right (sup_le (le_sup_of_le_right ((Submodule.span_le (p := ideal Y.C σ)).2 dvd)) bot_le)).trans near.le)).trans_eq
      (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf))
  rw [Rate.excess_diag_eq (finite_range V) p] at big
  obtain ⟨⟨c, z, rfl⟩, c₀, small, u⟩ := And.intro (le mem) (exists_isUnit_add (K := Y.C) σ)
  exact ⟨c, c₀, congrFun z, by linarith, u⟩

variable (d) in
theorem exists_separates (pos : 0 < ε) : ∃ δ > 0, ∃ θ > 0, ∀ {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {X : Variety K E d}, Powers.IsEven X.toPads →
    ∀ D z φ, IsNarrowPolytope X θ D φ → (Rate.sections X D z φ).HasDenominators ε δ ∧ (Rate.sections X D z φ).Separates ε δ := by
  obtain ⟨m, small⟩ := exists_nat_one_div_lt pos
  obtain ⟨θ, θ0, rich⟩ := Rate.exists_unit_powers_growth d (half_pos pos)
  obtain ⟨δ, δ0, lt⟩ := exists_between (show 0 < min (3 ^ (d + 1) * (m + 1 : ℕ) ^ 2 : ℝ)⁻¹ (min 1 (ε / 2)) by positivity)
  simp only [lt_min_iff] at lt
  rw [one_div, ← Nat.cast_add_one] at small
  refine ⟨δ, δ0, θ, θ0, fun {_ _ _ _ _ X} even D z φ slim => ⟨fun N y le h => ?_, fun V f sub μ one big J => ?_⟩⟩
  · obtain ⟨σ, ms, big, b, mb, c, sc, h⟩ := Rate.exists_denominator (D := 4 • D) even (by have := slim.1; fun_prop) (slim.big.mono (le_self_nsmul z (by simp))) (m + 1) N
      (le.trans_lt lt.1) h
    exact ⟨σ, ms, by linarith, b, mb, c, by linarith, h⟩
  refine le_trans (by linarith) ((rich slim f (by simpa using sub) μ (by positivity) J).trans (excess_mono (by grw [lt.2.1, one_mul]) ?_ le_rfl))
  rintro _ ⟨_, ⟨j, l, rfl⟩, s, m, rfl⟩
  exact ⟨s, m, _, ⟨j, l, rfl⟩, ((X.commute_unit φ s).pow_left j).symm⟩

def IsMatched {Y : X.Over} {n : ℕ} (D : P → ℝ) (φ : X.E n) (R J ℓ : ℕ) (ε η : ℝ) (B : Set Y.Ring) : Prop := ∃ (S : Rate.Match.Sections (UltraPower Y.K late) (Lim Y)) (N : Set _),
  S.ξ = (Y.variety n).unit φ ∧ (∀ k, ∀ s ∈ S.sec k, (fun _ => s) ∈ Y.all.sec (k • D)) ∧ N ⊆ S.sec 1 ∧ (fun s _ => s) '' N = B ∧ Matches S (diag late) (wild Y) R J ℓ N ε η

variable (X) in
theorem exists_onMoves [hard : RamanujanBound.IsHard (lin X.k)] (pos : 0 < η) : ∃ ε > 0, 2 * ε ≤ η ∧ ∃ θ > 0, ∃ m, ∀ e, ∃ C : ℕ, ∀ {n A r} (Y : X.Over), IsCompanion X n A →
    HasRays r m A.variety e → ∀ {D Q φ}, Edges r D → IsNarrowPolytope A.variety θ D φ → Absorbs A.variety (D - Q) → ∀ ℓ ≥ 2, ∀ J ≥ 2 ^ ℓ ^ C,
      OnMoves (Y := Y) A Q D (IsMatched (D ∘ X.val n) φ (2 ^ ℓ ^ C) J ℓ ε η) := by
  obtain ⟨H, hard⟩ := hard.out
  obtain ⟨ε, ε0, h⟩ := Rate.Match.hasMatchings H η pos
  obtain ⟨δ, δ0, θ, θ0, sep⟩ := exists_separates d ε0
  obtain ⟨δ', p, h⟩ := h δ δ0
  obtain ⟨m, small⟩ := exists_nat_one_div_lt p
  refine ⟨min ε (η / 2), by positivity, by linarith [min_le_right ε (η / 2)], θ, θ0, m, fun e => (h e).imp fun C h n A r Y comp rays D Q φ edges slim room ℓ two J big => ?_⟩
  have z := slim.big.nonneg
  obtain ⟨den, sep⟩ := sep (X := (A.map Y.change).variety) (A.map Y.change).even D z φ ⟨slim.1, slim.2, by simpa only [← A.vol_map Y.change] using slim.3⟩
  refine ⟨min δ' (min ε (η / 2)), by positivity, ?_⟩
  filter_upwards [rays (A.map Y.change).variety (A.change Y.change) δ' small.le D z φ Q edges slim.2 room (ℓ ^ C), (A.map Y.change).variety.eventually_finite Q]
    with N rays fin one b ⟨σ, y, u, l, k⟩
  replace one : 1 ∈ diag late '' N := ⟨1, one, map_one _⟩
  rw [le_min_iff] at l
  refine ⟨Rate.sections (A.map Y.change).variety D z φ, _, congrArg (fun x : AddChar _ _ => diag late (Y.change.hom (x φ))) comp.x,
    fun k _ => comp.mem Y (Q := k • D) (by have := slim.1; fun_prop), image_subset_iff.2 fun f m => by simpa using (k f m).1, rfl, ⟨_, ⟨1, one, rfl⟩, ?_⟩, fun M st G => ?_⟩
  · obtain ⟨c, e⟩ := (k 1 one).2
    have := norm_le_norm_add_norm_sub' σ (b 1)
    rw [map_one, mul_one] at e
    rw [e, isUnit_iff_rank.1 u] at this; linarith [rank_mul_le_left y c]
  exact h (diag late) (hard.map ((diag late).comp ((diag late).comp Y.change.j)).toLin.toEmb) (isDiffuse_wild Y) _ den sep ℓ two J big M
    (fun κ _ s i c m u => le_trans (by gcongr; simp) (st κ s i c m u)) _ (fin.image _) one rays b ⟨σ, y, u, l.1, by simpa only [Rate.sections_sec, one_smul] using k⟩ G

end FormsAsCovers.Summit.Transport.Seeds
