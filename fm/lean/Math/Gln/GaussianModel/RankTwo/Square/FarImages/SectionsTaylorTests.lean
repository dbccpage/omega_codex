import Gln.GaussianModel.RankTwo.Square.FarImages.LiouvilleInequality
import Gln.GaussianModel.RankTwo.Square.FunctionField.Sections

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} {Q : Square Θ} {F : Q.Factor}
  {P : SubField L} {χ ψ : Posn → ℝ} {δ δ' ε : ℝ} {ξ : Posn} {ℓ θ h τ : ℝ} {N : ℕ} {U V X : L.Sub ι} {A B : Posn → L.Sub ι}

theorem eventually_short (e : 0 < ε) : ∀ᶠ ℓ in 𝓝[>] 0, 0 < ℓ ∧ sideOf ℓ ≤ ε :=
  eventually_mem_nhdsWithin.and ((tendsto_sideOf.mono_right nhdsWithin_le_nhds).eventually_le_const e)

namespace Factor

theorem jetsOver_nonneg (q : Profile ψ) : 0 ≤ F.jetsOver χ ψ U V := div_nonneg (mul_nonneg F.width_pos.le (by simp)) q.mass_nonneg

theorem exists_layer (F : Q.Factor) (U : L.Sub ι) (q : Profile ψ) (p : 0 < mass ψ) (l : 2 * mass ψ ≤ F.width) : ∃ χ, Profile χ ∧
    mass χ + 2 * mass ψ ≤ F.width ∧ rk U - 2 * Nat.card ι * mass ψ / F.width ≤ F.jetsOver χ ψ (U ⊓ (F.K χ).pow ι) ⊥ := by
  have w := F.width_pos
  by_contra! bad
  set r := rk U - 2 * Nat.card ι * mass ψ / F.width with e
  have pos : 0 < r := (jetsOver_nonneg q).trans_lt (bad 0 .zero (by simpa))
  have step (j : ℕ) : (j + 2) * mass ψ ≤ F.width ∧ F.width * (rk U - rk (U ⊓ (F.K ((j : ℝ) • ψ)).pow ι)) ≤ j * mass ψ * r := by
    induction j with
    | zero => simpa
    | succ j h =>
      have c := q.smul j.cast_nonneg
      have k := bad _ c (by rw [mass_smul]; linarith)
      have l := pow_mono (κ := ι) (F.K_add_le_left c q)
      rw [jetsOver, bot_sup_eq, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 l, div_lt_iff₀ p] at k
      rw [Nat.cast_succ, add_smul, one_smul]; refine ⟨not_lt.1 fun n => ?_, by linarith⟩
      have m := F.rk_K (c.add q) (by rw [mass_add c q, mass_smul]; linarith)
      have i := rk_mono (inf_le_right (a := U) (b := (F.K ((j : ℝ) • ψ + ψ)).pow ι))
      rw [mass_add c q, mass_smul] at m; rw [rk_pow] at i
      have : F.width * r = F.width * rk U - 2 * Nat.card ι * mass ψ := by rw [e]; field_simp
      apply lt_irrefl (0 : ℝ)
      linear_combination k + h.2 + F.width * i + Nat.card ι * m + (Nat.card ι : ℝ) * n.le + this + r * h.1 + mul_pos p pos
  obtain ⟨j, k⟩ := exists_nat_gt (F.width / mass ψ)
  linarith [(step j).1, (div_lt_iff₀ p).1 k]

theorem eventually_scales (e : 0 < ε) (l : ε ≤ 1 / 2) (p : 0 < θ) : ∀ᶠ ℓ in 𝓝[>] 0, ∀ᶠ h in 𝓝[>] 0,
    ∀ χ, Profile χ → mass χ + 2 * (ℓ * θ) ≤ F.width → F.Scales ε χ ℓ θ h ⌈θ / (ε * h)⌉₊ := by
  filter_upwards [eventually_short e] with ℓ a
  filter_upwards [Ioc_mem_nhdsGT (mul_pos e p)] with h b χ c w
  exact ⟨c, l, a.1, a.2, b.1, b.2, (div_le_iff₀' (mul_pos e b.1)).1 (Nat.le_ceil _), by nlinarith [a.1, show h ≤ θ by nlinarith [b.2]]⟩

variable (F) in
structure Traces (δ : ℝ) (χ : Posn → ℝ) (ℓ h : ℝ) (U : L.Sub ι) (A : Posn → L.Sub ι) : Prop where
  off (t) : On F.sitesᶜ (A t)
  le : U ≤ (F.K χ).pow ι
  near : ∀ᶠ t in cocompact Posn, F.jetsOver χ (strip t ℓ h) U (A t) ≤ δ

theorem Follows.traces (u : F.Follows δ U A) (o : ∀ t, On F.sitesᶜ (A t)) :
    ∀ᶠ y in 𝓝[>] 0 ×ˢ 𝓝[>] 0, ∀ χ, Profile χ → F.Traces δ χ y.1 y.2 (U ⊓ (F.K χ).pow ι) A := by
  filter_upwards [tendsto_strip_thin.eventually (u.and (eventually_thin one_pos))] with ⟨ℓ, h⟩ ⟨u, p⟩ χ c
  refine ⟨o, inf_le_right, ?_⟩
  filter_upwards [u, p.toProfile.eventually_disjoint c] with t u d
  have q := p.toProfile.shift t
  rw [shift_strip, zero_add] at u d q
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ F.width_pos.le) q.mass_nonneg) u
  have i := F.indep_K (o t) χ; have j := F.indep_K (o t) (strip t ℓ h)
  have : A t ⊔ (F.K χ ⊓ F.K (strip t ℓ h)).pow ι = (A t ⊔ (F.K χ).pow ι) ⊓ (A t ⊔ (F.K (strip t ℓ h)).pow ι) := by
    refine eq_of_le_of_rk_le (by rw [pow_inf]; exact sup_inf_le) ?_
    have := rk_sup_add_inf (A t ⊔ (F.K χ).pow ι) (A t ⊔ (F.K (strip t ℓ h)).pow ι)
    rw [← sup_sup_distrib_left, ← pow_sup, rk_sup_pow i, rk_sup_pow j, rk_sup_pow (i.sup_right j)] at this
    rw [rk_sup_pow (i.inf_right j)]; linear_combination this + (rk (A t) - Nat.card ι) * rk_sup_add_inf (F.K χ) (F.K (strip t ℓ h))
  grw [F.K_add c q (inf_comm χ _ ▸ d), this, excess_inf_le₂, excess_eq_zero₂.2 (inf_le_of_right_le le_sup_right), zero_add, inf_le_left]

variable [Q.Crossings]

theorem tendsto_layerLoss (k : Θ.field ≤ P) (u : P U) (p : 0 < τ) : Tendsto (F.layerLoss · τ χ ψ N U) (Q.hugeFor P) (𝓝 0) := by
  have m φ : P ((F.K φ).pow ι) := P.pow (k (F.K_mem φ))
  exact ((tendsto_finsetSum _ fun j _ => Q.tendsto_loss (P.inf u (m _)) (m _) p).const_mul _).trans_eq (by simp)

theorem Scales.eventually (s : F.Scales ε χ ℓ θ h N) (k : Θ.field ≤ P) (u : P U) (v : P V) (a : F.Traces δ χ ℓ h U A) (b : F.Traces δ' χ ℓ h V B) (ξ) :
    ∀ᶠ x in Q.hugeFor P, Q.reductionRankModulo x (θ * exp ξ.1) (A (ξ + x.1.frob)) (B (ξ + x.1.frob)) - F.jetsOver χ (strip ξ ℓ θ) U V ∈
      Icc (F.jetsOver χ (strip ξ ℓ θ) V ⊥ - rk (B (ξ + x.1.frob)) - (δ + δ' + (5 * Nat.card ι + 1) * ε))
        (rk (A (ξ + x.1.frob)) - F.jetsOver χ (strip ξ ℓ θ) U ⊥ + (δ + δ' + (5 * Nat.card ι + 1) * ε)) := by
  have p : 0 < h * exp ξ.1 / 2 := by have := s.pos; positivity
  have m : P ((F.K (χ + strip ξ ℓ θ)).pow ι) := P.pow (k (F.K_mem _))
  have t {U V W : L.Sub ι} (u : P U) (v : P V) (w : P W) := (((Q.tendsto_loss u v p).const_mul (F.width / (ℓ * h))).add
    (F.tendsto_layerLoss (χ := χ) (ψ := strip ξ ℓ θ) (N := N) k w p)).eventually_le_const (u := ε) (by simpa using s.ε_pos)
  filter_upwards [t u v (P.sup u v), t v m (P.inf u (P.sup v m)), Q.eventually_unit, (Q.tendsto_leg ξ).eventually (a.near.and b.near)] with x h₁ h₂ o ⟨h₃, h₄⟩
  have m : min ξ.1 (ξ + x.1.frob).1 = ξ.1 := by simp [(log_prime_pos _).le]
  have e : ξ + x.1.frob = ξ + (1 : ℤ) • x.1.frob := by simp
  have d : 2 * (h * exp ξ.1 / 2) ≤ h * exp (min ξ.1 (ξ + x.1.frob).1) := by rw [m]; linarith
  have h₅ := s.jets_le o e one_ne_zero d a.le b.le (a.off (ξ + x.1.frob)) (b.off (ξ + x.1.frob))
  have h₆ := s.le_jets o e one_ne_zero d a.le b.le (a.off (ξ + x.1.frob)) (b.off (ξ + x.1.frob))
  rw [m] at h₅ h₆; constructor <;> linarith [mul_nonneg (Nat.card ι).cast_nonneg s.ε_pos.le]

variable (F) in
structure Reads (δ : ℝ) (χ : Posn → ℝ) (ξ : Posn) (ℓ θ h : ℝ) (U : L.Sub ι) (A : Posn → L.Sub ι) : Prop extends F.Traces δ χ ℓ h U A where
  scales : ∃ ε N, F.Scales ε χ ℓ θ h N ∧ (5 * Nat.card ι + 1) * ε ≤ δ
  fills : ∀ᶠ t in cocompact Posn, rk (A t) ≤ F.jetsOver χ (strip ξ ℓ θ) U ⊥ + δ

theorem Reads.eventually (a : F.Reads δ χ ξ ℓ θ h U A) (b : F.Reads δ χ ξ ℓ θ h V B) (k : Θ.field ≤ P) (u : P U) (v : P V) :
    ∀ᶠ x in Q.hugeFor P, dist (Q.reductionRankModulo x (θ * exp ξ.1) (A (ξ + x.1.frob)) (B (ξ + x.1.frob))) (F.jetsOver χ (strip ξ ℓ θ) U V) ≤ 4 * δ := by
  obtain ⟨ε, N, s, l⟩ := a.scales
  filter_upwards [s.eventually k u v a.toTraces b.toTraces ξ, (Q.tendsto_leg ξ).eventually (a.fills.and b.fills)] with x ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Factor
variable [Q.Crossings]

theorem IsFn.exists_reads (a : Q.IsFn P A) (b : Q.IsFn P B) (k : Θ.field ≤ P) (d : 0 < δ) : ∀ᶠ F in Q.wide, ∀ θ > 0, ∀ᶠ ℓ in 𝓝[>] 0, ∀ᶠ h in 𝓝[>] 0,
    ∀ ξ, ∃ χ U V, P U ∧ P V ∧ F.Reads δ χ ξ ℓ θ h U A ∧ F.Reads δ χ ξ ℓ θ h V B := by
  have d' : 0 < δ / 10 := by positivity
  obtain ⟨ε, ⟨e, half⟩, l⟩ := (Eventually.and (Ioc_mem_nhdsGT one_half_pos) (nhdsWithin_le_nhds
    (((continuous_const_mul (5 * Nat.card ι + 1 : ℝ)).tendsto' 0 0 (by simp)).eventually_le_const d'))).exists
  filter_upwards [(a.hasSections k).out _ d', (b.hasSections k).out _ d', Q.wide_off a.sites, Q.wide_off b.sites] with F ⟨U, u, ru, fu⟩ ⟨V, v, rv, fv⟩ oa ob θ p
  have small {f : ℝ → ℝ} {c} (z : f 0 < c) (k : Continuous f) : ∀ᶠ ℓ in 𝓝[>] 0, f ℓ ≤ c := nhdsWithin_le_nhds ((k.tendsto 0).eventually_le_const z)
  filter_upwards [(fu.traces oa).curry, (fv.traces ob).curry, F.eventually_scales e half p, self_mem_nhdsWithin,
    small (f := fun ℓ => 2 * (ℓ * θ)) (by simpa using F.width_pos) (by fun_prop),
    small (f := fun ℓ => 2 * Nat.card (ι ⊕ ι) * (ℓ * θ) / F.width) (c := δ / 10) (by simpa) (by fun_prop)] with ℓ tu tv s (long : 0 < ℓ) w w'
  filter_upwards [tu, tv, s] with h tu tv s ξ
  have m := mass_strip (ξ := ξ) (h := θ) long.le
  obtain ⟨χ, c, w, r⟩ := m ▸ F.exists_layer (U.prod V) (profile_strip p.le) (m ▸ mul_pos long p) (m ▸ w)
  have sum : F.jetsOver χ (strip ξ ℓ θ) (U.prod V ⊓ (F.K χ).pow _) ⊥ =
      F.jetsOver χ (strip ξ ℓ θ) (U ⊓ (F.K χ).pow _) ⊥ + F.jetsOver χ (strip ξ ℓ θ) (V ⊓ (F.K χ).pow _) ⊥ := by
    have (U V : L.Sub ι) (K : L.Sub Unit) : U.prod V ⊓ K.pow _ = (U ⊓ K.pow _).prod (V ⊓ K.pow _) := by ext; simp; tauto
    simp only [Factor.jetsOver, bot_sup_eq, excess_eq_rank_sub_rank_inf₂, this, rk_prod]; ring
  have top {U} {A : Posn → L.Sub ι} (u : P U) (a : Q.IsFn P A) (t : F.Traces (δ / 10) χ ℓ h U A) : F.jetsOver χ (strip ξ ℓ θ) U ⊥ - 3 * (δ / 10) ≤ grk A :=
    ge_of_tendsto (a.tendsto_rk.comp (Q.tendsto_leg ξ)) <| ((s χ c w).eventually k u u t t ξ).mono fun x h => by
      have h := h.1; have l : _ ≤ _ := l
      rw [reductionRankModulo_self, Factor.jetsOver.eq_1 _ _ _ U U, excess_eq_zero₂.2 le_sup_left, mul_zero, zero_div] at h; dsimp; linarith
  have lim {A : Posn → L.Sub ι} (a : Q.IsFn P A) := a.tendsto_rk.eventually_le_const (lt_add_of_pos_right _ d')
  have K : P ((F.K χ).pow ι) := P.pow (k (F.K_mem _))
  have h₁ := top (P.inf u K) a (tu χ c); have h₂ := top (P.inf v K) b (tv χ c)
  have h₃ := le_of_tendsto a.tendsto_rk ru; have h₄ := le_of_tendsto b.tendsto_rk rv
  have le : δ / 10 ≤ δ := by linarith
  rw [rk_prod] at r
  exact ⟨χ, _, _, P.inf u K, P.inf v K,
    ⟨⟨oa, inf_le_right, (tu χ c).near.mono fun _ => le.trans'⟩, ⟨ε, _, s χ c w, le.trans' l⟩, (lim a).mono fun _ _ => by linarith⟩,
    ⟨ob, inf_le_right, (tv χ c).near.mono fun _ => le.trans'⟩, ⟨ε, _, s χ c w, le.trans' l⟩, (lim b).mono fun _ _ => by linarith⟩

end RankTwoForms.Square
