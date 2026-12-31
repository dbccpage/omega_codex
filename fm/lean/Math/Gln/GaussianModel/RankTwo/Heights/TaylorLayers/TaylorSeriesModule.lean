import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.ThinDiagonal
import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.ReducedTests
import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.LayerUpperBound

noncomputable section
namespace RankTwoForms.Heights.Thick
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology Square Real Maass
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} {F G : Q.Factor} {P : SubField L}
  {α χ φ : Posn → ℝ} {δ ε η θ ℓ r M : ℝ} {ξ : Posn} {U V : L.Sub ι} {A : Posn → L.Sub ι}

structure Fills (F : Q.Factor) (P : SubField L) (M r ε : ℝ) (U : L.Sub ι) (A : Posn → L.Sub ι) : Prop where
  field : Θ.field ≤ P
  pos : 0 < ε
  wide : M < F.width
  mem : P U
  off (t) : On F.sitesᶜ (A t)
  follows : F.Follows ε U A
  rank : ∀ᶠ t in cocompact Posn, rk (A t) ≤ r + ε
  layers {χ φ : Posn → ℝ} : Profile χ → Profile φ → mass χ + mass φ ≤ M → r * mass φ ≤ F.width * exc (U ⊓ (F.K χ).pow ι) ((F.K (χ + φ)).pow ι)

theorem excess_add_le₂ {T : Type*} [Lattice T] [OrderBot T] [RankLattice T] {a b c : T} (l : a ⊔ b ≤ c) (d) : exc a (b ⊔ d) + exc b d ≤ exc c d := by
  simp only [exc, ← sup_assoc]; linarith [rk_mono (sup_le_sup_right l d)]

variable (d : Disjoint F.sites G.sites)
include d

theorem IsDiagonal.follows (h : IsDiagonal Q δ α) (l : mass α ≤ G.width) (u : F.Follows ε U A) (v : ∀ᶠ t in cocompact Posn, G.jets (shift t α) V (A t) ≤ ε)
    (oa : ∀ t, On F.sitesᶜ (A t)) (ob : ∀ t, On G.sitesᶜ (A t)) (ou : On G.sitesᶜ U) (ov : On F.sitesᶜ V) (e : 0 < η) :
    F.Follows (2 * ε * (mass α / G.width) + Nat.card ι * η) (U ⊔ V ⊔ (F.D G α).pow ι) fun t => A t ⊔ (G.K (shift t α)).pow ι := by
  have p := h.pos; have w := G.width_pos; have w' := F.width_pos
  have h₁ : F.Follows (ε * (mass α / G.width)) U fun t => A t ⊔ (G.K (shift t α)).pow ι := u.of_le <| .of_forall fun t φ q j => by
    have a := ob t; have f := F.on_K φ; have g := G.on_K (shift t α); have := q.mass_nonneg
    grw [Factor.jets, sup_right_comm, excess_mono₃ (le_sup_left (b := (G.K (shift t α)).pow ι)) le_rfl, excess_sup_pow₂ (by sites) (by sites),
      G.corank_kernel_eq_mass_div_width (h.toProfile.shift t) (by simpa), ← j, Factor.jets, mass_shift]
    exact le_of_eq (by ring)
  have h₂ : F.Follows (0 + ε * (mass α / G.width)) V fun t => A t ⊔ (G.K (shift t α)).pow ι :=
    (F.follows_const V le_rfl).of_eventually_exc_le (fun _ => ov) (fun t => (On _).sup (oa t) ((On _).pow (On.compl (G.on_K _) d))) <| v.mono fun t j => by
      grw [← j, Factor.jets, mass_shift]; exact le_of_eq (by field_simp)
  have h₃ : F.Follows (Nat.card ι * η) ((F.D G α).pow ι) fun t => (G.K (shift t α)).pow ι :=
    (F.follows_Γ (G.alg_K α) (On.compl (G.on_K α) d) e).of_le <| .of_forall fun t φ _ j => by
      grw [← j, G.tr_K h.toProfile, h.symm d, Factor.jets, Factor.jets, ← Lin.Sub.pow_sup, excess_pow, Factor.D, pow_unit]; exact le_of_eq (by ring)
  exact (((h₁.sup h₂).sup h₃).anti le_rfl (.of_forall fun _ => by simp)).weaken (by linarith)

variable [Q.Crossings]

section
variable (u : Fills F P M r ε U A) (v : Fills G P M r ε V A) (ou : On G.sitesᶜ U) (ov : On F.sitesᶜ V) (c : Profile χ) (l : 0 < ℓ) (l' : sideOf ℓ ≤ 2⁻¹) (p : 0 < δ)
  (m : mass χ + ℓ * δ ≤ M)
include u v ou ov c l l' p m

theorem Fills.absorbs (ξ) : ∀ᶠ α in diagonals Q, ∃ ψ, G.width * rk (G.K ψ) = mass α ∧ F.width * G.width *
    exc (V ⊓ (F.K χ).pow ι) (U ⊓ (F.K χ).pow ι ⊓ (G.K ψ).pow ι ⊔ (F.K (χ + strip ξ ℓ δ) ⊔ F.D G α).pow ι) ≤ 4 * ε * (ℓ * δ) * mass α := by
  have q : Profile (strip ξ ℓ δ) := by profile
  have ms : mass (strip ξ ℓ δ) = ℓ * δ := mass_strip l.le
  have e := u.pos; have w := F.width_pos; have w' := G.width_pos; have wide := u.wide; have pm := mul_pos l p
  obtain ⟨η, pos, η₁, η₂, η₃⟩ := ((eventually_le_nhds (sub_pos.2 wide)).and ((eventually_le_nhds w').and
    (eventually_le_nhds (by positivity : 0 < ε * (ℓ * δ) / (Nat.card ι * (ℓ * δ + 2 + F.width * G.width) + 1))))).exists_gt
  rw [le_div_iff₀ (by positivity)] at η₃
  filter_upwards [eventually_isDiagonal Q pos, diagonals_le Q v.follows,
    Below.layer_embeds_in_product_layer (Y := F.K (χ + strip ξ ℓ δ)) d c .zero q (by linarith) (.of_le (by simp)) (by simpa) pos] with α t j ⟨ψ, _, _, rψ, inj⟩
  have small := t.small; have pα := t.pos
  have h₁ := width_mul_excess_le_of_rk_le (r := Nat.card ι * (1 - mass α / G.width) + (r + ε) * (mass α / G.width))
    (t.follows d (by linarith) u.follows j u.off v.off ou ov (mul_pos pos (div_pos pα w')))
    (fun t => (On _).sup (u.off t) ((On _).pow (On.compl (G.on_K _) d))) c (by linarith) p l l' (u.rank.mono fun s h => by
      have := G.corank_kernel_eq_mass_div_width (t.toProfile.shift s) (by simp; linarith)
      rw [mass_shift] at this
      grw [rk_sup_pow (G.indep_K (v.off s) _), this, h, ← this, sub_sub_cancel]) ξ
  have m' := mass_add c q
  have b₀ := (t.rk_box d c .zero (by linarith) (by simp; linarith)).2.2
  have b₁ := (t.rk_box d (c.add q) .zero (by linarith) (by simp; linarith)).2.1
  have b₂ := F.width_mul_excess_kernel_add c q (by linarith); have full := u.layers c q (by linarith)
  have le := F.K_add_le_left c q; have o := F.on_K χ; have o' := F.on_K (χ + strip ξ ℓ δ); have op := G.on_K ψ
  simp only [Factor.K_zero, inf_top_eq, mass_zero, m', ms] at b₀ b₁ b₂ full
  refine ⟨ψ, rψ, ?_⟩
  generalize F.K χ = N at *; generalize F.K (χ + strip ξ ℓ δ) = K at *; generalize F.D G α = D at *; generalize G.K ψ = S at *
  have h₂ : exc (N ⊓ D) K = exc N K - exc N D + exc K D := by
    simp only [excess_eq_rank_sub_rank_inf₂, inf_right_comm N D K, inf_of_le_right le]; ring
  have h₃ := excess_add_le₂ (a := (U ⊔ V) ⊓ N.pow ι) (b := (N ⊓ D).pow ι) (c := (U ⊔ V ⊔ D.pow ι) ⊓ N.pow ι) (by rw [Lin.Sub.pow_inf]; clear * -; order) (K.pow ι)
  have h₄ := excess_add_le₂ (a := V ⊓ N.pow ι) (b := U ⊓ N.pow ι ⊓ S.pow ι) (c := (U ⊔ V) ⊓ N.pow ι) (by clear * -; order) ((K ⊔ D).pow ι)
  have h₅ : exc ((U ⊔ V) ⊓ N.pow ι) ((K ⊔ D).pow ι) ≤ exc ((U ⊔ V) ⊓ N.pow ι) ((N ⊓ D).pow ι ⊔ K.pow ι) := by
    rw [← Lin.Sub.pow_sup]; exact excess_mono₃ le_rfl (pow_mono (by clear * -; order))
  have h₆ : exc (U ⊓ N.pow ι) (K.pow ι) * rk S ≤ exc (U ⊓ N.pow ι ⊓ S.pow ι) ((K ⊔ D).pow ι) + Nat.card ι * (η * mass α) := by
    grw [← excess_inf_pow₃ (by clear * - o op d ou; sites) (by clear * - o' op d; sites), ← Lin.Sub.pow_inf, excess_triangle₄ _ ((N ⊓ S ⊓ (K ⊔ D)).pow ι), excess_pow, excess_inf_le₂ _ K, inj,
      excess_eq_zero₂.2 (show _ ⊓ _ ≤ S by clear * -; order), add_zero, Lin.Sub.pow_inf, excess_inf_le₂, Lin.Sub.pow_inf, excess_eq_zero₂.2 (by clear * -; order), zero_add]
  rw [excess_pow, h₂] at h₃
  have cancel : G.width * (mass α / G.width) = mass α := by field_simp
  linear_combination F.width * G.width * (h₃ + h₄ + h₅ + h₆) + G.width * h₁ + (Nat.card ι : ℝ) * (b₀ + b₁ - G.width * b₂) + mass α * (full + η₃ + pos.le) -
    F.width * exc (U ⊓ N.pow ι) (K.pow ι) * rψ + ℓ * δ * (r + 3 * ε + (Nat.card ι : ℝ) * (η - 1)) * cancel

theorem Fills.reductionRankModulo_product (ξ) (t : 0 < θ) : ∀ᶠ α in diagonals Q, ∀ᶠ x in Q.hugeFor P, ∀ Z, On G.sitesᶜ Z →
    F.width * G.width * Q.reductionRankModulo x θ (V ⊓ (F.K χ).pow ι) (Z ⊔ (F.K (χ + strip ξ ℓ δ) ⊔ F.D G α).pow ι) ≤
      mass α * (F.width * Q.reductionRankModulo x θ (U ⊓ (F.K χ).pow ι) (Z ⊔ (F.K (χ + strip ξ ℓ δ)).pow ι) + 5 * ε * (ℓ * δ)) := by
  filter_upwards [u.absorbs d v ou ov c l l' p m ξ, eventually_isDiagonal Q t] with α ⟨ψ, rψ, h⟩ a
  have e := u.pos; have w := F.width_pos; have w' := G.width_pos; have := a.pos
  filter_upwards [(Q.tendsto_loss (P.inf (P.inf u.mem (P.pow (u.field (F.K_mem χ)))) (P.pow (u.field (G.K_mem ψ))))
    (P.pow (P.sup (u.field (F.K_mem (χ + strip ξ ℓ δ))) (u.field (F.D_mem G α)))) t).eventually_le_const
    (by positivity : 0 < ε * (ℓ * δ) * mass α / (F.width * G.width))] with x loss Z z
  have o := F.on_K χ; have o' := F.on_K (χ + strip ξ ℓ δ)
  have : Q.reductionRankModulo x θ (U ⊓ (F.K χ).pow ι ⊓ (G.K ψ).pow ι) (Z ⊔ (F.K (χ + strip ξ ℓ δ) ⊔ F.D G α).pow ι) ≤
      rk (G.K ψ) * Q.reductionRankModulo x θ (U ⊓ (F.K χ).pow ι) (Z ⊔ (F.K (χ + strip ξ ℓ δ)).pow ι) := by
    rw [← Q.reductionRankModulo_inf_pow x θ (by sites) (by sites) (G.on_K ψ)]
    exact Q.reductionRankModulo_mono x θ le_rfl (inf_le_of_left_le (by gcongr; exact le_sup_left))
  rw [le_div_iff₀ (by positivity)] at loss
  grw [reductionRankModulo_le_add_rankModulo Q x θ _ (U ⊓ (F.K χ).pow ι ⊓ (G.K ψ).pow ι), this]
  rw [← rψ] at h loss ⊢; linarith

end

theorem eventually_restrict {l : Filter (PrimePlace L)} (t : PrimePlace L → Posn) (c : Profile χ) (p : Profile φ) (m : mass χ + mass φ < F.width)
    (m' : mass φ < G.width) (e : 0 < η)
    (h : ∀ X Y : L.Sub Unit, Θ.field X → Θ.field Y → Tendsto (fun x => Q.loss x θ (Θ.tr (t x) X) (Θ.tr (t x) Y)) l (𝓝 0)) :
    ∀ᶠ α in diagonals Q, ∀ᶠ x in l, ∀ V Z : L.Sub ι, On F.sitesᶜ V → On (F.sites ∪ G.sites)ᶜ Z →
      mass α * Q.reductionRankModulo x θ V (Z ⊔ (G.K (shift (t x) φ)).pow ι) ≤
        F.width * Q.reductionRankModulo x θ (V ⊓ (F.K (shift (t x) χ)).pow ι) (Z ⊔ (F.K (shift (t x) (χ + φ)) ⊔ F.D G α).pow ι) + η * mass α := by
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt e (2 * Nat.card ι * F.width)
  have b := (below_move d c .zero p m (by simpa)).swap d
  rw [Factor.K_zero, inf_top_eq, inf_comm] at b
  filter_upwards [b.layer_embeds_in_product_layer d.symm .zero c p (by simpa) (by linarith [p.mass_nonneg]) pos, eventually_isDiagonal Q e] with α ⟨ψ, q, le, rψ, inj⟩ a
  rw [Factor.K_zero, top_inf_eq, zero_add, ← a.symm d] at inj
  have mem := Θ.field.sup (F.K_mem (χ + φ)) (F.D_mem G α); have pα := a.pos; have w := F.width_pos
  filter_upwards [(h _ _ (F.K_mem ψ) mem).eventually_le_const (mul_pos pos pα)] with x loss V Z v z
  rw [← (Θ.tr (t x)).exc_apply_apply (Θ.field.inf (F.K_mem ψ) mem) (G.K_mem φ), (Θ.tr _).map_inf (F.K_mem ψ) mem, G.tr_K p] at inj
  rw [(Θ.tr _).map_sup (F.K_mem _) (F.D_mem G α), F.tr_D, F.tr_K q, F.tr_K (c.add p)] at inj loss
  rw [← (Θ.tr (t x)).rk_eq (F.K_mem ψ), F.tr_K q] at rψ
  nth_rw 1 [← rψ]
  grw [mul_assoc, reductionRankModulo_restrict Q x θ z Set.subset_union_left (F.on_K _) ((On _).sup (On.inl (F.on_K (shift (t x) (χ + φ)))) (F.on_D G α))
    (On.compl (G.on_K _) d) v, loss, inj, F.K_anti (c.shift (t x)) (q.shift (t x)) (shift_mono le)]
  linear_combination mass α * small.le

end RankTwoForms.Heights.Thick
