import Gln.GaussianModel.RankTwo.SecondReduction.Frames.SemistableLattices.ValuesOnTestElement
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.SemistableLattices.TaylorOnSmallBox

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub Filter Topology ValuedField Square HugePrime

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  (Φ : HugePrime Q W) (F : Q.Factor) {ι : Type} [Finite ι] {ψ : Posn → ℝ} {T : Set Site} {ℓ θ γ ε δ η k w x C r r' : ℝ} {j : ℕ}

structure Probes (T : Set Site) (ℓ : ℝ) (f : Φ.K.Map (Fin j) Unit) : Prop where
  off : On Tᶜ f.graph
  onto : f.act (ball 0) = ball 0
  ker : f.ker = (Φ.probe F (strip 0 ℓ (F.width / j / ℓ)) 0).pow _

variable {Φ F} {f : Φ.K.Map (Fin j) Unit} {R : Posn → Φ.K.Mod ι} {Z : L.Sub ι} {Y : Φ.K.Mod ι}

theorem Probes.reads (h : Probes Φ F T ℓ f) (c : T.Countable) : EvaluatesOnProbe f Φ.baseSubspaceEmb T :=
  ⟨c, h.off, h.onto, fun _ _ X Y _ _ => by rw [← Hom.map_sup]; exact Φ.baseResidueEmb.map_sup X Y⟩

theorem Probes.len_le (h : Probes Φ F T ℓ f) (c : T.Countable) (X : L.Sub ι) (l : ball k ≤ Y) (y : Lies T Y) :
    len (read f (lat (Φ.old X))) Y = j * len (lat (Φ.old X)) (Y ⊔ sub ((Φ.probe F (strip 0 ℓ (F.width / j / ℓ)) 0).pow ι)) := by
  simpa [baseSubspaceEmb_apply] using (h.reads c).len_eq h.ker X l (by sites [h.off])

variable [HasCopies L]

theorem eventually_term {S : Set Site} (p : IsPlateau ψ ℓ θ γ) (e : Φ.unit * θ = k) (small : (5 * Nat.card ι + 2) * γ = ε) (cS : S.Countable) (s : T ⊆ S)
    (d : Disjoint F.sites S) (fam : Φ.Family S R) (near : ∀ u ∈ closure (boxAt 0 ℓ), ∀ v ∈ closure (boxAt 0 ℓ), len (R u) (R v ⊔ ball k) ≤ γ * k)
    (height : Φ.HasHeight F ψ w (γ * (ℓ * θ)) C R) (lo : 2 * mass ψ ≤ w) (hi : w ≤ F.width) (x0 : 0 < x) (big : Nat.card ι * w + C ≤ mass ψ * ε * x)
    (hall : ∀ Y ≤ ball 0, ball 0 ≲ Y → Lies Tᶜ Y → len (ball 0) (Y ⊔ R 0 ⊔ ball k) ≤ r * len (ball 0) Y + δ * k) (r0 : 0 ≤ r) (lt : r < r') (r1 : r' ≤ 1)
    (η0 : 0 < η) : ∀ᶠ j in atTop, (∃ f : Φ.K.Map (Fin j) Unit, Probes Φ F S ℓ f) → ∃ U Z, U ≤ (F.T w).pow ι ∧ Generated T x U ∧
      ∀ f : Φ.K.Map (Fin j) Unit, Probes Φ F S ℓ f → len (read f (lat (Φ.old Z))) (R 0 ⊔ ball k) ≤ ε * k ∧
        len (ball 0) (read f (lat (Φ.old U)) ⊔ read f (lat (Φ.old Z)) ⊔ ball k) ≤ r' / (r' - r) * (δ + 6 * ε) * k ∧
        ∀ A : Set Site, A.Countable → On A f.graph → ∃ G : L.Sub Unit, Neutral G ∧ rk G = r' ∧ On (T ∪ Aᶜ) G ∧
          len (read f (lat (Φ.old U))) (read f (lat (Φ.old U)) ⊓ lat ((Φ.old G).pow ι) ⊔ read f (lat (Φ.old Z)) ⊔ ball k) ≤ η := by
  have ⟨prof, _, _, t, l, short, _⟩ := p
  have g0 := (sideOf_pos l).trans_le short; have w0 := F.width_pos; have k0 : 0 < k := e ▸ mul_pos Φ.unit_pos t
  have m0 := (mul_pos l t).trans_le p.le_mass; have e0 : 0 < ε := small ▸ by positivity
  have cT := cS.mono s
  have zero := Taylor.mem_closure_boxAt 0 l
  obtain ⟨Z, z, b, zlo, zhi, ht⟩ := height
  have fam' := fam.mono d.subset_compl_left
  have thin : Tendsto (fun j : ℕ => F.width / j / ℓ) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using (tendsto_const_div_atTop_nhds_zero_nat F.width).div_const ℓ, (eventually_gt_atTop 0).mono fun j _ => Set.mem_Ioi.2 (by positivity)⟩
  filter_upwards [thin.eventually (p.into e z fam' fun u m => near u m 0 zero), thin.eventually (Ioc_mem_nhdsGT (mul_pos g0 t)), eventually_gt_atTop 0]
    with j into thin j0 ⟨f, h⟩
  have ej : F.width / (ℓ * (F.width / j / ℓ)) = j := by field_simp
  have into {f : Φ.K.Map (Fin j) Unit} (h : Probes Φ F S ℓ f) : len (read f (lat (Φ.old Z))) (R 0 ⊔ ball k) ≤ ε * k := by
    rw [h.len_le cS Z le_sup_right (Class.sup _ (fam.lies 0) (lies_ball ..)), ← small]
    rw [ej] at into; exact into.trans (by gcongr; simp)
  have jet {X : L.Sub ι} (i : X ≤ (F.T w).pow ι) : exc X ((F.K ψ ⊓ F.T w).pow ι) = exc X ((F.K ψ).pow ι) := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, pow_inf, inf_left_comm, inf_of_le_left i, inf_comm]
  have far {f : Φ.K.Map (Fin j) Unit} (h : Probes Φ F S ℓ f) (X) (i : X ≤ (F.T w).pow ι) :
      k * exc X ((F.K ψ ⊓ F.T w).pow ι) ≤ mass ψ / F.width * (len (read f (lat (Φ.old X))) (ball k) + ε * k) := by
    have := p.far e thin.1 thin.2 (lo.trans hi) X
    rw [ej] at this
    rw [jet i, h.len_le cS X le_rfl (lies_ball ..), div_mul_eq_mul_div, le_div_iff₀ w0, ← small]
    linear_combination this + (by positivity : 0 ≤ 2 * mass ψ * γ * k)
  have size := F.rk_T (by linarith) hi
  have jets : exc ((F.T w).pow ι) ((F.K ψ ⊓ F.T w).pow ι) = mass ψ / F.width * Nat.card ι := by
    rw [excess_pow, excess_of_ge₂ inf_le_right, div_mul_eq_mul_div, eq_div_iff w0.ne']
    linear_combination (Nat.card ι : ℝ) * (size - F.rk_K_T prof (by linarith) hi)
  have oE : On Tᶜ ((F.T w).pow ι) := by sites [F.on_T w]
  obtain ⟨H, A, cA, nH, oH, oA, oZ, rfl, onto⟩ := (Probes.reads (F := F) (ℓ := ℓ) (f := f) ⟨by sites [h.off], h.onto, h.ker⟩ cT).exists_onto (δ := δ) oE
    (by sites [F.on_T w, F.on_K ψ]) zlo zhi le_sup_right jets (far h) (into h) (by
      have a := p.full e z fam' (near 0 zero)
      rw [← jet zhi, excess_of_ge₂ zlo] at a
      rw [excess_of_ge₂ (zlo.trans zhi), div_mul_eq_mul_div, eq_div_iff w0.ne'] at jets
      rw [excess_of_ge₂ zhi, div_mul_eq_mul_div, le_div_iff₀ w0, ← small]
      linear_combination a + k * jets + (by positivity : 0 ≤ 3 * Nat.card ι * mass ψ * γ * k)) (by
      have le := fam.le 0
      refine sub_le_iff_le_add.1 (IsPencil.le_hallLen ⟨cT, by simp only [ball_smul]; within, by simp, by simp⟩ fun Y i v y => ?_)
      rw [ball_smul, twist_zero]
      linarith [sup_assoc Y _ _ ▸ hall Y i v y, len_eq_of_le_left i (R 0 ⊔ ball k)]) r0 (lt.le.trans r1) k0 (by positivity) e0
  obtain ⟨β, b0, tiny⟩ := exists_pos_mul_lt η0 (Nat.card (Fin j) * k)
  obtain ⟨U, i, u, large, gen⟩ := exists_semistable cT cA (Class.pow _ (F.neutral_T w)) (by sites) b oZ zhi nH oH lt r1 x0 b0
  refine ⟨U, Z, i, u, fun f h => ⟨into h, ?_, fun A cA o => ?_⟩⟩ <;> have q := h.reads cS
  · have a := far h (U ⊔ Z) (sup_le i zhi)
    have le := sup_le (q.le_ball U) (q.le_ball Z)
    have b := len_eq_of_le_left le (ball k)
    have big : (rk ((F.T w).pow ι) + GaussianFoundations.ht Z) / x ≤ mass ψ / F.width * ε := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ x0 w0, rk_pow]; linear_combination big + ht + (Nat.card ι : ℝ) * size
    rw [len_ball_ball k0.le] at b
    rw [← baseSubspaceEmb_apply, q.sup, excess_of_ge₂ (zlo.trans le_sup_right)] at a
    rw [excess_of_ge₂ (zlo.trans zhi)] at jets
    rw [excess_of_ge₂ (sup_le i zhi)] at large
    have s := sub_pos.2 lt; have := r0.trans_lt lt
    have m0 := div_pos m0 w0
    generalize mass ψ / F.width = m at *
    rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ s]
    refine le_of_mul_le_mul_left ?_ m0
    simp only [baseSubspaceEmb_apply] at a b
    linear_combination (r' - rk H) * (a - m * b - k * jets) + k * (large + r' * (onto + big)) + (by positivity : 0 ≤ rk H * m * ε * k)
  · obtain ⟨G, g, rk, o', near⟩ := gen A cA
    exact ⟨G, g, rk, o', (q.len_le U Z (by sites [h.off, show On _ (Φ.baseSubspaceEmb G) from Φ.on_baseSubspace o']) k0.le).trans (le_trans (by gcongr) tiny.le)⟩

end RankTwoForms.Integers.Frames
