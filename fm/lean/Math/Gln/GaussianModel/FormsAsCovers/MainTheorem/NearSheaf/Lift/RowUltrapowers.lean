import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.FlandersBoundLeak

noncomputable section
namespace FormsAsCovers.Summit.Near
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology MulOpposite
open FormsAsCovers.Near.Lift (Semi)
open Grand.Lift (Seen)
open scoped ENNReal

open MvPolynomial in
theorem exists_small_step {G : Type} [AddCommGroup G] [Module ℝ G] (P : PolyFun G) (g h : G) {ε : ℝ} (p : 0 < ε) :
    ∃ᶠ t : ℝ in 𝓝[>] 0, P (g + t • h) ≤ P g + ε := frequently_iff.2 fun u => by
  obtain ⟨n, z⟩ := P.exists_X_pow h
  have e (t : ℚ) (k : ℕ) : (X ((t : ℝ) • h) ^ k : MvPolynomial G ℝ) • P = (t : ℝ) ^ k • (X h ^ k : MvPolynomial G ℝ) • P := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, ih, smul_comm, pow_succ, pow_succ', mul_smul, mul_smul]
      exact congrArg _ (map_ratCast_smul (PolyFun.derivs _) ℝ ℝ t h)
  obtain ⟨f, c, e⟩ : ∃ f : ℝ → ℝ, Continuous f ∧ ∀ t : ℚ, P (g + (t : ℝ) • h) = f t :=
    ⟨fun t => ∑ k ∈ .range n, (k.factorial : ℝ)⁻¹ * (t ^ k * ((X h ^ k : MvPolynomial G ℝ) • P) g), by fun_prop, fun t => by
      rw [PolyFun.taylor (n := n) (by rw [e, z, smul_zero])]; simp [Finset.sum_smul, e]⟩
  obtain ⟨r, z, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (inter_mem u (nhdsWithin_le_nhds ((c.tendsto 0).eventually_le_const (lt_add_of_pos_right _ p))))
  obtain ⟨t, m⟩ := exists_rat_btwn (mem_Ioi.1 z)
  exact ⟨t, (sub m).1, by rw [e, show P g = f 0 by simpa using e 0]; exact (sub m).2⟩

section
variable {L L' : Type} [OpField L] [OpField L'] {N N' : Submodule Lᵐᵒᵖ (ℕ → L)}

@[simps] def along (ψ : L →ₒ L') : Semi L L' (ℕ → L) := ⟨ψ.toRingHom, ψ.toAddMonoidHom.compLeft ℕ, fun _ _ => funext fun _ => map_mul ψ ..⟩

theorem sees_along (ψ : L →ₒ L') (g : N.FG) {k} (s : Seen N (.range k)) : (along ψ).Sees k N := by
  refine ⟨Rk_ne_top g _, (Rk.anti_right (Y' := N ⊓ beyond L k) fun ξ m => s ξ m.1 (by simpa using m.2)).trans ?_⟩
  obtain ⟨n, w, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 g
  rw [Rk.self_inf, Semi.up_span, ← range_comp, FormsAsCovers.Near.Lift.Rk_beyond, FormsAsCovers.Near.Lift.Rk_beyond, ← Mx.rk_map (φ := ψ) (by simp)]; rfl

theorem saturated_of_fg (g : N.FG) : Saturated N := sup_bot_eq N ▸ (saturated_bot_pi (A := L) (ι := ℕ)).sup_of_field g

variable (L) in
abbrev twice : L →ₒ UltraPower (UltraPower L late) late := (UltraPower.diag late).comp (UltraPower.diag late)

def finiteCoordinateProj (F : Finset ℕ) (N : Submodule Lᵐᵒᵖ (ℕ → L)) : Submodule Lᵐᵒᵖ (F → L) := N.map (.funLeft _ _ Subtype.val)

theorem leak_invarianceDefect_few_le (F y) : quotientImageDimLeak (finiteCoordinateProj F N) (finiteCoordinateProj F N') y ≤ quotientImageDimLeak N N' y :=
  le_trans (Rk.mono_left (by rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩; exact ⟨_, ⟨ξ, m, rfl⟩, rfl⟩)) (Rk.map_le (.funLeft Lᵐᵒᵖ L (Subtype.val : F → ℕ)) ..)

theorem LiesOn.finiteCoordinateProj_liesOn {S} (h : LiesOn N S) (F) : LiesOn (finiteCoordinateProj F N) S := by rintro x o _ ⟨ξ, m, rfl⟩; exact ⟨_, h o ξ m, rfl⟩

theorem limit_smul_mem (g : N'.FG) {F} (s : Seen N' F) {y : ℕ × ℕ → L} (h : ∀ F, Tendsto (quotientImageDimLeak (finiteCoordinateProj F N) (finiteCoordinateProj F N') <| y ·) iteratedPairUltrafilter (𝓝 0)) :
    (along (twice L)).up N ≤ ((along (twice L)).up N').comap (times (mk₂ y)) := (Semi.up_le _).2 fun ξ m => by
  obtain ⟨w, mem, e⟩ := s.exists_frame g
  rw [Submodule.mem_comap]
  convert sum_mem (t := .univ) fun (k : F) _ => Submodule.smul_mem _ (op (mk₂ y * twice L (ξ k))) ((along (twice L)).mem_up (mem k))
  ext i
  suffices mk₂ (y * fun _ => ξ i) = mk₂ (∑ k : F, (fun _ => w k i) * (y * fun _ => ξ k)) by
    simp only [map_mul, map_sum] at this; rw [Finset.sum_apply]; exact this
  let f : (↥(insert i F) → L) →ₗ[Lᵐᵒᵖ] L := .proj ⟨i, by simp⟩ - ∑ k : F, w k i • .proj ⟨k, by simp⟩
  have le q : .ofReal ‖y q * ξ i - ∑ k : F, w k i * (y q * ξ k)‖ ≤ quotientImageDimLeak (finiteCoordinateProj (insert i F) N) (finiteCoordinateProj _ N') (y q) := by
    refine (Rk_img _).ge.trans ((Rk.mono ((Submodule.span_singleton_le_iff_mem ..).2 ?_) ?_).trans (Rk.map_le f ..))
    · exact ⟨_, ⟨_, ⟨ξ, m, rfl⟩, rfl⟩, by simp [f]⟩
    · rintro _ ⟨_, ⟨ζ, m, rfl⟩, rfl⟩; simpa [f, sub_eq_zero] using (e ζ m i).symm
  exact mk₂_eq_iff.2 (by simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (Tests.Tower.null_le (h _) le))

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {D : P → ℝ} {δ : ℝ}

variable (H) in
def margin (δ : ℝ) : Nef H := ⟨|δ| • (convex P).polar H, Divisors.smul_mem (abs_nonneg δ) H.2⟩

theorem coe_margin (p : 0 < δ) : (margin H δ).1.1 = δ • H.1 := congrArg (· • H.1) (abs_of_pos p)

namespace Room
variable {𝕊 : Room Y} (N : 𝕊.Source H) {g g' : Nef H}

theorem smul_mem_sec {s ξ} (m : s ∈ Y.all.sec D) (l : g.1.1 + D ≤ g'.1.1) (k : ξ ∈ N.sec g) : 𝕊.σ s • ξ ∈ N.sec g' := by
  have := N.act_mem (g' := g') (Tests.Filtration.of_mem _ s) k
  rwa [show (frame Y H).val _ = s from Tests.Filtration.value_of (Y.sec_le (le_sub_iff_add_le'.2 l) m)] at this

theorem sec_mono (l : g.1.1 ≤ g'.1.1) : N.sec g ≤ N.sec g' := fun _ k => by simpa using smul_mem_sec N (Y.all.one le_rfl) ((add_zero _).trans_le l) k

theorem Rk_sec (g) : Rk (N.sec g) ⊥ = .ofReal (N.chi g) := by rw [← N.rank, ENNReal.ofReal_toReal (Rk_ne_top (N.fg g) _)]

theorem tendsto_margin (p : 0 ≤ H.1) (g) : Tendsto (fun δ => Rk (N.sec (g + margin H δ)) (N.sec g)) (𝓝[>] 0) (𝓝 0) := ENNReal.tendsto_nhds_zero.2 fun ε z => by
  obtain ⟨η, -, q, lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 z
  obtain ⟨t, l, (pos : 0 < t)⟩ := ((exists_small_step N.chi g ((convex P).polar H) (ENNReal.ofReal_pos.1 q)).and_eventually self_mem_nhdsWithin).exists
  filter_upwards [Ioo_mem_nhdsGT pos] with δ ⟨a, b⟩
  refine (Rk.mono_left (sec_mono N (g' := g + margin H t) (add_le_add le_rfl (smul_le_smul_of_nonneg_right (abs_le_abs_of_nonneg a.le b.le) p)))).trans
    (ENNReal.le_of_add_le_add_right (Rk_ne_top (N.fg g) ⊥) ?_)
  grw [Rk.add_of_le (sec_mono N (g' := g + margin H t) (le_add_of_nonneg_right (smul_nonneg (abs_nonneg t) p))) bot_le, Rk_sec, Rk_sec, ← lt, ← ENNReal.ofReal_add_le]
  exact ENNReal.ofReal_le_ofReal (by simpa [margin, abs_of_pos pos, add_comm η] using l)

theorem carries (p : 0 ≤ H.1) (l : g.1.1 + D ≤ g'.1.1) (F) : 𝕊.Carries D H (finiteCoordinateProj F (N.sec g)) (finiteCoordinateProj F (N.sec g')) := fun ε z => by
  filter_upwards [(tendsto_margin N p g').eventually_le_const z, self_mem_nhdsWithin] with δ le pos s m
  refine (leak_invarianceDefect_few_le ..).trans ((Rk.mono_left (Submodule.map_le_iff_le_comap.2 fun _ => smul_mem_sec N m ?_)).trans le)
  rw [← add_assoc, ← coe_margin pos]; exact add_le_add l le_rfl

theorem tendsto_quotientImageDimLeak_nearby (big : X.IsBig H) (c : IsConvex D) (l : g.1.1 + D ≤ g'.1.1) (F) :
    Tendsto (quotientImageDimLeak (finiteCoordinateProj F (N.sec g)) (finiteCoordinateProj F (N.sec g')) <| 𝕊.act ·) (Y.nearby D) (𝓝 0) :=
  (carries N big.nonneg l F).tendsto (carries N big.nonneg (add_zero g.1.1).le F) ((N.fg g).map _) c big

def up (g : Nef H) := (along (twice 𝕊.L)).up (N.sec g)

theorem sees (g) : ∃ k, (along (twice 𝕊.L)).Sees k (N.sec g) := (N.eventually_seen g).exists.imp fun _ => sees_along _ (N.fg g)

theorem fg_up (g) : (up N g).FG := Semi.fg _ (N.fg g)

theorem saturated_up (g) : Saturated (up N g) := saturated_of_fg (fg_up N g)

theorem nearby_smul_mem (big : X.IsBig H) (c : IsConvex D) (l : g.1.1 + D ≤ g'.1.1) {a : ℕ × ℕ → Y.Fn} (h : Tendsto a iteratedPairUltrafilter (Y.nearby D)) {ξ} (m : ξ ∈ up N g) :
    mk₂ (𝕊.act <| a ·) • ξ ∈ up N g' := limit_smul_mem (N.fg g') (N.seen g').choose_spec (fun F => (tendsto_quotientImageDimLeak_nearby N big c l F).comp h) m

end Room
end FormsAsCovers.Summit.Near
