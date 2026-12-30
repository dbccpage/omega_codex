import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Rees
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Square
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.SoundFrames.InvertibleSections
namespace FormsAsCovers.Blur.True
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Equation
open Grand.Variety (late)
open Grand.Toric (points)
open scoped Pointwise

variable {n : ℕ} [HasField n]

theorem exists_absorbs (Φ : criterion n) : ∃ θ ∈ thetas n, ∃ N : ℕ, N ≠ 0 ∧ ∀ ψ ∈ Φ.1, Hodge.IsTheta (θ + (N : ℝ)⁻¹ • ψ.mirror.mirror.val) := by
  have := ((exists_generic_criterion n).choose_spec.2.1 _ Φ.2).1.fintype
  obtain ⟨θ, t, e, z, N, ne, all⟩ := Blur.Volume.exists_absorb (fun ψ : Φ.1 => ψ.1.mirror.mirror.val) fun ψ x => by simp
  exact ⟨θ, ⟨t, z, by rw [← Test.mirror_apply_zero, e, z]⟩, N, ne, fun ψ m => all ⟨ψ, m⟩⟩

variable (n) in
def majorants : Set (Grand.Test (Fin n) ℝ) := ⋃ Φ : criterion n, insert (exists_absorbs Φ).choose ((·.mirror.mirror.val) '' Φ.1)

variable (n) in
theorem countable_majorants : (majorants n).Countable :=
  have h := (exists_generic_criterion n).choose_spec
  have : Countable (criterion n) := h.1.to_subtype
  Set.countable_iUnion fun Φ => (((h.2.1 _ Φ.2).1.image _).insert _).countable

variable {L : Lin} [World L] [Arith L] [NeZero n] [NeZero (2 * frank n - 2)] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)}
  {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} (M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A)

set_option maxHeartbeats 800000 in
theorem HodgeModel.remote_generates (sub : majorants n ⊆ V) (Φ : criterion n) {t : ℚ} (p : 0 < t) :
    QuaternionForms.Rk (M.X.tower.Γ fun _ => t) (⨆ s ∈ {s | ∃ (ψ : Exponent n) (m : ψ.val ∈ V), (∀ c : Chain n, ∃ φ ∈ Φ.1, c.val φ ≤ c.val ψ) ∧ UltraPower.diag late (M.x ⟨_, m⟩) = s},
      M.X.tower.im s fun _ => t) = 0 := by
  obtain ⟨Y, H, i, o, origin, val, toric, body, mono⟩ := M.remote
  obtain ⟨fin, valid⟩ := (exists_generic_criterion n).choose_spec.2.1 _ Φ.2
  have := fin.fintype
  have ne : Φ.1.Nonempty := by_contra fun no => by
    have one : Pos (1 : Unit → ℚ) := fun _ => one_pos
    obtain ⟨k, big⟩ := ((H.tendsto one).eventually_const_lt (mul_pos H.v_pos (one.monomial _))).exists
    have b := H.isPolytope one.le k
    refine big.not_ge ((mono _ _ b (b.ratCast_smul le_rfl) (H.body_nonneg one.le k) (by simp) (valid.mono fun _ ⟨ψ, m, _⟩ => (no ⟨ψ, m⟩).elim)).trans ?_)
    rw [Grand.Volume.vol, Chow.of_ratCast_smul b.toric, Rat.cast_zero, zero_smul, zero_pow (NeZero.ne _), map_zero, zero_div]
  have := ne.to_subtype
  obtain ⟨ψ₀⟩ := id this
  have mθ := sub (Set.mem_iUnion.2 ⟨Φ, Set.mem_insert ..⟩)
  obtain ⟨theta, N, z, absorb⟩ := (exists_absorbs Φ).choose_spec
  generalize (exists_absorbs Φ).choose = θ at mθ theta absorb
  let E := V.comap (Exponent.incl (n := n)).toAddMonoidHom.toRatLinearMap
  let e (ψ : Φ.1) : E := ⟨ψ.1.mirror.mirror, sub (Set.mem_iUnion.2 ⟨Φ, .inr ⟨ψ, ψ.2, rfl⟩⟩)⟩
  let G (c : Chain n) : Val E := (-c.val).comp E.subtype.toAddMonoidHom
  have order (c ψ) : G c (e ψ) = -c.val ψ.1 := congrArg Neg.neg <| by
    change c.G (Test.mirror (Test.mirror _)) = c.G ψ.1.val
    rw [← Chain.mirror_G, ← Chain.mirror_G]; rfl
  let χ : E := ⟨⟨θ - o, by simp [theta.2.1, origin.2.1], by simp [MeasureTheory.integral_sub θ.integrable o.1.integrable, theta.2.2, origin.2.2]⟩, V.sub_mem mθ o.2⟩
  have inside (ψ) : ∀ᶠ k in atTop, χ + (N : ℚ)⁻¹ • e ψ ∈ points (H.body k 1) := by
    obtain ⟨k, m⟩ := body (χ + (N : ℚ)⁻¹ • e ψ) <| by
      rw [show (o + i (χ + (N : ℚ)⁻¹ • e ψ)).1 = θ + (N : ℝ)⁻¹ • ψ.1.mirror.mirror.val by
        rw [map_add, map_rat_smul i, Submodule.coe_add, Submodule.coe_add, Submodule.coe_smul, val, val, ← add_assoc, show (N : ℝ)⁻¹ = algebraMap ℚ ℝ (N : ℚ)⁻¹ by simp]
        exact congrArg (· + _) (add_sub_cancel o.1 θ)]
      exact ⟨absorb ψ ψ.2, show θ 0 + _ * ψ.1.mirror.mirror.val 0 = 1 by rw [Exponent.apply_zero, mul_zero, add_zero, theta.2.1],
        (MeasureTheory.integral_add θ.integrable (((N : ℝ)⁻¹ • ψ.1.mirror.mirror).val.integrable)).trans (by rw [Exponent.integral_eq, theta.2.2, add_zero])⟩
    exact (eventually_ge_atTop k).mono fun _ l G => (m G).trans (H.body_mono zero_le_one l G)
  obtain ⟨k, inside⟩ := (eventually_all.2 inside).exists
  obtain ⟨Q, poly, le, top⟩ : ∃ Q : Val E → ℝ, IsPolytope Q ∧ (∀ (G : Val E) ψ, G (e ψ) - G (e ψ₀) ≤ Q G) ∧ ∀ G : Val E, ∃ ψ, Q G = G (e ψ) - G (e ψ₀) :=
    ⟨fun G => Finset.univ.sup' Finset.univ_nonempty fun ψ => G (e ψ - e ψ₀), .fun_finsetSup' _ fun _ _ => isPolytope_unit _,
      fun G ψ => Finset.le_sup'_of_le _ (Finset.mem_univ ψ) (map_sub ..).ge, fun G => (Finset.exists_mem_eq_sup' Finset.univ_nonempty _).imp fun _ h => h.2.trans (map_sub ..)⟩
  have nonneg : 0 ≤ Q := fun G => (sub_self _).ge.trans (le G ψ₀)
  have pos : Pos fun _ : Unit => t := fun _ => p
  have key := toric.Rk_monomials (χ := (N : ℚ) • χ + e ψ₀) (ψ := -e ψ₀) (a := (N : ℚ) • 1) (k := k) poly nonneg pos (smul_nonneg N.cast_nonneg zero_le_one) (fun G => by
    obtain ⟨ψ, eq⟩ := top G
    have l := mul_le_mul_of_nonneg_left (inside ψ G) (Rat.cast_nonneg (K := ℝ).2 (N.cast_nonneg (α := ℚ)))
    rw [Toric.lin_apply, ← Val.map_rat, smul_add, smul_inv_smul₀ (Nat.cast_ne_zero.2 z), map_add] at l
    rw [H.body_smul, Pi.smul_apply, smul_eq_mul, eq, map_add]; linarith) fun k =>
      mono _ _ ((IsPolytope.sup (isPolytope_unit _) poly).add (H.isPolytope pos.le k)) (poly.add (H.isPolytope pos.le k)) (add_nonneg (le_sup_of_le_right nonneg) (H.body_nonneg pos.le k))
        (add_nonneg nonneg (H.body_nonneg pos.le k)) <| valid.mono fun c ⟨ψ, m, l⟩ => add_le_add (sup_le (show G c.1 (-e ψ₀) ≤ Q (G c.1) by
          rw [map_neg]; linarith [le (G c.1) ⟨ψ, m⟩, order c.1 ⟨ψ, m⟩]) le_rfl) le_rfl
  replace key := (QuaternionForms.Rk.map_le (M.X.tower.act (UltraPower.diag late (M.x.compAddMonoidHom i (e ψ₀)))) _ _).trans key.le
  rw [← Tower.monomials_add, ← Tower.im_mul, ← map_mul (UltraPower.diag late), ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, map_one, Tower.im_one] at key
  refine bot_unique ((QuaternionForms.Rk.anti_right (iSup₂_le ?_)).trans key)
  rintro _ ⟨s, m, rfl⟩
  refine le_biSup (M.X.tower.im · fun _ => t) ⟨(e ψ₀ + s).1, (e ψ₀ + s).2, fun c => ?_, congrArg (UltraPower.diag late <| M.x ·) (Subtype.ext (val (e ψ₀ + s)).symm)⟩
  obtain ⟨ψ, eq⟩ := top (G c)
  exact ⟨ψ, ψ.2, neg_le_neg_iff.1 (show G c (e ψ₀ + s) ≤ _ by rw [map_add]; linarith [show G c s ≤ Q (G c) from m (G c), order c ψ])⟩

variable {M} in
set_option maxHeartbeats 800000 in
theorem HodgeSquare.seesRemote (S : HodgeSquare M) {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n) (sub : majorants n ⊆ V) :
    SeesRemote (S := S.square mem) M.x := fun Φ m t p => by
  have gen := M.remote_generates sub ⟨Φ, m⟩ p
  let H : Set M.X.Lim := multiples (S := S.square mem) M.x Φ
  obtain ⟨σ, mσ, u, β, span, near⟩ := Sound.exists_fraction (Y := M.X.geometry) (Θ := HodgeSquare.theta M γ) (M.X.symmetric 𝔾).2 M.X.ample
    (fun t p => M.X.tower.scalar_mem <| (approx_nonneg (t := fun _ : Unit => t) fun _ => p).mono fun i l => (M.scalars (l ())).ge ⟨_, Set.smul_mem_smul_set (mem i), rfl⟩)
    (H := H) (T := t) (s := 1) (t := 0) (Rat.cast_pos.2 p) (by simpa only [map_one] using! M.X.tower.const_mem 1) (by
      rw [zero_add]
      change QuaternionForms.Rk (M.X.tower.Γ fun _ => t) (⨆ p : QuaternionForms.consts M.X.Lim × H, M.X.tower.im (p.1.1 * p.2.1) fun _ => t) = 0
      refine bot_unique ((QuaternionForms.Rk.anti_right (iSup₂_le fun s k => ?_)).trans gen.le)
      exact le_iSup_of_le (⟨1, one_mem _⟩, ⟨s, k⟩) (congrArg (M.X.tower.im · fun _ => t) (one_mul s)).ge)
  refine ⟨σ, S.mem_sec₁ mem mσ, u, β, AddSubmonoid.closure_mono ?_ span, by rwa [one_mul] at near⟩
  rintro _ ⟨_, ⟨c, const, s, k, rfl⟩, b, mb, rfl⟩
  refine ⟨s, k, c * b, S.mem_sec₁ mem (const_mul_mem const mb), ?_⟩
  obtain ⟨ψ, _, -, rfl⟩ := k
  exact ((((M.scalar _).map (UltraPower.diag late)).commute c).left_comm b).trans (mul_assoc ..).symm

end FormsAsCovers.Blur.True
