import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Embedding.ScalarZeroEstimate
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Embedding.UnitSubstitution
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.Main

noncomputable section

namespace FormsAsCovers.Blur.Thick.Embed
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology FormsAsCovers.Blur.True
open QuaternionForms hiding red ulim
open FormsAsCovers.Blur.Dense (SquareField valuations)
open Submodule (span)
open scoped Pointwise Grand.Volume

theorem exists_rank_ge {K F : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] {P : Set F} {Y : Submodule Kᵐᵒᵖ F} {Λ ε : ℝ} (f : P.Finite) (p : 0 < Λ) (q : 0 < ε)
    (many : 1 - ε ≤ excess K Λ P ∅) (few : Rk (span Kᵐᵒᵖ P) Y ≤ .ofReal (Λ * ε)) : ∃ σ ∈ span Kᵐᵒᵖ P ⊓ Y, 1 - 3 * ε ≤ ‖σ‖ := by
  obtain ⟨σ, m, l⟩ := Dense.exists_sample_le f (inf_le_left (b := Y)) ((Rk.self_inf ..).trans_le few) (mul_pos p q).le (mul_pos p q)
  have : Close K ‖σ‖ (Λ * (ε + ε)) P ∅ := ⟨by positivity, σ, le_rfl, mul_add Λ ε ε ▸ l⟩
  exact ⟨σ, m, by linarith [this.excess (by positivity)]⟩

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {β : Set (Diagonal.Label n)} {μ : Law L n} {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)}
  {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} {Q : HodgeSquare M}

local notation "𝔽" => Op (Sht (matrices L) n)
local notation "𝕂" => Op (SubField.lin (Ground.k (ground 𝓖)))

section
variable (gen : Q.IsGenerated) (sharp : μ.IsSharp 𝓖) (within : μ.Within β) (compact : IsCompact β)
include gen sharp within compact

set_option maxHeartbeats 1600000 in
theorem exists_narrow : ∃ t > (0 : ℚ), ∃ η > 0, ∀ t', ∀ᶠ i in late, ∀ σ ∈ span 𝕂ᵐᵒᵖ (tens (Q.y '' M.X.tower.pad (fun _ => t) i) (Q.x '' M.X.tower.pad t' i)), 1 - η < ‖σ‖ →
    ∃ (E : Type) (_ : VField E) (z : Q.F →ₒ E), (∃ h ∈ β ∩ {h | h.1 ∈ special n}, Q.pair.IsContact z h) ∧ 1 / 3 ≤ rks (1 / 2) (z σ) := by
  let _ := algebraAlong ℚ (Variety.emb (Sht.Ground L n) 𝔽)
  let _ := algebraAlong ℚ (OpHom.ofFEmb (SquareField.snd L n))
  obtain ⟨R, 𝓢, e, f, j, H, -, val, Θ, J, U, B, g, scalar, eqx, -, -, -, -, pad, narrow, -⟩ := M.made
  obtain ⟨η, η0, precise⟩ := exists_precision (W := V × V) (Powers.Vol.comap (((ground 𝓖).fibre 𝓖).monos 𝓢) f) sharp within compact
  obtain ⟨t, t0, δ, δ0, slim⟩ := exists_eventually_tinySet_mul H η0
  obtain ⟨m, small⟩ := exists_nat_one_div_lt δ0
  obtain ⟨χ, char, rank, extend⟩ := exists_extension gen
  obtain ⟨π, back⟩ := j.toRatLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 fun a b e =>
    Subtype.ext (Exponent.ext ((val a).symm.trans ((congrArg Subtype.val e).trans (val b)))))
  replace back (a) : π (j a) = a := congr($back a)
  refine ⟨t, t0, η, η0, fun t' => ((narrow m).and (M.pad t')).mono fun i ⟨⟨r, T, _, base, tiny⟩, mono⟩ σ mem big => ?_⟩
  obtain ⟨S, c, s, eq⟩ := Submodule.mem_span_set'.1 mem
  have (p : Fin S) : ∃ φ ∈ Toric.points (H.body (g i).1 fun _ => t), ∃ x ∈ T, ∃ v b,
      c p • (s p).1 = Q.y (Θ fun _ => t) * (Q.y (M.x (j (φ + x.1)) * Variety.emb 𝔽 _ (ev (r⁻¹ • x.2))) * Q.x (M.x v * Variety.emb 𝔽 _ b)) := by
    obtain ⟨_, ⟨a, ma, rfl⟩, _, ⟨b, mb, rfl⟩, e⟩ := mem_tens.1 (s p).2
    obtain ⟨_, ⟨v, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := mono mb
    rw [pad, Polar.pad, ite_eq_left (show Pos fun _ : Unit => t from fun _ => t0)] at ma
    obtain ⟨_, ⟨_, ⟨φ, mφ, rfl⟩, a, ma, rfl⟩, rfl⟩ := ma
    obtain ⟨x, mx, (k : M.x (j x.1) * Variety.emb 𝔽 _ x.2 = r • a)⟩ := base ⟨a, ma, rfl⟩
    rw [← inv_smul_eq_iff, smul_mul', (M.scalar _).fixed, ← map_smul (Variety.emb 𝔽 M.X.F)] at k
    refine ⟨φ, mφ.2, x, mx, v, od b * Variety.emb 𝕂 𝔽 (c p).unop, (congrArg₂ (· * ·) e.symm (Q.isSquare.x_emb (c p).unop).symm).trans ?_⟩
    rw [← mul_assoc (Q.y _), ← map_mul Q.y, mul_assoc (ev _), ← map_ev, ← map_oddEmbedding, ← map_mul Q.x]
    refine congrArg₂ (Q.y · * Q.x ·) ?_ ?_
    · simp only [← k, eqx, AddChar.compAddMonoidHom_apply, map_mul, (scalar _).ev_eq, (M.scalar _).ev_eq, map_add, M.x.map_add_eq_mul, mul_assoc, map_ev]
    · simp only [map_mul, (M.scalar _).odd_eq_self, M.adjoins.tower, mul_assoc, map_oddEmbedding]
  choose φ mφ x mx v b term using this
  simp only [term, ← Finset.mul_sum] at eq
  have unit := ((scalar fun _ => t).map Q.y).isUnit
  rw [← eq, rank_unit_mul unit] at big
  obtain ⟨z, z₀, ext, label, good⟩ := precise χ (π.toAddMonoidHom.comp (.fst V V)) (Fin S) (fun p => (j (φ p + (x p).1), v p)) (fun p => ev (r⁻¹ • (x p).2)) b char (fun ι _ s u mono apart => by
    obtain ⟨o, copy⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.even (Set.countable_range fun p => r⁻¹ • (x p).2)
    replace copy (p) : ev (r⁻¹ • (x p).2) = (o * r⁻¹) • (x p).2 := (copy _ ⟨p, rfl⟩).trans (mul_smul ..).symm
    generalize o * r⁻¹ = o at copy
    simp only [copy] at apart ⊢
    refine (slim (g i).1 ι (φ <| s ·) (fun p => (x (s p)).1) (fun p => (x (s p)).2) (fun p i => o⁻¹ • u p i) (fun _ => mφ _)
      (tiny.mono fun _ k => (k.mono small.le).subset (Set.range_subset_iff.2 fun p => by exact ⟨_, mx (s p), rfl⟩))
      (fun p => Volume.Monos.copy _ (back (φ (s p) + (x (s p)).1) ▸ mono p) fun _ => o⁻¹) fun p i => by simpa only [inv_smul_smul] using (apart p i).smul o⁻¹).exists.imp
      fun _ k => (k.copy o).subset (Set.range_subset_iff.2 fun p => by exact ⟨_, ⟨p, rfl⟩, by simp only [smul_mul', smul_inv_smul]⟩)) ((rank ..).eventually_const_le big)
  obtain ⟨E, _, w, contact, law⟩ := extend z z₀ ext
  refine ⟨E, ‹_›, w, ⟨_, ⟨label, z.special⟩, contact⟩, ((law ..).le_rks good).trans (le_of_eq_of_le ?_ (rks_int_mul_le (a := w (Q.y (Θ (-fun _ => t)))) (contact.left _) ..))⟩
  rw [← eq, ← map_mul w, ← mul_assoc, ← map_mul Q.y, ← Θ.map_add_eq_mul, neg_add_cancel, Θ.map_zero_eq_one, map_one, one_mul]

set_option maxHeartbeats 800000 in
theorem exists_le_Rk [NeZero (2 * frank n - 2)] : ∃ t > (0 : ℚ), ∃ c > 0, ∀ s > (0 : ℚ), c * (s : ℝ) ^ (2 * frank n - 2) ≤
    (Rk (Q.tower.Γ (HodgeSquare.deg (t, s))) (⨆ (f) (_ : Q.pair.Nearly (β ∩ {h | h.1 ∈ special n}) 1 0 f) (D), Q.tower.im f (HodgeSquare.deg D))).toReal := by
  obtain ⟨t, t0, η, η0, h⟩ := exists_narrow gen sharp within compact
  generalize β ∩ {h | h.1 ∈ special n} = β at h
  have pv := Q.tower.v_pos
  refine ⟨t, t0, Q.tower.v * (t : ℝ) ^ (2 * frank n - 2) * (η / 12), by positivity, fun s s0 => ?_⟩
  have pos : Pos ![t, s] := Fin.forall_fin_two.2 ⟨t0, s0⟩
  have vol := mul_pos pv (pos.monomial (2 * frank n - 2))
  rw [show HodgeSquare.deg (t, s) = real ![t, s] by ext j; fin_cases j <;> simp [HodgeSquare.deg, real]]
  refine Dense.le_Rk_null Q.tower ![t, s] (Q.pair.Nearly β 1 0) HodgeSquare.deg (γ := 1 / 8) (by positivity) (by norm_num) fun J _ f near => ?_
  obtain ⟨ε, ε0, c, d⟩ := ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 8)).and
    (((continuous_const_mul (Fintype.card J : ℝ)).tendsto' 0 0 (mul_zero _)).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8))).exists_gt
  refine (eventually_all.2 fun j => (Diagonal.Pair.nearly_mk (P := Q.pair)).1 (near j) ε ε0).mono fun k null =>
    ((h fun _ => s).and (stable_lower (Q.tower.stable pos) vol le_rfl (c := 1 - η / 4) (by linarith))).mono fun i ⟨good, many⟩ a g w nw => le_of_not_ge fun few => ?_
  obtain ⟨σ, mem, big⟩ := exists_rank_ge (Q.tower.finite ..) (mul_pos (Nat.cast_pos.2 (Q.tower.κ_pos i)) vol) (by positivity) many
    (few.trans_eq (congrArg _ (by simp only [monomial, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)))
  obtain ⟨E, _, z, contact, low⟩ := good σ mem.1 (by linarith)
  obtain ⟨b, mb, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.1 mem.2
  have := ((Dense.vanishes_row Q (f := (f · k)) (by linarith) null a i).copy (γ := 1 / 8) g (by rwa [zero_add]) E z contact).rks_le (Set.mem_image_of_mem z mb)
  grw [rks_mono _ (show (1 / 2 : ℝ) ≤ 7 / 8 by norm_num), map_add, rks_add_le, this, rks_le_rank, OpHom.rank_map, rank_mul_le_left] at low
  linarith

theorem isThick_of_sharp [NeZero (2 * frank n - 2)] {Θ : ℕ → V} (mem : ∀ i, (Θ i).1 ∈ thetas n) : (Q.square mem).IsThick (β ∩ {h | h.1 ∈ special n}) := by
  obtain ⟨r, r0, c, c0, h⟩ := exists_le_Rk gen sharp within compact
  generalize β ∩ {h | h.1 ∈ special n} = β at h
  refine ⟨r, by positivity, c / 2 ^ (2 * frank n - 2), by positivity, (eventually_ge_atTop 1).mono fun s big => ?_⟩
  obtain ⟨t, t0, hi, lo⟩ : ∃ t > (0 : ℚ), t ≤ s ∧ s / 2 ≤ t := let ⟨t, a, b⟩ := exists_rat_btwn (half_lt_self (one_pos.trans_le big)); ⟨t, Rat.cast_pos.1 (lt_trans (by positivity) a), b.le, a.le⟩
  calc _ = c * (s / 2) ^ (2 * frank n - 2) := by rw [show (Q.square mem).d = 2 * frank n - 2 from rfl, div_pow]; ring
    _ ≤ c * (t : ℝ) ^ (2 * frank n - 2) := by gcongr
    _ ≤ (Q.square mem).length β 1 (r, t) := (h t t0).trans_eq (Dense.length_square Q mem _).symm
    _ ≤ (Q.square mem).length β 1 (r, s) := Diagonal.Square.length_mono subset_rfl le_rfl (Prod.mk_le_mk.2 ⟨le_rfl, hi⟩)

theorem exists_isContact : ∃ (E : Type) (_ : VField E) (z : Q.F →ₒ E), ∃ h ∈ β ∩ {h | h.1 ∈ special n}, Q.pair.IsContact z h := by
  let _ := algebraAlong ℚ (Variety.emb (Sht.Ground L n) 𝔽)
  let _ := algebraAlong ℚ (OpHom.ofFEmb (SquareField.snd L n))
  obtain ⟨t, m, -, φ, e⟩ := exists_embeds sharp within compact (ι := Unit) (a := 1) (b := 1) (θ := 0) (by norm_num [rks_one, (isMean μ).const])
  obtain ⟨E, i, z, c, -⟩ := (exists_extension gen).choose_spec.2.2 t _ (extends_values e)
  exact ⟨E, i, z, _, ⟨m, t.special⟩, c⟩

end

theorem exists_compact (m : β ∈ 𝓝 1) : ∃ γ ∈ 𝓝 1, γ ⊆ β ∧ IsCompact γ :=
  have : LocallyCompactSpace (Diagonal.Label n) := IsClosed.locallyCompactSpace (s := (Diagonal.Label n : Set (GL (Fin n) 𝔸)))
    (.inter (by apply isClosed_linearGL) (isClosed_eq 𝔸.continuous_absDet continuous_const))
  local_compact_nhds m

theorem isThick [NeZero (2 * frank n - 2)] (h : ∀ β ∈ 𝓝 1, ∃ μ : Law L n, μ.Within β ∧ μ.IsSharp 𝓖) (gen : Q.IsGenerated) {Θ : ℕ → V} (mem : ∀ i, (Θ i).1 ∈ thetas n) (m : β ∈ 𝓝 1) :
    (Q.square mem).IsThick (β ∩ {h | h.1 ∈ special n}) ∧ ∃ (E : Type) (_ : VField E) (z : Q.F →ₒ E), ∃ h ∈ β ∩ {h | h.1 ∈ special n}, Q.pair.IsContact z h := by
  obtain ⟨γ, m, sub, compact⟩ := exists_compact m
  obtain ⟨μ, within, sharp⟩ := h γ m
  obtain ⟨t, p, c, q, l⟩ := isThick_of_sharp gen sharp within compact mem
  obtain ⟨E, i, z, h, m, contact⟩ := exists_isContact gen sharp within compact
  exact ⟨⟨t, p, c, q, l.mono fun _ l => l.trans (Diagonal.Square.length_mono (Set.inter_subset_inter_left _ sub) le_rfl le_rfl)⟩, E, i, z, h, ⟨sub m.1, m.2⟩, contact⟩

end FormsAsCovers.Blur.Thick.Embed
