import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.ApproximateSplitting

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Hodge
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Filtration (of_mem)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h g : Deg H} {K θ : ℝ}
  {R : Type} [Ring R] [BigLength R]

noncomputable abbrev thinOf (h : Deg H) (θ : ℝ) (E : (Y.all.axes H).Mod R) : ℝ := thin (injective Y H) h (θ • h) E

theorem thin_le_thinOf (n : h ∈ (Y.all.rich H).nef) (l : Dom (Y.all.rich H) (θ • h) g) (q : θ ≤ 1 / 2) (E : (Y.all.axes H).Mod R) :
    thin (injective Y H) h g E ≤ (1 + cost d 1) * thinOf h θ E := by
  obtain ⟨z, mem, u⟩ := Y.exists_central (U := (θ • h - g : Deg H).1) (by exact l.2)
  have i : Y.all.of (θ • h - g) z ∈ injective Y H := ⟨_, _, mem, u, rfl⟩
  exact thin_mono n (.of_le (x := 2 * θ) n ((Dom.refl l.nef).sub l).congr (by linarith)) (of_mem (θ • h - g) _)
    (fun _ j => ⟨mul_mem_injective i j, mul_mem_injective j i⟩) (add_sub_cancel ..) E

theorem thin_le_thinAt (n : h ∈ (Y.all.rich H).nef) (l : Dom (Y.all.rich H) (θ • h) g) (q : θ ≤ 1 / 2) (E : Y.Cx H) :
    thin (injective Y H) h g E ≤ (1 + cost d 1) * thinAt h θ E := thin_le_thinOf n l q E

theorem along_le_narrow (n : h ∈ (Y.all.rich H).nef) (pos : 0 ≤ g.1) (dom : Dom (Y.all.rich H) (K • h) g) (z : 0 ≤ θ) (l : θ ≤ 1) (eff : X.Effective (θ • h.1 - g.1))
    (E : (Y.all.axes H).Mod R) : loss h g (Y.all.of g 1) E ≤ (1 + cost d (K + 1)) * thinOf h θ E := by
  obtain ⟨t, unit, k⟩ := eff Y
  have m : t ∈ Y.all.sec ↑(θ • h) := one_mul t ▸ k.mem (D := θ • h.1) (Divisors.smul_mem z n) (by simpa) (Y.all.one le_rfl)
  have := cost_twist_constant_pos d (K + 1)
  grw [thinOf, ← loss_le_thin (U := injective Y H) ⟨_, _, m, unit, rfl⟩ (of_mem ..)]
  exact loss_le_of_broad n pos (dom.sub (.of_abs (x := θ) (y := 1) n (by rwa [abs_of_nonneg z]))).congr m k E

variable (X) in
set_option maxHeartbeats 800000 in
theorem exists_pole_split [NeZero d] (one : 1 ≤ K) : ∃ C > 0, ∀ K' ≥ (0 : ℝ), ∃ Λ > 0, ∀ {Y : X.Over} {H} {q Ω W W' : Deg H} {θ θ' : ℝ}, IsAmple (Y.all.rich H) q →
    Ω ∈ (Y.all.rich H).nef → 0 ≤ Ω.1 → Dom (Y.all.rich H) (K • q) W → W' ∈ (Y.all.rich H).nef → W'.1 = W.1 ⊔ 0 → Dom (Y.all.rich H) (K' • q) W' →
    θ ∈ Set.Ioc 0 (1 / 2) → θ' ∈ Set.Ioc 0 1 → X.Effective (θ • q.1 - (Ω.1 - W.1)⁺) → X.Effective (θ' • q.1 - (0 - W.1)⁺) → 
    ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (E : (Y.all.axes H).Mod R), ∃ I N,
      IsSplit (Y.all.rich H) (q + Ω) q Λ ((Y.all.cox H).form W') E I N ∧
      size (q + Ω) I ≤ C * (size q E + thinOf (q + Ω) θ E) + Λ * thinOf (q + Ω) θ' E ∧ size (q + Ω) N ≤ C * size (q + Ω) E + Λ * thinOf (q + Ω) θ' E := by
  obtain ⟨C, z, split⟩ := exists_near_split X one
  have c₁ := cost_twist_constant_pos d 1; have c₂ := cost_twist_constant_pos d 2; have c₃ := hypersurfaceConstantCost_pos (r := d)
  refine ⟨cost d 1 * C * cost d 2 * (1 + cost d 1), by positivity, fun K' z' => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 2 + K⁻¹ * (K' + K) := ⟨_, rfl⟩
  have two : 2 ≤ L := hL ▸ le_add_of_nonneg_right (by positivity)
  have c₄ := cost_twist_constant_pos d L; have c₅ := cost_twist_constant_pos d (L + 1)
  obtain ⟨B, hB⟩ : ∃ B, B = hypersurfaceConstantCost d * (cost d L * (1 + cost d (L + 1))) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  obtain ⟨Λ, y, l₁, l₂⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (changeCostConstant d L * C)).and (eventually_ge_atTop (cost d 1 * C * (2 + cost d 1) * B)))).exists
  refine ⟨Λ, y, fun {Y H q Ω W W' θ θ'} am nef pos dom nW eq dom' m m' eff eff' R _ _ _ E => ?_⟩
  obtain ⟨V, hV⟩ : ∃ V, V = K⁻¹ • (W' - W) := ⟨_, rfl⟩
  have K0 := one_pos.trans_le one
  have n := am.nef; have n' := (am.add nef).nef
  have lift {x : ℝ} {g} (d : Dom (Y.all.rich H) (x • q) g) (l : x ≤ L) : Dom (Y.all.rich H) (L • (q + Ω)) g :=
    ((d.of_le n l).add (.zero ((Y.all.rich H).nef.smul_mem (zero_le_two.trans two) nef))).congr
  have dV : Dom (Y.all.rich H) ((K⁻¹ * (K' + K)) • q) V := hV ▸ ((dom'.sub dom).smul (inv_pos.2 K0).le).congr
  have key : K • (q + V) = K • q - W + W' := by rw [smul_add, hV, smul_inv_smul₀ K0.ne']; abel
  have nV : q + V ∈ (Y.all.rich H).nef := inv_smul_smul₀ K0.ne' (q + V) ▸ (Y.all.rich H).nef.smul_mem (inv_pos.2 K0).le (key ▸ add_mem dom.2 nW)
  have am' : IsAmple (Y.all.rich H) (q + q + V) := add_assoc q q V ▸ am.add nV
  have dq : Dom (Y.all.rich H) (q + q + V) q := ((Dom.refl n).add (.zero nV)).congr
  have value : V.1 = K⁻¹ • (0 - W.1)⁺ := by rw [hV, Submodule.coe_smul, Submodule.coe_sub, eq, sup_sub, sub_self, sup_comm]; rfl
  have narrow {x : ℝ} (l : θ ≤ x) : Dom (Y.all.rich H) (x • q) (θ • q) := .of_abs n (by rwa [abs_of_pos m.1])
  have θ1 : θ ≤ 1 := by linarith only [m.2]
  obtain ⟨I, N, s, sz⟩ := split (W := W') (g := θ • q) am' nef pos (eq ▸ le_sup_right)
    (.of_nef nW (by convert add_mem ((Y.all.rich H).nef.smul_mem K0.le n) dom.2 using 1; rw [add_assoc, smul_add, key]; abel)) (Divisors.smul_mem m.1.le n)
    (dq.trans (narrow θ1).congr) (eff.mono (sub_le_sub_left (posPart_mono (sub_le_sub_left (eq ▸ le_sup_left) _)) _)) E
  have d₁ : Dom (Y.all.rich H) ((1 : ℝ) • (q + q + V + Ω)) (q + Ω) := (dq.add (.refl nef)).congr
  have d₂ : Dom (Y.all.rich H) ((2 : ℝ) • (q + Ω)) (q + q + Ω) := (((Dom.refl n).add (.refl n')).add (.zero nef)).congr
  have d₃ : Dom (Y.all.rich H) ((2 : ℝ) • q) (q + q) := ((Dom.refl n).add (.refl n)).congr
  have d₄ := lift dV (by linarith only [hL])
  have slight : hypersurfaceConstantCost d * loss (L • (q + Ω)) V (Y.all.of V 1) E ≤ B * thinOf (q + Ω) θ' E := by
    have := along_le_narrow n' (value ▸ smul_nonneg (inv_pos.2 K0).le (posPart_nonneg _)) d₄ m'.1.le m'.2 (eff'.mono (sub_le_sub
      (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right pos) m'.1.le) (value ▸ smul_le_of_le_one_left (posPart_nonneg _) (inv_le_one_of_one_le₀ one)))) E
    grw [loss_le n' (.refl d₄.nef), this, hB]; simp only [mul_assoc, le_refl]
  have sizes {a} (da : Dom (Y.all.rich H) (L • (q + Ω)) a) : size (a + V) E ≤ size a E + B * thinOf (q + Ω) θ' E :=
    sub_le_iff_le_add'.1 ((le_of_abs_le (abs_size_sub_le (e := .of (Y.all.cen V 1) (of_mem V 1)) d₄ da E)).trans slight)
  have t₁ : 0 ≤ thinOf (q + Ω) θ E := thin_nonneg ..
  have t₂ : 0 ≤ thinOf (q + Ω) θ' E := thin_nonneg ..
  have s₁ := size_nonneg q E; have s₂ := size_nonneg (q + Ω) E
  have thins : thin (injective Y H) (q + q + Ω + V) (θ • q) E ≤ cost d 2 * ((1 + cost d 1) * thinOf (q + Ω) θ E) + (1 + cost d 1) * (B * thinOf (q + Ω) θ' E) := by
    refine thin_le_of (by positivity) fun s u mem => (loss_add_le (y := .of (Y.all.cen V 1) (of_mem V 1)) d₄ (d₂.of_le n' two)
      (lift (narrow θ1) (one_le_two.trans two)) s E).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left slight (by positivity)))
    grw [loss_le n' d₂, loss_le_thin u mem, thin_le_thinOf n' (g := θ • q) ((narrow le_rfl).add (.zero ((Y.all.rich H).nef.smul_mem m.1.le nef))).congr m.2]
  refine ⟨I, N, (s.change (am'.add nef).nef n' (one_le_two.trans two) (d₁.of_le (am'.add nef).nef (one_le_two.trans two)) ?_ dq).mono l₁, ?_, ?_⟩
  · rw [hL]; exact ((d₂.add dV).add (.zero ((Y.all.rich H).nef.smul_mem (show 0 ≤ K⁻¹ * (K' + K) by positivity) nef))).congr
  · grw [size_le (am'.add nef).nef d₁, sz, add_right_comm _ V, thins, sizes (lift d₃ two), size_le n d₃, ← l₂]
    linarith only [show 0 ≤ cost d 1 * C * cost d 2 * cost d 1 * size q E by positivity]
  · grw [size_le (am'.add nef).nef d₁, s.kernel_le.size, add_right_comm _ V, sizes (d₂.of_le n' two), size_le n' d₂, ← l₂]
    linarith only [show 0 ≤ cost d 1 * C * cost d 1 * (cost d 2 * size (q + Ω) E + B * thinOf (q + Ω) θ' E) by positivity,
      show 0 ≤ cost d 1 * C * B * thinOf (q + Ω) θ' E by positivity]

end FormsAsCovers.Summit.Robustness.Hodge
