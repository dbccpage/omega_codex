import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.StrongNormOfTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.Main

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Strong
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Filter Topology Set
open Transport hiding along
open Robustness.Hodge (Under HasDeepSizeBound thinOf)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Tests.Space (polar)
open FormsAsCovers.Tests.Filtration (of_mem)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {R : Type} [Ring R] [BigLength R] {E F : (Y.all.axes H).Mod R}
  {b g h h' k : Deg H} {a c m r K : ℝ} {ω : ℝ → ℝ}
open Robustness.Hodge hiding HasNorm KilledByDivisor exists_pole_split exists_hodge

theorem along_le_thin (n : h ∈ (Y.all.rich H).nef) (pos : 0 ≤ g.1) (dom : Dom (Y.all.rich H) (K • h) g) (c : IsConvex k.1) (l : Dom (Y.all.rich H) h k) (eff : X.Effective (k.1 - g.1))
    (E : (Y.all.axes H).Mod R) : loss h g (Y.all.of g 1) E ≤ (1 + cost d (K + 1)) * thin (injective Y H) h k E := by
  obtain ⟨t, unit, broad⟩ := eff Y
  have m : t ∈ Y.all.sec k := one_mul t ▸ broad.mem (D := k.1) c (by simpa) (Y.all.one le_rfl)
  have := cost_twist_constant_pos d (K + 1)
  grw [← loss_le_thin (U := injective Y H) ⟨_, _, m, unit, rfl⟩ (of_mem ..)]
  exact loss_le_of_broad n pos (dom.sub l).congr m broad E

variable (X) in
set_option maxHeartbeats 800000 in
theorem exists_pole_split [NeZero d] (one : 1 ≤ K) : ∃ C > 0, ∀ K' ≥ (0 : ℝ), ∃ Λ > 0, ∀ {Y : X.Over} {H} {q Ω W W' g g' : Deg H}, IsAmple (Y.all.rich H) q →
    Ω ∈ (Y.all.rich H).nef → 0 ≤ Ω.1 → Dom (Y.all.rich H) (K • q) W → W' ∈ (Y.all.rich H).nef → W'.1 = W.1 ⊔ 0 → Dom (Y.all.rich H) (K' • q) W' →
    IsConvex g.1 ∧ Dom (Y.all.rich H) q g → IsConvex g'.1 ∧ Dom (Y.all.rich H) q g' → X.Effective (g.1 - (Ω.1 - W.1)⁺) → X.Effective (g'.1 - (0 - W.1)⁺) → 
    ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (E : (Y.all.axes H).Mod R), ∃ I N,
      IsSplit (Y.all.rich H) (q + Ω) q Λ ((Y.all.cox H).form W') E I N ∧
      size (q + Ω) I ≤ C * (size q E + thin (injective Y H) (q + Ω) g E) + Λ * thin (injective Y H) (q + Ω) g' E := by
  obtain ⟨C, z, split⟩ := exists_near_split X one
  have c₁ := cost_twist_constant_pos d 1; have c₂ := cost_twist_constant_pos d 2; have c₃ := hypersurfaceConstantCost_pos (r := d)
  refine ⟨cost d 1 * C * cost d 2 * (1 + cost d 1), by positivity, fun K' z' => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 2 + K⁻¹ * (K' + K) := ⟨_, rfl⟩
  have two : 2 ≤ L := hL ▸ le_add_of_nonneg_right (by positivity)
  have c₄ := cost_twist_constant_pos d L; have c₅ := cost_twist_constant_pos d (L + 1)
  obtain ⟨B, hB⟩ : ∃ B, B = hypersurfaceConstantCost d * (cost d L * (1 + cost d (L + 1))) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  obtain ⟨Λ, y, l₁, l₂⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (changeCostConstant d L * C)).and (eventually_ge_atTop (cost d 1 * C * (2 + cost d 1) * B)))).exists
  refine ⟨Λ, y, fun {Y H q Ω W W' g g'} am nef pos dom nW eq dom' m m' eff eff' R _ _ _ E => ?_⟩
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
  obtain ⟨I, N, s, sz⟩ := split (W := W') (g := g) am' nef pos (eq ▸ le_sup_right)
    (.of_nef nW (by convert add_mem ((Y.all.rich H).nef.smul_mem K0.le n) dom.2 using 1; rw [add_assoc, smul_add, key]; abel)) m.1
    (dq.trans m.2) (eff.mono (sub_le_sub_left (posPart_mono (sub_le_sub_left (eq ▸ le_sup_left) _)) _)) E
  have d₁ : Dom (Y.all.rich H) ((1 : ℝ) • (q + q + V + Ω)) (q + Ω) := (dq.add (.refl nef)).congr
  have d₂ : Dom (Y.all.rich H) ((2 : ℝ) • (q + Ω)) (q + q + Ω) := (((Dom.refl n).add (.refl n')).add (.zero nef)).congr
  have d₃ : Dom (Y.all.rich H) ((2 : ℝ) • q) (q + q) := ((Dom.refl n).add (.refl n)).congr
  have d₄ := lift dV (by linarith only [hL])
  have slight : hypersurfaceConstantCost d * loss (L • (q + Ω)) V (Y.all.of V 1) E ≤ B * thin (injective Y H) (q + Ω) g' E := by
    have := along_le_thin n' (value ▸ smul_nonneg (inv_pos.2 K0).le (posPart_nonneg _)) d₄ m'.1 (m'.2.add (.zero nef)).congr (eff'.mono (sub_le_sub
      le_rfl (value ▸ smul_le_of_le_one_left (posPart_nonneg _) (inv_le_one_of_one_le₀ one)))) E
    grw [loss_le n' (.refl d₄.nef), this, hB]; simp only [mul_assoc, le_refl]
  have sizes {a} (da : Dom (Y.all.rich H) (L • (q + Ω)) a) : size (a + V) E ≤ size a E + B * thin (injective Y H) (q + Ω) g' E :=
    sub_le_iff_le_add'.1 ((le_of_abs_le (abs_size_sub_le (e := .of (Y.all.cen V 1) (of_mem V 1)) d₄ da E)).trans slight)
  have t₁ : 0 ≤ thin (injective Y H) (q + Ω) g E := thin_nonneg ..
  have t₂ : 0 ≤ thin (injective Y H) (q + Ω) g' E := thin_nonneg ..
  have s₁ := size_nonneg q E; have s₂ := size_nonneg (q + Ω) E
  have thins : thin (injective Y H) (q + q + Ω + V) g E ≤ cost d 2 * ((1 + cost d 1) * thin (injective Y H) (q + Ω) g E) + (1 + cost d 1) * (B * thin (injective Y H) (q + Ω) g' E) := by
    refine thin_le_of (by positivity) fun s u mem => (loss_add_le (y := .of (Y.all.cen V 1) (of_mem V 1)) d₄ (d₂.of_le n' two)
      (lift (x := 1) m.2.congr (one_le_two.trans two)) s E).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left slight (by positivity)))
    grw [loss_le n' d₂, loss_le_thin u mem, ← le_mul_of_one_le_left t₁ (le_add_of_nonneg_right c₁.le)]
  refine ⟨I, N, (s.change (am'.add nef).nef n' (one_le_two.trans two) (d₁.of_le (am'.add nef).nef (one_le_two.trans two)) ?_ dq).mono l₁, ?_⟩
  · rw [hL]; exact ((d₂.add dV).add (.zero ((Y.all.rich H).nef.smul_mem (show 0 ≤ K⁻¹ * (K' + K) by positivity) nef))).congr
  · grw [size_le (am'.add nef).nef d₁, sz, add_right_comm _ V, thins, sizes (lift d₃ two), size_le n d₃, ← l₂]
    linarith only [show 0 ≤ cost d 1 * C * cost d 2 * cost d 1 * size q E by positivity]

variable (X) in
set_option maxHeartbeats 800000 in
theorem exists_hodge [NeZero d] (one : 1 ≤ K) : ∃ C > 0, ∀ {H : (convex P).Convex} {𝒯} {b Ω : Deg H} {Q} {W : ℕ → _} {a}, X.IsBig H.1 → Grows 𝒯 → IsConvex b.1 → IsConvex Ω.1 → 0 ≤ Ω.1 →
    X.ExcessTendstoZero b atTop (fun _ => Ω) W → (∀ k, IsConvex (W k) ∧ X.AtMost b 0 (W k) ∧ IsConvex (K • Q - W k) ∧ W k ⊔ 0 ∈ Deg H ∧ HasNorm X 𝒯 0 {W k ⊔ 0} b 0) →
    0 ≤ a → Full X 𝒯 Ω ∅ a → HasNorm X 𝒯 Q ∅ b (C * a) := by
  obtain ⟨C, C0, split⟩ := exists_pole_split X one
  refine ⟨C, C0, fun {H 𝒯 b Ω Q W a} big grows nb nef pos late hW a0 full r r0 ω ω0 ε ε0 => ?_⟩
  have round (g : Deg H) : ∃ L > (0 : ℝ), ∀ {Y : X.Over} {h} {N : ℝ}, 0 ≤ N → Holds (X := X) h (polar H + N • b) r → Dom (Y.all.rich H) (L • h) g :=
    ((eventually_gt_atTop (0 : ℝ)).and ((tendsto_id.atTop_mul_const r0).eventually ((IsAmple.polar (A := X.self.all.rich H)).eventually g))).exists.imp fun L k =>
      ⟨k.1, fun p o => Holds.dom (X := X) (k := polar H) ⟨r0, H.2, o.round p nb⟩ k.1.le k.2⟩
  obtain ⟨L, L0, dΩ⟩ := round Ω
  have κ := cost_twist_constant_pos d (1 + L)
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt ε0 ((a * C + a + 1) * cost d (1 + L))
  have θ0 := lt_min (ω0 δ δ0) r0
  obtain ⟨k, eff⟩ := (late (big.smul θ0)).exists
  obtain ⟨cW, poles, inside, mem, edge⟩ := hW k
  obtain ⟨K', K0, dW⟩ := round ⟨_, mem⟩
  obtain ⟨Λ, Λ0, split⟩ := split K' K0.le
  have θ1 := lt_min (ω0 _ (div_pos δ0 Λ0)) r0
  have double : Tendsto (2 * ·) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) := by simpa using TendstoNhdsWithinIoi.const_mul two_pos (tendsto_id (x := 𝓝[>] (0 : ℝ)))
  filter_upwards [double.eventually (edge r r0 (ω := fun η => min (ω (η / 2)) (min 1 (η / 2) * r)) (fun η p => lt_min (ω0 _ (half_pos p)) (by positivity)) _ (div_pos δ0 Λ0)),
    Ioc_mem_nhdsGT δ0, Ioc_mem_nhdsGT (div_pos δ0 Λ0)] with ζ edge z z'
  filter_upwards [(tendsto_id.const_mul_atTop θ0).eventually eff, Model.Negligible.scale poles big θ1, eventually_ge_atTop 0, edge]
    with N eff eff' N0 edge Y R _ _ _ E h m o has steady _ τ admits
  have am : IsAmple (Y.all.rich H) h := ⟨r, r0, o.round N0 nb⟩
  have o' : Holds (X := X) (h + Ω) (polar H + N • b) r := ⟨r0, o.low, add_sub_right_comm h .. ▸ add_mem o.rest (by exact nef)⟩
  have narrow {θ} (p : 0 < θ) (l : θ ≤ r) : IsConvex (θ • (polar H + N • b)).1 ∧ Dom (Y.all.rich H) h (θ • (polar H + N • b)) :=
    ⟨(X.self.all.rich H).nef.smul_mem p.le o.low, one_smul ℝ h ▸ o.dom zero_le_one (.of_abs o.low (by rwa [abs_of_pos p, one_mul]))⟩
  obtain ⟨V, eV, dV⟩ := exists_deg Y (q := K • h) cW (Eq.subst (motive := IsConvex) (by push_cast; module) (Divisors.add_mem (Divisors.smul_mem (zero_le_one.trans one) has) inside))
  obtain ⟨I, J, s, le⟩ := split (Ω := Ω) (W' := ⟨_, mem⟩) am nef pos dV (Divisors.sup_mem cW (convex P).Convex.zero_mem) (by rw [eV]) (dW N0 o)
    (narrow θ0 (min_le_right ..)) (narrow θ1 (min_le_right ..)) (eff.mono (le_of_eq (by simp [eV, mul_smul]; rfl))) (eV ▸ eff') E
  have m0 := steady.nonneg
  replace steady := steady.change (h' := h + Ω) (K := 1 + L) am.nef (by positivity) ((Dom.refl am.nef).add (dΩ N0 o)).congr
  replace admits := grows (h' := h + Ω) (by rwa [add_sub_cancel_left]) admits
  grw [s.test (t := (τ ·.obj.chi)) fun _ _ _ e _ _ _ => (congrArg τ (funext fun a => chi_additive _ _ a e)).trans (map_add τ ..), abs_add_le,
    full (am.add nef) (by simpa using! am.nef) (steady.thick.under (o'.nef (Y := Y)) s.image_le) (by simp [IsAnnihilatedByEquations]) τ admits,
    edge o' (by rw [sub_zero]; exact o'.nef (Y := Y)) (steady.under o' s.kernel_le) (forall_eq.2 ⟨_, rfl, s.kills⟩) τ admits, le,
    steady.thin δ δ0 z.2 _ ⟨θ0, min_le_left ..⟩, steady.thin _ (div_pos δ0 Λ0) z'.2 _ ⟨θ1, min_le_left ..⟩, ← lt]
  exact le_of_eq (by field_simp; ring)

end FormsAsCovers.Summit.Strong
