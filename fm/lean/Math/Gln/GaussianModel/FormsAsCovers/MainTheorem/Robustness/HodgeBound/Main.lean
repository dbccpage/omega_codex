import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.Main

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Hodge
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology
open Grand.Limit (Divisors IsConvex majorant)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {K : ℝ}

theorem exists_deg (Y : X.Over) {H : (convex P).Convex} {q : Deg H} {D : P → ℝ} (c : IsConvex D) (l : IsConvex (q.1 - D)) :
    ∃ W : Deg H, W.1 = D ∧ Dom (Y.all.rich H) q W := by
  obtain ⟨k, x, y⟩ := q.2
  refine ⟨⟨D, k, ?_, ?_⟩, rfl, .of_nef c l⟩
  · convert add_mem (add_mem y l) (Divisors.add_mem c c) using 1; module
  · convert add_mem y l using 1; module

theorem IsScale.effective {ι : Type} {l : Filter ι} {Y : ι → X.Over} {H : ι → _} {q : ∀ i, Deg (H i)} {Z v : P → ℝ} (s : IsScale Y l q Z) (k : X.Negligible Z v)
    {θ : ℝ} (z : 0 < θ) : ∀ᶠ i in l, X.Effective (θ • (q i).1 - v) :=
  let ⟨_, big, grows⟩ := s.grows; let ⟨N, e⟩ := (k.scale big z).exists
  (grows N).mono fun _ le => e.mono (sub_le_sub_right (smul_le_smul_of_nonneg_left le z.le) _)

variable [NeZero d]

variable (X) in
theorem exists_abs_le (one : 1 ≤ K) : ∃ C > 0, ∀ {ι : Type} {l : Filter ι} {Y : ι → X.Over} {H : ι → _} {q Ω : ∀ i, Deg (H i)} 
    {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] {𝒞 : ∀ i, ((Y i).all.axes (H i)).Mod (R i) → Prop} {t : ∀ i, ((Y i).all.axes (H i)).Mod (R i) → ℝ}
    {Z A : P → ℝ} {W : ℕ → P → ℝ} {a Δ : ℝ},
    IsScale Y l q Z → IsConvex A → 0 ≤ A → (∀ᶠ i in l, (Ω i).1 = A ∧ IsClass (Y := Y i) (q i) (𝒞 i) (t i)) → X.ExcessTendstoZero Z atTop (fun _ => A) W →
    (∀ k, IsConvex (W k) ∧ X.AtMost Z 0 (W k) ∧ ∃ K' ≥ (0 : ℝ), ∀ᶠ i in l, IsConvex (K • (q i).1 - W k) ∧ IsConvex (K' • (q i).1 - (W k ⊔ 0))) → 0 ≤ a → 0 ≤ Δ →
    HasNorm l (q + Ω) 𝒞 t a → (∀ k, HasNorm l (q + Ω) (KilledByDivisor 𝒞 (W k ⊔ 0)) t Δ) → ∀ E, HasDeepSizeBound l (q + Ω) E → (∀ᶠ i in l, 𝒞 i (E i)) → ∀ ε > 0,
      ∀ᶠ i in l, |t i (E i)| ≤ C * (a * size (q i) (E i) + Δ * size (q i + Ω i) (E i)) + ε := by
  obtain ⟨C, z, split⟩ := exists_pole_split X one
  refine ⟨C, z, fun {ι l Y H q Ω R _ _ _ 𝒞 t Z A W a Δ} s cA pos good late hW a0 Δ0 norm edge E deep mem ε ε0 => ?_⟩
  obtain ⟨δ, y, lt⟩ := exists_pos_mul_lt ε0 (a * C + a + Δ + 2)
  obtain ⟨θ, thin, m⟩ := ((deep.thin y).and (Ioc_mem_nhdsGT one_half_pos)).exists
  obtain ⟨U, big, grows⟩ := s.grows
  obtain ⟨k, e⟩ := (late (big.smul m.1)).exists
  obtain ⟨N, e⟩ := e.exists
  obtain ⟨cW, poles, K', z', dom⟩ := hW k
  obtain ⟨Λ, Λ0, split⟩ := split K' z'
  obtain ⟨θ', thin', m'⟩ := ((deep.thin (div_pos y Λ0)).and (Ioc_mem_nhdsGT one_pos)).exists
  have _ (i : ι) : Nonempty (((Y i).all.axes (H i)).Mod (R i)) := ⟨E i⟩
  have : ∀ᶠ i in l, ∃ I N, (Under ((Y i).all.rich (H i)) (q i + Ω i) Λ I (E i) ∧ 𝒞 i I) ∧ (Under ((Y i).all.rich (H i)) (q i + Ω i) Λ N (E i) ∧ KilledByDivisor 𝒞 (W k ⊔ 0) i N) ∧
      t i (E i) = t i I + t i N ∧ size (q i + Ω i) I ≤ C * (size (q i) (E i) + δ) + δ ∧ size (q i + Ω i) N ≤ C * size (q i + Ω i) (E i) + δ := by
    filter_upwards [s.ample, good, dom, mem, thin, thin', grows (θ⁻¹ * N), s.effective poles m'.1] with i am ⟨same, cls⟩ dom mem thin thin' le eff
    have cV : IsConvex (W k ⊔ 0) := Divisors.sup_mem cW (convex P).Convex.zero_mem
    obtain ⟨V, eV, dV⟩ := exists_deg (Y i) (q := K • q i) cW dom.1
    obtain ⟨V', eV', dV'⟩ := exists_deg (Y i) (q := K' • q i) cV dom.2
    have nef : Ω i ∈ ((Y i).all.rich (H i)).nef := show IsConvex (Ω i).1 from same ▸ cA
    obtain ⟨I, N, x, u, v⟩ := split am nef (same ▸ pos) dV (show IsConvex V'.1 from eV' ▸ cV) (by rw [eV, eV']) dV' m m'
      (e.mono (by grw [same, eV, ← smul_le_smul_of_nonneg_left le m.1.le, smul_add, smul_smul, mul_inv_cancel_left₀ m.1.ne'])) (by rwa [eV]) (E i)
    rw [le_div_iff₀' Λ0] at thin'
    have like {F} := cls.like (F := F) (am.add nef) mem
    exact ⟨I, N, ⟨x.image_le, like x.1⟩, ⟨x.kernel_le, like x.2, V', eV', x.kills⟩, x.test fun _ _ _ e a b c => cls.add e (like a) (like b) (like c),
      u.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl thin) z.le) thin'), v.trans (add_le_add le_rfl thin')⟩
  obtain ⟨I, this⟩ := skolem.1 this
  obtain ⟨N, this⟩ := skolem.1 this
  have nef : ∀ᶠ i in l, IsConvex ((q + Ω) i).1 := (s.ample.and good).mono fun i x => Divisors.add_mem x.1.nef (x.2.1 ▸ cA)
  filter_upwards [this, norm (deep.under nef (this.mono fun _ x => x.1.1)) (this.mono fun _ x => x.1.2) δ y,
    edge k (deep.under nef (this.mono fun _ x => x.2.1.1)) (this.mono fun _ x => x.2.1.2) δ y] with i ⟨_, _, e, u, v⟩ x x'
  rw [Pi.add_apply] at x x'
  grw [e, abs_add_le, x, x', u, v]; linarith only [lt]

open Polytopes

variable {P₀ : Type} {n d₀ : ℕ} [Grand.HasField n] [NeZero n] [Graph.Meets d₀ P₀] {X₀ : Summit.Model P₀ (d₀ + 1)} {χ : P₀ → Grand.Chain n}
  (h : IsShtukas X₀ χ) (Θ : Thetas n) {π : (P₀ → ℝ) → P → ℝ} (f : X₀.Hom X π) {A : P₀ → ℝ} (cA : IsConvex A) {Z : P → ℝ} (Z0 : 0 ≤ Z)
  (base : X.Negligible Z (π (legs χ)))

omit [NeZero d] in
private theorem pull_nonneg (f : X₀.Hom X π) (z : 0 ≤ A) : 0 ≤ π A := fun p => (f.isPull.apply p).elim (fun ⟨q, e⟩ => e A ▸ z q) fun e => (e A).ge

include h f cA Z0 base

set_option maxHeartbeats 800000 in
theorem hodge_bound (pos : 0 ≤ A) {b : ℝ} (b0 : 0 < b) : ∃ C > 0, ∃ C' : ℝ → ℝ, ∀ᶠ j in atTop, (∀ k, ∃ K ≥ (0 : ℝ), IsConvex (K • A - (Θ.div χ j k ⊔ 0))) → ∀ c > (0 : ℝ),
    ∀ {ι : Type} {l : Filter ι} {Y : ι → X.Over} {H : ι → _} {p q : ∀ i, Deg (H i)} 
    {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] {𝒞 : ∀ i, ((Y i).all.axes (H i)).Mod (R i) → Prop} {t : ∀ i, ((Y i).all.axes (H i)).Mod (R i) → ℝ}
    {a Δ : ℝ}, IsScale Y l q Z →
    (∀ᶠ i in l, IsClass (Y := Y i) (q i) (𝒞 i) (t i) ∧ IsConvex (p i).1 ∧ IsConvex ((q i).1 + π A - (p i).1) ∧ IsConvex ((q i).1 - b • π (Θ.Q χ j)) ∧
      IsConvex ((q i).1 - c • π A)) → 0 ≤ a → 0 ≤ Δ →
    HasNorm l p 𝒞 t a → (∀ k, HasNorm l p (KilledByDivisor 𝒞 (π (Θ.div χ j k) ⊔ 0)) t Δ) → HasNorm l q 𝒞 t (C * a + C' c * Δ) := by
  obtain ⟨⟨C₀, z, le⟩, M, y, weak⟩ := And.intro (h.le_div Θ) cA.isDivisor.le_weak
  obtain ⟨C, x, bound⟩ := exists_abs_le X (K := b⁻¹ + 1) (le_add_of_nonneg_left (by positivity))
  have c₁ := cost_twist_constant_pos d (M * C₀ + 1)
  refine ⟨C * cost d (M * C₀ + 1), by positivity, fun c => C * cost d (M * C₀ + 1) * cost d (1 + (M * C₀)⁻¹ * c⁻¹), ?_⟩
  filter_upwards [le, h.div_nonneg Θ] with j le eff dom c c0 ι l Y H p q R _ _ _ 𝒞 t a Δ s good a0 Δ0 norm edge E deep mem ε ε0
  replace le := le M y A cA.isDivisor (le_of_abs_le <| weak ·)
  have r0 := mul_pos y z
  generalize M * C₀ = r at *
  have legs := pull_nonneg f (legs_nonneg χ)
  have cΩ := Divisors.smul_mem (inv_pos.2 r0).le (f.isPull.convex cA)
  obtain ⟨Ω, hΩ⟩ := skolem.1 <| good.mono fun i k => exists_deg (Y i) (q := (r⁻¹ * c⁻¹) • q i) cΩ <|
    (k.2.2.2.2.const_mul (show 0 ≤ r⁻¹ * c⁻¹ by positivity)).congr fun _ => by dsimp; field_simp
  have d₁ : ∀ᶠ i in l, IsConvex (q i).1 ∧ Dom ((Y i).all.rich (H i)) ((1 + r⁻¹ * c⁻¹) • q i) ((q + Ω) i) :=
    (s.ample.and hΩ).mono fun i k => ⟨k.1.nef, ((Dom.refl k.1.nef).add k.2.2).congr (by module) rfl⟩
  have d₂ : ∀ᶠ i in l, IsConvex ((q + Ω) i).1 ∧ Dom ((Y i).all.rich (H i)) ((r + 1) • (q + Ω) i) (p i) := by
    filter_upwards [s.ample, hΩ, good] with i am ⟨e, _⟩ k
    have cq : IsConvex (q i).1 := am.nef
    exact ⟨Divisors.add_mem cq (e ▸ cΩ), .of_nef k.2.1 (((k.2.2.1.add (cq.const_mul r0.le)).add cΩ).congr fun _ => by dsimp; rw [e]; dsimp; field_simp; ring)⟩
  refine ((bound s cΩ (smul_nonneg (inv_pos.2 r0).le (pull_nonneg f pos)) ((hΩ.and good).mono fun _ k => ⟨k.1.1, k.2.1⟩) (W := (π <| Θ.div χ j ·)) ?_ (fun k => ?_)
    (by positivity) (by positivity) (norm.change a0 (by positivity) d₂) (fun k => (edge k).change Δ0 (by positivity) d₂) E (deep.change (by positivity) d₁) mem ε ε0).and d₁).mono
    fun i k => ?_
  · refine (((le.pull f).base base legs Z0).smul (inv_pos.2 r0).le).mono (.of_forall fun k p => le_max_of_le_left ?_)
    obtain ⟨_, e⟩ | e := f.isPull.apply p <;> simp [e, r0.ne']
  · obtain ⟨K, z, dom⟩ := dom k
    refine ⟨f.isPull.convex (Θ.isHull h.units j).convex, map_zero f.isPull.linear ▸ ((eff k).pull f).base base legs Z0, K * c⁻¹, by positivity,
      (s.ample.and good).mono fun i g => ⟨?_, ?_⟩⟩
    · refine (((g.2.2.2.2.1.const_mul (inv_pos.2 b0).le).add (v := (q i).1) g.1.nef).add
        (f.isPull.convex (.of_unit (neg_mem (h.units.unit (Θ.γ k - Θ.γ 0)))))).congr fun p => ?_
      rw [Θ.div_eq χ j k]
      obtain ⟨_, e⟩ | e := f.isPull.apply p <;> simp only [e, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] <;> field_simp <;> ring
    refine ((g.2.2.2.2.2.const_mul (show 0 ≤ K * c⁻¹ by positivity)).add (f.isPull.convex dom)).congr fun p => ?_
    obtain ⟨_, e⟩ | e := f.isPull.apply p <;> simp only [e, Pi.sub_apply, Pi.smul_apply, Pi.sup_apply, Pi.zero_apply, max_self, smul_eq_mul] <;> field_simp <;> ring
  grw [k.1, ← Pi.add_apply q, size_le (by exact k.2.1) k.2.2]; linarith only

theorem exists_hodge_rep {M : ℝ} (M0 : 0 < M) (big : majorant ≤ M • A) : ∃ C > 0, ∃ B > (0 : ℝ), ∀ K ≥ (0 : ℝ), ∃ Λ > 0, ∀ j,
    ∀ {ι : Type} {l : Filter ι} {Y : ι → X.Over} {H : ι → _} {p Q : ∀ i, Deg (H i)} 
    {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] {𝒞 : ∀ i, ((Y i).all.axes (H i)).Mod (R i) → Prop} {t : ∀ i, ((Y i).all.axes (H i)).Mod (R i) → ℝ}
    {Δ : ℝ}, IsScale Y l p Z →
    (∀ᶠ i in l, IsClass (Y := Y i) (p i) (𝒞 i) (t i) ∧ IsConvex ((p i).1 - π A) ∧ (Q i).1 = π (Θ.Q χ j) ∧ Dom ((Y i).all.rich (H i)) (K • p i) (Q i)) → 0 ≤ Δ →
    HasNorm l p (KilledByDivisor 𝒞 (B • π A)) t Δ → ∀ E, HasDeepSizeBound l p E → (∀ᶠ i in l, 𝒞 i (E i)) → ∀ η > 0, ∃ I : ∀ i, ((Y i).all.axes (H i)).Mod (R i), ∀ ε > 0, ∀ᶠ i in l,
      𝒞 i (I i) ∧ Under ((Y i).all.rich (H i)) (p i) Λ (I i) (E i) ∧ size (p i + Q i) (I i) ≤ C * size (p i) (E i) + η ∧
        |t i (E i) - t i (I i)| ≤ Δ * Λ * size (p i) (E i) + ε := by
  obtain ⟨C₀, z, le⟩ := h.le_majorant Θ
  obtain ⟨C, x, split⟩ := exists_near_split X (K := C₀ * M + 1) (le_add_of_nonneg_left (by positivity))
  refine ⟨C, x, C₀ * M, by positivity, fun K K0 => ⟨max (changeCostConstant d (1 + K) * C) 1, by positivity, fun j {ι l Y H p Q R _ _ _ 𝒞 t Δ} s good Δ0 edge E deep mem η η0 => ?_⟩⟩
  have c₂ := cost_twist_constant_pos d (1 + K)
  have B0 := (mul_pos z M0).le
  have one : 1 ≤ 1 + K := by simpa
  obtain ⟨δ, y, lt⟩ := exists_pos_mul_lt η0 (C * cost d (1 + K))
  obtain ⟨θ, thin, m⟩ := ((deep.thin y).and (Ioc_mem_nhdsGT one_pos)).exists
  replace le := (((le j).mono (E := (C₀ * M) • A) fun p => le_max_of_le_left (sub_le_sub_left ((mul_le_mul_of_nonneg_left (big p) z.le).trans (mul_assoc ..).ge) _)).pull f).base
    base (pull_nonneg f (legs_nonneg χ)) Z0
  rw [show π ((C₀ * M) • A) = (C₀ * M) • π A from map_smul f.isPull.linear ..] at le
  have _ (i : ι) : Nonempty (((Y i).all.axes (H i)).Mod (R i)) := ⟨E i⟩
  have : ∀ᶠ i in l, ∃ I N, ∃ W : Deg (H i), W.1 = (C₀ * M) • π A ∧ size (p i + Q i) I ≤ C * size (p i) (E i) + η ∧
      IsSplit ((Y i).all.rich (H i)) (p i) (p i) (max (changeCostConstant d (1 + K) * C) 1) (((Y i).all.cox (H i)).form W) (E i) I N := by
    filter_upwards [s.ample, good, thin, s.effective le m.1] with i am ⟨_, dom, same, dQ⟩ thin eff
    obtain ⟨W, eW, dW⟩ := exists_deg (Y i) (q := (C₀ * M) • p i) (Divisors.smul_mem B0 (f.isPull.convex cA)) ((dom.const_mul B0).congr fun _ => mul_sub ..)
    have nef : Q i ∈ ((Y i).all.rich (H i)).nef := show IsConvex (Q i).1 from same ▸ f.isPull.convex (Θ.isHull h.units j).convex
    have n := am.nef
    obtain ⟨I, N, k, u⟩ := split (g := θ • p i) am nef (same ▸ pull_nonneg f (Θ.Q_nonneg χ j))
      (eW ▸ smul_nonneg B0 (pull_nonneg f fun p => nonneg_of_mul_nonneg_right ((Grand.Limit.majorant_pos p).le.trans (big p)) M0)) (dW.of_le n (by simp))
      (Divisors.smul_mem m.1.le n) (Dom.of_abs (x := θ) (y := 1) n ((abs_of_pos m.1).trans_le m.2)).congr (by rwa [same, eW]) (E i)
    have d₁ : Dom ((Y i).all.rich (H i)) ((1 + K) • p i) (p i + Q i) := ((Dom.refl n).add dQ).congr
    refine ⟨I, N, W, eW, ?_, (k.change (am.add nef).nef n one (.of_le (x := 1) (am.add nef).nef ((Dom.refl n).add (.zero nef)).congr one) d₁ (.refl n)).mono (le_max_left ..)⟩
    rw [thinOf] at thin
    grw [u, thin_le n d₁, thin]; linarith only [lt]
  obtain ⟨I, this⟩ := skolem.1 this
  obtain ⟨N, this⟩ := skolem.1 this
  have all := s.ample.and (good.and (mem.and this))
  refine ⟨I, fun ε ε0 => ?_⟩
  filter_upwards [all, edge (deep.under (s.ample.mono fun _ am => am.nef) (this.mono fun _ ⟨_, k⟩ => k.2.2.kernel_le))
    (all.mono fun _ ⟨am, g, m, W, e, _, k⟩ => ⟨g.1.like am m k.2, W, e, k.kills⟩) ε ε0] with i ⟨am, g, m, W, _, u, k⟩ bound
  have like {F} := g.1.like (F := F) am m
  refine ⟨like k.1, k.image_le, u, ?_⟩
  grw [k.test fun _ _ _ e a b c => g.1.add e (like a) (like b) (like c), add_sub_cancel_left, bound, k.kernel_le.size, mul_assoc]

end FormsAsCovers.Summit.Robustness.Hodge
