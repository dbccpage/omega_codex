import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.InteriorRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.EmbeddingHypotheses

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost)
open scoped ENNReal
open GaussianFoundations.Galois
open Middle (Legs)
open Diagonal (flatGroundFieldEmbedding)
open Robustness.Inner (Slight)
open scoped Grand.Volume NNReal
variable {P : Type} [Divisors P] {d : ℕ} {X X₁ : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n}
  [Consts (Legs 𝔠) X.self.Fn] {N k K : ℕ} {far : Bool} {E : Middle.Scene 𝔠 X N far} {H : (convex P).Convex} {c : Numbers} {T : ℚ} {𝓣 : Finset ℚ} {ε : ℝ}

theorem Shows.kernel_le {V : Type} {Y : X.Over} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] {ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V} {M : Y.Mod H} {a v h η Γ Ker Δ r} (S : Shows M h η ρ Γ Ker Δ)
    (am : IsAmple (Y.all.rich H) a) (plain : IsPlain M) (cv : Cvx v) (pos : 0 ≤ v.1) (thin : Kernels M (a + h) v r) : Rk (Γ a ⊓ Ker (a + v)) (Ker a) ≤ .ofReal r := by
  have := plain.space (a + h)
  let f := (mul M (a + h) (a + v + h) 1).hom
  refine (Rk.triangle _ ((S.e.val a).range ⊓ Ker (a + v)) _).trans (add_le_of_nonpos_of_le ((Rk.inf_inf ..).trans (add_nonpos (Rk.le_closure_iff.1 (S.top am).le).le (Rk.self _).le)) ?_)
  rw [← Rk.comap_comap, S.comap am plain, ← Rk.map_bot]
  refine (Rk.mono_left (Submodule.map_le_iff_le_comap (q := f.ker) |>.2 fun ξ m => ?_)).trans ?_
  · change mul M (a + h) (a + v + h) 1 (S.φ.app a ξ) = 0
    rw [← mul_twist]
    refine (map_mul_apply S.φ ξ).symm.trans ((S.comap (am.add cv.nef) plain).le ?_)
    rwa [Submodule.mem_comap, S.e.comm (mem_step (Y.all.one pos) a), map_one, map_one]
  have sum := congrArg ENNReal.toReal (Rk.add_of_le (le_top (a := f.ker)) bot_le)
  rw [ENNReal.toReal_add (Rk.ne_top _ _) (Rk.ne_top _ _), ← Rk.map_bot, Submodule.map_top] at sum
  have le : (Rk ⊤ ⊥).toReal ≤ (Rk f.range ⊥).toReal + r := (thin 1 (Y.all.one pos) isUnit_one).trans_eq (congrArg (Summit.Model.reach M (a + h) · 1 + r) (add_right_comm a h v))
  exact (ENNReal.ofReal_toReal (Rk.ne_top f.ker ⊥)).ge.trans (ENNReal.ofReal_le_ofReal (by linarith))

abbrev sectionSites : Site ↪ Site := TestsBoundedBy.even.trans (TestsBoundedBy.odd.trans (TestsBoundedBy.even.trans TestsBoundedBy.even))

theorem move_sections {F : Type} [OpField F] (s : F) : moveHom sectionSites s = ev (ev (od (ev s))) := by
  change _ = QuaternionForms.move _ (QuaternionForms.move _ (QuaternionForms.move _ (QuaternionForms.move _ s))); simp only [Transport.move_trans]; rfl

theorem renumbers : RenumbersToEven sectionSites freeCoverPerm := ⟨⟨TestsBoundedBy.odd, by simp⟩, fun c => move_sections c ▸ freeCoverPerm_smul c⟩

namespace Setting
variable (A : Setting E H c T k 𝓣 ε) (W : ∀ q, Window (A.g q) c.T) (j : Bool) (a : ℝ) (α : E.I × ℕ → Deg H) {q : E.I × ℕ} {D β : Deg H}

abbrev Twists := ∀ q, {β : Deg H // Cvx β ∧ Cvx ((A.g q).p - β)}
def still : A.Twists := fun q => ⟨0, .zero, (A.g q).cp.congr⟩
abbrev covers (ξ : A.Twists) (q : E.I × ℕ) : Inner.Cover X := ((A.S q).trueCover sectionSites freeCoverPerm j (W q) (ξ q)).cover

abbrev top (q : E.I × ℕ) := ((A.S q).frame.part.twist (α q - (A.g q).h)).read sectionSites freeCoverPerm
abbrev bot (q : E.I × ℕ) := (((A.S q).lower j).twist (α q + a • (W q).e)).read sectionSites freeCoverPerm

variable {a α}

theorem top_eq (ξ : A.Twists) (e : β + ξ q = D + α q) (x : Cvx β) : (A.top α q).row D = (A.covers W j ξ q).Γ.row β :=
  congrArg (site _) (((A.S q).frame_eq (W q) (e ▸ x.add (ξ q).2.1)).trans (congrArg _ e.symm))

theorem bot_eq (ξ : A.Twists) (e : β + ξ q = D + α q) : (A.bot W j a α q).row D = (A.covers W j ξ q).Rel.row (β + a • (W q).e) :=
  congrArg (site _ <| ((A.S q).lower j).row ·) (by rw [add_right_comm, e, add_assoc])

variable (α q) in
abbrev killed := (((A.S q).lower j).twist (α q)).read sectionSites freeCoverPerm

theorem areRows : AreRows (A.covers W j A.still q) a (α q) (A.top α q) (A.bot W j a α q) (A.killed j α q) :=
  ⟨Part.isFinite ((A.S q).frame.part.twist _), A.top_eq W j A.still (add_zero _), fun _ => A.bot_eq W j A.still (add_zero _),
    fun D => congrArg (site freeCoverPerm <| ((A.S q).lower j).row ·) (add_zero (D + α q)).symm⟩

theorem top_le {z : Deg H} (w : Window (A.g q) c.T) (m : z.1 ∈ A.𝒵 q) (pos : 0 ≤ z.1) (small : In 1 (A.g q).p z) (x : Cvx (D + α q)) :
    (A.top α q).row D ≤ site _ (((A.S q).lower j).row (D + z + α q)) :=
  (site _).monotone (((A.S q).frame_eq w x).trans_le (add_right_comm D (α q) z ▸ (A.S q).upper_le j w m pos small _))

theorem kernel_le {θ : ℝ} (m : θ ∈ Set.Ioc 0 1) (long : K + 1 ≤ c.K) (win : (A.covers W j A.still q).InNefDegreeRange 0 K D) : letI C := A.covers W j A.still q
    Rk (C.Γ.row D ⊓ C.Rel.row (D + θ • C.q)) (C.Rel.row D) ≤ .ofReal (deepModuleThinness d (c.range d) c.ω c.s θ) := by
  obtain ⟨K0, d0⟩ := And.intro c.K0 (d.cast_nonneg (α := ℝ))
  have step := (((A.covers W j A.still q).mem_interval_q.smul m.1.le).mono (w' := 0) (k' := θ) (by linarith [m.1]))
  have x := (win.mono (w' := 0) (k' := c.K)).cvx
  have y := ((win.add step).mono (w' := 0) (k' := c.K) (b := by linarith [m.2])).cvx
  have range {D} (x : Cvx D ∧ Cvx (c.K • (A.g q).p - D)) : In (c.range d) (A.g q).p D := (In.of x.1 x.2).mono (A.g q).cp (by nlinarith)
  refine (Rk_site freeCoverPerm ((A.S q).upper.row (D + 0) ⊓ ((A.S q).lower j).row (D + θ • (W q).q + 0)) (((A.S q).lower j).row (D + 0))).trans_le ?_
  rw [add_zero, add_zero, (A.S q).upper_eq ((W q).cvx x.1), (A.S q).lower_eq j ((W q).cvx x.1) x.2, (A.S q).lower_eq j ((W q).cvx y.1) y.2, add_sub_right_comm]
  refine ((A.S q).side j).shows.kernel_le (ample_of (A.g q).ample c.quarter ((W q).cvx x.1) _) ((A.S q).deep j).plain step.cvx.1 (smul_nonneg m.1.le (W q).nonneg) ?_
  rw [sub_add_cancel]
  exact (IsDeep.thin ((A.g q).ap _) (IsDeep.mono ((A.g q).ap _) ((A.S q).deep j) (by nlinarith)) (by nlinarith) (range x) (range y) m step.cvx.1 step.cvx.2).1

variable {A} {v : Deg H} {s t l : ℝ}

theorem top_len (w : Window (A.g q) c.T) (cv : Cvx v) (dom : In 32⁻¹ v (α q)) (low : 32⁻¹ ≤ s) (le : s ≤ t) (one : 1 ≤ l) (slow : t + (l - 1) / 32 ≤ l * s) :
    Rk ((A.top α q).row (t • v)) ⊥ ≤ .ofReal (l ^ d) * Rk ((A.top α q).row (s • v)) ⊥ := by
  have base := dom.1.add (w.low.add ((A.g q).cu.smul c.mem.1.le))
  have x {s : ℝ} (low : 32⁻¹ ≤ s) : Cvx (s • v + (α q - (A.g q).h)) := (base.add (cv.smul (sub_nonneg.2 low))).congr
  have len {s} (low) := (Rk_site freeCoverPerm _ ⊥).trans ((A.S q).frame_len (x (s := s) low))
  refine (len (low.trans le)).trans_le (le_of_le_of_eq ?_ (congrArg _ (len low).symm))
  rw [← ENNReal.ofReal_mul (by positivity), mul_left_comm]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (div_pos c.m0 (vol_pos (A.g q).big (A.g q).ample)).le)
  exact (vol_le X (b := l • (s • v + (α q - (A.g q).h))) (x (low.trans le)) ((base.smul (sub_nonneg.2 one)).add (cv.smul (sub_nonneg.2 slow))).congr).trans_eq
    (X.vol_smul (x low) (zero_le_one.trans one))

theorem top_mono (pos : 0 ≤ v.1) (le : s ≤ t) : (A.top α q).row (s • v) ≤ (A.top α q).row (t • v) :=
  ((A.S q).frame.part.twist _).mono (smul_le_smul_of_nonneg_right le pos)

theorem top_jump (w : Window (A.g q) c.T) (cv : Cvx v) (dom : In 32⁻¹ v (α q)) (pos : 0 ≤ v.1) {θ B : ℝ} (m : θ ∈ Set.Icc 0 16⁻¹) (low : 1 / 8 ≤ t)
    (size : Rk ((A.top α q).row (t • v)) ⊥ ≤ .ofReal B) : Rk ((A.top α q).row ((t + θ) • v)) ((A.top α q).row ((t - θ) • v)) ≤ .ofReal (((1 + 64 * θ) ^ d - 1) * B) := by
  obtain ⟨_, _⟩ := m
  have one : 1 ≤ 1 + 64 * θ := by linarith
  have fin : Rk ((A.top α q).row ((t - θ) • v)) ⊥ ≠ ∞ := Part.isFinite _ _
  rw [ENNReal.ofReal_mul (sub_nonneg.2 (one_le_pow₀ one)), ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]
  grw [← (Rk.mono_left (top_mono pos (show t - θ ≤ t by linarith))).trans size, ENNReal.sub_mul fun _ _ => fin, one_mul]
  exact ENNReal.le_sub_of_add_le_right fin ((Rk.add_of_le (top_mono pos (by linarith)) bot_le).trans_le (top_len w cv dom (by linarith) (by linarith) one (by nlinarith)))

variable (A)

structure IsAimed (K : ℕ) (δ a x : ℝ) (v u α α₀ : E.I × ℕ → Deg H) : Prop where
  ray : Fine.IsAimed E.T.𝒰 (A.covers W j A.still) δ x v u α α₀
  inner : Inner.IsInner K δ a E.T.𝒰 (A.covers W j A.still)
  narrow : 4 * (K * x) ≤ a
  long : K + 1 ≤ c.K
  nonneg (q : E.I × ℕ) : 0 ≤ (v q).1
  start (q : E.I × ℕ) : Cvx ((A.g q).u + (A.g q).h)

variable {A W j} {δ x : ℝ} {v u α₀ : E.I × ℕ → Deg H}

theorem IsAimed.le (h : A.IsAimed W j K δ a x v u α α₀) (l : t ≤ K := by linarith) : t * x ≤ a / 4 := by nlinarith [h.narrow, h.ray.pos]

def bound (c : Numbers) (d : ℕ) (L t : ℝ) : ℝ := (2 * max t 1) ^ d * (|L| + c.m * 3 ^ d)

theorem bound_nonneg {L} : 0 ≤ bound c d L t := by have := c.m0; unfold bound; positivity

variable (X K) in
theorem exists_bound (long : 4 ≤ K) : ∃ L, ∀ {N far k c T 𝓣 ε H} {E : Middle.Scene 𝔠 X N far} {A : Setting E H c T k 𝓣 ε} {W j δ a x v u α α₀}, A.IsAimed W j K δ a x v u α α₀ →
    ∀ᶠ q in E.T.𝒰, ∀ ⦃s t : ℝ⦄, s ≤ t → Rk ((A.top α q).row (s • v q)) ⊥ ≤ .ofReal (bound c d L t) := by
  refine (Inner.exists_nested X K).imp fun L ⟨L0, nested⟩ _ _ _ c _ _ _ H E A W j δ a x v u α α₀ h => ?_
  replace long : (4 : ℝ) ≤ K := mod_cast long
  have := h.inner.nonneg; have := h.inner.le; have := h.ray.small
  have cell := h.ray.isCell (K := K) (t := 1) (n := 1) (fun _ => by norm_num) h.inner.edge (by linarith) h.inner.nonneg h.le
  let B q := Fine.centre (C := A.covers W j A.still) v u α₀ 1 q + (a / 4) • (W q).e
  have win : ∀ᶠ q in E.T.𝒰, (A.covers W j A.still q).InNefDegreeRange 32⁻¹ K (B q) := cell.1.mono fun _ w => (w.shift (x := a / 4) (by positivity)).mono
  filter_upwards [win, h.ray.dom, nested (D' := B) h.inner.toIsCover (by simp) ((win.and cell.2.1).mono fun _ w => ⟨w.1, w.2, w.1.nef⟩) cell.2.3 (.of_nonpos (by simp))] with q win dom near s t le
  have one := le_max_right t 1
  have cv := cvx (h.ray.ample q)
  have first : Cvx ((1 : ℝ) • v q + α q) := (In.mono dom.1 cv (by linarith)).1
  rw [bound, abs_of_pos L0, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add L0.le (by have := c.m0; positivity)]
  refine (Rk.mono_left (top_mono (h.nonneg q) (le_max_of_le_left le))).trans ((top_len (s := 1) (l := 2 * max t 1) (W q) cv (In.mono dom.1 cv this) (by norm_num) one (by linarith) (by linarith)).trans ?_)
  rw [A.top_eq W j A.still (add_zero _) first]
  refine mul_le_mul_right ((Rk.triangle ..).trans (add_le_add (near.1.trans (ENNReal.ofReal_le_ofReal (by nlinarith))) ((Rk_site _ ((A.S q).upper.row (B q + 0)) ⊥).trans_le ?_))) _
  have x := (W q).cvx (D := B q) win.nef
  rw [add_zero, (A.S q).upper_eq x]
  have flat : Cvx (0 - (v q - u q)) := (h.ray.flat q).2
  have top : Cvx ((1 - a / 4) • (W q).q - α₀ q) := (In.mono (p := (W q).q) dom.2 (A.covers W j A.still q).q_nef (by linarith)).2
  exact (A.S q).size (a := B q - (A.g q).h) (x.add ((A.g q).cu.smul c.quarter.le)).congr zero_le_three (((((h.start q).add ((W q).q_le.smul two_pos.le)).add
    (top.add ((W q).e_le.smul (x := a / 4) (by positivity)))).add flat).congr (by simp only [B, Fine.centre, Pi.one_apply]; module))

variable (X) in
set_option maxHeartbeats 1600000 in
theorem eventually_tame [NeZero d] (r : ℕ) : ∀ᶠ K : ℕ in atTop, ∃ Λ > (0 : ℝ≥0), ∃ s L, ∀ {N far k c T 𝓣 ε H} {E : Middle.Scene 𝔠 X N far} {A : Setting E H c T k 𝓣 ε} {W j a x u α α₀ ρ}
    {δ : ℝ≥0} {ξ : ℝ} {C : Robustness.Whole.Charts X} (e : Turning X C.model H ρ) {p : E.I × ℕ → Deg H} (am : ∀ q, IsAmple (C.model.self.all.rich H) (p q)), Values.IsTurn e.shift →
    (∃ x ≥ (1 : ℝ), H.1 ∘ ρ ≤ x • H.1) → A.IsAimed W j K δ a x (e.deg <| p ·) u α α₀ → ξ ∈ Set.Ioc 0 (δ : ℝ) → deepModuleThinness d (c.range d) c.ω c.s ξ ≤ δ →
    Slight E.T.𝒰 (A.covers W j A.still) (fun q => ξ • ((e.deg (p q)).1 - (W q).q.1) - x • (W q).e.1) → ∀ᶠ q in E.T.𝒰,
    letI S := e.side (A.top α q) (A.bot W j a α q); letI 𝕋 := Values.slowCopier (flatGroundFieldEmbedding (A.Y' q)) C
    (∀ t : ℝ, Rk (S.G.row (t • p q)) ⊥ ≤ .ofReal (bound c d L t)) ∧ S.IsRegular 𝕋 (am q) r ξ s (Λ * δ) ∧ ∀ ⦃𝒟 l R θ⦄ ⦃δ' : ℝ≥0⦄, R ∈ Set.Icc 1 r → θ ∈ Set.Icc 0 16⁻¹ →
      ((1 + 64 * θ) ^ d - 1) * bound c d L (2 * r + 2) ≤ δ' → (∀ z : Deg H, z.1 ∈ 𝒟 → e.deg z = z ∧ z.1 ∈ A.𝒵 q ∧ 0 ≤ z.1 ∧ In 1 (A.g q).p z) →
        S.IsTame 𝕋 (p q) 𝒟 l R r θ (bound c d L (d + 2)) δ' (Λ * δ) := by
  obtain ⟨m, hm⟩ : ∃ m, r + ((d + 2) * (d + 1 + 2) + (d + 1)) = m := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop (m + 4 + Inner.room d 1)] with K long
  obtain ⟨⟨Λ₁, _, s, eased⟩, ⟨Λ₂, _, dense⟩, L, size⟩ := And.intro (exists_eventually_isNearlyRegularMod K X) (And.intro (exists_dense K X) (exists_bound (𝔠 := 𝔠) X K (by omega)))
  obtain ⟨Λ, ⟨Λ0, l₁⟩, l₂, l₃⟩ := (NNReal.tendsto_coe_atTop.2 tendsto_id |>.eventually (((eventually_gt_atTop 0).and (eventually_ge_atTop (Hodge.flawCostConstant d (d + 1) * Λ₁))).and
    ((eventually_ge_atTop Λ₂).and (eventually_ge_atTop Λ₁)))).exists
  refine ⟨Λ, Λ0, s, L, fun {_ _ _ c _ _ _ H E A W j a x u α α₀ ρ δ ξ C} e p am turn top h mξ thin under => ?_⟩
  have weak {Λ' : ℝ} (l : Λ' ≤ Λ) : Λ' * δ ≤ (Λ * δ : ℝ≥0) := mul_le_mul_of_nonneg_right l δ.2
  have small := h.ray.small
  replace eased := eased (n := m) h.ray h.inner (fun _ => A.areRows W j) (by norm_cast; omega) (by norm_cast; omega) h.narrow
  replace dense := dense (n := m) h.inner h.ray (fun _ => A.areRows W j) (by norm_cast; omega) (h.le (by norm_cast; omega)) ⟨mξ.1.le, mξ.2⟩ h.nonneg under fun q D win =>
    (A.kernel_le W j ⟨mξ.1, by linarith only [mξ.2, small]⟩ h.long win).trans (ENNReal.ofReal_le_ofReal thin)
  refine (((size h).and h.ray.dom).and (eased.and dense)).mono fun q ⟨⟨size, dom, _⟩, eased, dense⟩ => ?_
  have cv := cvx (h.ray.ample q)
  obtain ⟨Γ, _, -, free, of, dim, -⟩ := ((A.S q).frame.closed_plain_image.twist (α q - (A.g q).h)).exists_free renumbers (A.S q).closed (A.g q).big.nonneg
  exact ⟨fun t => size (le_refl t), e.isRegular (flatGroundFieldEmbedding (A.Y' q)) (A := A.top α q) eased (am q) dense (h.nonneg q) (by positivity) ((mul_assoc ..).ge.trans (weak l₁)) (weak l₂) (Nat.cast_le.2 hm.le),
    fun 𝒟 l t θ δ' i mθ jump kills => ⟨fun _ => eased.1 _, inf_le_left, fun t i => (top_jump (W q) cv (In.mono dom cv small) (h.nonneg q) mθ i.1 (size i.2)).trans (ENNReal.ofReal_le_coe.2 jump),
      e.hasBed turn top _ free of fun t i => (dim _).trans (ENNReal.toReal_le_of_le_ofReal bound_nonneg ((Rk_site freeCoverPerm _ ⊥).ge.trans (size i.2))),
      e.side_nearlyAnnihilatesRows (flatGroundFieldEmbedding (A.Y' q)) (A := A.top α q) eased (cast_mem i.1 (Nat.cast_le.2 ((le_add_right i.2).trans hm.le))) (weak l₃) fun z k =>
        have ⟨fix, k, pos, little⟩ := kills z k; ⟨fix, pos, fun t l => A.top_le j (W q) k pos little (In.mono dom cv (by linarith only [l, small])).1⟩⟩⟩

end Setting
end FormsAsCovers.Summit.Robustness.Covers
