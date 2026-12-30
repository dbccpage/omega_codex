import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Defs

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared HasConsts moveConsts berth relationSites spare)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

set_option maxHeartbeats 600000

namespace First

variable {Λ Ω : Type} [Ring Λ] {k : ℕ} {a u : ℚ} {ν : ℝ} {G : Gauge Λ} {𝓓 : Finset ℚ}

section
variable {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {σ σ' : Symmetry X.geometry.toSpace d} {M : Presentation X.Lim Λ k}

theorem mixes_flow (f : Flows σ) {J : Joint X.Lim Λ k} {F F' δ θ θ'} (h : J.MixesInside G a θ' F' (ν * σ.c ^ d) (δ / σ.c ^ d)) (eq : σ.hom θ = θ')
    (sub : ∀ p ∈ F, ⟨Letter.src p / σ.c, p.tgt / σ.c, σ.hom p.val⟩ ∈ F') : (J.pull σ).MixesInside G (a * σ.c) θ F ν δ := by
  subst eq
  obtain ⟨μ, n, r, z, scale, mθ, rows, off, h⟩ := h
  have pos := σ.pos
  have e : μ.ν * (σ.c⁻¹ : ℚ) ^ d * δ = μ.ν * (δ / σ.c ^ d) := by rw [Rat.cast_inv, inv_pow]; ring
  refine ⟨f.comapScaledLengthModel μ, n, (r <| · / σ.c), fun t i => σ.onConsts.symm (z (t / σ.c) i), by dsimp only; rw [← mul_assoc, scale, Rat.cast_inv, inv_pow]; field_simp,
    show σ.hom θ ∈ μ.𝓡.sec (a * σ.c * σ.c⁻¹) by rwa [mul_inv_cancel_right₀ pos.ne'],
    fun j r i => show σ.hom (σ.inv _) ∈ μ.𝓡.sec (σ.c * J.deg r * σ.c⁻¹) by rw [σ.right, mul_comm _ σ.c⁻¹, inv_mul_cancel_left₀ pos.ne']; exact rows j r i,
    fun t i => by dsimp only [Symmetry.model]; rw [← map_mul, map_one, off], fun p m => ?_⟩
  obtain ⟨mem, l, l', x, y, z⟩ := h _ (sub p m)
  have top {t} (l : t / σ.c + a ≤ μ.τ) : t + a * σ.c ≤ μ.τ / σ.c⁻¹ := by rwa [le_div_iff₀ (inv_pos.2 pos), add_mul, mul_inv_cancel_right₀ pos.ne']
  refine ⟨show σ.hom p.val ∈ μ.𝓡.sec ((p.tgt - p.src) / σ.c) by rwa [sub_div], top l, top l', ?_⟩
  have const (x) : (J.pull σ).const (σ.onConsts.symm x) = J.const x := congrArg J.const (σ.onConsts.apply_symm_apply x)
  rw [e, show coeffs ((J.pull σ).side true) = _ from coeffs_pull σ (J.side true)]
  dsimp only at const
  constructor <;> simp only [Layer.rel, Layer.lin, Symmetry.model, const, Variety.map_ev, Variety.map_oddEmbedding, σ.right, sub_div, add_div, mul_div_cancel_left₀ _ pos.ne',
    mul_div_cancel_right₀ _ pos.ne', map_one] at x y z ⊢ <;> assumption

theorem weak_flow (f : Flows σ) {ρ} (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (h : IsWeak M G 𝓓 u ρ) :
    IsWeak (σ.pull M) G (𝓓.image (· * σ.c)) (u * σ.c) fun P => σ.c ^ d * ρ (P.flow σ) := by
  have pos : (0 : ℝ) ≤ σ.c ^ d := (pow_pos (Rat.cast_pos.2 σ.pos) d).le
  have within {Ω : Type} {A B : Set (Row X.Lim k Ω)} (h : Within (σ.pull M) A B) : Within M (Row.flow σ '' A) (Row.flow σ '' B) :=
    (f.tendsto.eventually h).mono fun μ h t => by rw [← mul_div_cancel_right₀ t σ.pos.ne', spans_flow, spans_flow]; exact h _
  refine ⟨fun p => mul_nonneg pos (h.nonneg (p.flow σ)), fun p => ?_, fun p => ?_, fun p p' e => ?_, fun {P P'} g p p' o => mul_le_mul_of_nonneg_left ?_ pos, fun p p' a b c =>
    mul_le_mul_of_nonneg_left (h.within (p.flow σ) (p'.flow σ) ((within a).mono (image_union ..).le) ((within b).mono (image_union ..).le) (within c)) pos⟩
  · rw [f.mass fin p, mul_left_comm]; exact mul_le_mul_of_nonneg_left (h.le (p.flow σ)) pos
  · replace p := p.flow σ
    simp only [Formal.flow, image_union, ← mul_add] at p ⊢; exact mul_le_mul_of_nonneg_left (h.ext p) pos
  · rw [flow_prod, h.prod (p.flow σ) (p'.flow σ) (congrArg (· / σ.c) e), mul_add]
  exact h.onto (P := P.flow σ) (P' := P'.flow σ) ⟨fun i j => σ.hom (g.u i j), div_le_div_of_nonneg_right g.le σ.pos.le, fun i j => sub_div P.e P'.e σ.c ▸ σ.mem_rat.2 (g.mem i j),
    (flow_mul ..).trans_le (image_mono g.gen), (flow_mul ..).trans_le (image_mono g.rel)⟩ (p.flow σ) (p'.flow σ) ((image_mono o).trans (flow_mul ..).ge)

theorem alike_flow (f : Flows σ') (e : σ'.c = σ.c⁻¹) (inv : σ'.hom = σ.inv) {B : Set (Row X.Lim k Ω)} {C F δ}
    (h : AreAlike (σ.pull M) G B C ((fun p : Letter _ => ⟨p.src / σ'.c, p.tgt / σ'.c, σ'.hom p.val⟩) '' F) ν (σ.c ^ d * δ)) :
    AreAlike M G (Row.flow σ '' B) (Row.flow σ '' C ·) F (ν * σ.c ^ d) δ := by
  obtain ⟨μ, Rel, scale, rows, flat, h⟩ := h
  have pos := σ.pos
  have back (x) : σ'.onConsts.symm x = σ.onConsts x := Subtype.ext (by change σ'.inv x = σ.hom x; rw [← σ.right (σ'.inv x), ← inv, σ'.right])
  have model : σ.model (σ'.model μ.π) = μ.π := by
    funext a b s; simp only [Symmetry.model, back, RingEquiv.symm_apply_apply, inv, σ.left, e, div_inv_eq_mul, div_mul_cancel₀ _ pos.ne']
  have span (A : Set (Row X.Lim k Ω)) (t) : spans M (σ'.model μ.π) (Row.flow σ '' A) t = spans (σ.pull M) μ.π A (t / σ'.c) := by
    simpa only [model, e, div_inv_eq_mul, mul_div_cancel_right₀ _ pos.ne'] using spans_flow σ M (σ'.model μ.π) A (t / σ'.c)
  have act (a b s) : entrywise Ω M (σ'.model μ.π a b (ev s)) = entrywise Ω (σ.pull M) (μ.π (a / σ'.c) (b / σ'.c) (ev (σ'.hom s))) := by
    simp only [Symmetry.model, back, Variety.map_ev]; rfl
  refine ⟨f.comapScaledLengthModel μ, (Rel <| · / σ'.c), by simp only [scale, e, inv_inv], fun j => ?_, fun t => ⟨?_, (flat _).2.trans (span ..).ge⟩, fun p m => ?_⟩
  · rw [← image_union]
    exact forall_mem_image.2 fun x m ω i => show σ'.hom (σ.hom _) ∈ μ.𝓡.sec (x.deg / σ.c * σ'.c⁻¹) by rw [inv, σ.left, e, inv_inv, div_mul_cancel₀ _ pos.ne']; exact rows j x m ω i
  · obtain ⟨ι, _, src, z, e⟩ := (flat (t / σ'.c)).1
    exact ⟨ι, ‹_›, src, (σ.onConsts <| z · · ·), e.trans (by rw [coeffs_pull]; rfl)⟩
  obtain ⟨mem, l, l', x, y, z⟩ := h _ ⟨p, m, rfl⟩
  refine ⟨show σ'.hom p.val ∈ μ.𝓡.sec ((p.tgt - p.src) / σ'.c) by rwa [sub_div], (le_div_iff₀ (inv_pos.2 σ'.pos)).2 l, (le_div_iff₀ (inv_pos.2 σ'.pos)).2 l', ?_⟩
  rw [mul_assoc]
  constructor <;> simp only [span, act] <;> assumption

theorem thick_flow (f : Flows σ) (e : σ'.c = σ.c⁻¹) (inv : σ'.hom = σ.inv) {P : Formal X.Lim k} {μ m}
    (h : (P.presentationModule (σ.pull M) (f.comapScaledLengthModel μ).π).Thick (f.comapScaledLengthModel μ).𝓡 G X.geometry.toSpace {0} ((f.comapScaledLengthModel μ).ν * m).toNNReal) :
    ((P.flow σ).presentationModule M μ.π).Thick μ.𝓡 G X.geometry.toSpace {0} (μ.ν * m).toNNReal := by
  have pos := σ.pos
  have := σ'.thick h μ.is.le (image_subset_iff.2 fun p m => show σ.hom (σ'.hom p.2) ∈ μ.𝓡.sec (p.1 / σ'.c * σ.c⁻¹) by rwa [inv, σ.right, e, div_mul_cancel₀ _ (by positivity)])
  simp only [Symmetry.turn, e, inv, div_inv_eq_mul] at this
  rw [mdl_flow_eq_along]
  exact this.weaken (by simp) (by rw [mul_comm, ← Real.toNNReal_mul (by positivity)]; exact (congrArg _ (by field_simp)).le)

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup L n} {M : Presentation c.R Λ k}

variable (c) in
theorem exists_flows {s : ℚ} (pos : 0 < s) : ∃ σ σ', IsFlow (c := c) σ ∧ σ.c = s ∧ Flows (X := c.M.X) σ' ∧ σ'.c = σ.c⁻¹ ∧ σ'.hom = σ.inv :=
  ⟨c.flow ⟨s, pos⟩, c.flow ⟨_, inv_pos.2 pos⟩, ⟨⟨_, _, (c.M.root_above ⟨_, inv_pos.2 pos⟩).2, rfl⟩, ⟨c.flow ⟨_, inv_pos.2 pos⟩, rfl, rfl⟩, c.hom_Θ _, c.flow_act _,
    c.mapsTo_fam (c.M.root_emb _)⟩, rfl, ⟨_, _, (c.M.root_above ⟨_, inv_pos.2 (inv_pos.2 pos)⟩).2, rfl⟩, rfl, rfl⟩

variable {σ : Symmetry c.Y (2 * frank n - 2)} (f : IsFlow σ) {w : ℚ} {m₀ : ℝ≥0} {η S : ℝ} (s : IsSlow c G w m₀ η (σ.pull M)) (pa : 0 ≤ a)

include f s pa

theorem capped_flow {K lo hi e K' lo' hi' e'} (h : IsCapped c G M a K lo hi e S) (pK : 0 ≤ K) (pS : 0 ≤ S) (eq : K' = K * σ.c) (l : lo * σ.c ≤ lo') (l' : hi' ≤ hi * σ.c) (le : e ≤ e') :
    IsCapped c G (σ.pull M) (a * σ.c) K' lo' hi' e' (σ.c ^ (2 * frank n - 2) * S) := by
  have pos := σ.pos
  have mem {t} (m : t ∈ Icc lo' hi') : t / σ.c ∈ Icc lo hi := ⟨(le_div_iff₀ pos).2 (l.trans m.1), (div_le_iff₀ pos).2 (m.2.trans l')⟩
  refine ⟨fun t m => by grw [f.len s pa, h.1 _ (mem m)], fun t m => ?_⟩
  rw [eq, f.flows.len (M := M) s.fin (fits_cut (s.fitting (mul_nonneg pa pos.le) (zero_mul σ.c).ge) (mul_nonneg pK pos.le) (c.Θ_mem (mul_nonneg pK pos.le))), cut_flow, f.interior_eq, f.theta]
  grw [h.2 _ (mem m), le, mul_left_comm]

theorem first_flow {β 𝓔 r m ε ε' P} (h : IsFirst c (σ.pull M) G β (𝓓.image (· * σ.c)) (Finset.image (· * σ.c) 𝓔) (a * σ.c) (u * σ.c) r m ε (σ.c ^ (2 * frank n - 2) * S) P)
    (pr : 0 ≤ r) (pS : 0 ≤ S) (le : ε ≤ ε') : IsFirst c M G β 𝓓 𝓔 a u r m ε' S (P.flow σ) := by
  have pos := σ.pos
  have pd : (0 : ℝ) < σ.c ^ (2 * frank n - 2) := by positivity
  have p : P.Fits (sections _) (0 * σ.c) := (zero_mul σ.c).symm ▸ h.fits
  obtain ⟨x, mx, len⟩ := h.lower
  obtain ⟨y, my, below⟩ := Finset.exists_mem_image.1 h.below
  obtain ⟨σ', e, inv⟩ := f.back
  refine {
    fits := p.flow σ
    src := forall_mem_image.2 h.src
    lower := ⟨x / σ.c, ⟨div_nonneg mx.1 pos.le, (div_le_iff₀ pos).2 mx.2⟩, fun t m => le_of_mul_le_mul_left ?lower pd⟩
    upper t m := le_of_mul_le_mul_left ?upper pd
    below := ⟨y, my, fun ρ weak μ bound => le_of_mul_le_mul_left ?_ pd⟩
    thick := (f.flows.tendsto.eventually h.thick).mono fun _ => thick_flow f.flows e inv }
  case lower =>
    have := len _ (Finset.mem_image_of_mem _ m)
    rw [f.len s pa, f.flows.len (M := M) s.fin p, add_div, mul_div_cancel_right₀ _ pos.ne'] at this
    linear_combination this + σ.c ^ (2 * frank n - 2) * r * S * le
  case upper =>
    have := h.upper _ (Finset.mem_image_of_mem _ m)
    rw [f.flows.len (M := M) s.fin p, mul_div_cancel_right₀ _ pos.ne'] at this
    linear_combination this
  linear_combination σ.c ^ (2 * frank n - 2) * r * S * le + below _ (weak_flow (M := M) f.flows s.fin weak) (σ.c ^ (2 * frank n - 2) * μ) fun g m => by
    rw [move_flow σ _ (f.act g), f.interior_eq, mul_div_cancel_right₀ _ pos.ne']; exact mul_le_mul_of_nonneg_left (bound g m) pd.le

end First

end FormsAsCovers.Summit.Robustness.Second
