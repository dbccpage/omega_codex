import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.IntegralBases.BalancedLatticePurity

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {U V R : Set Site} {θ ε ρ γ c : ℝ} {σ : Scales}
  {T : Stalk K X.G X.P} {φ : K.Map Unit Unit} {β : Cell X.G} {u v : Width} {Γ : K.Sub Unit}
set_option linter.unusedSectionVars false

variable (X) in
def _root_.SteinbergForms.Canonical.Target.Boxed : Prop := ∀ {D R φ N χ}, X.IsPack D R φ → X.V.Fits R χ → X.V.Fits N χ → Disjoint R.sites N.sites →
  ∃ Γ, Star X.V R ![N] ![χ] Γ ∧ (HasJets φ Γ fun y => N.K (X.pt y) χ) ∧ ∀ y {α β}, InGraphs χ α β → Γ ≤ R.K (X.pt y) α ⊔ N.K (X.pt y) β

structure Based (T : Stalk K X.G X.P) (V : Set Site) (φ : K.Map Unit Unit) : Prop where
  countable : V.Countable
  subset : T.sites ⊆ V
  off : Disjoint Y.sites V
  on : On V φ.graph
  range : φ.range = T.space

def fibre (T : Stalk K X.G X.P) (φ : K.Map Unit Unit) (β : Cell X.G) (y : Y.Pt) := φ.preimage (T.K (X.pt y) β)

structure Diagonal (p : X.Pack v (σ.div v)) (V : Set Site) (A : Y.Pt → K.Sub Unit) (c : ℝ) (Γ : K.Sub Unit) : Prop where
  on : On (p.R.sites ∪ V) Γ
  le : exc ⊤ Γ ≤ c
  null (E) : Γ ≤ (divisorCoordinateFunction p E).null A

namespace Based
variable (h : Based T V φ)
include h

theorem fam (f : X.V.Fits T β) : Fam Y V (fibre T φ β) := ((((X.fam f (h.off.mono_right h.subset)).mono h.subset).comap _).inf (.const h.on h.off)).map _
theorem exc_top_fibre (f : X.V.Fits T β) (y) : exc ⊤ (fibre T φ β y) = T.unit * β.area := by rw [fibre, ← excess_range₂, h.range, X.exc_K f]

theorem le {Z y} (l : Γ ≤ T.K (X.pt y) β ⊔ Z) (o : On Vᶜ Z) : φ.preimage Γ ≤ fibre T φ β y ⊔ Z := by
  have := h.on; have := h.subset; have := T.on_K
  simpa [fibre] using (φ.preimage_mono (by simpa using l)).trans (preimage_sup_pow φ (T.K (X.pt y) β) Z o)

theorem diagonal (p : X.Pack v (σ.div v)) (f : X.V.Fits T β) (d : Disjoint p.R.sites V) (s : Star X.V p.R ![T] ![β] Γ) (j : HasJets p.φ Γ fun y => T.K (X.pt y) β)
    (l : X.G.vol (v + T.width + X.V.bound • β.peak) ≤ c) : Diagonal p V (fibre T φ β) (p.R.unit * c * (T.unit * β.area)) (φ.preimage (Γ ⊔ p.φ.ker)) := by
  have := h.on; have := h.subset; have := p.on_φ; have := p.R.on_space; have := T.on_space; have := T.unit_pos; have := p.R.unit_pos; have := β.area_nonneg
  have : On (p.R.sites ∪ T.sites) Γ := On.mono s.on (by simp)
  refine ⟨by sites, ?_, fun E => ?_⟩
  · have e := inf_pow_sup (X := T.space) (Q := p.R.space) (Q' := p.φ.ker) (by sites) (by sites)
    rw [p.compl.sup_eq_top, pow_top, inf_top_eq, pow_unit, pow_unit] at e
    grw [← excess_range₂, h.range, e, excess_sup_sup, excess_eq_zero₂.2 inf_le_right, inf_comm, s.le_one, p.width_eq, l, add_zero]
  have a := (X.fam f (h.off.mono_right h.subset)).mono h.subset
  refine (φ.preimage_mono (sup_le ((divisorCoordinateFunction p E).of_jets j a a fun _ => le_rfl) fun x m => ?_)).trans (((divisorCoordinateFunction p E).sections d).preimage a h.on)
  rw [Lin.Map.mem_preimage, Lin.Sub.mem_bot] at m
  exact Lin.Map.mem_preimage.2 (by rw [show wide Unit _ x = 0 by ext; simp [wide, Reader.ρ, show (fun _ => x ()) = x from rfl, m]]; exact zero_mem _)
end Based

theorem Reader.le_length_bot (p : X.Pack v (σ.div v)) (z : 0 ≤ θ) :
    θ * (p.R.unit * X.G.vol v) ≤ (Scales.reader p v).length θ (fun _ => (⊥ : K.Sub Unit)) (ball 0) := by
  have x := σ.dep_jet (Y := Y) (ι := Unit) (θ := θ) (le_refl v) le_rfl
  rw [act_right, dep_eq (by grw [lat_le_ball, ball_right]), dep_eq (by grw [lat_le_ball, σ.jet_ball, ball_right]), ← lat_right, sup_bot_eq, len_lat_ball _ z, rk_right,
    σ.rk_frame X (p.width_eq ▸ p.R.width_pos)] at x
  rw [Reader.length_eq_probe_of_disjoint_sites _ (.bot (U := ∅)) (by simp) le_rfl (by simp) (by simp), probe, Cover.Lengths.Reads.bot.value_eq, Scales.unit_eq]
  exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (by simpa using x) (rk_nonneg _) : _ * (θ * (σ.unit Y * X.G.vol v)) ≤ _)

theorem Diagonal.absorb {p : X.Pack v (σ.div v)} {A μ} (h : Diagonal p V A (p.R.unit * c * μ) Γ) (a : Fam Y V A) (rA : ∀ y, exc ⊤ (A y) = μ) (μ₀ : 0 < μ)
    (cV : V.Countable) (cR : R.Countable) (d : Disjoint V R) (l : p.R.sites ⊆ R) (θ₀ : 0 < θ) (ρ₁ : 1 ≤ ρ) (ε₀ : 0 < ε) :
    ∃ G ≤ ball 0, Lies Rᶜ G ∧ frk G ≤ ρ * μ ∧ ∃ S ≤ ball 0, Lies p.R.sites S ∧ dep θ S ((G : K.Mod Unit) • S ⊔ sub Γ) ≤ ε ∧
      (ρ - 1) * dep θ (ball 0) S ≤ θ * p.R.unit * (c - X.G.vol v) := by
  obtain ⟨G, iG, oG, rG, S, iS, oS, near, min⟩ := petridis (S := ball 0) (M := ball 0) (N := sub Γ) (U := p.R.sites) (ρ := ρ * μ) θ cV cR le_rfl le_rfl (by simp)
    (by simp) (by sites [h.on]) (by positivity) ε₀
  simp only [ball_smul, twist_zero] at near min
  refine ⟨G, iG, oG, rG, S, iS, oS, near, le_of_mul_le_mul_left ?_ μ₀⟩
  let r := Scales.reader p v
  have x := r.le_length_smul (ι := Unit) (U := ∅) (b := 1) θ₀ cV (by simp) (by simpa using (d.mono_right l).symm) (by simp) a .bot (lies_ball _ 0) le_rfl iS
    (rA · |>.le) (by simp) (Lies.inl oS)
  simp only [dep_ball θ₀.le, rA, mean_const, bot_sup_eq, pow_unit, ball_smul, twist_zero] at x
  grw [r.length_eq (A := A) iS, ← r.null_le, ← show Γ ≤ r.null A from h.null _, r.length_eq iS] at x
  have y := Reader.le_length_bot p θ₀.le
  grw [Reader.length_eq _ le_rfl, dep_triangle θ₀.le _ S] at y
  linear_combination x + min + μ * y + dep_le θ₀.le (ball 0) Γ + θ * h.le

theorem Wide.pure (W : Wide X σ.div) (γ₀ : 0 < γ) (γ₁ : γ ≤ 1) : ∃ e > 0, ∀ u v : Width, u.Pos → v.Pos → ∃ κ > 0, ∀ θ ≥ 1, ∀ T ∈ X.V.frames, T.width = u →
    ∀ p : X.Pack v (σ.div v), ∃ L : Set Site, L.Countable ∧ Disjoint L T.sites ∧ ∀ᶠ β in X.G.thin, ∀ {V R φ Λ Γ S ε}, Based T V φ → Disjoint L V →
      Balanced Y.gauss.mean V Λ (fibre T φ β) (T.unit * β.area) θ e → rk Λ = rk T.space →
      Diagonal p V (fibre T φ β) (p.R.unit * ((1 + e) * X.G.vol u) * (T.unit * β.area)) Γ → Set.Countable R → Disjoint p.R.sites R → V ⊆ R → 0 < ε → S ≤ ball 0 →
      Lies p.R.sites S → dep θ (ball 0) S ≤ θ * p.R.unit * κ → ∃ W ≤ S, Lies Rᶜ W ∧ frk W ≤ (1 + γ) * (p.R.unit * β.area) ∧ ∃ Z ≤ ball 0, Lies V Z ∧
        dep θ (S • Z) (W ⊔ sub Γ) ≤ ε ∧ (1 - γ) * (θ * (T.unit * β.area)) ≤ Y.gauss.mean fun y => dep θ Z (sub (fibre T φ β y)) := by
  obtain ⟨e, e₀, pure⟩ := PairedFactors.pure X γ₀ γ₁
  refine ⟨e, e₀, fun u v u₀ v₀ => ?_⟩
  obtain ⟨t, t₀, t₁, small, lt⟩ := exists_small (v := u ⊓ v) (fun i => lt_min (u₀ i) (v₀ i)) 2 e₀
  obtain ⟨E, c, c₀, b, b₀, W⟩ := W (u + v) t ⟨t₀, t₁⟩
  refine ⟨t * c * b, by positivity, ?_⟩
  rintro θ one T m rfl p
  obtain ⟨L, B, w, ℓ, dL, vol, W⟩ := W θ one _ (p.R.countable.union T.countable)
  obtain ⟨_, fill⟩ := W p (fun i => (lt i).trans_le inf_le_right) (fun i => by simp [(u₀ i).le]) (by simp)
  obtain ⟨G, oG, rG, box⟩ := ℓ.exists_box (u := w + (T.width + v)) m (fun i => (lt i).le.trans inf_le_left) (by sites) fun i => by simp; linarith [v₀ i]
  simp only [pow_unit] at rG box
  refine ⟨L, ℓ.countable, by sites, ?_⟩
  filter_upwards [X.thin_fits m, Cell.thin_ne_zero, box] with β f z box V R φ Λ Γ S ε h d bal rΛ diag cR dR sub ε₀ iS oS near
  have := Cell.area_pos.2 z; have := p.R.unit_pos; have := T.unit_pos; have := h.on; have := h.subset; have := ℓ.fam.on
  replace oG : On (L ∪ V) (φ.preimage G) := by sites
  have s := (divisorCoordinateFunction p E).sections (U := L ∪ V) (show Disjoint p.R.sites _ by sites)
  have a := ℓ.fam.inl.sup (h.fam f).inr
  refine (pure (r := divisorCoordinateFunction p E) (R := R ∪ L) (ν := p.R.unit * β.area) bal (h.fam f) ℓ.fam ℓ.countable (cR.union ℓ.countable) (show Disjoint p.R.sites _ by sites)
    (by sites) d (by rw [fill.size]; positivity) (by positivity) ε₀ ℓ.corank (On.mono oG (by sites)) diag.on
    (sup_le ((s.const oG).trans (s.mono (.const oG s.disjoint) a fun y => ?_)) ((diag.null E).trans (s.mono (h.fam f).inr a fun _ => le_sup_right))) ?_
    (diag.le.trans_eq (by rw [rΛ, T.rk_space]; ring)) iS oS ?_).imp fun W ⟨a, b, c⟩ => ⟨a, Lies.mono b (by simp), c⟩
  · refine (h.le ?_ (by sites)).trans_eq (sup_comm ..)
    grw [box y, sup_comm]
  · rw [← excess_range₂, h.range, fill.size]; linear_combination p.R.unit * β.area * (rG + b * T.unit * (vol + c * (small + t₀.le)))
  · have x := fill.le
    have θ₀ : 0 < θ := by positivity
    grw [Reader.length_eq _ le_rfl, dep_triangle θ₀.le _ S] at x
    rw [fill.size, Reader.length_eq _ iS]; linear_combination x + near + p.R.unit * c * b * θ * small

end SteinbergForms.Canonical.PairedFactors
