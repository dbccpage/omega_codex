import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ModelSites
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.Defs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety RamanujanBound Tests.Filtration Finset Transport
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg rowModuleFunctor Scales)
open Language.Thick (coh)
open FormsAsCovers.Shear (tw)
open scoped ENNReal

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [NeZero d] [Fintype ι] {a b g h k : Deg H} {E F Q : Y.Cx H} {ε θ δ : ℝ}

variable (d) in
irreducible_def plan : Plan := (exists_core d).choose

variable (d) in
theorem exists_frames : ∃ (C : ℝ) (z : Fin (d + 1) → ℂ),
    (1 ≤ C ∧ ∑ n, z n = 1 ∧ ∀ (i : Frame.Case d) h, IsAmple i.A h → ∃ σ : Stability (i.𝔸.Mod i.c.R), Frame.IsSharp i.A h C z σ) ∧
    ∀ {P : Type} [Divisors P] {X : Summit.Model P d} (Y : X.Over) {H k}, IsAmple (Y.all.rich H) k →
    ∃ σ : Stability (Y.Cx H), Frame.IsSharp (Y.all.rich H) k C z σ ∧ ∀ (𝒮 : Sites (Y.all.deg H)) {h ζ}, ζ ∈ Set.Icc (0 : ℝ) (1 / 2) → (1 - ζ) • h = k →
      ∀ {κ Φ : Type} [Fintype κ] [Finite Φ] {τ} {w : ℝ → κ → _} (E : Φ → Φ → 𝒮.consts), (plan d).Letters h (Y.all.rich H) ζ τ w → (∀ t ∈ (plan d).steps, ∀ k, w t k ∈ 𝒮.free) →
      ∀ m, ∀ ε > 0, ∃ F, (plan d).Has h 𝒮 E w F ∧
        ∀ {X}, σ.Between (-(2 * Real.pi / 3)) (Real.pi / 6) X → size h X ≤ m → (plan d).Smoothed h (Y.all.rich H) (ε + (plan d).C * (plan d).lost h ζ τ X) X (smooth F X) :=
  plan_def d ▸ (exists_core d).choose_spec.imp fun _ => .imp fun _ => And.imp_right fun h _ _ _ Y H _ => h ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩

variable (Y) in
def frame (am : IsAmple (Y.all.rich H) k) : Stability (Y.Cx H) := ((exists_frames d).choose_spec.choose_spec.2 Y am).choose

variable (d) in
theorem frame_sharp : ∃ (C : ℝ) (z : _), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} (Y : X.Over) {H k} (am : IsAmple (Y.all.rich H) k), Frame.IsSharp (Y.all.rich H) k C z (frame Y am) :=
  ⟨_, _, fun Y _ _ am => ((exists_frames d).choose_spec.choose_spec.2 Y am).choose_spec.1⟩

variable (d) in
theorem frame_constants : ∃ (C : ℝ) (z : Fin (d + 1) → ℂ), 1 ≤ C ∧ ∑ n, z n = 1 ∧ (∀ (i : Frame.Case d) h, IsAmple i.A h → ∃ σ : Stability (i.𝔸.Mod i.c.R), Frame.IsSharp i.A h C z σ) ∧
    ∀ {P : Type} [Divisors P] {X : Summit.Model P d} (Y : X.Over) {H k} (am : IsAmple (Y.all.rich H) k), Frame.IsSharp (Y.all.rich H) k C z (frame Y am) :=
  have h := (exists_frames d).choose_spec.choose_spec
  ⟨_, _, h.1.1, h.1.2.1, h.1.2.2, fun Y _ _ am => (h.2 Y am).choose_spec.1⟩

variable (Y) in
theorem exists_factors (𝒮 : Sites (Y.all.deg H)) (am : IsAmple (Y.all.rich H) k) {ζ} (m : ζ ∈ Set.Icc (0 : ℝ) (1 / 2)) (e : (1 - ζ) • h = k) {κ Φ : Type} [Fintype κ] [Finite Φ] {τ} {w : ℝ → κ → _}
    (E : Φ → Φ → 𝒮.consts) : (plan d).Letters h (Y.all.rich H) ζ τ w → (∀ t ∈ (plan d).steps, ∀ k, w t k ∈ 𝒮.free) →
      ∀ m, ∀ ε > 0, ∃ F, (plan d).Has h 𝒮 E w F ∧
      ∀ {X}, (frame Y am).Between (-(2 * Real.pi / 3)) (Real.pi / 6) X → size h X ≤ m → (plan d).Smoothed h (Y.all.rich H) (ε + (plan d).C * (plan d).lost h ζ τ X) X (smooth F X) :=
  ((exists_frames d).choose_spec.choose_spec.2 Y am).choose_spec.2 𝒮 m e E

theorem loss_le_rank {D s} (fine : IsFine D ((d + 1 : ℝ) • h) F) (nef : IsConvex h.1) (c : IsConvex g.1) (dom : Dom (Y.all.rich H) h g) (m : s ∈ Y.all.sec g) :
    loss h g (Y.all.of g s) F ≤ thin (injective Y H) h g F + 2 * (1 - ‖Y.fn s‖) * size h F := by
  obtain ⟨z, n, c, l, u⟩ := Summit.Model.Over.exists_completion c m
  have k : z * Y.const c ∈ Y.all.sec g := add_zero g.1 ▸ Y.all.mul n (Y.const_mem_sec c)
  grw [← loss_le_thin (U := injective Y H) (s := Y.all.of g (s + z * Y.const c)) ⟨g, _, add_mem m k, u, rfl⟩ (of_mem ..), loss_eq_sum, loss_eq_sum, size_eq_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j i => ?_
  obtain ⟨p, q⟩ := Frame.dom_row (v := g) nef i le_rfl (by simpa)
  generalize j • h = a at p q
  have e : rank ((coh 0 F).act a a (Y.all.of 0 (Y.const c))) = ‖UltraPower.mk late c‖ * len ((coh 0 F).obj a) := by
    have m : Scales 1 F (rowsOf F) := ⟨zero_le_one, fun _ _ _ _ _ _ _ => (one_mul _).symm, Frame.finite_rowsOf F⟩
    simpa only [m.reach_eq, m.dim_eq, one_mul, sub_self] using (fine.lies.rows p).reach_const c
  have le := rank_add_le ((coh 0 F).act a (a + g) (Y.all.of g s)) ((coh 0 F).act a a (Y.all.of 0 (Y.const c)) ≫ (coh 0 F).act a _ (Y.all.of g z))
  conv_lhs at le => rw [GrMod.act_comp _ (by simpa using of_mem ..), ← of_mul (g' := 0) n (Y.const_mem_sec c) (add_zero _), ← map_add, ← of_add m k]
  grw [rank_comp_le_left, e, len_le_row] at le
  grw [Frame.lossAt_le_irreg, fine.regular.irreg p, fine.regular.irreg q, ← isoError_le_lossAt 0, isoError_eq, isoError_eq]
  linarith [mul_le_mul_of_nonneg_right l (show 0 ≤ Tests.Mods.row F a from Tests.Mods.row_nonneg)]

variable {M N : ι → Y.Mod H} {T : Rel M} {U : Rel N}

theorem mul_total (s) : (Summit.Model.Over.mul (Covers.total M) a b s).hom = tot M a b (Y.all.of (b - a) s) := by rw [Summit.Model.Over.mul, GrMod.mk'_act (of_mem ..)]; rfl

theorem keepsOn_iff {J} : (sitesOn Y H J).Keeps T ↔ ∀ a c, (∀ n, Lies (.range J) (c n)) → T a ≤ (T a).comap (Summit.Model.Over.mul (Covers.total M) a a (Y.const c)).hom := by
  simp only [mul_total, sub_self]; exact forall_congr' fun a => forall_consts J (p := fun s => T a ≤ (T a).comap (tot M a a s))

theorem keeps_iff : (sites Y H).Keeps T ↔ ∀ a c, T a ≤ (T a).comap (Summit.Model.Over.mul (Covers.total M) a a (Y.const c)).hom :=
  keepsOn_iff.trans (forall₂_congr fun _ c => imp_iff_right fun n => (Nominal.lies (c n)).mono fun s _ => ⟨s, rfl⟩)

theorem respects_iff {f} : Covers.Respects (N := Covers.total M) k T θ δ a b f ↔
    ∀ ⦃e σ q⦄, Covers.IsRatio k θ (b - a) e (ground Y f) σ q → ratio T (a - e) a b (Y.all.of e σ) (Y.all.of (b - a + e) q) ≤ .ofReal δ := by
  simp only [Covers.Respects, mul_total, sub_sub_cancel, ← sub_add, Gauge.map_left]; rfl

theorem respects_twist {f} (r : Covers.Respects (N := Covers.total M) k T θ δ (a + g) (b + g) f) : Covers.Respects (N := Covers.total (M · |>.twist g)) k (T <| · + g) θ δ a b f := by
  rw [respects_iff, add_sub_add_right_eq_sub] at r
  refine (respects_iff (M := (M · |>.twist g)) (T := (T <| · + g))).2 fun _ _ _ i => ?_
  rw [ratio_twist, ← add_sub_right_comm]; exact r i

theorem defect_le {f} (r : Covers.Respects (N := Covers.total M) k T θ δ a b f) (nef : IsConvex k.1) (pos : 0 ≤ θ) (m : fixed Y f ∈ Y.all.sec ↑(b - a)) :
    defect T a b (Y.all.of (b - a) (fixed Y f)) ≤ .ofReal δ := by
  have e : Y.fn (fixed Y f) = ground Y f := rfl
  simpa [of_one] using respects_iff.1 r (e := 0) (σ := 1) (q := fixed Y f) ⟨convex_zero, by simpa using! Divisors.smul_mem pos nef, Y.all.one le_rfl, by rwa [add_zero], by simpa, by simpa [e]⟩

theorem Plan.Follows.respects {p : Plan} {γ ω f} (u : p.Follows h γ ω T U) (r : ∀ t ∈ p.rows, Covers.Respects (N := Covers.total M) k T θ δ (a + t • h) (b + t • h) f ∧
    ∀ ⦃e σ q⦄, Covers.IsRatio k θ (b - a) e (ground Y f) σ q → ω (a - e + t • h) (a + t • h) (Y.all.of e σ) ≤ .ofReal δ) : Covers.Respects (N := Covers.total N) k U θ (p.C * δ) a b f :=
  respects_iff.2 fun e σ q i => (u.ratio (by simpa using of_mem ..) (sub_add b a e ▸ of_mem ..) fun t m =>
    ⟨by simpa only [add_sub_add_right_eq_sub, add_sub_right_comm a] using respects_iff.1 (r t m).1 (by rwa [add_sub_add_right_eq_sub]), (r t m).2 i⟩).trans (by simp [ENNReal.ofReal_mul])

structure Stands (k : Deg H) (ε : ℝ) (E : Y.Cx H) (N : Y.Mod H) : Prop where
  scales : Scales 1 E N
  field : ∃ (M : Y.Mod H) (u : M ⟶ N), ∀ g, Dom (Y.all.rich H) k g → Summit.Model.Over.IsOver M g ∧ off Rk (u.app g).hom ≤ .ofReal ε
  same : ∃ γ, Nonempty (N ≅ (again γ).obj (rowsOf E))

theorem Stands.mono {N ε'} (s : Stands k ε E N) (d : Dom (Y.all.rich H) k h) (l : ε ≤ ε') : Stands h ε' E N :=
  ⟨s.1, s.2.imp fun _ => .imp fun _ k g i => (k g (d.trans i)).imp_right (·.trans (ENNReal.ofReal_le_ofReal l)), s.3⟩

theorem Stands.twist {N} (s : Stands (k + h) ε E N) (dom : Dom (Y.all.rich H) h g) : Stands k ε ((tw _ _ g).obj E) (N.twist g) := by
  obtain ⟨m, ⟨M, u, l⟩, γ, ⟨e⟩⟩ := s
  refine ⟨⟨zero_le_one, fun α β _ _ a b x => (m.2 (a · + g) (b · + g) x).trans (congrArg _ (blockRank_tw a b x E g)), fun _ => m.3 _⟩, ⟨_, (GrMod.twistF _ _ g).map u,
    fun a i => (l _ (i.add dom)).imp_left ?_⟩, γ, ⟨againTw γ E g e⟩⟩
  rw [isOver_iff, isOver_iff]; exact id

theorem Plan.Follows.twist {p : Plan} {γ ω} (u : p.Follows h γ ω T U) (g : Deg H) :
    p.Follows h (γ <| · + g) (fun c a => ω (c + g) (a + g)) (M := (M · |>.twist g)) (N := (N · |>.twist g)) (T <| · + g) (U <| · + g) :=
  ⟨fun {c a b _ _ _} m n l => u.ratio (c := c + g) (a := a + g) (b := b + g) (by simpa) (by simpa) fun t i => by simp only [add_right_comm _ g]; exact l t i,
    fun {a _} l => u.graph (a := a + g) fun t i => add_right_comm a .. ▸ l t i⟩

theorem Plan.Has.stands {κ Φ : Type} [Fintype κ] {p : Plan} {J} {e : Φ → Φ → _} {w : ℝ → κ → _} {V D} (has : p.Has h (sitesOn Y H J) e w V) (nef : IsConvex h.1) (t : IsExt E F Q)
    (fine : IsFine D k F) (dom : Dom (Y.all.rich H) k ((2⁻¹ : ℝ) • h)) (s : p.Smoothed h (Y.all.rich H) ε E (smooth V E)) : Stands (p.w • h) ε (smooth V Q) (smoothRows (regroupPermOn J) V Q) := by
  refine ⟨scales_smooth .., ((areLayers_sites Y H J).exists_over t V).imp fun _ => .imp fun _ u g i =>
    ⟨isOver_iff.2 (u.2 g fun l s => ?_), (u.1 g).trans (ENNReal.ofReal_le_ofReal (s.regular i))⟩, regroupPermOn J ^ V.length, ⟨.refl _⟩⟩
  obtain ⟨t, m, e⟩ := has.rows l s
  obtain ⟨x, y⟩ := p.rows_mem t m
  have i := dom.trans (((i.add (.refl ((Y.all.rich H).nef.smul_mem x nef))).congr (add_smul ..).symm (congrArg _ e)).of_le nef (by linarith [p.le]))
  exact ⟨fine.regular.irreg i, isOver_iff.1 (fine.lies.rows i)⟩

end FormsAsCovers.Summit.Robustness.Exact
