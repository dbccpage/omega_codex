import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.FreeModuleLattices

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Slow
open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks Grand
open QuaternionForms (Gauge consts)
open Grand.Variety (ev od)
open FormsAsCovers.Blur.True (IsScalar)
open scoped ENNReal NNReal

variable {R Λ ι : Type} [Sections R] [Ring Λ] {G : Gauge Λ}
open Ambient (self)
variable {k k' j : ℕ} {X : Atlas R k k' j} {Y : Space R} {A : Ambient R Λ} {m : ℝ≥0} {ε δ : ℝ≥0∞} {𝓣 : Set ℚ} {a t T : ℚ} {Z : ℚ → Submodule Λ A.V} {θ : R}

theorem self_thick (Y : Space R) : (self Y).IsThick Y.G Y {0} 1 (self Y).Γ :=
  ⟨⟨⟨⟨fun _ _ => map_add .., fun _ _ => map_mul ..⟩, (self Y).maps, fun _ _ _ _ => by simp⟩, fun _ _ _ _ _ _ => by
    rw [Finset.sum_singleton, sub_zero, ENNReal.coe_one, one_mul]; exact Y.G.anti_right le_sup_left⟩, le_rfl⟩

theorem rows_sub (h : X.Good Y 𝓣 ε) (le : Z ≤ A.Γ) (t) : X.rows A X.π X.T Z t ≤ X.top A X.π t := sup_le (Submodule.map_mono (le _)) <| by
  rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩
  rw [A.row_apply]; refine sum_mem fun i _ => ⟨_, A.holds (X.π (t - (X.T + X.w)) t (od (X.row.q i))).2 _ _ (A.maps (b := X.ω) (by rw [sub_sub_cancel]; exact h.row.den.2) _ (m.1 i trivial)), ?_⟩
  rw [A.act_mul, X.mul X.𝓡.one_mem (h.row.num i).1, one_mul]; rfl

variable (X) in
abbrev letter (p : Letter R) : consts R := X.π (p.tgt - (p.src - X.ω + 2 * X.w)) (p.tgt - (p.src - X.ω)) (od (X.s * X.s')) * X.π (X.ω - 2 * X.w) (p.tgt - (p.src - X.ω + 2 * X.w)) (ev p.val)

theorem moves_letter (h : X.Good Y 𝓣 ε) (thick : A.IsThick G Y {0} m A.Γ) {p : Letter R} (mem : ev p.val ∈ X.𝓡.sec (p.tgt - p.src)) (a : p.src ∈ 𝓣) (b : p.tgt ≤ X.τ) :
    X.Moves G A (X.lifts p.src) (fun i => X.C.L p.tgt * (X.π p.src p.tgt (ev p.val) * (X.π (X.ω - 2 * X.w) p.src (od ((X.lifts p.src).q i)) * X.C.E 0 0)))
      (X.C.L (p.tgt - (p.src - X.ω)) * letter X p * X.C.E 0 0) (8 * m * (ε / (j + 1))) := by
  have close := h.lifts _ a
  obtain ⟨y, e⟩ : ∃ y, y = X.π (X.ω - 2 * X.w) (p.tgt - (p.src - X.ω + 2 * X.w)) (ev p.val) := ⟨_, rfl⟩
  have comm (s) : Commute (y * X.C.E 0 0) (shared s) := (e ▸ h.even (by convert mem using 2; ring) (ev (ev s)) : Commute y.1 _).mul_left (aside_shared (X.C.const ..).2 s)
  refine le_trans (le_of_eq ?_) (le_trans (Atlas.Moves.mul (close.moves thick b) (mul_mem y.2 (X.C.const 0 0).1) comm) (le_self_add.trans_eq (show _ + 4 * m * (ε / (j + 1)) = _ by ring)))
  congr! 6 with i
  · dsimp only; rw [← mul_assoc (X.π ..).1, X.mul mem (close.num i).1, Variety.commute_evenEmbedding_oddEmbedding, ← X.mul (b := p.tgt - (p.src - X.ω + 2 * X.w)) (close.num i).1 mem, ← e]; simp only [mul_assoc]
  · simp only [e, Subring.coe_mul, mul_assoc]

variable (X Y) in
structure Swaps (a : ℚ) (θ : R) (δ : ℝ≥0∞) : Prop where
  pos : 0 ≤ a
  scalar : IsScalar θ
  mem : θ ∈ X.𝓡.sec a ∧ θ ∈ (sections R).sec a
  near {t T : ℚ} : X.ω ≤ t → t + a ≤ X.τ → T ∈ Set.Icc X.ω X.τ → letI U := X.lat Y (X.up (t + a) * X.π t (t + a) θ) T; letI U' := X.lat Y (X.up t * θ * X.ϑ (-a)) T
    Y.G U (U' ⊔ X.null Y) ≤ δ ∧ Y.G U' (U ⊔ X.null Y) ≤ δ

namespace Swaps
variable (s : Swaps X Y a θ (ε / (j + 1))) (h : X.Good Y 𝓣 ε) (le : 8 * m * (ε / (j + 1)) ≤ δ)
include s h

theorem rels (t) : X.rels A X.π t ≤ (X.rels A X.π (t + a)).comap (A.act (X.π t (t + a) θ)) := Submodule.map_le_iff_le_comap.1 <| (Submodule.map_iSup ..).trans_le <| iSup_mono fun r => by
  refine (A.im_mul ..).ge.trans (le_of_eq_of_le (congrArg (A.im · _) ?_) ((A.holds (X.π (t - X.eqs.deg r) (t + a - X.eqs.deg r) θ).2 _).le _))
  simp only [Stencil.row, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := h.even (a := t - X.eqs.deg r) (b := t + a - X.eqs.deg r) (s := θ) (by simpa [s.scalar.ev_eq] using s.mem.1) (ev (X.eqs.c r i))
  rw [s.scalar.ev_eq] at this
  rw [Stencil.coeff, ← this.right_comm, X.mul s.mem.1 (h.mem r i), X.mul (h.mem r i) s.mem.1, s.scalar.commute]

include le

theorem image {𝒢} (z : A.IsThick G Y 𝒢 m Z) (two : 𝒢.card ≤ 2) (p : X.ω ≤ t) (l : t + a ≤ X.τ) (gap : ∀ g ∈ 𝒢, T - g ≤ 0 ∨ T - g ∈ Set.Icc X.ω X.τ) :
    letI U := A.im (X.C.L (t + a) * X.π t (t + a) θ) (Z T); letI U' := A.im θ (A.im (X.C.L t) (Z T)); G U U' ≤ δ ∧ G U' U ≤ δ := by
  have key {x y} (mx : X.ϑ.IsAffine x) (my : X.ϑ.IsAffine y) (near : ∀ T ∈ Set.Icc X.ω X.τ, Y.G (X.lat Y x T) (X.lat Y y T ⊔ X.null Y) ≤ ε / (j + 1)) :=
    (Atlas.transfer (δ := ε / (j + 1)) (T := fun _ : Unit => T) (t := fun _ : Unit => T) z two (fun _ => mx) (fun _ => my) (fun g m => by
      rw [iSup_const, iSup_const]; exact (gap g m).elim (fun l => by simp [Ambient.lat, (h.empty l).1, -Rat.cast_sub]) (near _)) (t + a + T - X.ω)).trans
        (le_self_add.trans (le_of_eq_of_le (show _ + 6 * m * (ε / (j + 1)) = _ by ring) le))
  have x := X.ϑ.const (x := X.up (t + a) * X.π t (t + a) θ) (X.π .. * X.π ..).2; have y := X.ϑ.isAffine (x := X.up t * θ) (const_mul_mem (X.π ..).2 s.mem.2)
  have := And.intro (key x y fun _ m => (s.near p l m).1) (key y x fun _ m => (s.near p l m).2)
  rwa [iSup_const, iSup_const, X.im_chart' l, X.im_chart (t := t) (by linarith [s.pos]), ← s.scalar.commute, A.im_mul θ] at this

variable {σ : ℚ → consts R} (low : Link X.toScheme X.C A G Y X.π σ X.T m δ t) (p : X.ω ≤ t) (l : t + a ≤ X.τ)
include low p l

theorem images : letI U := A.im (X.C.L (t + a) * X.π t (t + a) θ) (A.Γ X.ω); letI U' := A.im (X.C.E 0 0 * θ) (A.Γ t); G U U' ≤ δ + δ ∧ G U' U ≤ δ + δ := by
  obtain ⟨x, y⟩ := s.image h le (T := X.ω) low.free (by simp) p l (by simp [X.order.2.2.1])
  rw [← s.scalar.commute, A.im_mul θ]; exact ⟨near_trans x ((G.map_le ..).trans (low.into' low.thick)), near_trans ((G.map_le ..).trans (low.onto' low.free)) y⟩

theorem ker (high : Link X.toScheme X.C A G Y X.π σ X.T m δ (t + a)) (mt : t ∈ 𝓣) (gap : t + a ≤ X.T ∨ X.T + X.ω ≤ t + a) (z : A.IsThick G Y {0, X.T} m Z) :
    letI U := A.im (X.C.L t) (X.top A X.π t ⊓ (X.rels A X.π (t + a) ⊔ X.rows A X.π X.T Z (t + a)).comap (A.act (X.π t (t + a) θ)))
    letI U' := A.im (X.C.E 0 0) (A.Γ t ⊓ (Z (t + a)).comap (A.act θ)); G U U' ≤ 23 * δ ∧ G U' U ≤ 11 * δ := by
  obtain ⟨_, _, top, _, _⟩ := X.order; have := s.pos
  have st (x y) := (A.holds (X.C.const x y).1 t).inf ((z.holds (X.C.const x y).1 (t + a)).comap (s.scalar.commute _).symm)
  have lift := h.liftable (Rel := fun t => A.Γ t ⊓ (Z (t + a)).comap (A.act θ)) low.free mt (by linarith) inf_le_left st le
  have close := h.lifts t mt
  have one := ((moves_letter (p := ⟨t, t + a, θ⟩) h low.free (by simpa [s.scalar.ev_eq] using s.mem.1) mt l).near (A.Γ t ⊓ (Z (t + a)).comap (A.act θ))).1.trans le
  simp only [Subring.coe_mul, s.scalar.ev_eq, show t + a - (t - X.ω) = X.ω + a by ring] at one
  rw [X.mul close.den.1 s.mem.1, ← s.scalar.commute, ← X.mul (b := X.ω) s.mem.1 close.den.1, ← A.im_row, ← A.im_row, ← mul_assoc] at one
  have two := near_trans (s.image h le (T := t + a) z Finset.card_le_two le_rfl (by linarith) (by grind)).1 ((G.map_le ..).trans ((h.into z subset_rfl top l).trans le))
  obtain ⟨u, e⟩ := s.scalar.1.exists_left_inv
  replace two := (G.map_le (A.act u) ..).trans two
  rw [add_sub_cancel_left, ← Ambient.im, ← Ambient.im, ← Ambient.im, ← A.im_mul u θ, e, ← A.im_mul 1, one_mul] at two
  have three := high.back (U := A.im (X.π t (t + a) θ) (X.lift A X.π (X.C.E 0 0) (fun t => A.Γ t ⊓ (Z (t + a)).comap (A.act θ)) t)) ((Submodule.map_mono lift.sub).trans (by
      rw [← Ambient.im, ← A.im_mul, X.mul s.mem.1 X.𝓡.one_mem, s.scalar.commute, ← X.mul (b := t + a) X.𝓡.one_mem s.mem.1]; exact (A.holds (X.π ..).2 _).le _)) (rows_sub h z.le _) <|
    near_trans one (near_trans ((G.mono_left (by
      rintro _ ⟨ξ, m, rfl⟩
      refine ⟨_, ⟨_, z.holds (mul_mem (X.π (X.ω - 2 * X.w) X.ω (od (X.s * X.s'))).2 (X.C.const 0 0).1) _ _ m.2, rfl⟩, ?_⟩
      rw [A.act_mul _ θ, A.act_mul _ (_ * θ), ← mul_assoc, ← s.scalar.commute, A.act_mul, ← mul_assoc u, e, one_mul, ← mul_assoc])).trans two) (high.rows_onto z))
  have x := lift.into; have y := lift.onto; have sub := lift.sub
  generalize X.lift A .. = U at *
  rw [G.map_left] at three
  rw [sup_comm] at three
  replace three := (G.anti_right (inf_le_inf_right _ sub)).trans ((G.self_inf ..).trans_le three)
  refine ⟨?_, (near_trans y ((G.map_le ..).trans three)).trans_eq (by ring)⟩
  have upper := low.back le_rfl sub ((G.mono_left (low.im_top _).le).trans (near_trans (low.into' low.thick) (near_trans (X.C.corner_le (fun _ _ => A.holds (X.C.const ..).1 _) st le_rfl) y)))
  have lower := (X.C.le_corner' (fun _ _ => (A.holds (X.C.const ..).1 t).im (s.scalar.commute _).symm) fun _ _ => z.holds (X.C.const ..).1 (t + a)).trans <|
    near_trans ((G.mono (A.im_mul ..).ge (A.im_mul ..).le).trans (s.images h le low p l).2) (near_trans (G.map_le _ _ (X.rels A X.π (t + a) ⊔ X.rows A X.π X.T Z (t + a)))
      ((G.mono_left (Submodule.map_sup ..).le).trans (near_sup ((G.anti_right bot_le).trans high.rels) (high.rows_into z))))
  rw [G.map_left, ← G.self_inf, show A.im (X.π t (t + a) θ) (A.Γ X.ω) = A.im (X.π t (t + a) θ) (X.top A X.π t) by rw [← A.im_mul, X.mul s.mem.1 X.𝓡.one_mem, mul_one],
    G.map_left (A.act (X.π t (t + a) θ)), ← G.self_inf (X.top ..)] at lower
  replace three := near_sup three (G.eq_zero (le_inf low.sub ((s.rels h t).trans (Submodule.comap_mono le_sup_left)))).le
  have inside := inf_le_left (a := X.top A X.π t) (b := (X.rels A X.π (t + a) ⊔ X.rows A X.π X.T Z (t + a)).comap (A.act (X.π t (t + a) θ)))
  generalize X.top A X.π t ⊓ _ = W at *
  obtain rfl | fin := eq_or_ne δ ∞; simp
  have sum := G.sup_left W (X.top A X.π t) (U ⊔ X.rels A X.π t)
  rw [sup_eq_right.2 inside] at sum
  refine (near_trans (a := 21 * δ) ((G.map_le _ _ (U ⊔ X.rels A X.π t)).trans ?_) ((G.mono_left (Submodule.map_sup ..).le).trans (near_sup x ((G.anti_right bot_le).trans low.rels)))).trans_eq (by ring)
  rw [← ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨low.finite, fin⟩) ((G.anti_right (le_sup_of_le_right (a := W) (le_sup_right (a := U)))).trans low.upper)), ← sum]
  grw [upper, lower, G.triangle (X.top ..) (W ⊔ (U ⊔ X.rels A X.π t)) W, near_sup (G.eq_zero le_rfl).le three]; exact le_of_eq (by ring)

end Swaps
end FormsAsCovers.Summit.Robustness.Slow
