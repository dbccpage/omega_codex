import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.Defs

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Inner
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology QuaternionForms Hodge Set
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open scoped ENNReal

section
variable {K V : Type} [GaussianFoundations.Laurent.OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {U U' W W' : Submodule Kᵐᵒᵖ V} {a b c : ℝ}

structure Lies (a : ℝ) (U W : Submodule Kᵐᵒᵖ V) : Prop where
  nonneg : 0 ≤ a
  le : Rk U W ≤ .ofReal a

def dim (U W : Submodule Kᵐᵒᵖ V) : ℝ := (Rk U W).toReal

@[simp] theorem dim_nonneg : 0 ≤ dim U W := ENNReal.toReal_nonneg

theorem ofReal_dim (f : Rk U ⊥ ≠ ∞) (W) : .ofReal (dim U W) = Rk U W := ENNReal.ofReal_toReal (ne_top_of_le_ne_top f (Rk.anti_right bot_le))

theorem lies_dim (f : Rk U ⊥ ≠ ∞) (W) : Lies (dim U W) U W := ⟨dim_nonneg, (ofReal_dim f W).ge⟩

theorem fin_of_le (f : Rk U ⊥ ≠ ∞) (l : U' ≤ U) : Rk U' ⊥ ≠ ∞ := ne_top_of_le_ne_top f (Rk.mono_left l)

namespace Lies

theorem of_le (l : U ≤ W) : Lies 0 U W := ⟨le_rfl, (Rk.eq_zero l).trans_le zero_le⟩

theorem refl : Lies 0 U U := of_le le_rfl

theorem mono (h : Lies a U W) (l : a ≤ b := by linarith) : Lies b U W := ⟨h.1.trans l, h.2.trans (ENNReal.ofReal_le_ofReal l)⟩

theorem add {S T : Submodule Kᵐᵒᵖ V} (h : Lies a U W) (k : Lies b U' W') (l : Rk S T ≤ Rk U W + Rk U' W') : Lies (a + b) S T :=
  ⟨add_nonneg h.1 k.1, by grw [l, h.2, k.2, ENNReal.ofReal_add h.1 k.1]⟩

theorem trans (h : Lies a U U') (k : Lies b U' W) : Lies (a + b) U W := h.add k (Rk.triangle ..)

theorem sup (h : Lies a U W) (k : Lies b U' W') : Lies (a + b) (U ⊔ U') (W ⊔ W') := h.add k (Rk.sup_sup ..)

theorem inf (h : Lies a U W) (k : Lies b U' W') : Lies (a + b) (U ⊓ U') (W ⊓ W') := h.add k (Rk.inf_inf ..)

theorem map (h : Lies a U W) (f : V →ₗ[Kᵐᵒᵖ] V) : Lies a (U.map f) (W.map f) := ⟨h.1, (Rk.map_le ..).trans h.2⟩

theorem dim_le (h : Lies a U W) : dim U W ≤ a := ENNReal.toReal_le_of_le_ofReal h.1 h.2

theorem between (h : Lies a U U') (f : Rk U' ⊥ ≠ ∞) (k : Lies b W' W) : dim U W ≤ a + dim U' W' + b := ((h.trans (lies_dim f W')).trans k).dim_le

end Lies

theorem lies_sup (h : Lies a W U ∧ Lies a U W') (k : Lies b W U' ∧ Lies b U' W') : Lies (a + b) W (U ⊔ U') ∧ Lies (a + b) (U ⊔ U') W' := by
  simpa using And.intro (h.1.sup k.1) (h.2.sup k.2)

theorem lies_inf (h : Lies a W U ∧ Lies a U W') (k : Lies b W U' ∧ Lies b U' W') : Lies (a + b) W (U ⊓ U') ∧ Lies (a + b) (U ⊓ U') W' := by
  simpa using And.intro (h.1.inf k.1) (h.2.inf k.2)

theorem lies_double (h : Lies a W U ∧ Lies a U W') : Lies (a + a) W U ∧ Lies (a + a) U W' := by simpa using lies_sup h h

theorem dim_inf (f : Rk U ⊥ ≠ ∞) (W W') : dim U (W ⊓ W') = dim U W + dim (U ⊓ W) W' := by
  rw [dim, Rk.inf_right, ← ofReal_dim f, ← ofReal_dim (fin_of_le f inf_le_left)]; simp [ENNReal.toReal_add]

theorem dim_sup (f : Rk U ⊥ ≠ ∞) (f' : Rk U' ⊥ ≠ ∞) (W) : dim (U ⊔ U') W = dim U W + dim U' (U ⊔ W) := by
  rw [dim, Rk.sup_left, ← ofReal_dim f, ← ofReal_dim f']; simp [ENNReal.toReal_add]

end

variable {P ι : Type} [Divisors P] {d K : ℕ} {X : Summit.Model P d} {η w w' k k' x y : ℝ} {E : P → ℝ}

theorem keeps_of_spanned {Y : X.Over} {H} {F V : Type} [Ring F] [AddCommGroup V] [Module Fᵐᵒᵖ V] {φ : Y.all.Alg H →+* Module.End Fᵐᵒᵖ V} {ρ} {A : Sub (Y.all.deg H) φ}
    {g : ι → P → ℝ} {U : ι → Submodule Fᵐᵒᵖ V} (c : ∀ j, IsConvex (g j))
    (e : ∀ D : Deg H, IsConvex D.1 → A.row D = ⨆ j, ⨆ s ∈ Y.all.sec (D.1 + g j), (U j).map ((ρ : Y.Ring →+* Module.End Fᵐᵒᵖ V) s)) : Keeps ρ A := fun D D' s a b k => by
  rw [e D a, e D' b]
  refine iSup_le fun j => iSup₂_le fun t m => Submodule.map_le_iff_le_comap.1 (le_iSup_of_le j (le_iSup₂_of_le (s * t) ?_ (by rw [map_mul, ← Submodule.map_comp]; rfl)))
  exact one_mul (s * t) ▸ (k.mul (.of_mem (a.add (c j)) m)).mem (b.add (c j)) (fun _ => by dsimp; linarith) (Y.all.one le_rfl)

namespace Cover
variable (C : Cover X) {B D D' g : Deg C.H} {A : Sub (C.Y.all.deg C.H) C.φ} {s : C.Y.Ring}

theorem q_nef : C.q ∈ C.A.nef := by simpa using add_mem C.e_le C.e_nef

theorem row_mono (A : Sub (C.Y.all.deg C.H) C.φ) (l : D.1 ≤ D'.1) : A.row D ≤ A.row D' := fun v m => by
  simpa [C.eq, Tests.Filtration.value_of (g := D' - D) (C.Y.all.one (sub_nonneg.2 l))] using A.stable (Tests.Filtration.of_mem (D' - D) 1) m

theorem mem_interval_p : C.InNefDegreeRange 1 1 C.p := ⟨by simpa using C.q_le, by simp⟩

theorem mem_interval_q : C.InNefDegreeRange 1 1 C.q := ⟨by simp, by simpa using C.q_le⟩

theorem mem_interval_e : C.InNefDegreeRange 0 1 C.e := ⟨by simpa using C.e_nef, by simpa using add_mem C.q_le C.e_le⟩

theorem mem_interval_neg_e : C.InNefDegreeRange (-1) 0 (-C.e) := ⟨by convert C.e_le using 1; module, by simpa using C.e_nef⟩

variable {C}

namespace InNefDegreeRange

theorem mono (h : C.InNefDegreeRange w k D) (a : w' ≤ w := by linarith) (b : k ≤ k' := by linarith) : C.InNefDegreeRange w' k' D :=
  ⟨by convert add_mem h.1 (C.A.nef.smul_mem (sub_nonneg.2 a) C.q_nef) using 1; module, by convert add_mem h.2 (C.A.nef.smul_mem (sub_nonneg.2 b) C.ample.nef) using 1; module⟩

theorem add (h : C.InNefDegreeRange w k D) (l : C.InNefDegreeRange w' k' D') : C.InNefDegreeRange (w + w') (k + k') (D + D') :=
  ⟨by convert add_mem h.1 l.1 using 1; module, by convert add_mem h.2 l.2 using 1; module⟩

theorem smul (h : C.InNefDegreeRange w k D) (p : 0 ≤ x) : C.InNefDegreeRange (x * w) (x * k) (x • D) :=
  ⟨by convert C.A.nef.smul_mem p h.1 using 1; module, by convert C.A.nef.smul_mem p h.2 using 1; module⟩

theorem congr (h : C.InNefDegreeRange w k D) (e : D = D' := by module) : C.InNefDegreeRange w k D' := e ▸ h

theorem shift (h : C.InNefDegreeRange w k D) (p : 0 ≤ x) : C.InNefDegreeRange w (k + x) (D + x • C.e) := (h.add (C.mem_interval_e.smul p)).mono

theorem nef (h : C.InNefDegreeRange w k D) (p : 0 ≤ w := by linarith) : D ∈ C.A.nef := by simpa using (h.mono p le_rfl).1

theorem dom (h : C.InNefDegreeRange w k D) (p : 0 ≤ w := by linarith) : Dom C.A (k • C.p) D := .of_nef (h.nef p) h.2

theorem sub (h : C.InNefDegreeRange w k D) (p : 0 ≤ x) : C.InNefDegreeRange (w - x) k (D - x • C.q) :=
  ⟨by convert h.1 using 1; module, by convert add_mem h.2 (C.A.nef.smul_mem p C.q_nef) using 1; module⟩

end InNefDegreeRange

theorem image_zero : C.image D 0 = dim (C.Γ.row D) (C.Rel.row D) := by simp [image, dim]

theorem Fits.mono (h : C.Fits K η) (l : η ≤ x) : C.Fits K x :=
  ⟨fun _ m => by grw [h.le m, l], fun _ _ _ m n p q e => by grw [h.step m n p q e, l], fun _ _ _ a m n e => (h.later a m n e).imp (·.trans (by gcongr)) fun k _ p q e => (k p q e).trans (by gcongr),
    fun _ m => (h.flaw m).trans l⟩

variable (C) in
structure IsSteady (K : ℕ) (η θ : ℝ) (E : P → ℝ) (A : Sub (C.Y.all.deg C.H) C.φ) : Prop where
  pos : 0 < θ
  nonneg : 0 ≤ E
  eff : X.Effective (θ • C.q.1 - E)
  keeps : Keeps C.ρ A
  finite (D : Deg C.H) : Rk (A.row D) ⊥ ≠ ∞
  step ⦃D : Deg C.H⦄ : C.InNefDegreeRange 0 (K + 3) D → Lies η (A.row (D + θ • C.q)) (A.row D)

namespace IsSteady
variable {θ : ℝ} (h : C.IsSteady K η θ E A)
include h

theorem maps {F} (b : C.Y.IsBroad (θ • C.q.1 - F) s) (c : D ∈ C.A.nef) (c' : D' ∈ C.A.nef) (l : D.1 ≤ D'.1 + F) : (A.row D).map (C.ρ s) ≤ A.row (D' + θ • C.q) :=
  Submodule.map_le_iff_le_comap.2 (h.keeps c (add_mem c' (C.A.nef.smul_mem h.pos.le C.q_nef)) (b.mono fun p => by have := l p; simp at this ⊢; linarith))

theorem broad (b : C.Y.IsBroad (θ • C.q.1 - E) s) : C.Y.IsBroad (θ • C.q.1 - 0) s := b.mono (sub_le_sub_left h.nonneg _)

theorem onto (u : IsUnit s) (b : C.Y.IsBroad (θ • C.q.1 - 0) s) (m : C.InNefDegreeRange 0 (K + 3) D) : Lies η (A.row (D + θ • C.q)) ((A.row D).map (C.ρ s)) := by
  have x := Rk.add_of_le (h.maps b m.nef m.nef (add_zero _).ge) bot_le
  have y := Rk.map_eq (Module.End.isUnit_iff _ |>.1 (u.map C.ρ)).1 (A.row D) ⊥
  rw [Submodule.map_bot] at y
  rw [y, ← Rk.add_of_le (C.row_mono A (D := D) (D' := D + θ • C.q) (le_add_of_nonneg_right (smul_nonneg h.pos.le C.nonneg))) bot_le, ENNReal.add_left_inj (h.finite D)] at x
  exact ⟨(h.step m).1, x ▸ (h.step m).2⟩

theorem upper (m : C.InNefDegreeRange 0 (K + 3) B) (c : D ∈ C.A.nef) (l : D.1 ≤ B.1 + E) : Lies η (A.row D) (A.row B) := by
  obtain ⟨s, u, b⟩ := h.eff C.Y
  refine ⟨(h.step m).1, ?_⟩
  grw [← Rk.map_eq (Module.End.isUnit_iff _ |>.1 (u.map C.ρ)).1, h.maps b c m.nef l, (h.onto u (h.broad b) m).2]

theorem lower (m : C.InNefDegreeRange θ (K + 3) B) (c : D ∈ C.A.nef) (l : B.1 ≤ D.1 + E) : Lies η (A.row B) (A.row D) := by
  obtain ⟨s, u, b⟩ := h.eff C.Y
  have n : C.InNefDegreeRange 0 (K + 3) _ := (m.sub h.pos.le).mono
  simpa using (h.onto u (h.broad b) n).trans (.of_le (Submodule.map_le_iff_le_comap.2 (h.keeps n.nef c (b.mono fun p => by have := l p; simp at this ⊢; linarith))))

theorem moves (u : IsUnit s) (b : C.Y.IsBroad (θ • C.q.1 - 0) s) (m : C.InNefDegreeRange θ (K + 3) B) :
    Lies η (A.row B) ((A.row B).map (C.ρ s)) ∧ Lies η ((A.row B).map (C.ρ s)) (A.row B) := by
  have := h.pos
  refine ⟨?_, ((Lies.of_le (h.maps b m.nef m.nef (add_zero _).ge)).trans (h.step m.mono)).mono⟩
  simpa using (h.onto u b (m.sub h.pos.le).mono).trans (.of_le (Submodule.map_mono (C.row_mono A (D' := B) (sub_le_self _ (smul_nonneg h.pos.le C.nonneg)))))

end IsSteady

variable (C) in
structure IsSteadyLevel (K : ℕ) (η θ : ℝ) (E : P → ℝ) : Prop extends C.Fits K η where
  pos : 0 < η
  edge : -C.e.1 ≤ E
  top : C.IsSteady K η θ E C.Γ
  bot : C.IsSteady K η θ E C.Rel

end Cover

variable {𝒰 : Ultrafilter ι} {C : ι → Cover X} {u v : ι → P → ℝ}

namespace Slight

theorem mono (h : Slight 𝒰 C u) (l : ∀ᶠ i in 𝒰, v i ≤ (u i)⁺) : Slight 𝒰 C v := fun θ p =>
  ((h θ p).and l).mono fun _ ⟨e, l⟩ => e.mono (sub_le_sub_left (sup_le l (posPart_nonneg _)) _)

theorem of_nonpos (l : ∀ᶠ i in 𝒰, u i ≤ 0) : Slight 𝒰 C u := fun _ p => l.mono fun i l => .of_nonneg (by simpa [posPart_eq_zero.2 l] using smul_nonneg p.le (C i).nonneg)

theorem both (h : Slight 𝒰 C u) (k : Slight 𝒰 C v) {w : ι → P → ℝ} (l : ∀ i, w i ≤ (u i)⁺ + (v i)⁺) : Slight 𝒰 C w := fun θ p =>
  ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun i ⟨a, b⟩ => (a.add b).mono <|
    le_of_eq_of_le (by module) (sub_le_sub_left (sup_le (l i) (add_nonneg (posPart_nonneg _) (posPart_nonneg _))) _)

theorem add (h : Slight 𝒰 C u) (k : Slight 𝒰 C v) : Slight 𝒰 C (u + v) := h.both k fun _ => add_le_add (le_posPart _) (le_posPart _)

theorem sup (h : Slight 𝒰 C u) (k : Slight 𝒰 C v) : Slight 𝒰 C (u ⊔ v) :=
  h.both k fun _ => sup_le (le_add_of_le_of_nonneg (le_posPart _) (posPart_nonneg _)) (le_add_of_nonneg_of_le (posPart_nonneg _) (le_posPart _))

theorem smul (h : Slight 𝒰 C u) (p : 0 ≤ x) : Slight 𝒰 C (x • u) := by
  have (n : ℕ) : Slight 𝒰 C (n • u⁺) := n.rec (of_nonpos (by simp)) fun n k => succ_nsmul u⁺ n ▸ k.add (h.mono (.of_forall fun _ => le_rfl))
  exact (this ⌈x⌉₊).mono (.of_forall fun i => le_trans (fun y => by simpa using mul_le_mul_of_nonneg (Nat.le_ceil x) (le_posPart (u i y)) p (posPart_nonneg _)) (le_posPart _))

end Slight

theorem IsCover.late (h : IsCover 𝒰 C K η) : ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in 𝒰, ∀ E, 0 ≤ E → -(C i).e.1 ≤ E → X.Effective (θ • (C i).q.1 - E) → (C i).IsSteadyLevel K (4 * η) θ E := by
  have η0 := h.pos
  filter_upwards [h.steady, Ioo_mem_nhdsGT one_pos, (((continuous_const_mul (growth d K)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).eventually_lt_const η0]
    with θ steady ⟨pos, one⟩ small
  filter_upwards [h.fits, steady] with i fits steady E E0 edge eff
  refine ⟨fits.mono (by linarith), by positivity, edge, ⟨pos, E0, eff, (C i).keeps, (C i).finite, fun D m => Lies.mono ⟨η0.le, steady D m⟩⟩,
    pos, E0, eff, (C i).keeps', (C i).finite.mono (C i).le, fun D m => (lies_dim ((C i).finite.mono (C i).le _) _).mono ?_⟩
  have q := (C i).mem_interval_q.smul pos.le
  have l := (C i).row_mono (C i).Rel (D := D) (D' := D + θ • (C i).q) (le_add_of_nonneg_right (smul_nonneg pos.le (C i).nonneg))
  have e := dim_sup ((C i).finite.mono (C i).le (D + θ • (C i).q)) ((C i).finite (D + θ • (C i).q)) ((C i).Rel.row D)
  rw [sup_of_le_right ((C i).le _), sup_of_le_left l, ← Cover.image_zero] at e
  linarith [Cover.image_zero (D := D), Lies.between ⟨η0.le, steady D m⟩ ((C i).finite D) (.refl (U := (C i).Rel.row D)),
    abs_le.1 (fits.step m.mono (m.add q).mono pos one.le (q.dom (by positivity)).congr)]

theorem IsCover.exists_eventually_bounding_degree (h : IsCover 𝒰 C K η) (s : Slight 𝒰 C u) (p : 0 < w) : ∃ θ ∈ Ioo 0 w, ∀ᶠ i in 𝒰, ∃ E, u i ≤ E ∧ (C i).IsSteadyLevel K (4 * η) θ E :=
  (Eventually.and (Ioo_mem_nhdsGT p) h.late).exists.imp fun θ ⟨m, k⟩ => ⟨m, (k.and (s.sup h.edge θ m.1)).mono fun _ ⟨k, e⟩ =>
    ⟨_, le_sup_left.trans (le_posPart _), k _ (posPart_nonneg _) (le_sup_right.trans (le_posPart _)) e⟩⟩

end FormsAsCovers.Summit.Robustness.Inner
