import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.LosTheoremKernels

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Middle
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Submodule Bridge Set
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (emb Consts Serves late ev od)
open QuaternionForms (Rk)
open scoped ENNReal NNReal Grand.Volume

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n}
  [Consts (Legs c) X.self.Fn] {N : ℕ} {distant : Bool} {E : Scene c X N distant} {T : ℚ} {m : ℝ≥0} (D : Input E T m) {ϑ : ℕ → P → ℝ}

variable (E ϑ) in
structure Scene.HasUnits : Prop where
  mem (i : ℕ) (a : ℚ) : E.f (c.M.x (a • c.γ i)) ∈ X.self.secs ((a : ℝ) • ϑ i)
  le : ∀ᶠ q : E.I × ℕ in E.T.𝒰, ϑ (E.clock.term q.1) ≤ E.Q (E.clock.idx q.1)

namespace Input

variable (ϑ) in
abbrev turned (a t : ℚ) (b : E.β) (q : E.I × ℕ) := D.Γ b ((a : ℝ) • ϑ (E.clock.term q.1) + (t : ℝ) • E.Q (E.clock.idx q.1)) q

theorem is_lim (b t) {U} (l : ∀ q, U q ≤ D.row t b q) : ((D.lattices b).shadow t).IsUltralimitOf U ((D.lattices b).action.sub U) :=
  (D.lattices b).is_sub (bot_unique (ultralimit_le (.of_forall fun q => ((E.T.ℓ q).eq_zero (l q)).le)))

variable (h : E.HasUnits ϑ) {a t s : ℚ}
include h

theorem exists_turned (pos : 0 ≤ a) (e : t + a = s) (b) :
    ∃ U, ((D.lattices b).shadow s).IsUltralimitOf U ((D.ambient b).im (c.Θ a) ((D.ambient b).Γ t)) ∧ ∀ᶠ q in E.T.𝒰, U q = D.turned ϑ a t b q := by
  let z : Bridge.Terms E.f := ⟨(fun i => E.f (c.M.x (a • c.γ i)), c.Θ a), (UltraPower.map_mk ..).symm.trans (congrArg (UltraPower.map late E.f)
    (congrArg (UltraPower.mk late) (funext fun i => congrArg (fun y : Unit → ℚ => c.M.x (y () • c.γ i)) (Blur.True.approx_rat (fun _ => a) i).symm)))⟩
  have is := (D.is_lim b t fun _ => le_rfl).map (S' := (D.lattices b).shadow s) (g := fun q => onValues E.S E.R D.V q (Bridge.Terms.seq E.f z (E.clock.term q.1)))
    (φ := (D.ambient b).act (Bridge.Terms.lim E.f z)) ⟨bot_unique (ultralimit_le (h.le.mono fun q l => ((E.T.ℓ q).eq_zero (Submodule.map_le_iff_le_comap.2 fun ξ i => by
      have := (D.lattices b).maps (D := (a : ℝ) • E.Q (E.clock.idx q.1))
        (Exists.imp (fun _ => .imp_left (X.self.sec_le (smul_le_smul_of_nonneg_left l (Rat.cast_nonneg.2 pos)) ·)) (h.mem _ a)) ξ i
      rwa [← add_smul, ← Rat.cast_add, add_comm, e] at this)).le)),
      fun ξ _ => congr($((D.lattices b).ambient_act E.free.holds z) _).trans ((D.lattices b).action.hom_far _ ξ)⟩
  refine ⟨_, is, .of_forall fun q => (Submodule.map_le_iff_le_comap.2 ((D.lattices b).maps (h.mem _ a))).antisymm fun ξ i =>
    ⟨_, by simpa using (D.lattices b).maps (h.mem (E.clock.term q.1) (-a)) ξ i, ?_⟩⟩
  change (onValues E.S E.R D.V q (E.f _) * onValues E.S E.R D.V q (E.f _)) ξ = ξ
  rw [← map_mul, ← map_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, map_one, map_one]; rfl

theorem len_turned (pos : 0 ≤ a) (j b) :
    E.T.G ((D.ambient b).im (c.Θ a) ((D.ambient b).Γ t)) (D.lim (D.Z j (t + a)) b) = E.T.len (D.turned ϑ a t b) (D.Z j (t + a) b) :=
  let ⟨_, is, e⟩ := D.exists_turned h pos rfl b
  (is.len (D.is_lim b _ (D.le _ b · |>.1 j))).trans ((ultralimit_mono (e.mono fun _ e => by rw [e])).antisymm (ultralimit_mono (e.mono fun _ e => by rw [e])))

theorem isInner_of_true {j w τ} {x y k : ℝ} (a0 : 0 ≤ a) (s0 : 0 ≤ s) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (k0 : 0 ≤ k) (short : N * x ≤ 1 / 2) (small : N * y ≤ (w : ℚ) / 2)
    (key : ∀ t ∈ Icc w τ, ∀ t' ∈ Icc w τ, ∀ b : E.window, ∀ᶠ q in E.T.𝒰, letI ℓ t := E.T.ℓ q (D.turned ϑ a t b q) (D.Z j (t + a) b q)
      ℓ t ≤ .ofReal x ∧ ℓ t ≤ ℓ t' + .ofReal (k * |(t - t' : ℝ)| + y) ∧
        E.T.ℓ q (D.turned ϑ a t b q) (D.Z j (t + a) b q ⊔ D.turned ϑ (s + a) (t - s) b q) ≤ .ofReal y) : D.IsInner j (N * k) w τ s a := fun t m => by
  have const (x) : ∑ _ : E.window, ENNReal.ofReal x ≤ .ofReal (N * x) := by
    grw [Finset.sum_const, ENNReal.ofReal_mul N.cast_nonneg, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe, E.card]; simp
  have sum {f : E.window → ℝ≥0∞} {x} (l : ∀ b, f b ≤ .ofReal x) : ∑ b, f b ≤ .ofReal (N * x) := (Finset.sum_le_sum fun b _ => l b).trans (const x)
  have bound {t} (m : t ∈ Icc w τ) := sum (f := fun b => E.T.len (D.turned ϑ a t b) (D.Z j (t + a) b)) fun b => ultralimit_le ((key t m t m b).mono fun _ => And.left)
  simp only [D.len_turned h a0]
  refine ⟨(ENNReal.toReal_le_of_le_ofReal (by positivity) (bound m)).trans short, fun t' m' => ?_, (sum fun b => ?_).trans (ENNReal.ofReal_le_ofReal small)⟩
  · have := ENNReal.toReal_le_add (((Finset.sum_le_sum fun (b : E.window) _ => (ultralimit_mono ((key t m t' m' b).mono fun _ k => k.2.1)).trans
      (ultralimit_add₂.trans_le (add_le_add le_rfl (ultralimit_le (.of_forall fun _ => le_rfl))))).trans Finset.sum_add_distrib.le).trans (add_le_add le_rfl (const _)))
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bound m')) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    exact this.trans ((add_le_add le_rfl (by linarith only [small])).trans (add_assoc ..).ge)
  obtain ⟨⟨_, u, e⟩, _, v, f⟩ := And.intro (D.exists_turned h (t := t) a0 rfl b) (D.exists_turned h (t := t - s) (s := t + a) (add_nonneg s0 a0) (by ring) b)
  exact (u.len ((D.is_lim b _ (D.le _ b · |>.1 j)).sup v)).trans_le (ultralimit_le ((e.and (f.and (key t m t m b))).mono fun _ k => by rw [k.1]; simp only [k.2.1]; exact k.2.2.2.2))

end Input
end FormsAsCovers.Summit.Robustness.Middle
