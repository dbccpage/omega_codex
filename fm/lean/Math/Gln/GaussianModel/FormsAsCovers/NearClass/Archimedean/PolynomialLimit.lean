import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.Main
import Gln.GaussianModel.FormsAsCovers.NearClass.NormBound.FinitePlaces

namespace FormsAsCovers.Near.Arch

open Tests Space Sheaves Filter Topology Finset Infinity Infinity.Norm Setup
open MvPolynomial (X rename)

noncomputable section

variable {P Λ : Type} [PseudoMetricSpace Λ] {Y : Space P} {k : ℕ} {z W D e m ξ η : P → ℝ} {α β : Fin k → P → ℝ} {g : P → Λ} {Θ : Poly P}

def nearTest (T : Sheaves P) (ζ : ℕ → Poly P) (χ : T.Ob → ℝ) (M : T.Ob) : ℝ := limUnder (hyperfilter ℕ) fun j => T.op (ζ j) χ M

variable {κ : Type} {F : Setup Y} {τ G : P → ℝ} {u : κ → P → ℝ} {K B : ℝ} {ζ : ℕ → Poly P}

theorem IsNear.isTest_nearTest {π} (h : IsNear F τ W D u π K B ζ) : ∀ᶠ T in F.theories, ∀ s, IsLong F τ W D u K T s → ∀ χ, T.IsTest (fun _ => True) 1 χ →
    (∀ M, Tendsto (fun j => T.op (ζ j) χ M) (hyperfilter ℕ) (𝓝 (nearTest T ζ χ M))) ∧ T.IsTest (fun _ => True) (B * s) (nearTest T ζ χ) := by
  filter_upwards [h.isTest] with T x s long χ test
  replace x := ((x s long).mono fun _ x => x χ test).filter_mono Nat.hyperfilter_le_atTop
  have lim M : Tendsto (fun j => T.op (ζ j) χ M) (hyperfilter ℕ) (𝓝 (nearTest T ζ χ M)) := tendsto_nhds_limUnder <|
    (isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map fun j => T.op (ζ j) χ M) (x.mono fun _ x => abs_le.1 (x.le (M := M) trivial))).imp fun _ => And.right
  exact ⟨lim, fun A M C e a b c => tendsto_nhds_unique (lim M) (((lim A).add (lim C)).congr' (x.mono fun _ x => (x.additive e a b c).symm)),
    x.exists.choose_spec.nonneg, fun m => le_of_tendsto (lim _).abs (x.mono fun _ x => x.le m)⟩

variable {V : Type} [AddCommGroup V] [Module ℝ V]

structure IsHilbert (σ : (P → ℝ) → Module.End ℝ V) (S : Submodule ℝ (P → ℝ)) (C : ℕ) (T : Sheaves P) (hil : T.Ob → V) : Prop where
  div : T.Div = S
  const : T.C = C
  twist {v : P → ℝ} (M : T.Ob) : v ∈ S → hil (T.twist v M) = σ v (hil M)

theorem exists_operator (σ : (P → ℝ) → Module.End ℝ V) (S C) (ζ : Poly P) : ∃ L : Module.End ℝ V, ∀ T hil, IsHilbert σ S C T hil →
    ∀ ν : V →ₗ[ℝ] ℝ, T.op ζ (ν ∘ hil) = (ν ∘ₗ L) ∘ hil := by
  classical
  induction ζ using MvPolynomial.induction_on with
  | C c => exact ⟨c • 1, fun T hil _ ν => by ext; simp⟩
  | add _ _ x y =>
    obtain ⟨⟨L, x⟩, L', y⟩ := And.intro x y
    exact ⟨L + L', fun T hil h ν => by rw [map_add, LinearMap.add_apply, x T hil h, y T hil h]; ext; simp⟩
  | mul_X ζ u x =>
    obtain ⟨L, x⟩ := x
    let q : Polynomial ℝ := (1 - .X) * (exists_logPoly (2 * C)).choose.comp (1 - .X)
    refine ⟨Polynomial.aeval (if -u ∈ S then σ (-u) else 1) q * L, fun T hil h ν => ?_⟩
    have one (ν : V →ₗ[ℝ] ℝ) : T.act (T.shift (-u)) (ν ∘ hil) = (ν ∘ₗ if -u ∈ S then σ (-u) else 1) ∘ hil := by
      split_ifs with d
      · exact funext fun M => (act_shift (h.div ▸ d)).trans (congrArg ν (h.twist M d))
      · rw [Sheaves.shift, dite_eq_right (h.div ▸ d), map_one]; rfl
    have all (q : Polynomial ℝ) : ∀ ν : V →ₗ[ℝ] ℝ,
        T.act (Polynomial.aeval (T.shift (-u)) q) (ν ∘ hil) = (ν ∘ₗ Polynomial.aeval (if -u ∈ S then σ (-u) else 1) q) ∘ hil := by
      induction q using Polynomial.induction_on with intro ν
      | C c => rw [Polynomial.aeval_C, AlgHom.commutes]; ext; simp
      | add _ _ x y => rw [map_add, map_add, LinearMap.add_apply, x, y]; ext; simp
      | monomial n c x =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul T.act, Module.End.mul_apply, Polynomial.aeval_X, one, x, mul_comm _ Polynomial.X, map_mul _ Polynomial.X, Polynomial.aeval_X]; rfl
    rw [op_mul, op_X, show T.log u = Polynomial.aeval (T.shift (-u)) q by simp [Sheaves.log, todd, q, Polynomial.aeval_comp, h.const], all, x T hil h]; rfl

theorem exists_functional (σ : (P → ℝ) → Module.End ℝ V) (S C) (ζ : ℕ → Poly P) (χ : V →ₗ[ℝ] ℝ) : ∃ ν : V →ₗ[ℝ] ℝ, ∀ T hil, IsHilbert σ S C T hil →
    ∀ M x, Tendsto (fun j => T.op (ζ j) (χ ∘ hil) M) (hyperfilter ℕ) (𝓝 x) → ν (hil M) = x := by
  choose L h using fun j => exists_operator σ S C (ζ j)
  let Γ : Submodule ℝ (V × ℝ) := ⟨⟨⟨{x | Tendsto (fun j => χ (L j x.1)) (hyperfilter ℕ) (𝓝 x.2)}, fun a b => by simpa using a.add b⟩, by simp⟩,
    fun c _ a => by simpa using a.const_mul c⟩
  have graph : ∀ x ∈ Γ, x.1 = 0 → x.2 = 0 := fun x a z => tendsto_nhds_unique a (by simp [z])
  obtain ⟨ν, e⟩ := Γ.toLinearPMap.toFun.exists_extend
  refine ⟨ν, fun T hil t M x lim => ?_⟩
  have mem : (hil M, x) ∈ Γ.toLinearPMap.graph := (Γ.toLinearPMap_graph_eq graph).ge (lim.congr fun j => congrFun (h j T hil t χ) M)
  obtain ⟨y, a, b⟩ := (LinearPMap.mem_graph_iff _).1 mem
  exact (congrArg ν a.symm).trans (congr($e y).trans b)

theorem hasSum_act {T : Sheaves P} {Q} (q : T.IsThick Q) {t : ℕ → T.Ob → ℝ} {s} (h : ∀ M, Q M → HasSum (t · M) (s M)) (x) {M} (m : Q M) :
    HasSum (fun i => T.act x (t i) M) (T.act x s M) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => simpa using a.add b
  | single u c => simpa using (h _ (q.twist u m)).mul_left c

theorem IsNear.nearTest_eq {π} (h : IsNear F τ W D u π K B ζ) (d : G ∈ Y.Div) (off : ∀ p, 0 < G p → F.z p = 0) : ∀ᶠ T in Y.rich, ∀ c χ (t : ℕ → T.Ob → ℝ) s,
    T.IsTest (T.LiesOn G) c χ → (∀ M, T.LiesOn G M → HasSum (fun i => π.c i * t i M) (s M) ∧ ∀ i, T.op (π.cycle D i) χ M = T.op (X D) (t i) M) →
    ∀ M, T.LiesOn G M → nearTest T ζ χ M = T.op (X D) s M := by
  choose N late L mem using h.near
  filter_upwards [eventually_countable_forall.2 fun j => eventually_null (Ideal.mem_iInf.1 (mem j) ⟨G, fun p q w => by simp [off p q, w.le]⟩) d]
    with T null c χ t s test x M on
  refine ((((hasSum_act (thick_liesOn G) (t := fun i => π.c i • t i) (fun M m => (x M m).1) (T.log D) on).tendsto_sum_nat.comp
    (tendsto_atTop_mono late tendsto_id)).mono_left Nat.hyperfilter_le_atTop).congr fun j => ?_).limUnder_eq.trans (by rw [op_X])
  have := null j test on
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero] at this
  simp [this, Patches.upto, (x M on).2, op_X]

theorem Translates.cycle_eq (π : Translates Y z W D e m g) (thom : IsThom Y k z ξ η Θ) {i} {Λ' : Type} [PseudoMetricSpace Λ'] {ρ : Patch Y k Λ'} {w μ c}
    (h : Hyperplanes ρ (ξ ∘ π.φ i) (η ∘ π.φ i)) (adm : ρ.Admits w G c) (dD : D ∈ Y.Div) (dμ : μ ∈ Y.Div) (b : Below μ ρ.e)
    (l : ∀ p, 0 < ρ.e p → w (ρ.label p) ≠ 0 → |D p - μ p| ≤ c * ρ.main p)
    (same : ∀ p, 0 < G p → z p = 0 ∧ weigh g (π.w i) (D ⊓ e) (π.φ i p) = weigh ρ.label w μ p) :
    ∀ᶠ T in Y.rich, ∀ a χ t, T.IsTest (T.LiesOn G) a χ → ρ.IsFar T w G χ t → ∀ M, T.LiesOn G M → T.op ((π.patches Θ).cycle D i) χ M = T.op (X D) t M := by
  obtain ⟨γ, mem, -, rfl⟩ := thom
  have green : γ ∈ (Y.null G).comap (rename fun v : Y.Div => v.1 ∘ π.φ i) := Ideal.span_le.2 (by
    rintro _ ⟨v, ⟨c, l⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, MvPolynomial.rename_X]
    refine cls_eq_zero.1 ((Space.cls_congr (v := 0) (fun p q => ?_) ((π.symmetry i).div v.2)).trans Space.cls_zero)
    simpa [show z (π.φ i p) = 0 from (congrFun (π.symmetry i).fibre p).trans (same p q).1] using l (π.φ i p)) mem
  have null : X (weigh g (π.w i) (D ⊓ e) ∘ π.φ i) * rename (· ∘ π.φ i) (theta k ξ η + γ.rename Subtype.val) -
      X (weigh ρ.label w μ) * theta k (ξ ∘ π.φ i) (η ∘ π.φ i) ∈ Y.null G := by
    rw [← toChow_eq, map_mul, map_mul, map_add, map_add, MvPolynomial.rename_rename]
    refine congr($(Space.cls_congr (fun p q => (same p q).2) ((π.symmetry i).div (π.div i)) (ρ.isLabel.weigh_div w dμ b)) * $(?_))
    exact (add_eq_left.2 (Space.mem_null.1 green)).trans (by simp [theta, geom])
  filter_upwards [h.op_eq adm dD dμ b l, eventually_null null adm.div] with T x null a χ t test far M on
  have := null test on
  rw [Patches.cycle, ← π.weigh_eq]
  rwa [map_sub, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero, x a χ t test far M on] at this

end
end FormsAsCovers.Near.Arch
