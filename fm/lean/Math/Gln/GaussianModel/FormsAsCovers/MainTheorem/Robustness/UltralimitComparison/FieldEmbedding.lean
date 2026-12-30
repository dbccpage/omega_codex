import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.SmallSystemsOnRays
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Sections
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.ThetaHodgeClass

noncomputable section
namespace FormsAsCovers.Summit.Source
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count FormsAsCovers.Powers FormsAsCovers.Blur.True Robustness.Bridge Function
open Grand.Volume (ofMap)
open Grand.Variety (emb Consts)
open FormsAsCovers.Cover.Model (isFree_iff)
open scoped Grand.Volume
variable {d : ℕ} (W : Source d)

structure Has (𝓕 : Factor) where
  hom : Op 𝓕.F →ₒ Op W.Ω
  exp : 𝓕.E →+ W.E
  injective : Injective exp
  tiny {ε S} : 0 < ε → IsSmall 𝓕 ε S → W.𝓚.smallness.TinySet ε (hom '' S)
  mono (ψ) : W.monos.Mono (exp ψ) fun i => hom (ofMap (𝓕.u ψ i).rep.1)

def has (j : W.J) : W.Has (W.𝓕 j) where
  hom := W.𝓚.op j
  exp := .single (fun j => (W.𝓕 j).E) j
  injective := Pi.single_injective (M := fun j => (W.𝓕 j).E) j
  mono _ := W.𝓚.mono_op W.𝓢 ⟨_, (W.𝓕 j).isUnits.agrees_rep _, rfl⟩
  tiny := fun {ε S} p ⟨one, Y, Q, ⟨y, q, r⟩, l⟩ => by
    have r' := rep_emb (W.𝓚.const j) r
    have one' : 1 ∈ S.image (OpHom.ofFEmb (W.𝓚.emb j)) := Finset.mem_image.2 ⟨1, one, map_one _⟩
    refine ⟨_, _, r', one', Finset.coe_image.ge, r'.over one', Pi.mulSingle j Y, fun i => ?_, fun M m Λ z => ?_⟩
    · obtain rfl | ne := eq_or_ne i j
      exacts [by simpa using ⟨y, l⟩, by simpa [ne, Sizes.tilt_one] using p.le]
    rw [W.𝓚.prod_single, map_mul, mul_right_comm, Sys.hull_mul_const (Volume.Exact.rich W.k) ((over_emb (W.𝓚.const j) y).mul m).source (over_const (W.𝓚.const j) q) z]
    exact le_add_of_nonneg_right (by positivity)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {γ : Grand.Test (Fin n) ℝ}

variable (V) in
theorem exists_exponents [Countable V] (two : 2 ≤ frank n) (theta : γ ∈ thetas n) : ∃ e : V →+ Exponent n, Injective e ∧ (∀ v ψ, v.1 = ψ.val → e v = ψ) ∧
    ∀ (c : Chain n) (v : V), v.1 0 = ∫ x, v.1 x → c.val (e v) = c.G v.1 - v.1 0 * c.G γ := by
  obtain ⟨β, zero, one⟩ : ∃ β : Grand.Test (Fin n) ℝ, β 0 = 0 ∧ Grand.Test.mass β = 1 := let ⟨_, h, _⟩ := Blur.Hodge.exists_simplex n; ⟨_, (h ⟨0, by omega⟩).imp_right And.left⟩
  have mass : Grand.Test.mass γ = 1 := theta.2.2
  obtain ⟨o, ne, null⟩ : ∃ o : Exponent n, o.val ≠ 0 ∧ ∀ c : Chain n, c.G o.val = 0 := by
    obtain ⟨x, ne⟩ : ∃ x, β x ≠ 0 := by by_contra! h; simp [show β = 0 from DFunLike.ext _ _ h] at one
    let φ := Grand.Test.translate (-((2 : ℚ)⁻¹ • x)) β
    refine ⟨⟨φ - Grand.Test.reflect φ, by simp, (map_sub Grand.Test.mass ..).trans (sub_eq_zero.2 ?_)⟩, fun e => ne ?_, fun c => ?_⟩
    · exact (MeasureTheory.integral_neg_eq_self φ _).symm.trans (congrArg _ (funext (by simp)))
    · simpa [φ, zero, ← add_smul, show (2⁻¹ + 2⁻¹ : ℚ) = 1 by norm_num] using DFunLike.congr_fun e ((2 : ℚ)⁻¹ • x)
    · rw [map_sub, c.G_neg (Grand.Test.reflect_apply φ), sub_self]
  obtain ⟨f, inj⟩ : ∃ f : ℝ × ℝ →+ ℝ, Injective f :=
    let ⟨e⟩ := Complex.nonempty_linearEquiv_real; ⟨e.toAddMonoidHom.comp Complex.equivRealProdAddHom.symm.toAddMonoidHom, e.injective.comp (AddEquiv.injective _)⟩
  let p (v : V) := v.1 - v.1 0 • γ - (Grand.Test.mass v.1 - v.1 0) • β
  let s (v : V) := f (v.1 0, Grand.Test.mass v.1)
  have count : (⋃ v : V, {t : ℝ | s v ≠ 0 ∧ p v + (t * s v) • o.val = 0}).Countable := Set.countable_iUnion fun v => Set.Subsingleton.countable fun _ a _ b =>
    mul_right_cancel₀ a.1 (smul_left_injective ℝ ne (add_left_cancel (a.2.trans b.2.symm)))
  obtain ⟨t, good⟩ := (count.dense_compl ℝ).nonempty
  have mo : Grand.Test.mass o.val = 0 := o.3
  have fix (v : V) (a : v.1 0 = 0) (b : Grand.Test.mass v.1 = 0) : p v + (t * s v) • o.val = v := by simp only [p, s, a, b, Prod.mk_zero_zero]; simp
  refine ⟨.mk' (fun v => ⟨p v + (t * s v) • o.val, by simp [p, zero, theta.2.1, o.2], show Grand.Test.mass _ = _ by simp only [p, map_add, map_sub, map_smul, one, mass, mo]; simp⟩) fun v w => ?_,
    (injective_iff_map_eq_zero _).2 fun v e => ?_, fun v ψ e => Exponent.ext ((fix v (e ▸ ψ.2) (e ▸ ψ.3)).trans e), fun c v (e : _ = Grand.Test.mass v.1) => ?_⟩
  · refine Exponent.ext (show p _ + _ = p v + (t * s v) • o.val + (p w + (t * s w) • o.val) from ?_)
    simp only [p, s, Submodule.coe_add, map_add, Grand.Test.add_apply, ← Prod.mk_add_mk]; module
  · replace e : p v + (t * s v) • o.val = 0 := congrArg Exponent.val e
    have := Prod.mk_eq_zero.1 ((map_eq_zero_iff f inj).1 (not_not.1 fun k => good (Set.mem_iUnion.2 ⟨v, k, e⟩)))
    exact Subtype.ext ((fix v this.1 this.2).symm.trans e)
  · change c.G (p v + _) = _; simp [p, null, e]

variable {W} {𝓔 : Ground L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} (h : W.Has 𝓖.factor)
  (M : HodgeModel 𝓔 𝓖 𝔾 V stable A)

structure Has.Embedding (γ : Grand.Test (Fin n) ℝ) where
  hom : M.X.F →ₒ W.F
  exp : V →+ Exponent n
  injective : Injective exp
  hom_emb (a : Op (Sht (matrices L) n)) : hom (emb _ _ a) = emb (Op W.Ω) W.F (h.hom a)
  hom_x (v) : hom (M.x v) = W.x (h.exp (exp v))
  exp_eq (v ψ) : v.1 = ψ.val → exp v = ψ
  val (c : Chain n) (v : V) : v.1 0 = ∫ x, v.1 x → c.val (exp v) = c.G v.1 - v.1 0 * c.G γ

theorem Has.exists_hom (e : V →+ W.E) (inj : Injective e) :
    ∃ φ : M.X.F →ₒ W.F, (∀ a : Op (Sht (matrices L) n), φ (emb _ _ a) = emb (Op W.Ω) W.F (h.hom a)) ∧ ∀ v, φ (M.x v) = W.x (e v) :=
  let j : Op (Sht (matrices L) n) →ₒ W.F := (emb (Op W.Ω) W.F).comp h.hom
  let _ : Consts (Op (Sht (matrices L) n)) W.F := ⟨j⟩
  let _ : Consts (Op 𝓔.k.lin) W.F := ⟨j.comp (emb _ _)⟩
  M.cone.lift (G' := W.F) (x' := W.x.compAddMonoidHom e) (.id _) (.id _) (fun _ => rfl) (fun _ => ⟨W.x.val_isUnit _, (W.scalars.scalar · _)⟩)
    ⟨fun _ => rfl, isFree_iff.2 fun _ _ _ i z c d => QuaternionForms.Mx.rk_map (φ := h.hom) (OpHom.rank_map _) c ▸ isFree_iff.1 W.scalars.adjoins.free (inj.comp i) z (c.map h.hom) d⟩

theorem Has.nonempty_embedding (two : 2 ≤ frank n) (theta : γ ∈ thetas n) : Nonempty (h.Embedding M γ) :=
  have := M.countable
  let ⟨e, inj, a, b⟩ := exists_exponents V two theta
  let ⟨φ, x, y⟩ := h.exists_hom M (h.exp.comp e) (h.injective.comp inj)
  ⟨φ, e, inj, x, y, a, b⟩

end FormsAsCovers.Summit.Source
