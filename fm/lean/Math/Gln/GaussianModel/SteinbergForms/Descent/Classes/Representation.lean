import Gln.GaussianModel.SteinbergForms.Descent.Classes.RowClasses
import Gln.GaussianModel.SteinbergForms.Descent.Classes.FlatConjugates
import Gln.GaussianModel.SteinbergForms.Descent.Classes.PairingContinuity

noncomputable section
namespace SteinbergForms.Descent.Basis
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology MeasureTheory Cyc Legs
open Nullstellensatz (fEmb_congr)
open SteinbergRankThree.Descent (flatExt_udiag)
open scoped Matrix

set_option linter.unusedSectionVars false

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E]
  {𝔰 : Scope C E} {𝓜 : Model 𝔰} [𝓜.S.Smooth] {e : 𝔾c → ℝ} {α H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (B : Basis 𝓜 e) {s : 𝔰.Sym}
  {σ σ' : SitedFieldEmbedding (FieldUltrapower B.𝒰 B.K) (FieldUltrapower B.𝒰 B.K)}

theorem bundles : Bundles B.base B.y := (⟨_, B.isBundle ·⟩)

theorem rankLe : RankLe B.base e B.r := B.flat (flatExt_udiag _ _)

theorem twists_act (f : s.1.1.1 = 1) : Twists (atLegs 𝓜 B.legs) (atLegs 𝓜 B.legs) (𝓜.sym s) (B.second.act s.1.1.2) := fun ι _ A c => by
  rw [𝓜.sym_emb s c]
  obtain ⟨X, -, rfl⟩ := 𝓜.const_eq.le c
  refine (congrArg (B.second.act _ ·) (atLegs_const ..)).trans (.trans ?_ (congrArg (atLegs 𝓜 _ ·) (𝔰.functions.act_const s X)).symm)
  refine .trans ?_ (atLegs_const 𝓜 _ (𝔰.base s.1.1 X)).symm
  rw [𝔰.incl_base]
  exact (legs C.N).ext (((B.second.act s.1.1.2).comp B.legs.emb).toPartialFieldEmb ⊤) (B.legs.emb.compPartialFieldEmb ((legs C.N).act s.1.1)) le_top le_rfl (fun _ _ A a => by
    simp [a, f, C.N.act.mem _ a, Tower.legs, B.second.act_const, B.second.act_original _ a]) (by simp)

theorem extends_ultrapower (s) : B.Extends s ((B.second.act s.1.1.2).upow B.𝒰) := by simp [Extends]

variable {B}

theorem Extends.twists (h : B.Extends s σ) (f : s.1.1.1 = 1) : Twists B.base B.base (𝓜.sym s) σ :=
  fun _ _ _ c => (fEmb_congr h _).trans (congrArg (udiag _ _ ·) (B.twists_act f c))

variable (int : Integrable e) (symm : ∀ g, e g⁻¹ = e g)
include int symm

theorem pair_sym (f : s.1.1.1 = 1) {M : Lin} [Tensor M] [Complete M] [IsRich M] {m : SitedFieldEmbedding B.K M} (flat : Nullstellensatz.FlatExt m) {σ σ' : SitedFieldEmbedding (FieldUltrapower B.𝒰 B.K) M}
    (h : σ.comp (udiag _ _) = m.comp (B.second.act s.1.1.2)) (h' : σ'.comp (udiag _ _) = m.comp (B.second.act s.1.1.2)) {a x v}
    (small : ((𝔰.functions.scaling s).app (B.y a).cell).supp ⊆ 𝓜.S.nhd) (b : IsBundle (m.compPartialFieldEmb (atLegs 𝓜 B.legs)) x v) :
    pair (m.compPartialFieldEmb (atLegs 𝓜 B.legs)) e ((B.y a).sym (𝓜.sym s) σ) x = pair (m.compPartialFieldEmb (atLegs 𝓜 B.legs)) e ((B.y a).sym (𝓜.sym s) σ') x := by
  have c {σ : SitedFieldEmbedding (FieldUltrapower B.𝒰 B.K) M} (h : σ.comp (udiag _ _) = m.comp (B.second.act s.1.1.2)) : σ.comp ((udiag _ _).comp (B.second.act s.1.1.2⁻¹)) = m :=
    SitedFieldEmbedding.ext fun _ _ X => (fEmb_congr h _).trans (by simp)
  rw [pair_comm symm, pair_comm symm (y := x)]
  have t : Twists B.base (((udiag B.𝒰 B.K).comp (B.second.act s.1.1.2⁻¹)).compPartialFieldEmb (atLegs 𝓜 B.legs)) (𝓜.sym s) (.id _) :=
    fun _ _ _ c => by simp [← B.twists_act f c]
  exact (B.flat.pair_conj symm int B.closed flat (c h) (c h') b ((B.isBundle a).sym 𝓜.flatExt_incl t small) :)

variable (B)

structure Admits (s : 𝔰.Sym) : Prop where
  fst : s.1.1.1 = 1
  keeps (g) : e ((𝔰.functions.scaling s).aut g) = e g
  small (a) : ((𝔰.functions.scaling s).app (B.y a).cell).supp ⊆ 𝓜.S.nhd

abbrev image (s : 𝔰.Sym) (y : Fin B.r → Cyc (FieldUltrapower B.𝒰 B.K) 𝓜.v.toGround) (a : Fin B.r) := (y a).sym (𝓜.sym s) ((B.second.act s.1.1.2).upow B.𝒰)

@[irreducible] def rep (s : 𝔰.Sym) : Matrix (Fin B.r) (Fin B.r) ℝ := gram B.base e (B.image s B.y) B.y * B.matrix⁻¹

namespace Admits
variable {B} {t : 𝔰.Sym} {x y : Fin B.r → Cyc (FieldUltrapower B.𝒰 B.K) 𝓜.v.toGround} (h : B.Admits s)
include h

omit int symm in
theorem bundles (k : B.Extends s σ) : Bundles B.base fun a => (B.y a).sym (𝓜.sym s) σ := fun a => ⟨_, (B.isBundle a).sym 𝓜.flatExt_incl (k.twists h.fst) (h.small a)⟩

omit int symm in
theorem image : Bundles B.base (B.image s B.y) := h.bundles (B.extends_ultrapower s)

omit int symm in
theorem gram_image (b : Bundles B.base x) : gram B.base e (B.image s B.y) x = B.rep s * gram B.base e B.y x := by
  rw [rep]; exact B.rankLe.kunneth B.bundles B.bundles B.det_ne h.image b

theorem gram_sym (k : B.Extends s σ) : gram B.base e (fun a => (B.y a).sym (𝓜.sym s) σ) B.y = B.rep s * B.matrix := by
  rw [matrix, ← h.gram_image B.bundles]; ext a b
  exact (pair_sym int symm h.fst (flatExt_udiag B.K B.𝒰) k (B.extends_ultrapower s) (h.small a) (B.isBundle b) :)

theorem gram_both (p : Bundles B.base x) (q : Bundles B.base y) (p' : Bundles B.base (B.image s x)) (q' : Bundles B.base (B.image s y)) :
    gram B.base e (B.image s x) (B.image s y) = 𝔾c.vol s.1.scale ^ 3 • gram B.base e x y := by
  obtain ⟨_, p, q, p', q'⟩ := (p.eventually.and (q.eventually.and (p'.eventually.and q'.eventually))).exists
  ext a b; simp only [gram, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  exact (((B.extends_ultrapower s).twists h.fst).pair h.keeps (p a) (q b) (p' a) (q' b) :)

theorem gram_right : gram B.base e B.y (B.image s B.y) = B.matrix * (B.rep s)ᵀ := by
  rw [gram_comm symm, h.gram_image B.bundles, Matrix.transpose_mul, ← gram_comm symm, matrix]

theorem multiplies : B.rep s * (B.matrix * (B.rep s)ᵀ) = 𝔾c.vol s.1.scale ^ 3 • B.matrix := by
  rw [← h.gram_right int symm, ← h.gram_image h.image, h.gram_both int symm B.bundles B.bundles h.image h.image, matrix]

theorem rep_eq_one {g : 𝔾c} (one : s.1.1 = 1) (act : 𝔰.act s = 𝔰.translate g) (aut : ∀ u, (𝔰.functions.scaling s).aut u = g⁻¹ * u * g) (inv : ∀ u, e (g * u) = e u) :
    B.rep s = 1 := by
  have x : B.Extends s (.id _) := SitedFieldEmbedding.ext fun _ _ _ => by simp [one]
  have sc : (𝔰.functions.scaling s).scale = 1 := by show s.1.scale = 1; ext i; fin_cases i <;> simp [one]
  obtain ⟨v, p, q⟩ := ((h.bundles x).eventually.and B.bundles.eventually).exists
  refine ((Matrix.isUnit_iff_isUnit_det B.matrix).2 B.det_ne.isUnit).mul_right_cancel ?_
  rw [← h.gram_sym int symm x, one_mul, matrix]; ext a b
  exact (𝓜.pair_of_translate act sc aut symm inv (p a) (q a) (q b) :)

theorem rep_mul (k : B.Admits t) (l : B.Admits (s * t)) : B.rep (s * t) = B.rep s * B.rep t := by
  have b : Bundles B.base (B.image t (B.image s B.y)) := fun a => (h.image a).elim fun _ b =>
    ⟨_, b.sym 𝓜.flatExt_incl ((B.extends_ultrapower t).twists k.fst) (by rw [sym_cell, ← Scaling.mul_app, ← Functions.scaling_mul_eq]; exact l.small a)⟩
  obtain ⟨v, p, q, r⟩ := (b.eventually.and (l.image.eventually.and k.image.eventually)).exists
  have u : IsUnit (B.matrix * (B.rep t)ᵀ) := (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit (right_ne_zero_of_mul (a := (B.rep t).det) (by
    rw [← Matrix.det_mul, k.multiplies int symm, Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (𝔾c.vol_pos t.1.scale_pos).ne')) B.det_ne)))
  refine u.mul_right_cancel ?_
  rw [mul_assoc, k.multiplies int symm, ← k.gram_right int symm, ← l.gram_image k.image, Matrix.mul_smul, matrix, ← h.gram_image B.bundles,
    ← k.gram_both int symm h.image B.bundles b k.image]
  ext a c
  refine (𝓜.pair_of_mul (e := e) rfl ?_ (q a) (p a) (r c) :)
  obtain ⟨X, _, e⟩ := exists_ultralimit_eq (B.y a).rel; simp [← e, Galois.Action.mul_apply]

end Admits

theorem exists_represents {φ : H →* 𝔰.Sym} (c : Continuous φ) (fst : ∀ s, (φ s).1.1.1 = 1) (keeps : ∀ s g, e ((𝔰.functions.scaling (φ s)).aut g) = e g)
    (small : ∀ s a, ((𝔰.functions.scaling (φ s)).app (B.y a).cell).supp ⊆ 𝓜.S.nhd) : ∃ ρ, B.Represents φ ρ := by
  have h (s) : B.Admits (φ s) := ⟨fst s, keeps s, small s⟩
  have one : B.rep (φ 1) = 1 := (h 1).rep_eq_one int symm (g := 1) (by simp) (SitedFieldEmbedding.ext (by simp))
    (fun u => by rw [map_one, Functions.scaling_unit, inv_one, mul_one, one_mul]; rfl) (by simp)
  let R : H →* _ := ⟨⟨fun s => B.rep (φ s), one⟩, fun s t => by dsimp only; rw [← (h s).rep_mul int symm (h t) (map_mul φ s t ▸ h _), map_mul]⟩
  refine ⟨R, continuous_of_continuousAt_one R ?_, fun a k => (h _).bundles k a, fun k => (h _).gram_sym int symm k,
    fun s => (mul_assoc ..).trans ((h s).multiplies int symm), fun a => (h _).rep_eq_one int symm a⟩
  suffices Tendsto (fun s => gram B.base e (B.image (φ s) B.y) B.y) (𝓝 1) (𝓝 B.matrix) by
    have := this.mul_const B.matrix⁻¹
    rw [Matrix.mul_nonsing_inv B.matrix B.det_ne.isUnit] at this
    rw [ContinuousAt, map_one]; exact this.congr fun s => (rep.eq_1 ..).symm
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun k => ?_
  have t := c.tendsto' 1 1 (map_one φ)
  refine (𝓜.tendsto_pair_one B.flat symm int B.closed (flatExt_udiag B.K B.𝒰) t (fun s => (B.extends_ultrapower _).twists (fst s)) (fun _ _ X => ?_) (small · a)
    (B.isBundle a) (B.isBundle k) :)
  simpa using! (((udiag B.𝒰 B.K).continuous.comp ((B.second.act.continuous X).comp (show Continuous fun s : 𝔰.Sym => s.1.1.2 by fun_prop))).tendsto 1).comp t

end SteinbergForms.Descent.Basis
