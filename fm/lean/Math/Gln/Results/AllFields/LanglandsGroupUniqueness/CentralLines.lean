import Gln.Results.AllFields.SatoTateIndependence.ClassFieldTheory
import Gln.Results.AllFields.SatoTateIndependence.ImagesOverGalois
import Gln.Results.AllFields.WeilForm.Main

set_option autoImplicit false

noncomputable section

open Function
open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (into gal gal_snd)
open GeneralLinearForms.Unique (Cpt pre tr IsUnitaryRepCharacter incl isCh_tr_rep)
open Multiplicative (ofAdd)

namespace SectionsAndComplements.Close.Gr.Two.Tied
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open Lift (U)

theorem world {𝒲 : GeneralLinearForms.MainStatements₂.Weil2.Candidate} (W : 𝒲.IsWeil) (k : Fld) [NumberField k] : ∃ (D : Datum) (G : Cpt) (p : Transfer.Grp D k →ₜ* G) (q : Multiplicative ℝ × G →ₜ* Transfer.Grp D k)
    (w : Transfer.Grp D k →* WeilForm.Weil 𝒲 k), D.IsLanglands ∧ Splits p ∧ Abelian G ∧ (∀ x, p (q x) = x.2) ∧ Surjective q ∧ Surjective w ∧ WeilForm.IsTied D w := by
  obtain ⟨-, -, -, L, D, θ, J, M, -, h, l, -⟩ := langlandsGroupDefinitionsAgree_holds
  obtain ⟨s⟩ := M.shape.split
  have a := Name.CompactLanglandsGroup.abelian s ⟨M.shape, (h ℚ).1.bijection, (h ℚ).1.finite, (h ℚ).1.infinite⟩
  obtain ⟨π, Q⟩ := M.weil.quotient 𝒲 W
  obtain ⟨w, -, t⟩ := ((WeilForm.result.2.1 𝒲 W).2 L D θ π (fun K _ _ => (h K).1) J Q).2 k
  let e : D.Z ≃ₜ* Multiplicative ℝ × s.G := θ.symm.trans s.f
  have g (z) : gal s (e z).2 = D.gal z := (gal_snd s M.shape (θ.symm z)).trans ((J.gal _).symm.trans (congrArg D.gal (θ.apply_symm_apply z)))
  have g' (x) : D.gal (e.symm x) = gal s x.2 := by rw [← g, e.apply_symm_apply]
  have o : IsOpen (pre (gal s) (Gal k) : Set s.G) := k.fixingSubgroup_isOpen.preimage (gal s).continuous
  have : CompactSpace (pre (gal s) (Gal k)) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
  let p : Transfer.Grp D k →ₜ* pre (gal s) (Gal k) := ⟨.mk' (fun z => ⟨(e z).2, show gal s _ ∈ Gal k from (g z).symm ▸ z.2⟩) fun x y => Subtype.ext (congrArg Prod.snd (map_mul e x.1 y.1)),
    (e.continuous.comp continuous_subtype_val).snd.subtype_mk _⟩
  let q : Multiplicative ℝ × pre (gal s) (Gal k) →ₜ* Transfer.Grp D k := ⟨.mk' (fun x => ⟨e.symm (x.1, x.2), show D.gal _ ∈ Gal k from (g' (x.1, x.2)).symm ▸ x.2.2⟩) fun x y =>
    Subtype.ext (map_mul e.symm (x.1, x.2.1) (y.1, y.2.1)), (e.symm.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have pq (x) : p (q x) = x.2 := Subtype.ext (congrArg Prod.snd (e.apply_symm_apply _))
  have qp (z : Transfer.Grp D k) : q ((e z).1, p z) = z := Subtype.ext (e.symm_apply_apply _)
  refine ⟨D, ⟨pre (gal s) (Gal k)⟩, p, q, w, l, ⟨⟨q.comp (.inr _ _), fun x => pq _⟩, fun z m => Subgroup.mem_center_iff.2 fun y => ?_, ?_⟩,
    ⟨GeneralLinearForms.Unique.OpenP.abel (G := ⟨s.G⟩) _ o a.1, GeneralLinearForms.Unique.OpenP.hilbert (G := ⟨s.G⟩) _ o a.2⟩, pq, fun z => ⟨_, qp z⟩, t⟩
  · rw [← qp y, ← qp z, show p z = 1 from m, ← map_mul, ← map_mul]
    exact congrArg q (Prod.ext (mul_comm _ _) ((mul_one _).trans (one_mul _).symm))
  · have : (p.toMonoidHom.ker : Set _) = Set.range fun t : ℝ => q (.ofAdd t, 1) :=
      Set.ext fun z => ⟨fun m => ⟨(e z).1.toAdd, (show p z = 1 from m) ▸ qp z⟩, fun ⟨t, m⟩ => m ▸ pq _⟩
    exact this ▸ isPreconnected_range (q.continuous.comp (continuous_ofAdd.prodMk continuous_const))

variable {W : Type} [Group W] [TopologicalSpace W]

theorem line {G : Cpt} (f : Multiplicative ℝ × G →ₜ* W) (onto : Surjective f) (L : W →ₜ* Multiplicative ℝ) (ne : ∃ a, L a ≠ 1) : (∀ g, L (f (1, g)) = 1) ∧
    ∃ ζ : Multiplicative ℝ →ₜ* W, (∀ t, L (ζ t) = t) ∧ (∀ t a, ζ t * a = a * ζ t) ∧ ∀ x, f x = ζ (L (f x)) * f (1, x.2) := by
  let κ : G →ₜ* Multiplicative ℝ := L.comp (f.comp (.inr _ _))
  obtain ⟨g₀, -, top⟩ := isCompact_univ.exists_isMaxOn ⟨(1 : G), trivial⟩ (continuous_toAdd.comp κ.continuous).continuousOn
  have top (g) : (κ g).toAdd ≤ (κ g₀).toAdd := top trivial
  have one (g) : L (f (1, g)) = 1 := by
    have a := top (g₀ * g)
    have b := top (g₀ * g⁻¹)
    rw [map_mul, toAdd_mul] at a b
    rw [map_inv, toAdd_inv] at b
    exact toAdd_eq_zero.1 (show (κ g).toAdd = 0 by linarith)
  have split (x : Multiplicative ℝ × G) : f x = f (x.1, 1) * f (1, x.2) := by rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  let l : ℝ →+ ℝ := .mk' (fun t => (L (f (ofAdd t, 1))).toAdd) fun s t => by rw [← toAdd_mul, ← map_mul, ← map_mul, Prod.mk_mul_mk, mul_one, ofAdd_add]
  have lin (x : Multiplicative ℝ × G) : (L (f x)).toAdd = x.1.toAdd * l 1 := by
    have := map_real_smul l (continuous_toAdd.comp (L.continuous.comp (f.continuous.comp (continuous_ofAdd.prodMk continuous_const)))) x.1.toAdd 1
    rw [smul_eq_mul, mul_one, smul_eq_mul] at this
    rw [split, map_mul, one, mul_one]
    exact this
  have nz : l 1 ≠ 0 := fun o => ne.elim fun a n => (onto a).elim fun x e => n (e ▸ toAdd_eq_zero.1 (by rw [lin, o, mul_zero]))
  refine ⟨one, ⟨.mk' (fun t => f (ofAdd (t.toAdd / l 1), 1)) fun s t => by rw [← map_mul, Prod.mk_mul_mk, mul_one, toAdd_mul, add_div, ofAdd_add],
    f.continuous.comp ((continuous_ofAdd.comp (continuous_toAdd.div_const _)).prodMk continuous_const)⟩,
    fun t => Multiplicative.toAdd.injective ((lin _).trans (div_mul_cancel₀ _ nz)), fun t a => ?_, fun x => (split x).trans ?_⟩
  · obtain ⟨x, rfl⟩ := onto a
    exact (map_mul f _ _).symm.trans ((congrArg f (Prod.ext (mul_comm _ _) ((one_mul _).trans (mul_one _).symm))).trans (map_mul f _ _))
  · show _ = f (ofAdd ((L (f x)).toAdd / l 1), 1) * _
    rw [lin, mul_div_cancel_right₀ _ nz, ofAdd_toAdd]

theorem central {H : Cpt} (r : W →ₜ* H) {a} (cm : ∀ b, a * b = b * a) {g} (m : g ∈ r.toMonoidHom.range.topologicalClosure) : r a * g = g * r a := by
  refine closure_minimal (s := (r.toMonoidHom.range : Set H)) (t := {g | r a * g = g * r a}) ?_ (isClosed_eq (continuous_const_mul _) (continuous_mul_const _)) m
  rintro _ ⟨b, rfl⟩
  exact (map_mul r a b).symm.trans ((congrArg r (cm b)).trans (map_mul r b a))

theorem central_sum {f : W → ℂ} (h : IsUnitaryRepCharacter f) : ∃ (κ : Type) (_ : Fintype κ) (n : κ → ℕ) (σ : ∀ i, W →ₜ* U (n i)),
    ∀ a, (∀ b, a * b = b * a) → ∃ c : κ → ℂ, ∀ b, f (a * b) = ∑ i, c i * tr (σ i) b := by
  obtain ⟨d, r, rfl⟩ := h
  let r' : W →ₜ* CompactUnitaryGroup₂ d := r
  let K := (CompactUnitaryGroup₂ d).sub r'.toMonoidHom.range.topologicalClosure (Subgroup.isClosed_topologicalClosure _)
  let t : W →ₜ* K := ⟨r'.toMonoidHom.codRestrict _ fun z => Subgroup.le_topologicalClosure _ ⟨z, rfl⟩, r'.continuous.subtype_mk _⟩
  obtain ⟨κ, _, n, σ, ir, e⟩ := GeneralLinearForms.Unique.CharP.sum_irr (G := K) (isCh_tr_rep (incl _))
  refine ⟨κ, inferInstance, n, fun i => (σ i).comp t, fun a cm => ?_⟩
  have cm' (g : K) : t a * g = g * t a := Subtype.ext (central r' cm g.2)
  choose c hc using fun i => (ir i).2 (σ i (t a)).1 fun g _ => (GeneralLinearForms.Unique.val_mul ..).symm.trans ((congrArg (fun x => (σ i x).1) (cm' g)).trans (GeneralLinearForms.Unique.val_mul ..))
  refine ⟨c, fun b => (congrFun e (t (a * b))).trans ((Finset.sum_apply ..).trans (Finset.sum_congr rfl fun i _ => ?_))⟩
  rw [tr, map_mul t, GeneralLinearForms.Unique.val_mul, hc, smul_mul_assoc, one_mul, Matrix.trace_smul]
  rfl

end SectionsAndComplements.Close.Gr.Two.Tied
