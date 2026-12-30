import Gln.Results.AllFields.WeilFormGalois.TorusCocycleTwist
import Gln.Results.AllFields.WeilFormGalois.HeckeCharacterTypes
import Gln.Results.AllFields.WeilFormGalois.Steps

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gr.Realise
open MainClauses.ArithmeticGeometry FunctorialLifts
open RamanujanSelberg (Pl)
open CharactersWithLocalConditions (Qb)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass)
open SemidirectProduct (inr rightHom)

variable {a : LocalCorrespondence.ArtinMapFamily} {𝒲 : Candidate} {F : Type} [Field F] [NumberField F] {J : Qb ≃+* AlgebraicClosure F} {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ}
  {m : ℕ} {r : Form 𝒲 J E n →* GL (Fin m) ℂ} (W : 𝒲.IsWeil) (rep : IsRep r)
include W rep

theorem characters {K : Type} [Field K] [NumberField K] [Algebra F K] {t : Emb F K} (nor : ∀ (g : Γ F) y, ∃ z, t z = g (t y)) (fx : ∀ g ∈ fix t, ∀ i (u : Emb F (E i)), act g u = u)
    (kl : ∀ w ∈ sub 𝒲 J t, artin t w = 1 → r (inr w) = 1) : ∃ (Q : GL (Fin m) ℂ) (ξ : Fin m → IdeleClass K →ₜ* ℂˣ), ∀ h ∈ sub 𝒲 J t, ((Q⁻¹ * r (inr h) * Q).val = diagonal fun p => (ξ p (artin t h) : ℂ)) ∧
      ∀ g p q, (Q⁻¹ * r g * Q).val p q ≠ 0 → ξ p (artin t (g.right * h * g.right⁻¹)) = ξ q (artin t h) := by
  have mem (y : Weil 𝒲 J) (h) (k : h ∈ sub 𝒲 J t) : y * h * y⁻¹ ∈ sub 𝒲 J t := fun b => (nor (gal y)⁻¹ b).elim fun z e =>
    (congrArg (gal y) ((congrArg (gal h) e.symm).trans ((k z).trans e))).trans ((gal y).apply_symm_apply _)
  have cj (g : Form 𝒲 J E n) (h) (k : h ∈ sub 𝒲 J t) : inr (g.right * h * g.right⁻¹) * g = g * inr h := SemidirectProduct.ext
    (funext₂ fun i u => (one_mul _).trans ((congrArg (g.left i) (fx _ (inv_mem (mem _ h k)) i u)).trans (mul_one _).symm)) (inv_mul_cancel_right _ _)
  have : ((sub 𝒲 J t).map (inr : _ →* Form 𝒲 J E n)).Normal := ⟨by
    rintro _ ⟨h, k, rfl⟩ g
    exact ⟨_, mem _ h k, eq_mul_inv_of_mul_eq (cj g h k)⟩⟩
  let α : sub 𝒲 J t →* IdeleClass K := .mk' (fun h => artin t h.1) fun h h' => Arch.artin_mul W h.2 h'.2
  let τ := (r.comp inr).comp (sub 𝒲 J t).subtype
  obtain ⟨Q, χ, dg⟩ := exists_mul_eq_mul_diagonal (τ := τ) (fun U st => (System.Clifford.clifford (System.Induce.act r) ((sub 𝒲 J t).map inr) rep.2.2 U (by
    rintro _ ⟨h, k, rfl⟩
    exact st ⟨h, k⟩)).imp fun _ e => ⟨fun h => e.1 _ ⟨h, h.2, rfl⟩, e.2⟩) fun g g' => eq_of_div_eq_one ((map_div τ _ _).symm.trans
      (kl _ (g * g' / (g' * g)).2 ((map_div α _ _).trans (by rw [map_mul, map_mul, mul_comm, div_self']))))
  have en (p h) : (χ p h : ℂ) = (Q⁻¹ * τ h * Q).val p p := by rw [dg, diagonal_apply_eq]
  have c : Continuous τ := (rep.1.comp (Continuous.prodMk_right 1)).comp continuous_subtype_val
  choose ξ hξ using fun p => hecke W (χ p) (Units.isEmbedding_val₀.continuous_iff.2 (((Units.continuous_val.comp ((continuous_const.mul c).mul continuous_const)).matrix_elem p p).congr
    fun h => (en p h).symm)) fun h o => Units.ext (by rw [en, show τ h = 1 from kl _ h.2 o, mul_one, inv_mul_cancel, Units.val_one, one_apply_eq, Units.val_one])
  replace dg (h) (k : h ∈ sub 𝒲 J t) : (Q⁻¹ * r (inr h) * Q).val = diagonal fun p => (ξ p (artin t h) : ℂ) := (dg ⟨h, k⟩).trans (by simp only [← hξ])
  refine ⟨Q, ξ, fun h k => ⟨dg h k, fun g p q z => Units.ext (mul_right_cancel₀ z ?_)⟩⟩
  have e : Q⁻¹ * r (inr (g.right * h * g.right⁻¹)) * Q * (Q⁻¹ * r g * Q) = Q⁻¹ * r g * Q * (Q⁻¹ * r (inr h) * Q) := by
    simp only [mul_assoc Q⁻¹, mul_assoc (r _), mul_inv_cancel_left]
    rw [← mul_assoc (r _), ← mul_assoc (r _), ← map_mul, ← map_mul, cj g h k]
  have e := congrArg (fun y : GL (Fin m) ℂ => y.val p q) e
  simp only [Units.val_mul (Q⁻¹ * _ * Q)] at e
  rwa [dg _ (mem _ h k), dg h k, diagonal_mul, mul_diagonal, mul_comm _ (ξ q _ : ℂ)] at e

theorem twisted [∀ i, NumberField (E i)] (P : Places a 𝒲 J) (ad : St_adic) (A : HasTypeA₀ r) {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) :
    ∃ (T : Form 𝒲 J E n →* GL (Fin m) ℂ) (V : Subgroup (Γ F)) (Q : GL (Fin m) ℂ) (d : Weil 𝒲 J → Fin m → ℂ), IsSemisimple T ∧ (∀ b, T ⟨b, 1⟩ = r ⟨b, 1⟩) ∧
      IsOpen {w : Weil 𝒲 J | gal w ∈ V} ∧ (∀ g ∈ V, ∀ i (u : Emb F (E i)), act g u = u) ∧ (∀ p, ContinuousAt (fun w => ι.symm (d w p)) 1) ∧
      (∀ w, gal w ∈ V → (Q⁻¹ * T (inr w) * Q).val = diagonal (d w)) ∧
      ∀ᶠ v : Pl F in cofinite, ∀ c μ w b, IsOver v c → IsFinMap a v c μ → (T ⟨b, μ w⟩).val.charpoly = (r ⟨b, μ w⟩).val.charpoly := by
  obtain ⟨K, _, _, _, _, t, nor, fx, kl⟩ := level W (r.comp inr) (rep.1.comp (Continuous.prodMk_right 1)) E
  choose σ hσ using nor
  obtain ⟨Q, ξ, dg⟩ := characters W rep (fun g y => ⟨_, hσ g y⟩) fx kl
  obtain ⟨l, ty, mv⟩ := types t P W A ξ fun h k => (trace_units_conj' Q _).symm.trans ((congrArg trace (dg h k).1).trans (trace_diagonal _))
  obtain ⟨c, c₁, c₂, c₃⟩ := ad K ℓ ι
  let _ : MulAction (Form 𝒲 J E n) (K →+* ℂ) :=
    { smul g x := x.comp (σ (gal g.right)⁻¹).toRingHom
      one_smul x := RingHom.ext fun b => congrArg x (t.injective (hσ _ b))
      mul_smul g g' x := RingHom.ext fun b => congrArg x (t.injective ((hσ _ b).trans ((congrArg ⇑(gal g'.right)⁻¹ (hσ (gal g.right)⁻¹ b).symm).trans (hσ _ _).symm))) }
  obtain ⟨T, ss, on, cp⟩ := twist (H := (sub 𝒲 J t).comap rightHom) (fun g (x : K →+* ℂ) => ⟨fun e => (fix t).inv_mem_iff.1 fun b => (hσ _ b).symm.trans
      (congrArg t (x.injective (RingHom.congr_fun e b))), fun k => RingHom.ext fun b => congrArg x (t.injective ((hσ _ b).trans ((fix t).inv_mem k b)))⟩)
    (fun x g => c x (artin t g.right)) (fun x h k h' k' => (congrArg (c x) (Arch.artin_mul W k k')).trans (map_mul _ _ _)) (fun g x h k => by
      refine (congrArg (c _) (artin_conj W g.right fun b => (congrArg (gal h.right) (hσ (gal g.right)⁻¹ b).symm).trans ((k _).trans (hσ _ b)))).trans ?_
      refine (map_inv _ _).trans ((congrArg Inv.inv (.trans ?_ (c₃ 𝒲 W _ (σ (gal g.right)⁻¹) x _ (mem_sub.1 k)))).trans (map_inv _ _).symm)
      exact congrArg (fun i => c _ (𝒲.artin i _)) (RingHom.ext fun b => congrArg J.symm (hσ (gal g.right)⁻¹ b).symm))
    rep.2.2 Q l fun g p q z => mv p q g.right _ (hσ _) fun h k => (dg h k).2 g p q z
  refine ⟨T, fix t, Q, fun w p => (ξ p (artin t w) * ∏ x, c x (artin t w) ^ l p x : ℂˣ), ss, fun b => ?_, isOpen_sub, fx,
    fun p => (c₂ (ξ p) (l p) (ty p)).continuousAt.comp (continuousAt_artin W), fun w k => ?_, (away (a := a) (𝒲 := 𝒲) (J := J) t ℓ).mono fun v h e μ w b o f => ?_⟩
  · have one : artin t (1 : Weil 𝒲 J) = 1 := inv_eq_one.2 (W.pre.1.basic.2 _ _).one
    rw [on ⟨b, 1⟩ (one_mem (sub 𝒲 J t)), show (fun x => c x (artin t (⟨b, 1⟩ : Form 𝒲 J E n).right)) = 1 from funext fun x => (congrArg _ one).trans (map_one _), map_one, mul_one, mul_inv_cancel, one_mul]
  · rw [on (inr w) k, mul_assoc Q, mul_assoc Q, inv_mul_cancel_left, mul_assoc _ Q⁻¹, mul_assoc, Units.val_mul, (dg w k).1]
    exact (diagonal_mul_diagonal ..).trans (congrArg diagonal (funext fun p => mul_comm _ _))
  · refine cp (μ.range.comap rightHom) (fun g ⟨y, q⟩ k x => ?_) _ ⟨w, rfl⟩
    obtain ⟨u, z, no, p⟩ := h e μ y o f (q ▸ k)
    exact (congrArg (c x) ((congrArg _ q.symm).trans p)).trans (c₁ x u z no)

end SectionsAndComplements.Close.Gr.Realise
