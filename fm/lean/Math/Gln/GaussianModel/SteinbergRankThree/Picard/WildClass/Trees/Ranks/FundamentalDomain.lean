import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.SpanningFunctions
import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.UpperBound.FundamentalDomain

noncomputable section

namespace SteinbergRankThree.Lam.Rooted

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory Function MulOpposite
open Upper hiding jets isOper_jets isFn_jets rest isOper_rest flat_rest app_rest jets_act small_act thick Inside small_of_charts Flat
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι] (F : Rooted ι)
  {L : Label K (ι → Hs) (ι → Γ) (ι → G)} {j : Cocycle σ (ι → Hs) (ι → Γ)} {s : L.Fun} {u : ℝ} {𝕜 : Coef} {Z : Set (ι → G)} {w t t' : ι → ℝ}
  {δ ε : ι → Dˣ} {ψ : ι → Gt → ℝ}

theorem isOper_poly (t : ι → ℝ) (l) : IsOper fun i : σ => Shear.expand (F.base 1) (fun b => expo (t b) i) l :=
  Shear.isOper_expand (F.isFn_base (𝕜 := ⊥) 1) (by simp +contextual) (fun _ => .expo _) _

def jets (w : ι → ℝ) (δ : ι → Dˣ) (t : ι → ℝ) (i : σ) (f : (ι → Hs) → Cl) : (ι → Hs) → Cl :=
  F.poly (fun b => expo (t b) i) (pull (fun b => expo (w b) i) (unitMat ∘ δ) f)

theorem isOper_jets (w δ t) : IsOper (F.jets (σ := σ) w δ t) := (F.isOper_poly t _).comp (isOper_pull w _)

theorem isFn_jets (w δ t) : ∀ᶠ i : σ in σ.𝒰, ∀ f, IsFn 𝕜 f → IsFn 𝕜 (F.jets w δ t i f) := .of_forall fun _ _ h => F.isFn_poly (isFn_pull h _ _) _

theorem jets_act {γ : ι → Γ} {η : Dˣ} (e : ∀ b, ε b = γ b * δ b * η) (l : t' ≤ t) : L.app (F.jets w ε t') (L.act j γ s) =
    L.app (F.jets w ε t') (L.act j γ (L.app (fun i => pull (fun b => expo (w b) i) (unitMat ∘ δ)⁻¹) (L.app (F.jets w δ t) s))) := by
  have o := (isOper_pull (σ := σ) w (unitMat ∘ δ)⁻¹).comp (F.isOper_jets w δ t)
  have := Label.app_act_app (j := j) γ (F.isOper_jets w ε t') (IsOper.id.sub o)
    (.of_forall fun 𝕜 => (eventually_all.2 fun b => scaledExponent_mono (l b)).mono fun i l f g a b => by
      simp only [inv_smul_eq e]
      refine Flat.expand (Flat.subst (k := unitMat ∘ ε) (Flat.subst (f := f - pull _ _ (F.jets w δ t i f)) ?_ b) (isFn_fac _ _))
      rw [mul_one, inv_mul_cancel_right]; exact (F.flat_sub a ..).mono l _) s
  erw [Jets.app_sub .id o] at this
  simpa [Jets.app_id, Jets.app_comp (isOper_pull w _) (F.isOper_jets ..), sub_eq_zero] using this

theorem small_act (k : j.Keeps (piWeight fun b => metric (w b))) (γ : ι → Γ) {η : Dˣ} (v : η ∈ vertexGroup) (e : ∀ b, ε b = γ b * δ b * η)
    (l : t' ≤ t) (h : Small L.toCuts u (L.app (F.jets w δ t) s)) : Small L.toCuts u (L.app (F.jets w ε t') (L.act j γ s)) := by
  obtain ⟨b, c, h⟩ := h
  obtain ⟨h₁, w₁⟩ := le_pull h (isMetric_stair b).1 w (unitMat ∘ δ)⁻¹
  have h₂ := Label.le_act (j := j) (γ := γ) (ρ' := j.translate γ _) h₁ w₁ fun _ => .of_forall fun _ _ _ _ _ _ => le_rfl
  obtain ⟨h₃, w₃⟩ := le_pull h₂ (w₁.translate j γ) w (unitMat ∘ ε)
  rw [F.jets_act e l]
  refine small_app (𝕜 := ⊥) (u := fun _ : Unit => u) (fun _ => isOper_pull w (unitMat ∘ ε)) (F.isOper_jets ..)
    (fun _ => .of_forall fun _ _ h => isFn_pull h _ _) (F.isFn_jets _ _ _) h₂.1 (fun _ => small_of_le h₃ w₃ ((k γ).mono fun i k g z r => ?_))
    (.of_forall fun i f a b z r => F.poly_le (isFn_pull a _ _) (b ()) r _)
  have q : (unitMat ∘ δ)⁻¹ • γ⁻¹ • (unitMat ∘ ε) • z ∈ region (ι → Hs) 0 := by
    rw [inv_smul_eq e, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]
    exact mem_region_pi.2 fun b => (mem_vertexGroup (mem_region_pi.1 r b)).1 v
  replace k (z) : ‖j γ i z‖₊ * wt (fun b => expo (w b) i) (γ⁻¹ • z) = wt (fun b => expo (w b) i) z := k g z
  have := nnnorm_fac (fun b => expo (w b) i) (unitMat ∘ ε) z
  rw [wt_eq_one r, ← k, ← nnnorm_fac _ (unitMat ∘ δ)⁻¹, wt_eq_one q, mul_one] at this
  refine le_trans ?_ (size_mono c)
  rw [Cocycle.translate, stair_of_mem q, ← mul_assoc ‖j γ i _‖₊, ← mul_assoc, this, one_mul]

def Inside (ψ : ι → Gt → ℝ) (δ : ι → Dˣ) (t : ι → ℝ) (Z : Set (ι → G)) : Prop :=
  MeasurableSet Z ∧ ∀ g ∈ Z, (∀ b ≠ F.root, 0 < t b) ∧ t ≤ F.thick ψ (onChart δ g)

omit [Fintype ι] in
variable {F} in
theorem Inside.mul (h : F.Inside ψ δ t Z) (η : Dˣ) : F.Inside ψ (δ · * η) t Z := by simpa [Inside, Pi.le_def, thick, onChart, mul_assoc] using h

theorem small_of_charts (k : j.Keeps (piWeight fun b => metric (w b))) (m : s ∈ L.sections j) {U} (d : IsDomain U) {κ : Type} [Finite κ]
    {δ : κ → ι → Dˣ} {Y} {x : κ → ι → ℝ} (c : Charts L.window {h | h F.root ∈ U ∧ ∀ b ≠ F.root, 0 < F.thick ψ h b} δ Y)
    (e : ∀ k, ∀ g ∈ Y k, F.thick ψ (onChart (δ k) g) = x k) (h : ∀ k, Small L.toCuts u (L.only (Y k) (L.app (F.jets w (δ k) (x k)) s)))
    (i : F.Inside ψ ε t Z) : Small L.toCuts u (L.only Z (L.app (F.jets w ε t) s)) := by
  have f := vertexGroup_finite (d.bounded.mul (L.bounded.image ((continuous_apply F.root).comp (isOpenEmbedding_onChart ε).continuous)).inv)
  let A (η : Dˣ) (k : κ) : Set (κ × (ι → Γ)) := {p | p.1 = k ∧ (∀ b, ε b = p.2 b * δ k b * η) ∧ t ≤ x k}
  have a (η) (k) : (A η k).Subsingleton := fun p a q b =>
    Prod.ext (a.1.trans b.1.symm) (funext fun c => by simpa using (a.2.1 c).symm.trans (b.2.1 c))
  refine small_of_cover (f.biUnion fun η _ => Set.finite_iUnion fun k => (a η k).finite) (Y := fun p => p.2 • Y p.1) (fun p => ?_) (fun p a => ?_) i.1 fun g a z => ?_
  · lamination_instances (ι → Hs) (ι → Γ) (ι → G)
    exact (c.measurable _).const_smul _
  · simp only [Set.mem_iUnion] at a
    obtain ⟨η, v, _, rfl, a, l⟩ := a
    rw [Cuts.only_app _ (F.isOper_jets ..), ← Label.act_only_of_mem m _ (c.measurable _) (c.subset _)]
    exact F.small_act k _ v.1 a l (Cuts.only_app (L := L.toCuts) _ (F.isOper_jets ..) s ▸ h p.1)
  obtain ⟨η, v, r⟩ := d.covers (onChart ε g F.root)
  obtain ⟨i, l⟩ := i.2 g z
  have q : F.thick ψ (toGt η * onChart ε g ·) = F.thick ψ (onChart ε g) := by ext; simp [thick, mul_assoc]
  obtain ⟨k, g', y, p⟩ := Set.mem_iUnion.1 ((Set.ext_iff.1 c.union (toGt η * onChart ε g ·)).2 ⟨r, fun b n => q ▸ (i b n).trans_le (l b)⟩)
  have (b : ι) : ∃ γ : Γ, ε b = γ * δ k b * η ∧ γ • g' b = g b := by
    have : toGt (ε b * η⁻¹ * (δ k b)⁻¹) * G.toGt (g' b) = G.toGt (g b) := by
      have := congrFun p b
      simp only [onChart] at this; simp [mul_assoc, this]
    refine ⟨⟨ε b * η⁻¹ * (δ k b)⁻¹, unitAddr_mem_G.1 ?_⟩, by simp, G.isOpenEmbedding_toGt.injective this⟩
    rw [← val_toGt, eq_mul_inv_of_mul_eq this]; exact (g b * (g' b)⁻¹).2
  choose γ u v' using this
  exact ⟨(k, γ), Set.mem_biUnion (x := η) ⟨v, _, subset_closure r, _, Set.inv_mem_inv.2 ⟨g, subset_closure a, rfl⟩, by simp⟩
    (Set.mem_iUnion.2 ⟨k, rfl, u, by rwa [← e k g' y, p, q]⟩), g', y, funext v'⟩

end SteinbergRankThree.Lam.Rooted
