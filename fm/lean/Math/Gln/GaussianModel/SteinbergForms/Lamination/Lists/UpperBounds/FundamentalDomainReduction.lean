import Gln.GaussianModel.SteinbergForms.Lamination.Lists.UpperBounds.StarSpanningSets
import Gln.GaussianModel.SteinbergForms.Lamination.Lists.FundamentalDomain
import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.UpperBound.SmallRegion
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Lemmas

noncomputable section

namespace SteinbergForms.Lam.Lists

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Upper Filter MeasureTheory Function MulOpposite
open SteinbergRankThree (AdicField)
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι]
  {L : Label K (ι → Hs₂) (ι → Γ) (ι → LeafGroup)} {j : Cocycle σ (ι → Hs₂) (ι → Γ)} {s : L.Fun} {u : ℝ} {𝕜 : Coef} {Z : Set (ι → LeafGroup)} {w : ι → Width}
  {t t' : ι → Finset Width} {o : ι}
  {δ ε : ι → D'ˣ} {f g : (ι → Hs₂) → Cl} {ψ : ι → Gd → Finset Width}

theorem le_pull {ρ} (h : L.Le s ρ) (k : IsWeight ρ) (w : ι → Width) (m : ι → LocalGL₂) :
    letI τ (i g z) := ‖fac (widthExponents w i) m z‖₊ * ρ i g (m • z)
    L.Le (L.app (fun i => pull (widthExponents w i) m) s) τ ∧ IsWeight τ := by
  refine ⟨h.app k (isOper_pull w m) (.of_forall fun 𝕜 R ε p => ?_), (isMult_fac w m).isWeight.mul (k.comp continuous_id measurable_id (isFn_pi_smul (𝕜 := ⊥) m))⟩
  obtain ⟨R', r⟩ := (isFn_pi_smul (𝕜 := ⊥) m).exists_mapsTo R
  exact ⟨R', .of_forall fun i g _ f h z m => le_mul_of_one_le_of_le (one_le_size.2 p.le) ((nnnorm_mul ..).trans_le (mul_le_mul_right (h.2 _ (r m)) _))⟩

variable [DecidableEq ι]

def ord (o : ι) (t : ι → Finset Width) (i : σ) : Finset (Var (ι → Hs₂) →₀ ℕ) := piJets fun b => if b = o then {0} else staircaseJets m (t b) i

theorem mem_ord {i : σ} {d} : d ∈ ord o t i ↔ d.split o = 0 ∧ ∀ b ≠ o, d.split b ∈ staircaseJets m (t b) i :=
  mem_piJets.trans ⟨fun h => ⟨by simpa using h o, fun b n => by simpa [n] using h b⟩, fun h b => by split_ifs with n; exacts [by rw [n, h.1]; simp, h.2 b n]⟩

theorem isRooted_ord (o : ι) (t) (i : σ) : IsRooted o (ord o t i) := by
  refine ⟨fun d h c l => ?_, fun _ h => (mem_ord.1 h).1⟩
  rw [mem_ord] at h ⊢
  refine ⟨Finsupp.ext fun v => ?_, fun b n => staircaseJets_lower (h.2 b n) (l b)⟩
  have : orders (c.split o) v.1 = 0 := Nat.le_zero.1 ((l o v.1).trans (by simp [orders, h.1, Finsupp.degree_eq_sum, Finsupp.split_apply]))
  exact (Finsupp.split_apply ..).symm.trans congr($((Finsupp.degree_eq_zero_iff _).1 this) v.2)

theorem isShort_ord (o : ι) (t) : IsShort (ord (σ := σ) o t) := .pi fun b => by
  split_ifs; exacts [⟨_, .const 0, by simp⟩, (isShape_stair 𝔾 (t b)).1]

def jets (w : ι → Width) (o : ι) (δ : ι → D'ˣ) (t : ι → Finset Width) (i : σ) (f : (ι → Hs₂) → Cl) : (ι → Hs₂) → Cl :=
  star (ord o t i) o (pull (widthExponents w i) (unitMat ∘ δ) f)

theorem isOper_jets (w) (o : ι) (δ t) : IsOper (jets (σ := σ) w o δ t) :=
  ((isShort_ord o t).isOper (𝕜 := ⊥) (isFn_pi fun _ => isFn_apply o)).comp (isOper_pull w _)

theorem isFn_jets (w) (o : ι) (δ t) : ∀ᶠ i : σ in σ.𝒰, ∀ f, IsFn 𝕜 f → IsFn 𝕜 (jets w o δ t i f) := .of_forall fun _ _ h => isFn_star (isFn_pull h _ _) _ _

def rest (w : ι → Width) (o : ι) (δ : ι → D'ˣ) (t : ι → Finset Width) (i : σ) (f : (ι → Hs₂) → Cl) : (ι → Hs₂) → Cl :=
  f - pull (widthExponents w i) (unitMat ∘ δ)⁻¹ (jets w o δ t i f)

theorem isOper_rest (w) (o : ι) (δ t) : IsOper (rest (σ := σ) w o δ t) := IsOper.id.sub ((isOper_pull w _).comp (isOper_jets ..))

theorem flat_rest (h : IsFn 𝕜 f) (w o δ t) (i : σ) : Flat (ord o t i) (unitMat ∘ δ) (rest w o δ t i f) ∧ IsFn 𝕜 (rest w o δ t i f) := by
  have k := isFn_pull h (widthExponents w i) (unitMat ∘ δ)
  have : Flat (ord o t i) (unitMat ∘ δ) (pull (widthExponents w i) (unitMat ∘ δ)⁻¹ _) :=
    Flat.subst (f := _ - _) (isRooted_ord o t i).1 (by simpa using flat_sub_star (isRooted_ord o t i) k) (k.sub (isFn_star k (ord o t i) o)) (isFn_fac _ _)
  rw [pull_sub, pull_pull, mul_inv_cancel, pull_one] at this
  exact ⟨this, h.sub (isFn_pull (isFn_star k _ _) _ _)⟩

theorem app_rest (w o δ t) (s : L.Fun) :
    L.app (rest w o δ t) s = s - L.app (fun i => pull (widthExponents w i) (unitMat ∘ δ)⁻¹) (L.app (jets w o δ t) s) := by
  refine (LinearMap.congr_fun (Jets.app_sub .id ((isOper_pull w _).comp (isOper_jets w o δ t))) s).trans ?_
  rw [Jets.app_id, Jets.app_comp (isOper_pull w _) (isOper_jets ..)]; rfl

omit [Fintype ι] [DecidableEq ι] in
theorem inv_smul_eq {γ : ι → Γ} {η : D'ˣ} (e : ∀ b, ε b = γ b * δ b * η) (z : ι → Hs₂) :
    γ⁻¹ • z = (unitMat ∘ δ * (fun _ => unitMat η) * (unitMat ∘ ε)⁻¹) • z :=
  funext fun b => by
    simp only [Pi.smul_apply', smul_eq_unitMat]; congr 1; simp [e, mul_assoc]

theorem jets_act {γ : ι → Γ} {η : D'ˣ} (e : ∀ b, ε b = γ b * δ b * η) (l : ∀ b ≠ o, Below (t' b) (t b)) : L.app (jets w o ε t') (L.act j γ s) =
    L.app (jets w o ε t') (L.act j γ (L.app (fun i => pull (widthExponents w i) (unitMat ∘ δ)⁻¹) (L.app (jets w o δ t) s))) := by
  replace l : ∀ᶠ i : σ in σ.𝒰, ord o t' i ⊆ ord o t i := (eventually_all.2 fun b => eventually_imp_distrib_left.2 fun n => (l b n).jets (σ := σ) m).mono
    fun i l d h => mem_ord.2 ((mem_ord.1 h).imp_right fun h b n => l b n (h b n))
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← app_rest]
  refine Label.app_act_app γ (isOper_jets w o ε t') (isOper_rest w o δ t) (.of_forall fun 𝕜 => l.mono fun i l f g a b => ?_) s
  obtain ⟨p, q⟩ := flat_rest a w o δ t i
  simp only [inv_smul_eq e]
  refine Flat.star (Flat.subst (k := unitMat ∘ ε) (isRooted_ord o t' i).1 (Flat.subst (isRooted_ord o t' i).1 ?_ q b)
    (b.mul (q.comp (isFn_pi_smul _))) (isFn_fac _ _)) o
  rw [mul_one, inv_mul_cancel_right]; exact p.mono l _

theorem small_act (k : j.Keeps (piWeight fun b => metric (w b))) (γ : ι → Γ) {η : D'ˣ} (v : η ∈ vertexGroup) (e : ∀ b, ε b = γ b * δ b * η)
    (l : ∀ b ≠ o, Below (t' b) (t b)) (h : Small L.toCuts u (L.app (jets w o δ t) s)) : Small L.toCuts u (L.app (jets w o ε t') (L.act j γ s)) := by
  obtain ⟨b, c, h⟩ := h
  obtain ⟨h₁, w₁⟩ := le_pull h (isMetric_stair b).1 w (unitMat ∘ δ)⁻¹
  have h₂ := Label.le_act (j := j) (γ := γ) (ρ' := j.translate γ _) h₁ w₁ fun _ => .of_forall fun _ _ _ _ _ _ => le_rfl
  obtain ⟨h₃, w₃⟩ := le_pull h₂ (w₁.translate j γ) w (unitMat ∘ ε)
  rw [jets_act e l]
  refine small_app (𝕜 := ⊥) (u := fun _ : Unit => u) (fun _ => isOper_pull w (unitMat ∘ ε)) (isOper_jets ..) (fun _ => .of_forall fun _ _ h => isFn_pull h _ _)
    (isFn_jets _ _ _ _) h₂.1 (fun _ => small_of_le h₃ w₃ ((k γ).mono fun i k g z r => ?_)) (.of_forall fun i f a b z r => star_le (isFn_pull a _ _) (b ()) r _ _)
  have q : (unitMat ∘ δ)⁻¹ • γ⁻¹ • (unitMat ∘ ε) • z ∈ region (ι → Hs₂) 0 := by
    rw [inv_smul_eq e, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]
    exact mem_region_pi.2 fun b => (mem_vertexGroup (mem_region_pi.1 r b)).1 v
  replace k (z) : ‖j γ i z‖₊ * wt (widthExponents w i) (γ⁻¹ • z) = wt (widthExponents w i) z := k g z
  have := nnnorm_fac (widthExponents w i) (unitMat ∘ ε) z
  rw [wt_eq_one r, ← k, ← nnnorm_fac _ (unitMat ∘ δ)⁻¹, wt_eq_one q, mul_one] at this
  refine le_trans ?_ (size_mono c)
  rw [Cocycle.translate, stair_of_mem q, ← mul_assoc ‖j γ i _‖₊, ← mul_assoc, this, one_mul]

def thick (o : ι) (ψ : ι → Gd → Finset Width) (h : ι → Gd) (b : ι) : Finset Width := ψ b ((h b)⁻¹ * h o)

def Inside (o : ι) (ψ : ι → Gd → Finset Width) (δ : ι → D'ˣ) (t : ι → Finset Width) (Z : Set (ι → LeafGroup)) : Prop :=
  MeasurableSet Z ∧ ∀ g ∈ Z, ∀ b ≠ o, (t b).Nonempty ∧ Below (t b) (thick o ψ (onChart δ g) b)

omit [Fintype ι] [DecidableEq ι] in
theorem Inside.mul (h : Inside o ψ δ t Z) (η : D'ˣ) : Inside o ψ (δ · * η) t Z := by simpa [Inside, thick, onChart, mul_assoc] using h

theorem small_of_charts (k : j.Keeps (piWeight fun b => metric (w b))) (m : s ∈ L.sections j) {F} (d : IsDomain F) {κ : Type} [Finite κ]
    {δ : κ → ι → D'ˣ} {Y} {x : κ → ι → Finset Width} (c : Charts L.window {h | h o ∈ F ∧ ∀ b ≠ o, (thick o ψ h b).Nonempty} δ Y)
    (e : ∀ k, ∀ g ∈ Y k, thick o ψ (onChart (δ k) g) = x k) (h : ∀ k, Small L.toCuts u (L.only (Y k) (L.app (jets w o (δ k) (x k)) s)))
    (i : Inside o ψ ε t Z) : Small L.toCuts u (L.only Z (L.app (jets w o ε t) s)) := by
  have f := vertexGroup_finite (d.bounded.mul (L.bounded.image ((continuous_apply o).comp (isOpenEmbedding_onChart ε).continuous)).inv)
  let A (η : D'ˣ) (k : κ) : Set (κ × (ι → Γ)) := {p | p.1 = k ∧ (∀ b, ε b = p.2 b * δ k b * η) ∧ ∀ b ≠ o, Below (t b) (x k b)}
  have a (η) (k) : (A η k).Subsingleton := fun p a q b =>
    Prod.ext (a.1.trans b.1.symm) (funext fun c => by simpa using (a.2.1 c).symm.trans (b.2.1 c))
  refine small_of_cover (f.biUnion fun η _ => Set.finite_iUnion fun k => (a η k).finite) (Y := fun p => p.2 • Y p.1) (fun p => ?_) (fun p a => ?_) i.1 fun g a z => ?_
  · lamination_instances (ι → Hs₂) (ι → Γ) (ι → LeafGroup)
    exact (c.measurable _).const_smul _
  · simp only [Set.mem_iUnion] at a
    obtain ⟨η, v, _, rfl, a, l⟩ := a
    rw [Cuts.only_app _ (isOper_jets ..), ← Label.act_only_of_mem m _ (c.measurable _) (c.subset _)]
    exact small_act k _ v.1 a l (Cuts.only_app (L := L.toCuts) _ (isOper_jets ..) s ▸ h p.1)
  obtain ⟨η, v, r⟩ := d.covers (onChart ε g o)
  have q : thick o ψ (toTranslationGroup η * onChart ε g ·) = thick o ψ (onChart ε g) := by ext; simp [thick, mul_assoc]
  obtain ⟨k, g', y, p⟩ := Set.mem_iUnion.1 ((Set.ext_iff.1 c.union (toTranslationGroup η * onChart ε g ·)).2 ⟨r, fun b n => q ▸ (i.2 g z b n).2.nonempty (i.2 g z b n).1⟩)
  have (b : ι) : ∃ γ : Γ, ε b = γ * δ k b * η ∧ γ • g' b = g b := by
    have : toTranslationGroup (ε b * η⁻¹ * (δ k b)⁻¹) * LeafGroup.toTranslationGroup (g' b) = LeafGroup.toTranslationGroup (g b) := by
      have := congrFun p b
      simp only [onChart] at this; simp [mul_assoc, this]
    obtain ⟨γ, x, y⟩ := exists_gamma ((eq_mul_inv_of_mul_eq this).trans (map_mul_inv ..).symm)
    exact ⟨γ, by simp [x], by simp [smul_G, y]⟩
  choose γ u v' using this
  exact ⟨(k, γ), Set.mem_biUnion (x := η) ⟨v, _, subset_closure r, _, Set.inv_mem_inv.2 ⟨g, subset_closure a, rfl⟩, by simp⟩
    (Set.mem_iUnion.2 ⟨k, rfl, u, fun b n => by rw [← e k g' y, p, q]; exact (i.2 g z b n).2⟩), g', y, funext v'⟩

end SteinbergForms.Lam.Lists
