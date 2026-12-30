import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.UpperBound.Spanning
import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.UpperBound.SmallRegion
import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.FundamentalDomain
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Lemmas

noncomputable section

namespace SteinbergRankThree.Lam.Upper

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory Function MulOpposite
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι]
  {L : Label K (ι → Hs) (ι → Γ) (ι → G)} {j : Cocycle σ (ι → Hs) (ι → Γ)} {s : L.Fun} {u : ℝ} {𝕜 : Coef} {Z : Set (ι → G)} {w t t' : ι → ℝ} {o : ι}
  {δ ε : ι → Dˣ} {f g : (ι → Hs) → Cl} {ψ : ι → Gt → ℝ}

theorem isMult_fac (w : ι → ℝ) (m) : IsMult fun i : σ => fac (fun b => expo (w b) i) m :=
  .prod fun b _ => (isFn_slash_one (𝕜 := ⊥) _ b).isMult_pow (.expo _)

theorem isOper_pull (w : ι → ℝ) (m) : IsOper fun i : σ => pull (fun b => expo (w b) i) m := (isFn_pi_smul (𝕜 := ⊥) m).isOper.mul_left (isMult_fac w m)

theorem le_pull {ρ} (h : L.Le s ρ) (k : IsWeight ρ) (w : ι → ℝ) (m : ι → GL (Fin 3) ℚ_[ℓ]) :
    letI τ (i g z) := ‖fac (fun b => expo (w b) i) m z‖₊ * ρ i g (m • z)
    L.Le (L.app (fun i => pull (fun b => expo (w b) i) m) s) τ ∧ IsWeight τ := by
  refine ⟨h.app k (isOper_pull w m) (.of_forall fun 𝕜 R ε p => ?_), (isMult_fac w m).isWeight.mul (k.comp continuous_id measurable_id (isFn_pi_smul (𝕜 := ⊥) m))⟩
  obtain ⟨R', r⟩ := (isFn_pi_smul (𝕜 := ⊥) m).exists_mapsTo R
  exact ⟨R', .of_forall fun i g _ f h z m => le_mul_of_one_le_of_le (one_le_size.2 p.le) ((nnnorm_mul ..).trans_le (mul_le_mul_right (h.2 _ (r m)) _))⟩

variable [DecidableEq ι]

def ord (o : ι) (t : ι → ℝ) (i : σ) : ι → ℕ := update (fun b => expo (t b) i) o 1

omit [Datum] [Fintype ι] in
@[simp] theorem ord_root (o : ι) (t) (i : σ) : ord o t i o = 1 := update_self ..

omit [Datum] [Fintype ι] in
theorem isCount_ord (o : ι) (t b) : IsCount fun i : σ => ord o t i b := by simp only [ord, update_apply]; split_ifs <;> ordinary

def jets (w : ι → ℝ) (o : ι) (δ : ι → Dˣ) (t : ι → ℝ) (i : σ) (f : (ι → Hs) → Cl) : (ι → Hs) → Cl :=
  star (ord o t i) o (pull (fun b => expo (w b) i) (unitMat ∘ δ) f)

theorem exists_leaves (o : ι) : ∃ F : List ι, F.Nodup ∧ ∀ b, b ∈ F ↔ b ≠ o := ⟨_, (Finset.univ.erase o).nodup_toList, by simp⟩

theorem isOper_jets (w) (o : ι) (δ t) : IsOper (jets (σ := σ) w o δ t) :=
  let ⟨F, n, m⟩ := exists_leaves o
  ((isOper_along (isCount_ord o t) o 1 F).congr (B := fun i => star (ord o t i) o) (.of_forall fun i _ f h => by
    simp only [along_eq (m := 1) n m (ord_root o t i) rfl h, Pi.one_apply, one_smul]; rfl)).comp (isOper_pull w _)

theorem isFn_jets (w) (o : ι) (δ t) : ∀ᶠ i : σ in σ.𝒰, ∀ f, IsFn 𝕜 f → IsFn 𝕜 (jets w o δ t i f) := .of_forall fun _ _ h => isFn_star (isFn_pull h _ _) _ _

def rest (w : ι → ℝ) (o : ι) (δ : ι → Dˣ) (t : ι → ℝ) (i : σ) (f : (ι → Hs) → Cl) : (ι → Hs) → Cl :=
  f - pull (fun b => expo (w b) i) (unitMat ∘ δ)⁻¹ (jets w o δ t i f)

theorem isOper_rest (w) (o : ι) (δ t) : IsOper (rest (σ := σ) w o δ t) := IsOper.id.sub ((isOper_pull w _).comp (isOper_jets ..))

theorem flat_rest (h : IsFn 𝕜 f) (w o δ t) (i : σ) : Flat (ord o t i) (unitMat ∘ δ) (rest w o δ t i f) ∧ IsFn 𝕜 (rest w o δ t i f) := by
  have k := isFn_pull h (fun b => expo (w b) i) (unitMat ∘ δ)
  have : Flat (ord o t i) (unitMat ∘ δ) (pull (fun b => expo (w b) i) (unitMat ∘ δ)⁻¹ _) :=
    Flat.subst (f := _ - _) (by simpa using flat_sub_star (ord_root o t i) k) (k.sub (isFn_star k (ord o t i) o)) (isFn_fac _ _)
  rw [pull_sub, pull_pull, mul_inv_cancel, pull_one] at this
  exact ⟨this, h.sub (isFn_pull (isFn_star k _ _) _ _)⟩

theorem app_rest (w o δ t) (s : L.Fun) :
    L.app (rest w o δ t) s = s - L.app (fun i => pull (fun b => expo (w b) i) (unitMat ∘ δ)⁻¹) (L.app (jets w o δ t) s) := by
  refine (LinearMap.congr_fun (Jets.app_sub .id ((isOper_pull w _).comp (isOper_jets w o δ t))) s).trans ?_
  rw [Jets.app_id, Jets.app_comp (isOper_pull w _) (isOper_jets ..)]; rfl

omit [Fintype ι] [DecidableEq ι] in
theorem inv_smul_eq {γ : ι → Γ} {η : Dˣ} (e : ∀ b, ε b = γ b * δ b * η) (z : ι → Hs) :
    γ⁻¹ • z = (unitMat ∘ δ * (fun _ => unitMat η) * (unitMat ∘ ε)⁻¹) • z :=
  funext fun b => by
    simp only [Pi.smul_apply', Γ.smul_eq_unitMat]; congr 1; simp [e, mul_assoc]

theorem jets_act {γ : ι → Γ} {η : Dˣ} (e : ∀ b, ε b = γ b * δ b * η) (l : ∀ b ≠ o, t' b ≤ t b) : L.app (jets w o ε t') (L.act j γ s) =
    L.app (jets w o ε t') (L.act j γ (L.app (fun i => pull (fun b => expo (w b) i) (unitMat ∘ δ)⁻¹) (L.app (jets w o δ t) s))) := by
  replace l : ∀ᶠ i : σ in σ.𝒰, ∀ b, ord o t' i b ≤ ord o t i b := eventually_all.2 fun b => by
    simp only [ord, update_apply]; split_ifs with n; exacts [by simp, scaledExponent_mono (l b n)]
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← app_rest]
  refine Label.app_act_app γ (isOper_jets w o ε t') (isOper_rest w o δ t) (.of_forall fun 𝕜 => l.mono fun i l f g a b => ?_) s
  obtain ⟨p, q⟩ := flat_rest a w o δ t i
  simp only [inv_smul_eq e]
  refine Flat.star (Flat.subst (k := unitMat ∘ ε) (Flat.subst ?_ q b) (b.mul (q.comp (isFn_pi_smul _))) (isFn_fac _ _)) o
  rw [mul_one, inv_mul_cancel_right]; exact p.mono l _

theorem small_act (k : j.Keeps (piWeight fun b => metric (w b))) (γ : ι → Γ) {η : Dˣ} (v : η ∈ vertexGroup) (e : ∀ b, ε b = γ b * δ b * η)
    (l : ∀ b ≠ o, t' b ≤ t b) (h : Small L.toCuts u (L.app (jets w o δ t) s)) : Small L.toCuts u (L.app (jets w o ε t') (L.act j γ s)) := by
  obtain ⟨b, c, h⟩ := h
  obtain ⟨h₁, w₁⟩ := le_pull h (isMetric_stair b).1 w (unitMat ∘ δ)⁻¹
  have h₂ := Label.le_act (j := j) (γ := γ) (ρ' := j.translate γ _) h₁ w₁ fun _ => .of_forall fun _ _ _ _ _ _ => le_rfl
  obtain ⟨h₃, w₃⟩ := le_pull h₂ (w₁.translate j γ) w (unitMat ∘ ε)
  rw [jets_act e l]
  refine small_app (𝕜 := ⊥) (u := fun _ : Unit => u) (fun _ => isOper_pull w (unitMat ∘ ε)) (isOper_jets ..) (fun _ => .of_forall fun _ _ h => isFn_pull h _ _)
    (isFn_jets _ _ _ _) h₂.1 (fun _ => small_of_le h₃ w₃ ((k γ).mono fun i k g z r => ?_)) (.of_forall fun i f a b z r => star_le (isFn_pull a _ _) (b ()) r _ _)
  have q : (unitMat ∘ δ)⁻¹ • γ⁻¹ • (unitMat ∘ ε) • z ∈ region (ι → Hs) 0 := by
    rw [inv_smul_eq e, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]
    exact mem_region_pi.2 fun b => (mem_vertexGroup (mem_region_pi.1 r b)).1 v
  replace k (z) : ‖j γ i z‖₊ * wt (fun b => expo (w b) i) (γ⁻¹ • z) = wt (fun b => expo (w b) i) z := k g z
  have := nnnorm_fac (fun b => expo (w b) i) (unitMat ∘ ε) z
  rw [wt_eq_one r, ← k, ← nnnorm_fac _ (unitMat ∘ δ)⁻¹, wt_eq_one q, mul_one] at this
  refine le_trans ?_ (size_mono c)
  rw [Cocycle.translate, stair_of_mem q, ← mul_assoc ‖j γ i _‖₊, ← mul_assoc, this, one_mul]

def thick (o : ι) (ψ : ι → Gt → ℝ) (h : ι → Gt) (b : ι) : ℝ := ψ b ((h b)⁻¹ * h o)

def Inside (o : ι) (ψ : ι → Gt → ℝ) (δ : ι → Dˣ) (t : ι → ℝ) (Z : Set (ι → G)) : Prop :=
  MeasurableSet Z ∧ ∀ g ∈ Z, ∀ b ≠ o, 0 < t b ∧ t b ≤ thick o ψ (onChart δ g) b

omit [Fintype ι] [DecidableEq ι] in
theorem Inside.mul (h : Inside o ψ δ t Z) (η : Dˣ) : Inside o ψ (δ · * η) t Z := by simpa [Inside, thick, onChart, mul_assoc] using h

theorem small_of_charts (k : j.Keeps (piWeight fun b => metric (w b))) (m : s ∈ L.sections j) {F} (d : IsDomain F) {κ : Type} [Finite κ]
    {δ : κ → ι → Dˣ} {Y} {x : κ → ι → ℝ} (c : Charts L.window {h | h o ∈ F ∧ ∀ b ≠ o, 0 < thick o ψ h b} δ Y)
    (e : ∀ k, ∀ g ∈ Y k, thick o ψ (onChart (δ k) g) = x k) (h : ∀ k, Small L.toCuts u (L.only (Y k) (L.app (jets w o (δ k) (x k)) s)))
    (i : Inside o ψ ε t Z) : Small L.toCuts u (L.only Z (L.app (jets w o ε t) s)) := by
  have f := vertexGroup_finite (d.bounded.mul (L.bounded.image ((continuous_apply o).comp (isOpenEmbedding_onChart ε).continuous)).inv)
  let A (η : Dˣ) (k : κ) : Set (κ × (ι → Γ)) := {p | p.1 = k ∧ (∀ b, ε b = p.2 b * δ k b * η) ∧ ∀ b ≠ o, t b ≤ x k b}
  have a (η) (k) : (A η k).Subsingleton := fun p a q b =>
    Prod.ext (a.1.trans b.1.symm) (funext fun c => by simpa using (a.2.1 c).symm.trans (b.2.1 c))
  refine small_of_cover (f.biUnion fun η _ => Set.finite_iUnion fun k => (a η k).finite) (Y := fun p => p.2 • Y p.1) (fun p => ?_) (fun p a => ?_) i.1 fun g a z => ?_
  · lamination_instances (ι → Hs) (ι → Γ) (ι → G)
    exact (c.measurable _).const_smul _
  · simp only [Set.mem_iUnion] at a
    obtain ⟨η, v, _, rfl, a, l⟩ := a
    rw [Cuts.only_app _ (isOper_jets ..), ← Label.act_only_of_mem m _ (c.measurable _) (c.subset _)]
    exact small_act k _ v.1 a l (Cuts.only_app (L := L.toCuts) _ (isOper_jets ..) s ▸ h p.1)
  obtain ⟨η, v, r⟩ := d.covers (onChart ε g o)
  have q : thick o ψ (toGt η * onChart ε g ·) = thick o ψ (onChart ε g) := by ext; simp [thick, mul_assoc]
  obtain ⟨k, g', y, p⟩ := Set.mem_iUnion.1 ((Set.ext_iff.1 c.union (toGt η * onChart ε g ·)).2 ⟨r, fun b n => q ▸ (i.2 g z b n).1.trans_le (i.2 g z b n).2⟩)
  have (b : ι) : ∃ γ : Γ, ε b = γ * δ k b * η ∧ γ • g' b = g b := by
    have : toGt (ε b * η⁻¹ * (δ k b)⁻¹) * G.toGt (g' b) = G.toGt (g b) := by
      have := congrFun p b
      simp only [onChart] at this; simp [mul_assoc, this]
    refine ⟨⟨ε b * η⁻¹ * (δ k b)⁻¹, unitAddr_mem_G.1 ?_⟩, by simp, G.isOpenEmbedding_toGt.injective this⟩
    rw [← val_toGt, eq_mul_inv_of_mul_eq this]; exact (g b * (g' b)⁻¹).2
  choose γ u v' using this
  exact ⟨(k, γ), Set.mem_biUnion (x := η) ⟨v, _, subset_closure r, _, Set.inv_mem_inv.2 ⟨g, subset_closure a, rfl⟩, by simp⟩
    (Set.mem_iUnion.2 ⟨k, rfl, u, fun b n => by rw [← e k g' y, p, q]; exact (i.2 g z b n).2⟩), g', y, funext v'⟩

end SteinbergRankThree.Lam.Upper
