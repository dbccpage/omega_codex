import Gln.Reciprocity.FontaineMazur.Ground.Limit.Scales

noncomputable section

open Filter Topology

namespace FontaineMazurTheory.Scales.DepthLimit

variable {ι : Type} {c : Scales ι} {Λ : ι → DepthSpace} {Λ₀ Λ' : DepthSpace}

section

variable (D : c.DepthLimit Λ Λ')

def limDepth (δ : ∀ i, Λ i) : Λ' := Classical.epsilon (D.Lim δ)

theorem lim_of_norm_le {δ : ∀ i, Λ i} {C : ℝ} (h : ∀ᶠ i in c.filter, ‖δ i‖ ≤ C * c.factor i) :
    D.Lim δ (D.limDepth δ) :=
  Classical.epsilon_spec (p := D.Lim δ) (D.exists_lim h)

theorem lim_of_tendsto_size {δ : ∀ i, Λ i} {a : ℝ} (nonneg : ∀ᶠ i in c.filter, 0 ≤ δ i)
    (h : Tendsto (fun i => size (δ i) / c.factor i) c.filter (𝓝 a)) :
    D.Lim δ (D.limDepth δ) := D.lim_of_norm_le (C := a + 1) <| by
  filter_upwards [nonneg, eventually_le_of_tendsto_div h (lt_add_one a)] with i h₁ h₂
  rwa [norm_eq_size h₁]

namespace Lim

variable {D} {δ η : ∀ i, Λ i} {δ' η' : Λ'}

protected theorem add (h : D.Lim δ δ') (k : D.Lim η η') :
    D.Lim (fun i => δ i + η i) (δ' + η') := D.add h k

protected theorem smul (h : D.Lim δ δ') (a : ℝ) : D.Lim (fun i => a • δ i) (a • δ') :=
  D.smul a h

protected theorem inf (h : D.Lim δ δ') (k : D.Lim η η') :
    D.Lim (fun i => δ i ⊓ η i) (δ' ⊓ η') := D.inf h k

theorem tendsto_size (h : D.Lim δ δ') :
    Tendsto (fun i => size (δ i) / c.factor i) c.filter (𝓝 (size δ')) :=
  D.tendsto_size h

protected theorem zero : D.Lim (fun i => (0 : Λ i)) 0 := by
  obtain ⟨δ, h⟩ := D.exists_family (0 : Λ')
  simpa using h.smul 0

protected theorem neg (h : D.Lim δ δ') : D.Lim (fun i => -δ i) (-δ') := by
  simpa using h.smul (-1)

protected theorem sub (h : D.Lim δ δ') (k : D.Lim η η') :
    D.Lim (fun i => δ i - η i) (δ' - η') := by
  simpa only [sub_eq_add_neg] using h.add k.neg

protected theorem sup (h : D.Lim δ δ') (k : D.Lim η η') :
    D.Lim (fun i => δ i ⊔ η i) (δ' ⊔ η') := by
  simpa only [neg_inf, neg_neg] using (h.neg.inf k.neg).neg

protected theorem abs (h : D.Lim δ δ') : D.Lim (fun i => |δ i|) |δ'| := h.sup h.neg

protected theorem sum {κ : Type*} (s : Finset κ) {δ : κ → ∀ i, Λ i} {δ' : κ → Λ'}
    (h : ∀ k ∈ s, D.Lim (δ k) (δ' k)) :
    D.Lim (fun i => ∑ k ∈ s, δ k i) (∑ k ∈ s, δ' k) := by
  induction s using Finset.cons_induction with
  | empty => exact .zero
  | cons k s _ ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.sum_cons] using h.1.add (ih h.2)

theorem tendsto_norm (h : D.Lim δ δ') :
    Tendsto (fun i => ‖δ i‖ / c.factor i) c.filter (𝓝 ‖δ'‖) := by
  simpa only [norm_eq_size_abs] using h.abs.tendsto_size

theorem norm_le (h : D.Lim δ δ') : ∀ᶠ i in c.filter, ‖δ i‖ ≤ (‖δ'‖ + 1) * c.factor i :=
  eventually_le_of_tendsto_div h.tendsto_norm (lt_add_one _)

theorem eq_of_tendsto (h : D.Lim δ δ') (k : D.Lim η η')
    (near : Tendsto (fun i => ‖δ i - η i‖ / c.factor i) c.filter (𝓝 0)) : δ' = η' :=
  norm_sub_eq_zero_iff.1 (tendsto_nhds_unique (h.sub k).tendsto_norm near)

theorem unique (h : D.Lim δ δ') (k : D.Lim δ η') : δ' = η' := h.eq_of_tendsto k (by simp)

theorem limDepth_eq (h : D.Lim δ δ') : D.limDepth δ = δ' :=
  (D.lim_of_norm_le h.norm_le).unique h

theorem of_near (h : D.Lim δ δ')
    (near : Tendsto (fun i => ‖δ i - η i‖ / c.factor i) c.filter (𝓝 0)) : D.Lim η δ' := by
  have k := h.sub (D.lim_of_norm_le (eventually_le_of_tendsto_div near one_pos))
  simp only [sub_sub_cancel] at k
  rwa [← h.eq_of_tendsto k near] at k

protected theorem congr (h : D.Lim δ δ') (eq : ∀ᶠ i in c.filter, δ i = η i) :
    D.Lim η δ' := h.of_near (tendsto_const_nhds.congr' (eq.mono fun i eq => by simp [eq]))

protected theorem le (h : D.Lim δ δ') (k : D.Lim η η')
    (le : ∀ᶠ i in c.filter, δ i ≤ η i) : δ' ≤ η' :=
  inf_eq_left.1 (((h.inf k).congr (le.mono fun _ => inf_eq_left.2)).unique h)

theorem nonneg (h : D.Lim δ δ') (le : ∀ᶠ i in c.filter, 0 ≤ δ i) : 0 ≤ δ' :=
  Lim.zero.le h le

theorem smul_of_tendsto (h : D.Lim δ δ') {a : ι → ℝ} {a' : ℝ}
    (ha : Tendsto a c.filter (𝓝 a')) : D.Lim (fun i => a i • δ i) (a' • δ') :=
  (h.smul a').of_near <| by
    simpa [← sub_smul, norm_smul, mul_div_assoc] using (ha.const_sub a').norm.mul h.tendsto_norm

end Lim

theorem exists_family_nonneg {δ' : Λ'} (h : 0 ≤ δ') :
    ∃ δ, D.Lim δ δ' ∧ ∀ i, 0 ≤ δ i := by
  obtain ⟨δ, k⟩ := D.exists_family δ'
  exact ⟨_, abs_of_nonneg h ▸ k.abs, fun i => abs_nonneg _⟩

variable {D} in
theorem Lim.exists_le {δ : ∀ i, Λ i} {δ' η' : Λ'} (h : D.Lim δ δ')
    (nonneg : ∀ i, 0 ≤ δ i) (h₀ : 0 ≤ η') (le : η' ≤ δ') :
    ∃ η, D.Lim η η' ∧ ∀ i, 0 ≤ η i ∧ η i ≤ δ i := by
  obtain ⟨η, k, pos⟩ := D.exists_family_nonneg h₀
  exact ⟨_, inf_eq_left.2 le ▸ k.inf h, fun i => ⟨le_inf (pos i) (nonneg i), inf_le_right⟩⟩

variable (φ : ∀ i, DepthHom Λ₀ (Λ i))

theorem lim_factor_smul (δ : Λ₀) :
    D.Lim (fun i => c.factor i • φ i δ) (D.limDepth fun i => c.factor i • φ i δ) :=
  D.lim_of_norm_le (C := ‖δ‖) <| .of_forall fun i => by
    rw [norm_smul, Real.norm_of_nonneg (c.factor_pos i).le, mul_comm, norm_eq_size_abs, abs, ← _root_.map_neg,
      ← SupHomClass.map_sup, DepthHom.size_map, norm_eq_size_abs, abs]

def homOf : DepthHom Λ₀ Λ' where
  toFun δ := D.limDepth fun i => c.factor i • φ i δ
  map_add' δ η := by
    simpa only [map_add, smul_add] using
      ((D.lim_factor_smul φ δ).add (D.lim_factor_smul φ η)).limDepth_eq
  map_smul' a δ := by
    simpa only [map_smul, smul_comm a, RingHom.id_apply] using ((D.lim_factor_smul φ δ).smul a).limDepth_eq
  map_inf' δ η := (((D.lim_factor_smul φ δ).inf (D.lim_factor_smul φ η)).congr <| .of_forall fun i => by
    rw [InfHomClass.map_inf]; exact ((OrderIso.smulRight (c.factor_pos i)).map_inf _ _).symm).limDepth_eq
  size_map' δ := eq_of_tendsto_div (D.lim_factor_smul φ δ).tendsto_size <| .of_forall fun i => by
    rw [size_smul, DepthHom.size_map, mul_comm]

theorem lim_homOf (δ : Λ₀) : D.Lim (fun i => c.factor i • φ i δ) (D.homOf φ δ) := D.lim_factor_smul φ δ

theorem lim_smul_homOf (s : ℝ) (δ : Λ₀) : D.Lim (fun i => (s * c.factor i) • φ i δ) (s • D.homOf φ δ) := by
  simpa only [smul_smul] using (D.lim_homOf φ δ).smul s

theorem eq_homOf {φ : ∀ i, DepthHom Λ₀ (Λ i)} {ψ : DepthHom Λ₀ Λ'}
    (h : ∀ δ, D.Lim (fun i => c.factor i • φ i δ) (ψ δ)) : ψ = D.homOf φ :=
  DFunLike.ext _ _ fun δ => (h δ).unique (D.lim_homOf φ δ)

end

variable (D : c.DepthLimit (fun _ => Λ₀) Λ')

def hom : DepthHom Λ₀ Λ' := D.homOf fun _ => .id Λ₀

theorem lim_hom (δ : Λ₀) : D.Lim (fun i => c.factor i • δ) (D.hom δ) := D.lim_homOf (fun _ => .id Λ₀) δ

theorem lim_smul_hom (s : ℝ) (δ : Λ₀) : D.Lim (fun i => (s * c.factor i) • δ) (s • D.hom δ) :=
  D.lim_smul_homOf (fun _ => .id Λ₀) s δ

theorem lim_const (one : ∀ i, c.factor i = 1) (δ : Λ₀) : D.Lim (fun _ => δ) (D.hom δ) := by
  simpa [one] using D.lim_hom δ

theorem lim_const_zero [c.IsFar] (δ : Λ₀) : D.Lim (fun _ => δ) 0 :=
  Lim.zero.of_near (c.tendsto_const_div _)

end FontaineMazurTheory.Scales.DepthLimit
