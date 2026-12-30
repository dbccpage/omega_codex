import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.FlowNearlyConstant
import Gln.GaussianModel.SteinbergForms.Variety.Extension.Embeddings
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Sums

noncomputable section

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Cell
open SteinbergRankThree.Equations (exists_copy excess_top_sum_eq_mul)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} in
theorem Variety.Var.plateau_translate (v : S.Var) {Y A : Ω.Sub Unit} {t : Width} {c : ℝ} (p : t.Pos) (y : v.field Y) (a : v.field A) (g : G)
    (h : ∀ᶠ E in G.plateau t, v.acts E Y A ≤ c) : ∀ᶠ E in G.plateau t, v.acts E (v.act g Y) (v.act g A) ≤ c := by
  obtain ⟨τ, s, k⟩ : ∃ τ : Scaling G, τ.scale = 1 ∧ ∀ ψ, g • τ.app ψ = ψ.about g :=
    ⟨⟨1, ⟨MulAut.conj g⁻¹, (by fun_prop : Continuous (g⁻¹ * · * g⁻¹⁻¹)), (by fun_prop : Continuous (g⁻¹⁻¹ * · * g⁻¹))⟩, by simp,
      (measurePreserving_mul_right volume g⁻¹⁻¹).comp (measurePreserving_mul_left volume g⁻¹)⟩, rfl, fun ψ => by
        ext u a; rw [mem_translate, Scaling.mem_app, mem_about, div_one]; exact iff_of_eq (congrArg (fun u => (u, a) ∈ ψ) (show g⁻¹⁻¹ * _ * g⁻¹ = _ by simp))⟩
  have l := τ⁻¹.tendsto_app_plateau (t := t)
  rw [Scaling.inv_scale, s, inv_one, one_mul] at l
  filter_upwards [l.eventually (h.and (S.plateau_isCell p)), S.plateau_isCell p] with E ⟨h, e⟩ e'
  obtain ⟨E, rfl⟩ := τ.app_bijective.2 E
  rw [← Scaling.mul_app, inv_mul_cancel, Scaling.one_app] at h e
  obtain ⟨T, m, f, d, o⟩ := v.exists_frame_acts e a Y
  have m' := v.translate_mem m g
  have f' : S.Fits (T.translate g) (τ.app E) := ⟨v.subset m', e'.1, by simpa [s] using f.3⟩
  have n := v.const_le (v.const_space m)
  rw [v.acts_eq m f d o, pow_unit, ← (v.act g).exc_apply_apply (v.field.inf y n) (v.field_jets m f d), PHom.map_inf _ y n, v.act_const g (v.const_space m),
    v.emb_jets m f (v.act g).toPartialRankEmbedding τ m' f' (fun ψ => by simpa [k, T.K_smul] using v.act_K g m ψ) (fun c => (v.act_const g c).symm ▸ c) (v.dom_act (T := T) · g) d] at h
  simpa [v.acts_eq m' f' (v.dom_act d g) ((v.act g).on y o), s] using h

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} {ψ χ : Cell G} {Z : Set Site} {t : Width} {ε : ℝ}

variable (Fn) in
structure Thick.Eqn where
  Y : Fn.Sub Unit
  A : Fn.Sub Unit
  pos : 0 < exc ⊤ A

@[simps] def Thick.Eqn.map (q : Eqn Fn) (j : SitedFieldEmbedding Fn Fn) : Eqn Fn := ⟨j q.Y, j q.A, (excess_top_embedding j _).symm ▸ q.pos⟩

namespace Functions.Realisation

open Thick

variable (ρ : 𝓕.Realisation) (q r : Eqn Fn)

def size (ψ : Cell G) : ℝ := ψ.area * ρ.v.acts ψ (ρ.emb q.Y) (ρ.emb q.A) / exc ⊤ q.A

def Implies : Prop := ∀ ⦃χ ψ : Cell G⦄, ψ.supp ⊆ ρ.S.nhd → χ ≤ ψ → ρ.size r ψ - ρ.size r χ ≤ ρ.size q ψ - ρ.size q χ

@[simp] theorem size_zero : ρ.size q 0 = 0 := by simp [size]

theorem size_le_iff (e : ρ.S.IsCell ψ) : ρ.size q ψ ≤ ε * ψ.area ↔ ρ.v.acts ψ (ρ.emb q.Y) (ρ.emb q.A) ≤ ε * exc ⊤ q.A := by
  rw [size, div_le_iff₀ q.pos, mul_comm ε, mul_assoc, mul_le_mul_iff_right₀ e.pos]

theorem size_mono (s : ψ.supp ⊆ ρ.S.nhd) (l : χ ≤ ψ) : ρ.size q χ ≤ ρ.size q ψ ∧ ρ.size q ψ ≤ ρ.size q χ + (ψ.area - χ.area) := by
  obtain rfl | z := eq_or_ne ψ 0
  · simp [le_zero.1 l]
  refine ⟨div_le_div_of_nonneg_right (ρ.v.area_mul_acts_mono ⟨s, z⟩ (ρ.mem _) l _) q.pos.le, ?_⟩
  rw [size, size, div_add' _ _ _ q.pos.ne', div_le_div_iff_of_pos_right q.pos, ← excess_top_embedding ρ.emb]
  exact ρ.v.area_mul_acts_le ⟨s, z⟩ (ρ.mem _) l (Class.top _) le_top

theorem size_sup (s : ψ.supp ⊆ ρ.S.nhd) (s' : χ.supp ⊆ ρ.S.nhd) (d : Disjoint ψ χ) : ρ.size q (ψ ⊔ χ) = ρ.size q ψ + ρ.size q χ := by
  simp only [size, ρ.v.area_mul_acts_add s s' d (ρ.mem _), add_div]

theorem plateau_size_le (p : t.Pos) : (∀ᶠ ψ in G.plateau t, ρ.size q ψ ≤ ε * ψ.area) ↔ ∀ᶠ ψ in G.plateau t, ρ.v.acts ψ (ρ.emb q.Y) (ρ.emb q.A) ≤ ε * exc ⊤ q.A :=
  eventually_congr ((ρ.S.plateau_isCell p).mono fun _ => ρ.size_le_iff q)

variable {ρ q r}

theorem Implies.le (h : ρ.Implies q r) (s : ψ.supp ⊆ ρ.S.nhd) : ρ.size r ψ ≤ ρ.size q ψ := by simpa using h s ψ.zero_le

end Functions.Realisation

namespace Thick.Eqn

variable (𝓕) in
structure IsSum (q q' r : Eqn Fn) : Prop where
  le (ρ : 𝓕.Realisation) {ψ : Cell G} : ψ.supp ⊆ ρ.S.nhd → ρ.size r ψ ≤ ρ.size q ψ + ρ.size q' ψ
  left (ρ : 𝓕.Realisation) : ρ.Implies r q
  right (ρ : 𝓕.Realisation) : ρ.Implies r q'

variable (𝓕) (q q' : Eqn Fn)

theorem exists_sum_on {g} (y : On Z q.Y) (a : On Z q.A) (y' : On Zᶜ (perm g q'.Y)) (a' : On Zᶜ (perm g q'.A)) :
    ∃ r, IsSum 𝓕 q q' r ∧ r.Y = q.Y ⊔ perm g q'.Y ∧ r.A = q.A ⊔ perm g q'.A := by
  have top : exc ⊤ (perm g q'.A) = exc ⊤ q'.A := by simp [exc]
  have p := (mul_pos q.pos (top ▸ q'.pos)).trans_eq (excess_top_sum_eq_mul a a').symm
  have one (ρ : 𝓕.Realisation) {ψ : Cell G} (s : ψ.supp ⊆ ρ.S.nhd) : ρ.size q ψ = ρ.size ⟨q.Y, _, p⟩ ψ ∧ ρ.size q' ψ = ρ.size ⟨perm g q'.Y, _, p⟩ ψ := by
    obtain rfl | z := eq_or_ne ψ 0
    · simp
    have k {Z Y A} (B : Fn.Sub Unit) (y : On Z Y) (a : On Z A) (b : On Zᶜ B) : ρ.v.acts ψ (ρ.emb Y) (ρ.emb (A ⊔ B)) = ρ.v.acts ψ (ρ.emb Y) (ρ.emb A) * exc ⊤ B := by
      simpa using ρ.v.acts_mul ⟨s, z⟩ (ρ.mem A) (Class.top _) (ρ.mem B) (ρ.emb.on y) (ρ.emb.on a) (Class.top _) (ρ.emb.on b)
    simp only [Functions.Realisation.size, excess_top_sum_eq_mul a a', k _ y a a', top]
    rw [sup_comm, k _ y' a' (by rwa [compl_compl]), ρ.emb.map_perm, ρ.emb.map_perm, ρ.v.acts_perm ⟨s, z⟩ (ρ.mem _)]
    have := q.pos; have := q'.pos
    constructor <;> field
  have less (ρ : 𝓕.Realisation) {Y Y'} (l : Y ≤ Y') : ρ.Implies ⟨Y', _, p⟩ ⟨Y, _, p⟩ := fun χ ψ s m => by
    obtain rfl | z := eq_or_ne ψ 0
    · simp [le_zero.1 m]
    simp only [Functions.Realisation.size, ← sub_div]
    exact div_le_div_of_nonneg_right (ρ.v.area_mul_acts_layer ⟨s, z⟩ (ρ.mem _) m (ρ.emb.mono l)) p.le
  refine ⟨⟨_, _, p⟩, ⟨fun ρ ψ s => ?_, fun ρ χ ψ s l => ?_, fun ρ χ ψ s l => ?_⟩, rfl, rfl⟩
  · obtain rfl | z := eq_or_ne ψ 0
    · simp
    rw [(one ρ s).1, (one ρ s).2]
    simp only [Functions.Realisation.size, ← add_div, ← mul_add, Hom.map_sup _ q.Y]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ρ.v.acts_sup_le ⟨s, z⟩ (ρ.mem _) ..) ψ.area_nonneg) p.le
  · rw [(one ρ s).1, (one ρ ((supp_subset l).trans s)).1]; exact less ρ le_sup_left s l
  · rw [(one ρ s).2, (one ρ ((supp_subset l).trans s)).2]; exact less ρ le_sup_right s l

theorem exists_sum : ∃ r, IsSum 𝓕 q q' r :=
  have ⟨_, z, y, a⟩ := Sys.exists_sites q.Y q.A
  have ⟨_, y', a'⟩ := exists_copy q'.Y q'.A z
  (exists_sum_on 𝓕 q q' y a y' a').imp fun _ => And.left

theorem exists_zero : ∃ q : Eqn Fn, ∀ (ρ : 𝓕.Realisation) (ψ : Cell G), ψ.supp ⊆ ρ.S.nhd → ρ.size q ψ = 0 := ⟨⟨⊥, ⊥, by simp⟩, fun ρ ψ s => by
  obtain rfl | z := eq_or_ne ψ 0
  · simp
  simp [Functions.Realisation.size, ρ.v.acts_bot ⟨s, z⟩ (Class.bot _)]⟩

theorem exists_finsetSum {I : Type*} (s : Finset I) (q : I → Eqn Fn) : ∃ r, ∀ (ρ : 𝓕.Realisation) (ψ : Cell G), ψ.supp ⊆ ρ.S.nhd →
    ρ.size r ψ ≤ ∑ i ∈ s, ρ.size (q i) ψ ∧ ∀ i ∈ s, ρ.size (q i) ψ ≤ ρ.size r ψ := by
  induction s using Finset.cons_induction with
  | empty => exact (exists_zero 𝓕).imp fun _ h ρ ψ s => by simp [h ρ ψ s]
  | cons i s _ ih =>
    obtain ⟨r, h⟩ := ih
    refine ((q i).exists_sum 𝓕 r).imp fun r' k ρ ψ e => ?_
    obtain ⟨a, b⟩ := h ρ ψ e
    rw [Finset.sum_cons, Finset.forall_mem_cons]
    exact ⟨by linarith [k.le ρ e], (k.left ρ).le e, fun j m => (b j m).trans ((k.right ρ).le e)⟩

end Thick.Eqn

end SteinbergForms
