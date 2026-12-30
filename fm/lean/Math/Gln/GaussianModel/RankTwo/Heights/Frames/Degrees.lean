import Gln.GaussianModel.RankTwo.Heights.Frames.ProductExistence
import Gln.GaussianModel.RankTwo.Heights.Basic
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Family
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.GroundFieldChange
import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Ruling

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set

section Variety
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X : ∀ n, Sys (Ω n)} {μ η Λ : ℝ}

theorem _root_.Maass.Varieties.Rational.hull_add_hull_le {r s : ℝ} (x : 𝓕.Rational X) (r0 : 0 < r) (rs : r ≤ s) (d : 𝓕.deg X 0 * 𝓕.deg X 1 ≤ r ^ 2) :
    s * 𝓕.hull X (r ^ 2) + r * 𝓕.hull X (s ^ 2) ≤ r ^ 2 * (r + s) := by
  have s0 := r0.trans_le rs
  have b := Varieties.bogomolov (s := .univ) (c := ![s / r / (r + s), 1 / (r + s)]) (Λ := ![r ^ 2, s ^ 2]) x
    (fun k _ => by fin_cases k <;> constructor <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val] <;> positivity) fun t t0 => by
      simp only [Fin.sum_univ_two, Matrix.cons_val, Fintype.card_fin]
      field_simp
      obtain a | a := le_total t r
      · nlinarith [min_le_left (t ^ 2) (r ^ 2), min_le_left (t ^ 2) (s ^ 2), mul_nonneg (mul_nonneg (add_pos r0 s0).le t0) (sub_nonneg.2 a)]
      have : min (t ^ 2) (s ^ 2) ≤ t * (r + s) - r * s := (le_total t s).elim (fun b => min_le_of_left_le (by nlinarith)) fun b => min_le_of_right_le (by nlinarith)
      nlinarith [min_le_right (t ^ 2) (r ^ 2)]
  rw [Varieties.volume_eq_vol (.cls _)] at b
  replace b := b.trans ((Varieties.Nef.cls X).vol_le.trans_eq (by simp only [Varieties.degree_cls x]; rfl))
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val, Fintype.card_fin] at b
  replace b := le_of_sq_le_sq (b.trans d) r0.le
  field_simp at b
  linarith

theorem _root_.Maass.Varieties.Rational.hull_le_of_full (x : 𝓕.Rational X) (p : 0 < μ) (d : 𝓕.deg X 0 * 𝓕.deg X 1 ≤ μ) (full : (1 - η) * μ ≤ 𝓕.hull X μ)
    (l : 0 ≤ Λ) : 𝓕.hull X Λ ≤ μ + η * Λ := by
  have e : 0 ≤ η := by nlinarith [Varieties.price_hull_le_parameter₂ x.over p.le]
  obtain o | o := le_total Λ μ
  · nlinarith [Varieties.price_hull_le_parameter₂ x.over l]
  obtain ⟨r, r0, rfl⟩ : ∃ r > 0, r ^ 2 = μ := ⟨_, Real.sqrt_pos.2 p, Real.sq_sqrt p.le⟩
  obtain ⟨s, s0, rfl⟩ : ∃ s > 0, s ^ 2 = Λ := ⟨_, Real.sqrt_pos.2 (p.trans_le o), Real.sq_sqrt l⟩
  have rs : r ≤ s := le_of_sq_le_sq o s0.le
  have b := x.hull_add_hull_le r0 rs d
  refine le_of_mul_le_mul_left ?_ r0
  nlinarith [mul_nonneg (by positivity : 0 ≤ r * η * s) (sub_nonneg.2 rs)]

end Variety

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] (S : GenericSurface Ω) (j : SitedFieldEmbedding S.const.lin E)
  {X Y O D : Sys (Fun E)} {a b : Fin 2 → ℝ} {t t' : Finset (Sys (Fun E))} {s : Multiset Member} {y z z' d κ μ η ζ δ ε Λ : ℝ}

theorem exists_change : ∃ e : Change S.variety (surface S j), ∀ X : Ω.Sub Unit, e X = fn S j X := by
  obtain ⟨e, h⟩ := S.surf.isChange j
  exact ⟨e.comp S.toSurf, fun X => by
    change (e.comp S.toSurf).toPartialFieldEmb X = _
    rw [Change.comp_apply _ _ (by trivial), h]; rfl⟩

theorem exists_spanning : ∃ A : Bases.Spanning (surface S j).height S.entropy.choose, A.prod = prod S j := by
  obtain ⟨e, h⟩ := exists_change S j
  exact ⟨e.spanning, funext fun s => by simp only [Bases.Spanning.prod, Bases.product, Change.spanning, prod, h]⟩

theorem over_prod (s) : (prod S j s).Over (surface S j).const (surface S j).field := (exists_spanning S j).elim fun A e => e ▸ (A.alg s).1

omit [Complete E] [IsRich E] in
@[simp] theorem size_prod (s) : (prod S j s).size = 1 := by induction s using Multiset.induction <;> simp [*]

omit [Complete E] [IsRich E] in
@[simp] theorem rank_prod (s) : (prod S j s).rank = 2⁻¹ ^ s.card := by
  induction s using Multiset.induction with
  | empty => simp
  | cons m s h => rw [prod_cons, Sys.rank_mul, h, Sys.rank_sys, exc, top_sup_eq]; norm_num [pow_succ']

variable {S j}

theorem degrees_iff : Degrees S j a X ↔ Bases.Rat (surface S j).height X ∧ ∀ i, Bases.deg (surface S j).height X i ≤ a i :=
  ⟨fun h => Bases.rat_of_tilt h.over h.tilt, fun h => ⟨h.1.over, fun i _ l => (h.1.tilt_le i l).trans (h.2 i)⟩⟩

namespace Degrees

theorem nonneg (h : Degrees S j a X) (i) : 0 ≤ a i := by simpa using h.tilt i 0 le_rfl

theorem mono (h : Degrees S j a X) (l : ∀ i, a i ≤ b i) : Degrees S j b X := ⟨h.over, fun i Λ p => (h.tilt i Λ p).trans (l i)⟩

protected theorem one : Degrees S j 0 1 := ⟨.one, fun _ _ l => (Height.tilt_one _ l).le⟩

protected theorem mul (h : Degrees S j a X) (k : Degrees S j b Y) : Degrees S j (fun i => a i + b i) (X * Y) := by
  rw [degrees_iff] at *
  exact ⟨h.1.mul k.1, fun i => (h.1.deg_mul k.1 i).trans (add_le_add (h.2 i) (k.2 i))⟩

protected theorem pow (h : Degrees S j a X) : ∀ n : ℕ, Degrees S j (fun i => n * a i) (X ^ n)
  | 0 => pow_zero X ▸ Degrees.one.mono (by simp)
  | n + 1 => by simpa [pow_succ, add_mul] using (h.pow n).mul h

protected theorem prod (s : Multiset Member) : Degrees S j (fun i => (s.map (·.scale i)).sum) (prod S j s) := by
  obtain ⟨A, e⟩ := exists_spanning S j
  induction s using Multiset.induction with
  | empty => exact Degrees.one.mono (by simp)
  | cons m s h =>
    have o : (sys ⊤ (A.member m)).Over (surface S j).const (surface S j).field := by
      simpa only [A.prod_cons, A.prod_zero, mul_one] using (A.alg (m ::ₘ 0)).1
    simpa only [← e, A.prod_cons, Multiset.map_cons, Multiset.sum_cons] using Degrees.mul ⟨o, fun i _ l => (A.exactly i m).tilt_le o.pos l⟩ h

theorem rational {X : ℕ → Sys (Fun E)} {b : ℕ → Fin 2 → ℝ} (h : ∀ n, Degrees S j (b n) (X n)) (l : ∀ i, Tendsto (b · i) atTop (𝓝 (a i))) :
    (surface S j).family.Rational X ∧ ∀ i, (surface S j).family.deg X i ≤ a i :=
  have o : (surface S j).family.Over X := .of_forall fun n => (h n).over
  o.rational fun i Λ => le_of_forall_gt_imp_ge_of_dense fun _ c => o.tilt_le Λ.cast_nonneg <| Nat.hyperfilter_le_atTop <|
    ((l i).eventually_le_const c).mono fun n k => by simpa [Variety.family] using ((h n).tilt i Λ Λ.cast_nonneg).trans k

theorem hull_le (h : Degrees S j a X) (p : 0 < y) (d : (a 0 + y) * (a 1 + y) ≤ μ) (full : (1 - η) * μ ≤ (surface S j).hull X (fun _ => y) μ)
    (l : 0 ≤ Λ) : (surface S j).hull X (fun _ => y) Λ ≤ μ + η * Λ := by
  obtain ⟨B, v⟩ := Varieties.exists_box (surface S j).family (a := fun _ => y) fun _ => p.le
  have ⟨x, k⟩ := rational (fun _ => h) fun _ => tendsto_const_nhds
  have := h.nonneg 0; have := h.nonneg 1
  have m : 0 < μ := lt_of_lt_of_le (by positivity) d
  have e {Λ} (l : 0 ≤ Λ) : (surface S j).hull X (fun _ => y) Λ = (surface S j).family.hull (B * fun _ => X) Λ := by
    rw [← (Variety.modest h.over).hullAt_eq v (fun _ => p) l]; simp [Varieties.hullAt]
  rw [e l]
  refine (v.even.rational.mul x).hull_le_of_full m (le_trans ?_ d) (e m.le ▸ full) l
  simp only [Varieties.deg_mul v.even.rational x, v.even.deg_eq, add_comm y]
  have := Varieties.deg_nonneg (𝓕 := (surface S j).family) (fun _ => X) 1
  gcongr <;> apply k

end Degrees

theorem IsScalar.degrees (h : IsScalar X) : Degrees S j 0 X := by
  obtain ⟨N, Z, l, rfl⟩ := h
  refine ⟨Sys.over_sys.2 ⟨by simp, by simp, ?_⟩, fun i _ l => (Height.tilt_const _ (by simp) (by simp) l).le⟩
  simpa using l

theorem Plain.degrees (h : Plain ζ δ a s) : Degrees S j (fun i => a i + ζ) (prod S j s) := (Degrees.prod s).mono h.sum_le

namespace IsUpperBaseAt
variable (h : IsUpperBaseAt S j t z O κ)
include h

theorem «over» : O.Over (surface S j).const (surface S j).field := h.degrees.over

theorem degree_pos : 0 < z := h.upper.elim fun _ d => d.1.1.trans_lt d.1.2

theorem mono (i : t' ⊆ t) (l : z ≤ z' := by rfl) : IsUpperBaseAt S j t' z' O κ := by
  obtain ⟨d, m, D, k, u⟩ := h.upper
  exact ⟨h.pos, h.degrees.mono fun _ => l, d, ⟨m.1, m.2.trans_le l⟩, D, k, fun X x o y b Λ p => (u X (i x) o y (by linarith) Λ p).trans (by gcongr)⟩

theorem mul (k : Degrees S j (fun _ => d) D) (i : ∀ X ∈ t', D * X ∈ t) : IsUpperBaseAt S j t' (z + d) (O * D) κ := by
  obtain ⟨e, m, D', k', u⟩ := h.upper
  have := k.nonneg 0
  refine ⟨h.pos, h.degrees.mul k, e + d, ⟨add_nonneg m.1 this, by linarith [m.2]⟩, _, k'.mul k, fun X x o y b Λ p => ?_⟩
  rw [mul_assoc, mul_assoc]
  exact (u _ (i X x) (k.over.mul o) y (by linarith) Λ p).trans (by gcongr; linarith)

theorem hull (x : X ∈ t) (k : Degrees S j a X) (m : (a 0 + z) * (a 1 + z) ≤ μ) (full : (1 - η) * (μ * κ) ≤ (O * X).hull (surface S j).const (μ * κ))
    (l : 0 ≤ Λ) : (O * X).hull (surface S j).const (Λ * κ) ≤ (μ + (η + 2 * z) * Λ) * κ := by
  obtain ⟨d, e, D, k', u⟩ := h.upper
  replace u := u X x k.over _ le_rfl
  have := k.nonneg 0; have := k.nonneg 1; have := h.degree_pos
  rw [← mul_assoc, ← le_div_iff₀ h.pos] at full
  rw [← div_le_iff₀ h.pos]
  linarith [u Λ l, (k'.mul k).hull_le (μ := μ) (η := η + z) (sub_pos.2 e.2) (by linarith) (by linarith [u μ (le_trans (by positivity) m)]) l]

end IsUpperBaseAt

theorem _root_.Maass.Variety.IsBaseAt.isUpperBaseAt_of_isBaseAt (h : (surface S j).IsBaseAt t y z z O κ) : IsUpperBaseAt S j t z O κ := by
  have k : Degrees S j (fun _ => z) O := ⟨h.over, h.tilt⟩
  refine ⟨h.pos, k, 0, ⟨le_rfl, (k.nonneg 0).lt_of_ne fun e => ?_⟩, 1, .one, fun X x o y b Λ l => ?_⟩
  · have := h.one_le; rw [← e] at this; norm_num at this
  · rw [one_mul]; exact h.upper x o (fun _ => by linarith) l

theorem eventually_bases_iff {p : Sys (Fun E) × ℝ → Prop} : (∀ᶠ x in bases S j z, p x) ↔ ∃ t, ∀ O κ, IsUpperBaseAt S j t z O κ → p (O, κ) := by
  classical
  rw [bases, (hasBasis_iInf_principal (s := fun t => {p : _ × ℝ | IsUpperBaseAt S j t z p.1 p.2})
    fun t t' => ⟨t ∪ t', fun _ h => IsUpperBaseAt.mono h (by simp), fun _ h => IsUpperBaseAt.mono h (by simp)⟩).eventually_iff]
  simp

theorem eventually_isUpperBaseAt (t) : ∀ᶠ p in bases S j z, IsUpperBaseAt S j t z p.1 p.2 := eventually_bases_iff.2 ⟨t, fun _ _ => id⟩

theorem bases_mono (l : z ≤ z') : bases S j z ≤ bases S j z' := iInf_mono fun _ => principal_mono.2 fun _ h => IsUpperBaseAt.mono h le_rfl l

theorem Sizes.sizeFilter_le_bases (𝒮 : Sizes S j) : 𝒮.late y z z ≤ bases S j z := iInf_mono fun _ => principal_mono.2 fun _ h => h.1.isUpperBaseAt_of_isBaseAt

theorem Degrees.tendsto_bases (k : Degrees S j (fun _ => d) D) (l : z + d ≤ z') : Tendsto (fun p => (p.1 * D, p.2)) (bases S j z) (bases S j z') := by
  classical
  exact tendsto_iInf.2 fun t => tendsto_principal.2 <| (eventually_isUpperBaseAt (t.image (D * ·))).mono fun _ h =>
    (h.mul k fun _ => Finset.mem_image_of_mem _).mono le_rfl l

end RankTwoForms.Heights
