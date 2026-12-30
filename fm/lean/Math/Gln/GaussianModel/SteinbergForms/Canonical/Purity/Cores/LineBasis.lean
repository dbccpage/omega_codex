import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.LinearSystems
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Generation.IdealTransfer

namespace SteinbergForms.Canonical.Folding.Cores

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open Cover.Lengths (sections Reads value)
open Filling.Divisor (std deg volume)
open Tame (wt)
open SteinbergForms.Atom (rg range_mul_eq_image)
open Lin.Map (mem_image mem_preimage image_le_iff image_mono image_comp)
open Finset (univ mem_univ)
open HodgeMetricFramesVote (ev)
open Generate (std_mono excess_image_le₂)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {ι μ α : Type} [Fintype ι] [Fintype μ] [Fintype α]
  {S U : Set Site} {A B : Y.Pt → K.Sub Unit} {f : Y.Pt → Bop K} {P z : ι → Y.Pt → Bop K} {t u v w : Fin 2 → ℝ} {e η : ℝ}

set_option linter.unusedSectionVars false

theorem excess_sup_eq_add₄ {κ : Type} [Finite κ] (X M Z : K.Sub κ) : exc (X ⊔ M) Z = exc X (M ⊔ Z) + exc M Z := by
  simp only [excess_eq_rank_sub_rank_inf₂]; linarith [rk_sup_add_rk_inf (X ⊔ M) Z, rk_sup_add_rk_inf X (M ⊔ Z), rk_sup_add_rk_inf M Z, congrArg rk (sup_assoc X M Z)]

theorem excess_add_le₃ {κ : Type} [Finite κ] {X M Z : K.Sub κ} (l : M ≤ X ⊔ Z) : exc X (M ⊔ Z) + exc M Z ≤ exc X Z := by
  grw [← excess_sup_eq_add₄, sup_le le_sup_left l, excess_sup_self₆]

theorem forms_mono (m : f ∈ Y.forms (std n u)) (l : u ≤ v) : f ∈ Y.forms (std n v) := Y.forms_mono (std_mono l) m

theorem acts (m : f ∈ Y.forms (std n w)) (o : Off Y.sites f) (l : u + w ≤ t := by rfl) : Y.Acts (std n u) (std n t) f :=
  ⟨map_sub (std n) t u ▸ forms_mono m (le_sub_iff_add_le'.2 l), o⟩

theorem acts_one (l : u ≤ t) : Y.Acts (std n u) (std n t) 1 := .one (std_mono l)

theorem smul_std (e : ℝ) : e • std n 1 = std n fun _ => e := Atom.wt_eq_std e

variable (Y) in
noncomputable abbrev column (u t : Fin 2 → ℝ) (z : ι → Y.Pt → Bop K) := Lin.Map.tuple fun i => Y.act (std n u) (std n t) (z i)

@[simp] theorem range_col : (acting Y u t (col z)).range = (column Y u t z).range := le_antisymm
  (image_le_iff.2 fun x _ => mem_preimage.2 (mem_image.2 ⟨(x ⟨(), ·⟩), mem_top, by ext; simp⟩))
  (image_le_iff.2 fun x _ => mem_preimage.2 (mem_image.2 ⟨(x ·.2), mem_top, by ext; simp⟩))

theorem column_le {X Z} (h : ∀ i, (Y.act (std n u) (std n t) (z i)).image X ≤ Z) : (column Y u t z).image X ≤ Z.right ι :=
  image_le_iff.2 fun x m => mem_preimage.2 (mem_right.2 fun i => h i (mem_image.2 ⟨x, m, by simp⟩))

theorem Base.range (h : Base Y B v w f) (o : Off Y.sites f) (l : v ≤ u) : ∀ᶠ t in atTop, Y.Acts (std n (u + w)) (std n t) f ∧
    (Y.act (std n (u + w)) (std n t) f).range ≤ (Y.act (std n u) (std n t) 1).range ⊔ sections Y _ B := by
  obtain ⟨r, int, k⟩ := h
  filter_upwards [k u l, eventually_ge_atTop (u + w + r)] with t k l
  exact ⟨acts int.1 o l, by simpa using span.mono k⟩

variable (Y) in
structure Solid (U : Set Site) (A B : Y.Pt → K.Sub Unit) (P : ι → Y.Pt → Bop K) (w : Fin 2 → ℝ) (η : ℝ) : Prop where
  countable : U.Countable
  far : Disjoint Y.sites U
  pos : 0 < η
  small : Fam Y U A
  fam : Fam Y U B
  le (y) : A y ≤ B y
  on (i y) : (P i y).On U
  base (i) : Base Y B (fun _ => η) w (P i)
  rank : 1 - η ≤ Y.gauss.mean fun y => exc (ev (col P) y).range ((B y).pow ι)
  few {u : Fin 2 → ℝ} : (fun _ => η) ≤ u → Nat.card ι * exc (Y.frame (std n u)) (sections Y _ A) ≤ (1 + η) * vol Y (u + w + fun _ => η)

variable (Y) in
noncomputable def slack (u : Fin 2 → ℝ) (η : ℝ) : ℝ := (1 + η) * vol Y (u + fun _ => η) - (1 - η) * vol Y u

variable (Y) in
theorem eventually_slack (u) (p : 0 < e) : ∀ᶠ η in 𝓝 0, slack Y u η ≤ e :=
  ((show Continuous (slack Y u) by unfold slack; fun_prop).tendsto' 0 0 (by simp [slack, ← Pi.zero_def])).eventually_le_const p

namespace Solid

variable (h : Solid Y U A B P w η)
include h

theorem off (i) : Off Y.sites (P i) := fun y => (h.on i y).mono h.far.subset_compl_left

theorem sections_le (D) : sections Y D A ≤ sections Y D B := h.small.reads.sections_mono h.fam.reads h.le

theorem card_mul_excess_frame_sections_le_vol (l : (fun _ => η) ≤ u) : Nat.card ι * exc (Y.frame (std n u)) (sections Y _ B) ≤ (1 + η) * vol Y (u + w + fun _ => η) := by
  grw [← h.few l, h.sections_le]

theorem image_sections (l : u ≤ t) : (Y.act (std n u) (std n t) 1).image (sections Y _ B) ≤ sections Y _ B :=
  image_le_iff.2 ((h.fam.reads.preimage_sections (std_mono l)).ge.trans inf_le_right)

theorem eventually (l : (fun _ => η) ≤ u) : ∀ᶠ t in atTop, u ≤ t ∧ (∀ i, Y.Acts (std n (u + w)) (std n t) (P i)) ∧
    (column Y (u + w) t P).range ≤ (Y.act (std n u) (std n t) 1).range.right ι ⊔ (sections Y _ B).right ι ∧
    (1 - η) * vol Y (u + w) ≤ exc (column Y (u + w) t P).range (null Y ι t (u + w) B) := by
  filter_upwards [eventually_ge_atTop u, eventually_all.2 fun i => Base.range (h.base i) (h.off i) l] with t le k
  refine ⟨le, (k · |>.1), (column_le (k · |>.2)).trans (right_sup ..).le, ?_⟩
  rw [← range_col, (excess_null (P := col P) h.fam (fun i _ => (k i).1) _).2 le_rfl, mul_comm]
  exact mul_le_mul_of_nonneg_left h.rank (vol_nonneg _)

theorem divide {c : ι → Bop K} (l : (fun _ => η) ≤ u) (o : ∀ i, (c i).On Y.sitesᶜ) (p : 0 < e) : ∃ d ∈ Y.forms (std n u),
    vol Y u * (1 - Y.gauss.rank d) ≤ slack Y (u + w) η + e ∧ ∃ F ∈ Y.forms (std n (u + w)), ∀ i, Inside B ((fun _ => c i) * d - P i * F) := by
  obtain ⟨t, le, act, sub, big⟩ := (h.eventually l).exists
  have one := acts_one (Y := Y) le
  obtain ⟨d, m, r, F, mF, ins⟩ := exists_quotient (x := u) (z := fun (_ : Unit) i _ => c i) (P := col P) (e := slack Y (u + w) η) h.fam h.countable h.far
    (fun _ i => by simpa using one.mul (.const (o i))) (fun i _ => act i) p fun _ => by
      have a : (column Y u t fun i _ => c i).range ≤ (Y.act (std n u) (std n t) 1).range.right ι := column_le fun i => by
        rw [← one_mul fun _ => c i, one.act_mul (.const (o i)), image_comp]; exact image_mono _ le_top
      have b := excess_add_le₃ sub
      have k := excess_image_le₂ _ (Y.frame _) (h.image_sections le)
      rw [one.image_frame] at k
      grw [excess_right₃, k, h.card_mul_excess_frame_sections_le_vol l] at b
      grw [← le_null] at big
      grw [range_col, range_col, a, slack]; linarith
  exact ⟨d, m, by simpa using r, F () (), mF .., by simpa using ins ()⟩

theorem inside (l : (fun _ => η) ≤ u + v) (m : ∀ i, z i ∈ Y.forms (std n v)) (o : ∀ i, Off Y.sites (z i)) (p : 0 < e) : ∃ d ∈ Y.forms (std n u),
    vol Y u * (1 - Y.gauss.rank d) ≤ slack Y (u + v + w) η + vol Y (u + v + w) * (Y.gauss.mean fun y => exc (ev (col z) y).range ((B y).pow ι)) + e ∧
      ∀ i, Inside A (z i * d) := by
  obtain ⟨t, le, -, sub, big⟩ := (h.eventually l).exists
  have one := acts_one (Y := Y) le
  obtain ⟨d, m, r, _, -, ins⟩ := exists_quotient (x := u) (u := 0) (t := u + v) (z := fun _ : Unit => z) (P := (0 : Matrix ι Empty _)) h.small h.countable h.far
    (e := slack Y (u + v + w) η + vol Y (u + v + w) * (Y.gauss.mean fun y => exc (ev (col z) y).range ((B y).pow ι))) (fun _ i => acts (m i) (o i)) (by simp) p fun _ => by
      have a := (excess_null (u := u) (t := u + v) (P := col z) h.fam (fun i _ => acts (m i) (o i)) (u + v + w)).1
      have k := excess_image_le₂ (Y.act (std n (u + v)) (std n t) 1) (Y.frame _) (B := (Y.gauss.jet _ (std n (u + v + w))).preimage ((value Y B).pow _))
        (Z := (Y.gauss.jet _ (std n (u + v + w))).preimage ((value Y B).pow _)) (by rw [image_le_iff, ← Lin.Map.preimage_comp, Y.gauss.jet_one (std_mono le)])
      rw [one.image_frame] at k
      grw [sub, le_null t (u + v + w), excess_sup_self₆, null, excess_right₃, k, ← excess_right₃, ← null] at big
      have few := h.few l
      have fr : (acting Y u (u + v) (col z)).range ≤ (Y.frame _).right ι := range_col.trans_le (column_le fun i => (acts (m i) (o i)).image_le _)
      have s : (sections Y (std n (u + v)) A).right ι ≤ null Y ι _ (u + v + w) B := (right_mono (h.sections_le _)).trans (le_null ..)
      have s' : (sections Y (std n (u + v)) A).right ι ≤ (Y.frame _).right ι := right_mono inf_le_left
      rw [← excess_right₃, excess_of_ge₂ s'] at few
      refine (excess_mono₃ le_rfl le_sup_right).trans ((Generate.excess_le_add_inf _ (null Y ι _ (u + v + w) B) _).trans ?_)
      grw [a, fr, excess_of_ge₂ (le_inf s' s), slack]; rw [excess_eq_rank_sub_rank_inf₂] at big; linarith
  exact ⟨d, m, by simpa using r, by simpa using ins ()⟩

end Solid

def IsApproximateBasis (A B : Y.Pt → K.Sub Unit) (P : ι → Y.Pt → Bop K) (w : Fin 2 → ℝ) (η : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm Site) (U : _), Solid Y U (fun y => perm σ (A y)) (fun y => perm σ (B y)) (σ • P ·) w η

theorem Solid.isApproximateBasis_of_solid (h : Solid Y U A B P w η) : IsApproximateBasis A B P w η := ⟨1, U, by simpa using h⟩

theorem IsApproximateBasis.exists_off (h : IsApproximateBasis A B P w η) (m : ∀ i, z i ∈ Y.ring) :
    ∃ (σ : Equiv.Perm Site) (U : _), Solid Y U (fun y => perm σ (A y)) (fun y => perm σ (B y)) (σ • P ·) w η ∧ ∀ i, Off Y.sites (σ • z i) := by
  obtain ⟨σ, U, h⟩ := h
  obtain ⟨τ, fix, o⟩ := Y.exists_fixing (a := (σ • z ·)) (fun i => (m i).imp fun _ => Y.perm_mem σ) h.countable Y.countable h.far.symm
  refine ⟨τ * σ, U, ?_, by simpa [mul_smul] using o⟩
  convert h using 2 with y y i
  · rw [← On.fixed (h.small.on y) fix]; simp [perm_mul]
  · rw [← On.fixed (h.fam.on y) fix]; simp [perm_mul]
  · rw [mul_smul, smul_eq_self (h.on i) fix]

theorem Inside.back {σ : Equiv.Perm Site} (h : Inside (fun y => GaussianFoundations.perm σ (B y)) f) : Inside B (σ⁻¹ • f) := by simpa using h.perm σ⁻¹

theorem narrow_of (p : 0 < e) (m : f ∈ Y.forms (std n fun _ => e)) (l : vol Y (fun _ => e) * (1 - Y.gauss.rank f) ≤ vol Y (fun _ => e) * e) (σ : Equiv.Perm Site) :
    Y.Narrow e (σ • f) :=
  ⟨smul_std (n := n) e ▸ Y.perm_mem σ m, by rw [Y.gauss.rank_perm]; linarith [le_of_mul_le_mul_left l (vol_pos fun _ => p)]⟩

variable (Y) in
theorem eventually_divide (w) (p : 0 < e) : ∀ᶠ η in 𝓝 0, ∀ {ι : Type} [Fintype ι] {A B} {P : ι → Y.Pt → Bop K}, IsApproximateBasis A B P w η → ∀ c : ι → Bop K,
    ∃ d, Y.Narrow e d ∧ ∃ F ∈ Y.forms (std n w + e • std n 1), ∀ i, Inside B ((fun _ => c i) * d - P i * F) := by
  have q := half_pos (mul_pos (vol_pos (Y := Y) fun _ => p) p)
  filter_upwards [eventually_le_nhds p, eventually_slack Y ((fun _ => e) + w) q] with η l small ι _ A B P h c
  obtain ⟨σ, U, h, o⟩ := h.exists_off (z := fun i _ => c i) fun _ => ⟨0, Y.const_mem _⟩
  obtain ⟨d, m, r, F, mF, ins⟩ := h.divide (u := fun _ => e) (c := (σ • c ·)) (fun _ => l) (o · Y.gauss.mean.nonempty.some) q
  refine ⟨_, narrow_of p m (by linarith) σ⁻¹, σ⁻¹ • F, Y.perm_mem _ (by rwa [smul_std, add_comm, ← map_add]), fun i => ?_⟩
  convert (ins i).back using 1; ext1; simp [smul_sub]

variable (Y) in
theorem eventually_inside (w) (z : 0 ≤ v) (p : 0 < e) : ∃ δ > 0, ∀ᶠ η in 𝓝 0, ∀ {ι : Type} [Fintype ι] {A B} {P z : ι → Y.Pt → Bop K}, IsApproximateBasis A B P w η →
    (∀ i, z i ∈ Y.forms (std n v)) → (Y.gauss.mean fun y => exc (ev (col z) y).range ((B y).pow ι)) ≤ δ → ∃ d, Y.Narrow e d ∧ ∀ i, Inside A (z i * d) := by
  have q := div_pos (mul_pos (vol_pos (Y := Y) fun _ => p) p) three_pos
  obtain ⟨δ, pos, tiny⟩ := exists_pos_mul_lt q (vol Y ((fun _ => e) + v + w))
  refine ⟨δ, pos, ?_⟩
  filter_upwards [eventually_le_nhds p, eventually_slack Y ((fun _ => e) + v + w) q] with η l small ι _ A B P x h m near
  obtain ⟨σ, U, h, o⟩ := h.exists_off (z := x) fun i => ⟨_, m i⟩
  obtain ⟨d, m, r, ins⟩ := h.inside (u := fun _ => e) (le_add_of_le_of_nonneg (fun _ => l) z) (fun i => Y.perm_mem σ (m i)) o q
  have eq (y) : exc (ev (col (σ • x ·)) y).range ((perm σ (B y)).pow ι) = exc (ev (col x) y).range ((B y).pow ι) := by
    rw [← (perm σ).excess_hom_eq (X := (ev (col x) y).range), show col (σ • x ·) = (col x).map (σ • ·) from rfl, Cover.Lengths.ev_smul]; simp [-Emb.excess_hom_eq]
  simp only [eq] at r
  exact ⟨_, narrow_of p m (by linarith [mul_le_mul_of_nonneg_left near (vol_nonneg (Y := Y) ((fun _ => e) + v + w))]) σ⁻¹, fun i => by simpa using (ins i).back⟩

end SteinbergForms.Canonical.Folding.Cores
