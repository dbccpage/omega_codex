import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Labels
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Subspaces
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Adic.Douglas

noncomputable section

namespace SteinbergRankThree.Lam.Label

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory Function MulOpposite Jets
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S : Set Site} {P Γ H : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsFoliation P Γ H] (L : Label K P Γ H) (j : Cocycle σ P Γ) (e : L.Part) (g : Equiv.Perm Site)
  {s : L.Fun} {ρ : σ → H → P → ℝ≥0}

theorem exists_part {c : ℝ} (p : 0 < c) (l : c ≤ 1) (k : S.Countable) : ∃ e : L.Part, e.op.rank = c ∧ Disjoint S e.sites := by
  obtain ⟨X, -, -, -, r⟩ := (rich_top (Ω := K)).exists_between (N := (⊤ : K.Sub Unit)) (N' := ⊥) (t := c) trivial trivial bot_le
    (by simpa using p.le) (by simpa using l)
  obtain ⟨x, n, i, rfl⟩ := Bop.exists_proj X
  obtain ⟨g, -, o⟩ := Bop.exists_perm_off (L.countable_allSites.union k) Empty.elim (·.elim) fun _ : Unit => x
  obtain ⟨T, d, c, o⟩ := (o ()).exists_countable
  rw [Set.subset_compl_iff_disjoint_left, Set.disjoint_union_left] at d
  replace r := (Bop.rank_perm g x).trans r
  exact ⟨⟨_, T, c, d.1, o, by rw [← smul_mul', i], by simpa, r ▸ p⟩, r, d.2⟩

theorem rank_cut_shrink (Z) : ((L.shrink e).cut Z).rank = (L.cut Z).rank * e.op.rank := (L.cut_on_allSites Z).rank_mul e.on_op e.disjoint

theorem off_part : L.Off e.op := .of_on e.on_op (e.disjoint.mono_left Set.subset_union_right).symm

theorem only_shrink (Z) : (L.shrink e).only Z = L.only Z * L.left e.op := (L.off_cut Z).left_mul (L.off_part e)

theorem act_shrink (γ) : (L.shrink e).act j γ = L.act j γ * L.left e.op := LinearMap.ext fun s => congrArg (L.mul (j γ)) <| Fun.ext fun z =>
  (push_apply (L := L.shrink e) γ s z).trans (by rw [push_apply, (L.off_part e).left_apply, ← mul_assoc])

theorem only_univ_shrink : (L.shrink e).only .univ s = s ↔ L.only .univ s = s ∧ L.left e.op s = s := by
  rw [only_shrink]
  refine ⟨fun h => ?_, fun h => (congrArg _ h.2).trans h.1⟩
  have k : L.left e.op s = s := h ▸ Fun.ext fun z => by
    simp only [Module.End.mul_apply, Cuts.only_apply, (L.off_part e).left_apply]
    rw [← ((L.cut_on_allSites _).commute e.on_op e.disjoint).left_comm, ← mul_assoc e.op, e.idem]
  exact ⟨(congrArg _ k.symm).trans h, k⟩

theorem mem_sections_shrink : s ∈ (L.shrink e).sections j ↔ s ∈ L.sections j ∧ L.left e.op s = s := by
  rw [mem_sections (L := L.shrink e), mem_sections, only_univ_shrink]
  by_cases h : L.left e.op s = s <;> simp only [h, act_shrink, L.only_shrink e, Module.End.mul_apply, and_true, and_false, false_and]

theorem le_shrink : (L.shrink e).Le s ρ ↔ L.Le s ρ ∧ L.left e.op s = s := by
  have k (h : L.left e.op s = s) : (∃ 𝕜, (L.shrink e).LeOver 𝕜 s ρ) ↔ ∃ 𝕜, L.LeOver 𝕜 s ρ := by
    simp only [Cuts.LeOver, mul_assoc, ← (L.off_part e).left_apply, h]
  exact ⟨fun h => have a := (L.only_univ_shrink e).1 h.1; ⟨⟨a.1, (k a.2).1 h.2⟩, a.2⟩, fun ⟨h, a⟩ => ⟨(L.only_univ_shrink e).2 ⟨h.1, a⟩, (k a).2 h.2⟩⟩

@[simp] theorem copy_window : (L.copy g).window = L.window := rfl

@[simp] theorem copy_unit : (L.copy g).unit = L.unit := rfl

@[simp] theorem allSites_copy : (L.copy g).allSites = g '' L.allSites := by simp [Cuts.allSites, copy, Set.image_union]

@[simp] theorem copyFun_apply (s z) : L.copyFun g s z = g • s z := rfl

theorem copyFun_smul (x : Bop K) (s) : L.copyFun g (op x • s) = op (g • x) • L.copyFun g s := Fun.ext fun _ => smul_mul' g ..

theorem app_copyFun {A} (h : IsOper A) (s) : (L.copy g).app A (L.copyFun g s) = L.copyFun g (L.app A s) := by
  refine DFunLike.coe_injective (Takes.app_eq ((takes_app h s).imp fun _ h R => (h R).imp fun _ h => ?_) h)
  rw [show ![⇑(L.copyFun g s), L.copyFun g (L.app A s)] = fun k z => g • ![⇑s, L.app A s] k z by funext k; fin_cases k <;> rfl]
  exact Spanned.perm h g

theorem only_copyFun (Z s) : (L.copy g).only Z (L.copyFun g s) = L.copyFun g (L.only Z s) :=
  Fun.ext fun z => by simp only [Cuts.only_apply, copyFun_apply, smul_mul']; rfl

theorem act_copyFun (γ s) : (L.copy g).act j γ (L.copyFun g s) = L.copyFun g (L.act j γ s) :=
  .trans (congrArg ((L.copy g).mul (j γ)) (Fun.ext fun z => by simp only [push_apply, copyFun_apply, smul_mul']; rfl))
    (L.app_copyFun g (j.isMult γ).isOper (L.push γ s))

@[simp] theorem copyFun_mem_sections : L.copyFun g s ∈ (L.copy g).sections j ↔ s ∈ L.sections j := by simp [mem_sections, only_copyFun, act_copyFun]

@[simp] theorem le_copyFun : (L.copy g).Le (L.copyFun g s) ρ ↔ L.Le s ρ := by
  have k (𝕜) : (L.copy g).LeOver 𝕜 (L.copyFun g s) ρ ↔ L.LeOver 𝕜 s ρ :=
    forall₅_congr fun _ _ _ _ _ => by rw [← L.in_copy g]; simp only [smul_mul']; rfl
  constructor <;> exact fun h => ⟨by simpa [only_copyFun] using h.1, by simpa only [k] using h.2⟩

namespace Source

variable {L j} (T : L.Source j) (g : Equiv.Perm Site)

@[simps] def copy : (L.copy g).Source j where
  sites := g '' T.sites
  countable := T.countable.image g
  label_subset := Set.image_mono T.label_subset
  chart_subset := (Finset.coe_image ..).le.trans (Set.image_mono T.chart_subset)
  sec := L.copyFun g T.sec
  sec_mem := (L.copyFun_mem_sections j g).2 T.sec_mem
  on_sec z := (T.on_sec z).perm g
  points := T.points
  inv z := g • T.inv z
  on_inv z := (T.on_inv z).perm g
  generates {s} m := by
    obtain ⟨s, rfl⟩ := (L.copyFun g).surjective s
    simp only [copyFun_apply, ← smul_mul', ← Finset.smul_sum, ← copyFun_smul, T.generates ((L.copyFun_mem_sections j g).1 m)]

theorem code_copy (s) : (T.copy g).code (L.copyFun g s) = g • T.code s := by simp [code_apply, Finset.smul_sum]

@[simp] theorem space_copy : (T.copy g).space = perm g T.space := by simp [space, proj, code_copy]

theorem sub_copy {A : L.Sub} {B : (L.copy g).Sub} (h : ∀ s ∈ L.sections j, L.copyFun g s ∈ B ↔ s ∈ A) : (T.copy g).sub B = perm g (T.sub A) := by
  have e {L : Label K P Γ H} (T : L.Source j) (A) : T.sub A = ⨆ s ∈ L.sections j ⊓ A, (T.code s).val.range := iSup_image
  rw [e, e, ← (L.copyFun g).surjective.iSup_comp]
  simp only [Emb.map_iSup]
  exact iSup_congr fun s => iSup_congr_Prop (by simpa using h s) fun _ => by simp [code_copy]

theorem sub_ker_copy (Z) {A} (h : IsOper A) :
    (T.copy g).sub (LinearMap.ker ((L.copy g).only Z * (L.copy g).app A)) = perm g (T.sub (LinearMap.ker (L.only Z * L.app A))) :=
  T.sub_copy g fun s _ => by simp [L.app_copyFun g h, only_copyFun]

theorem sub_T_copy (ρ) : (T.copy g).sub ((L.copy g).T j ρ) = perm g (T.sub (L.T j ρ)) :=
  have := (IsFoliation.transversal (P := P) (Γ := Γ) (H := H)).borel
  T.sub_copy g fun s _ => by simp [Label.T, Cuts.mem_span_le]

end Source

end SteinbergRankThree.Lam.Label
