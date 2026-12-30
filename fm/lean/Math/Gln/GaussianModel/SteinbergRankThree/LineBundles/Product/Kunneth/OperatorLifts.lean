import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.Slices
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.OpenLattices
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.GaussianProducts

noncomputable section
namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Bundles Filter MeasureTheory MulOpposite
open scoped NNReal Pointwise
open Jets Cuts Set

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂ : Type}
  [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [Leaf P₁] [TopologicalSpace H₁] [MeasureSpace H₁] [Group Γ₁] [MulAction Γ₁ P₁] [MulAction Γ₁ H₁]
  [Leaf P₂] [TopologicalSpace H₂] [MeasureSpace H₂] [Group Γ₂] [MulAction Γ₂ P₂] [MulAction Γ₂ H₂]
  {e : Factors P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂} {L : Label K P Γ H} {L₁ : Label K P₁ Γ₁ H₁} {L₂ : Label K P₂ Γ₂ H₂}
  {j₁ : Cocycle σ P₁ Γ₁} {j₂ : Cocycle σ P₂ Γ₂} {ρ₁ : σ → H₁ → P₁ → ℝ≥0} {ρ₂ : σ → H₂ → P₂ → ℝ≥0}
  {α : Type}

theorem Cuts.avoids_self {L : Cuts K P H} {a : Bop K} (o : a.On L.allSitesᶜ) : L.Avoids a := ⟨_, o, disjoint_compl_left⟩

namespace Cuts.IsOwn
variable {L : Cuts K P H} {Φ Ψ : L.End}

theorem zero : L.IsOwn 0 := ⟨by simp, by simp⟩
theorem one : L.IsOwn 1 := ⟨by simp, by simp⟩
theorem add (k : L.IsOwn Φ) (l : L.IsOwn Ψ) : L.IsOwn (Φ + Ψ) := ⟨fun o => by simp [k.left o, l.left o], fun a o z => (k.sites a o z).add (l.sites a o z)⟩
theorem neg (k : L.IsOwn Φ) : L.IsOwn (-Φ) := ⟨fun o => by simp [k.left o], fun a o z => (k.sites a o z).neg⟩
theorem mul (k : L.IsOwn Φ) (l : L.IsOwn Ψ) : L.IsOwn (Φ * Ψ) := ⟨fun o => by simp [k.left o, l.left o], fun a o => k.sites a (l.sites a o)⟩
theorem app {A} (k : IsOper A) : L.IsOwn (L.app A) := ⟨fun o s => congr($(((L.off o).commute_app k).eq) s).symm, fun l => on_app k (subset_union_right.trans l)⟩

theorem only (Z) : L.IsOwn (L.only Z) :=
  ⟨fun o s => congr($(((avoids_self o).commute_only Z).eq) s), fun l o z => by rw [only_apply]; exact ((L.cut_on_allSites Z).mono l).mul (o z)⟩

theorem scalar [OpensMeasurableSpace H] {Z : α → Set H} {f} (k : IsScalar Z f) : L.IsOwn (L.scalar Z f) :=
  ⟨fun o s => congr($(((avoids_self o).commute_scalar k).eq) s), fun l o z => (Bop.isClosed_on _).mem_of_tendsto (k.hasSum_apply _ z)
    (.of_forall fun _ => Bop.On.sum fun a _ => ((only (Z a)).mul (app (k.isMult a).isOper)).sites l o z)⟩

end Cuts.IsOwn

namespace Factors
variable (e)

@[simp] theorem symm_symm : e.symm.symm = e := rfl
theorem symm_cocycle : e.symm.cocycle j₂ j₁ = e.cocycle j₁ j₂ := mul_comm ..
theorem symm_weight : e.symm.weight ρ₂ ρ₁ = e.weight ρ₁ ρ₂ := funext₃ fun _ _ _ => mul_comm ..
@[simp] theorem fst_inv (γ) : e.group.fst γ⁻¹ = (e.group.fst γ)⁻¹ := map_inv (MonoidHom.mk' _ e.fst_mul) γ
@[simp] theorem snd_inv (γ) : e.group.snd γ⁻¹ = (e.group.snd γ)⁻¹ := e.symm.fst_inv γ

end Factors

namespace IsProduct
variable (h : IsProduct e L L₁ L₂) {r : L.Fun} {s : L₁.Fun} {t : L₂.Fun}

section
include h

theorem cut_fst {Z} (m : MeasurableSet Z) : L.cut (e.base.fst ⁻¹' Z) = L₁.cut Z * L₂.cut univ := by simpa using h.cut m .univ

theorem cut_snd_mul (u : L.only univ r = r) (z) : L₂.cut univ * r z = r z := by
  rw [← u, only_apply, show L.cut univ = _ from h.symm.cut_fst .univ, ← mul_assoc, ← mul_assoc, ← L₂.cut_inter .univ .univ, inter_self]

theorem smul_window (γ : Γ) : γ • L.window = e.base.fst ⁻¹' (e.group.fst γ • L₁.window) ∩ e.base.snd ⁻¹' (e.group.snd γ • L₂.window) := by
  ext; simp [h.window, mem_smul_set_iff_inv_smul_mem]

end

namespace Lifts
variable {h} {Φ Ψ : L.End} {Φ₁ Ψ₁ : L₁.End} {Φ₂ : L₂.End}

theorem zero : h.Lifts 0 0 := ⟨.zero, by simp⟩
theorem one : h.Lifts 1 1 := ⟨.one, by simp⟩
theorem add (k : h.Lifts Φ Φ₁) (l : h.Lifts Ψ Ψ₁) : h.Lifts (Φ + Ψ) (Φ₁ + Ψ₁) := ⟨k.1.add l.1, fun u => by simp [k.2 u, l.2 u]⟩
theorem neg (k : h.Lifts Φ Φ₁) : h.Lifts (-Φ) (-Φ₁) := ⟨k.1.neg, fun u => by simp [k.2 u]⟩
theorem sub (k : h.Lifts Φ Φ₁) (l : h.Lifts Ψ Ψ₁) : h.Lifts (Φ - Ψ) (Φ₁ - Ψ₁) := by simpa only [sub_eq_add_neg] using k.add l.neg

theorem mul (k : h.Lifts Φ Φ₁) (l : h.Lifts Ψ Ψ₁) : h.Lifts (Φ * Ψ) (Φ₁ * Ψ₁) := ⟨k.1.mul l.1, fun {r} u w => by
  refine (k.2 (fun z => ?_) w).trans (congrArg Φ₁ (l.2 u w))
  have o := (L₂.cut_on_allSites univ).mono h.disjoint.subset_compl_left
  have := l.1.left o (h.slice (e.leaf.snd z) r)
  rw [show L₁.left _ (h.slice _ r) = h.slice (e.leaf.snd z) r from Fun.ext fun _ => by simp [(L₁.off o).left_apply, u], ← l.2 u] at this
  simpa [(L₁.off o).left_apply] using congr($this (e.leaf.fst z)).symm⟩

theorem pow (k : h.Lifts Φ Φ₁) : ∀ n : ℕ, h.Lifts (Φ ^ n) (Φ₁ ^ n)
  | 0 => one
  | n + 1 => (pow k n).mul k

theorem slice (k : h.Lifts Φ Φ₁) (u : L.only univ r = r) (w) : h.slice w (Φ r) = Φ₁ (h.slice w r) := k.2 (h.cut_snd_mul u) w

theorem tens (k : h.Lifts Φ Φ₁) (o : IsOff L₁.allSites t) (u : L₂.only univ t = t) (s) : Φ (h.tens t s) = h.tens t (Φ₁ s) := h.ext fun w => by
  rw [k.2 fun z => by rw [h.tens_apply o, ← mul_assoc, ← only_apply, u], h.slice_tens o, h.slice_tens o, k.1.left (o w)]

theorem isOff (k : h.Lifts Φ Φ₁) (o : IsOff L₂.allSites s) : IsOff L₂.allSites (Φ₁ s) := k.1.sites h.disjoint.subset_compl_right o

theorem tens_snd (k : h.symm.Lifts Φ Φ₂) (o : IsOff L₁.allSites t) (u : L₁.only univ s = s) : Φ (h.tens t s) = h.tens (Φ₂ t) s := h.symm.ext fun y => by
  rw [k.2 fun z => by rw [h.tens_apply o, ((avoids_self (o _)).commute_cut _).left_comm, ← only_apply, u], h.symm_slice_tens o,
    h.symm_slice_tens (k.isOff o), map_smul]

end Lifts

theorem lifts_app {A A₁} (o : IsOper A) (o₁ : IsOper A₁)
    (k : ∀ᶠ i in σ.𝒰, ∀ f₁ f₂, IsFn ⊥ f₁ → IsFn ⊥ f₂ → A i (e.leaf.outer f₁ f₂) = e.leaf.outer (A₁ i f₁) f₂) : h.Lifts (L.app A) (L₁.app A₁) :=
  ⟨.app o₁, fun _ _ => h.slice_app o o₁ k ..⟩

theorem lifts_mul {f} (m : IsMult f) : h.Lifts (L.mul fun i z => f i (e.leaf.fst z)) (L₁.mul f) := ⟨.app m.isOper, fun _ _ => h.slice_mul m ..⟩

theorem lifts_times {f} (m : IsNearMult f) : h.Lifts (L.times fun i z => f i (e.leaf.fst z)) (L₁.times f) := by
  obtain ⟨g, m, n⟩ := m
  rw [times_eq m n, times_eq (m.comp e.leaf.isFn_fst) fun R t => (n R t).mono fun _ n _ m => n _ (e.leaf.mem_region.1 m).1]
  exact h.lifts_mul m

theorem lifts_only {Z} (m : MeasurableSet Z) : h.Lifts (L.only (e.base.fst ⁻¹' Z)) (L₁.only Z) :=
  ⟨.only Z, fun u _ => Fun.ext fun _ => by simp [only_apply, h.cut_fst m, mul_assoc, u]⟩

variable [X : IsLamination P Γ H] [X₁ : IsLamination P₁ Γ₁ H₁]

theorem lifts_scalar {Z : α → Set H₁} {f} (m : IsScalar Z f) :
    h.Lifts (L.scalar (fun a => e.base.fst ⁻¹' Z a) fun a i z => f a i (e.leaf.fst z)) (L₁.scalar Z f) := by
  have := X.transversal.borel; have := X₁.transversal.borel
  refine ⟨.scalar m, fun {r} u w => Fun.ext fun y => .symm <| (m.hasSum_apply _ y).unique ?_⟩
  have k (a) := congr($(((h.lifts_only (m.measurable a)).mul (h.lifts_mul (m.isMult a))).2 u w) y)
  simp only [Module.End.mul_apply] at k
  simpa only [← k, slice_apply] using (m.comap e.continuous_fst e.continuous_fst.measurable e.leaf.isFn_fst).hasSum_apply r _

theorem lifts_push (γ) : h.Lifts (L.push (e.group.pair γ 1)) (L₁.push γ) := by
  refine ⟨⟨fun o s => Fun.ext fun _ => ?_, fun l o z => ?_⟩, fun {r} u w => Fun.ext fun y => ?_⟩
  · simp only [Label.push_apply, (L₁.off o).left_apply]; exact ((L₁.on_move ..).commute o disjoint_compl_right).left_comm _
  · rw [Label.push_apply]; exact ((L₁.on_move ..).mono l).mul (o _)
  · simp [Label.push_apply, h.move, Label.move_one, mul_assoc, u,
      show (e.group.pair γ 1)⁻¹ • e.leaf.pair y w = e.leaf.pair (γ⁻¹ • y) w from e.leaf.ext (by simp) (by simp)]

theorem lifts_act (γ) : h.Lifts (L.act (e.cocycle j₁ j₂) (e.group.pair γ 1)) (L₁.act j₁ γ) := by
  rw [Label.act, show e.cocycle j₁ j₂ (e.group.pair γ 1) = fun i z => j₁ γ i (e.leaf.fst z) by ext; simp [Cocycle.one]]
  exact (h.lifts_mul (j₁.isMult γ)).mul (h.lifts_push γ)

variable [X₂ : IsLamination P₂ Γ₂ H₂]

theorem act_iff (u : L.only univ r = r) (γ) : L.act (e.cocycle j₁ j₂) (e.group.pair γ 1) r = L.only (e.group.pair γ 1 • L.window) r ↔
    ∀ w, L₁.act j₁ γ (h.slice w r) = L₁.only (γ • L₁.window) (h.slice w r) := by
  have m := L₁.measurable_smul_window γ
  rw [show L.only (e.group.pair γ 1 • L.window) = L.only (e.base.fst ⁻¹' (γ • L₁.window)) by
    simp [only, h.smul_window, h.cut m L₂.measurable_window, h.cut_fst m, cut_window]]
  simp only [← (h.lifts_act (j₂ := j₂) γ).slice u, ← (h.lifts_only m).slice u]
  exact ⟨fun k _ => by rw [k], h.ext⟩

theorem slice_mem (m : r ∈ L.sections (e.cocycle j₁ j₂)) (w) : h.slice w r ∈ L₁.sections j₁ :=
  have ⟨u, k⟩ := Label.mem_sections.1 m
  Label.mem_sections.2 ⟨by rw [← (h.lifts_only .univ).slice u, preimage_univ, u], fun γ => (h.act_iff u γ).1 (k _) w⟩

theorem mem_sections : r ∈ L.sections (e.cocycle j₁ j₂) ↔ (∀ w, h.slice w r ∈ L₁.sections j₁) ∧ ∀ y, h.symm.slice y r ∈ L₂.sections j₂ := by
  refine ⟨fun m => ⟨h.slice_mem m, h.symm.slice_mem (j₂ := j₁) (by rwa [e.symm_cocycle])⟩, fun ⟨a, b⟩ => ?_⟩
  have := X.transversal.borel
  simp only [Label.mem_sections] at a b ⊢
  have u : L.only univ r = r := Fun.ext fun z => by
    have a := congr($((a (e.leaf.snd z)).1) (e.leaf.fst z)); have b := congr($((b (e.leaf.fst z)).1) (e.leaf.snd z))
    simp [only_apply] at a b
    rw [only_apply, show L.cut univ = _ from h.cut_fst .univ, mul_assoc, b, a]
  refine ⟨u, fun γ => ?_⟩
  have a := (h.act_iff (j₂ := j₂) u (e.group.fst γ)).2 fun w => (a w).2 _
  have b := (h.symm.act_iff (j₂ := j₁) u (e.group.snd γ)).2 fun w => (b w).2 _
  rw [e.symm_cocycle] at b
  have m := L.measurable_smul_window
  have l (s) := (only_only (L := L.toCuts) (m (e.group.pair (e.group.fst γ) 1)) (m γ) s).trans congr($(only_congr (L := L.toCuts) ((m _).inter (m _)) (m γ)
    fun g w => and_iff_right_of_imp (a := g ∈ e.group.pair (e.group.fst γ) 1 • L.window) <| by
      rw [h.smul_window, h.smul_window]; exact fun k => ⟨by simpa using k.1, by simpa using (h.window.le w).2⟩) s)
  have c : e.group.pair (e.group.fst γ) 1 * e.symm.group.pair (e.group.snd γ) 1 = γ := e.group.ext (by simp) (by simp)
  have := Label.act_act (j := e.cocycle j₁ j₂) (e.group.pair (e.group.fst γ) 1) (e.symm.group.pair (e.group.snd γ) 1) r
  rw [b, Label.act_only _ (m _), a, smul_smul, c, ← Label.only_act, l, Label.only_act, only_only (m _) (m _), inter_comm, ← only_only (m _) (m _), l] at this
  exact this.symm

theorem tens_mem_sections (o : IsOff L₁.allSites t) (m : s ∈ L₁.sections j₁) (n : t ∈ L₂.sections j₂) : h.tens t s ∈ L.sections (e.cocycle j₁ j₂) :=
  h.mem_sections.2 ⟨fun w => h.slice_tens o w s ▸ Label.left_mem (avoids_self (o w)) m, fun y => h.symm_slice_tens o y s ▸ Submodule.smul_mem _ _ n⟩

theorem le_tens (o : IsOff L₁.allSites t) (w₁ : IsWeight ρ₁) (w₂ : IsWeight ρ₂) (a : L₁.Le s ρ₁) (b : L₂.Le t ρ₂) : L.Le (h.tens t s) (e.weight ρ₁ ρ₂) := by
  have := X.transversal.borel; have := X₁.transversal.borel; have := X₂.transversal.borel
  refine ⟨((h.lifts_only .univ).tens o b.1 s).trans (congrArg _ a.1), (a.eventually.and b.eventually).exists.imp fun 𝕜 ⟨a, b⟩ R Z τ m l => ?_⟩
  obtain ⟨n₁, Y₁, _, M₁, D₁, U₁, -, E₁⟩ := w₁.exists_partition R L₁.bounded subset_closure L₁.measurable_window
  obtain ⟨n₂, Y₂, _, M₂, D₂, U₂, -, E₂⟩ := w₂.exists_partition R L₂.bounded subset_closure L₂.measurable_window
  refine in_of_partition _ (B := fun k : Fin n₁ × Fin n₂ => e.base.fst ⁻¹' Y₁ k.1 ∩ e.base.snd ⁻¹' Y₂ k.2) m
    (fun k => (e.continuous_fst.measurable (M₁ _)).inter (e.continuous_snd.measurable (M₂ _)))
    (fun k k' n => disjoint_left.2 fun g a b => n (Prod.ext (D₁.eq (not_disjoint_iff.2 ⟨_, a.1, b.1⟩)) (D₂.eq (not_disjoint_iff.2 ⟨_, a.2, b.2⟩))))
    (by ext; simp [h.window, ← U₁, ← U₂]) fun k g ⟨p, q⟩ => ?_
  have : ⇑(L.only (e.base.fst ⁻¹' Y₁ k.1 ∩ e.base.snd ⁻¹' Y₂ k.2) (h.tens t s)) = fun z => L₂.cut (Y₂ k.2) * t (e.leaf.snd z) * (L₁.cut (Y₁ k.1) * s (e.leaf.fst z)) := by
    ext1 z
    rw [only_apply, h.cut (M₁ _) (M₂ _), ((L₁.cut_on_allSites _).commute (L₂.cut_on_allSites _) h.disjoint).eq,
      h.tens_apply o, mul_assoc, mul_assoc, ((avoids_self (o _)).commute_cut _).left_comm]
  rw [this]
  exact h.in_tens (t := fun w => L₂.cut (Y₂ k.2) * t w) (s := fun y => L₁.cut (Y₁ k.1) * s y)
    (fun w => ((L₂.cut_on_allSites _).mono h.disjoint.subset_compl_left).mul (o w))
    (a R _ (ρ₁ · (e.base.fst g)) (M₁ _) (.of_forall fun i g' m z n => ((E₁ _ _ m.1 i n).trans (E₁ _ _ q.1 i n).symm).le))
    (b R _ (ρ₂ · (e.base.snd g)) (M₂ _) (.of_forall fun i g' m z n => ((E₂ _ _ m.1 i n).trans (E₂ _ _ q.2 i n).symm).le))
    (l.mono fun i l => l g ⟨p, h.window.ge ⟨U₁.le (mem_iUnion_of_mem _ q.1), U₂.le (mem_iUnion_of_mem _ q.2)⟩⟩)

theorem tens_mem_lat (o : IsOff L₁.allSites t) (w₁ : IsNearWeight ρ₁) (w₂ : IsNearWeight ρ₂) (m : s ∈ L₁.lat j₁ ρ₁) (n : t ∈ L₂.lat j₂ ρ₂) :
    h.tens t s ∈ L.lat (e.cocycle j₁ j₂) (e.weight ρ₁ ρ₂) := by
  have := X.transversal.borel; have := X₁.transversal.borel; have := X₂.transversal.borel
  obtain ⟨m, u, l, a⟩ := m
  obtain ⟨⟨τ₁, w₁, c₁⟩, τ₂, w₂, c₂⟩ := And.intro (w₁ (-u / 5) (by linarith)) (w₂ (-u / 5) (by linarith))
  refine ⟨h.tens_mem_sections o m n.1, u / 5, by linarith, Le.close (v := u + -u / 5 + -u / 5) ?_
    ((c₁.comp e.base.fst e.leaf.fst).mul (c₂.comp e.base.snd e.leaf.snd)).symm (by linarith)⟩
  refine (h.le_tens o (w₁.bulk _) (w₂.bulk _) (Le.close a c₁ le_rfl) (Label.le_of_mem_lat (Label.lat_close c₂ n))).trans fun i g z => le_of_eq ?_
  simp only [Factors.weight, Pi.mul_apply, bulk, size_add]; ring

end IsProduct
end SteinbergRankThree.Lam
