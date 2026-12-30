import Gln.GaussianModel.SteinbergForms.Minors.Nets.ProductKoszulComplex
import Gln.GaussianModel.SteinbergForms.Minors.Nets.FrameFamilies
import Gln.GaussianModel.SteinbergForms.Minors.Nets.Comap

noncomputable section
namespace SteinbergForms.Minors
open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Picard Function Filter Finset SteinbergForms.Minors.Stars
open SteinbergRankThree.Picard.Stars (Acyclic)
open Cell (simplex)
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι κ Λ V : Type} [Fintype ι] [Fintype κ] [Fintype Λ] [Fintype V]

abbrev Stars.restrict (e : κ → V) : Bundles.Map (V → Hs₂) (V → Γ) (V → LeafGroup) (κ → Hs₂) (κ → Γ) (κ → LeafGroup) where
  hom := ⟨⟨(· ∘ e), rfl⟩, fun _ _ => rfl⟩
  leaf z := z ∘ e
  base g := g ∘ e
  isFn := isFn_pi fun a => isFn_apply (e a)
  continuous := by fun_prop
  measurable := .of_eval fun a => measurable_pi_apply (e a)
  leaf_smul _ _ := rfl
  base_smul _ _ := rfl

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq Λ] {R : Roots K ι} {W : ι → Width} {v w : ℝ}

theorem exists_back {G : DimGroup} (α : Profile G) (x y : G) :
    ∃ β : Profile G, β.peak = α.peak ∧ simplex β = (x • simplex α).about y⁻¹ ∧ (simplex β).supp ⊆ {u | x⁻¹ * u * y ∈ (simplex α).supp} := by
  have e : simplex ((x • α).about y⁻¹) = (x • simplex α).about y⁻¹ := by ext; simp
  exact ⟨_, by simp, e, fun u => by simp [e, Cell.supp_about_eq, Cell.supp_translate_eq, mul_assoc]⟩

variable (ι Λ) in
structure Hanging where
  up : Λ → ι ⊕ Λ
  depth : Λ → ℕ
  depth_lt {b c} : up b = .inr c → depth c < depth b
  α : Λ → Profile 𝔾

namespace Hanging

variable (F : Hanging ι Λ) (R : Roots K ι) (W : ι → Width) (S : Λ → Set Site) (T : ι → Frame K 𝔾 Lam.Point)
  (L : Λ → Frame K 𝔾 Lam.Point)

def netDiagonalSum : K.Sub Unit := univ.sup fun b => (Sum.elim T L (F.up b)).D (L b) (simplex (F.α b))

def load (u : ι ⊕ Λ) : ℝ := ∑ b with F.up b = u, (F.α b).peak

structure Fits : Prop where
  mem (b) : L b ∈ frames K
  subset (b) : (L b).sites ⊆ S b
  countable (b) : (S b).Countable
  apart (i b) : Disjoint (R.sites i) (S b)
  disjoint : Pairwise (Disjoint on S)
  sparse (b) : Lam.Sparse Lam.graphSpread (simplex (G := 𝔾) (F.α b)).supp
  root (i j) : Lam.unitThicknessEdgeWidthCost * F.load (.inl i) < W i j
  wide (b j) : rate * (Lam.unitThicknessEdgeWidthCost * ((F.α b).peak + F.load (.inr b))) < (L b).width j

abbrev edge (b : Λ) : Lam.Edge (ι ⊕ Λ) := ⟨.inl (F.up b), .inr b⟩

omit [Fintype ι] [Fintype Λ] [DecidableEq ι] [DecidableEq Λ] in
theorem forest : Lam.IsForest F.edge := ⟨Sum.inr_injective, Sum.elim 0 (F.depth · + 1), by rintro b (_ | _) <;> simp; exact F.depth_lt⟩

variable {F R W S L}

theorem Fits.acyclic (f : F.Fits R W S L) {h} (T : ℕ → Λ → Framing K) (x : Λ → 𝔾) (lab : ∀ a b, (T a b).label = (T 0 b).label)
    (sub : ∀ a b, (T a b).source.sites ⊆ S b) {B : ℕ → R.At} {d : ℕ → PiLine ι} (holds : ∀ a ≤ h, (B a).Holds W w (d a))
    (e : κ ↪ ι ⊕ Λ) {R₁ : Roots K κ} (A : ℕ → R₁.At) (act : ∀ a i, Sum.elim (B a).framings (T a) (e i) = (A a).framings i)
    (rest : ∀ a, ∀ u ∉ Set.range e, Sum.elim (B a).framings (T a) u = Sum.elim (B (a + 1)).framings (T (a + 1)) u)
    {μ : PiLine κ} {q : Fin h → σ → _} (net : IsNet μ v q) (v0 : 0 < v) (same : ∀ a < h, (A (a + 1)).cocycle.Same ((A a).cocycle * μ.cocycle v))
    (W' : Λ → Width) (wide : ∀ b j, Lam.unitThicknessEdgeWidthCost * ((F.α b).peak + F.load (.inr b)) < W' b j) (le : ∀ a ≤ h, ∀ b, W' b ≤ (T a b).w) {t} (t0 : 0 < t) (ν : PiLine ι)
    (eq : ∀ a ≤ h, ∀ᶠ i : σ in σ.𝒰, ∀ (g : ι ⊕ Λ → LeafGroup) (z : ι ⊕ Λ → Hs₂), spare (fun b => (T a b).w) i (g ∘ .inr) (z ∘ .inr) * (d a).weight w i (g ∘ .inl) (z ∘ .inl) =
      spare W' i (g ∘ .inr) (z ∘ .inr) * ν.weight w i (g ∘ .inl) (z ∘ .inl) * μ.ω (g ∘ e) (z ∘ e) ^ (expo t i + a * expo v i)) :
    letI t a c := ((A a).op (A (a + 1)) (q c)).val; letI X a := (B a).line W w (d a) ⊓ univ.inf fun b => ((T a b).frame.translate (x b)).space
    Acyclic t X ∧ Acyclic t fun a => X a ⊓ F.netDiagonalSum (B a).frame fun b => (T a b).frame.translate (x b) := by
  have this (T : Frame K 𝔾 Lam.Point) (x) : (T.translate x).space = T.space := rfl
  simp only [this]; clear this
  obtain ⟨R₂, C, k⟩ := exists_at (fun a => Sum.elim (B a).framings (T a)) (S := Sum.elim R.sites S) (Sum.rec R.countable f.countable)
    (by rintro (i | i) (j | j) n; exacts [R.disjoint (by simpa using n), f.apart i j, (f.apart j i).symm, f.disjoint (by simpa using n)])
    (fun a => Sum.rec (fun _ => rfl) (lab a)) fun a => Sum.rec (B a).subset (sub a)
  have width (a u) : (C a).w u = (Sum.elim (B a).framings (T a) u).w := congrArg SteinbergForms.Lam.Framing.w (k a u)
  let ρ (a) (i : σ) (g z) := spare W i g z * (d a).weight w i g z / spare (B a).w i g z
  have wt (a) : IsWeight (ρ a) := ((isMetric_spare W).1.mul ((d a).isNef w).1).div (isMetric_spare _)
  choose α peak back supp using fun b => exists_back (G := 𝔾) (F.α b) (x b) (Sum.elim 1 x (F.up b))
  let π := restrict (Sum.inl : ι → ι ⊕ Λ)
  obtain ⟨one, two⟩ := Lam.Nets.acyclic_forest (A := C) (α := α) (W := Sum.elim W W') (ρ := fun a i g z => ρ a i (g ∘ .inl) (z ∘ .inl)) F.forest
    (net.comap (restrict e)) v0 t0 (fun b => ((f.sparse b).translate (x b)⁻¹ (Sum.elim 1 x (F.up b))).mono le_rfl (supp b))
    (by rintro (i | i) j <;> [have := f.root i j; have := wide i j] <;> simpa [Lam.Edge.deg, load, sum_filter, peak, add_mul, sum_add_distrib, add_comm] using this)
    (fun a l u => by rw [width]; cases u; exacts [(holds a l).le _, le a l _]) ((ν.comap π).isNef w) (fun a => (wt a).comp π.continuous π.measurable π.isFn)
    (fun a l => (Cocycle.Keeps.div (j := 1) ((one_mul (B a).cocycle).symm ▸
      ((Cocycle.Keeps.pi fun _ => keeps_metric _).mul ((d a).keeps_weight w)).same (holds a l).same.symm) (.pi fun _ => keeps_metric _)).comap
        π.isFn π.leaf_smul π.base_smul)
    (by simp)
    (fun a l => (eq a l).mono fun i eq g z => by
      have s (W : ι ⊕ Λ → Width) : spare W i g z = spare (W <| .inl ·) i (g ∘ .inl) (z ∘ .inl) * spare (W <| .inr ·) i (g ∘ .inr) (z ∘ .inr) := Fintype.prod_sum_type _
      rw [s, s]; simp only [width, Sum.elim_inl, Sum.elim_inr, ρ]
      rw [mul_right_comm, mul_div_cancel₀ _ (spare_ne_zero _ _ _ _), mul_right_comm, mul_assoc, eq]; simp only [mul_assoc]; rfl)
    (fun a l γ => (same a l (γ ∘ e)).mono fun i s => funext fun z => by
      have := congrFun s (z ∘ e)
      change ∏ u, _ = (∏ u, _) * _ at this ⊢
      simp only [← prod_compl_mul_prod (univ.map e), prod_map, width, act, mul_assoc]
      exact congrArg₂ _ (prod_congr rfl fun u m => by rw [rest a u (by simpa using m)]) this) univ
  have space (a) : (C a).source.space = univ.inf fun u => ((C a).framings u).frame.space := (Label.Source.space_pi ..).trans (inf_univ_eq_iInf _).symm
  have X (a) : (C a).source.sub ((C a).framings.sectionsIn fun i g z => ρ a i (g ∘ .inl) (z ∘ .inl)) = (B a).line W w (d a) ⊓ univ.inf fun b => (T a b).frame.space := by
    have : ((C a).comap .inl).framings = (B a).framings := (SteinbergForms.Lam.DisjointFramings.mk.injEq ..).mpr (funext fun i => k a (.inl i))
    refine ((C a).sub_ideal_comap .inl (wt a)).trans ((congrArg (fun T : DisjointFramings K ι => (C a).source.space ⊓ T.source.sub (T.sectionsIn (ρ a))) this).trans ?_)
    rw [show (B a).framings.source.sub ((B a).framings.sectionsIn (ρ a)) = (B a).line W w (d a) from
      congrArg (B a).sub (funext₃ fun i g z => mul_div_cancel₀ _ (spare_ne_zero _ i g z)), space]
    rw [inf_congr rfl fun u _ => congrArg (·.frame.space) (k a u), inf_univ_eq_iInf, inf_univ_eq_iInf, iInf_sum, inf_right_comm]
    exact congrArg (· ⊓ _) (inf_of_le_right (le_iInf fun i => ((B a).sub_le _).trans ((B a).space_le i)))
  have op (a) (l : a < h) (c y) (m : y ∈ (C a).source.space) :
      ((C a).op (C (a + 1)) fun i g z => q c i (g ∘ e) (z ∘ e)).val y = ((A a).op (A (a + 1)) (q c)).val y := by
    obtain ⟨p, o⟩ := op_eq (A := (C a).comap e) (B := (C (a + 1)).comap e) (fun i => (k ..).trans (act a i)) (fun i => (k ..).trans (act _ i))
      (.of_isSect (net.power c).1 (.trans (fun _ => .of_forall fun _ => by ext; simp) (same a l)))
    obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 m
    rw [p.op_comap fun u n => by rw [k, k, rest a u n], o]
    exact congrArg (fun p : Bop K => ((A a).op (A (a + 1)) (q c)).val (p.val y)) ((C a).source.proj_mul_code (C a).source.sec_mem)
  refine ⟨one.congr (fun a _ => X a) fun a l c y m => op a l c y ((C a).source.sub_le _ m),
    two.congr (fun a _ => ?_) fun a l c y m => op a l c y ((C a).source.sub_le _ m.1)⟩
  refine .trans ?_ (congrArg (· ⊓ _) (X a))
  refine (congrArg (_ ⊓ ·) (?_ : _ = (C a).source.space ⊓ _)).trans ((inf_assoc ..).symm.trans (congrArg (· ⊓ _) (inf_of_le_left ((C a).source.sub_le _))))
  have := spaces_inf_sup (T := fun u => ((C a).framings u).frame) (C a).framings.disjoint F.up .inr (simplex <| α ·) univ univ
  rw [← space] at this
  refine (sup_congr rfl fun b _ => (C a).framings.sub_ker_graph (fun e => F.forest.ne b (congrArg _ e)) _).trans
    (this.symm.trans (congrArg _ (sup_congr rfl fun b _ => ?_)))
  rw [k, k, back]; refine (Frame.D_translate ..).symm.trans (congrArg (Frame.D · _ _) ?_)
  cases F.up b; exacts [Frame.translate_one _, rfl]

end Hanging

end SteinbergForms.Minors
