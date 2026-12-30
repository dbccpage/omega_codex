import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.Charts
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.ThickGraphIdeals
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.OperatorsOnPoints

namespace SteinbergForms.Lam.Turn
open Maass SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Rotation Filter Function Finset IsUltrametricDist
open SteinbergForms.Lam.Lists (expand staircaseJets piJets)
open MvPowerSeries (coeff X)
open SteinbergRankThree (ℓ)
open scoped NNReal

noncomputable section
variable [Datum] {σ : Scale} {k R : ℕ} {z : Hs₂} {g : LeafGroup}

def edge (x : LeafGroup × Hs₂) (a : Fin 3) : Edge (Fin 3) := ⟨if a = 2 then .inl 0 else .inr x, a⟩
def turned (γ : Γ) (a : Fin 3) : D'ˣ := if a = 0 then 1 else γ

theorem isBox_edge (x γ a) : Diag.IsBox (slot a) (fun j y => (edge x a).base (turned γ a) y j) ((edge x a).dist (turned γ a)) :=
  Diag.isBox (e := edge x a) (by fin_cases a <;> simp [edge]) _

def along (x : LeafGroup × Hs₂) (γ : Γ) (t : Fin 3 → Width) (a : Fin 3) := Diag.both (σ := σ) (slot a) (fun j y => (edge x a).base (turned γ a) y j) (t a) 0

def node (x γ t) (i : σ) (f) := along x γ t 0 i (along x γ t 1 i (along x γ t 2 i f))

theorem isOper_along (x γ t a) : IsOper (along (σ := σ) x γ t a) := (isBox_edge x γ a).isOper _ _
theorem isOper_node (x γ t) : IsOper (node (σ := σ) x γ t) := (isOper_along x γ t 0).comp ((isOper_along x γ t 1).comp (isOper_along x γ t 2))

theorem isFn_base {𝕜 : Coef} (h : 𝕜.Has z) (a δ j) : IsFn 𝕜 fun y => (edge (g, z) a).base δ y j :=
  (isFn_apply j).comp (isFn_pair_smul (by unfold edge; split; exacts [isFn_apply _, isFn_point h]) _)

theorem isLinear_node {𝕜 : Coef} (h : 𝕜.Has z) (γ t) (i : σ) : IsLinear 𝕜 (node (g, z) γ t i) :=
  have l (a) : IsLinear 𝕜 (along (g, z) γ t a i) := ((slot a _).isLinear (isFn_base h a _ _) _).comp ((slot a _).isLinear (isFn_base h a _ _) _)
  (l 0).comp ((l 1).comp (l 2))

abbrev Slots (k : ℕ) := Fin k × Fin 3 × Fin 2
abbrev Vars (k : ℕ) := Σ (_ : Fin k) (_ : Fin 3) (_ : Fin 2), Fin m

@[simps] def layout (k : ℕ) : Layout (Slots k) (Vars k) where
  side e := e.2.2
  moves e := e.2.1 ≠ 0
  parent e := if e.2.1 = 2 then some (e.1, 0, e.2.2) else none
  block t := (t.1, t.2.1, t.2.2.1)
  fixed {e p} := by rw [Option.ite_none_right_eq_some]; rintro ⟨-, ⟨⟩⟩; simp

theorem isFn_nest : IsFn ⊥ fun (y : Slots k → Hs m) l a j => y (l, a, j) := isFn_pi fun _ => isFn_pi fun _ => isFn_pi fun _ => isFn_apply _

def flatten (k : ℕ) : Reg (Fin k → Fin 3 → Hs₂) →ₐ[Cl] Reg (Slots k → Hs m) := isFn_nest.isReg.pull

theorem sub_base_mem (γ : Γ) (l : Fin k) (a j v) (r : IsReg fun y => (edge (g, z) a).base (turned γ a) y j) :
    mover ((layout k).each (Γ.toSL γ)) (flatten k (fromFactor l (entry a j v - r.pull (co v)))) ∈ (layout k).ideal z (l, a, j) := by
  refine (congrArg (· ∈ _) ?_).mp <| sub_mem_of_co (I := (layout k).ideal z (l, a, j)) (φ := fromFactor (l, a, j))
    (ψ := if a = 2 then fromFactor (l, 0, j) else (isReg_const (z j)).pull) (fun v => Ideal.subset_span ⟨v, by simp only [layout_parent]; split <;> rfl⟩)
    ((Hs.isFn_smul (𝕜 := ⊥) isFn_id (unitMat (turned γ a) j)).isReg.pull (co v))
  ext; fin_cases a <;> simp [flatten, mover, fromFactor, Layout.each, turned, edge, Edge.base, Hs.sl_smul, Γ.toGL_toSL]

theorem ties_of_ideal_pow_le_ker {Λ : Type} [CommRing Λ] [Algebra Cl Λ] (π : Reg (Slots k → Hs m) →ₐ[Cl] Λ) (γ : Γ) (t : Fin 3 → Width) (i : σ)
    (h : ∀ e, (layout k).ideal z e ^ expo (t e.2.1 e.2.2) i ≤ RingHom.ker π) :
    letI φ := π.comp ((mover ((layout k).each (Γ.toSL γ))).comp (flatten k)); OperatorRelatesPoints φ φ (onFactors fun _ => node (g, z) γ t i) := by
  set φ := π.comp ((mover ((layout k).each (Γ.toSL γ))).comp (flatten k))
  obtain ⟨𝕜, has⟩ := (Coef.eventually_has z).exists
  have one (l a j) : OperatorRelatesPoints (φ.comp (fromFactor l)) (φ.comp (fromFactor l)) ((slot a j).poly (expo (t a j) i) fun y => (edge (g, z) a).base (turned γ a) y j) := by
    refine ties_poly_of_nilpotent (I := ((layout k).ideal z (l, a, j)).map π) (isFn_base (g := g) has a (turned γ a) j).isReg ((isBox_edge (g, z) γ a).axis j).indep ?_ fun v => ?_
    · rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]; exact h (l, a, j)
    · rw [← map_sub]; exact Ideal.mem_map_of_mem π (sub_base_mem γ l a j v _)
  replace one (l a) : OperatorRelatesPoints _ _ (along (g, z) γ t a i) := (one l a (0 + 1)).comp (one l a 0)
  exact ties_onFactors_of_isLinear (𝕜₀ := 𝕜) (fun _ l => isLinear_node (g := g) (fun v => l (has v)) γ t i) fun l => (one l 0).comp ((one l 1).comp (one l 2))

theorem sub_node_mem (γ : Γ) (t) (i : σ) (f : Reg (Fin k → Fin 3 → Hs₂)) : ∃ f' : Reg _, f'.1 = onFactors (fun _ => node (g, z) γ t i) f.1 ∧
    mover ((layout k).each (Γ.toSL γ)) (flatten k f - flatten k f') ∈ ⨆ e, (layout k).ideal z e ^ expo (t e.2.1 e.2.2) i := by
  obtain ⟨Λ, _, _, π, ker⟩ := exists_kernel (⨆ e, (layout k).ideal z e ^ expo (t e.2.1 e.2.2) i)
  obtain ⟨f', a, b⟩ := ties_of_ideal_pow_le_ker (g := g) π γ t i (iSup_le_iff.1 ker.ge) f
  exact ⟨f', a, by rw [← ker, map_sub, RingHom.sub_mem_ker_iff]; exact b.symm⟩

def jetBox (k : ℕ) (t : Fin 3 → Width) (i : σ) : Finset (Vars k →₀ ℕ) := piJets fun _ : Fin k => piJets fun a => staircaseJets m {t a} i

theorem mem_jetBox {t} {i : σ} {d} : d ∈ jetBox k t i ↔ ∀ e, ∑ v with (layout k).block v = e, d v < expo (t e.2.1 e.2.2) i := by
  refine Lists.mem_piJets.trans (.trans (forall_congr' fun l => Lists.mem_piJets.trans (.trans (forall_congr' fun a => ?_) Prod.forall.symm)) Prod.forall.symm)
  simp [Lists.mem_staircaseJets, Lists.orders, Finsupp.degree_eq_sum, sum_filter, Fintype.sum_sigma, ite_and, Finsupp.split_apply]

theorem onFactors_expand {P ι : Type} [Leaf P] [Fintype ι] [DecidableEq ι] {A : ι → σ → _} {D : ι → σ → _} {y : P} (o : ∀ a, IsOper (A a)) (s : ∀ a, Lists.IsShort (D a))
    (h : ∀ a, ∀ᶠ i in σ.𝒰, ∀ 𝕜 f, IsFn 𝕜 f → A a i f = expand (D a i) y f) :
    ∀ᶠ i in σ.𝒰, ∀ 𝕜 f, IsFn 𝕜 f → onFactors (P := fun _ => P) (A · i) f = expand (piJets (D · i)) (fun _ => y) f :=
  (IsOper.onFactors (P := fun _ => P) o).ext_outer ((Lists.IsShort.pi s).isOper (isFn_point (Coef.eventually_has fun _ => y).exists.choose_spec)) <| by
    filter_upwards [IsOper.onFactors_outer (P := fun _ => P) o, eventually_all.2 h] with i e h f k
    simp only [e _ _ k, h _ _ _ (k _)]; exact funext fun _ => (Lists.expand_outer k ..).symm

def IsChart (z : Hs₂) (A : Fin 2 → Fin m → Fin m → Cl) (φ : Reg (Fin k → Fin 3 → Hs₂) →ₐ[Cl] MvPowerSeries (Vars k) Cl) : Prop := ∀ l a j v,
  φ (fromFactor l (entry a j v)) = .C (coord (z j) v) + X ⟨l, a, j, v⟩ + if a = 2 then ∑ b, A j v b • X ⟨l, 0, j, b⟩ else 0

theorem exists_chart (k z A) : ∃ φ, IsChart (k := k) z A φ := by
  let x (v : Vars k) : MvPowerSeries (Vars k) Cl :=
    MvPowerSeries.C (coord (z v.2.2.1) v.2.2.2) + X v + if v.2.1 = 2 then ∑ b, A v.2.2.1 v.2.2.2 b • X (⟨v.1, 0, v.2.2.1, b⟩ : Vars k) else 0
  obtain ⟨φ, h⟩ := exists_series (fun (_ : Fin k) (_ : Fin 3) => z) x fun v : Vars k => by unfold x; split_ifs <;> simp
  exact ⟨φ, fun l a j v => h (Sigma.mk l ⟨a, j, v⟩)⟩

theorem IsChart.coeff_eq {n n' j} {ξ : Fin m → Fin n} {ζ : Fin m → Fin n'} {φ} (h : IsChart (k := k) z (fun s v b => if s = j then (ζ v).1 * (ξ b).1 else 0) φ)
    {t : Fin 3 → Width} {D} (p : ∀ a, (t a).Pos) (le : t 0 j + t 2 j ≤ D) : ∀ᶠ i : σ in σ.𝒰, ∀ f : Reg _, ∀ d ∈ jetBox k t i,
      coeff d (taylor (fun (_ : Fin k) (_ : Fin 3) => z) (onFactors (fun _ => tilt z j D ξ ζ i) f.1)) = coeff d (φ f) := by
  filter_upwards [(isOper_tilt (σ := σ) z j D ξ ζ).linear.choose_spec, scaledExponent_add (p 0 j).le (p 2 j).le, scaledExponent_mono le] with i lin add le f d box
  let π := Ideal.Quotient.mkₐ Cl (below d (⊥ : Ideal Cl))
  let ψ : _ →ₐ[Cl] MvPowerSeries (Vars k) Cl := taylorHom fun (_ : Fin k) (_ : Fin 3) => z
  have val (l a j v) : ψ (fromFactor l (entry a j v)) = .C (coord (z j) v) + X ⟨l, a, j, v⟩ := taylor_coord (P := Fin k → Fin 3 → Hs₂) _ (Sigma.mk l ⟨a, j, v⟩)
  obtain ⟨f', e, q⟩ := ties_onFactors_of_isLinear (φ := π.comp ψ) (ψ := π.comp φ) lin (fun l => by
    convert ties_shear_of_nilpotent (φ := (π.comp ψ).comp (fromFactor l)) (ψ := (π.comp φ).comp (fromFactor l)) (c := z) (a := 2) (j := j) (n := expo D i)
      (I := (Ideal.span (X '' (univ.filter ((layout k).block · = (l, 0, j)) ∪ univ.filter ((layout k).block · = (l, 2, j)) : Finset (Vars k)))).map (Ideal.Quotient.mk _))
      (fun v => ∑ b, ((ζ v).1 * (ξ b).1 : Cl) • (entry 0 j b - algebraMap _ _ (coord (z j) b))) ?_ (fun v => ?_) fun b s v => ?_ using 1
    · refine congrArg (shear z 2 j _) (funext₂ fun y v => ?_)
      simp [linear, centredCoordinate, sum_mul]; exact sum_congr rfl fun _ _ => by ring
    · rw [← Ideal.map_pow]
      exact Ideal.map_mk_eq_bot_of_le (pow_le_below ((Nat.le.intro sum_union_inter).trans_lt
        ((add_lt_add (mem_jetBox.1 box _) (mem_jetBox.1 box _)).trans_le (add.ge.trans le))) _)
    · rw [← π.commutes, AlgHom.comp_apply, AlgHom.comp_apply, ← map_sub, h, add_assoc, MvPowerSeries.c_eq_algebraMap, add_sub_cancel_left, ite_eq_left rfl]
      exact Ideal.mem_map_of_mem _ (add_mem (Ideal.subset_span ⟨_, by simp, rfl⟩)
        (sum_mem fun b _ => Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨_, by simp, rfl⟩)))
    simp only [AlgHom.comp_apply, ← map_zero π, ← apply_ite π, ← map_add]
    refine congrArg π ?_
    by_cases x : b = 2 <;> by_cases y : s = j <;> simp [h _ _ _ _, val, x, y, MvPowerSeries.c_eq_algebraMap]) f
  rw [← e]; exact sub_eq_zero.1 (Ideal.Quotient.eq.1 q d le_rfl)

def directions (e : Slots k) (a : Fin (m + 1)) (t : Vars k) : Cl :=
  if ((layout k).block t = e ∨ (layout k).parent e = (layout k).block t) ∧ t.2.2.2.castSucc = a then 1 else 0

theorem fits_directions : (layout k).Fits directions where
  last := by simp [directions]
  le _ _ _ := by unfold directions; split <;> simp
  side := by rintro ⟨l, a, j⟩ t b (n : t.2.2.1 ≠ j); simp [directions, n, n.symm]
  off := by rintro ⟨l, a, j⟩ t b n; simp only [directions, n, false_or]; by_cases e : a = 2 <;> simp [e, eq_comm]

theorem IsChart.exists_matrix {A φ} (h : IsChart (k := k) z A φ) : ∃ N : Fin 2 → Length.MatrixEntryIndex₃ m, (∀ j, (N j).mulVec (z j).vec = 0 ∧ N j (.last m) = 0) ∧
    ∀ (e : Slots k) a, φ (fromFactor e.1 (entry e.2.1 e.2.2 a)) = Rotation.lin (coord (z e.2.2) a) fun t =>
      directions e a.castSucc t + if (layout k).moves e ∧ (layout k).block t ≠ e then ∑ b, N e.2.2 a.castSucc b * directions e b t else 0 := by
  refine ⟨fun j => chart (z j) (z j, Fin.snoc (A j) 0) - 1, fun j => ⟨by simp [Matrix.sub_mulVec],
    funext (Fin.lastCases (by simp [chart, Hs.vec_last]) fun b => by simp [b.castSucc_ne_last.symm])⟩, fun ⟨l, a, j⟩ v => ?_⟩
  trans Rotation.lin (coord (z j) v) fun t : Vars k => (if t = ⟨l, a, j, v⟩ then 1 else 0) + if a = 2 ∧ (layout k).block t = (l, 0, j) then A j v t.2.2.2 else 0
  · simp only [h _ _ _ _, Rotation.lin, add_smul, sum_add_distrib, ite_smul, zero_smul, one_smul, sum_ite_eq']; simp [add_assoc, ite_and, Fintype.sum_sigma]
  refine congrArg _ (funext fun ⟨l', a', j', v'⟩ => ?_)
  simp only [directions, ite_and, mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_ite_eq, sum_const_zero]
  obtain rfl | x := eq_or_ne l' l; swap; · simp [x, x.symm]
  obtain rfl | y := eq_or_ne j' j; swap; · simp [y, y.symm]
  fin_cases a <;> fin_cases a' <;> simp [Matrix.one_apply, eq_comm]

theorem exists_graphs (p : 1 ≤ R) : ∃ C > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ {σ : Scale} {k n n' : ℕ} (J : ℕ) {g z j D c} {w t : Fin 3 → Width} {w' η : Width}
    (ξ : Fin m → Fin n) (ζ : Fin m → Fin n') (f : σ → Reg (Fin k → Fin 3 → Hs₂)), z ∈ region Hs₂ R → 0 < k → (∀ a, (t a).Pos) → (∀ a, (w a).Pos) → t 0 j + t 2 j ≤ D →
    (∀ j, (m + 1) * (w 1 j + w 2 j) ≤ w' j ∧ ∑ a, t a j ≤ w' j ∧ θ ^ J * (C * (k * w' j)) < η j) →
    (∀ R, ∀ᶠ i in σ.𝒰, ∀ y ∈ region _ R, ‖(f i).1 y‖₊ ≤ size c i * ∏ l, ∏ a, ∏ j, canon (y l a j) ^ expo (w a j) i) →
    (∀ h : LocalSL, ∃ γ : Γ, (∀ j, ((Γ.toSL γ)⁻¹ * h) j ∈ Rotation.level (2 * R + 1 + J + 1)) ∧
      IsNull fun i => onFactors (fun _ => node (g, z) γ (fun a => if a = 0 then t a else t a + η) i) (f i).1) →
    IsNull fun i => onFactors (fun _ f => onFactors (fun a => cutOff z (t a) i) (tilt z j D ξ ζ i f)) (f i).1 := by
  obtain ⟨C, c₀, θ, o, null⟩ := exists_null m p
  refine ⟨C, c₀, θ, o, fun {σ k n n'} J g z j D c w t w' η ξ ζ f v pk pt pw le big bd dense => ?_⟩
  obtain ⟨φ, chart⟩ := exists_chart k z fun s v b => if s = j then (ζ v).1 * (ξ b).1 else 0
  have pw' (j) : 0 < w' j := (sum_pos (fun a _ => pt a j) univ_nonempty).trans_le (big j).2.1
  have pη (j) : 0 < η j := have := pw' j; have := o.1; lt_trans (by positivity) (big j).2.2
  have small (r) : ∀ᶠ i in σ.𝒰, ∀ d, d ∈ jetBox k t i → ‖coeff d (φ (f i))‖₊ ≤ size r i := Rotation.eventually_forall fun d => by
    obtain ⟨N, ker, eq⟩ := chart.exists_matrix
    have flat : IsFn ⊥ fun (y : Fin k → Fin 3 → Hs₂) (e : Slots k) => y e.1 e.2.1 e.2.2 := by fun_prop
    refine (null (layout k) (z := z) (w := fun j => k * w' j) (η := η) (k := fun i e => expo (w e.2.1 e.2.2) i) (c := c)
      (n := fun i e => expo ((if e.2.1 = 0 then t e.2.1 else t e.2.1 + η) e.2.2) i) (d := fun i => if d i ∈ jetBox k t i then d i else 0)
      (f := fun i => flatten k (f i)) J (mem_region_pi.1 v) (fun j => mul_pos (by positivity) (pw' j)) (fun j => (big j).2.2) (Factor.Forms.isCount_sum _) ?_
      (fun R => (bd R).mono fun i h y r => ?_) (fun h => (dense h).elim fun γ ⟨l, null⟩ => ⟨_, l, ?_⟩) (φ := φ.comp flat.isReg.pull) fits_directions ker eq r).mono
        fun i h k => by rw [ite_eq_left k] at h; exact h
    · filter_upwards [eventually_all.2 fun a => eventually_all.2 fun j => (scaledExponent_pos (σ := σ) (pt a j)).and (scaledExponent_add (pt a j).le (pη j).le),
        eventually_all.2 fun j => (eventually_exponent_nat_mul (σ := σ) k (w' j)).and <| (scaledExponent_mono (big j).1).and <| (eventually_exponent_nat_mul (m + 1) (w 1 j + w 2 j)).and <|
          (scaledExponent_add (pw 1 j).le (pw 2 j).le).and <| (scaledExponent_mono (big j).2.1).and (scaledExponent_sum (S := univ) fun a _ => (pt a j).le)] with i a b
      have box : (if d i ∈ jetBox k t i then d i else 0) ∈ jetBox k t i := by split; exacts [‹_›, mem_jetBox.2 fun e => by simpa using (a _ _).1]
      generalize (if d i ∈ jetBox k t i then d i else 0) = d at box
      rw [mem_jetBox] at box
      refine ⟨fun j => ?_, fun j => ?_, fun e => by by_cases q : e.2.1 = 0 <;> simpa [q, (a _ _).2] using box e⟩ <;> obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := b j
      · push_cast at b₃
        grw [b₁, ← b₂, b₃, b₄]; simp [sum_filter, Fintype.sum_prod_type, Fin.sum_univ_three, mul_add, -Fin.sum_univ_two]
      grw [b₁, ← b₅, b₆]
      refine le_trans (le_of_eq ?_) ((sum_le_sum (s := {e : Slots k | e.2.2 = j}) fun e _ => (box e).le).trans ?_)
      exacts [by rw [sum_fiberwise_eq_sum_filter]; simp, by simp [sum_filter, Fintype.sum_prod_type, -Fin.sum_univ_two]]
    · simpa only [Factor.Forms.canonicalWeightNorm, Fintype.prod_prod_type] using! h (fun l a j => y (l, a, j)) (by simp only [mem_region_pi] at r ⊢; exact fun _ _ _ => r _)
    choose f' e mem using fun i => sub_node_mem (g := g) (z := z) γ (fun a => if a = 0 then t a else t a + η) i (f i)
    exact ⟨fun i => flatten k (f' i), (null.congr (.of_forall fun i => (e i).symm)).comp isFn_nest, .of_forall mem⟩
  have short (a) : Lists.IsShort (staircaseJets (σ := σ) m {t a}) := (Lists.isShape_stair (σ := σ) 𝔾 {t a}).short
  have cut := IsOper.onFactors (P := fun _ => Hs₂) fun a => isOper_cutOff (σ := σ) z (t a)
  have tl := isOper_tilt (σ := σ) z j D ξ ζ
  obtain ⟨N, count, deg⟩ := Lists.IsShort.pi fun _ : Fin k => .pi short
  obtain ⟨𝕜₀, lin⟩ := tl.linear
  intro R' r
  obtain ⟨b, l⟩ := count.pow_le_size (ℓ ^ (R ⊔ R'))
  filter_upwards [small (r - b), l, lin, chart.coeff_eq (σ := σ) pt le, IsOper.onFactors_comp (P := fun _ : Fin k => Fin 3 → Hs₂) (fun _ => cut) fun _ => tl,
    onFactors_expand (fun _ : Fin k => cut) (fun _ => .pi short) fun _ => onFactors_expand (y := z) (fun a => isOper_cutOff z (t a)) short fun _ => .of_forall fun _ _ _ _ => rfl]
    with i small l lin eq comp exp y w
  obtain ⟨𝕜, fn, ge⟩ := (Eventually.and (f i).2 (eventually_ge_atTop 𝕜₀)).exists
  rw [← comp _ _ fn, exp _ _ ((isLinear_onFactors lin ge).isFn fn), ← sub_add_cancel r b, size_add]
  refine nnnorm_sum_le_of_forall_le fun d box => (nnnorm_mul ..).trans_le (mul_le_mul' ((congrArg _ (eq _ d box)).trans_le (small d box)) ?_)
  grw [← l, ← pow_le_pow_right₀ (one_le_pow₀ one_lt_ell.le) (deg i d box), Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum, SteinbergRankThree.monomialAt, nnnorm_prod]
  exact prod_le_prod fun e _ => (nnnorm_pow ..).trans_le (pow_le_pow_left' (nnnorm_sub_le_of_le ((region_mono le_sup_right w).1 e)
    ((region_mono le_sup_left v).1 e.2.2)) _)

end
end SteinbergForms.Lam.Turn
