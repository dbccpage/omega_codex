import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.TwistedModule
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.UntwistedLattices
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Multiplicativity
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.ComplementaryParts

noncomputable section
namespace SteinbergRankThree.Bundles.Leading
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory Twist
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Δ H I A B κ : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  [Group Δ] [MulAction Δ P] [MulAction Δ H] [Fintype I] [Fintype A] [Fintype B]

@[simps] def evalMap (a : A) : Map (A → P) (A → Δ) (A → H) P Δ H :=
  ⟨Pi.evalMonoidHom _ a, (· a), (· a), isFn_apply a, continuous_apply a, measurable_pi_apply a, fun _ _ => rfl, fun _ _ => rfl⟩

instance (L : Jets K P) : Nonsingular K L.Fun := .of_forms L.jetAt fun _ h => Jets.Fun.ext h

variable [TatePeriod]

@[simps] def tuple (x : A → Map P Δ H Hs Γ G) (y : B → Map P Δ H Clˣ Period Odometer) : Map P Δ H (Pt A B) (ProductGroup A B) (Tr A B) where
  hom := .mk' (fun γ => .mk (x · |>.hom γ) (y · |>.hom γ)) fun _ _ => ProductGroup.ext (by simp) (by simp)
  leaf z := .mk (x · |>.leaf z) (y · |>.leaf z)
  base g := .mk (x · |>.base g) (y · |>.base g)
  isFn := Pt.isFn_mk (x · |>.isFn) (y · |>.isFn)
  continuous := continuous_pi fun | .inl a => (x a).continuous | .inr b => (y b).continuous
  measurable := measurable_pi_iff.2 fun | .inl a => (x a).measurable | .inr b => (y b).measurable
  leaf_smul _ _ := Pt.ext (x · |>.leaf_smul ..) (y · |>.leaf_smul ..)
  base_smul _ _ := Tr.ext (x · |>.base_smul ..) (y · |>.base_smul ..)

variable (A B) in
def nefSubmonoid : AddSubmonoid (Line.tame (Tr A B) (polar A B)) := ⟨⟨{μ | μ.1.Nef}, Line.Nef.add⟩, Line.Nef.zero⟩

@[simps!] def pullWt (a : A → I) (b : B → I × Fin 2) : Line.tame (Tr A B) (polar A B) →+ (weights I).Λ :=
  .mk' (fun μ => (⟨_, (Map.pull a b).tame (Map.tame_pull a b) μ.2⟩, 0)) fun _ _ => Prod.ext rfl (by simp)

def halfWt : nefSubmonoid I Empty →+ (weights I).nef := ((pullWt id Empty.elim).comp (nefSubmonoid ..).subtype).codRestrict _ fun μ => ⟨Map.nef _ μ.2, le_rfl⟩

def toriWt : nefSubmonoid Empty (I × Fin 2) × (I →₀ ℕ) →+ (weights I).nef where
  toFun ν := ⟨((pullWt Empty.elim id ν.1.1).1, (ν.2 ·)), Map.nef _ ν.1.2, fun _ => Int.natCast_nonneg _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem isLat_twist [IsLamination P Δ H] {τ : Twist K} {L : Label K P Δ H} (X : τ.Setup L I) (r : τ.Regular) {j ρ} (f : IsNefApproximable j ρ) (c) :
    IsLat (X.lat j ρ c) := by
  unfold Setup.lat
  induction c using degree_induction with
  | zero => simp only [Setup.twist_zero, Setup.solutions, ← LinearMap.ker_pi]; exact (L.isLat_lat (f.mul (X.isFair_cocycle_weight _))).inf_ker _
  | succ a c h =>
    rw [X.twist_succ (r X).commute]
    exact (congrArg _ (eq_of_forall_ge_iff (by simp))).mp ((h.map ((X.pencil a 0).restrictScalars _)).sup (h.map ((X.pencil a 1).restrictScalars _)))

variable [DecidableEq A] [DecidableEq I] {τ : Twist K} {Z : τ.Stage I} (R : Z.Row A) {D : ThickGraphForest σ A κ} {w : A → ℝ} {r : Sheaf σ A}

abbrev halves := Label.pi _ R.apart
abbrev tori : Label K (I × Fin 2 → Clˣ) (I × Fin 2 → Period) (I × Fin 2 → Odometer) := .pi Z.torus fun _ _ n => R.apart_all (Sum.inr_injective.ne n)

theorem kinds : IsProduct (Pt.kinds A _) R.pi (halves R) (tori R) := isProduct_kinds _ _ _ (fun _ => rfl) fun _ => rfl

abbrev activeMap : Map (A → Hs) (A → Γ) (A → G) (Pt I Empty) (ProductGroup I Empty) (Tr I Empty) := tuple (evalMap <| R.active ·) Empty.elim

variable (w r) in
abbrev halfLat (μ : ProductLine I Empty) :=
  (halves R).lat (.pi (canonical <| w ·) * ((activeMap R).line μ).cocycle 1) (piWeight (metric <| w ·) * r * ((activeMap R).line μ).weight 1)

theorem isFair_halfSpaceWeight (h : r.Wide w) (μ : nefSubmonoid I Empty) :
    IsNefApproximable (.pi (canonical <| w ·) * ((activeMap R).line μ.1).cocycle 1) (piWeight (metric <| w ·) * r * ((activeMap R).line μ.1).weight 1) :=
  let ⟨_, l, n⟩ := h; ((n.isWide l).isGood (n.keeps_mul w)).isNefApproximable_of_isGood.mul ((Map.nef _ μ.2).isFair_of_nef 1)

variable [τ.Sound]

abbrev toriSetup : τ.Setup (tori R) I :=
  ⟨fun a k => .eval (a, k), Z.copy, R.toOver.apart, fun a => (Set.disjoint_union_right.1 ((kinds R).allSites ▸ R.toOver.avoid a)).2⟩

def degree : nefSubmonoid Empty (I × Fin 2) × (I →₀ ℕ) →+ Additive (Cocycle σ (I × Fin 2 → Clˣ) (I × Fin 2 → Period)) × (I →₀ ℕ) :=
  .prodMap (.mk' (fun ν => .ofMul (((tuple (H := _ → Odometer) Empty.elim evalMap).line ν.1.1).cocycle 1)) fun _ _ =>
    (congrArg (Line.cocycle · 1) (map_add ..)).trans (Line.add_cocycle ..)) (.id _)

private theorem weight_eq (μ ν) (t) : letI e := Pt.kinds A (I × Fin 2)
    Sheaf.weight _ w r * ((e.proj.line μ).weight 1 * (e.symm.proj.line ν).weight 1) * R.toOver.setup.weight t =
      e.symm.weight ((toriPolar _).weight 1 * ν.weight 1 * (toriSetup R).weight t) (piWeight (metric <| w ·) * r * μ.weight 1) := by
  have k (a b c d e : ℝ≥0) {b'} (h : b = b') : a * b * (c * d) * e = b' * d * e * (a * c) := by rw [h]; ring
  ext : 3
  simp only [Pi.mul_apply, Sheaf.weight, Factors.weight, Setup.weight, Finset.prod_apply]
  exact k _ _ _ _ _ (Finset.prod_pow ..)

theorem exists_tensor (h : D.Wide w) (ν) : ∃ S N, IsLat N ∧ realModuleDim₂ (.span (Bop K)ᵐᵒᵖ (N : Set (tori R).Fun)) =
    (toriSetup R).count ((toriPolar _).cocycle 1) (degree ν) ∧ ∀ 𝔉 μ,
      (kinds R).symm.IsTensor S ((R.sum h 𝔉).obj (halfWt μ + toriWt ν)) N (𝔉.sup fun F => halfLat R w (D.mono F) μ.1) := by
  let Y := toriSetup R
  let π : Map _ _ (_ → Odometer) (Pt Empty (I × Fin 2)) _ _ := tuple Empty.elim evalMap
  have f := ((toriPolar _).isGood (σ := σ) one_pos).isNefApproximable_of_isGood.mul ((π.nef ν.1.2).isFair_of_nef 1)
  let S := (tori R).allSites ∪ ⋃ a, Z.copy a '' τ.sites
  refine ⟨S, _, isLat_twist Y Sound.regular f ν.2, Y.count_eq (.mul ⟨Polarisation.isMetric .., Polarisation.keeps_weight _ _⟩ ⟨Line.isMetric .., Line.keeps_weight _ _⟩) _,
    fun 𝔉 μ => ?_⟩
  have c : S.Countable := ((tori R).countable.union (tori R).chart.sites.countable_toSet).union (Set.countable_iUnion fun _ => τ.countable.image _)
  have l : (tori R).allSites ⊆ S := Set.subset_union_left
  have d : Disjoint (halves R).allSites S := (kinds R).disjoint.union_right
    (Set.disjoint_iUnion_right.2 fun a => (Set.disjoint_union_right.1 ((kinds R).allSites ▸ R.toOver.avoid a)).1.symm)
  let e := Pt.kinds A (I × Fin 2)
  have n : R.toOver.map.line (halfWt μ + toriWt ν).1.1 = e.proj.line ((activeMap R).line μ.1) + e.symm.proj.line (π.line ν.1.1) := by
    refine (R.toOver.map.line.map_add ..).trans (congrArg₂ _ ?_ ?_) <;> ext
    exacts [congrArg₂ μ.1.1.factor (ProductGroup.ext (fun _ => rfl) nofun) (Pt.ext (fun _ => rfl) nofun),
      congrArg₂ μ.1.1.log (Tr.ext (fun _ => rfl) nofun) (Pt.ext (fun _ => rfl) nofun),
      congrArg₂ ν.1.1.1.factor (ProductGroup.ext nofun fun _ => rfl) (Pt.ext nofun fun _ => rfl),
      congrArg₂ ν.1.1.1.log (Tr.ext nofun fun _ => rfl) (Pt.ext nofun fun _ => rfl)]
  have t (F) : (kinds R).symm.IsTensor S (R.toOver.obj (Sheaf.cocycle _ w) (Sheaf.weight _ w (D.mono F)) (halfWt μ + toriWt ν).1)
      (Y.lat ((toriPolar _).cocycle 1 * (π.line ν.1.1).cocycle 1) ((toriPolar _).weight 1 * (π.line ν.1.1).weight 1) ν.2) (halfLat R w (D.mono F) μ.1) := by
    have g := isFair_halfSpaceWeight R (h F) μ
    unfold Over.obj Setup.lat
    convert IsProduct.IsTensor.twist (h := (kinds R).symm) (X := R.toOver.setup) (X₁ := Y) (X₂ := ⟨Empty.elim, Empty.elim, Subsingleton.pairwise, nofun⟩)
      ⟨(tori R).actsOff c l, l, (tori R).stableOff_lat l, (halves R).offLat_lat g c d, (kinds R).symm.map_slices (f.mul (Y.isFair_cocycle_weight τ.margin)) g c l d⟩
      Sound.regular (.sumEmpty I Empty) ⟨fun _ => rfl, fun _ _ _ => rfl⟩ ⟨nofun, nofun⟩ (fun a _ m => .inr (Set.mem_iUnion.2 ⟨a, m⟩)) d nofun ν.2 using 1
    · rw [n, Line.add_cocycle, Line.add_weight]; congr 1
      · congr 1
        · ext; simp [Sheaf.cocycle, Setup.cocycle, Character.cocycle, Finset.prod_pow, e, Y]; ring
        · exact weight_eq R ..
      · ext a; exact congrArg Int.toNat (zero_add (ν.2 a : ℤ))
    · simp
    · rw [Subsingleton.elim (Finsupp.equivFunOnFinite.symm _ : Empty →₀ ℕ) 0]; simp [Setup.solutions]
  induction 𝔉 using Finset.cons_induction with
  | empty => exact { t ∅ with off := by simpa using .bot, eq := (Submodule.map_bot _).trans (by simp [(t ∅).acts.tensor_bot]) }
  | cons F _ _ n => simp only [Stage.Row.sum, Finset.sup_cons]; exact (t F).sup_second n

theorem isLat_half (h : D.Wide w) (𝔉 : Finset _) (μ : nefSubmonoid I Empty) : IsLat (𝔉.sup fun F => halfLat R w (D.mono F) μ.1) :=
  Finset.sup_induction .bot (fun _ a _ => a.sup) fun F _ => Label.isLat_lat _ (isFair_halfSpaceWeight R (h F) μ)

theorem rlen_eq_sum_halfLat_mul_count (h : D.Wide w) (𝔉) {a b : nefSubmonoid I Empty} (e : a.1.1.factor = b.1.1.factor) (l : a.1.1.log ≤ b.1.1.log) (ν) :
    rlen ((R.sum h 𝔉).obj (halfWt b + toriWt ν)) ((R.sum h 𝔉).obj (halfWt a + toriWt ν)) =
      rlen (𝔉.sup fun F => halfLat R w (D.mono F) b.1) (𝔉.sup fun F => halfLat R w (D.mono F) a.1) *
        (toriSetup R).count ((toriPolar _).cocycle 1) (degree ν) := by
  obtain ⟨S, N, i, d, t⟩ := exists_tensor R h ν
  have s := t 𝔉 b
  have c : ((activeMap R).line a.1).cocycle (σ := σ) 1 = ((activeMap R).line b.1).cocycle 1 := by ext; simp [e]
  rw [← d, ← one_mul (realModuleDim₂ _), ← i.rlen_deep_eq_mul_rdim zero_le_one, rlen, ← relLength_map_eq (kinds R).symm.slices_injective, s.eq, (t 𝔉 a).eq,
    s.acts.relLength_tensor s.stable ⟨s.off, (t 𝔉 a).off, Submodule.map_mono (Finset.sup_mono_fun fun F _ => ?_), ?_⟩ (i.relLength_ne_top ⟨1, le_rfl⟩),
    relLength_map_eq (f := (halves R).family) DFunLike.coe_injective]
  · exact ENNReal.toReal_mul
  swap; · rw [halfLat, c]; exact (halves R).lat_mono (.of_forall fun i g z => mul_le_mul_right (pow_le_pow_left' (Torus.rpow_le_iff.2 (l _ _)) _) _)
  refine ((isLat_half R h 𝔉 b).shallow ?_).imp fun _ l => (map_deep ..).ge.trans (Submodule.map_mono l)
  obtain ⟨t, k⟩ := Line.exists_weight_le (σ := σ) (μ := (activeMap R).line b.1) (ν := (activeMap R).line a.1) (fun _ _ => congrFun₂ e.symm ..) 1
  suffices ∀ F, halfLat R w (D.mono F) b.1 ≤ (Submodule.span (Bop K)ᵐᵒᵖ (halfLat R w (D.mono F) a.1 : Set (halves R).Fun)).restrictScalars _ from
    fun _ k => (Finset.sup_le fun F m _ n => Submodule.span_mono (Finset.le_sup (f := fun F => halfLat R w (D.mono F) a.1) m) (this F n) :
      𝔉.sup (fun F => halfLat R w (D.mono F) b.1) ≤ (Submodule.span (Bop K)ᵐᵒᵖ (SetLike.coe (𝔉.sup fun F => halfLat R w (D.mono F) a.1))).restrictScalars _) k
  intro F x ⟨n, u, _, l⟩
  rw [Label.span_lat, c]
  lamination_instances (A → Hs) (A → Γ) (A → G)
  exact ⟨n, Cuts.mem_span_le.2 ⟨u + t, l.mono fun _ => k.mono fun i k g _ z _ => by
    simp only [Pi.mul_apply, size_add]; grw [k]; exact le_of_eq (by ring)⟩⟩

theorem rlen_eq_sum_span_halfLat_mul_count (h : D.Wide w) (𝔉 μ ν) : rlen ((R.sum h 𝔉).obj (halfWt μ + toriWt ν)) (deep 1 ((R.sum h 𝔉).obj (halfWt μ + toriWt ν))) =
    realModuleDim₂ (𝔉.sup fun F => .span (Bop K)ᵐᵒᵖ (halfLat R w (D.mono F) μ.1 : Set (halves R).Fun)) * (toriSetup R).count ((toriPolar _).cocycle 1) (degree ν) := by
  obtain ⟨S, N, i, d, t⟩ := exists_tensor R h ν
  have t := t 𝔉 μ
  rw [← d, ← one_mul (realModuleDim₂ (.span ..)), ← i.rlen_deep_eq_mul_rdim zero_le_one, rlen, ← relLength_map_eq (kinds R).symm.slices_injective, map_deep, t.eq, ← t.acts.tensor_deep,
    t.acts.relLength_tensor t.stable ⟨t.off, t.off.deep 1, (deep_mono zero_le_one le_rfl).trans_eq (deep_zero _), 1, le_rfl⟩ (i.relLength_ne_top ⟨1, le_rfl⟩),
    ← map_deep, relLength_map_eq (f := (halves R).family) DFunLike.coe_injective, ENNReal.toReal_mul, ← rlen, (isLat_half R h 𝔉 μ).rlen_deep_eq_mul_rdim zero_le_one, one_mul]
  refine congrArg (realModuleDim₂ · * _) (eq_of_forall_ge_iff fun M => Submodule.span_le.trans ?_)
  simp only [Finset.sup_le_iff, Submodule.span_le]; exact Finset.sup_le_iff (a := M.restrictScalars (UnitBallSubring₆ K))

theorem halfLat_power (h : r.Wide w) (c : I) (n : ℕ) : halfLat R w r (n • (Map.x Empty c).line (Lam.polarisation.line G)) =
    letI v := Function.update w (R.active c) (w (R.active c) + (2 * n : ℕ)); (halves R).lat (.pi (canonical <| v ·)) (piWeight (metric <| v ·) * r) := by
  have e : ∀ᶠ i : σ in σ.𝒰, ∀ (M : Type) [CommMonoid M] (x : A → M) (u : M), (∏ a, x a ^ expo (w a) i) * u * ((x (R.active c) ^ 2) ^ n) ^ expo 1 i =
      (∏ a, x a ^ expo (Function.update w (R.active c) (w (R.active c) + (2 * n : ℕ)) a) i) * u := by
    have ⟨_, l, k⟩ := h
    filter_upwards [scaledExponent_add ((k.nonneg _).trans (l (R.active c)).le) (2 * n).cast_nonneg, eventually_exponent_nat_mul (2 * n) 1] with i e f M _ x u
    rw [mul_one] at f
    rw [mul_right_comm, ← Fintype.prod_ite_eq' (R.active c) fun a => ((x a ^ 2) ^ n) ^ expo 1 i, ← Finset.prod_mul_distrib]
    congr! 2 with a; split_ifs with o
    · simp only [o, Function.update_self, e, f, pow_add, pow_mul]
    · simp [o]
  refine Label.lat_congr (fun γ => e.mono fun i e => funext fun z => ?_) (.of_eq (e.mono fun i e g z => ?_))
  · have := e _ (fun a => ((z a).factor (unitMat (γ a))⁻¹)⁻¹ ^ 3) 1
    simp only [← pow_mul _ 3, mul_one] at this
    simp only [Cocycle.mul_apply, map_nsmul, Line.cocycle_toFun, Line.factor_nsmul]; exact this
  · have o (μ : Line (A → Hs) (A → Γ) (A → G)) : (n • μ).ω g z = μ.ω g z ^ n := by rw [Line.ω, Line.log_nsmul, mul_comm, NNReal.rpow_mul_natCast]; rfl
    simp only [Pi.mul_apply, map_nsmul, Line.weight, o, Map.ω_line, ω_line]; exact e _ (fun a => canon (z a)) _

end SteinbergRankThree.Bundles.Leading
