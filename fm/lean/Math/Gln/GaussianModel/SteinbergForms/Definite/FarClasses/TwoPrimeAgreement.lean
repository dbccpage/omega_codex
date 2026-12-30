import Gln.GaussianModel.SteinbergForms.Definite.FarClasses.OnePrime
import Gln.GaussianModel.SteinbergForms.Crossing.FarClassesAgree

noncomputable section
namespace SteinbergForms.Definite.Far.Port
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Descent Crossing Crossing.Fibres Matrix
open Crossing.Port (supp_app_subset sign_mul_self)

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [IsRich E'] [Tensor Fn] [Complete Fn] [IsRich Fn] {𝔰 : Scope C E} {𝓜₀ : Model 𝔰} [𝓜₀.S.Smooth] {N : Wide} {𝓘 : Pool N} {e : LeafGroup → ℝ}
  {B : Basis 𝓜₀ e} {𝓕 : Functions 𝔾c 𝔰.Sym E' Fn} {𝓜 : 𝓕.Framed} [𝓜.S.Smooth] [𝓜.S.Generating] {X : Canonical.Base 𝓜₀ 𝓜 B.toTower} {q : Quot C} {U : Set Site}
  (x : 𝓘.I) {ρ} (rep : B.Represents (toSym 𝔰 N) ρ) {size b : ℝ}

abbrev aimed (P : Port 𝓘 X q U) (j : Fin 2) {s} (h : (X.L.proj s).1.1 = (1, (P.frob ^ j.1)⁻¹)) (pair : ((X.L.proj s).1.1.2, (X.L.proj s).1.2) ∈ C.pairs) :
    Canonical.Aimed X (hyperfilter ℕ) := letI := P.datum; ⟨(P.hyperfilterRoute₂ j).approach X P.mem Nat.hyperfilter_le_atTop P.large, s, h, pair⟩

section
variable (P : Port 𝓘 X q U) (j : Fin 2) {s : 𝔰.Sym} (h : (X.L.proj s).1.1 = (1, (P.frob ^ j.1)⁻¹)) (pair : ((X.L.proj s).1.1.2, (X.L.proj s).1.2) ∈ C.pairs)

include h pair in
theorem exists_aimed : ∃ A : Canonical.Aimed X (hyperfilter ℕ), A.prime = P.prime ∧ A.sign = Canonical.sign P.width ∧
    (∀ x c, P.𝔭.full.glAt ((X.L.proj s).1.2⁻¹ * c) ∈ integralGL _ → A.HasForm (𝓘.φ x <| · * c)) ∧ ∀ x {l} (null : P.Null x l), ∃ Z,
    A.IsLevel Z (𝓘.φ x <| · * (X.L.proj s).1.2) l ∧ (∀ {size} {y : Terms 𝓜 B.𝒰 size}, y.LiesOn U → A.Avoids y.frame y.rel) ∧ ∀ size w, ∃ D,
      (∀ y i, A.far Z w D y i = (P.track x j null).far size (P.twist j w) (some i) (𝓕.act s y)) ∧ ∀ y : ℕ → _,
        (P.track x j null).Shows size (P.twist j w) (Filter.curry B.𝒰 (hyperfilter ℕ : Filter ℕ)) (some ·.2) (fun j : ℕ × ℕ => 𝓕.act s (y j.1)) → A.Presented Z w D B.𝒰 y := by
  let := P.datum
  refine ⟨P.aimed j h pair, rfl, rfl, fun x c i => ⟨_, _, _, (𝓘.isForm x).mul_right _, (P.trace x).mul_right i, by simp [mul_assoc]⟩,
    fun x {l} null => ⟨fun i => (P.track x j null).Z (some i), ⟨_, _, _, 𝓘.isForm x, P.trace x, fun _ => rfl, null _, fun i =>
    (P.hyperfilterRoute₂ j).side X P.mem (P.isOpen x _ l) ((𝓘.isForm x).ofLabels (P.trace x)) (null _) (some i) ((((P.hyperfilterRoute₂ j).small i).station X P.mem).tubular) (by simp)⟩, 
    fun on => ⟨U, fun i => Set.subset_compl_iff_disjoint_right.1 ((P.track x j null).off (some i)), on⟩, fun size w => ?_⟩⟩
  rw [show P.twist j w = P.width ((X.L.proj s).1.scale * w) from congrArg (fun x => P.width (x * w)) (funext (Fin.forall_fin_two.2 (by simp [h])))]
  exact ⟨_, fun _ _ => rfl, fun _ => id⟩

end

set_option maxHeartbeats 600000 in
theorem agree (test : IsTest N e) (wild : ∃ (h : _) (g : NormOneGroup D FullAdeleRing), 𝓘.φ x (g * h) ≠ 𝓘.φ x h)
    (count : U.Countable) (basis : ∀ k, ∃ t, X.spread.Bundle (B.y k) size t U) (lifts : ∀ s : 𝔰.Sym, s.1.1.1 = 1 → X.spread.Lifts s s)
    (still : Still B (q.f.1.1.ker.subgroupOf (inert 𝔰))) (small : ∀ k, ∀ g ∈ (B.y k).cell.supp, ∀ h ∈ N.group, LeafGroup.conj (Full.toAddr h) g ∈ 𝓜₀.S.nhd)
    (P : Bool → Port 𝓘 X q U) (ne : (P true).prime ≠ (P false).prime) (far : Bool → _) (gives : ∀ k, (P k).Gives b (far k)) (j : Bool → Fin 2) (u : Bool → pairs N C)
    (eq : ∀ k, (u k).1.1 = ((P k).frob ^ (j k).1)⁻¹) : ∃ t > (0 : ℝ), ∀ (f : Bool → 𝓘.I) x, (∀ k, toGroup (u k) • f k = x) →
      ∀ᶠ w in atTop, letI v (k) := (classes rep).ρ (u k) *ᵥ far k w (j k) (f k); v true = (t : ℂ) • v false := by
  have := Unbounded.of_le_atTop B.le_atTop
  have proj (k) : X.L.proj (toSym 𝔰 N (u k)) = _ := (lifts (toSym 𝔰 N (u k)) rfl).1
  have first (k) : (X.L.proj (toSym 𝔰 N (u k))).1.1 = (1, ((P k).frob ^ (j k).1)⁻¹) := by rw [proj]; exact Prod.ext rfl (eq k)
  choose A prime sign has sides using fun k => (P k).exists_aimed (j k) (first k) (by rw [proj]; exact (u k).2.1)
  obtain ⟨_, x', y, wild⟩ := (𝓘.isForm x).exists_translate (P true).𝔭 (P false).𝔭 wild ne (X.L.proj (toSym 𝔰 N (u true))).1.2⁻¹ (X.L.proj (toSym 𝔰 N (u false))).1.2⁻¹
  obtain ⟨t, pos, same⟩ := (A true).proportional (A false) (by rwa [prime, prime]) ⟨_, has _ x _ x', has _ x _ y, by simpa only [one_mul] using wild⟩
  let sg (k) := Canonical.sign (P k).width
  have sq (k) : sg k * sg k = 1 := sign_mul_self _
  let vol (k) := 𝔾c.vol (𝔰.functions.scaling (toSym 𝔰 N (u k))).scale
  have pv (k) : 0 < vol k := 𝔾c.vol_pos (Scaling.scale_pos _)
  have p (k) : 0 < shrink (u k) * vol k := mul_pos (Real.exp_pos _) (pv k)
  refine ⟨_, div_pos (mul_pos pos (p true)) (p false), fun f x' form => ?_⟩
  replace form (k g) : 𝓘.φ (f k) (g * (X.L.proj (toSym 𝔰 N (u k))).1.2) = 𝓘.φ x' g := by rw [proj, ← form k, 𝓘.φ_smul]; rfl
  replace sides (k) := @sides k (f k)
  simp only [form] at sides
  choose ξ gives using fun k => gives k (j k) (f k)
  filter_upwards [same (Cyc.size 𝔾c Unit (Cyc.size 𝔾c Unit size)),
    eventually_all.2 fun k => gives k (Spread.grown (Cyc.size 𝔾c Unit size) (toSym 𝔰 N (u k)))] with w same h
  choose linear bound far_eq using h
  have key : ∀ᶠ l in levels, letI v (k) := (vol k)⁻¹ • ρ (u k) *ᵥ (ξ k l w).1; v true = (t * sg false * sg true) • v false := by
    filter_upwards [eventually_all.2 linear] with l h
    choose null wide linear using h
    let T (k) := (P k).track (f k) (j k) (null k)
    choose Z level avoids numbers using fun k => sides k (null k)
    choose D far_eq shows using fun k => numbers k (Cyc.size 𝔾c Unit (Spread.grown (Cyc.size 𝔾c Unit size) (toSym 𝔰 N (u k)))) w
    let v (k) := ((vol k)⁻¹ • ρ (u k) *ᵥ (ξ k l w).1, (ξ k l w).2)
    refine X.spread.eq_smul_of_value (ξ := v true) (ξ' := v false) (c := t * sg false * sg true) basis fun i y _ bundle cell =>
      Far.proportional X.spread (T := T) (𝒱 := hyperfilter ℕ) (u := u) (ξ := fun k => ξ k l w) (U := q.f.1.1.ker.subgroupOf (inert 𝔰)) (lift := (ofInert ·.1))
        test.isFinite.integrable test.symm rep (isClosed_eq (q.f.continuous.comp continuous_subtype_val) continuous_const) still
        (fun x => lifts (ofInert x.1) rfl) (fun u g => by simpa using! test.keeps g (inv_mem u.2.2)) count bundle
        (fun u => supp_app_subset fun g m => by simpa using! (small i g (cell ▸ m)) _ (inv_mem u.2.2)) (fun k => lifts (toSym 𝔰 N (u k)) rfl) rfl wide linear
        (fun z x bz cz g => ?_) fun S on ε p => ?_
    · replace shows (k) := shows k (fun i => 𝓕.translate g (bz.terms.fn i)) <| by
        obtain ⟨τ, -, forth⟩ := bz.sym (fun _ => lifts (toSym 𝔰 N (u k)) rfl) tendsto_const_nhds rfl
          (supp_app_subset fun g m => by simpa using! (small i g (cell ▸ cz ▸ m)) _ (inv_mem (u k).2.2))
        simp only [Spread.fn_terms]
        simp only [𝓕.act_translate, (lifts (toSym 𝔰 N (u k)) rfl).fn z τ, ← X.spread.fn_terms forth]
        exact (wide k).shows forth.lies (tendsto_fst.mono_left curry_le_prod) _ _
      have := (same (level true) (level false) g B.le_atTop bz.terms.late (avoids true bz.lies) (avoids false bz.lies) (shows true) (shows false)).const_mul (sg true)
      have cancel (x y) : sg true * (sg true * x - t * (sg false * y)) = x - t * sg false * sg true * y := by linear_combination x * sq true
      simp only [sign, far_eq, mul_zero] at this
      simp only [← X.spread.fn_terms bz]
      exact this.congr fun _ => cancel _ _
    obtain ⟨α, _, r, x, one, ker, h⟩ := exists_mixes X (t := T) (q := q) (fun k => letI := (P k).datum; 
      ((P k).hyperfilterRoute₂ (j k)).linked X (P k).mem ((P k).isOpen (f k) _ l) ((𝓘.isForm _).ofLabels ((P k).trace _)) (null k _)) count S on p
    exact ⟨α, _, r, fun k => ⟨x k, ker k⟩, one, fun k => h (fun k => (lifts (ofInert (x k)) rfl).1) congr(($((lifts (toSym 𝔰 N (u k)) rfl).1)).1.1.1) k⟩
  have each (k) : (classes rep).ρ (u k) *ᵥ far k w (j k) (f k) =
      ((sg k * shrink (u k) * vol k : ℝ) : ℂ) • toLin' (((vol k)⁻¹ • ρ (u k)).map Complex.ofReal) (layer b fun l i => ((ξ k l w).1 i : ℂ)) := by
    have := Complex.ofReal_ne_zero.2 (pv k).ne'
    ext i; rw [classes_act, far_eq]
    simp only [Pi.smul_apply, toLin'_apply, mulVec, dotProduct, smul_eq_mul, Finset.mul_sum, map_apply, Matrix.smul_apply, Complex.ofReal_mul, Complex.ofReal_inv]
    exact Finset.sum_congr rfl fun _ _ => by unfold sg; field_simp
  have map (k) (L : (Fin B.r → ℂ) →ₗ[ℂ] Fin B.r → ℂ) := map_layer (B := b) (v := fun l i => ((ξ k l w).1 i : ℂ)) (C := (bound k).choose) L
    ((bound k).choose_spec.mono fun _ => le_of_eq_of_le (by simp [Pi.norm_def]))
  rw [each, each, map true, layer_congr (w := fun l => (((t * sg false * sg true : ℝ) : ℂ) • toLin' (((vol false)⁻¹ • ρ (u false)).map Complex.ofReal))
    fun i => ((ξ false l w).1 i : ℂ)) (key.mono fun l h => ?_), ← map false,
    LinearMap.smul_apply, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  · congr 2; rw [div_mul_eq_mul_div, eq_div_iff (p false).ne']
    linear_combination shrink (u true) * vol true * t * sg false * shrink (u false) * vol false * sq true
  · ext i; simpa [mulVec, dotProduct, Finset.mul_sum, mul_assoc] using congrArg Complex.ofReal (congrFun h i)

end SteinbergForms.Definite.Far.Port
