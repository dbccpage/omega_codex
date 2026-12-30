import Gln.GaussianModel.SteinbergForms.Crossing.Eigenform.TracePreservingTranslate
import Gln.GaussianModel.SteinbergForms.Crossing.FarClassesAtPrime
import Gln.GaussianModel.SteinbergForms.Crossing.Averaging.Main
import Gln.GaussianModel.SteinbergForms.Canonical.Main

noncomputable section
namespace SteinbergForms.Crossing.Port
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Descent Fibres Matrix

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [IsRich E'] [Tensor Fn] [Complete Fn] [IsRich Fn] {𝔰 : Scope C E} {𝓜₀ : Model 𝔰} [𝓜₀.S.Smooth] {N : ℕ} {a : Ideles.Place F → ℂ} {φ : (Full D)ˣ → ℂ} {e : Smoothing N φ}
  {B : Basis 𝓜₀ e.e} {𝓕 : Functions 𝔾c 𝔰.Sym E' Fn} {𝓜 : 𝓕.Framed} [𝓜.S.Smooth] [𝓜.S.Generating] {X : Canonical.Base 𝓜₀ 𝓜 B.toTower} {q : Quot C} {U : Set Site}
  (f : IsForm a φ) {ρ} (rep : B.Represents (toSym 𝔰 N) ρ) {size b : ℝ}

omit [Datum] in
theorem supp_app_subset {G : DimGroup} {τ : Scaling G} {ψ : Cell G} {V} (h : ∀ g ∈ ψ.supp, τ.aut g ∈ V) : (τ.app ψ).supp ⊆ V := by
  exact (Cell.supp_comap ..).trans_le fun g m => τ.aut.apply_symm_apply g ▸ h _ m

abbrev aimed (P : Port X q U) (j : Fin 2) {s} (h : (X.L.proj s).1.1 = (1, (P.frob ^ j.1)⁻¹)) (pair : ((X.L.proj s).1.1.2, (X.L.proj s).1.2) ∈ C.pairs) :
    Canonical.Aimed X (hyperfilter ℕ) := letI := P.datum; ⟨(P.hyperfilterRoute j).approach X P.mem Nat.hyperfilter_le_atTop P.large, s, h, pair⟩

section
variable (P : Port X q U) (j : Fin 2) {s : 𝔰.Sym} (h : (X.L.proj s).1.1 = (1, (P.frob ^ j.1)⁻¹)) (pair : ((X.L.proj s).1.1.2, (X.L.proj s).1.2) ∈ C.pairs)

include h pair in
theorem exists_aimed : ∃ A : Canonical.Aimed X (hyperfilter ℕ), A.prime = P.prime ∧ A.sign = Canonical.sign P.width ∧
    (∀ c, P.𝔭.full.glAt ((X.L.proj s).1.2⁻¹ * c) ∈ integralGL _ → A.HasForm (φ <| · * c)) ∧ ∀ {l} (null : P.Null l), ∃ Z,
    A.IsLevel Z (φ <| · * (X.L.proj s).1.2) l ∧ (∀ {size} {y : Terms 𝓜 B.𝒰 size}, y.LiesOn U → A.Avoids y.frame y.rel) ∧ ∀ size w, ∃ D,
      (∀ y i, A.far Z w D y i = (P.track f j null).far size (P.twist j w) (some i) (𝓕.act s y)) ∧ ∀ y : ℕ → _,
        (P.track f j null).Shows size (P.twist j w) (Filter.curry B.𝒰 (hyperfilter ℕ : Filter ℕ)) (some ·.2) (fun j : ℕ × ℕ => 𝓕.act s (y j.1)) → A.Presented Z w D B.𝒰 y := by
  let := P.datum
  refine ⟨P.aimed j h pair, rfl, rfl, fun c i => ⟨_, a, _, f.mul_right _, P.trace.mul_right i, by simp [mul_assoc]⟩,
    fun {l} null => ⟨fun i => (P.track f j null).Z (some i), ⟨φ, a, _, f, P.trace, fun _ => rfl, null _, fun i =>
    (P.hyperfilterRoute j).side X P.mem (P.isOpen f _ l) (f.ofLabels P.trace) (null _) (some i) ((((P.hyperfilterRoute j).small i).station X P.mem).tubular) (by simp)⟩, 
    fun on => ⟨U, fun i => Set.subset_compl_iff_disjoint_right.1 ((P.track f j null).off (some i)), on⟩, fun size w => ?_⟩⟩
  rw [show P.twist j w = P.width ((X.L.proj s).1.scale * w) from congrArg (fun x => P.width (x * w)) (funext (Fin.forall_fin_two.2 (by simp [h])))]
  exact ⟨_, fun _ _ => rfl, fun _ => id⟩

end

set_option maxHeartbeats 400000 in
theorem agree (wild : ∃ (h : _) (x : NormOneGroup D FullAdeleRing), φ (x * h) ≠ φ h)
    (count : U.Countable) (basis : ∀ k, ∃ t, X.spread.Bundle (B.y k) size t U) (lifts : ∀ s : 𝔰.Sym, s.1.1.1 = 1 → X.spread.Lifts s s)
    (still : Still B (q.f.1.1.ker.subgroupOf (inert 𝔰))) {s : C.pairs} (unit : s.1.2 ∈ CM.units)
    (small : ∀ k, ∀ g ∈ (B.y k).cell.supp, (∀ h ∈ steady N, LeafGroup.conj (Full.toAddr h) g ∈ 𝓜₀.S.nhd) ∧ LeafGroup.conj (Full.toAddr s.1.2) g ∈ 𝓜₀.S.nhd)
    (P : Bool → Port X q U) (ne : (P true).prime ≠ (P false).prime) (far : Bool → _) (gives : ∀ k, (P k).Gives f b (far k)) (j : Bool → Fin 2) (u : Bool → levelPairs C N)
    (eq : ∀ k, s.1.1 * (u k).1.1 = ((P k).frob ^ (j k).1)⁻¹) :
    ∀ᶠ w in atTop, ∃ t > (0 : ℝ), letI v (k) := (classes rep).ρ (u k) *ᵥ far k w (j k); v true = (t : ℂ) • v false := by
  have := Unbounded.of_le_atTop B.le_atTop
  let σ : 𝔰.Sym := ⟨_, 𝔰.pair_mem s.2 unit⟩
  have proj (k) : X.L.proj (σ * toSym 𝔰 N (u k)) = _ := (lifts (σ * toSym 𝔰 N (u k)) (one_mul 1)).1
  have first (k) : (X.L.proj (σ * toSym 𝔰 N (u k))).1.1 = (1, ((P k).frob ^ (j k).1)⁻¹) := by rw [proj]; exact Prod.ext (one_mul 1) (eq k)
  choose A prime sign has sides using fun k => (P k).exists_aimed f (j k) (first k) (by rw [proj]; exact mul_mem s.2 (u k).2.1)
  have form (k g) : φ (g * (X.L.proj (σ * toSym 𝔰 N (u k))).1.2) = φ (g * s.1.2) := by rw [proj]; exact (congrArg φ (mul_assoc ..)).symm.trans (e.level _ (u k).2.2)
  simp only [form] at sides
  obtain ⟨_, x, y, wild⟩ := f.exists_translate (P true).𝔭 (P false).𝔭 wild ne (X.L.proj (σ * toSym 𝔰 N (u true))).1.2⁻¹ (X.L.proj (σ * toSym 𝔰 N (u false))).1.2⁻¹
  obtain ⟨t, pos, same⟩ := (A true).proportional (A false) (by rwa [prime, prime]) ⟨_, has _ _ x, has _ _ y, by simpa only [one_mul] using wild⟩
  choose ξ gives using gives
  filter_upwards [same (Cyc.size 𝔾c Unit (Spread.grown (Cyc.size 𝔾c Unit size) σ⁻¹)),
    eventually_all.2 fun k => gives k (j k) (Spread.grown (Cyc.size 𝔾c Unit size) (toSym 𝔰 N (u k)))] with w same h
  choose linear bound c pc far_eq using h
  let sg (k) := Canonical.sign (P k).width
  have sq (k) : sg k * sg k = 1 := sign_mul_self _
  let vol (k) := 𝔾c.vol (𝔰.functions.scaling (toSym 𝔰 N (u k))).scale
  have pv (k) : 0 < vol k := 𝔾c.vol_pos (Scaling.scale_pos _)
  have key : ∀ᶠ l in levels, letI v (k) := (vol k)⁻¹ • ρ (u k) *ᵥ (ξ k (j k) l w).1; v true = (t * sg false * sg true) • v false := by
    filter_upwards [eventually_all.2 linear] with l h
    choose null wide linear using h
    let T (k) := (P k).track f (j k) (null k)
    choose Z level avoids numbers using fun k => sides k (null k)
    choose D far_eq shows using fun k => numbers k (Cyc.size 𝔾c Unit (Spread.grown (Cyc.size 𝔾c Unit size) (toSym 𝔰 N (u k)))) w
    let v (k) := ((vol k)⁻¹ • ρ (u k) *ᵥ (ξ k (j k) l w).1, (ξ k (j k) l w).2)
    refine X.spread.eq_smul_of_value (ξ := v true) (ξ' := v false) (c := t * sg false * sg true) basis fun i y _ bundle cell =>
      X.spread.proportional (T := T) (𝒱 := hyperfilter ℕ) (u := u) (ξ := fun k => ξ k (j k) l w) (U := q.f.1.1.ker.subgroupOf (inert 𝔰)) (lift := (ofInert ·.1))
        e.integrable e.symm rep (isClosed_eq (q.f.continuous.comp continuous_subtype_val) continuous_const) still
        (fun x => lifts (ofInert x.1) rfl) (fun u g => by simpa using! e.keeps g (inv_mem u.2.2)) count bundle
        (fun u => supp_app_subset fun g m => by simpa using! (small i g (cell ▸ m)).1 _ (inv_mem u.2.2)) (fun k => lifts (toSym 𝔰 N (u k)) rfl) rfl wide linear
        (fun z x bz cz => (𝓕.scaling σ).aut.surjective.forall.2 fun g => ?_) fun S on ε p => ?_
    · obtain ⟨τ, -, back⟩ := bz.sym (fun _ => lifts σ⁻¹ inv_one) tendsto_const_nhds inv_one
        (supp_app_subset fun g m => show LeafGroup.conj (Full.toAddr s.1.2⁻¹)⁻¹ g ∈ _ by rw [map_inv, inv_inv]; exact (small i g (cell ▸ cz ▸ m)).2)
      have fn (k i) : 𝓕.act (σ * toSym 𝔰 N (u k)) (𝓕.translate g (back.terms.fn i)) = 𝓕.act (toSym 𝔰 N (u k)) (𝓕.translate ((𝓕.scaling σ).aut g) (X.spread.fn z (x i))) := by
        rw [Spread.fn_terms, ← (lifts σ⁻¹ inv_one).fn, Action.mul_apply, 𝓕.act_translate σ, ← Action.mul_apply, inv_mul_cancel, Action.one_apply]
      replace shows (k) := shows k (fun i => 𝓕.translate g (back.terms.fn i)) <| by
        obtain ⟨τ, -, forth⟩ := bz.sym (fun _ => lifts (toSym 𝔰 N (u k)) rfl) tendsto_const_nhds rfl
          (supp_app_subset fun g m => by simpa using! (small i g (cell ▸ cz ▸ m)).1 _ (inv_mem (u k).2.2))
        simp only [fn]
        simp only [𝓕.act_translate, (lifts (toSym 𝔰 N (u k)) rfl).fn z τ, ← X.spread.fn_terms forth]
        exact (wide k).shows forth.lies (tendsto_fst.mono_left curry_le_prod) _ _
      have := (same (level true) (level false) g B.le_atTop back.terms.late (avoids true back.lies) (avoids false back.lies) (shows true) (shows false)).const_mul (sg true)
      have cancel (x y) : sg true * (sg true * x - t * (sg false * y)) = x - t * sg false * sg true * y := by linear_combination x * sq true
      simp only [sign, far_eq, mul_zero] at this
      simp only [← fn]
      exact this.congr fun _ => cancel _ _
    obtain ⟨α, _, r, x, one, ker, h⟩ := exists_mixes X (t := T) (q := q) (fun k => letI := (P k).datum; 
      ((P k).hyperfilterRoute (j k)).linked X (P k).mem ((P k).isOpen f _ l) (f.ofLabels (P k).trace) (null k _)) count S on p
    exact ⟨α, _, r, fun k => ⟨x k, ker k⟩, one, fun k => h (fun k => (lifts (ofInert (x k)) rfl).1) congr(($((lifts (toSym 𝔰 N (u k)) rfl).1)).1.1.1) k⟩
  have each (k) : (classes rep).ρ (u k) *ᵥ far k w (j k) =
      ((c k * sg k * shrink (u k) * vol k : ℝ) : ℂ) • toLin' (((vol k)⁻¹ • ρ (u k)).map Complex.ofReal) (layer b fun l i => ((ξ k (j k) l w).1 i : ℂ)) := by
    have := Complex.ofReal_ne_zero.2 (pv k).ne'
    ext i; rw [classes_act, far_eq]
    simp only [Pi.smul_apply, toLin'_apply, mulVec, dotProduct, smul_eq_mul, Finset.mul_sum, map_apply, Matrix.smul_apply, Complex.ofReal_mul, Complex.ofReal_inv]
    exact Finset.sum_congr rfl fun _ _ => by unfold sg; field_simp
  have map (k) (L : (Fin B.r → ℂ) →ₗ[ℂ] Fin B.r → ℂ) := map_layer (B := b) (v := fun l i => ((ξ k (j k) l w).1 i : ℂ)) (C := (bound k).choose) L
    ((bound k).choose_spec.mono fun _ => le_of_eq_of_le (by simp [Pi.norm_def]))
  have ps (k) : 0 < shrink (u k) := Real.exp_pos _
  have p (k) := mul_pos (mul_pos (pc k) (ps k)) (pv k)
  refine ⟨_, div_pos (mul_pos pos (p true)) (p false), ?_⟩
  rw [each, each, map true, layer_congr (w := fun l => (((t * sg false * sg true : ℝ) : ℂ) • toLin' (((vol false)⁻¹ • ρ (u false)).map Complex.ofReal))
    fun i => ((ξ false (j false) l w).1 i : ℂ)) (key.mono fun l h => ?_), ← map false,
    LinearMap.smul_apply, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  · congr 2; rw [div_mul_eq_mul_div, eq_div_iff (p false).ne']
    linear_combination c true * shrink (u true) * vol true * t * sg false * c false * shrink (u false) * vol false * sq true
  · ext i; simpa [mulVec, dotProduct, Finset.mul_sum, mul_assoc] using congrArg Complex.ofReal (congrFun h i)

end SteinbergForms.Crossing.Port
