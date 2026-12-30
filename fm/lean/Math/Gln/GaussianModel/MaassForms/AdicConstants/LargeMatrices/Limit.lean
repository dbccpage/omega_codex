import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Basic

noncomputable section
open Filter Topology

namespace GaussianFoundations.Limit
open Lin.Map
variable {I ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {𝒰 : Ultrafilter I} {L : I → Lin} {c : I → ℝ} {L' : Lin}
  [∀ n, Ranked (L n)] [∀ n, Degrees (L n)] [Ranked L'] [Degrees L'] (Λ : Limit 𝒰 L c L') {f f' : ∀ n, (L n).Map ι κ} {g g' : L'.Map ι κ}

def ToMap (f : ∀ n, (L n).Map ι κ) (g : L'.Map ι κ) : Prop := Λ.To (fun n => (f n).graph) g.graph

def limMap (f : ∀ n, (L n).Map ι κ) : L'.Map ι κ := Classical.epsilon (Λ.ToMap f)

namespace ToMap
variable {Λ}

theorem congr (h : Λ.ToMap f g) (e : ∀ᶠ n in 𝒰, f n = f' n) : Λ.ToMap f' g := To.congr h (e.mono fun _ => congrArg _)

theorem unique (h : Λ.ToMap f g) (h' : Λ.ToMap f' g') (e : ∀ᶠ n in 𝒰, f n = f' n) : g = g' := graph_injective (To.unique (h.congr e) h')

theorem ofMat (m : Mat ι κ) : Λ.ToMap (fun _ => ofMat m) (ofMat m) := by simp only [ToMap, graph_ofMat]; exact Λ.to_bot.comap _

theorem comp {f' : ∀ n, (L n).Map μ ι} {g'} (h : Λ.ToMap f g) (h' : Λ.ToMap f' g') : Λ.ToMap (fun n => (f n).comp (f' n)) (g.comp g') := by
  simp only [ToMap, graph_comp]; exact ((To.comap h' _).inf ((To.comap h _).comap _)).map _

theorem prod {f' : ∀ n, (L n).Map μ ν} {g'} (h : Λ.ToMap f g) (h' : Λ.ToMap f' g') : Λ.ToMap (fun n => (f n).prod (f' n)) (g.prod g') := by
  simp only [ToMap, graph_prod]; exact (To.comap h _).inf (To.comap h' _)

theorem one : Λ.ToMap (ι := ι) (κ := ι) (fun _ => 1) 1 := by simpa using ofMat (Λ := Λ) (1 : Mat ι ι)

theorem add (h : Λ.ToMap f g) (h' : Λ.ToMap f' g') : Λ.ToMap (fun n => f n + f' n) (g + g') := by
  simp only [add_eq]; exact (ofMat _).comp ((h.prod h').comp (ofMat _))

end ToMap

theorem limMap_congr (e : ∀ᶠ n in 𝒰, f n = f' n) : Λ.limMap f = Λ.limMap f' :=
  congrArg Classical.epsilon (funext fun _ => propext ⟨(ToMap.congr · e), (ToMap.congr · (e.mono fun _ => .symm))⟩)

variable {Λ} in
theorem To.toMap {G} (t : Λ.To (fun n => (f n).graph) G) : Λ.ToMap f (Λ.limMap f) := Classical.epsilon_spec
  ⟨.ofGraph G ((t.map _).unique (by simpa using Λ.to_top)) ((t.comap _).unique (by simpa using Λ.to_bot)), by simpa [ToMap]⟩

end GaussianFoundations.Limit

namespace Maass
open GaussianFoundations Adic
open Finsupp (linearCombination)
open scoped Kronecker

variable {τ : Scale} {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] {𝒰 : Ultrafilter ℕ} {L : ℕ → Lin} {c : ℕ → ℝ} {L' : Lin}
  [∀ n, World (L n)] [World L'] (Λ : ModelUltralimit 𝒰 L c L') {e : ℕ → ℕ+} {D : Spot K →₀ ℝ} {u : ℝ}

@[simps sites] def Chart.term {ι : τ.stretch 𝒰 e → Type} (R : Chart ι) (n : ℕ) : Chart fun i : τ => ι (n, i) :=
  ⟨R.sites, fun i => R.Copy (n, i), fun i => R.emb (n, i), R.inj⟩

variable (𝒰 e) in
@[simps sites] def Chart.stretch {ι : τ → Type} (R : Chart ι) : Chart fun i : τ.stretch 𝒰 e => ι i.2 := ⟨R.sites, fun i => R.Copy i.2, fun i => R.emb i.2, R.inj⟩

theorem Scale.eventually_stretch {p : ℕ × τ → Prop} : (∀ᶠ i in (τ.stretch 𝒰 e).𝒰, p i) ↔ ∀ᶠ n in 𝒰, ∀ᶠ i in τ.𝒰, p (n, i) := .rfl

theorem Adic.below_stretch {ι κ : τ.stretch 𝒰 e → Type} {a : ∀ i, Matrix (ι i) (κ i) K} :
    Below a D ↔ ∀ᶠ n in 𝒰, Below (fun i : τ => a (n, i)) ((e n : ℝ) • D) :=
  Scale.eventually_stretch.trans (by simp [Below, mul_assoc, mul_left_comm])

theorem Adic.Admissible.term {ι κ : τ.stretch 𝒰 e → Type} {a : ∀ i, Matrix (ι i) (κ i) K} : Admissible a → ∀ᶠ n in 𝒰, Admissible fun i : τ => a (n, i)
  | ⟨_, h⟩ => (below_stretch.1 h).mono fun _ => Below.admissible

theorem Adic.Admissible.stretch {ι κ : τ → Type} {a : ∀ i, Matrix (ι i) (κ i) K} : Admissible a → Admissible fun i : τ.stretch 𝒰 e => a i.2
  | ⟨D, h⟩ => ⟨D ⊔ 0, below_stretch.2 (.of_forall fun n => Below.le h fun v =>
    (le_max_left (D v) 0).trans (le_mul_of_one_le_left (le_max_right ..) (Nat.one_le_cast.2 (e n).2)))⟩

@[simps] def Matrices.outerConstantMatrices {L : Lin} [Sited L] (𝓜 : Matrices (τ.stretch 𝒰 e) K Adic.Admissible L) : Matrices τ K Adic.Admissible L where
  act k := 𝓜.act fun i => k i.2
  act_unit := 𝓜.act_unit
  act_congr R _ _ a b h := 𝓜.act_congr (R.stretch 𝒰 e) a.stretch b.stretch (Scale.eventually_stretch.2 (.of_forall fun _ => h))
  act_add R _ _ a b := 𝓜.act_add (R.stretch 𝒰 e) a.stretch b.stretch
  act_mul R _ _ a b := 𝓜.act_mul (R.stretch 𝒰 e) a.stretch b.stretch
  act_tens R R' d _ _ a b := 𝓜.act_tens (R.stretch 𝒰 e) (R'.stretch 𝒰 e) d a.stretch b.stretch
  perm_act R g _ a := 𝓜.perm_act (R.stretch 𝒰 e) g a.stretch

namespace Wide

structure IsLimit (𝓦 : Wide τ K L') (A : ∀ n, (∀ i, τ.BasisConfiguration i → τ.BasisConfiguration i → K) → (L n).Map Unit Unit) (V : ∀ n, Spot K → (L n).Div) : Prop where
  act_eq (k) : 𝓦.act k = Λ.limMap (A · k)
  to_act {ι : τ → Type} (R : Chart ι) {a} : Adic.Admissible a → Λ.ToMap (A · (R.kernel a)) (𝓦.act (R.kernel a))
  term_div (n v) : Λ.term n (𝓦.div v) = V n v

namespace IsLimit
variable {Λ} {𝓦 𝓥 : Wide τ K L'} {A A' : ∀ n, (∀ i, τ.BasisConfiguration i → τ.BasisConfiguration i → K) → (L n).Map Unit Unit} {V V' : ∀ n, Spot K → (L n).Div}

theorem unique (h : 𝓦.IsLimit Λ A V) (h' : 𝓥.IsLimit Λ A' V') (a : A = A') (d : ∀ n v, V n v = V' n v) : 𝓦 = 𝓥 :=
  ext (funext fun k => by rw [h.act_eq, h'.act_eq, a]) fun v => Λ.div_ext fun n => by rw [h.term_div, h'.term_div, d]

theorem restrict (h : 𝓦.IsLimit Λ A V) (f : F →+* K) :
    (𝓦.restrict f).IsLimit Λ (fun n k => A n fun i x y => f (k i x y)) fun n u => linearCombination ℝ (V n) (liftSize f (.single u 1)) where
  act_eq _ := h.act_eq _
  to_act R a m := by simpa only [R.kernel_map a (fun _ => f) fun _ => f.map_zero] using! h.to_act R (m.map f)
  term_div n _ := (Finsupp.apply_linearCombination ..).trans (by simp only [Function.comp_def, h.term_div])

end IsLimit

section
variable (A : ∀ n, (∀ i, τ.BasisConfiguration i → τ.BasisConfiguration i → K) → (L n).Map Unit Unit) {V : ∀ n, Spot K → (L n).Div} (nonneg : ∀ n v, 0 ≤ V n v)
  (inf : ∀ n {v w}, v ≠ w → V n v ⊓ V n w = 0) (pos : 0 < u) (deg : ∀ v, Tendsto (fun n => ddeg (V n v) / c n) 𝒰 (𝓝 u))
include nonneg inf pos deg

theorem exists_stretch (h : ∀ᶠ n in 𝒰, ∃ W : Wide τ K (L n), A n = W.act ∧ V n = (e n : ℝ) • W.div) :
    ∃ 𝓦 : Wide (τ.stretch 𝒰 e) K L', 𝓦.unit = u ∧ 𝓦.IsLimit Λ (fun n k => A n fun i => k (n, i)) V := by
  choose div term p d using fun v => Λ.exists_div_of_tendsto (nonneg · v) (deg v)
  let T (D : Spot K →₀ ℝ) : Unit ⊕ Unit → L'.Div := Sum.elim (fun _ => 0) fun _ => linearCombination ℝ div D
  let B (k : ∀ i, (τ.stretch 𝒰 e).BasisConfiguration i → (τ.stretch 𝒰 e).BasisConfiguration i → K) n := A n fun i => k (n, i)
  have low {ι} (R : Chart ι) {a D} (b : Below a D) : ∀ᶠ n in 𝒰, let G := (B (R.kernel a) n).graph
      Bdl G ∧ ht G / c n ≤ vol (fun k => Λ.term n (T D k)) G / c n := by
    filter_upwards [h, below_stretch.1 b] with n ⟨W, i, j⟩ b
    rw [show B (R.kernel a) n = W.act ((R.term n).kernel fun i => a (n, i)) from congrFun i _]
    refine ⟨W.bdl_graph _ b.admissible, le_of_eq ?_⟩
    rw [← sub_eq_zero.1 (W.deg_graph _ b.admissible b.sizeLe)]; congr 2; funext k
    cases k <;> simp [T, Finsupp.linearCombination_apply _ (l := D), map_finsuppSum, term, j, Finsupp.smul_sum, smul_comm (e n : ℝ)]
  have t {ι} (R : Chart ι) {a} : Adic.Admissible a → Λ.ToMap (B (R.kernel a)) (Λ.limMap (B (R.kernel a))) := fun ⟨D, b⟩ => by
    obtain ⟨C, l⟩ := (Λ.tendsto_divisorDegree (0 ⊔ T D (.inr ()))).isBoundedUnder_le
    refine (Λ.to_lim (.of_ht_le (C := C) (((low R b).and l).mono fun n ⟨⟨b, h⟩, l⟩ =>
      ⟨b, h.trans (le_trans (div_le_div_of_nonneg_right ?_ (Λ.pos n).le) l)⟩))).toMap
    exact (vol_mono (D' := fun _ => Λ.term n (0 ⊔ T D (.inr ()))) (by simp [T, Λ.term_sup]) _).trans (by simp)
  have b {ι} (R : Chart ι) {a D} (h : Below a D) := Limit.To.ht_le_of_tendsto (t R h.admissible) (low R h) (Limit.To.tendsto_vol (t R h.admissible) _)
  refine ⟨{
    div, div_nonneg := p, unit := u, unit_pos := pos, divisorDegree_div := d
    div_inf h := Λ.div_ext fun n => by rw [Λ.term_inf, term, term, map_zero, inf n h]
    act k := Λ.limMap (B k)
    act_unit := (t _ .one).unique .one (h.mono fun n ⟨W, i, _⟩ => (congrFun i _).trans W.act_unit)
    act_congr R _ _ a b k := (t R a).unique (t R b) (by
      filter_upwards [h, a.term, b.term, Scale.eventually_stretch.1 k] with n ⟨W, i, _⟩ a b k
      simp only [B, i]; exact W.act_congr (R.term n) a b k)
    act_add R _ _ a b := (t R (a.add b)).unique ((t R a).add (t R b)) (by
      filter_upwards [h, a.term, b.term] with n ⟨W, i, _⟩ a b
      simp only [B, i]; exact W.act_add (R.term n) a b)
    act_mul R x y a b :=
      have k : Λ.ToMap (B (R.kernel fun i => x i * y i)) _ := ((t R a).comp (t R b)).congr (by
        filter_upwards [h, a.term, b.term] with n ⟨W, i, _⟩ a b
        simp only [B, i]; exact (W.act_mul (R.term n) a b).symm)
      (Limit.To.toMap k).unique k (by simp)
    act_tens R R' d _ _ a b := (t _ (a.kronecker b)).unique ((t R a).comp (t R' b)) (by
      filter_upwards [h, a.term, b.term] with n ⟨W, i, _⟩ a b
      simp only [B, i]; exact W.act_tens (R.term n) (R'.term n) d a b)
    perm_act R g _ a := ((Λ.to_perm g (t R a)).congr (by
      filter_upwards [h, a.term] with n ⟨W, i, _⟩ a
      simp only [B, i]; exact W.perm_act (R.term n) g a)).unique (t (R.move g) a)
    bdl_graph R _ := fun ⟨_, h⟩ => (b R h).1
    deg_graph R x D a s := ?_ }, rfl, fun _ => rfl, t, fun _ _ => term ..⟩
  obtain ⟨E, q, l⟩ := a.exists_below s
  generalize_proofs
  set f := Λ.limMap (B (R.kernel x))
  refine le_antisymm ((deg_le_map (D := T D) (E := 0) (f := .fst) .fst (b R (l 1 one_pos)).1 fun y m z => ?_).trans (by simp)) (sub_nonneg.2 ?_)
  · rw [Lin.Map.mem_graph] at m; rw [Mat.pull_app] at z; rw [z, map_zero] at m
    exact funext (Sum.rec (congrFun z) (congrFun m.symm))
  refine le_of_forall_pos_le_add fun δ k => ?_
  obtain ⟨ε, k, small⟩ := exists_pos_mul_lt k (ddeg (linearCombination ℝ div E))
  have : 0 ≤ linearCombination ℝ div (ε • E) := Finset.sum_nonneg fun v _ x => mul_nonneg (mul_nonneg k.le (q v)) (p v x)
  refine (b R (l ε k)).2.trans ((vol_mono (D' := fun i => T D i + linearCombination ℝ div (ε • E)) (by simpa [T] using this) _).trans ?_)
  rw [vol_add_const]; simpa [mul_comm, T, f] using small.le

theorem exists_lim (h : ∀ᶠ n in 𝒰, ∃ W : Wide τ K (L n), A n = W.act ∧ V n = W.div) : ∃ 𝓦 : Wide τ K L', 𝓦.unit = u ∧ 𝓦.IsLimit Λ A V :=
  let ⟨𝓦, e, h⟩ := exists_stretch (e := 1) Λ A nonneg inf pos deg (by simpa using h)
  ⟨{ 𝓦 with
    toMatrices := 𝓦.outerConstantMatrices
    bdl_graph R _ a := 𝓦.bdl_graph (R.stretch 𝒰 1) a.stretch
    deg_graph R _ _ a s := 𝓦.deg_graph (R.stretch 𝒰 1) a.stretch fun v c l => Scale.eventually_stretch.2 (.of_forall fun _ => by simpa using s v c l) },
    e, fun _ => h.act_eq _, fun R _ a => h.to_act (R.stretch 𝒰 1) a.stretch, h.term_div⟩

end

variable (W : ∀ n, Wide τ K (L n))

section
variable (h : ∃ u > 0, Tendsto (fun n => (W n).unit / c n) 𝒰 (𝓝 u))

private theorem ex_lim : ∃ 𝓦 : Wide τ K L', 𝓦.unit = h.choose ∧ 𝓦.IsLimit Λ (W · |>.act) (W · |>.div) :=
  exists_lim Λ _ (W · |>.div_nonneg) (fun n => (W n).div_inf) h.choose_spec.1 (by simpa only [divisorDegree_div] using fun _ => h.choose_spec.2) (.of_forall fun _ => ⟨_, rfl, rfl⟩)

def lim : Wide τ K L' := (ex_lim Λ W h).choose

theorem isLimit_lim : (lim Λ W h).IsLimit Λ (W · |>.act) (W · |>.div) := (ex_lim Λ W h).choose_spec.2

theorem tendsto_unit_lim : Tendsto (fun n => (W n).unit / c n) 𝒰 (𝓝 (lim Λ W h).unit) := (ex_lim Λ W h).choose_spec.1 ▸ h.choose_spec.2

@[simp] theorem term_div_lim (n v) : Λ.term n ((lim Λ W h).div v) = (W n).div v := (isLimit_lim ..).term_div n v

theorem to_lim {ι : τ → Type} (R : Chart ι) {a} (m : Adic.Admissible a) :
    Λ.To (fun n => ((W n).act (R.kernel a)).graph) ((lim Λ W h).act (R.kernel a)).graph := (isLimit_lim ..).to_act R m

theorem extends_lim {M : ∀ n, Wide τ F (L n)} (h') {f : K →+* F} (x : ∀ᶠ n in 𝒰, (M n).Extends (W n).toMatrices f) :
    (lim Λ M h').Extends (lim Λ W h).toMatrices f := fun R _ a => Limit.ToMap.unique (to_lim Λ M h' R (a.map f)) (to_lim Λ W h R a) (x.mono fun _ x => x R a)

end

section
variable (e) (h : ∃ u > 0, Tendsto (fun n => (e n : ℝ) * (W n).unit / c n) 𝒰 (𝓝 u))

private theorem ex_stretch : ∃ 𝓦 : Wide (τ.stretch 𝒰 e) K L', 𝓦.unit = h.choose ∧
    𝓦.IsLimit Λ (fun n k => (W n).act fun i => k (n, i)) fun n v => (e n : ℝ) • (W n).div v :=
  exists_stretch Λ (W · |>.act) (fun n v x => mul_nonneg (Nat.cast_nonneg _) ((W n).div_nonneg v x))
    (fun n _ _ k => .trans (Subtype.ext (funext fun _ => (mul_min_of_nonneg _ _ (Nat.cast_nonneg _)).symm)) (smul_eq_zero_of_right (e n : ℝ) ((W n).div_inf k)))
    h.choose_spec.1 (by simpa only [map_smul, divisorDegree_div, smul_eq_mul] using fun _ => h.choose_spec.2) (.of_forall fun _ => ⟨_, rfl, rfl⟩)

def stretch : Wide (τ.stretch 𝒰 e) K L' := (ex_stretch Λ e W h).choose

theorem isLimit_stretch : (stretch Λ e W h).IsLimit Λ (fun n k => (W n).act fun i => k (n, i)) fun n v => (e n : ℝ) • (W n).div v :=
  (ex_stretch Λ e W h).choose_spec.2

theorem tendsto_unit_stretch : Tendsto (fun n => (e n : ℝ) * (W n).unit / c n) 𝒰 (𝓝 (stretch Λ e W h).unit) :=
  (ex_stretch Λ e W h).choose_spec.1 ▸ h.choose_spec.2

@[simp] theorem term_div_stretch (n v) : Λ.term n ((stretch Λ e W h).div v) = (e n : ℝ) • (W n).div v := (isLimit_stretch ..).term_div n v

theorem to_stretch {ι : τ.stretch 𝒰 e → Type} (R : Chart ι) {a} (m : Adic.Admissible a) :
    Λ.To (fun n => ((W n).act ((R.term n).kernel fun i => a (n, i))).graph) ((stretch Λ e W h).act (R.kernel a)).graph := (isLimit_stretch ..).to_act R m

theorem extends_stretch {M : ∀ n, Wide τ F (L n)} (h') {f : K →+* F} (x : ∀ᶠ n in 𝒰, (M n).Extends (W n).toMatrices f) :
    (stretch Λ e M h').Extends (stretch Λ e W h).toMatrices f := fun R _ a =>
  Limit.ToMap.unique (to_stretch Λ e M h' R (a.map f)) (to_stretch Λ e W h R a) ((x.and a.term).mono fun n x => x.1 (R.term n) x.2)

end

end Wide
end Maass
