import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField.ConstantApproximation
import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField.Embedding
import Gln.GaussianModel.MaassForms.RichFields.CompositumEmbedding
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ] {S : Surface Ω G P}

namespace Generation

theorem exists_germ {α : Type*} [MetricSpace α] [CompleteSpace α] {l : Filter P} {f : ℕ → P → α} {C : ℝ} (p : 0 ≤ C)
    (h : ∀ n, ∀ᶠ y in l, dist (f n y) (f (n + 1) y) ≤ C / 2 / 2 ^ n) :
    ∃ Y : P → α, (∀ y, Y y ∈ closure (Set.range (f · y))) ∧ ∀ n, ∀ᶠ y in l, dist (f n y) (Y y) ≤ C / 2 ^ n := by
  let u (y) (n : ℕ) : α := n.rec (f 0 y) fun n a => if dist a (f (n + 1) y) ≤ C / 2 / 2 ^ n then f (n + 1) y else a
  have step (y n) : u y (n + 1) = if dist (u y n) (f (n + 1) y) ≤ C / 2 / 2 ^ n then f (n + 1) y else u y n := rfl
  have d (y n) : dist (u y n) (u y (n + 1)) ≤ C / 2 / 2 ^ n := by
    rw [step]; split_ifs with a
    exacts [a, (dist_self _).trans_le (by positivity)]
  choose Y t using fun y => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (d y))
  refine ⟨Y, fun y => mem_closure_of_tendsto (t y) (.of_forall fun n => ?_), fun n => ?_⟩
  · induction n with
    | zero => exact ⟨0, rfl⟩
    | succ n ih => rw [step]; split_ifs; exacts [⟨_, rfl⟩, ih]
  have : ∀ᶠ y in l, u y n = f n y := by
    induction n with
    | zero => exact .of_forall fun _ => rfl
    | succ n ih => filter_upwards [ih, h n] with y a b; simp only [step, a, b, ite_true]
  exact this.mono fun y e => e ▸ dist_le_of_le_geometric_two_of_tendsto (d y) (t y) n

theorem exists_fixes_between (U : Level G) {φ ψ : Profile G} (h : ∀ u ∈ U, φ.about u ≤ ψ) : ∃ χ, U.Fixes χ ∧ φ ≤ χ ∧ χ ≤ ψ := by
  let f (g : G) := sInf ((fun u => ψ (g * u)) '' U)
  have le (g) {u} (m : u ∈ U) : f g ≤ ψ (g * u) := csInf_le ⟨0, Set.forall_mem_image.2 fun _ _ => ψ.nonneg _⟩ ⟨u, m, rfl⟩
  have ge {g c} (h : ∀ u ∈ U, c ≤ ψ (g * u)) : c ≤ f g := le_csInf ⟨_, 1, one_mem U, rfl⟩ (Set.forall_mem_image.2 h)
  have lo (g) : φ g ≤ f g := ge fun u m => by simpa using Divisor.le_def.1 (h u m) (g * u)
  have hi (g) : f g ≤ ψ g := by simpa using le g (one_mem U)
  have inv (g) {u} (m : u ∈ U) : f g ≤ f (g * u) := ge fun w n => mul_assoc g u w ▸ le g (mul_mem m n)
  exact ⟨.ofFun f (fun g => (φ.nonneg g).trans (lo g)) (U.compact.continuous_sInf (f := fun g u => ψ (g * u)) (ψ.continuous.comp continuous_mul))
    (ψ.hasCompactSupport.mono fun g n z => n (((hi g).trans z.le).antisymm ((φ.nonneg g).trans (lo g)))),
    fun u m g => le_antisymm (by simpa using inv (g * u) (inv_mem m)) (inv g m), lo, hi⟩

end Generation

namespace Surface.Var
open Generation
variable (v : S.Var) {A B X : Ω.Sub ι} {Y Z : P → Ω.Sub ι} {U U' : Level G} {g : G}

theorem exists_act : ∃ ρ : PAction G v.field, (∀ {ι : Type} [Finite ι] (g) {X : Ω.Sub ι}, v.const X → ρ g X = X) ∧
    ∀ g, ∀ T ∈ v.frames, ∀ ψ, ρ g (T.K v.pt ψ) = T.K (g • v.pt) ψ := by
  have e (g : G) (x) (p : v.frames × Profile G) : v.kernels x (p.1, p.2.about g) = v.kernels (g • x) p := (p.1.1.K_smul ..).symm
  obtain ⟨ρ, c, h⟩ := (PAction.trivial G v.const).exists_adjoin (A := v.kernels v.pt) (fun g p => (p.1, p.2.about g)) (by simp)
    (fun g h p => by simp only [Ground.kernels, ← Frame.K_smul, mul_smul]) (fun p => by simpa only [e] using p.1.1.continuous_K_smul v.pt p.2)
    fun g => by simp only [e]; exact v.sameType (v.generic.smul g)
  exact ⟨ρ, c, fun g T m ψ => (h g (⟨T, m⟩, ψ)).trans (e ..)⟩

def act : PAction G v.field := v.exists_act.choose

theorem act_const (g) (c : v.const X) : v.act g X = X := v.exists_act.choose_spec.1 g c

theorem act_K (g) {T} (m : T ∈ v.frames) (ψ) : v.act g (T.K v.pt ψ) = T.K (g • v.pt) ψ := v.exists_act.choose_spec.2 g T m ψ

theorem act_of_mem (m : g ∈ U) (a : v.fieldAt U A) : v.act g A = A :=
  (v.act.fixedBy_apply.1 ((v.fieldAt_le (N := v.act.fixedBy U)).2 ⟨fun _ _ _ c => v.act.fixedBy_apply.2 ⟨v.const_le c, fun g _ => v.act_const g c⟩,
    fun T t ψ f => v.act.fixedBy_apply.2 ⟨v.field_K t ψ, fun g m => (v.act_K g t ψ).trans (T.K_smul_of_fixes _ f m)⟩⟩ a)).2 g m

theorem fieldAt_act (h : ∀ u ∈ U', g * u * g⁻¹ ∈ U) (a : v.fieldAt U A) : v.fieldAt U' (v.act g A) := by
  refine PartialFieldEmb.mem_of_adjoin ((v.act g).restrict (v.fieldAt_le_field U)) (fun X c => ?_) (fun p => ?_) a <;> change v.fieldAt U' (v.act g _)
  · rw [v.act_const g c]; exact v.const_le_fieldAt _ c
  · rw [v.act_K g p.1.2, Frame.K_smul]
    exact v.fieldAt_K p.1.2 fun u m w => by simpa [mul_assoc] using p.2.2 _ (h u m) (w * g⁻¹)

theorem iSup_fieldAt {I : Sort*} {U : I → Level G} (h : ∀ V ∈ 𝓝 (1 : G), ∃ i, (U i : Set G) ⊆ V) : ⨆ i, v.fieldAt (U i) = v.field := by
  refine (iSup_le fun _ => v.fieldAt_le_field _).antisymm (v.field_le.2 ⟨le_iSup_of_le (h _ univ_mem).choose (v.const_le_fieldAt _), fun T m ψ =>
    ((⨆ i, v.fieldAt (U i)).closed Unit).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)⟩)
  obtain ⟨η, e, small⟩ := exists_pos_mul_lt e T.unit
  obtain ⟨δ, p, area⟩ := ψ.exists_lower_area e
  obtain ⟨i, s⟩ := h _ (ψ.inside_lower p).eventually_about
  obtain ⟨χ, f, lo, hi⟩ := exists_fixes_between (U i) fun u m => Divisor.Inside.le (s m)
  refine ⟨_, SubField.mem_iSup i (v.fieldAt_K m f), lt_of_le_of_lt ?_ small⟩
  rw [dist_comm]
  exact (T.dist_K_of_le _ hi).trans (mul_le_mul_of_nonneg_left (by linarith [Divisor.area_mono lo]) T.unit_pos.le)

theorem field_of_values (a : v.Values A Y) : v.field A := (v.field.closed ι).closure_subset <| Metric.mem_closure_iff.2 fun ε p =>
  let ⟨e, d, _⟩ := a ε p
  ⟨_, Class.relImage _ (v.const_le e.const) (Class.sigma _ fun i => v.field.perm_mem _ (v.field_K (e.g i).2.1.2 _)), d⟩

theorem tendsto_rk (a : v.Values A Y) : Tendsto (fun y => rk (Y y)) S.generic (𝓝 (rk A)) := v.tendsToType.tendsto_rk a

theorem tendsto_excess₂ (a : v.Values A Y) (b : v.Values B Z) : Tendsto (fun y => exc (Y y) (Z y)) S.generic (𝓝 (exc A B)) :=
  (v.tendsto_rk (a.sup b)).sub (v.tendsto_rk b)

theorem tendsto_dist (a : v.Values A Y) (b : v.Values B Z) : Tendsto (fun y => dist (Y y) (Z y)) S.generic (𝓝 (dist A B)) :=
  v.tendsToType.tendsto_dist a b

theorem values_iff (a : v.Values A Y) : v.Values A Z ↔ Tendsto (fun y => dist (Z y) (Y y)) S.generic (𝓝 0) :=
  ⟨fun b => dist_self A ▸ v.tendsto_dist b a, fun t => .of_near fun _ e => ⟨A, Y, a, by simpa, t.eventually_lt_const e⟩⟩

theorem eq_of_values (a : v.Values A Y) (b : v.Values B Y) : A = B := by simpa [eq_comm] using v.tendsto_dist a b

theorem values_block {T : ι → Frame Ω G P} (m : ∀ i, T i ∈ v.frames) (ψ) : v.Values (Frame.block T ψ v.pt) (Frame.block T ψ) :=
  tracks_pi fun i => v.values_K (m i) _

theorem values_relImage {R : Ω.Sub (ι ⊕ κ)} (c : v.const R) (a : v.Values A Y) : v.Values (R.relImage A) fun y => R.relImage (Y y) :=
  ((a.comap _).inf (v.values_const c)).map _

theorem exists_expr_values (a : v.Values A Y) {ε : ℝ} (p : 0 < ε) : ∃ (n : ℕ) (T : Fin n → Frame Ω G P) (ψ : Fin n → Profile G)
    (R : Ω.Sub (Fin n × Unit ⊕ ι)), (∀ i, T i ∈ v.frames ∧ S.Fits (T i) (ψ i)) ∧ v.const R ∧ dist A (R.relImage (Frame.block T ψ v.pt)) < ε ∧
      ∀ᶠ y in S.generic, dist (Y y) (R.relImage (Frame.block T ψ y)) < ε :=
  let ⟨n, T, ψ, R, m, c, d⟩ := v.exists_expr_fits (v.field_of_values a) univ_mem p
  ⟨n, T, ψ, R, fun i => ⟨(m i).1, (m i).2.1⟩, c, d, (v.tendsto_dist a (v.values_relImage c (v.values_block (m · |>.1) ψ))).eventually_lt_const d⟩

theorem values_mono {F : S.Ground} (l : v.toGround.GroundLe F) (g : F.Generic v.pt) (a : v.Values A Y) : Values ⟨F, _, g⟩ A Y := .of_near fun _ p =>
  let ⟨_, _, ψ, _, m, c, d⟩ := v.exists_expr_values a p
  ⟨_, _, values_relImage ⟨F, _, g⟩ (l.const c) (values_block ⟨F, _, g⟩ (fun i => l.frames (m i).1) ψ), d⟩

theorem values_act (a : v.Values A Y) (g : G) : v.Values (v.act g A) fun y => Y (g • y) := .of_near fun _ p => by
  obtain ⟨n, T, ψ, R, m, c, d, near⟩ := v.exists_expr_values a p
  have m (i) := (m i).1
  have b := v.values_relImage c (v.values_block m fun i => (ψ i).about g)
  simp only [Frame.block, ← Frame.K_smul] at b
  refine ⟨_, _, b, lt_of_eq_of_lt ?_ d, (S.tendsto_smul_generic g).eventually near⟩
  rw [← (v.act g).dist_eq (v.field_of_values a) (Class.relImage _ (v.const_le c) (v.field_block m ψ)),
    (v.act g).map_relImage (v.const_le c) (v.field_block m ψ), v.act_const g c, Frame.block, (v.act g).map_pi fun i => v.field_K (m i) _]
  simp only [v.act_K g (m _)]

theorem exists_values (a : v.field A) {R : Set Site} (o : On R A) : ∃ Y, v.Values A Y ∧ ∀ y, v.adjoin y (Y y) ∧ On R (Y y) := by
  have (n : ℕ) : ∃ B Y, v.Values B Y ∧ dist A B < 1 / 2 ^ n ∧ (∀ y, v.adjoin y (Y y)) ∧ ∀ᶠ U in Site.large, ∀ y, On U (Y y) := by
    obtain ⟨_, T, ψ, Q, m, c, d⟩ := v.exists_expr a (ε := 1 / 2 ^ n) (by positivity)
    refine ⟨_, _, v.values_relImage c (v.values_block m ψ), d,
      fun y => Class.relImage _ (v.const_le_adjoin y c) (Class.pi _ fun i => v.adjoin_K (m i) y _), ?_⟩
    filter_upwards [eventually_on Q, eventually_all.2 fun i => Site.eventually_subset (T i).countable] with U q t y
    exact Class.relImage _ q (Class.pi _ fun i => On.mono ((T i).on_K ..) (t i))
  choose B f b d m on using this
  obtain ⟨U, u, on⟩ := Site.exists_large (eventually_countable_forall.2 on)
  obtain ⟨Y, cl, near⟩ := exists_germ (f := f) (C := 4) (by simp) fun n => (v.tendsto_dist (b n) (b (n + 1))).eventually_le_const
    ((dist_triangle_left _ _ A).trans_lt ((add_lt_add (d _) (d _)).trans_le (by field_simp; rw [pow_succ]; linarith [pow_pos (two_pos (α := ℝ)) n])))
  have y : v.Values A Y := .of_near fun ε e => by
    obtain ⟨n, h⟩ := (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop (4 : ℝ)).eventually_lt_const e).exists
    exact ⟨_, _, b n, (d n).trans (lt_of_le_of_lt (by gcongr; simp) h), (near n).mono fun y a => (dist_comm ..).trans_lt (a.trans_lt h)⟩
  have m (y) : v.adjoin y (Y y) := closure_minimal (Set.range_subset_iff.2 (m · y)) ((v.adjoin y).closed ι) (cl y)
  have on (y) : On U (Y y) := closure_minimal (t := {X | On U X}) (Set.range_subset_iff.2 (on · y)) (On.closed U ι) (cl y)
  obtain ⟨R, sub, r, o⟩ := On.exists_countable o
  choose Z z off d using fun y => (v.adjoin y).exists_on_dist_le_distOver r (m y)
  obtain ⟨g, fix, fresh⟩ := exists_copy r (u.mono Set.sdiff_subset) u (Set.disjoint_sdiff_right (t := U))
  refine ⟨Z, (v.values_iff y).2 (squeeze_zero (g := fun y => dist (Y y) (perm g (Y y))) (fun _ => dist_nonneg) (fun y => (d y).trans_eq ?_) ?_),
    fun y => ⟨z y, On.mono (off y) sub⟩⟩
  · exact distOver_eq r fix (On.indepOver (on y) (On.copy (T := U \ R) (On.mono (on y) (by simp)) fix)
      fun s h => h.2.resolve_right (Set.disjoint_left.1 fresh h.1))
  · simpa [On.fixed o fix] using v.tendsto_dist y (y.copy g)

end Surface.Var
end SteinbergRankThree
