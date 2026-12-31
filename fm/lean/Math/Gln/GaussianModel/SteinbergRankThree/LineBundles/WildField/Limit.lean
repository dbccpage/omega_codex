import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.CurvesOnSites
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.PowerSum

noncomputable section

namespace SteinbergRankThree.Bundles

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Equiv DeFinettiTheory Filter Topology Lin.Sub
open Curve (sites)
open GaussianFoundations.Laurent (Op)
open scoped Pointwise Classical

theorem DeFinettiTheory.exists_limOp {I : Type} {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] {N : Lin} [Ranked N] (Λ : Ultra 𝒰 L N) :
    ∃ f : (∀ i, Op (L i)) →+* Op N, ∀ x, (f x).graph = Λ.lim fun i => (x i).graph := by
  choose f h using fun x : ∀ i, Op (L i) => (Op.exists_graph (Γ := Λ.lim fun i => (x i).graph)).2
    (by rw [← Λ.lim_map _ trivial, ← Λ.lim_comap _ trivial]; simp)
  refine ⟨.mk' ⟨⟨f, ?_⟩, fun _ _ => ?_⟩ fun _ _ => ?_, h⟩ <;>
    simp [← Op.graph_inj, h, Op.graph_one, Op.graph_mul, Op.graph_add, relOfMat, relComp, relSymm, relProd]

namespace Tests

variable {K : Lin} [Tensor K] [Datum] [ValuedField K] (𝒯 : Tests K) {I J : Finset (Curve 𝒯.B)} {P Q : K.Sub Unit} {U : Set Site} {π : Perm Site}
  {a : Bop K}

def stages : Filter 𝒯.Stage := (atTop ×ˢ Site.large).comap fun T => (T.keys, T.S)

theorem eventually_subset (c : U.Countable) : ∀ᶠ T in 𝒯.stages, U ⊆ T.S := ((Site.eventually_subset c).prod_inr _).comap _

theorem eventually_on {ι : Type} [Finite ι] (X : K.Sub ι) : ∀ᶠ T in 𝒯.stages, On T.S X := ((GaussianFoundations.eventually_on X).prod_inr _).comap _

theorem eventually_keys (A : Finset Site) : ∀ᶠ T in 𝒯.stages, A ⊆ T.keys := ((eventually_ge_atTop A).prod_inl _).comap _

theorem eventually_group (f : {s | π s ≠ s}.Finite) : ∀ᶠ T in 𝒯.stages, π ∈ T.group :=
  (𝒯.eventually_keys f.toFinset).mono fun _ l => Stage.mem_group.2 fun _ => not_imp_comm.1 fun n => l (by simpa)

variable {𝒯}

theorem eventually_fits (a : Curve.Apart I) : ∀ᶠ T in 𝒯.stages, T.Fits I T.S :=
  (𝒯.eventually_keys (I.image 𝒯.key)).mono fun _ l => ⟨a, Finset.image_subset_iff.1 l, le_rfl⟩

variable (𝒯) in
structure Tower where
  𝒰 : Ultrafilter (𝒯.Stage × ℕ)
  eventually {p : 𝒯.Stage × ℕ → Prop} : (∀ᶠ T in 𝒯.stages, ∀ᶠ n in atTop, p (T, n)) → ∀ᶠ i in 𝒰, p i

theorem HasModels.tower (h : 𝒯.HasModels) : Nonempty 𝒯.Tower := by
  have : 𝒯.stages.NeBot := comap_neBot fun s m => by
    obtain ⟨A, m⟩ := (Eventually.curry m).exists
    obtain ⟨S, c, m⟩ := Site.exists_large m
    obtain ⟨T, rfl, rfl⟩ := h.exists_stage A c
    exact ⟨T, m⟩
  have : (𝒯.stages.curry (atTop : Filter ℕ)).NeBot := frequently_true_iff_neBot _ |>.1 (by simp only [frequently_curry_iff, frequently_const])
  exact ⟨.of (𝒯.stages.curry atTop), fun h => Ultrafilter.of_le _ h⟩

abbrev level (i : 𝒯.Stage × ℕ) : Lin := power (i.1.model.N i.2) i.1.group

def act (a : Bop K) (i : 𝒯.Stage × ℕ) : Op (level i) := Power.hom _ (i.1.model.κ a i.2)

def swap (π : Perm Site) (i : 𝒯.Stage × ℕ) : Op (level i) := Power.op 1 fun ρ => if m : π ∈ i.1.group then ρ * ⟨π, m⟩ else ρ

theorem swap_apply {i : 𝒯.Stage × ℕ} (m : π ∈ i.1.group) (x ρ) : swap π i x ρ = x (ρ * ⟨π, m⟩) := congrArg x (dite_eq_left m)

def value (X : 𝒯.Stage → Perm Site → K.Sub Unit) (i : 𝒯.Stage × ℕ) : (level i).Sub Unit := Power.sum fun π => i.1.model.Ψ (X i.1 π.1) i.2

namespace Tower

variable (Z : 𝒯.Tower) {X Y : 𝒯.Stage → Perm Site → K.Sub Unit}

theorem always {p : 𝒯.Stage → Prop} (h : ∀ᶠ T in 𝒯.stages, p T) : ∀ᶠ i : _ × ℕ in Z.𝒰, p i.1 := Z.eventually (h.mono fun _ h => .of_forall fun _ => h)

open scoped BigOperators in
theorem tendsto {f : ∀ T : 𝒯.Stage, T.group → ℕ → ℝ} {x} (h : ∀ᶠ T in 𝒯.stages, ∀ π, Tendsto (f T π) atTop (𝓝 x)) :
    Tendsto (fun i : _ × ℕ => 𝔼 π, f i.1 π i.2) Z.𝒰 (𝓝 x) := fun _ m => Z.eventually <| h.mono fun T h => by
  have := (tendsto_finsetSum .univ fun π _ => h π).div_const (Fintype.card T.group)
  simp only [← Fintype.expect_eq_sum_div_card, Fintype.expect_const] at this; exact this m

abbrev N : Lin := Ultraproduct Z.𝒰 level

abbrev Λ : Ultra Z.𝒰 level Z.N := ultra ..

def op : (∀ i : 𝒯.Stage × ℕ, Op (level i)) →+* Op Z.N := (exists_limOp Z.Λ).choose

theorem graph_op (r) : (Z.op r).graph = Z.Λ.lim fun i => (r i).graph := (exists_limOp Z.Λ).choose_spec r

theorem op_congr {r s} (h : ∀ᶠ i in Z.𝒰, r i = s i) : Z.op r = Z.op s := by
  rw [← Op.graph_inj, graph_op, graph_op]; exact Z.Λ.lim_congr (h.mono fun _ => congrArg _)

theorem image_op (r X) : (toMap (Z.op r)).image (Z.Λ.lim X) = Z.Λ.lim fun i => (toMap (r i)).image (X i) := by
  simp only [Lin.Map.image, graph_toMap, graph_op, relImage, Z.Λ.lim_map _ trivial, Z.Λ.lim_comap _ trivial, Z.Λ.lim_inf trivial trivial]

theorem stable_op {r} {X : ∀ i, (level i).Sub Unit} (h : ∀ᶠ i in Z.𝒰, stable (r i) (X i)) : stable (Z.op r) (Z.Λ.lim X) := by
  rw [stable_iff, image_op]; exact Z.Λ.lim_mono (h.mono fun _ => stable_iff.1)

theorem exists_κ : ∃ κ : Bop K →+* Op Z.N, ∀ a, ‖a‖ ≤ 1 → κ a = Z.op (act a) := by
  have ev (a b : Bop K) := Z.always ((𝒯.eventually_on (Bop.val a).graph).and (𝒯.eventually_on (Bop.val b).graph))
  refine exists_extend (fun a => Z.op (act a)) (.trans (Z.op_congr (.of_forall fun i => ?_)) Z.op.map_one)
    (fun {a b} x y => .trans (Z.op_congr ((ev a b).mono fun i o => ?_)) (map_add ..))
    (fun {a b} x y => .trans (Z.op_congr ((ev a b).mono fun i o => ?_)) (map_mul ..)) ?_
  · rw [act, i.1.model.κ_one]; rfl
  · rw [act, i.1.model.κ_add ⟨x, o.1⟩ ⟨y, o.2⟩]; rfl
  · rw [act, i.1.model.κ_mul ⟨x, o.1⟩ ⟨y, o.2⟩]; rfl
  have : rk (Z.op (act (Bop.power K 1))).ker = 0 := by
    rw [Op.ker, graph_op, ← Z.Λ.lim_comap _ trivial]
    refine tendsto_nhds_unique (Z.Λ.tendsto_rk _) ((Z.tendsto (.of_forall fun T _ => T.model.rk_ker)).congr fun i => ?_)
    rw [← Op.ker, act, Power.ker_hom, Power.rk_sum]
  exact Op.isUnit_iff_bijective.2 ⟨Op.ker_eq_bot.1 (rk_eq_zero.1 this), Op.range_eq_top.1 (eq_of_le_of_rk_le le_top (by simp at this ⊢; linarith))⟩

def κ : Bop K →+* Op Z.N := Z.exists_κ.choose

theorem κ_eq (h : ‖a‖ ≤ 1) : Z.κ a = Z.op (act a) := Z.exists_κ.choose_spec a h

def τ (π : Perm Site) : Op Z.N := Z.op (swap π)

@[simp] theorem τ_one : Z.τ 1 = 1 :=
  (Z.op_congr (s := 1) (.of_forall fun i => Op.ext fun x => funext fun ρ => show x (dite ..) = x ρ from congrArg x (by simp [one_mem]))).trans Z.op.map_one

theorem τ_mul {ρ : Perm Site} (p : {s | π s ≠ s}.Finite) (q : {s | ρ s ≠ s}.Finite) : Z.τ (π * ρ) = Z.τ π * Z.τ ρ :=
  .trans (Z.op_congr (s := swap π * swap ρ) <| (Z.always ((𝒯.eventually_group p).and (𝒯.eventually_group q))).mono fun i m =>
    Op.ext fun x => funext fun _ => (swap_apply (mul_mem m.1 m.2) ..).trans ((swap_apply m.1 (swap ρ i x) _).trans (swap_apply m.2 ..)).symm) (map_mul ..)

theorem stable_κ {ι : Type} [Finite ι] {X : Z.N.Sub ι} (h : ∀ b : Bop K, b.IntOn U → stable (Z.op (act b)) X) (o : a.On U) : stable (Z.κ a) X := by
  obtain ⟨n, l⟩ := (eventually_integral a).exists
  have z := (Bop.on_power (K := K) U 1).pow n
  have u := ((Bop.power K 1).isUnit.pow n).map Z.κ
  have p := h _ ⟨norm_power_le n, z⟩
  have q := h _ ⟨l, z.mul o⟩
  rw [← Z.κ_eq (norm_power_le n)] at p
  rw [← Z.κ_eq l, map_mul] at q
  have := eq_of_le_of_rk_le (b := X) (fun _ m => let ⟨x, m, e⟩ := Op.mem_turn_graph.1 m; e ▸ p x m) (rk_turn_graph u X).ge
  exact fun x m => (Op.apply_mem_turn u).1 (this.ge (q x m))

theorem commute_κ {r} (h : ∀ b : Bop K, b.IntOn U → Commute (Z.op (act b)) r) (o : a.On U) : Commute (Z.κ a) r :=
  stable_graph.1 (Z.stable_κ (fun b i => stable_graph.2 (h b i)) o)

theorem commute_κ_τ (a π) : Commute (Z.κ a) (Z.τ π) :=
  Z.commute_κ (U := .univ) (fun b _ => Commute.map (x := act b) (y := swap π) rfl Z.op) (on_univ _)

def pr (I : Finset (Curve 𝒯.B)) (P : K.Sub Unit) : Z.N.Sub Unit := Z.Λ.lim (value fun T => T.hide I P)

theorem _root_.SteinbergRankThree.Bundles.Tests.Pair.eventually (h : 𝒯.Pair I P Q) : ∀ᶠ T in 𝒯.stages, T.Fits I T.S ∧ On T.S P ∧ On T.S Q :=
  (eventually_fits (𝒯.apart h)).and ((𝒯.eventually_on P).and (𝒯.eventually_on Q))

theorem rank_auxSub_eq (h : 𝒯.Mem I P) : rk (Z.pr I P) = 𝒯.share I P := by
  refine tendsto_nhds_unique (Z.Λ.tendsto_rk _) ?_
  simp only [value, Power.rk_sum]
  refine Z.tendsto (f := fun T π n => rk (T.model.Ψ (T.hide I P π) n)) (h.eventually.mono fun T ⟨f, p, _⟩ π => ?_)
  have ⟨t, e, _⟩ := f.pair π.2 h p p
  exact e ▸ T.model.rk_eq t (f.on_free π.2 p)

theorem image_le (h : 𝒯.Mem I P) (l : ‖a‖ ≤ 1) (fin : {s | π s ≠ s}.Finite) (k : ∀ᶠ T in 𝒯.stages, ∀ ρ ∈ T.group, (Y T ρ = ⊥ ∨ 𝒯.Mem T.curves (Y T ρ)) ∧
    On (sites T.curves ∪ T.S) (Y T ρ) ∧ (Bop.val a).image (T.hide I P (ρ * π)) ≤ Y T ρ) :
    (toMap (Z.κ a * Z.τ π)).image (Z.pr I P) ≤ Z.Λ.lim (value Y) := by
  rw [Z.κ_eq l, τ, ← map_mul, pr, image_op]
  refine (Z.Λ.lim_mono (Y := fun i => Power.sum fun ρ => (toMap (i.1.model.κ a i.2)).image (i.1.model.Ψ (i.1.hide I P (ρ.1 * π)) i.2)) ?_).trans ?_
  · refine (Z.always (𝒯.eventually_group fin)).mono fun i m => Lin.Map.image_le_iff.2 fun x h => Lin.Map.mem_preimage.2 (Power.mem_sum.2 fun ρ =>
      ?_)
    have := Power.mem_sum.1 h (ρ * ⟨π, m⟩)
    rw [Subgroup.coe_mul] at this
    exact Lin.Map.mem_image.2 ⟨_, this, funext fun _ => congrArg (i.1.model.κ a i.2) (swap_apply m (x ()) ρ).symm⟩
  simp only [Z.Λ.lim_le_iff, value, Power.excess_sum_eq_expect]
  refine Z.tendsto (f := fun T ρ n => exc ((toMap (T.model.κ a n)).image (T.model.Ψ (T.hide I P (ρ.1 * π)) n)) (T.model.Ψ (Y T ρ) n)) ?_
  filter_upwards [h.eventually, k, 𝒯.eventually_group fin, 𝒯.eventually_on (Bop.val a).graph] with T ⟨f, p, _⟩ k m o ρ
  have ⟨x, y, z⟩ := k ρ ρ.2
  exact T.model.image_le (f.pair (mul_mem ρ.2 m) h p p).1 x (f.on_free (mul_mem ρ.2 m) p) y ⟨l, o⟩ z

theorem image_pr_le (h : 𝒯.Mem I P) (h' : 𝒯.Mem J Q) (l : ‖a‖ ≤ 1) (fin : {s | π s ≠ s}.Finite)
    (k : ∀ᶠ T in 𝒯.stages, ∀ ρ ∈ T.group, (Bop.val a).image (T.hide I P (ρ * π)) ≤ T.hide J Q ρ) : (toMap (Z.κ a * Z.τ π)).image (Z.pr I P) ≤ Z.pr J Q :=
  Z.image_le h l fin <| (k.and h'.eventually).mono fun _ ⟨k, f, q, _⟩ ρ m => ⟨.inr (f.pair m h' q q).1, f.on_free m q, k ρ m⟩

theorem auxSub_mono (h : 𝒯.Mem I P) (k : 𝒯.Mem I Q) (l : P ≤ Q) : Z.pr I P ≤ Z.pr I Q := fun x m =>
  Z.image_pr_le (a := 1) (π := 1) h k (by simp) (by simp) (.of_forall fun T ρ _ => by
    rw [Bop.val.map_one, Lin.Map.image_one]; exact inf_le_inf_right _ ((perm _).mono l)) (Lin.Map.mem_image.2 ⟨x, m, by simp⟩)

theorem pr_inf_and_pr_sup (h : 𝒯.Pair I P Q) : Z.pr I (P ⊓ Q) = Z.pr I P ⊓ Z.pr I Q ∧ Z.pr I (P ⊔ Q) = Z.pr I P ⊔ Z.pr I Q := by
  have := h.eventually.mono fun T k (π : T.group) => T.model.pair (k.1.pair π.2 h k.2.1 k.2.2).1 (k.1.on_free π.2 k.2.1) (k.1.on_free π.2 k.2.2)
  refine ⟨(le_inf (Z.auxSub_mono h.inf h.left inf_le_left) (Z.auxSub_mono h.inf h.right inf_le_right)).antisymm ?_,
    (sup_le (Z.auxSub_mono h.left h.sup le_sup_left) (Z.auxSub_mono h.right h.sup le_sup_right)).antisymm' ?_⟩
  · rw [pr, pr, pr, ← Z.Λ.lim_inf trivial trivial, Z.Λ.lim_le_iff]
    refine (Z.tendsto (this.mono fun _ h π => (h π).1)).congr fun i => ?_
    simp only [value, Power.sum_inf, Power.excess_sum_eq_expect, Stage.hide, Hom.map_inf, ← inf_inf_distrib_right]
  · rw [pr, pr, pr, ← Z.Λ.lim_sup trivial trivial, Z.Λ.lim_le_iff]
    refine (Z.tendsto (this.mono fun _ h π => (h π).2)).congr' ((Z.always h.eventually).mono fun i ⟨f, p, q⟩ => ?_)
    simp only [value, Power.sum_sup, Power.excess_sum_eq_expect, fun π : i.1.group => (f.pair π.2 h p q).2.2]

theorem pr_inf_eq_of_subset (l : I ⊆ J) (a : Curve.Apart J) (o : On (sites (J \ I))ᶜ P) : Z.pr J (P ⊓ J.inf 𝒯.V) = Z.pr I P :=
  Z.Λ.lim_congr <| (Z.always ((eventually_fits a).and (𝒯.eventually_on P))).mono fun i ⟨f, p⟩ => by
    simp only [value, fun π : i.1.group => f.hide_extend π.2 l p o]

theorem pr_inf_eq_top (a : Curve.Apart I) : Z.pr I (I.inf 𝒯.V) = ⊤ :=
  eq_of_le_of_rk_le le_top (by simp [Z.rank_auxSub_eq (𝒯.frames a), share, (𝒯.pos a).ne'])

theorem pr_range_inf {e : Bop K} (h : 𝒯.Mem I ((Bop.val e).range ⊓ I.inf 𝒯.V)) (o : e.IntOn (sites I)ᶜ) (i : e * e = e) :
    Z.pr I ((Bop.val e).range ⊓ I.inf 𝒯.V) = (Z.κ e).range := by
  have ev : ∀ᶠ T in 𝒯.stages, e.On T.S ∧ ∀ ρ ∈ T.group, T.hide I ((Bop.val e).range ⊓ I.inf 𝒯.V) ρ = (Bop.val e).range ⊓ T.curves.inf 𝒯.V :=
    (h.eventually.and (𝒯.eventually_on (Bop.val e).graph)).mono fun T ⟨f, p⟩ =>
      ⟨p, fun ρ m => f.1.hide_const m (Class.HasMap.image p (Class.top _)) (Class.HasMap.image o.2 (Class.top _))⟩
  refine le_antisymm (fun x m => ?_) fun x m => ?_
  · have := Z.image_le (a := 1 - e) (π := 1) (Y := fun _ _ => ⊥) h (sub_eq_add_neg 1 e ▸ (IsUltrametricDist.norm_add_le_max ..).trans (by simp [o.1]))
      (by simp) (ev.mono fun T k ρ m => ⟨.inl rfl, Class.bot _, by
        grw [mul_one, k.2 ρ m, inf_le_left, ← Bop.range_mul, sub_mul, i]; simp⟩) (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)
    rw [show value (fun (_ : 𝒯.Stage) _ => ⊥) = fun _ => ⊥ from funext fun i => le_bot_iff.1 fun x m => funext₂ fun _ ρ =>
      congrFun (mem_bot.1 (i.1.model.Ψ_bot _ ▸ Power.mem_sum.1 m ρ)) (), Z.Λ.lim_bot] at this
    exact Op.mem_range.2 ⟨x (), .symm (by simpa [Laurent.unit_fun_eq, sub_eq_zero] using this)⟩
  · obtain ⟨y, q⟩ := Op.mem_range.1 m
    exact Z.image_pr_le (π := 1) (𝒯.frames (𝒯.apart h)) h o.1 (by simp) (ev.mono fun T k ρ m => k.2 ρ m ▸ T.image_V k.1 (Lin.Map.image_mono _ le_top))
      (Lin.Map.mem_image.2 ⟨fun _ => y, by simp [Z.pr_inf_eq_top (𝒯.apart h), q]⟩)

theorem exists_stable (h : 𝒯.Mem I P) (o : On Uᶜ P) :
    ∃ X, Z.Λ.lim X = Z.pr I P ∧ ∀ᶠ i : 𝒯.Stage × ℕ in Z.𝒰, ∀ a : Bop K, a.IntOn U → a.On i.1.S → stable (act a i) (X i) := by
  choose! Y t s using fun (T : 𝒯.Stage) (π : T.group) (f : T.Fits I T.S) (p : On T.S P) => T.model.stable (U := T.S ∩ U) (f.pair π.2 h p p).1
    (by rw [Set.sdiff_self_inter]; exact Stage.Fits.on_hide ⟨f.1, f.2, Set.sdiff_subset⟩ π.2 (On.inter p o)) (by simp)
  refine ⟨fun i => Power.sum (Y i.1 · i.2), ?_, (Z.always h.eventually).mono fun i ⟨f, p, _⟩ a u v x m =>
    Power.mem_sum.2 fun π => s _ π f p _ a ⟨u.1, On.inter v u.2⟩ _ (Power.mem_sum.1 m π)⟩
  simp only [pr, Z.Λ.lim_eq_iff, value, Power.dist_sum]
  exact Z.tendsto (f := fun T π n => dist (Y T π n) (T.model.Ψ (T.hide I P π) n)) (h.eventually.mono fun T ⟨f, p, _⟩ π => t T π f p)

end Tower

end Tests

end SteinbergRankThree.Bundles
