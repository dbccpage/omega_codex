import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Nodes.FibreOnBand
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Nodes.ProductOfTests

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space NumberField Fibres RamanujanBound.Statement Filter
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True.Finite (on)
open Grand (HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph step IsGauss)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Tests.Cusp (weight IsTame)
open GaussianFoundations.Ideles (Place)

theorem term_congr {P Λ ι L : Type} [PseudoMetricSpace Λ] {k} {Y : Space P} {A : Atlas Y k Λ ι L} (N : A.Net) {B D : P → ℝ} (b : 0 ≤ B) (d : 0 ≤ D) (x : Below B D) (y : Below D B)
    (T f) : N.term T f B = N.term T f D := by
  have {B D : P → ℝ} (b : 0 ≤ B) {π : Patch Y k Λ} {w χ t} : Below D B → π.IsFar T w B χ t → π.IsFar T w D χ t := fun ⟨c, _, l⟩ h =>
    h.mono ⌈c⌉₊ fun p _ => (le_of_abs_le (l p)).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (b p))
  exact funext₂ fun χ l => congrArg Classical.epsilon (funext fun _ => propext ⟨this b y, this d x⟩)

variable {P : Type} [Divisors P] {n N d j : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero d] [IsGauss (Fld n)]
  {pr : P → Pair n} {𝔭 : Place (Fld n)} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {α : Fin (frank n) → ℂ} {ρ : ℝ → ℂ} {f : Lattices n N → ℝ} {η : ℝ} {W : P → ℝ}

theorem net_crossing {S : Set P} {c : P → Grand.Chain n} {τ} (K : Charts S c τ N) {ϖ z} (span : 𝔭.asIdeal = .span {ϖ}) (O : IsGood N c τ ϖ z (step 𝔭))
    (tame : IsTame N φ) (cusp : IsCuspForm φ) (satake : HasSatake 𝔭 φ α) (good : ↑N ∉ 𝔭.asIdeal) (pos : j ≠ 0) (lip : LocallyLipschitz ρ)
    (supp : ∀ t, ρ t ≠ 0 → |t - (0 - j * step 𝔭)| ≤ 1 / 5) (rapid : K.net.Rapid {x | |spot x - 0| ≤ 1 / 5} f) {A : S → ℝ} {a a'}
    (b : K.atlas.Admits {x | |spot x - 0| ≤ 1 / 5} A a) (b' : K.atlas.Admits {x | |spot x - (0 - j * step 𝔭)| ≤ 1 / 5} (A ⊓ z) a')
    (cv : (space S).ConvexOn {p | 0 < (A ⊓ z) p} (-(A ⊓ z))) (s : weight N φ (crossed 𝔭 α j ρ) ∈ K.atlas.smooth) :
    K.net.Crossing f (weight N φ ρ) ((frank n : ℝ) • weight N φ (crossed 𝔭 α j ρ)) A z z z K.xi := by
  have : IsScalarTower (𝓞 (Fld n)) (𝔭.adicCompletionIntegers (Fld n)) (𝔭.adicCompletion (Fld n)) := .of_algebraMap_eq fun _ => rfl
  obtain ⟨L, g, mat, sum⟩ := (completes span).exists_sublattices (K := 𝔭.adicCompletion (Fld n)) (k := frank n) pos
  choose y sub using fun x => Cusp.exists_isSub span good (det_smith (γ := L.γ x) (c := L.c x))
  have cpt : HasCompactSupport ρ := .of_support_subset_isCompact (isCompact_closedBall (0 - j * step 𝔭) _) supp
  have rg := tame.rapid K (Z := {t | |t - (0 - j * step 𝔭)| ≤ 1 / 5}) lip cpt supp
  obtain ⟨H, _, bounded⟩ := K.net_bounded
  have dz := Space.mem_div O.flat.1
  have self := Below.of_le O.nonneg le_rfl
  replace s := Subalgebra.smul_mem _ s (frank n : ℝ)
  refine K.net.crossing bounded b b' cv rapid rg s dz O.nonneg self (mem_small.2 ⟨dz, self⟩)
    (cls_eq_zero.1 (cls_flat ⟨⟨_, O.flat.1, fun _ _ => rfl⟩, _, O.flat.2, fun _ _ => rfl⟩ dz)) zero_le_one fun o x => ?_
  obtain ⟨U, mem, cr⟩ := (K.eventually_crosses O L pos (fun x _ => sub x) b' (tame.isWeight lip cpt).frames rg.support inf_le_right self (mem_small.2 ⟨dz, self⟩) (one_mem _) s
    (by simp) (fun x m => by
      obtain ⟨F, eigen, top, val⟩ := tame.exists_eigen span good cusp satake m
      rw [Pi.smul_apply, weight, smul_eq_mul, ← Complex.re_ofReal_mul, crossed, ← mul_assoc, ← mul_assoc, Complex.ofReal_natCast,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Grand.fieldRank_pos n).ne'), mul_right_comm, ← top, ← RamanujanBound.Cusp.residues_eq, ← sum α F eigen, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun l k => ?_
      rw [val det_smith (sub l) (mat l), weight, spot_mul, (sub l).spot det_smith, (Finset.mem_filter.1 k).2, O.norm, ← sub_eq_add_neg, mul_assoc,
        mul_comm (ρ _), ← Complex.re_ofReal_mul, Complex.ofReal_intCast]) o x).exists_mem_of_smallSets
  exact ⟨U, mem, fun w i i' F d l deep => ⟨null_mono (K.xi_null o i i') fun p _ => (l p).trans inf_le_right,
    cr w i i' F d l fun p q => (deep p q).imp_left (one_mul _).ge.trans_lt⟩⟩

omit [IsGauss (Fld n)] in
theorem isShort_weight {σ} (tame : IsTame N φ) (lip : LocallyLipschitz ρ) (supp : ∀ t, ρ t ≠ 0 → |t - σ| ≤ 1 / 5) : IsShort (weight N φ ρ) σ :=
  ⟨tame.isWeight lip (.of_support_subset_isCompact (isCompact_closedBall σ _) supp), fun z => (supp _ fun e => z (by simp [weight, e])).trans (by norm_num)⟩

omit [IsGauss (Fld n)] in
theorem isShort_crossed (tame : IsTame N φ) (lip : LocallyLipschitz ρ) (supp : ∀ t, ρ t ≠ 0 → |t + j * step 𝔭| ≤ 1 / 5) : IsShort (weight N φ (crossed 𝔭 α j ρ)) 0 :=
  isShort_weight tame ((lipschitzWith_smul (_ : ℂ)).locallyLipschitz.comp (lip.comp (LocallyLipschitz.id.sub (.const _))))
    fun t z => by simpa using supp _ (right_ne_zero_of_mul z)

theorem crossing (h : IsFamily pr) (rank : 2 ≤ frank n) (good : ↑N ∉ 𝔭.asIdeal) (tame : IsTame N φ) (cusp : IsCuspForm φ) (satake : HasSatake 𝔭 φ α) (pos : j ≠ 0)
    (lip : LocallyLipschitz ρ) (supp : ∀ t, ρ t ≠ 0 → |t + j * step 𝔭| ≤ 1 / 5) (w : Cusp.IsWeight f) (near : ∀ z, f z ≠ 0 → |spot z| ≤ 1 / 5) (band : OnBand pr η W) :
    letI Z := special pr 𝔭
    ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ → ∀ ⦃M⦄, T.LiesOn W M → T.res (leg pr 𝔭) (test pr T (weight N φ ρ) Z (test pr T f Z χ)) M =
      T.res (leg pr 𝔭) (test pr T (weight N φ (crossed 𝔭 α j ρ)) Z (test pr T f Z χ)) M := by
  have sp := isSpecial h rank good
  have ins := isInside_leg h 𝔭
  obtain ⟨ϖ, span, O⟩ := (atPrime h good).isGood
  rw [← on_leg] at O
  obtain ⟨⟨c, pc, le⟩, k, pk, meet⟩ := And.intro band.le (band.meets 𝔭)
  set Z := special pr 𝔭
  set z := leg pr 𝔭
  let K := sp.charts
  have supp' (t) (ne : ρ t ≠ 0) : |t - (0 - j * step 𝔭)| ≤ 1 / 5 := by simpa using supp t ne
  have sf : IsShort f 0 := ⟨w, fun z => by rw [sub_zero]; linarith [near _ z]⟩
  have sg := isShort_weight tame lip supp'
  have sv := isShort_crossed (α := α) tame lip supp
  set v := weight N φ (crossed 𝔭 α j ρ)
  let E : P → ℝ := c • fun p => (pr p).chain.zp N
  have dE : E ∈ (whole P).Div := Submodule.smul_mem _ _ (Space.mem_div (K.units.isConvex_zp₂ N))
  have nE (p) : 0 ≤ E p := mul_nonneg pc.le ((pr p).chain.fibreWeight_nonneg N)
  let A := k • Z ⊔ (W - E)
  have dA : A ∈ (whole P).Div := sup_div (Submodule.smul_mem _ _ sp.1.div) (sub_mem band.div dE)
  have nA : 0 ≤ A := le_sup_of_le_left (smul_nonneg pk.le sp.1.nonneg)
  have eq : A ⊓ z = k • Z ⊓ z := funext fun p => by
    have := meet p; have := nE p; simp only [A, Pi.inf_apply, Pi.sup_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; generalize k * Z p = x at *; grind
  have below : Below (A ⊓ z) Z := below_of_le (le_inf nA ins.2) k fun p => eq ▸ min_le_left ..
  have above : Below Z (A ⊓ z) := below_of_le sp.1.nonneg (k⁻¹ + 1) fun p => by
    rw [eq, Pi.inf_apply, mul_min_of_nonneg _ _ (by positivity), Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    exact le_min (le_mul_of_one_le_left (sp.1.nonneg p) (by simp [add_mul, pk.ne', pk.le])) ((min_le_left ..).trans (le_mul_of_one_le_left (ins.2 p) (by simp [pk.le])))
  have bound {g σ} (s : IsShort (N := N) g σ) := ((sp.isLocal (d := d) s).comp (sp.isLocal sf) sp.1.div).bound
  suffices ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ → ∀ ⦃M⦄, T.LiesOn A M →
      T.res z (test pr T (weight N φ ρ) Z (test pr T f Z χ)) M = T.res z (test pr T v Z (test pr T f Z χ)) M by
    filter_upwards [this, eventually_theories_of_rich (eventually_two band.div dE), eventually_theories_of_rich (eventually_res band.div ins.1 ins.2 (band.below 𝔭)), bound sg, bound sv,
      eventually_theories_of_rich (eventually_away dE ins.1 ins.2 fun p q => (mul_eq_zero_of_right c (O.level ⟨p, sharp_of_leg q⟩ q)).le)] with T e two res ⟨_, x⟩ ⟨_, y⟩ away a χ t
    exact two (res.2.1 (x t).1) (res.2.1 (y t).1) (fun N _ m => (away (x t).1 m).trans (away (y t).1 m).symm) fun N _ m => e t (m.mono fun _ _ => le_sup_right)
  by_cases ne : on (sharp pr) A = 0
  · filter_upwards [bound sg, bound sv, eventually_theories_of_rich (eventually_away dA ins.1 ins.2 fun p q => (congrFun ne ⟨p, sharp_of_leg q⟩).le)]
      with T ⟨_, x⟩ ⟨_, y⟩ away a χ t M m using (away (x t).1 m).trans (away (y t).1 m).symm
  obtain ⟨⟨a, b⟩, a', b'⟩ := And.intro (sp.2.admits K 0) (sp.2.admits K (0 - j * step 𝔭))
  have := b.pos; have := b'.pos
  have cross := net_crossing K span O tame cusp satake good pos lip supp' (w.rapid K fun _ z => by simpa using near _ z) (A := on _ A) (a := k * a + c) (a' := k * a')
    ⟨on_div dA, (nA ·), by positivity, fun o p e core m => by
      have x : Z p ≤ _ := b.le o p e core (m.out.trans (by norm_num))
      have n := nonneg_of_mul_nonneg_right ((sp.1.nonneg p).trans x) b.pos
      rw [add_mul, mul_assoc]
      refine max_le (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left x pk.le) (by positivity)) (le_add_of_nonneg_of_le (by positivity) ?_)
      obtain q | q := le_or_gt (W p) 0
      · exact (sub_nonpos.2 (q.trans (nE p))).trans (by positivity)
      obtain ⟨t, s, l⟩ := le p p.2 q
      obtain rfl := graph_apart (pr p).det_fixed (pos_of_mul_pos_right (q.trans_le l) pc.le).ne' (((pr p).chain.fibreWeight_nonneg N).trans_lt (sp.2.lt_graph K e)).ne' (by
        have m : |spot (K.point o p) - 0| ≤ _ := m
        rw [abs_lt]; constructor <;> linarith [abs_le.1 s, abs_le.1 m, band.small, Real.log_two_gt_d9])
      change W p - c * _ ≤ c * ((K.patch o).e p + (K.patch o).main p)
      rw [(K.of_core e core).1, (K.isChart o).main e, Tube.view_zParameter, sub_add_sub_cancel', mul_sub]
      exact sub_le_sub_right l _⟩
    ⟨on_div (inf_div dA ins.1), (le_inf nA ins.2 ·), by positivity, fun o p e core m => (congrFun eq p).trans_le <| (min_le_left ..).trans <|
      (mul_le_mul_of_nonneg_left (b'.le o p e core (m.out.trans (by norm_num))) pk.le).trans (mul_assoc ..).ge⟩
    (sp.2.convexOn.elim fun u ⟨cv, e⟩ => ⟨_, (space _).sup_mem ((space _).Convex.smul_mem pk.le cv) O.flat.2, fun p (q : 0 < (A ⊓ z) p) => by
      change -(A ⊓ z) p = max (k * u p) (-z p)
      rw [eq] at q ⊢
      rw [← @e p (pos_of_mul_pos_right (lt_min_iff.1 q).1 pk.le), Pi.neg_apply, mul_neg]; exact neg_inf ..⟩) (sv.rapid K).1
  have ru := Subalgebra.smul_mem _ (sv.rapid K).1 (frank n : ℝ)
  have su := (Function.support_const_smul_subset (frank n : ℝ) v).trans (sv.rapid K).2
  refine of_pads sp.1 ins ?_
  obtain ⟨_, _, bounded⟩ := K.net_bounded
  filter_upwards [of_formally ins dA nA ne below cross, sp.inner_test (sf.rapid K).1 (sf.rapid K).2, sp.inner_test (sg.rapid K).1 (sg.rapid K).2, sp.inner_test ru su,
    eventually_inner_of_rich (eventually_countable_forall.2 (charts_term_test K b (sf.rapid K).1 ru (sf.rapid K).2 su)), inner_whole (sp.isLocal sf).bound, inner_whole (sp.isLocal sv).bound,
    inner_whole (bound sg), inner_whole (sp.linear sv sv (frank n) 0), inner_whole (sp.comm sf (sp.isLocal sv)), inner_whole (sp.isLocal sf).linear,
    eventually_inner_of_rich (K.net.isTest bounded b sp.2.convexOn (sf.rapid K)), eventually_inner_of_rich (eventually_div (on_div ins.1))]
    with I cross ef eg eu square ⟨_, bf⟩ ⟨_, bv⟩ ⟨_, bg⟩ lin comm lin' ⟨_, sum⟩ dz pads r χ t M m
  obtain ⟨F, cones, cross⟩ := cross pads m
  have down {u v : P → ℝ} : Below u v → Below (on (sharp pr) u) (on _ v) := .imp fun _ h => ⟨h.1, (h.2 ·)⟩
  have same : ∀ f, K.net.term I.T f (on _ A ⊓ on _ z) = _ := term_congr K.net (B := on _ (A ⊓ z)) (le_inf nA ins.2 ·) b.nonneg (down below) (down above) I.T
  have t' := I.isTest_iff.2 t
  replace cross := cross (fun _ _ _ => (I.liesOn _).of_isBelow (down above)) r _ (t'.mono fun _ _ => I.liesOn _)
  have tu := ((bv t).smul (frank n)).add ((bv t).smul 0)
  have e : K.net.test I.T ((frank n : ℝ) • v) (on _ Z) (χ ∘ I.ι) = ((frank n : ℝ) • test pr I.S v Z χ + (0 : ℝ) • test pr I.S v Z χ) ∘ I.ι :=
    funext fun N => (eu t N).symm.trans (by simpa using lin t _ (I.inside.mem N))
  have tu' := e ▸ I.isTest_iff.2 tu
  have other (G) := (thick_liesOn _).hasSum_act (fun N m => ((sum _ _ tu').1 N m).hasSum) (I.T.todd G) (I.liesOn (F.cone G))
  have key : frank n * F.signed (on _ z) (K.net.test I.T (weight N φ ρ) (on _ Z) (K.net.test I.T f (on _ Z) (χ ∘ I.ι))) =
      F.signed (on _ z) (K.net.test I.T f (on _ Z) (K.net.test I.T ((frank n : ℝ) • v) (on _ Z) (χ ∘ I.ι))) := by
    refine HasSum.unique (f := fun l => F.signed (on _ z) (K.net.term I.T f (on _ Z) (K.net.test I.T ((frank n : ℝ) • v) (on _ Z) (χ ∘ I.ι)) l)) ?_ ((other _).sub (other _))
    have all (f) : K.net.test I.T f (on _ A ⊓ on _ z) = K.net.test I.T f (on _ Z) := by unfold Atlas.Net.test; rw [same]
    rw [all, all, same] at cross
    exact (cross.mul_left _).congr_fun fun l => (congrArg _ (funext fun N => square l t' tu' N (I.liesOn N))).trans (map_smul _ (frank n : ℝ) _)
  have res {a t} (h : I.S.IsTest (I.S.LiesOn Z) a t) : F.signed (on _ z) (t ∘ I.ι) = I.S.res z t M := by
    rw [Formal.In.signed_nonneg (fun _ _ _ => I.liesOn _) (thick_liesOn _) (I.isTest_iff.2 h).1 O.nonneg,
      pads.res_eq ⟨dz, O.nonneg⟩ (.of_le O.nonneg le_rfl) cones h.1, ins.pad_on (.of_le ins.2 le_rfl)]
  rw [← res (bg t), ← res (bv (bf t))]
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (Grand.fieldRank_pos n).ne') (.trans ?_ (key.trans (.trans (congrArg _ (funext fun N => ?_)) (map_smul _ (frank n : ℝ) _))))
  · rw [← funext (ef t)]; exact congrArg (_ * F.signed _ ·) (funext (eg (bf t)))
  · rw [e, ← ef tu, lin' (bv t) (bv t) _ _ _ (I.inside.mem N), comm t _ (I.inside.mem N), zero_mul, add_zero]; rfl

end FormsAsCovers.Summit.Near
