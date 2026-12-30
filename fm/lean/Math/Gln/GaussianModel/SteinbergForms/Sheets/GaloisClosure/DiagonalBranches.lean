import Gln.GaussianModel.SteinbergForms.Sheets.GaloisClosure.Defs
import Gln.GaussianModel.SteinbergForms.Sheets.GaloisClosure.IdempotentUltrafilter
import Gln.GaussianModel.SteinbergForms.Sheets.GaloisClosure.ConjugateTests
import Gln.GaussianModel.SteinbergForms.Sheets.Splitting.Galois

noncomputable section

namespace SteinbergForms.Sheets.Closure
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology
variable {K : Lin} [Tensor K] [ValuedField K] {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {Ω : I → Lin} [∀ i, Tensor (Ω i)] [∀ i, ValuedField (Ω i)]

theorem eq_of_distMod {X Y : K.Sub ι} (h : ∀ θ > 0, distMod θ X Y = 0) : X = Y :=
  dist_le_zero.1 (le_of_tendsto (tendsto_distMod_atTop X Y) ((eventually_gt_atTop 0).mono fun θ p => (h θ p).le))

theorem isScalingEmbedding₂ (V : WeakValuedExtension K) : IsScalingEmbedding V.emb 1 := ⟨one_pos, fun f X p => by rw [V.test_eq f X p, mul_one]⟩

theorem exists_const (W : ValuedProd 𝒰 Ω fun _ => 1) {j : ∀ i, SitedFieldEmbedding K (Ω i)} (h : ∀ i, IsScalingEmbedding (j i) 1) :
    ∃ d : SitedFieldEmbedding K W.K, ∀ {ι : Type} [Finite ι] (Y : K.Sub ι), d Y = W.lim fun i => j i Y := by
  let x := W.point.comp (SitedFieldEmbedding.ulim 𝒰 j).toPoint
  refine ⟨((x.toPPoint ⊤).toPartialFieldEmb fun ι _ X Y _ _ => ?_).total, fun _ => rfl⟩
  suffices exc X Y ≤ exc (x X) (x Y) by simpa [exc, x.rk_eq] using this
  refine le_of_tendsto (tendsto_excMod_atTop X Y) ((eventually_gt_atTop 0).mono fun θ p => le_trans ?_ (reducedExcess_le_excess _ _ p))
  exact ge_of_tendsto' (W.tendsto_excMod_lim (.of_forall fun _ => one_pos) (j · X) (j · Y) p) fun i => by rw [mul_one, (h i).excMod_eq _ _ p, mul_one]

theorem tendsto_of_red {R : I → ℝ} (W : ValuedProd 𝒰 Ω R) (big : Tendsto R 𝒰 atTop) {θ} (p : 0 < θ) {X Y : ∀ i, (Ω i).Sub ι} [HasLim X] [HasLim Y]
    (h : red (W.lim X) = red (W.lim Y)) : Tendsto (fun i => distMod θ (X i) (Y i)) 𝒰 (𝓝 0) :=
  tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (distMod_nonneg _ _), fun ε q => by
    obtain ⟨t, lt, (t0 : 0 < t)⟩ := (((tendsto_distMod_zero _ _).eventually_lt_const ((dist_eq_zero.2 h).trans_lt q)).and eventually_mem_nhdsWithin).exists
    filter_upwards [(W.tendsto_distMod_lim (big.eventually_gt_atTop 0) X Y t0).eventually_lt_const lt, (big.const_mul_atTop t0).eventually_ge_atTop θ] with i lt le
    exact (distMod_mono _ _ le).trans_lt lt⟩

theorem exists_limit {E : Lin} [Tensor E] [Unbounded (𝒰 : Filter I)] (x : ∀ i, SitedFieldEmbedding E (Ω i)) {j : ∀ i, SitedFieldEmbedding K (Ω i)} (h : ∀ i, IsScalingEmbedding (j i) 1) :
    ∃ (W : Lin) (_ : Tensor W) (_ : ValuedField W) (y : Point E W) (d : SitedFieldEmbedding K W), ∀ {ι : Type} [Finite ι] (X : E.Sub ι) (Y) {θ}, 0 < θ →
      Tendsto (fun i => distMod θ (x i X) (j i Y)) 𝒰 (𝓝 (distMod θ (y X) (d Y))) := by
  obtain ⟨W, -⟩ := exists_valuedProd 𝒰 Ω (.of_forall fun _ => one_pos)
  obtain ⟨d, e⟩ := exists_const W h
  exact ⟨_, _, inferInstance, W.point.comp (SitedFieldEmbedding.ulim 𝒰 x).toPoint, d, fun X Y _ p =>
    e Y ▸ (W.tendsto_distMod_lim (.of_forall fun _ => one_pos) (x · X) (j · Y) p).congr (by simp)⟩

end SteinbergForms.Sheets.Closure

namespace SteinbergForms.Sheets.Sheet.Below
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree Closure
open SteinbergRankThree.Constants (Enlargement)
open SteinbergForms.Theta (Family HaveSameType Config)

variable [SteinbergRankThree.Datum] {L k E K : Lin} [World L] [GaussianFoundations.Integers.Large L] [Tensor k] [Complete k] [IsRich k] [Tensor E] [Complete E] {Θ : GaussianFoundations.Integers.Theta L}
  {Z Z' : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {M : GaussianFoundations.Integers.Cover Θ Z'} {σ : Scale} [Tensor K] [ValuedField K] [AdicField σ K] {𝒦 𝒥 : Ultrafilter ℕ}
  {P : Power K 𝒦} {e : Maass.PPoint N.field K} {φ : Z} {s : Sheet N e φ 𝒦} {Λ A I : Type} {𝓔 : Enlargement M k E} (B : s.Below 𝓔) {g : Z'}

theorem nonempty_branch (F : Fibre P) : Nonempty (B.Branch F) := by
  obtain ⟨V, y, h⟩ := GaloisValuations.extend (s.leg F) (M.galExt.isGaloisExt.of_le (GaussianFoundations.Integers.rich Θ.constants_le) N.le B.restricts.le)
    (GaussianFoundations.Integers.rich N.act.constants_le)
  obtain ⟨x, c, o⟩ := s.exists_emb_larger (B.pos ▸ Real.log_pos Bop.one_lt) B.restricts B.point B.first F (τ := V.emb) (y := y) fun _ _ _ => h
  exact ⟨⟨V.Ω, V.emb, V.test_eq⟩, x, fun Y => congr($c Y), fun m => (o _ _ (B.restricts.le m)).trans (h m)⟩

variable {B} in
@[simps] def Branch.twist {F : Fibre P} (b : B.Branch F) (one : B.f g = 1) : B.Branch F :=
  ⟨b.V, b.emb.comp (𝓔.act g), fun Y => by rw [SitedFieldEmbedding.comp_apply, 𝓔.act_const, b.const], fun m => by
    rw [SitedFieldEmbedding.comp_apply, 𝓔.act_original _ (B.restricts.le m), ← B.restricts.act_eq _ m, one, N.act.one_apply m, b.old m]⟩

omit [SteinbergRankThree.Datum] in
theorem config_map {k K Ω : Lin} [Tensor k] [Tensor K] [Tensor Ω] (T : SteinbergForms.Theta.Test k Λ A) (x : Λ → Family K A) (j : SitedFieldEmbedding K Ω) :
    (T.config fun l => (x l).map j) = (T.config x).map j := congrArg (Config.comap · _) (Config.tensor_map _ j)

variable (𝓔) in
omit [SteinbergRankThree.Datum] in
theorem top_le_from_base_const_range : ⊤ ≤ old 𝓔.const.range := 𝓔.generate.ge.trans (sup_le le_baseConstantPart ((PartialFieldEmb.range_le _).2 fun _ _ X m =>
  (GaussianFoundations.Integers.rich le_rfl).compatible_with_map 𝓔.old M.act.constants_le (fun _ _ _ n => 𝓔.eq_const_base n ▸ 𝓔.const.range_self _) m (exchangeable_of_constants_le le_rfl X)))

variable {B} in
theorem Branch.exists_sameTests {F : Fibre P} (b : B.Branch F) {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {i : SitedFieldEmbedding b.V.Ω Ω} {j : SitedFieldEmbedding E Ω'} {x : Λ → Family Ω A} {x'}
    (h : ∀ T : SteinbergForms.Theta.Test E Λ A, (∀ a, (𝓔.const.range ⊔ (𝓔.old.restrict B.restricts.le).range) (T.mark a)) → T.count (i.comp b.emb) x = T.count j x') :
    ∃ (g : Z') (one : B.f g = 1), HaveSameType (i.comp (b.twist one).emb) j x x' := by
  obtain ⟨τ, fix, same⟩ := Closure.exists_sameTests (y := 𝓔.old) (k := 𝓔.const.range ⊔ (𝓔.old.restrict B.restricts.le).range)
    (fun _ _ X m => SubField.sup_right ⟨X, N.le m, rfl⟩) (𝓔.const.rich_range.hasPackingsAndSwaps_of_le_of_le le_sup_left (le_top.trans (top_le_from_base_const_range 𝓔)))
    (top_unique (𝓔.generate.ge.trans (sup_le_sup_right le_sup_left _))) h
  have low {ι : Type} [Finite ι] {X : L.Sub ι} (m : N.field X) : τ (𝓔.old X) = 𝓔.old X := fix (SubField.sup_right ⟨X, m, rfl⟩)
  obtain ⟨g, z, eq⟩ := Split.exists_conj 𝓔.old.toPPoint (τ.compPartialFieldEmb 𝓔.old).toPPoint fun m => low (N.le m)
  obtain rfl : τ = 𝓔.act g := SitedFieldEmbedding.ext fun _ _ => point_eq 𝓔 (x := τ.toPoint)
    (fun Y => (fix (SubField.sup_left (𝓔.const.range_self Y))).trans (𝓔.act_const ..).symm) fun m => (eq m).trans (𝓔.act_original _ m).symm
  exact ⟨g, N.faithful _ ((B.restricts.pos_eq _).trans z) fun _ _ X m => by
    have k := B.restricts.le m
    rw [B.restricts.act_eq _ m, ← dist_eq_zero, ← 𝓔.old.dist_eq (M.act.mem _ k) k, ← 𝓔.act_original _ k, low m, dist_self], same⟩

variable {ρ : Λ → Λ} {c : Λ → Family K A} {x : ∀ ⦃P : Power K 𝒦⦄, Fibre P → Λ → Family P.V.K A} {v : SitedFieldEmbedding E (FieldUltrapower 𝒥 K)}

variable {B} (ρ c x v) in
def Branch.Agrees {F : Fibre P} (b : B.Branch F) : Prop := HaveSameType b.emb v (fun l => (x F l).map b.V.emb) fun l => .ulim 𝒥 fun n => c (ρ^[n] l)

omit [SteinbergRankThree.Datum] in
theorem tendsto_count {K : Lin} [Tensor K] (T : SteinbergForms.Theta.Test E Λ A) (c : ℕ → Λ → Family K A) (Y : ℕ → Fin T.m → K.Sub Unit) :
    Tendsto (fun n => (T.config (c n)).count (Y n)) 𝒥 (𝓝 ((T.config fun l => .ulim 𝒥 (c · l)).count fun a => ulim 𝒥 (Y · a))) :=
  ((Config.IsLimit.tensor (c := fun n b => c n (T.label b) (T.degree b)) fun _ => Config.isLimit_ultralimit _).comap _).tendsto_count Y

theorem near_of_follows (h : s.Follows ρ c x) (T : SteinbergForms.Theta.Test E Λ A) {ε : ℝ} (p : 0 < ε) : ∀ᶠ n in atTop, ∀ Y, ∃ θ > 0, ∀ᶠ M in atTop,
    ∀ (P : Power K 𝒦) (F : Fibre P), F.OnCircle M → ∀ (V : WeakValuedExtension P.V.K) (j : SitedFieldEmbedding E V.Ω), (T.relabel ρ^[n]).count j (fun l => (x F l).map V.emb) ≤
      (T.config (c ∘ ρ^[n])).count Y + ∑ a, distMod θ (j (T.mark a)) (V.emb (P.diag (Y a))) + ε :=
  (h.near { T with mark _ := ⊥ } _ p).mono fun n l Y => (l Y).imp fun θ l => ⟨l.1, l.2.mono fun M l P F on V j => by
    rw [SteinbergForms.Theta.Test.count, config_map]; exact l P F on V _⟩

variable {B} (h : s.Follows ρ c x) (far : IsFarLeg 𝓔 B.j B.ξ 𝒥 (Real.log ℓ) v)
include h far

theorem Branch.exists_agrees {F : Fibre P} (b : B.Branch F) : ∃ (g : Z') (one : B.f g = 1), (b.twist one).Agrees ρ c x v := by
  have : Unbounded (𝒥 : Filter ℕ) := .of_le_atTop far.free
  obtain ⟨z, lift⟩ := B.restricts.surjective φ
  exact b.exists_sameTests (i := .id _) (j := v) (x := fun l => (x F l).map b.V.emb) (x' := fun l => .ulim 𝒥 fun n => c (ρ^[n] l)) fun T mem => by
      refine mem_of_mixed (s := {Y | ((T.config _).count fun a => b.emb (Y a)) = (T.config _).count fun a => v (Y a)}) (isClosed_eq (by fun_prop) (by fun_prop)) mem
        fun κ _ m Y X mem => ?_
      have one := (h.tendsto F { T with mark _ := ⊥ } m (B.j <| Y ·) mem).mono_left far.free
      refine .trans ?_ ((tendsto_nhds_unique one (tendsto_count T (c ∘ ρ^[·]) _)).trans (congrArg _ (funext fun a => ?_)))
      · rw [config_map, ← Config.count_map _ b.V.emb]
        exact congrArg _ (funext fun a => by simp [b.const, b.old (mem a)])
      simp only [Hom.map_map, Hom.map_inf, far.const, PartialFieldEmb.restrict_apply, far.old (z := z) (by rw [← B.restricts.pos_eq, lift, B.pos]) (B.restricts.le (mem a)),
        ← B.restricts.act_eq _ (mem a), _root_.map_pow, lift, B.first (N.act.mem _ (mem a)), ultralimit_map₂, ultralimit_inf]

omit h in
theorem tendsto_shift {z : Z'} (pos : Z'.pos z = Real.log ℓ) (T : SteinbergForms.Theta.Test E Λ A) :
    Tendsto (fun n => (T.relabel ρ^[n]).count (v.comp (𝓔.act (z ^ n))) fun l => .ulim 𝒥 fun m => c (ρ^[m] l)) 𝒥
      (𝓝 (T.count v fun l => .ulim 𝒥 fun m => c (ρ^[m] l))) := by
  choose Y _ y using fun a => exists_ultralimit_eq (v (T.mark a))
  have := far.toIdem.tendsto (tendsto_count T (c ∘ ρ^[·]) fun n a => Y a n) fun n => tendsto_count T (fun m => c ∘ ρ^[n + m]) fun m a => Y a (n + m)
  simp only [y] at this
  refine this.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa using tendsto_finsetSum .univ fun a _ => far.tendsto_shift pos (y a).symm))
  simp only [show ∀ m, ρ^[n + m] = ρ^[m] ∘ ρ^[n] from fun m => add_comm m n ▸ Function.iterate_add ..]
  exact (dist_comm ..).trans_le ((T.config fun l => .ulim 𝒥 fun m => c (ρ^[m] (ρ^[n] l))).dist_count_le ..)

variable {𝒰 : Ultrafilter I} {Q : I → Power K 𝒦} {F : ∀ i, Fibre (Q i)} {R : I → ℝ} (big : Tendsto R 𝒰 atTop) (circle : ∀ᶠ i in 𝒰, (F i).OnCircle (R i))
include big circle

theorem count_le_twist {b : ∀ i, B.Branch (F i)} (same : ∀ i, (b i).Agrees ρ c x v)
    (lim : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, M.field X → ∀ θ > 0,
      Tendsto (fun i => distMod θ ((b i).emb (𝓔.old X)) ((b i).emb (𝓔.const (B.ξ (M.act g X))))) 𝒰 (𝓝 0)) (T : SteinbergForms.Theta.Test E Λ A) :
    (T.count v fun l => .ulim 𝒥 fun n => c (ρ^[n] l)) ≤ T.count (v.comp (𝓔.act g)) fun l => .ulim 𝒥 fun n => c (ρ^[n] l) := by
  have : Unbounded (𝒰 : Filter I) := .of_tendsto big
  obtain ⟨_, _, _, y, d, near⟩ := exists_limit (𝒰 := 𝒰) (fun i => (b i).emb) (j := fun i => (b i).V.emb.comp (Q i).diag) fun i => ⟨one_pos, fun f X p =>
    ((b i).V.test_eq f _ p).trans (((Q i).V.isScalingEmbedding₂ one_pos).test_eq f X p)⟩
  simp only [SitedFieldEmbedding.comp_apply] at near
  obtain ⟨z, pos, comm⟩ : ∃ z, Z'.pos z = Real.log ℓ ∧ Commute z g := ⟨_, Z'.pos_real _, Z'.real_comm ..⟩
  choose Y _ e using fun a => exists_ultralimit_eq (v (𝓔.act g (T.mark a)))
  have small (a) := far.tendsto_point (y := y) (d := d) pos comm
    (fun Y => eq_of_distMod fun θ p => tendsto_nhds_unique (near _ _ p) (by simp only [Branch.const, distMod_self, tendsto_const_nhds]))
    (fun m => eq_of_distMod fun θ p => tendsto_nhds_unique (near _ _ p) (by simpa only [Branch.const] using lim m θ p)) (e a).symm
  have count := tendsto_count (𝒥 := 𝒥) T (c ∘ ρ^[·]) fun n a => Y a n
  simp only [e] at count
  refine le_of_forall_pos_le_add fun ε p => ?_
  replace count := (count.add (tendsto_finsetSum .univ fun a _ => small a)).add_const ε
  rw [Finset.sum_const_zero, add_zero] at count
  refine le_of_tendsto_of_tendsto (tendsto_shift far pos T) count ?_
  filter_upwards [far.free (near_of_follows h T (half_pos p))] with n l
  obtain ⟨θ, q, l⟩ := l (Y · n)
  have lt := (tendsto_finsetSum .univ fun a _ => near (𝓔.act (z ^ n) (T.mark a)) (Y a n) q).eventually_le_const
    (lt_add_of_le_of_pos (Finset.sum_le_sum fun a _ => distMod_le_dist _ _ q) (half_pos p))
  obtain ⟨i, l, on, lt⟩ := ((big.eventually l).and (circle.and lt)).exists
  replace l := l _ _ on (b i).V ((b i).emb.comp (𝓔.act (z ^ n)))
  rw [HaveSameType.restrict (same i)] at l
  simp only [SitedFieldEmbedding.comp_apply] at l
  linarith only [l, lt]

theorem agrees_twist {b : ∀ i, B.Branch (F i)} (same : ∀ i, (b i).Agrees ρ c x v) (one : B.f g = 1)
    (lim : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, M.field X → ∀ θ > 0,
      Tendsto (fun i => distMod θ ((b i).emb (𝓔.act g (𝓔.old X))) ((b i).emb (𝓔.act g (𝓔.const (B.ξ X))))) 𝒰 (𝓝 0)) (i) : ((b i).twist one).Agrees ρ c x v := by
  have le := count_le_twist (g := g⁻¹) h far big circle same fun m θ p => by
    simpa only [𝓔.act_const, 𝓔.act_original _ (M.act.mem _ m), M.act.apply_apply _ _ m, inv_mul_cancel, M.act.one_apply m] using lim (M.act.mem g⁻¹ m) θ p
  refine (HaveSameType.restrict (same i) (𝓔.act g)).trans fun T => ?_
  generalize (fun l => Family.ulim 𝒥 fun n => c (ρ^[n] l)) = X at le ⊢
  refine (far.toIdem.apply_eq (f := fun u => T.count (v.comp (𝓔.act u)) X) (by simp [← B.restricts.pos_eq, one])
    ((T.config X).continuous_count.comp (continuous_pi fun _ => v.continuous.comp (𝓔.act.continuous _))) fun u => ?_).trans ?_
  · have := le (T.map (𝓔.act u))
    rw [T.map_count, T.map_count] at this
    exact this.trans_eq (congrArg (T.count · X) (SitedFieldEmbedding.ext fun _ _ _ => by simp only [SitedFieldEmbedding.comp_apply, 𝓔.act.mul_apply]))
  · exact congrArg (T.count · X) (SitedFieldEmbedding.ext fun _ _ _ => by simp only [SitedFieldEmbedding.comp_apply, 𝓔.act.one_apply])

theorem exists_approach : ∃ b : ∀ i, B.Branch (F i), (∀ i, (b i).Agrees ρ c x v) ∧
    ∃ (W : ValuedProd 𝒰 (fun i => (b i).V.Ω) R) (y : SitedFieldEmbedding E W.K), IsDiagonal 𝓔 B.ξ y ∧ ∀ {ι : Type} [Finite ι] (X : E.Sub ι), y X = W.lim fun i => (b i).emb X := by
  have : Unbounded (𝒰 : Filter I) := .of_tendsto big
  have (i : I) : ∃ b : B.Branch (F i), b.Agrees ρ c x v := let ⟨_, _, k⟩ := (B.nonempty_branch (F i)).some.exists_agrees h far; ⟨_, k⟩
  choose b same using this
  obtain ⟨W, -⟩ := exists_valuedProd 𝒰 (fun i => (b i).V.Ω) (big.eventually_gt_atTop 0)
  obtain ⟨g, y, one, diag, eq⟩ := s.exists_diagonal_larger big circle B.restricts 𝓔 B.first (fun i => Closure.isScalingEmbedding₂ (b i).V) (x := fun i => (b i).emb)
    (fun i => SitedFieldEmbedding.ext fun _ _ => (b i).const) (fun i _ _ _ => (b i).old) W
  refine ⟨fun i => (b i).twist one, agrees_twist h far big circle same one fun m θ p => ?_, W, y, diag, eq⟩
  have := diag.red_eq_red_const m
  rw [eq, eq] at this
  exact tendsto_of_red W big p this

end SteinbergForms.Sheets.Sheet.Below
