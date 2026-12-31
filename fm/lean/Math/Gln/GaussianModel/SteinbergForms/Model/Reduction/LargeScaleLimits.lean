import Gln.GaussianModel.SteinbergForms.Theta.Torus.Morphisms
import Gln.GaussianModel.SteinbergForms.Theta.OrdinaryConfigurations.AdicEmbedding
import Gln.GaussianModel.SteinbergForms.Theta.Limit
import Gln.GaussianModel.SteinbergRankThree.Labels.RescaledLimit.DeepFields
import Gln.GaussianModel.SteinbergRankThree.Line.Dilation.Embeddings
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.CoordinateRanks

noncomputable section
namespace SteinbergForms.Reduction
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Abelian Theta
open Fintype (card)
open scoped ComplexOrder

section
open Maass.Legs.Exact
variable {τ : Scale} (κ : τ → Type) [∀ i, Fintype (κ i)] (S : Finset Site)

def packing (α β : Type) [Fintype α] [Fintype β] : α × Fin (card β / card α) ↪ β :=
  (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_div_le ..)).some

def packed : Chart κ := ((Chart.full τ S).comap fun i => packing (κ i) _).fst

variable {κ S} in
theorem isFull_packed [∀ i, DecidableEq (κ i)] {L : Lin} [World L] (W : AllFields τ L) (h : ∀ᶠ i in τ.𝒰, Nonempty (κ i) ∧ τ.N i * card (κ i) ≤ τ.base i ^ S.card) :
    IsFull W (packed κ S) := by
  set 𝓜 := W.rat.toMatrices
  change op 𝓜 _ _ = 1
  suffices e : top 𝓜 (packed κ S) = ⊤ from Lin.Map.ext fun x => by
    obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 (((top_eq 𝓜 _).symm.trans e).ge (x := x) trivial)
    simp [op_op]
  let d i := card (S → Fin (τ.base i))
  let e i := packing (κ i) (S → Fin (τ.base i))
  have full : top 𝓜 (.full τ S) = ⊤ := by rw [top_eq, Maass.Legs.Exact.op, Chart.kernel_full_one, 𝓜.act_unit]; simp
  refine eq_of_le_of_rk_le le_top ?_
  have part : ((Chart.full τ S).comap e).kernel (fun _ => 1) = (Chart.full τ S).kernel fun i => Maass.Legs.Exact.coords ℚ (Finset.univ.map (e i)) :=
    Chart.kernel_eq (fun i => e i) (fun _ _ _ _ _ => .rfl) (by simp [Maass.Legs.Exact.coords, Matrix.diagonal_apply, Matrix.one_apply])
      (by simp +contextual [Maass.Legs.Exact.coords, Matrix.diagonal_apply])
  rw [top_eq, Maass.Legs.Exact.op, packed, Chart.kernel_fst_one, part, show rk (⊤ : L.Sub Unit) = 1 - 0 by simp]
  refine le_of_tendsto_of_tendsto (τ.tendsto_cast.inv_tendsto_atTop.const_sub 1) (tendsto_coords 𝓜 _ _) ?_
  filter_upwards [h] with i ⟨n, h⟩
  have big : (τ.N i * card (κ i) : ℝ) ≤ d i := mod_cast h.trans (by simp [d])
  have div : (d i : ℝ) < card (κ i) * ((d i / card (κ i) : ℕ) + 1) := mod_cast Nat.lt_mul_div_succ _ Fintype.card_pos
  have p := τ.N_pos i
  rw [full, rk_top, Nat.card_unique, Nat.cast_one, one_mul, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    le_div_iff₀ (big.trans_lt' (by positivity))]
  rw [← le_inv_mul_iff₀ (by positivity)] at big
  change (1 - (τ.N i : ℝ)⁻¹) * _ ≤ _; linarith

end

variable {O : SteinbergRankThree.Origin} (T : O.Stretch)

theorem exists_limits {f : T.τ → ℝ} {v} (h : Tendsto f T.τ.𝒰 (𝓝 v)) : ∃ u : ℕ → ℝ, Tendsto u T.𝒯 (𝓝 v) ∧ ∀ᶠ n in T.𝒯, Tendsto (fun i => f (n, i)) O.τ.𝒰 (𝓝 (u n)) := by
  have key {ε} (e : 0 < ε) : ∀ᶠ n in T.𝒯, ∃ u ∈ Metric.closedBall v ε, Tendsto (fun i => f (n, i)) O.τ.𝒰 (𝓝 u) :=
    (Scale.eventually_stretch.1 (h.eventually (Metric.closedBall_mem_nhds v e))).mono fun n k =>
      (isCompact_closedBall v ε).ultrafilter_le_nhds' (O.τ.𝒰.map fun i => f (n, i)) k
  exact ⟨fun n => limUnder (O.τ.𝒰 : Filter O.τ) fun i => f (n, i), Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e =>
    (key e).mono fun n ⟨u, m, t⟩ => by rwa [t.limUnder_eq], (key one_pos).mono fun n k => tendsto_nhds_limUnder (k.imp fun _ => And.right)⟩

def toUPow : SitedFieldEmbedding T.L (FieldUltrapower T.𝒯 O.L) := (SteinbergRankThree.Limit.exists_toUPow T.Λ).choose

theorem toUPow_eq {ι : Type} [Finite ι] {Y} {X : T.L.Sub ι} (h : T.Λ.To Y X) : toUPow T X = ulim T.𝒯 Y := (SteinbergRankThree.Limit.exists_toUPow T.Λ).choose_spec h

def HasLimitCounts {A : Type} (x : ℕ → Family O.L A) (X : Family T.L A) : Prop :=
  ∃ (X₀ : Family T.L A) (X' : _), Family.IsLimit T.𝒯 x X' ∧ (∀ w > 0, (X w).Equiv (X₀ w)) ∧ ∀ w > 0, (X₀.map (toUPow T) w).Equiv (X' w)

namespace HasLimitCounts
variable {T} {A A' J : Type} {x : ℕ → Family O.L A} {X : Family T.L A}

theorem comap (h : HasLimitCounts T x X) (e : A' → A) : HasLimitCounts T (fun n => (x n).comap e) (X.comap e) :=
  let ⟨X₀, X', l, s, k⟩ := h
  ⟨X₀.comap e, X'.comap e, fun w p => (l w p).comap _, fun w p => (s w p).comap _, fun w p => (k w p).comap _⟩

theorem to_value (h : HasLimitCounts T x X) {p : Theta.Pattern O.L A} {d c} (r : ∀ n, p.Regular (x n) d c) {Y} (t : T.Λ.To (fun n => p.value (x n)) Y) :
    Y = (p.map (SteinbergRankThree.Line.Stretch.const T.Λ)).value X := by
  obtain ⟨X₀, X', l, s, k⟩ := h
  have := isRich_of_hasSwaps T.swaps
  have e : (toUPow T).comp (SteinbergRankThree.Line.Stretch.const T.Λ) = .ulim T.𝒯 fun _ => .id _ := SitedFieldEmbedding.ext fun _ _ X => toUPow_eq T (SteinbergRankThree.Line.Stretch.to_const T.Λ X)
  refine (toUPow T).eq_iff.1 ((toUPow_eq T t).trans (Eq.symm ?_))
  rw [Theta.Pattern.value_congr _ s, Theta.Pattern.map_value, Theta.Pattern.map_map, e, Theta.Pattern.value_congr _ k]
  exact l.value (.of_forall r)

theorem tendsto_count {x : ℕ → J → Family O.L A} {X : J → Family T.L A} (h : ∀ l, HasLimitCounts T (x · l) (X l)) {k : Lin} (U : Test k J A)
    {Y : ℕ → Fin U.m → O.L.Sub Unit} [∀ a, HasLim (Y · a)] {Y'} (t : ∀ a, T.Λ.To (Y · a) (Y' a)) :
    Tendsto (fun n => (U.config (x n)).count (Y n)) T.𝒯 (𝓝 ((U.config X).count Y')) := by
  choose X₀ X' l s e using h
  have := isRich_of_hasSwaps T.swaps
  rw [Test.config, Config.Equiv.tensor fun b => s (U.label b) _ (U.degree_pos b)]
  have := ((Config.IsLimit.tensor (c := fun n b => x n (U.label b) (U.degree b)) fun b => l (U.label b) _ (U.degree_pos b)).comap
    fun a => (U.factor a, U.site a, U.order a)).tendsto_count Y
  rw [← Config.Equiv.tensor fun b => e (U.label b) _ (U.degree_pos b)] at this
  simpa only [Family.map, Config.tensor_map, ← Config.map_comap, ← toUPow_eq T (t _), Config.count_map, Test.config] using this

end HasLimitCounts

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Nonempty ι] {A : Torus V ι} [A.Algebraic] (y : Polarised A) (γ : Qbar →+* Qbar)

theorem to_admissibleCommonKer {κ : T.τ → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {R : Chart κ} (f : IsFull T.W R) (g : ∀ᶠ n in T.𝒯, IsFull O.W (R.term n)) {U} (l : Low U) :
    T.Λ.To (fun n => admissibleCommonKer O.W γ (R.term n) fun i => U (n, i)) (admissibleCommonKer T.W γ R U) := by
  obtain ⟨_, ⟨F, _, _, j, m, k, u⟩, v⟩ := l
  replace v : ∀ᶠ i in T.τ.𝒰, U i = LinearMap.ker ((m i).map j).mulVecLin := (u.and v).mono fun _ h => h.1 ▸ h.2
  have t : T.Λ.To (fun n => ((O.W.wide (γ.comp j)).act ((R.term n).kernel fun i => m (n, i))).ker) ((T.W.wide (γ.comp j)).act (R.kernel m)).ker :=
    ((T.Λ.to_bot.comap _).inf (Wide.to_stretch T.Λ T.e _ _ R k)).map _
  rw [f.admissibleCommonKer_eq j k v]
  refine t.congr ?_
  filter_upwards [g, k.term, Scale.eventually_stretch.1 v] with n g k v
  rw [g.admissibleCommonKer_eq j k v]

theorem stretched_family : HasLimitCounts T (fun n => (y.scale (Real.log (T.e n))).family O.W γ) (y.family T.W γ) := by
  let z n := y.scale (Real.log (T.e n))
  suffices ∀ w > 0, ∃ c, (y.family T.W γ w).Equiv c ∧ (c.map (toUPow T)).Equiv (.ulim T.𝒯 fun n => (z n).family O.W γ w) by
    have _i : Nonempty _ := ⟨y.family T.W γ 0⟩
    choose! X a b using this
    exact ⟨X, _, Family.isLimit_ultralimit _, a, b⟩
  intro w h
  have pos n : (0 : ℝ) < T.e n := mod_cast (T.e n).2
  choose H cls using fun n => exists_classes A y.Λ O.τ (Submodule.smul_mem _ w (z n).real)
  have lim n : Tendsto (fun i => (T.τ.N (n, i) : ℝ)⁻¹ • H n i) O.τ.𝒰 (𝓝 (w • y.pol)) := by
    convert (cls n).2.const_smul (T.e n : ℝ)⁻¹ using 2 <;> simp only [z, Polarised.scale_pol, Real.exp_log (pos n), smul_smul, Nat.cast_mul, mul_inv]
    congr 1; field
  obtain ⟨b, e⟩ := Classes.exists_basis (τ := T.τ) (y := y) (H := fun i => H i.1 i.2)
    ⟨Scale.eventually_stretch.2 (.of_forall fun n => (cls n).1), fun _ m => (Scale.eventually_stretch (e := T.e)).2 (.of_forall fun n => lim n m)⟩ h
  obtain ⟨S, fits⟩ : ∃ S : Finset Site, ∀ᶠ i in T.τ.𝒰, Nonempty (Fin (b.dim i)) ∧ T.τ.N i * card (Fin (b.dim i)) ≤ T.τ.base i ^ S.card := by
    obtain ⟨⟨j, k⟩, j', base⟩ := And.intro (Scale.Poly.N.mul (b.sized h).poly) T.τ.le_base
    obtain ⟨S, e⟩ := Infinite.exists_subset_card_eq Site (j' * j)
    refine ⟨S, (b.sized h).nonempty.and ((k.and base).mono fun i k => k.1.trans ?_)⟩
    rw [e, pow_mul]; exact Nat.pow_le_pow_left k.2 _
  have f := isFull_packed T.W fits
  have g : ∀ᶠ n in T.𝒯, IsFull O.W ((packed (fun i => Fin (b.dim i)) S).term n) := (Scale.eventually_stretch.1 fits).mono fun n k =>
    isFull_packed (κ := fun i => Fin (b.dim (n, i))) (S := S) O.W (k.mono fun _ => .imp_right (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (T.e n).2)).trans)
  generalize packed (fun i => Fin (b.dim i)) S = R at f g
  let c n := Config.ofSubspaces O.W γ (R.term n) ((z n).vanishingCombinations fun i => b.sec (n, i))
  have limit : Config.IsLimit T.𝒯 c ((Config.ofSubspaces T.W γ R b.ker).map (toUPow T)) := by
    refine ⟨fun _ => 1, fun n => by simp [c], fun a => (toUPow_eq T (to_admissibleCommonKer T γ f g (b.low a))).trans (ultralimit_congr₄ (.of_forall fun n => ?_))⟩
    rw [Config.move_one]
    refine congrArg (admissibleCommonKer _ _ _) (funext fun i => ?_)
    simp only [z, Polarised.vanishingCombinations, Polarised.Basis.ker, Polarised.ideal_scale, Real.exp_log (pos n), Nat.cast_mul, mul_left_comm]
  obtain ⟨u, t, each⟩ := exists_limits T b.tendsto_dim
  rw [← Torus.vol_smul] at t
  have v := (b.sized h).1
  have near {α : Type} [Finite α] (p : α → V × ℝ) {δ} (d : 0 < δ) : ∀ᶠ n in T.𝒯, ∀ Y, |((c n).comap p).count Y - (((z n).family O.W γ w).comap p).count Y| ≤ δ := by
    obtain ⟨s, C, fin, amp, mono⟩ := b.monomials
    filter_upwards [g, each, Scale.eventually_stretch.1 mono, Scale.eventually_stretch.1 b.indep, t.eventually_const_lt v,
      ((t.div_const (A.vol y.Λ (w • y.pol))).const_sub 1).eventually_le_const (u := δ) (by simpa [v.ne'])] with n g each mono indep u0 small Y
    have m : Monomials A y.Λ (H n) fun i => b.sec (n, i) := ⟨s, C * T.e n, fin, amp, by simpa only [e, Nat.cast_mul, mul_assoc] using mono⟩
    have p0 := pow_pos (pos n) (card ι)
    have k := Polarised.count_monomials (y := z n) γ g m (m.mem.mono fun _ k u => (k u).1) (cls n)
      ⟨mul_pos p0 u0, (each.const_mul _).congr fun i => by simp only [Nat.cast_mul, mul_pow, Fintype.card_fin]; field_simp⟩ h indep (by simpa using .zero) p Y
    rw [show A.vol (z n).Λ (w • (z n).pol) = T.e n ^ card ι * A.vol y.Λ (w • y.pol) by
      rw [← Torus.vol_smul, Polarised.scale_pol, Real.exp_log (pos n), smul_comm]; rfl, mul_div_mul_left _ _ p0.ne'] at k
    have a := ((c n).comap p).count_nonneg Y
    have b := ((c n).comap p).count_le_one Y
    have := k.1.trans k.2
    exact abs_le.2 ⟨by nlinarith [k.2], by nlinarith [k.1]⟩
  refine ⟨_, (b.equiv γ h f).symm, fun α _ p Y => ?_⟩
  have l := (Config.isLimit_ultralimit (𝒰 := T.𝒯) fun n => (z n).family O.W γ w).comap p
  refine (le_antisymm (((limit.comap p).below (ε := 0) l (fun δ d => (near p d).mono fun n k Y => ?_) Y).trans (add_zero _).le)
    ((l.below (ε := 0) (limit.comap p) (fun δ d => (near p d).mono fun n k Y => ?_) Y).trans (add_zero _).le))
  all_goals linarith [abs_le.1 (k Y)]

end SteinbergForms.Reduction
