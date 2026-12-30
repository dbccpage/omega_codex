import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.LimitTerms
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.PairProduct

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset MeasureTheory

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {ι κ Λ : Type}
  (W : Windows v ι Λ)

structure Signed where
  window : Finset Λ
  scale : ℝ
  root : ι → ℤˣ → Root Ω G P
  sites : ι → Set Site
  one_le : 1 ≤ scale
  apart : (W.sheaves window scale).Apart sites
  lies (i e) : (root i e).Lies v (sites i)
  width_eq (i e) : (root i e).frame.width = scale

namespace Signed

variable {W} (c : Signed W) (β : Profile G) (a : Λ)

@[simps] def pick (σ : ι → ℤˣ) : Choice W := { c with root i := c.root i (σ i), lies _ := c.lies .., width_eq _ := c.width_eq .. }

abbrev frame (i : ι) : Frame Ω G P := (W.sheaves c.window c.scale).frame a i

def unit (i : ι) (e : ℤˣ) : ℝ := β.area * ((W.sheaves c.window c.scale).unit i * c.scale ^ 2 * (c.root i e).unit)

variable {β} in
theorem unit_pos (a : Λ) (z : β ≠ 0) (i e) : 0 < c.unit β i e := by
  have := Divisor.area_pos.2 z; have := (W.sheaves c.window c.scale).unit_eq a i ▸ (c.frame a i).unit_pos; have := c.one_le; have := (c.lies i e).unit_pos
  unfold unit; positivity

abbrev signedRootRelations (i : ι) (e : ℤˣ) : Ω.Sub Unit := (c.root i e).rootRelations (c.frame a i) (c.scale • β)

def pair (i j : ι) (X : Ω.Sub Unit) : ℝ := ∑ e : ℤˣ, ∑ f : ℤˣ, (e : ℝ) * f *
  (exc (X ⊓ ((c.root i e).source ⊓ (c.root j f).source)) (c.signedRootRelations β a i e ⊔ c.signedRootRelations β a j f) / (c.unit β i e * c.unit β j f))

variable {β a} (cell : IsCell S β) (m : a ∈ c.window)

include cell m

theorem fine (i e) : ((c.root i e).part (c.scale • β) (c.sites i)).Fine v (c.frame a i) :=
  (c.lies i e).fine (cell.fits (v.subset (c.lies i e).mem) (c.width_eq i e).ge) (Sheaves.mem ..) (cell.fits (v.subset (Sheaves.mem ..))
    ((le_mul_of_one_le_right (zero_le_one.trans c.one_le) (W.one_le a i)).trans (W.width_eq i c.one_le m).ge))
    ((c.apart.apart i).symm.mono_right (Sheaves.sites_le ..))

variable [Fintype ι]

theorem rank_le (σ) : (c.pick σ).rank β a ≤ ∏ i, exc ((c.frame a i).space ⊓ (c.root i (σ i)).source) (c.signedRootRelations β a i (σ i)) / c.unit β i (σ i) := by
  rw [prod_div_distrib, ← excess_finsetInf (Y := fun i => c.signedRootRelations β a i (σ i)) (c.apart.factors a) fun i _ => ⟨Class.inf _ (On.mono (Frame.on_space _) Set.subset_union_left)
    (On.mono (c.lies i (σ i)).on_source Set.subset_union_right), (c.fine cell m i _).on_ties⟩]
  exact div_le_div_of_nonneg_right (excess_mono₃ (Finset.le_inf fun i x => inf_le_inf (Sheaves.le ..) (inf_le x)) le_rfl) ((c.pick σ).unit_pos cell.ne_zero a).le

theorem sum_rank [DecidableEq ι] [Fintype κ] (e : κ ⊕ κ ≃ ι) {X : κ → Ω.Sub Unit} (eq : (W.sheaves c.window c.scale).space a = ⨅ j, X j)
    (o : ∀ j, On ((c.frame a (e (.inl j))).sites ∪ (c.frame a (e (.inr j))).sites) (X j)) :
    ∑ σ : ι → ℤˣ, (∏ i, (σ i : ℝ)) * (c.pick σ).rank β a = ∏ j, c.pair β a (e (.inl j)) (e (.inr j)) (X j) := by
  classical
  simp only [pair, Fintype.prod_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((e.symm.arrowCongr (.refl _)).trans (Equiv.sumArrowEquivProdArrow ..)) _ _ fun σ => ?_
  have := Sheaves.excess_pairs (p := fun i => (c.root i (σ i)).part (c.scale • β) (c.sites i)) c.apart (fun i => c.fine cell m ..) e eq o
  simp only [prod_mul_distrib, prod_div_distrib]
  exact congrArg₂ _ ((e.prod_comp _).symm.trans (Fintype.prod_sum_type _)) (congrArg₂ _ this ((e.prod_comp _).symm.trans (Fintype.prod_sum_type _)))

end Signed

variable [Fintype ι] [DecidableEq ι] (𝓛 : LeafFamily v)

structure Flattens (β : Profile G) (𝓕 : Filter (Signed W)) : Prop where
  neBot : 𝓕.NeBot
  cell : IsCell S β
  large : Tendsto (fun c : Signed W => (c.window, c.scale)) 𝓕 (atTop.curry atTop)
  size : ∃ C, ∀ᶠ c in 𝓕, ∀ i e, exc (c.root i e).source (c.root i e).null ≤ C * (c.root i e).unit
  exact {h d} {t : Finset Λ → ℝ → ℕ → Fin h → Ω.Map Unit Unit} : (∀ᶠ D in atTop, IsRegular 𝓛 β (W.sheaves D) d (t D)) → ∀ σ, ∀ ε > 0, ∀ᶠ c in 𝓕,
    defect (t c.window c.scale) (fun a => (c.pick σ).sheaves.space (d a) ⊓ (c.pick σ).source) (fun a => (c.pick σ).termRelations β (d a)) ≤ ε * (c.pick σ).unit β

variable {W} in
def Signed.limit (𝒰 : Ultrafilter (Signed W)) (β : Profile G) (σ : ι → ℤˣ) (a : Λ) : ℝ := limUnder (𝒰 : Filter _) fun c : Signed W => (c.pick σ).rank β a

namespace Flattens

variable {W 𝓛} {β : Profile G} {𝓕 : Filter (Signed W)} (f : Flattens W 𝓛 β 𝓕) {𝒰 : Ultrafilter (Signed W)}

include f

theorem eventually {q : Finset Λ → ℝ → Prop} (k : ∀ᶠ D in atTop, ∀ᶠ s in atTop, q D s) : ∀ᶠ c in 𝓕, q c.window c.scale :=
  f.large.eventually (p := Function.uncurry q) (eventually_curry_iff.2 k)

theorem mem (a) : ∀ᶠ c in 𝓕, a ∈ c.window :=
  f.eventually (q := fun D _ => a ∈ D) ((eventually_ge_atTop {a}).mono fun _ m => .of_forall fun _ => singleton_subset_iff.1 m)

variable (le : 𝒰 ≤ 𝓕) (σ : ι → ℤˣ)

include le

theorem tendsto_of_le (a) {C : ι → ℝ} (l : ∀ i, ∀ᶠ x in 𝓕, exc ((x.frame a i).space ⊓ (x.root i (σ i)).source) (x.signedRootRelations β a i (σ i)) / x.unit β i (σ i) ≤ C i) :
    Tendsto (fun c : Signed W => (c.pick σ).rank β a) 𝒰 (𝓝 (Signed.limit 𝒰 β σ a)) ∧ Signed.limit 𝒰 β σ a ∈ Set.Icc 0 (∏ i, C i) := by
  obtain ⟨x, m, t⟩ := (isCompact_Icc (a := 0) (b := ∏ i, C i)).ultrafilter_le_nhds' (𝒰.map fun c => (c.pick σ).rank β a) <| le <| by
    filter_upwards [eventually_all.2 l, f.mem a] with c l m
    exact ⟨div_nonneg (exc_nonneg ..) ((c.pick σ).unit_pos f.cell.ne_zero a).le, (c.rank_le f.cell m σ).trans
      (Finset.prod_le_prod₀ (fun i _ => div_nonneg (exc_nonneg ..) (c.unit_pos a f.cell.ne_zero ..).le) fun i _ => l i)⟩
  exact (show Signed.limit 𝒰 β σ a = x from Tendsto.limUnder_eq t) ▸ ⟨t, m⟩

theorem tendsto (a) : Tendsto (fun c : Signed W => (c.pick σ).rank β a) 𝒰 (𝓝 (Signed.limit 𝒰 β σ a)) := by
  obtain ⟨C, l⟩ := f.size
  refine (f.tendsto_of_le le σ a (C := fun i => W.width a i ^ 2 * C / β.area) fun i => ?_).1
  filter_upwards [l, f.mem a] with c l m
  have := Divisor.area_pos.2 f.cell.ne_zero
  rw [div_le_iff₀ (c.unit_pos a f.cell.ne_zero ..)]
  refine (((c.lies i _).excess_rootRelations_le ((c.apart.apart i).mono_left (Sheaves.sites_le ..)) _).trans (mul_le_mul_of_nonneg_left (l i _) (rk_nonneg _))).trans_eq ?_
  rw [Frame.rk_space, Sheaves.unit_eq, W.width_eq i c.one_le m, Signed.unit]; field_simp

theorem isLimit : IsLimit W 𝓛 β (𝒰.map (·.pick σ)) (Signed.limit 𝒰 β σ) :=
  ⟨f.cell, f.large.mono_left le, f.size.imp fun _ l => le (l.mono fun _ l i => l i _), f.tendsto le σ, fun x ε e => le (f.exact x σ ε e)⟩

end Flattens

variable [IsRich Ω] [v.Pointed]

structure SignedSumData (y : ι → v.variety.Cl) where
  𝓕 : Profile G → Filter (Signed W)
  c : ℝ
  N : G → Set G
  ne_zero : c ≠ 0
  mem (g) : N g ∈ 𝓝 g
  flattens : ∀ᶠ β in thin G, Flattens W 𝓛 β (𝓕 β)
  single {a} (i e) : a ∈ W.good → ∃ C, ∀ᶠ β in thin G, ∀ᶠ x in 𝓕 β, exc ((x.frame a i).space ⊓ (x.root i e).source) (x.signedRootRelations β a i e) / x.unit β i e ≤ C
  pair {κ : Type} [Fintype κ] (e : κ ⊕ κ ≃ ι) {U : κ → Set G} : (∀ j, IsOpen (U j) ∧ volume (frontier (U j)) = 0 ∧ ∃ g, U j ⊆ N g) → ∀ ε > 0,
    ∀ᶠ θ in Filter.pi fun _ => 𝓝[≥] 0, ∀ a ∈ W.good, W.width a ≤ 2 → W.IsMatching e U θ a → ∀ δ > 0, ∀ᶠ β in thin G, ∀ᶠ x in 𝓕 β, ∃ X : κ → Ω.Sub Unit,
      (W.sheaves x.window x.scale).space a = ⨅ j, X j ∧ ∀ j, letI i := e (.inl j); letI k := e (.inr j)
        On ((x.frame a i).sites ∪ (x.frame a k).sites) (X j) ∧
          |x.pair β a i k (X j) - c * θ j ^ 2 * ∫ g in U j, y i ⬝ (Surface.Var.Map.act v g).towerHom.cl (y k)| ≤ ε * θ j ^ 2 + δ

variable {W 𝓛}

theorem SignedSumData.hasNumbers {y} (p : SignedSumData W 𝓛 y) {𝒱 : Ultrafilter (Profile G)} (thin : 𝒱 ≤ thin G) {𝒰 : Profile G → Ultrafilter (Signed W)}
    (le : ∀ β, Flattens W 𝓛 β (p.𝓕 β) → 𝒰 β ≤ p.𝓕 β) {R : (ι → ℤˣ) → Λ → ℝ}
    (t₀ : ∀ σ, ∀ a ∈ W.good, Tendsto (fun β => Signed.limit (𝒰 β) β σ a) 𝒱 (𝓝 (R σ a))) : W.HasNumbers y R := by
  refine ⟨p.c, p.ne_zero, p.N, p.mem, fun κ _ e U θ w a l pos small ray => ?_⟩
  refine (closed_nhds_basis _).tendsto_right_iff.2 fun V ⟨n, closed⟩ => ?_
  obtain ⟨ε, ε0, ball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 <| ((show Continuous fun x : κ → ℝ => ∏ j, x j by fun_prop).tendsto _) n
  have zero : Tendsto id l (𝓝 0) := tendsto_id'.2 (pos.trans nhdsWithin_le_nhds)
  have t0 : ∀ᶠ t in l, 0 < t := pos self_mem_nhdsWithin
  have η : 0 < ε / (∑ j, θ j ^ 2 + 1) := by positivity
  have near : Tendsto (· • θ) l (Filter.pi fun _ => 𝓝[≥] 0) := tendsto_pi.2 fun j =>
    tendsto_nhdsWithin_iff.2 ⟨by simpa using zero.mul_const (θ j), t0.mono fun _ t => mul_nonneg t.le (small j).1⟩
  filter_upwards [ray, t0, near.eventually (p.pair e (small · |>.2) _ η),
    eventually_all.2 fun i => ((zero.mul_const (w i)).const_add 1).eventually_le_const (u := 2) (by simp)] with t ⟨matching, width, good⟩ t0 pair two
  refine closed.mem_of_tendsto ((tendsto_finsetSum _ fun σ _ => (t₀ σ _ good).const_mul _).div_const _) (thin ?_)
  filter_upwards [p.flattens, pair _ good (width ▸ two) matching _ (mul_pos η (pow_pos t0 2))] with β f pair
  refine closed.mem_of_tendsto ((tendsto_finsetSum _ fun σ _ => (f.tendsto (le β f) σ _).const_mul _).div_const _) (le β f ?_)
  filter_upwards [f.mem (a t), pair] with c m ⟨X, eq, pair⟩
  rw [c.sum_rank f.cell m e eq fun j => (pair j).1, show t ^ Fintype.card ι = ∏ _ : κ, t ^ 2 by simp [← Fintype.card_congr e]; ring, ← prod_div_distrib]
  refine ball ((dist_pi_le_iff ε0.le).2 fun j => ?_)
  rw [Real.dist_eq, div_sub' (by positivity), abs_div, abs_sq, div_le_iff₀ (by positivity)]
  refine (le_of_eq (by simp only [Pi.smul_apply, smul_eq_mul]; congr 1; ring)).trans ((pair j).2.trans ?_)
  grw [Pi.smul_apply, smul_eq_mul, mul_pow, single_le_sum (f := (θ · ^ 2)) (fun _ _ => sq_nonneg _) (mem_univ j)]
  exact le_of_eq (by field_simp)

theorem SignedSumData.exists_limits {y} (p : SignedSumData W 𝓛 y) : ∃ (𝒱 : Ultrafilter (Profile G)) (R : Profile G → (ι → ℤˣ) → Λ → ℝ) (R₀ : _), 𝒱 ≤ thin G ∧
    (∀ σ, ∀ a ∈ W.good, Tendsto (R · σ a) 𝒱 (𝓝 (R₀ σ a))) ∧ (∀ᶠ β in 𝒱, ∀ σ, ∃ 𝒰, IsLimit W 𝓛 β 𝒰 (R β σ)) ∧ W.HasNumbers y R₀ := by
  obtain ⟨𝒱, thin⟩ := Ultrafilter.exists_le (thin G)
  have : Nonempty (Signed W) := p.flattens.exists.choose_spec.neBot.nonempty
  choose! 𝒰 le using fun β (f : Flattens W 𝓛 β (p.𝓕 β)) => exists_ultrafilter_iff.2 f.neBot
  have : ∀ σ, ∀ a ∈ W.good, ∃ x, Tendsto (fun β => Signed.limit (𝒰 β) β σ a) 𝒱 (𝓝 x) := fun σ a m => by
    choose C l using fun i => p.single i (σ i) m
    refine ((isCompact_Icc (a := 0) (b := ∏ i, C i)).ultrafilter_le_nhds' (𝒱.map fun β => Signed.limit (𝒰 β) β σ a) (thin ?_)).imp fun _ => And.right
    filter_upwards [eventually_all.2 l, p.flattens] with β l f using (f.tendsto_of_le (le β f) σ a l).2
  choose! R t using this
  exact ⟨𝒱, fun β => Signed.limit (𝒰 β) β, R, thin, t,
    thin (p.flattens.mono fun β f σ => ⟨_, f.isLimit (le β f) σ⟩), p.hasNumbers thin le t⟩

end

end SteinbergRankThree.Picard.Modules
