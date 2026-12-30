import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.Limit.ValuesAtPrimes
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.Limit.Defs
import Gln.GaussianModel.RankTwo.Points.Legs.Defs

noncomputable section
namespace RankTwoForms.Integers.Orbits.Sharp.Limit
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Finset Points Points.Line
open scoped Topology
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] [Countable F.I] (Y : Coordinate W) {α 𝔸 : Type} [Fintype α]
  (p : α → Equiv.Perm Site) (m : α → Member)

theorem exists_tendsto_rk (c : F.I → L.Sub Unit) (g : G) : ∃ ρ, ∀ {𝔸 : Type} (a : 𝔸 → F.I → Qbar),
    (Pairwise fun x y => ∀ᶠ i in F.𝒰, ∀ j ∈ F.arc 0 .univ i, ∀ k ∈ F.arc 0 .univ i, a x i + intEmb j ≠ a y i + intEmb k) →
      Tendsto (fun x => rk (F.limit.lim fun i => product Y.toRules p m (far (F.p i) (F.dir g (a x) i)) ⊔ c i)) cofinite (𝓝 ρ) := by
  let A (i z) := product Y.toRules p m (far (F.p i) (g * fricke, z)) ⊔ c i
  obtain ⟨n, s, w, hw, -, -, rat⟩ := exists_rational Y p m
  replace rat : ∀ᶠ i in F.𝒰, IsRational W w (s * (F.q i : ℕ)) n (A i) := (F.tendsto_primes.eventually rat).mono fun i h => by
    simpa only [top_inf_eq, A, far_eq] using! h.2 (g * fricke * dil (F.p i).leg⁻¹) ⊤ (c i)
  obtain ⟨ρ, -, t⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' (F.𝒰.map fun i => limitRk (A i))
    (rat.mono fun _ h => isClosed_Icc.mem_of_tendsto h.tendsto (.of_forall fun _ => ⟨rk_nonneg _, rk_le_one _⟩))
  refine ⟨ρ, fun a d => Metric.tendsto_nhds.2 fun ε pos => by_contra fun bad => ?_⟩
  have γ : 0 < ε / 5 := by positivity
  obtain ⟨h, lh, h0, h1⟩ := (((((by fun_prop : Continuous fun h => n * √h).tendsto' 0 0 (by simp)).eventually_le_const γ).filter_mono
    nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨δ, slide, δ0, δ1⟩ := ((F.eventually_slide Y.toRules p m g γ).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨U, jordan, vol, small⟩ := Angle.exists_jordan (0 : Adele) δ0
  obtain ⟨N, big⟩ := exists_lt_nsmul vol (n * (s / w / h ^ 2))
  obtain ⟨S, sub, rfl⟩ := Set.Infinite.exists_subset_card_eq bad N
  obtain ⟨i, rat, slide, t, many, near, d⟩ := (rat.and <| slide.and <| (Metric.tendsto_nhds.1 t _ γ).and <|
    ((Tendsto.const_mul (#S : ℝ) (F.density_arc 0 jordan)).eventually_const_lt (u := n * (s / w / h ^ 2)) (by simpa using big)).and <|
    ((eventually_all_finset S).2 fun x _ => Metric.tendsto_nhds.1 (F.limit.tendsto_rk fun i => A i (-a x i)) _ γ).and <|
    (eventually_all_finset S).2 fun x _ => (eventually_all_finset S).2 fun y _ => eventually_imp_distrib_left.2 (@d x y)).exists
  obtain ⟨T, few, reg⟩ := rat.exists_regular h0 h1
  have k {j} (m : j ∈ F.arc 0 U i) : j ∈ F.arc 0 .univ i := RayPrime.arc_mono U.subset_univ m
  have : #(S ×ˢ F.arc 0 U i) ≤ #T := by
    refine card_le_card_of_injOn (fun x => -(a x.1 i + intEmb x.2)) (fun x u => by_contra fun o => sub (mem_product.1 u).1 ?_) fun x u y v e => ?_
    · specialize slide 0 x.2 (a x.1 i) (RayPrime.norm_of_mem_arc small (mem_product.1 u).2)
      rw [slide_zero, mul_one] at slide
      have e : |rk (A i (-(a x.1 i + intEmb x.2))) - rk (A i (-a x.1 i))| ≤ ε / 5 := (abs_rk_sub_le ..).trans ((dist_sup_sup ..).trans (by rwa [dist_self, add_zero]))
      have x₁ := abs_lt.1 (near _ (mem_product.1 u).1); have x₂ := abs_le.1 (reg _ o).2; have x₃ := abs_lt.1 t; have x₄ := abs_le.1 e
      exact abs_lt.2 (show _ < rk (F.limit.lim fun i => A i (-a x.1 i)) - ρ ∧ rk (F.limit.lim fun i => A i (-a x.1 i)) - ρ < _ from
        ⟨by linarith [x₁.2, x₂.1, x₃.1, x₄.2], by linarith [x₁.1, x₂.2, x₃.2, x₄.1]⟩)
    · obtain ⟨u, v⟩ := And.intro (mem_product.1 u) (mem_product.1 v)
      have := not_not.1 fun n => d _ u.1 _ v.1 n _ (k u.2) _ (k v.2) (neg_injective e)
      exact Prod.ext this (Far.intEmb_injective (by simpa [this] using e))
  rw [mul_div_assoc' (#S : ℝ), ← Nat.cast_mul, ← card_product] at many
  grw [this, few] at many
  exact many.ne (by have := F.q_pos i; field)

variable {Y p} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {R : S.Realises Y} {f : SitedFieldEmbedding S.const.lin F.K} (P : F.Polys) {C C' : Ω.Sub Unit} (emb : F.Embeds R f)
  (d : Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) (apart : ∀ a, Disjoint P.low.sites (p a '' Y.sites))

include emb in
theorem IsConstant.lim_eq {U c} (h : IsConstant R U C c) : (F.limit.lim fun i => c ((F.p i).leg, 1)) = f (S.const.toLin C) := by
  rw [(Far.embeds_iff.1 emb).eq_point F.isFar_one.generic h.const, h.legs]; rfl

include emb d apart in
theorem IsConstant.usually {c} (h : IsConstant R P.low.sites C c) {η : ℝ} (pos : 0 < η) : F.Usually fun z =>
    exc (F.limit.lim fun i => product Y.toRules p m (far (F.p i) (z i)) ⊔ c ((F.p i).leg, 1)) (kernel p m (F.value Y.toRules z) ⊔ f (S.const.toLin C)) ≤ η := by
  have prod (z) : kernel p m (F.value Y.toRules z) = F.limit.lim fun i => product Y.toRules p m (far (F.p i) (z i)) := (F.lim_product _ m d _).symm
  have fix (g k) : (F.limit.lim fun i => product Y.toRules p m (far (F.p i) (F.fixed g k i)) ⊔ c ((F.p i).leg, 1)) =
      kernel p m (F.value Y.toRules (F.fixed g k)) ⊔ f (S.const.toLin C) := by
    have t := F.isFar_one.generic
    let g' : G := g * slide (k : Adele) * fricke
    have v (a) : S.const (S.value g' (m a)) := R.const_eq ▸ R.base.adjoin_self (fun x : Anchor × Member => S.value x.1.g x.2 x.1.sheet) (⟨g', 0⟩, m a)
    have x : S.const (kernel p m (S.value g')) := Class.finsetSup _ fun a _ => S.const.perm_mem _ (v a)
    have e : (ulim F.𝒰 fun i => product Y.toRules p m (far (F.p i) (F.fixed g k i))) = R.atLegs t (kernel p m (S.value g')) := by
      obtain ⟨_, _, _, -, -, -, l⟩ := exists_rational Y p m
      refine (ultralimit_congr₄ (Y := fun i => product Y.toRules p m (.ofPoint g' (F.p i).leg 1)) ((F.tendsto_primes.eventually l).mono fun i l => sup_congr rfl fun a _ => congrArg _ ?_)).trans ?_
      · simpa [Far.dir, Problem.ofPoint, Points.far, mul_assoc, g'] using Far.member_far_add Y.toRules (m a) (l.1 a) g 0 (k * (F.p i).gen)
      · rw [kernel, PHom.map_finsetSup _ fun a _ => S.const.perm_mem _ (v a)]; simp [product, fun a => (R.atLegs t).map_perm (p a) (v a)]
    have k {X : Ω.Sub Unit} := (Far.embeds_iff.1 emb).eq_point (X := X) t
    rw [prod, ValuedLimit.lim, ValuedLimit.lim, ultralimit_sup, e, ← h.legs t, ← PHom.map_sup _ x h.const, ← k x, ← k (Class.sup _ x h.const), PHom.map_sup _ x h.const]
    exact Hom.map_sup ..
  refine ⟨fun g k => by rw [fix, excess_self₃]; exact pos.le, fun g _ a int far => ?_⟩
  obtain ⟨ρ, t⟩ := exists_tendsto_rk Y p m (fun i => c ((F.p i).leg, 1)) g
  obtain ⟨B, s⟩ := P.exists_system Y.toRules m d apart
  replace s : P.System (fun z => kernel p m (F.value Y.toRules z) ⊔ f (S.const.toLin C)) B.piece := by
    simpa only [top_inf_eq] using! s.cut (Class.top _) (h.lim_eq emb ▸ F.limit.on_lim (.of_forall fun _ => h.off _))
  have u := t (fun (k : ℕ) i => k * intEmb (F.p i).gen) fun x y n => .of_forall fun i j u k v e => by
    have e : x * (F.p i).gen + j = y * (F.p i).gen + k := Far.intEmb_injective (by simpa using e)
    obtain rfl := not_not.1 fun n => RayPrime.not_dvd_of_mem_arc u v n ⟨y - x, by linear_combination e⟩
    simp [n] at e
  have v := s.tendsto_rk g 0
  rw [slide_zero, mul_one] at v
  obtain rfl := tendsto_nhds_unique (u.congr fun k => congrArg rk (fix g k)) v
  refine (((t a fun _ _ n => Eventually.mono (far n) fun _ h j _ k _ => (h j k).1).sub (s.tendsto_orbits g int far)).eventually_le_const
    ((sub_self _).trans_lt pos)).mono fun x l => (excess_of_ge₂ ?_).trans_le l
  rw [prod, ← h.lim_eq emb]; exact F.limit.sup_lim_le ..

variable (farey : FareyBound Y.toRules) (H : Y.HasLimits) (k : S.const C) (k' : S.const C') (o : On P.low.sitesᶜ C) (o' : On P.low.sitesᶜ C')
include emb d apart farey H k k' o o'

theorem sharp_cut : P.Sharp (fun z => f (S.const.toLin C) ⊓ (kernel p m (F.value Y.toRules z) ⊔ f (S.const.toLin C')))
    (1 - rk (C ⊓ (kernel p m S.member ⊔ C'))) (ht (S.line.emb (C ⊓ (kernel p m S.member ⊔ C')))) := fun M z η pos => by
  obtain ⟨ε, e, D, c, D', c', h, h', near, b⟩ := exists_rankLe R p m P farey H apart k k' o o' z (half_pos pos)
  refine ⟨ε, e, _, fun z => F.limit.on_lim (.of_forall fun _ => Class.inf _ (h.off _) (Class.sup _ (Class.finsetSup _ fun a _ =>
    On.compl (On.image (Y.on _) (p a)) (apart a)) (h'.off _))), (h'.usually m P emb d apart (half_pos pos)).mono fun z l => ?_,
    b.mono fun _ b V n => (b V n).mono le_rfl le_rfl (by linarith) le_rfl⟩
  have x {C D : Ω.Sub Unit} (a : S.const C) (b : S.const D) : exc (f (S.const.toLin D)) (f (S.const.toLin C)) ≤ dist C D := by
    rw [Emb.excess_hom_eq, ← S.const.incl.excess_hom_eq, SubField.incl_toLin a, SubField.incl_toLin b, dist_comm]; exact excess_le_dist₂ ..
  refine (excess_mono₃ (F.limit.lim_inf_le ..) le_rfl).trans ((excess_inf_inf ..).trans ((add_le_add (h.lim_eq emb ▸ x k h.const)
    ((excess_triangle₄ ..).trans (add_le_add l ((excess_sup_sup ..).trans (add_le_add (excess_self₃ _).le (x k' h'.const)))))).trans (by linarith)))

omit k' o' in
theorem tendsto_rank_sup : Tendsto (Far.rank fun z => kernel p m (F.value Y.toRules z) ⊔ f (S.const.toLin C)) Leaf.long (𝓝 (1 - rk (kernel p m S.member ⊔ C))) := by
  obtain ⟨B, s : P.System (fun z => kernel p m (F.value Y.toRules z)) B⟩ := P.exists_system Y.toRules m d apart
  have c : On P.low.sitesᶜ (f (S.const.toLin C)) := f.on (S.const.incl.on_iff.1 (by rwa [SubField.incl_toLin k]))
  have a := sharp_cut m P emb d apart farey H (Class.top _) k (Class.top _) o
  have b := sharp_cut m P emb d apart farey H k (Class.bot _) o (Class.bot _)
  have x := s.cut (Class.top _) c
  have y := s.cut c (Class.bot _)
  simp only [PHom.map_top, PHom.map_bot, Lax.map_top, Lax.map_bot, top_inf_eq, sup_bot_eq] at a b x y
  have r (z) : rk (kernel p m (F.value Y.toRules z)) = rk (kernel p m S.member) := by
    obtain ⟨e, u, v⟩ := exists_product R p m
    have t : Tracks (genericLimit 1) (fun _ => R.emb) Y.letter S.letter (R.eval e) (R.generic e) :=
      fun _ p => ⟨e, (dist_self _).trans_lt p, .of_forall fun _ => (dist_self _).trans_lt p⟩
    have r (Q) : rk (product Y.toRules p m Q) = 1 - 1 / 2 ^ Fintype.card α := by linarith [corank_product Y.toRules (m := m) d Q]
    rw [← u, tendsto_nhds_unique ((R.moving 1).tendsto_rk t) (tendsto_const_nhds.congr fun Q => by rw [v, r])]
    exact (congrArg rk (F.lim_product _ m d _)).symm.trans (F.limit.rk_lim_eq (by simp [r]))
  have sum (g) := tendsto_nhds_unique ((x.tendsto_rk g 0).add (y.tendsto_rk g 0)) (b := rk (kernel p m S.member ⊔ C) + rk (C ⊓ kernel p m S.member))
    (tendsto_const_nhds.congr fun _ => by rw [inf_comm C, inf_comm (f _), rk_sup_add_inf, rk_sup_add_inf, r, f.rk_eq, S.const.toLin.rk_eq k])
  refine tendsto_order.2 ⟨fun r l => (b.rank_le y (lt_add_of_pos_right _ (sub_pos.2 l))).mono fun g h => ?_, fun _ => a.rank_le x⟩
  linarith [sum g]

end RankTwoForms.Integers.Orbits.Sharp.Limit
