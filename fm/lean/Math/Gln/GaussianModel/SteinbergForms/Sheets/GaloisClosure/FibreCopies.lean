import Gln.GaussianModel.SteinbergForms.Sheets.GaloisClosure.DiagonalBranches
import Gln.GaussianModel.SteinbergForms.Sheets.Splitting.DiagonalArgument
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.Main
import Gln.GaussianModel.SteinbergForms.Sheets.CircleGenericPoint

noncomputable section

namespace SteinbergForms.Sheets.Closure
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree Lin.Sub

variable {K B Ω : Lin} [Tensor K] [ValuedField K] [Tensor B] [ValuedField B] [Tensor Ω] [ValuedField Ω] {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I}

theorem exists_isScalingEmbedding_of_test_eq {F : Lin} [Tensor F] (x : Point F K) (y : Point F Ω) (onto : ∀ (ι : Type) [Finite ι] (X : K.Sub ι), ∃ A, x A = X)
    (h : ∀ θ > 0, ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (A), test θ f (y A) = test θ f (x A)) :
    ∃ j : SitedFieldEmbedding K Ω, IsScalingEmbedding j 1 ∧ ∀ {ι : Type} [Finite ι] (A : F.Sub ι), j (x A) = y A := by
  have rank {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (A : F.Sub ι) : rk ((y A).map f) = rk ((x A).map f) :=
    tendsto_nhds_unique_of_eventuallyEq (tendsto_test_atTop f (y A)) (tendsto_test_atTop f (x A)) ((eventually_gt_atTop 0).mono fun θ p => h θ p f A)
  have key {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (A C) : exc ((y A).map f) (y C) = exc ((x A).map f) (x C) := by
    have := rank ((.fst + .snd : GaussianFoundations.Mat (κ ⊕ κ) κ).comp (f.prod 1)) (Lin.Sub.prod A C)
    simp only [Lax.map_prod, ← Lin.Sub.map_map, Eigen.ofMat_prod, Lin.Sub.map_one, ← Lin.Sub.sup_eq_map] at this
    rw [exc, exc, this, x.rk_eq, y.rk_eq]
  have one {ι : Type} [Finite ι] (A C : F.Sub ι) : exc (y A) (y C) = exc (x A) (x C) := by simpa only [Lin.Sub.map_one] using key 1 A C
  choose s e using onto
  have eq {ι : Type} [Finite ι] (A : F.Sub ι) : y (s _ (x A)) = y A :=
    eq_of_le_of_rk_le (excess_eq_zero₂.1 (by rw [one, e, excess_self₃])) (by rw [y.rk_eq, y.rk_eq, ← x.rk_eq (s ..), e, x.rk_eq])
  let j : Maass.PPoint (⊤ : SubField K) Ω :=
    { toFun X := y (s _ X)
      rk_eq _ := by rw [y.rk_eq, ← x.rk_eq, e]
      le_comap _ _ l := Lin.Sub.map_le_iff.1 (excess_eq_zero₂.1 (by rw [key, e, e]; exact excess_eq_zero₂.2 (Lin.Sub.map_le_iff.2 l)))
      map_perm g X _ := by rw [← y.map_perm, ← eq (perm g _), x.map_perm, e] }
  exact ⟨(j.toPartialFieldEmb fun _ _ X Y _ _ => by
    have := one (s _ X) (s _ Y)
    rw [exc, exc, y.rk_eq, x.rk_eq, e, e, sub_left_inj] at this
    exact this.ge).total,
    ⟨one_pos, fun f X p => (h _ p f _).trans (by rw [e, mul_one]; rfl)⟩, eq⟩

variable {A C : I → Lin} [∀ i, Tensor (A i)] [∀ i, ValuedField (A i)] [∀ i, Tensor (C i)] [∀ i, ValuedField (C i)] [Unbounded (𝒰 : Filter I)]
  (W : ValuedProd 𝒰 C fun _ => 1)

theorem exists_map (V : ValuedProd 𝒰 A fun _ => 1) {j : ∀ i, SitedFieldEmbedding (A i) (C i)} (h : ∀ i, IsScalingEmbedding (j i) 1) :
    ∃ d : SitedFieldEmbedding V.K W.K, IsScalingEmbedding d 1 ∧ ∀ {ι : Type} [Finite ι] (X : ∀ i, (A i).Sub ι) [HasLim X], d (V.lim X) = W.lim fun i => j i (X i) := by
  obtain ⟨d, s, e⟩ := exists_isScalingEmbedding_of_test_eq V.point (W.point.comp (SitedFieldEmbedding.uprod 𝒰 j).toPoint) (fun _ _ X => let ⟨_, _, e⟩ := V.exists_lim X; ⟨_, e⟩) fun θ p _ _ _ _ f X => by
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    refine tendsto_nhds_unique ?_ (V.tendsto_test f X p)
    simpa using (W.tendsto_test f (fun i => j i (X i)) p).congr (f₂ := fun i => Tests.of _ (θ * 1) f (X i)) fun i =>
      ((h i).test_eq f (X i) (by simpa)).trans (congrArg (test · f _) (mul_one _))
  exact ⟨d, s, fun X _ => (e _).trans (congrArg (W.point ·) (SitedFieldEmbedding.uprod_ultralimit ..))⟩

theorem exists_diag {j : ∀ i, SitedFieldEmbedding B (C i)} (h : ∀ i, IsScalingEmbedding (j i) 1) :
    ∃ d : SitedFieldEmbedding B W.K, IsScalingEmbedding d 1 ∧ ∀ {ι : Type} [Finite ι] (Y : B.Sub ι), d Y = W.lim fun i => j i Y :=
  let ⟨d, e⟩ := exists_const W h
  ⟨d, ⟨one_pos, fun f X p => e X ▸ tendsto_nhds_unique (W.tendsto_test f (j · X) p)
    (tendsto_const_nhds.congr fun i => (((h i).test_eq f X (by simpa)).trans (congrArg (test · f _) (mul_one _))).symm)⟩, e⟩

variable (c : SitedFieldEmbedding K B)

def Seen (j : SitedFieldEmbedding B Ω) (k : SubField Ω) : Prop := ∃ (A : Lin) (_ : Tensor A) (_ : ValuedField A) (i : SitedFieldEmbedding A Ω), IsScalingEmbedding i 1 ∧ i.range = k ∧
  ∀ (ι : Type) [Finite ι] (Y : A.Sub ι), (fun t : B.Sub ι × ℕ => excMod (t.2 + 1) (j t.1) (i Y)) ∈ closure (.range fun Y t => excMod (t.2 + 1) t.1 (c Y))

variable {c}

theorem Seen.const {j : SitedFieldEmbedding B Ω} (a : IsScalingEmbedding c 1) (b : IsScalingEmbedding j 1) : Seen c j (j.comp c).range :=
  ⟨K, _, _, _, ⟨one_pos, fun f X p => by rw [SitedFieldEmbedding.comp_apply, b.test_eq _ _ p, mul_one, a.test_eq _ _ p, mul_one]⟩, rfl,
    fun _ _ Y => subset_closure ⟨Y, funext fun t => by rw [SitedFieldEmbedding.comp_apply, b.excMod_eq _ _ t.2.cast_add_one_pos, mul_one]⟩⟩

theorem Seen.limit {j : ∀ i, SitedFieldEmbedding B (C i)} {k : ∀ i, SubField (C i)} (h : ∀ i, Seen c (j i) (k i)) {d : SitedFieldEmbedding B W.K} (e : ∀ {ι : Type} [Finite ι] (Y : B.Sub ι), d Y = W.lim fun i => j i Y) :
    ∃ l, Seen c d l ∧ ∀ {ι : Type} [Finite ι] (Y : ∀ i, (C i).Sub ι) [HasLim Y], (∀ᶠ i in 𝒰, k i (Y i)) → l (W.lim Y) := by
  choose A _ _ u scales range near using h
  obtain ⟨V, -⟩ := exists_valuedProd 𝒰 A (.of_forall fun _ => one_pos)
  obtain ⟨v, s, eq⟩ := exists_map W V scales
  refine ⟨_, ⟨_, _, _, v, s, rfl, fun ι _ Y => ?_⟩, fun {ι} _ Y lim m => ?_⟩
  · obtain ⟨Y, _, rfl⟩ := V.exists_lim Y
    refine isClosed_closure.mem_of_tendsto (b := 𝒰) (tendsto_pi_nhds.2 fun t => ?_) (.of_forall fun i => near i _ (Y i))
    simpa only [e, eq, mul_one] using W.tendsto_excMod_lim (.of_forall fun _ => one_pos) (j · t.1) (fun i => u i (Y i)) t.2.cast_add_one_pos
  have (i : I) : ∃ X, (k i (Y i) → u i X = Y i) ∧ ∀ S, On S (Y i) → On S X := by
    by_cases h : k i (Y i)
    exacts [((u i).range_apply.1 (range i ▸ h)).imp fun X e => ⟨fun _ => e, fun _ o => (u i).on_iff.1 (e ▸ o)⟩, ⟨⊤, by simp [h]⟩]
  choose X same on using this
  have : HasLim X := let ⟨S, c, o⟩ := lim; ⟨S, c, fun i => on i _ (o i)⟩
  exact v.range_apply.2 ⟨_, (eq X).trans (congrArg (W.point ·) (ultralimit_congr₄ (m.mono same)))⟩

variable (c) in
structure Row (n : ℕ∞) (j : ℕ → SitedFieldEmbedding B Ω) : Prop where
  scales (r) : IsScalingEmbedding (j r) 1
  const (r) {ι : Type} [Finite ι] (Y : K.Sub ι) : j r (c Y) = j 0 (c Y)
  seen (r : ℕ) : ∃ k, Seen c (j r) k ∧ ((j 0).comp c).range ≤ k ∧ (r < n → ∀ q < r, (j q).range ≤ k)

theorem Row.limit {n : I → ℕ∞} {j : ∀ i, ℕ → SitedFieldEmbedding B (C i)} (h : ∀ i, Row c (n i) (j i)) (big : ∀ r : ℕ, ∀ᶠ i in 𝒰, r < n i) :
    ∃ d : ℕ → SitedFieldEmbedding B W.K, Row c ⊤ d ∧ ∀ (r) {ι : Type} [Finite ι] (Y : B.Sub ι), d r Y = W.lim fun i => j i r Y := by
  choose d s e using fun r => exists_diag W fun i => (h i).scales r
  refine ⟨d, ⟨s, fun r _ _ Y => by simp only [e, fun i => (h i).const r Y], fun r => ?_⟩, e⟩
  choose k seen base old using fun i => (h i).seen r
  obtain ⟨l, seen, mem⟩ := Seen.limit W seen (e r)
  exact ⟨l, seen, (SitedFieldEmbedding.range_le _).2 fun _ _ Y => by rw [SitedFieldEmbedding.comp_apply, e]; exact mem _ (.of_forall fun i => base i (SitedFieldEmbedding.range_self _ Y)),
    fun _ q lt => (SitedFieldEmbedding.range_le _).2 fun _ _ Y => e q Y ▸ mem _ ((big r).mono fun i b => old i b q lt (SitedFieldEmbedding.range_self ..))⟩

theorem Row.comp {j : ℕ → SitedFieldEmbedding B Ω} (h : Row c ⊤ j) {f : ℕ → ℕ} (m : StrictMono f) : Row c ⊤ (j ∘ f) :=
  ⟨fun _ => h.scales _, fun _ _ _ Y => (h.const _ Y).trans (h.const _ Y).symm, fun r => (h.seen (f r)).imp fun _ k =>
    ⟨k.1, k.2.1.trans' (congrArg SitedFieldEmbedding.range (SitedFieldEmbedding.ext fun _ _ => h.const _)).le, fun _ _ l => k.2.2 (by simp) _ (m l)⟩⟩

theorem exists_row (V : ValuedPow 𝒰 1 K) : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : ValuedField Ω) (j : ℕ → SitedFieldEmbedding V.K Ω), Row (V.diag one_pos) ⊤ j := by
  have sc := V.isScalingEmbedding₂ one_pos
  have finite (n : ℕ) : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : ValuedField Ω) (j : ℕ → SitedFieldEmbedding V.K Ω), Row (V.diag one_pos) n j := by
    induction n with
    | zero => exact ⟨_, _, _, fun _ => .id _, fun _ => .id, fun _ _ _ _ => rfl, fun _ => ⟨_, .const sc .id, le_rfl, by simp⟩⟩
    | succ n ih =>
      obtain ⟨Ω, _, _, j, h⟩ := ih
      obtain ⟨W, -⟩ := exists_valuedProd 𝒰 (fun _ => Ω) (.of_forall fun _ => one_pos)
      choose d s e using fun r => exists_diag W fun _ => h.scales r
      obtain ⟨u, t, eq⟩ := exists_map W V (j := fun _ => (j 0).comp (V.diag one_pos)) fun _ =>
        ⟨one_pos, fun f X p => by rw [SitedFieldEmbedding.comp_apply, (h.scales 0).test_eq _ _ p, mul_one, sc.test_eq _ _ p, mul_one]⟩
      have base {ι : Type} [Finite ι] (Y : K.Sub ι) : u (V.diag one_pos Y) = W.lim fun _ => j 0 (V.diag one_pos Y) := (congrArg (u ·) (V.diag_apply ..)).trans (eq _)
      refine ⟨_, _, inferInstance, Nat.rec u fun r _ => d r, Nat.rec t fun r _ => s r, ?_, ?_⟩ <;> rintro (_ | r)
      · exact fun _ => rfl
      · exact fun Y => (e r _).trans (by rw [h.const]; exact (base Y).symm)
      · exact ⟨_, .const sc t, le_rfl, by simp⟩
      obtain ⟨k, seen, low, old⟩ := h.seen r
      obtain ⟨l, seen, mem⟩ := Seen.limit W (fun _ => seen) (e r)
      have first ⦃ι : Type⦄ [Finite ι] (X : V.K.Sub ι) : l (u X) := by
        obtain ⟨X, _, rfl⟩ := V.exists_lim X
        exact eq X ▸ mem _ (.of_forall fun _ => low (SitedFieldEmbedding.range_self ..))
      refine ⟨l, seen, (SitedFieldEmbedding.range_le _).2 fun _ _ _ => first _, ?_⟩
      rintro lt (_ | q) m
      exacts [u.range_le.2 first, (d q).range_le.2 fun _ _ X => e q X ▸ mem _ (.of_forall fun _ =>
        old (Nat.cast_lt.2 (Nat.lt_of_succ_lt_succ (Nat.cast_lt.1 lt))) q (by omega) (SitedFieldEmbedding.range_self ..))]
  choose Ω _ _ j h using finite
  obtain ⟨W, -⟩ := exists_valuedProd (hyperfilter ℕ) Ω (.of_forall fun _ => one_pos)
  exact ⟨_, _, _, (Row.limit W h fun r => Nat.hyperfilter_le_atTop ((eventually_gt_atTop r).mono fun _ => Nat.cast_lt.2)).imp fun _ => And.left⟩

variable [SteinbergRankThree.Datum] {L : Lin} [World L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {σ : Scale} [AdicField σ K]
  {𝒦 : Ultrafilter ℕ} {P : Power K 𝒦} {e : Maass.PPoint N.field K} {φ : Z} (s : Sheet N e φ 𝒦) (F : Fibre P) {X : L.Sub ι}

open Split in
theorem excess_leg_act_lim (m : N.field X) (Y : ℕ → K.Sub ι) : exc (s.leg F (N.act φ X)) (P.V.lim fun i => Y i.1) = exc (s.leg F X) (P.V.lim fun i => Y i.1) := by
  have := Fintype.ofFinite ι
  have : HasLim fun i : ℕ × P.J => Y i.1 := HasLim.comp (K := fun _ => K) Y Prod.fst
  choose f act using fun k => exists_act_eq (lat (Y k))
  choose A eq le using fun k => Bop.exists_toMap ((act k).trans_le (lat_le_ball _))
  let a : Matrix ι ι (Form K) := .of fun u v k => ⟨_, const_mem_holo (le k u v)⟩
  have key (G : Fibre P) : (eval G a).range = P.V.lim fun i => Y i.1 := by
    obtain ⟨_, h⟩ := exists_terms G a
    have lim {θ} (p : 0 < θ) := And.intro (ValuedProd.tendsto_len P.V (.of_forall fun _ => one_pos) (fun i => (Bop.toMap (a.map fun a => (G.sample a).1 i)).graph) (Y ·.1) .snd 1 p)
      (ValuedProd.tendsto_len P.V (.of_forall fun _ => one_pos) (Y ·.1) (fun i => (Bop.toMap (a.map fun a => (G.sample a).1 i)).graph) 1 .snd p)
    have term (i) : (lat (Bop.toMap (a.map fun a => (G.sample a).1 i)).graph).map .snd = lat (Y i.1) := by
      rw [show Bop.toMap (a.map fun a => (G.sample a).1 i) = _ from eq i.1, lat_graph ((act _).trans_le (lat_le_ball _)), act]
    have zero (M M' : K.Mod ι) : len M (M ⊔ M') = 0 := len_of_le le_sup_left
    simp only [term, h, lat_graph (eval_le G a), Lin.Sub.map_one, zero, zero_div, tendsto_const_nhds_iff] at lim
    have le {M M' : P.V.K.Mod ι} (l : M ≤ ball 0) (h : ∀ θ > 0, 0 = len M (M' ⊔ ball θ)) : M ≤ M' := le_of_forall_le_sup_ball fun t =>
      (le_of_len (by within) (h (max 1 t) (by positivity)).ge).trans (by gcongr; simp)
    simpa using congrArg (span ·) ((le (eval_le G a) fun _ p => (lim p).1).antisymm (le (lat_le_ball _) fun _ p => (lim p).2))
  obtain ⟨G, k⟩ := F.exists_multiple (c := ℓ) (mod_cast (Fact.out : Nat.Prime ℓ).ne_zero) Padic.norm_p_lt_one.le
  obtain ⟨τ, t⟩ := F.exists_transport G
  have := τ.exc_apply_apply (s.mem F m) (eval_mem (P' := P) F a).1
  rwa [s.transport t m, (eval_mem F a).2 t, key, key, s.smul k m, Padic.valuation_p, zpow_one] at this

open Split in
theorem exists_level {x : Bool → P.V.K.Sub ι} {U : ℕ → K.Sub ι} {y : Bool → Ω.Sub ι} {Y}
    (lim : ∀ t : Bool × ℕ, Tendsto (fun n => excMod (t.2 + 1) (x t.1) (P.diag (U n))) atTop (𝓝 (excMod (t.2 + 1) (y t.1) Y))) :
    ∃ n : ℕ → ℕ, ∀ b, exc (x b) (P.V.lim fun i => U (n i.1)) = exc (y b) Y := by
  simp only [Power.diag, ValuedPow.diag_apply] at lim
  have term (t : Bool × ℕ) : Termwise 𝒦 fun n => excMod (t.2 + 1) (x t.1) (P.V.lim fun i => U (n i.1)) := by
    obtain ⟨B, _, e⟩ := P.V.exists_lim (x t.1)
    refine .of_uiter (𝒰 := P.inner) (t := fun i n => excMod ((t.2 + 1) * 1) (B i) (U n)) fun n => ?_
    have : HasLim fun i : ℕ × P.J => U (n i.1) := HasLim.comp (K := fun _ => K) U fun i : ℕ × P.J => n i.1
    exact e ▸ ValuedProd.tendsto_excMod_lim P.V (.of_forall fun _ => one_pos) B _ t.2.cast_add_one_pos
  have := slowly_neBot P.free
  have (t : Bool × ℕ) (r : ℕ) := (term t).eventually (Metric.isClosed_closedBall (x := excMod (t.2 + 1) (y t.1) Y) (ε := 1 / (r + 1)))
    ((lim t).eventually_mem (Metric.closedBall_mem_nhds _ r.one_div_pos_of_nat))
  obtain ⟨n, near⟩ := (eventually_countable_forall.2 fun t => eventually_countable_forall.2 (this t)).exists
  have top := tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨n, fun b => tendsto_nhds_unique (((tendsto_excMod_atTop _ _).comp top).congr fun t => ?_) ((tendsto_excMod_atTop (y b) Y).comp top)⟩
  simp only [Metric.mem_closedBall, Prod.forall, Function.comp_apply] at near ⊢
  exact dist_le_zero.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat (near b t))

theorem Seen.excess_leg_act {j : SitedFieldEmbedding P.V.K Ω} {k} (h : Seen P.diag j k) (m : N.field X) {Y} (y : k Y) : exc (j (s.leg F (N.act φ X))) Y = exc (j (s.leg F X)) Y := by
  obtain ⟨A, _, _, i, -, rfl, h⟩ := h
  obtain ⟨Y, rfl⟩ := i.range_apply.1 y
  obtain ⟨x, a, b⟩ : ∃ x : Bool → _, x true = s.leg F (N.act φ X) ∧ x false = s.leg F X := ⟨fun b => cond b _ _, rfl, rfl⟩
  obtain ⟨u, mem, lim⟩ := mem_closure_iff_seq_limit.1 (map_mem_closure (f := fun g (t : Bool × ℕ) => g (x t.1, t.2))
    (t := .range fun Y (t : Bool × ℕ) => excMod (t.2 + 1) (x t.1) (P.diag Y)) (by fun_prop) (h _ Y) fun _ ⟨Y, e⟩ => ⟨Y, e ▸ rfl⟩)
  choose U eq using mem
  obtain rfl := funext eq
  obtain ⟨n, same⟩ := exists_level (x := x) (U := U) (y := fun b => j (x b)) (Y := i Y) (tendsto_pi_nhds.1 lim)
  rw [← a, ← b, ← same, ← same, a, b, excess_leg_act_lim s F m fun k => U (n k)]

end SteinbergForms.Sheets.Closure
