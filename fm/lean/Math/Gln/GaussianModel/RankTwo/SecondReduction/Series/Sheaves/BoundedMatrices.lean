import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.BoundedKernel
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.BoundedSubspaceField
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.GeneralSections
import Gln.GaussianModel.RankTwo.Planes.Basic
import Gln.GaussianModel.RankTwo.Planes.Matrices.Size

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations hiding red
open GaussianFoundations.Galois Maass Lin.Sub Filter Topology Real ValuedField Square
open GaussianFoundations.Graphs (excessUpToDepth)
open Lin.Map (ofMat)

variable {τ : Scale} {L : Lin} [World L] {ι μ ν : Type} [Finite ι] [Finite μ] [Finite ν] {θ : ℝ}

theorem ht_ofMat_comp_le {a : L.Map μ ι} (f : Mat ι ν) (b : Bdl a.graph) : ht ((ofMat f).comp a).graph ≤ ht a.graph := by
  refine (congrArg ht (le_antisymm (fun v m => ?_) (map_le_iff.2 fun v => ?_))).trans_le (ht_map_le (.prod 1 f) b)
  · exact Lin.Sub.mem_map.2 ⟨_, Lin.Map.rel_graph (x := fun i => v (.inl i)).2 rfl, by simpa [Lin.Map.mem_graph, funext_iff] using m⟩
  · simp +contextual [Lin.Map.mem_graph]

theorem ht_copair_le {a : L.Map μ ν} {c : L.Map ι ν} (b : Bdl a.graph) (b' : Bdl c.graph) : ht (a.copair (-c)).graph ≤ ht a.graph + ht c.graph := by
  rw [show a.copair (-c) = (ofMat (.fst - .snd)).comp (a.prod c) by ext; simp [sub_eq_add_neg]]
  grw [ht_ofMat_comp_le _ (Class.HasMap.prod b b'), Lin.Map.graph_prod, relProd, ht_inf_le (Bdl.comap b) (Bdl.comap b'), ht_comap_le _ b, ht_comap_le _ b']

variable [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {κ : ℕ → Type} [∀ n, Finite (κ n)]

namespace Probes
variable (P : Probes Q) (a : ∀ n, L.Map μ (κ n)) (c : ∀ n, L.Map ι (κ n))

structure IsMatrix : Prop where
  bdl (n) : Bdl (a n).graph
  ht_le : ∃ H, ∀ n, ht (a n).graph ≤ H
  range_le (n) : (a n).range ≤ ((P.F n).T P.w).pow _

structure IsBasis : Prop extends P.IsMatrix c where
  card (n) : Nat.card (κ n) = Nat.card ι * P.k n
  general (n : ℕ) (t v θ) : 0 ≤ θ → (Nat.card ι - 1 / (n + 1)) * θ ≤ excessUpToDepth (c n).range ((P.J n t).pow _) v θ

theorem excess_pow_T_pow_J_eq_card {n} (e : Nat.card ν = Nat.card ι * P.k n) (t) : exc (((P.F n).T P.w).pow ν) ((P.J n t).pow ν) = Nat.card ι := by
  simp [e, mul_assoc, P.mul_excess_T_J_eq_one]

theorem exists_basis [HasCopies L] [HasGeneral L] (V : L.Div) [Minkowski V] (p : 0 ≤ V) (e : ∀ n, Nat.card (κ n) = Nat.card ι * P.k n) {A : Set Site}
    (k : A.Countable) (d : ∀ n, Disjoint A (P.F n).sites) :
    ∃ c : ∀ n, L.Map ι (κ n), P.IsBasis c ∧ ∀ n, On Aᶜ (c n).graph ∧ Neutral (c n).graph ∧ Function.Injective (c n) := by
  have t (n) := Neutral.pow (κ := κ n) ((P.F n).neutral_T P.w)
  choose c o l i h g using fun n : ℕ => exists_generators (x := 0) (ε := 1 / (n + 1)) (J := fun t => (P.J n t).pow (κ n)) p (t n).1 le_rfl
    (by simpa using slopesGe_neutral (t n) ⊥) (by have := P.continuous_J n; fun_prop) (by positivity) k
    (Class.pow _ (On.compl (by simp) (d n))) (fun t => Class.pow _ (On.compl (P.on_J n t) (d n))) ι (fun t => (P.excess_pow_T_pow_J_eq_card (e n) t).le)
    ((P.excess_pow_T_pow_J_eq_card (e n) 0).ge.trans (excess_le_rk₂ ..))
  simp only [zero_mul] at h
  refine ⟨c, ⟨⟨fun n => (i n).bdl, ⟨0, h⟩, l⟩, e, fun n t v θ p => ?_⟩, fun n => ⟨o n, neutral_iff_le.2 ⟨(i n).bdl, h n⟩,
    (c n).injective_iff.2 ((relPreimage_bot _).trans (i n).kernel)⟩⟩
  have := g n t v θ (by simp) p
  rw [(GaussianFoundations.Crossings.Clean.of_le (pow_mono inf_le_right : (P.J n t).pow _ ≤ _)).symm.excessUpToDepth_eq_of_clean p, P.excess_pow_T_pow_J_eq_card (e n)] at this; linarith

variable {P a c}

theorem IsMatrix.copair (x : P.IsMatrix a) (y : P.IsMatrix c) : P.IsMatrix fun n => (a n).copair (-c n) where
  bdl n := Class.HasMap.copair (x.bdl n) (Class.HasMap.neg (y.bdl n))
  ht_le := let ⟨_, h⟩ := x.ht_le; let ⟨_, k⟩ := y.ht_le; ⟨_, fun n => (ht_copair_le (x.bdl n) (y.bdl n)).trans (add_le_add (h n) (k n))⟩
  range_le n := range_copair (a n) (c n) ▸ sup_le (x.range_le n) (y.range_le n)

theorem IsBasis.translate (y : P.IsBasis c) (s) : (P.translate s).IsBasis c :=
  ⟨⟨y.bdl, y.ht_le, y.range_le⟩, y.card, fun n t => P.translate_J n s t ▸ y.general n _⟩

end Probes

namespace HugePrime
variable [Q.Crossings] {W : AllFields τ L} (Φ : HugePrime Q W) {P : Probes Q} {a : ∀ n, L.Map μ (κ n)} {c : ∀ n, L.Map ι (κ n)}

variable (P) in
abbrev modulus (n : ℕ) (u : Posn) (θ : ℝ) : Φ.K.Mod ι := sub ((Φ.far (P.J n) u).pow ι) ⊔ ball θ

variable (P) in
theorem tendsto_len_modulus (H : L.Sub ι) (n u) (p : 0 < θ) : Tendsto (fun i =>
    excessUpToDepth H ((P.J n (u + (Φ.p i).frob)).pow ι) (Φ.v i) (θ * (Q.unit (Φ.p i, Φ.v i) / Φ.unit)) / (Q.unit (Φ.p i, Φ.v i) / Φ.unit)) Φ.𝒰
      (𝓝 (len (lat (Φ.old H)) (Φ.modulus P n u θ))) := by
  have q := Φ.unit_pos; have := Φ.hasLim (P.isFn n) u
  have := (Φ.tendsto_reductionRankModulo (fun _ => H) (fun i => (P.J n (u + (Φ.p i).frob)).pow ι) (div_pos p q)).const_mul θ
  rw [mul_div_cancel₀ _ q.ne', mul_excMod _ _ p, Φ.limit.lim_pow] at this
  exact this.congr fun i => by rw [reductionRankModulo, div_mul_comm θ, mul_comm _ θ]; field_simp

theorem eventually_away {x : ℝ} (p : 0 ≤ x) : ∀ᶠ i in Φ.𝒰, Away (x • W.infty) (Φ.v i) := by
  filter_upwards [Φ.eventually_unit, Φ.tendsto_unit.eventually (lt_mem_nhds Φ.unit_pos)] with i a b
  exact .of_ord (P := Planes.power W (Φ.p i) 1) (W.infty_inf_of_le_prime (Planes.power_nonneg zero_le_one) (Planes.power_le zero_le_one)) ((div_pos_iff_of_pos_left a).1 b) p

theorem limMod_le_of_len {M N : ℕ → Φ.K.Mod ι} {C : ℝ} (l : ∀ n, ball θ ≤ N n) (h : ∀ᶠ n : ℕ in atTop, len (ball 0 ⊓ M n) (N n) ≤ C * (1 / (n + 1))) :
    Φ.pow.limMod M ≤ Φ.pow.limMod N := (Φ.pow.limMod_le_iff scale_one).2 fun _ _ => .mono_left (squeeze_zero' (by simp) (h.mono fun n h => by
      rw [div_one, inf_comm]; exact (len_mono_right _ le_sup_left ((within_ball inf_le_left θ).trans_le (l n))).trans h)
    (mul_zero C ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)) Nat.hyperfilter_le_atTop

variable (y : P.IsBasis c)
include y

theorem excess_far_J_le_card {n} {H : L.Sub (κ n)} (l : H ≤ ((P.F n).T P.w).pow _) (u) : exc (Φ.old H) ((Φ.far (P.J n) u).pow _) ≤ Nat.card ι := by
  have := Φ.hasLim (P.isFn n) u
  rw [← Φ.far_pow (P.isFn n)]; exact Φ.limit.excess_lim_le₂ (.of_forall fun _ => by grw [l, P.excess_pow_T_pow_J_eq_card (y.card n)])

theorem le_len_basis (n : ℕ) (u) (p : 0 < θ) : (Nat.card ι - 1 / (n + 1)) * θ ≤ len (lat (Φ.old (c n).range)) (Φ.modulus P n u θ) :=
  ge_of_tendsto (Φ.tendsto_len_modulus P _ n u p) <| Φ.eventually_unit.mono fun i q => by
    have := Φ.unit_pos; rw [le_div_iff₀ (by positivity), mul_assoc]; exact y.general _ _ _ _ (by positivity)

theorem transversal_copair (l : ∀ n, (a n).range ≤ ((P.F n).T P.w).pow _) (n : ℕ) : Φ.Transversal (1 / (n + 1)) ((a n).copair (-c n)).range (P.J n) := by
  intro u θ p
  have := Φ.le_len_basis y n u p
  rw [← mul_excMod _ _ p, mul_comm, mul_le_mul_iff_right₀ p] at this
  grw [range_copair, Φ.excess_far_J_le_card y (sup_le (l n) (y.range_le n)), ← le_sup_right, ← this]; simp

variable (x : P.IsMatrix a)
include x

theorem lat_lim_fraction (u) (p : 0 < θ) : lat (Φ.pow.lim fun n => Φ.far (fun t => fraction (a n) (c n) ((P.J n t).pow _)) u) ⊔ ball θ =
    Φ.pow.limMod fun n => (Φ.baseSubspaceEmb.onMap ((a n).copair (-c n))).submodulePreimage (Φ.modulus P n u θ) := by
  have f (n) := far_preimage (Φ := Φ) (A := fun t => (P.J n t).pow _) (by have := P.isFn n; is_fn) ((a n).copair (-c n)) u
  simp only [fraction, f, Φ.far_pow (P.isFn _)]
  rw [← Φ.pow.limMod_lat scale_one, ← limMod_sup_ball (fun _ => lat_le_ball _) p.le]
  refine le_antisymm (Φ.pow.limMod_mono scale_one (.of_forall fun n => inf_le_of_left_le ((sup_le_sup_right (lat_le_sub _) _).trans
    (le_preact ((Φ.act_baseSubspaceEmb_ball _).trans_le (lat_le_ball _)) _ θ)))) (Φ.limMod_le_of_len (C := θ) (fun _ => le_sup_right) (.of_forall fun n => ?_))
  have t := Φ.transversal_copair y x.range_le n u θ p
  generalize (a n).copair (-c n) = b at t
  have e : Φ.old b.range = (Φ.baseSubspaceEmb.onMap b).range := by simp [← baseSubspaceEmb_apply]
  grw [len_preact_preimage (e ▸ Φ.act_baseSubspaceEmb_ball b) _ p, ← e, t, add_sub_cancel_left]

variable [Q.Interpolation] [HasCopies L]

theorem exact_fraction (s) : Φ.Exact fun u => lat (Φ.pow.lim fun n => Φ.far (fun t => fraction (a n) (c n) ((P.J n t).pow _)) (u + s)) := by
  obtain ⟨S, k, o⟩ := exists_on_family fun n => ((a n).copair (-c n)).graph
  obtain ⟨b, ⟨H, h⟩, r⟩ := x.copair y.toIsMatrix
  refine ⟨S ∪ ⋃ n, (P.F n).sites, _, k.union (Set.countable_iUnion fun n => (P.F n).countable), .preimage (N := Nat.card ι + 1) (P.translate s)
    (fun n => ⟨Set.subset_union_of_subset_right (Set.subset_iUnion (fun n => (P.F n).sites) n) _, On.inl (o n)⟩) (by positivity)
    (fun n => by simp [y.card, add_mul]) (fun n => ⟨b n, h n, r n⟩) fun δ d => ?_, fun u _ => ?_⟩
  · exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds d)).mono fun n l u θ p =>
      (Φ.transversal_copair (y.translate s) x.range_le n u θ p).trans (by gcongr)
  · simp only [Φ.pow.limMod_lat scale_one, P.translate_J, ← far_add_const, fraction]

theorem bounded_fraction (u) : Φ.bounded (Φ.pow.lim fun n => Φ.far (fun t => fraction (a n) (c n) ((P.J n t).pow _)) u) := by
  refine bounded_of_exact (X := fun n => Φ.far _) (fun n u => ?_) (Φ.exact_fraction y x) u
  simp only [fraction]
  rw [far_preimage (by have := P.isFn n; is_fn), Φ.far_pow (P.isFn n)]
  exact Class.HasMap.preimage (P := Φ.plain.toClass) (show Φ.plain _ by rw [← Hom.map_graph]; exact Φ.plain_baseSubspace _)
    (Class.pow _ (by simpa only [P.tr_J] using Φ.plain_tr (P.J_mem n 0) u))

theorem modOver_preact (u) (p : 0 < θ) (v : IsValued Φ.bounded) :
    ModOver Φ.bounded (Φ.pow.limMod fun n => (Φ.baseSubspaceEmb.onMap (a n)).submodulePreimage (Φ.modulus P n u θ)) := by
  have := Class.inf _ (Class.comap (f := .inl) _ (Class.sup _ (ModOver.lat (Φ.bounded_fraction y x u)) (v.modOver_ball θ))) ModOver.ball_zero
  rw [Φ.lat_lim_fraction y x u p, ← Φ.pow.limMod_comap (s := θ) scale_one _ (.of_forall fun n => by
    rw [mul_one]; exact le_sup_right.trans (le_preact ((Φ.act_baseSubspaceEmb_ball _).trans_le (lat_le_ball _)) _ θ))] at this
  convert this using 3; ext; simp [mem_preact]

end HugePrime
end RankTwoForms.Integers
