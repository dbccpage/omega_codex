import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.AdaptedBasis
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Defs

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Planes Points Descent Heights.Complete Filter Topology Join
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {I ι κ : Type} [Finite ι] [Finite κ] {T T' : Set Site} {ε θ d : ℝ}

theorem Join.exists_summand_mod {K : Lin} [Tensor K] [ValuedField K] {J : K.Sub ι} {Z} (h : exc (redMod θ J) Z ≤ ε ^ 2) (p : 0 < θ) (e : ε ∈ Set.Ioo 0 1) :
    ∃ D, exc J D ≤ ε ∧ ∀ C, (1 - ε) * excMod ((1 - ε) * θ) D C ≤ exc Z (redMod θ C) := by
  have := ball_le_raiseMod Z; have := raiseMod_le_ball Z; have t := mul_pos e.1 p
  obtain ⟨D, le, l, r⟩ := exists_summand J (raiseMod Z) t.le
  rw [excess_eq_len .., raiseMod_redMod .., len_sup_of_le ‹_›, div_le_iff₀ p] at h
  refine ⟨D, le_of_mul_le_mul_left (by rw [exc, sup_of_le_left le]; linarith) t, fun C => ?_⟩
  rw [excess_eq_len .., raiseMod_redMod .., le_div_iff₀ p, mul_right_comm, mul_excMod _ _ (mul_pos (sub_pos.2 e.2) p), ← len_twist (ε * θ) (lat D) (sub C ⊔ ball _)]
  refine len_mono l ?_
  simp only [Hom.map_sup, twist_sub, twist_ball]; gcongr <;> [simp; linarith]

section
variable {k : Lin} [Tensor k] [Complete k] [IsRich k] {f : SitedFieldEmbedding S.const.lin k} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {K : I → Lin} [∀ i, Tensor (K i)]
  [∀ i, ValuedField (K i)] {P : I → Type} {w : ∀ i, Weight (P i)} {𝒱 : Valued S f 𝒰 K w}

theorem Join.exists_subspace {τ : Target K P T} {J : ∀ i, (K i).Sub Unit} [HasLim J] {A a} (t : 𝒱.stages.Takes τ.reduce (𝒱.lim J) A d) (v : 𝒱.Values A a)
    (o : ∀ i z, On Tᶜ (a i z)) (e : ε ∈ Set.Ioo 0 1) : ∀ᶠ j in 𝒱.l, ∃ D, exc (J j.2) D ≤ ε ∧
      (1 - ε) * (w j.2 fun z => excMod ((1 - ε) * j.1) D (τ.ker j.2 z ⊔ a j.2 z)) ≤ (d + ε) * τ.r j.2 := by
  obtain ⟨Z, r, -, h⟩ := t.out
  filter_upwards [h _ v (fun _ => Point.on _ (o ..)) ε e.1, 𝒱.pos,
    (𝒱.stages.const.exc (𝒱.rep J) r).eventually_le_const (u := ε ^ 2) (by simpa using pow_pos e.1 2)] with j s p l
  refine (exists_summand_mod l p e).imp fun D => .imp_right fun h => le_trans ?_ ((div_le_iff₀ (τ.pos _)).1 s)
  have q := sub_pos.2 e.2
  have le (z) := (h (τ.ker j.2 z ⊔ a j.2 z)).trans (excess_mono₃ le_rfl (Lax.sup_le ..))
  simp only [← Weight.const_mul, pow_unit]
  exact Weight.mono' _ (.of_le (fun _ => mul_nonneg q.le (excMod_nonneg ..)) le (.exc ..)) (.exc ..) le

theorem Join.values_of_le {A : Ω.Sub ι} {a : ∀ i, P i → (K i).Sub ι} {b} (r : 𝒱.stages.value.Rep A b) (t : ∀ i, Tendsto (fun z => rk (a i z)) (w i).ae (𝓝 (rk A)))
    (h : ∀ x, b x ≤ redMod x.1.1 (a x.1.2 x.2) ∨ redMod x.1.1 (a x.1.2 x.2) ≤ b x) : 𝒱.Values A a := by
  have := tendsto_inMean (l := 𝒱.l) (w := (w ·.2)) (f := fun x => rk (a x.1.2 x.2)) (c := rk A) (by simpa only [(tendsto_ae_iff (.rk _)).1 (t _)] using tendsto_const_nhds)
    ⟨_, fun _ => (abs_of_nonneg (rk_nonneg _)).trans_le (rk_le_card _)⟩
  refine 𝒱.stages.value.congr r (Tendsto.congr (fun x => ?_) (by simpa using ((𝒱.stages.value.rk r).sub this).abs))
  rw [← (redMod x.1.1).rk_eq (a _ _)]
  rcases h x with h | h
  · rw [dist_of_le h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (rk_mono h))]
  · rw [dist_comm, dist_of_le h, abs_of_nonneg (sub_nonneg.2 (rk_mono h))]

end

theorem Normal.on_eval (N : Normal S T) {K : Lin} [Tensor K] (f : SitedFieldEmbedding S.const.lin K) {value : Member → K.Sub Unit} (o : ∀ m, On S.sites (value m)) :
    On Tᶜ (N.eval f value) :=
  Class.relPreimage _ (f.on N.on_C) (Class.sigma _ fun a => On.mono (On.image (o _) _) (N.off a).subset_compl_left)

theorem Normal.on_fn (N : Normal S T) : On Tᶜ N.fn := N.on_eval _ S.on_member

namespace Huge.Limit
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Y : Coordinate W} {R : S.Realises Y} {Θ : Integers.Theta L} {ℋ : Huge L S}
  {H : ℝ → ℝ} {φ : Lattices.Lat → ℝ} {v v' : ℝ} {F : FarLegs R Θ H} {𝒦 : Kinds φ} {y : ℕ → Frame ℋ.K ℋ.Q.P × ℋ.K.Mod Unit} {M : DegreeOneModuleWithFarModel F.toCoeff v} (Λ : ℋ.Limit 𝒦 y M)
set_option linter.unusedSectionVars false

theorem values (N : Normal S T) : Λ.valued.Values N.fn fun i z => N.eval (nearEmb S (turnEmb Λ.t S ℋ.f) (Λ.s i)) (((ℋ.Q.turn Λ.t).near (Λ.s i)).value z) := by
  have ty (i) := ((ℋ.generic.twist (.act S (nearTurn Λ.t))).twist (.act S (.of 1 (Λ.s i)))).type_const
  have : HasLim fun i => nearEmb S (turnEmb Λ.t S ℋ.f) (Λ.s i) N.C := let ⟨_, c, o⟩ := exists_on N.C; .of_on c fun _ => SitedFieldEmbedding.on _ o
  have c := Λ.valued.stages.value_const (Λ.const N.C ▸ Λ.valued.rep _)
  have t (i) : Tracks ℋ.surface.g.ae (fun _ => (nearEmb S (turnEmb Λ.t S ℋ.f) (Λ.s i)).compPartialFieldEmb S.const.toLin) ((ℋ.Q.turn Λ.t).near (Λ.s i)).value S.member
      (fun z => (blockOf (((ℋ.Q.turn Λ.t).near (Λ.s i)).value z) N.p N.m).comap .snd ⊓ nearEmb S (turnEmb Λ.t S ℋ.f) (Λ.s i) N.C)
      ((blockOf S.member N.p N.m).comap .snd ⊓ S.const.incl N.C) :=
    .inf (.comap (.sigma fun _ => .copy (.gen _) _) _) (by
      convert Tracks.const (S.const.incl_mem N.C) using 2 <;> first | infer_instance | simp)
  have b := Λ.valued.values_block N.p N.m
  simp only [Λ.value] at b
  have both := values_of_le (Λ.valued.stages.value.inf (Λ.valued.stages.value.comap .snd b) c)
    (fun i => (ty i).tendsto_rk (t i)) fun _ => .inr ((Lax.inf_le ..).trans (inf_le_inf (Lax.comap_le ..) (by simp)))
  exact values_of_le (Λ.valued.stages.value.map .fst both) (fun i => (ty i).tendsto_rk ((t i).map .fst)) fun _ => .inl (Lax.map_le ..)

theorem tendsto_ratio : Tendsto (fun i => 𝒦.r (Λ.k i)) F.𝒰 atTop :=
  (Real.tendsto_sqrt_atTop.comp (Λ.tendsto_r.pos_mul_atTop one_pos (Real.tendsto_exp_atTop.comp F.tendsto))).congr fun i => by
    simp [zero_le_one.trans (𝒦.one_le _)]

theorem tendsto_k : Tendsto Λ.k F.𝒰 atTop := Nat.cofinite_eq_atTop ▸ le_cofinite_iff_eventually_ne.2 fun k =>
  (Λ.tendsto_ratio.eventually_ne_atTop (𝒦.r k)).mono fun _ h e => h (e ▸ rfl)

variable (E : BoundedBasesWithSubsystem ℋ 𝒦 y v') {𝒱 : Ultrafilter I} {u : I → F.I} (t : Tendsto u 𝒱 F.𝒰) (g : ∀ i, E.K.Res.Map Unit (Fin (Λ.n (u i))))

variable (𝒱) in
structure Bases where
  sites : Set Site
  countable : sites.Countable
  subset : M.Y.sites ⊆ sites
  e : I → ℝ
  pos (i) : 0 < e i
  tendsto : Tendsto e 𝒱 (𝓝 0)
  map : I → E.K.Map Unit Unit
  bijective (i) : Function.Bijective (map i)
  on_map (i) : On sites (map i).graph
  adapted : ∀ᶠ i in 𝒱, Adapted ℋ.surface.g E.emb sites (Λ.target.ker (u i)) (E.kernel (Λ.k (u i))) (g i) (e i * Λ.δ (u i)) (e i)
    (Λ.n (u i) * (y (Λ.k (u i))).1.rank) (map i)

include t in
theorem nonempty_bases (valid : ∀ k, (y k).1.Valid) (c : T.Countable) (og : ∀ i, On T (g i).graph)
    (range : ∀ᶠ i in 𝒱, (g i).range ≤ (red (E.Z (Λ.k (u i)))).pow _) : Nonempty (Λ.Bases E 𝒱 g) := by
  have := Unbounded.of_tendsto t
  choose U cU oU using fun k => exists_on (E.basis k).graph
  obtain ⟨T₀, c₀, s₀, s₁, s₂⟩ : ∃ T₀ : Set Site, T₀.Countable ∧ M.Y.sites ⊆ T₀ ∧ T ⊆ T₀ ∧ ∀ k, U k ∪ (y k).1.sites ⊆ T₀ :=
    ⟨_, (M.Y.countable.union c).union (Set.countable_iUnion fun k => (cU k).union (valid k).countable), by tauto_set, by tauto_set,
      fun k _ m => .inr (Set.mem_iUnion_of_mem k m)⟩
  have oφ (k) := On.mono (On.inl (oU k)) (s₂ k)
  have oX (k z) := On.mono (On.inr ((valid k).kernel_on z)) (s₂ k)
  obtain ⟨e, pos, lim, h⟩ := exists_slow_pos (l := 𝒱) (p := fun e i => e < 1 → ∃ a : E.K.Map Unit Unit, Function.Bijective a ∧ Adapted ℋ.surface.g E.emb T₀
    (Λ.target.ker (u i)) (E.kernel (Λ.k (u i))) (g i) (e * Λ.δ (u i)) e (Λ.n (u i) * (y (Λ.k (u i))).1.rank) a) fun e p => by
    filter_upwards [t (Λ.presents (e ^ 3 / 2) (by positivity)), range, t Λ.depth, t (Λ.tendsto_k E.values), t (Λ.tendsto_k E.near),
      t (Λ.unit.eventually_le_const (lt_add_one _)), t (Λ.tendsto_ratio.eventually_ge_atTop ((M.Y.unit + 1) / (e ^ 3 / 2)))] with i ⟨pr⟩ range d values near unit big lt
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at d values near unit big
    have r := one_pos.trans_le (𝒦.one_le (Λ.k (u i))); have ρ := (valid (Λ.k (u i))).rank_pos; have := M.Y.pos
    have key : (M.Y.unit + 1) / 𝒦.r (Λ.k (u i)) ^ 2 ≤ e ^ 3 / 2 * Λ.δ (u i) := by
      grw [← d.1, (div_le_iff₀ (by positivity)).1 big]; field_simp; rfl
    refine exists_adapted pr E.scales s₀ (oφ _) (oX _) range (E.within _) ⟨p, lt⟩ ⟨d.1.trans_lt' (by positivity), d.2⟩ ρ.le ?_ ?_
    · grw [values, ← key, ← this]; simp [div_eq_inv_mul]
    · grw [near, ← key, ← unit]; field_simp; rfl
  obtain ⟨s, inj, new⟩ := Site.exists_new ℕ c₀
  have all (i) : ∃ a : E.K.Map Unit Unit, Function.Bijective a ∧ On (T₀ ∪ .range s) a.graph ∧ ((∃ a : E.K.Map Unit Unit, Function.Bijective a ∧ Adapted ℋ.surface.g E.emb T₀
      (Λ.target.ker (u i)) (E.kernel (Λ.k (u i))) (g i) (e i * Λ.δ (u i)) (e i) (Λ.n (u i) * (y (Λ.k (u i))).1.rank) a) → Adapted ℋ.surface.g E.emb T₀
      (Λ.target.ker (u i)) (E.kernel (Λ.k (u i))) (g i) (e i * Λ.δ (u i)) (e i) (Λ.n (u i) * (y (Λ.k (u i))).1.rank) a) := by
    refine (Classical.em _).elim (fun ⟨a, bij, h⟩ => ?_) fun n => ⟨1, Function.bijective_id, Class.HasMap.one, fun h => (n h).elim⟩
    obtain ⟨π, x, o⟩ := Points.exists_perm_into (U := .range s) c₀ (Set.infinite_of_injective_forall_mem inj fun n => ⟨⟨n, rfl⟩, new n⟩) a.graph
    exact ⟨(perm π).onMap a, (perm π).onMap_bijective bij, by rwa [← Hom.map_graph], fun _ => h.perm x (fun _ => On.mono (Λ.target.on_ker ..) s₀)
      (fun _ => Class.relPreimage _ (oφ _) (E.emb.on (oX ..))) (On.mono (og i) s₁)⟩
  choose a bij o ad using all
  refine ⟨_, c₀.union (Set.countable_range s), s₀.trans Set.subset_union_left, e, pos, lim, a, bij, o, ?_⟩
  filter_upwards [h, lim.eventually_lt_const one_pos] with i h lt
  exact ⟨(ad i (h lt)).near, fun J _ o => (ad i (h lt)).share J fun z => On.mono (o z) (by simp)⟩

end Huge.Limit
end RankTwoForms.Congruence
