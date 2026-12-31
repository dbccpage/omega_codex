import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.Defs
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.GenericPoints
import Gln.GaussianModel.RankTwo.Heights.Poles.SubsystemTarget

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Points Filter Topology

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {𝔭 : Pads S}

def Pads.Spare (𝔭 : Pads S) : Prop := ∃ T ⊆ 𝔭.sites, (𝔭.sites \ T).Infinite ∧ ∀ n, On T (𝔭.kernel n)

theorem Pads.ae_add {P : Type} (w g : Weight P) : (w + g).ae = w.ae ⊔ g.ae := Filter.ext fun _ => Weight.ae_add_iff w g

theorem Pads.exists_values {w g : Weight Q.P} (h : Q.IsGeneric w) (k : Q.IsGeneric g) {T U : Set Site} {A : Ω.Sub Unit} {M : S.const.lin.Sub Unit}
    (c : T.Countable) (s : T ⊆ U) (u : (U \ T).Infinite) (a : On T A) (m : On T M) (l : S.const.incl M ≤ A) :
    ∃ B, Q.Values (w + g) (fnOver S f A) B ∧ ∀ z, On U (B z) ∧ f M ≤ B z ∧ rk (B z) = rk A := by
  have t : TendsToType (w + g).ae (fun _ => (Fun.const K).invOn) Q.value fun m => fnOver S f (S.member m) :=
    fun _ _ p u C c => ae_add w g ▸ (h.type p u C c).sup (k.type p u C c)
  obtain ⟨B, b⟩ := t.exists_values (fnOver_mem S f A)
  have e := fnOver_const S f (S.const.incl_mem M)
  obtain ⟨B, b, o⟩ := t.exists_values_rk b (M := Fun.const K (f M)) (N := ⊤) ⟨_, trivial, rfl⟩ (Class.top _)
    (le_of_eq_of_le (by simpa [fnEmb_apply] using e.symm) ((fnEmb S f).mono l)) le_top c u ((fnEmb S f).on a) (SitedFieldEmbedding.on _ (f.on m)) (Class.top _)
  exact ⟨B, b, fun z => ⟨Set.union_eq_right.2 s ▸ (o z).1, by simpa using (o z).2.1, (o z).2.2.2.trans ((fnEmb S f).rk_eq _)⟩⟩

theorem Pads.exists_at (s : 𝔭.Spare) (w : Q.IsGeneric 𝓢.w) (g : Q.IsGeneric 𝓢.g) (σ : ℝ) (n : ℕ) : ∃ V, 𝔭.At Q 𝓢 σ n V := by
  obtain ⟨T, s, u, o⟩ := s
  obtain ⟨B, b, h⟩ := exists_values (w.twist (.act S (.of 1 σ))) (g.twist _) (M := ⊥) (𝔭.countable.mono s) s u (o n) (Class.bot _) (by simp)
  exact ⟨⟨𝔭.sites, ⊤, B, (𝔭.sys n).rank⟩, ⟨𝔭.countable, Class.top _, fun z => (h z).1, fun z => by simp [sys, h z],
    by simpa [sys] using rk_strictMono (𝔭.lt n)⟩, rfl, rfl, rfl, b⟩

theorem Pads.hullAt_le {w : Weight Q.P} (h : Q.IsGeneric w) {A} {B B' : Q.P → K.Sub Unit} [HasLim B] [HasLim B'] (b : Q.Values w A B) (b' : Q.Values w A B')
    (X : Samp K Q.P) (N) {θ Λ : ℝ} (p : 0 < θ) (l : 0 ≤ Λ) : (X * sampledSystem₂ N B).hullAt w θ Λ ≤ (X * sampledSystem₂ N B').hullAt w θ Λ := by
  obtain ⟨T, c, o⟩ := HasLim.exists_on B; obtain ⟨T', c', o'⟩ := HasLim.exists_on B'; obtain ⟨R, r, n⟩ := exists_on N
  obtain ⟨M, C, U, u, d, m, k, -, rfl⟩ := X.exists_off ((c.union c').union r)
  have := HasLim.of_on u k
  rw [sampledSystem_mul m k (by sites) fun z => by sites [o z], sampledSystem_mul m k (by sites) fun z => by sites [o' z], Samp.hullAt_sampled, Samp.hullAt_sampled]
  refine div_le_div_of_nonneg_right (Poles.lenHull_kernel_le _ le_rfl (le_antisymm ?_ (w.nonneg fun _ => exc_nonneg ..)) p.le l) p.le
  exact (w.mono fun _ => (excess_sup_sup ..).trans (by simp)).trans ((h.mean_excess₂ b' b).trans (excess_self₃ _)).le

theorem Pads.At.hullAt_eq {σ θ Λ : ℝ} {n V s} (a : 𝔭.At Q 𝓢 σ n V) (g : Q.IsGeneric 𝓢.g) (e : 𝔭.sys n = S.prod s) (X : Samp K Q.P) (p : 0 < θ) (l : 0 ≤ Λ) :
    (X * V.toSample₂).hullAt 𝓢.g θ Λ = (X * (Q.near σ).plain s).hullAt 𝓢.g θ Λ := by
  have v := (Q.near σ).evaluates_plain 𝓢.g s
  rw [← e, sys, sysOver_sys, show fnOver S _ ⊤ = Fun.const K ⊤ by simp [fnOver]] at v
  obtain ⟨B, _, b, e⟩ := Sample.evaluates_iff.1 v
  have := HasLim.of_on a.countable a.kernel_on
  have c := a.values.of_le (l' := 𝓢.g.ae) (ae_add .. ▸ le_sup_right)
  rw [← e, Space.toSample₂, a.source]
  exact (hullAt_le (g.twist _) c b X _ p l).antisymm (hullAt_le (g.twist _) b c X _ p l)

variable {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {γ : Weight Q.P} {σ δ : I → ℝ} {V : ValuedProd 𝒰 (fun _ => K) δ} {f' : SitedFieldEmbedding S.const.lin V.K.Res}

variable (Q γ σ V f') in
structure NearLimit : Prop where
  generic : Q.IsGeneric γ
  ranks : Q.KeepsRanks γ
  tendsto : Tendsto σ 𝒰 atTop
  depth (i) : δ i ∈ Set.Ioc 0 1
  emb {ι : Type} [Finite ι] (X : S.const.lin.Sub ι) : f' X = red (V.lim fun i => nearEmb S f (σ i) X)

namespace NearLimit
variable (h : NearLimit Q γ σ V f')
include h

theorem tendsto_block {α : Type} [Finite α] (p : α → Equiv.Perm Site) (g) (C : I → K.Sub _) [HasLim C] :
    Tendsto (fun j : ℝ × I => γ fun z => |excMod j.1 (C j.2) (blockOf ((Q.near (σ j.2)).value z) p g) -
      exc (Fun.const V.K.Res (V.redPoint (ulim 𝒰 C))) (blockOf (fun m => Fun.map f' (S.toFun (S.member m))) p g)|) (Descent.depths 𝒰 (𝓝[>] 0) δ) (𝓝 0) := by
  have := Pads.tendsto_block h.generic h.ranks h.tendsto V (.of_forall fun i => (h.depth i).1) p g C
  simp only [← h.emb, ← Pads.excess_blockOf_eq_ultrafilterLimitMean] at this
  exact this

def valued : Descent.Valued S f' 𝒰 (fun _ => K) fun _ => γ where
  l := Descent.depths 𝒰 (𝓝[>] 0) δ
  index := Descent.tendsto_snd_depths
  pos := Descent.depths_pos eventually_mem_nhdsWithin (.of_forall fun i => (h.depth i).1)
  point := V.redPoint
  surjective Y := let ⟨X, e⟩ := red_surjective Y; (V.surjective X).imp fun _ x => (congrArg (red ·) x).trans e
  test := Descent.tendsto_shallow V
  value i := (Q.near (σ i)).value
  on_value _ _ _ := Q.on_value ..
  rk_value _ _ _ := Q.rk_value ..
  generic := h.tendsto_block

section
variable {ι : Type} [Finite ι] {A : Ω.Sub ι} {a : I → Q.P → K.Sub ι}

theorem tendsto_of_forall {u : I → Q.P → ℝ} {c} (t : ∀ i, Tendsto (u i) γ.ae (𝓝 c)) (b : Bdd fun x : _ × _ => u x.1 x.2 := by fun_prop) :
    Tendsto (fun x => u x.1.2 x.2) (Descent.inMean h.valued.l fun _ => γ) (𝓝 c) :=
  Descent.tendsto_inMean (by simpa only [fun i => (tendsto_ae_iff (b.comp (i, ·))).1 (t i)] using tendsto_const_nhds) (b.comp fun x : Σ _ : ℝ × I, Q.P => (x.1.2, x.2))

theorem values (v : ∀ i, (Q.near (σ i)).Values γ (fnOver S (nearEmb S f (σ i)) A) (a i)) : h.valued.Values A a := by
  have gen (i) := h.generic.twist (.act S (.of 1 (σ i)))
  let Tr {ι : Type} [Finite ι] (A : Ω.Sub ι) (a : I → Q.P → K.Sub ι) :=
    ∀ i, Tracks γ.ae (fun _ => (nearEmb S f (σ i)).compPartialFieldEmb S.const.toLin) (Q.near (σ i)).value S.member (a i) A
  let 𝒱 := h.valued.stages.value
  have near {A A' : Ω.Sub ι} {a a'} (t : Tr A a) (t' : Tr A' a') := h.tendsto_of_forall fun i => (gen i).type_const.tendsto_dist (t i) (t' i)
  have key {ι : Type} [Finite ι] {A : Ω.Sub ι} {a b} (t : Tr A a) (r : 𝒱.Rep A b)
      (l : ∀ x, b x ≤ redMod x.1.1 (a x.1.2 x.2) ∨ redMod x.1.1 (a x.1.2 x.2) ≤ b x) : ∃ a, Tr A a ∧ h.valued.Values A a := by
    refine ⟨a, t, 𝒱.congr r (.congr (fun x => ?_) (by simpa using ((𝒱.rk r).sub (h.tendsto_of_forall fun i => (gen i).type_const.tendsto_rk (t i))).abs))⟩
    rw [← (redMod x.1.1).rk_eq (a _ _)]
    rcases l x with l | l
    · rw [dist_of_le l, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (rk_mono l))]
    · rw [dist_comm, dist_of_le l, abs_of_nonneg (sub_nonneg.2 (rk_mono l))]
  replace v : Tr A a := fun i => (gen i).tracks_iff.2 (v i)
  suffices ∃ a, Tr A a ∧ h.valued.Values A a from this.elim fun _ t =>
    𝒱.congr t.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => (redMod _).toSpec.dist_le ..) (by simpa using near t.1 v))
  refine SubField.adjoin_induction (p := fun A => ∃ a, Tr A a ∧ h.valued.Values A a) (show S.const.adjoin S.member A by rw [S.generate]; trivial)
    (fun C c => ⟨_, fun _ => .const c, ?_⟩) (fun q m => ⟨_, fun _ => .copy (.gen m) q, h.valued.values_member q m⟩)
    (fun _ _ _ _ ⟨_, t, r⟩ ⟨_, t', r'⟩ => key (fun i => (t i).inf (t' i)) (𝒱.inf r r') fun _ => .inr (Lax.inf_le ..))
    (fun m _ _ ⟨_, t, r⟩ => key (fun i => (t i).map m) (𝒱.map m r) fun _ => .inl (Lax.map_le ..))
    (fun m _ _ ⟨_, t, r⟩ => key (fun i => (t i).comap m) (𝒱.comap m r) fun _ => .inr (Lax.comap_le ..)) fun Y _ y l => ⟨a, v, ?_⟩
  · have r := h.valued.rep fun i => nearEmb S f (σ i) (S.const.toLin C)
    rw [show h.valued.lim _ = _ from (h.emb _).symm] at r
    simpa only [S.const.incl_toLin c] using! h.valued.stages.value_const r
  obtain ⟨x, -, r⟩ := 𝒱.exists_rep A
  refine 𝒱.congr r (Metric.tendsto_nhds.2 fun ε e => ?_)
  obtain ⟨n, d⟩ := (Metric.tendsto_nhds.1 l _ (half_pos e)).exists
  obtain ⟨b, t, r'⟩ := y n
  filter_upwards [(𝒱.dist r' r).eventually_lt_const d, (near t v).eventually_lt_const d] with j p q
  rw [Real.dist_0_eq_abs, abs_dist, ← add_halves ε]
  exact (dist_triangle_left ..).trans_lt (add_lt_add p (((redMod _).toSpec.dist_le ..).trans_lt q))

end
end NearLimit

theorem NearLimit.values_pad {t} (h : NearLimit (Q.turn t) 𝓢.g σ V f') (g : Q.IsGeneric 𝓢.g) {n} {W : I → Space K Q.P} (a : ∀ i, 𝔭.At Q 𝓢 (σ i) n (W i)) :
    h.valued.Values (S.act (nearTurn t)⁻¹ (𝔭.kernel n)) fun i => (W i).kernel := h.values fun i => by
  have := (g.values_twist (.act S (.of 1 (σ i)))).1 ((a i).values.of_le (Pads.ae_add .. ▸ le_sup_right))
  refine (h.generic.values_twist (.act S (.of 1 (σ i)))).2 ((g.values_twist (.act S (nearTurn t))).2 ?_)
  rwa [Symmetry.act_emb, Symmetry.act_emb, ← S.act.mul_apply, ← S.act.mul_apply, Member.comm_of_g (nearTurn_g t) (.of ..), inv_mul_cancel_left]

end RankTwoForms.Heights.Complete
