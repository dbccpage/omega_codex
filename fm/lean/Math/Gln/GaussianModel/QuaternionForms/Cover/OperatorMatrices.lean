import Gln.GaussianModel.QuaternionForms.Cover.FixedField
import Gln.GaussianModel.QuaternionForms.Rings.Action.Main

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology Covering Label

variable {F L N D D' : Type} [VField F] [VField L] [VField N] {φ : F →ᵥ L}
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']
  {S : Scaling F D} {S' : Scaling L D'} {π : ScaledHom D' D}

theorem Covering.exists_act_of_dense [VComplete F] {j : N →ᵥ L} (d : j.Dense) (τ : Act N F) (h : ∀ s a, rks s (τ a) = rks s a) :
    ∃ A : Act L F, (∀ a, A (j a) = τ a) ∧ ∀ s a, rks s (A a) = rks s a := by
  have zero {α : Type} {l : Filter α} {a b : α → N} {x} (p : TendstoM (fun n => j (a n)) l x) (q : TendstoM (fun n => j (b n)) l x) :
      TendstoM (fun n => τ (a n) - τ (b n)) l 0 := fun s => by simpa only [sub_self, sub_zero, ← map_sub, h, j.rks_map] using p.sub q s
  choose a l using d.exists_tendstoM
  choose f t using fun x => exists_tendstoM (l := atTop) (f := fun n => τ (a x n)) (zero ((l x).comp tendsto_fst) ((l x).comp tendsto_snd))
  have k {x y} (b : ℕ → N) (p : TendstoM (fun n => j (b n)) atTop x) (q : TendstoM (fun n => τ (b n)) atTop y) : f x = y :=
    sub_eq_zero.1 (((t x).sub q).unique (zero (l x) p))
  refine ⟨.of τ f (fun x y => k (fun n => a x n + a y n) (by simpa using (l x).add (l y)) (by simpa using (t x).add (t y)))
    (fun x y => k (fun n => a x n * a y n) (by simpa using (l x).mul (l y)) (by simpa using (t x).mul (t y)))
    fun g e x => k (fun n => g • a x n) (by simpa using (l x).smul g) (by simpa [Act.smul_eq_iff.1 e] using (t x).smul g),
    fun b => k (fun _ => b) tendstoM_const tendstoM_const, fun s x => tendsto_nhds_unique ((t x).rks s) (by simpa [h] using (l x).rks s)⟩

theorem Scaling.Covers.exists_direct (c : S'.Covers S φ π) : ∃ A : Act (Hat L) (HyperfilterUltrapower F), (∀ s a, rks s (A a) = rks s a) ∧
    ∀ a, a ⫫ A → A (c.hatMap a) = Hat.incl F a := by
  obtain ⟨N, _, i, j, ρ, σ, p, e, o, -, d, q, -⟩ := c.exists_dense
  obtain ⟨u, h⟩ := c.exists_pure
  let k := (Hat.incl L).comp j
  let Φ := Ultra.map (hyperfilter ℕ) fun _ => φ
  have int {a : N} (z : a ⫫ u) : h.limit.Integrand fun g => k (ρ g⁻¹ a) :=
    ⟨(k.toOpHom.continuous.comp ((ρ.continuous a).comp continuous_inv)).stronglyMeasurable, (h.limit_apart z.symm).symm.of (by simp +contextual [funext_iff, ← map_smul])⟩
  obtain ⟨τ, -, -, val, all⟩ := Act.exists_of_partial (fun a => h.limit.directIntegral₂ fun g => k (ρ g⁻¹ a)) (apart_unit (z := u))
    (fun g z a p => by
      rw [(int p).smul_directIntegral]; congr 1
      · ext V; rw [Label.smul_apply, h.limit_apply, ← Lim.map_smul]; exact congrArg (fun u : ℕ → Label L _ => ulim (hyperfilter ℕ) (u · V)) z.symm
      · ext; simp)
    (fun _ _ p q => by simpa using (int p).directIntegral_add (int q)) fun _ _ p q => by simpa using (int p).directIntegral_mul (int q)
  have law s a : rks s (τ a) = rks s a := by
    obtain ⟨g, z, r⟩ := all a
    have (g) (b : N) : rks s (ρ g b) = rks s b := ValuedFieldHom.rks_map ⟨ρ g, o.v_apply g⟩
    rw [r, rks_directIntegral h.v_limit (int z)]; simp [this]
  have base {a} (z : i a ⫫ u) : (h.limit.directIntegral₂ fun g => k (ρ g⁻¹ (i a))) = Φ (Hat.incl F a) := by
    have : ∀ g, ρ g (i a) = i a := (o.fixes · a)
    simp only [this]; rw [directIntegral_const (k.apart (h.limit_apart z.symm).symm)]; simp [k, q, Φ]
  have cont : Continuous τ := AddMonoidHomClass.continuous_of_bound τ 1 fun a =>
    (tendsto_nhds_unique (tendsto_rks_atTop (τ a)) (by simpa [law] using tendsto_rks_atTop a)).le
  have mem a : τ a ∈ range Φ := by
    refine (c.galois.dense_compositum o σ.toOpHom (fun x => ⟨Hat.of F x, j.toOpHom.injective (by simp [p, q])⟩)
      fun g z => c.faithful g fun x => σ.toOpHom.injective ((e ..).symm.trans (z x))).induction
        (fun _ m => AddSubgroup.closure_induction (p := fun a _ => τ a ∈ Φ.toRingHom.range) (forall_mem_range.2 (Prod.forall.2 fun a b => ?_))
          (by rw [map_zero]; exact zero_mem _) (fun _ _ _ _ => by rw [map_add]; exact add_mem) (fun _ _ => by rw [map_neg]; exact neg_mem) m)
        (Φ.isometry.isClosedEmbedding.isClosed_range.preimage cont) a
    change τ (σ a * i b) ∈ Φ.toRingHom.range
    rw [map_mul]
    refine mul_mem ?_ ?_
    · obtain ⟨g, z, r⟩ := all (σ a)
      rw [← map_smul σ] at z r
      replace z := σ.toOpHom.apart_iff.1 z
      choose y w using fun n => (h.normal n).directIntegral_mem_range c.galois (z.symm.apply n).symm
      refine ⟨ulim _ y, (Ultra.map_ultralimit _ y).trans ((congrArg _ (funext w)).trans ?_)⟩
      rw [r, (h.tight_and_ulim_directIntegral (c.action.integrand_conj (z.symm.apply 0).symm).1 (z.of (by simp +contextual [funext_iff, ← map_smul]))).2]
      simp only [e, k, ValuedFieldHom.comp_apply, p, Hat.incl_of]
    · obtain ⟨g, z, r⟩ := all (i b)
      rw [← map_smul i] at z r
      exact ⟨_, (r.trans (base z)).symm⟩
  choose f w using mem
  have inj : Injective Φ := Φ.toOpHom.injective
  obtain ⟨A, x, l⟩ := exists_act_of_dense d (.of τ f (fun _ _ => inj (by simp [w])) (fun _ _ => inj (by simp [w]))
    fun g z _ => inj (by simp [w, Act.smul_eq_iff.1 z])) fun s a => by rw [← Φ.rks_map, Act.coe_of, w, law]
  have : (A.comp c.hatMap.toNHom.toAct).Agrees (Hat.incl F).toNHom.toAct := Act.agrees_of_apart (u, τ) fun a z => inj <| by
    obtain ⟨z, z'⟩ := apart_prod.1 (i.apart z)
    simpa [← q, x, w] using (val _ z z').trans (base z)
  exact ⟨A, l, fun a z => this.apply_hom z NHom.toAct_apart.symm⟩

end QuaternionForms
