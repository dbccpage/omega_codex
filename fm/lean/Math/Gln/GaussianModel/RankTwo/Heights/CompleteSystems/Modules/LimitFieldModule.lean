import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.EventualLattices
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.SmallerDepthRelations

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Points Descent Filter Topology MeasureTheory Set

theorem tendsto_div_depths {I : Type} {𝒰 : Ultrafilter I} {a δ : I → ℝ} (h : Tendsto (fun i => a i / δ i) 𝒰 (𝓝 0)) :
    Tendsto (fun j => a j.2 / j.1) (depths 𝒰 (𝓝[>] 0) δ) (𝓝 0) :=
  tendsto_depths (.of_forall fun t => by simpa [div_div, mul_comm] using h.div_const t) tendsto_const_nhds

variable {Ω K : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {𝓕 : Frames 𝓢} [Counted 𝓢] {𝔟 : Boxes Q 𝓕} {φ : Lattices.Lat → ℝ} {v μ : ℝ} {θ₀ ε : ℕ → ℝ}
  {cheap : ℕ → ℝ → ℝ → ℝ → (ℕ → K.Sub (Unit ⊕ Unit)) → Prop} (c : Choice 𝔟.toPads Q 𝓕 φ v θ₀ cheap) {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)]
  {k : I → ℕ} {δ : I → ℝ} {V : ValuedProd 𝒰 (fun _ => K) δ} {f' : SitedFieldEmbedding S.const.lin V.K.Res} {y : ℕ → Frame K Q.P × K.Mod Unit}

theorem plain_turn (t σ) (s : Multiset Member) : ((Q.turn t).near σ).plain (s.map (· * (nearTurn t)⁻¹)) = (Q.near σ).plain s := by
  simp only [Sample.plain_twist, Multiset.map_map]
  congr! 2; ext : 1 <;> simp [funext_iff, mul_right_comm]

theorem Choice.exists_presented {Θ : ℕ → ℝ} {g : Equiv.Perm Site} {m n : ℕ → ℕ} {M : ℕ → Space K Q.P} {t} (h : NearLimit (Q.turn t) 𝓢.g (fun i => c.r (k i) ^ 2) V f') (gauss : Q.IsGeneric 𝓢.g)
    (pos : ∀ i, 0 < Θ i) (tε : Tendsto ε atTop (𝓝 0)) (tm : Tendsto m atTop atTop)
    (valid : ∀ k, 0 ≤ ε k ∧ (M k).Valid ∧ (M k).source = ⊤ ∧ Disjoint (g '' 𝔟.sites) (M k).sites)
    (stage : ∀ᶠ k in atTop, (y k).1.Valid ∧
      Based 𝓢.g (g '' 𝔟.sites) (fun i => (c.V k i).move g) (fun i => perm g (c.Ψ k i)) (c.Λ k · * c.r k ^ 2) (m k) (c.μ k * c.r k ^ 2) (c.θ k) (ε k)
        (y k).1 (y k).2 (n k) (M k) ∧ c.Bounded Θ k (m k) (ε k) (c.r k ^ 2 * (y k).1.κ * (M k).rank) (M k).rank (M k).toSample₂)
    (tk : Tendsto k 𝒰 atTop) (tμ : Tendsto (c.μ <| k ·) 𝒰 (𝓝 μ)) (mem : μ ∈ Ioc 0 2) (le : ∀ i, δ i ≤ c.θ (k i))
    (error : Tendsto (fun i => ε (k i) * c.θ (k i) / δ i) 𝒰 (𝓝 0)) (deep : Tendsto (fun i => 𝔟.θ (k i) / δ i) 𝒰 (𝓝 0)) :
    ∃ (Y : Presented V.K.Res S) (l : IsLimit Y (M <| k ·)) (p : h.valued.stages.Presents l.target.reduce Y), Y.HasDegree f' 1 ∧ p.meaning.Generates ∧
      p.meaning.HasHull μ μ ∧ Y.unit = μ⁻¹ ∧ Tendsto (fun i => c.r (k i) ^ 2 * (y (k i)).1.κ * (M (k i)).rank) 𝒰 (𝓝 μ⁻¹) ∧ Disjoint (g '' 𝔟.sites) Y.sites ∧
        ∀ n, Y.rel n = (red (V.lim fun i => perm g (c.Ψ (k i) n))).relImage ⊥ ∧ On (g '' 𝔟.sites ∪ Y.sites) (Y.rel n) := by
  obtain ⟨U, cU, o⟩ := exists_lies_family fun p : ℕ × ℕ => sub (perm g (c.Ψ p.1 p.2))
  obtain ⟨T, cT, d, sub, on⟩ : ∃ T : Set Site, T.Countable ∧ Disjoint (g '' 𝔟.sites) T ∧ (∀ k, (M k).sites ⊆ T) ∧ ∀ k n, On (g '' 𝔟.sites ∪ T) (perm g (c.Ψ k n)) :=
    ⟨(U ∪ ⋃ k, (M k).sites) \ g '' 𝔟.sites, (cU.union (countable_iUnion fun k => (valid k).2.1.countable)).mono sdiff_subset, disjoint_sdiff_right,
      fun k s m => ⟨.inr (mem_iUnion.2 ⟨k, m⟩), disjoint_right.1 (valid k).2.2.2 m⟩, fun k n => On.mono (lies_sub.1 (o (k, n))) (by grind)⟩
  have lim (n) : HasLim fun i => perm g (c.Ψ (k i) n) := .of_on ((𝔟.countable.image g).union cT) fun _ => on ..
  have u0 := inv_pos.2 mem.1
  have r0 (n) : 0 < (𝔟.sys n).rank := (c.pads 0 n).rank ▸ (c.pads 0 n).rank_pos
  have one i : (nearTurn t)⁻¹.scale i = 1 := by simp
  let Y : Presented V.K.Res S := ⟨⟨T, cT, fun _ => ⊤, fun n => perm g (S.act (nearTurn t)⁻¹ (𝔟.kernel n)), fun n => ⟨Class.top _, On.compl (On.image (SitedFieldEmbedding.on _ (𝔟.on n)) g) d.symm⟩,
    fun n => 𝔟.bound n / 𝔟.price n * (𝔟.sys n).rank⟩, ⊤, Class.top _, μ⁻¹, u0, fun n => (red (V.lim fun i => perm g (c.Ψ (k i) n))).relImage ⊥⟩
  have l : IsLimit Y (M <| k ·) := ⟨rfl, fun _ => (valid _).2.1, fun _ => (valid _).2.2.1, fun _ => sub _⟩
  have eq (n) : sys ⊤ (Y.kernel n) = (S.act (nearTurn t)⁻¹).sysMap (𝔟.sys n) := by simpa [Pads.sys] using! sys_perm g ⊤ (S.act (nearTurn t)⁻¹ (𝔟.kernel n))
  have unit : Tendsto (fun i => c.r (k i) ^ 2 * (y (k i)).1.κ * (M (k i)).rank) 𝒰 (𝓝 μ⁻¹) := by
    have := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using tε.const_add 1) (stage.mono fun _ h => h.2.1.unit.1) (stage.mono fun _ h => h.2.1.unit.2)
    rw [← one_div]
    exact ((this.comp tk).div tμ mem.1.ne').congr' ((tμ.eventually_ne mem.1.ne').mono fun i n => by simp [field])
  have tk := tk.comp h.valued.index; have tε := tε.comp tk; have tθ := c.tendsto.comp tk; have tu := unit.comp h.valued.index
  have error : Tendsto _ h.valued.l _ := tendsto_div_depths error
  have depth : ∀ᶠ j in h.valued.l, 0 < j.1 ∧ j.1 ≤ c.θ (k j.2) := h.valued.pos.and <| eventually_depths.2 <| by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t m using .of_forall fun i => (mul_le_of_le_one_left (h.depth i).1.le m.2.le).trans (le i)
  have bound (n) := (((tε.mul_const (𝔟.price n)).const_add (𝔟.bound n)).mul tu).mul_const (𝔟.sys n).rank
  simp only [zero_mul, add_zero, Function.comp_apply] at bound
  have takes (n) : h.valued.stages.Takes l.target.reduce (Y.rel n) (Y.kernel n) (Y.err n) ∧ exc ⊤ (Y.rel n) ≤ 𝔟.bound n * μ⁻¹ * (𝔟.sys n).rank := by
    have p0 := 𝔟.pos n
    refine l.takes h.valued (a := fun i z => perm g ((c.V (k i) n).kernel z)) (h.valued.stages.const.relImage (h.valued.rep _) h.valued.stages.const.bot)
      (by simpa [Valued.Values] using h.valued.stages.value.perm g (h.values_pad gauss fun i => c.pads (k i) n)) (Y.off n).2
      (fun i z => On.compl (On.image ((c.pads (k i) n).sites ▸ (c.pads _ n).kernel_on z) g) d.symm) fun η e => ?_
    have total := (((tendsto_const_nhds (x := Θ n)).div (tθ.const_sub (Θ n)) (by simpa using (pos n).ne')).mul (bound n)).add
      (error.mul (((tu.const_mul (2 * 𝔟.price n)).mul_const (𝔟.sys n).rank).const_add 1))
    simp only [sub_zero, div_self (pos n).ne', one_mul, zero_mul, add_zero, Function.comp_apply, Pi.div_apply] at total
    have share := total.div (tu.const_mul (𝔟.price n)) (mul_pos p0 u0).ne'
    rw [show 𝔟.bound n * μ⁻¹ * (𝔟.sys n).rank / (𝔟.price n * μ⁻¹) = Y.err n by have := mem.1; simp only [Y]; field_simp] at share
    filter_upwards [tk.eventually (stage.and (tm.eventually_gt_atTop n)), depth, tθ.eventually (gt_mem_nhds (pos n)), error.eventually (ge_mem_nhds (half_pos e)),
      total.eventually (ge_mem_nhds (lt_add_of_pos_right _ e)), share.eventually (ge_mem_nhds (lt_add_of_pos_right _ e))] with j ⟨⟨x, s, b⟩, lt⟩ ⟨p, q⟩ o small total share
    simp only [Function.comp_apply, Pi.div_apply] at x s b lt o share
    generalize k j.2 = i at *
    have a := c.pads i n; have ⟨Λ₁, Λ₂⟩ := c.price i n; have := p0.trans_le Λ₁; have := x.κ_pos; have := c.r_pos i; have ρ0 := s.rank_pos
    have := sub_pos.2 o; have := pos n; have := r0 n; have := (valid i).1; have := (c.θ_mem i).1
    obtain ⟨Z, near, cost⟩ := (s.rel n lt).layer (valid_move g a.1) s.1 (by simpa [a.sites] using s.disjoint) (by simp [a.source]) s.source p q o (by positivity)
    have up := (Samp.hullAt_mono _ 𝓢.g le_rfl (by rw [mul_div_cancel_right₀ _ ρ0.ne', mul_assoc]; gcongr : c.Λ i n * c.r i ^ 2 * (y i).1.κ ≤ _)).trans (b.pad n lt)
    have z0 : 0 ≤ 𝓢.g fun z => exc Z (redMod j.1 ((M i).kernel z) ⊔ redMod j.1 (perm g ((c.V i n).kernel z))) := 𝓢.g.nonneg fun _ => exc_nonneg ..
    simp only [samp_move_eq_of_valid g a.1, Space.move_kernel, Space.move_rank, a.rank] at cost
    refine ⟨Z, by linarith, ?_⟩
    generalize (𝓢.g fun z => exc Z _) = σ at *
    grw [up] at cost; nth_grw 2 [Λ₂] at cost; grw [← Λ₁] at cost
    refine ⟨by linarith [(by positivity : 0 ≤ 𝔟.price n * c.r i ^ 2 * (y i).1.κ * σ)], le_trans ((le_div_iff₀ (by positivity)).2 ?_) share⟩
    rw [← mul_assoc (𝔟.price n), mul_left_comm, div_mul_cancel₀ _ ρ0.ne']; linarith [exc_nonneg ⊤ Z]
  have p := Valued.presents (l.source_eq h.valued) rfl fun n => ⟨le_top, (takes n).1⟩
  have err {n η} (h : 𝔟.bound n ≤ η * 𝔟.price n) : Y.err n ≤ η * (𝔟.sys n).rank := mul_le_mul_of_nonneg_right ((div_le_iff₀ (𝔟.pos n)).2 h) (r0 n).le
  refine (l.flat h.valued p (by simpa using inv_anti₀ mem.1 mem.2) (fun η e => ?_) fun η e => frequently_atTop.2 fun z => ?_).elim fun a b =>
    ⟨Y, l, p, fun z big s η e => ?_, a, inv_inv μ ▸ b, rfl, unit, d, fun n => ⟨rfl, Class.relImage _ (red.on (V.on_lim (.of_forall fun _ => on ..))) (Class.bot _)⟩⟩
  · filter_upwards [tk.eventually stage, depth, error.eventually (ge_mem_nhds e)] with j ⟨_, s, _⟩ ⟨p, q⟩ small
    have := s.rank_pos
    exact (s.1.balancedAt_iff p).2 ((s.1.lengthDeficit_le s.balanced (fun _ => q) (p.trans_le q)).trans (by
      gcongr ?_ * _ * _; exact (mul_comm ..).trans_le ((div_le_iff₀' p).1 small)))
  · have inv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ); have cast := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    have tζ : Tendsto 𝔟.ζ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (𝔟.ζ_mem · |>.1.le) (𝔟.ζ_mem · |>.2) inv, .of_forall (𝔟.ζ_mem · |>.1)⟩
    have slack := mul_pos e mem.1
    obtain ⟨J, ⟨small, add⟩, large, high⟩ := (((inv.eventually (ge_mem_nhds (half_pos e))).and (tζ.eventually (c.add _ (half_pos slack)))).and ((cast z).and (cast (μ / η)))).exists
    obtain ⟨box, same, b₁, b₂, b₃⟩ := 𝔟.isBox J
    have z0 : 0 < 𝔟.z J := lt_of_lt_of_le (by positivity) (𝔟.le_z J)
    generalize 𝔟.index J = n at *
    have lt := small.trans_lt (half_lt_self e); have := r0 n; have p0 := 𝔟.pos n
    have dim : 𝔟.bound n * μ⁻¹ * (𝔟.sys n).rank < μ⁻¹ * ((1 + η) * 𝔟.z J ^ 2) * (𝔟.sys n).rank := by rw [mul_comm (𝔟.bound n)]; gcongr; exact b₁.trans_lt (by gcongr)
    have rk : (𝔟.sys n).rank = (S.prod ((𝔟.box J).map (· * (nearTurn t)⁻¹))).rank := by rw [same, S.rank_prod, S.rank_prod, Multiset.card_map]
    refine ⟨𝔟.z J, by linarith [𝔟.le_z J], _, _, _, (box _ one).imp fun _ h => ⟨h.1.mono lt.le lt.le, h.2⟩, (eq n).trans (same ▸ S.act_prod),
      p.meaning.mono_err (p.meaning.rel n) (rk ▸ (err (b₂.trans (by gcongr))).trans_eq (mul_comm ..)), rk ▸ (takes n).2.trans dim.le, ?_⟩
    filter_upwards [tk.eventually ((stage.and (add.and c.vol)).and ((tm.eventually_gt_atTop n).and (tm.eventually_gt_atTop J))), depth, tθ.eventually (ge_mem_nhds (pos n)),
      (bound n).eventually (ge_mem_nhds dim), tu.eventually (le_mem_nhds (half_lt_self u0)), (tendsto_div_depths deep).eventually (ge_mem_nhds one_pos),
      (((tμ.comp h.valued.index).add_const (η * μ / 2)).add (tε.mul_const (J + 1 : ℝ))).eventually (ge_mem_nhds (by linarith : _ < (1 + η) * μ))]
      with j ⟨⟨⟨x, s, b⟩, add, vol, _⟩, l₁, l₂⟩ ⟨p, q⟩ o bound half deep near
    simp only [Function.comp_apply] at x s b add vol l₁ l₂ o half near
    change IsTriple _ _ (((Q.turn t).near (c.r (k j.2) ^ 2)).plain _) ..
    rw [plain_turn]
    generalize k j.2 = i at *
    have ρ0 := s.rank_pos; have := c.r_pos i; have := (𝔟.ζ_mem J).1; have := mem.1
    have mean {B : Samp K Q.P} {b} (h : ∀ z, B.rank z = b) : 𝓢.g ((M i).toSample₂ * B).rank = (M i).rank * b :=
      (𝓢.g.congr (g := fun _ => (M i).rank * b) (by simp [s.rank_toSample, h])).trans (by simp)
    obtain ⟨C, κ, κ0, r, pr, rank, flat, up⟩ := b.factor J l₂
    refine ⟨?_, C, κ, κ0, r, pr, rank, flat.mono ((div_le_one p).1 deep) (by linarith) (𝔟.θ_pos _), ?_⟩
    · rw [mean (B := (Q.near (c.r i ^ 2)).plain (𝔟.box J)) (rank_plain (Q.near (c.r i ^ 2)).on_value (Q.near _).rk_value _), ← same,
        ← (c.pads i n).hullAt_eq gauss same _ p (by positivity), mul_comm (M i).toSample₂]
      refine (Samp.hullAt_mono _ _ (q.trans o) ?_).trans ((b.pad n l₁).trans (bound.trans_eq (by simp only [Y]; field_simp)))
      rw [div_right_comm, ← mul_div_assoc]; gcongr; rw [div_le_iff₀ e]
      linarith [mul_le_mul half (b₃.trans (by gcongr) : _ ≤ η * 𝔟.price n) (sq_nonneg _) ((half_pos u0).le.trans half)]
    · rw [mean rank, show Y.unit⁻¹ = μ from inv_inv μ, mul_assoc μ, ← mul_assoc (1 + η)]
      refine (Samp.hullAt_mono _ _ q (by rw [mul_div_right_comm]; gcongr; linarith)).trans (up.trans ?_)
      gcongr
      exact (add_le_add ((div_le_iff₀ (by positivity)).2 ((𝓕.dim_le_vol (vol.add ⟨by positivity, (𝔟.ζ_mem J).1, le_rfl, by positivity⟩) (c.θ_mem i).1).trans add)) le_rfl).trans near
  · obtain ⟨n, κ, pad, a, b⟩ := 𝔟.bounds.isPad _ one z big s η e
    refine ⟨n, κ, ?_⟩
    rw [show Y.sys n = (S.act (nearTurn t)⁻¹).sysMap (𝔟.sys n) by simpa [Shape.sys, Y] using eq n, SitedFieldEmbedding.rank_sysMap]
    exact ⟨pad, err b, le_trans (by gcongr; exact le_top) ((takes n).2.trans (by linarith [mul_le_mul_of_nonneg_left a (mul_pos u0 (r0 n)).le]))⟩

end RankTwoForms.Heights.Complete
