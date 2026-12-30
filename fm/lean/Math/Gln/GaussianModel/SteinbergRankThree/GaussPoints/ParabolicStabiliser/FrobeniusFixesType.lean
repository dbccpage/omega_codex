import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.OrdinaryReductions
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.FrobeniusNormalisedSubgroups

namespace SteinbergRankThree.Gauss.Parabolic
open Filter Topology GaussianFoundations.Motives MulAction

variable [Datum] {p : ℕ} [Fact p.Prime] {s : Split ℚ_[p]} {ι : Qbar →+* PadicAlgCl p} {O : Set G} {T I : Type*} [TopologicalSpace T]
  {τ : CMPoint → T} {f : I → C(T, ℝ)} {N : ℕ} {ζ ζ' : T} {γ k : G} {l : Filter (Periodic s ι)}

theorem commutator_unip (x y) : slopeAt s * unip s x y * (slopeAt s)⁻¹ * (unip s x y)⁻¹ =
    unip s ((((p : ℚ_[p]) ^ 3)⁻¹ - 1) * x) ((((p : ℚ_[p]) ^ 3)⁻¹ - 1) * y) := by
  rw [← pow_one (slopeAt s), slope_unip, unip_inv, unip_mul]; congr 1 <;> ring

omit [Datum] in
theorem cube_ne : ((p : ℚ_[p]) ^ 3)⁻¹ - 1 ≠ 0 := fun h => by simpa using congrArg Padic.valuation (sub_eq_zero.1 h)

omit [Datum] in
theorem exists_tendsto_mem {α : Type*} (𝒰 : Ultrafilter α) {C : Set T} (c : IsCompact C) {f : α → T} (h : ∀ a, f a ∈ C) : ∃ z, Tendsto f 𝒰 (𝓝 z) :=
  (c.ultrafilter_le_nhds' (𝒰.map f) (Ultrafilter.mem_map.2 (univ_mem' h))).imp fun _ h => h.2

omit [Datum] in
theorem exists_tendsto [CompactSpace T] {α : Type*} (𝒰 : Ultrafilter α) (f : α → T) : ∃ z, Tendsto f 𝒰 (𝓝 z) :=
  exists_tendsto_mem 𝒰 isCompact_univ fun _ => trivial

theorem mem_limits [l.NeBot] (t : l ≤ typical s ι) (o : ∀ᶠ x in l, x.γ ∈ O) (z : Tendsto (τ ·.y) l (𝓝 ζ)) : ζ ∈ limits s ι O τ :=
  z.mapClusterPt.mono (le_inf t (le_principal_iff.2 o))

namespace Laws
variable [MulAction G T] (h : Laws s ι O τ f N)
include h

theorem normalises (z : ζ ∈ limits s ι O τ) : slopeAt s ∈ Subgroup.normalizer (stabilizer G ζ : Set G) :=
  Subgroup.mem_normalizer_iff''.2 fun k => by simpa only [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] using h.comm ζ z ζ z k

variable [ContinuousSMul G T]

theorem smul_mem [l.NeBot] (t : l ≤ typical s ι) (m : k ∈ levi s) (o : ∀ᶠ x in l, k * x.γ * k⁻¹ ∈ O) (z : Tendsto (τ ·.y) l (𝓝 ζ)) :
    k • ζ ∈ limits s ι O τ :=
  mem_limits (l := l.map (Periodic.move m)) ((tendsto_move m).mono_left t) o (tendsto_map' ((z.const_smul k).congr fun _ => (h.equivariant ..).symm))

theorem pow_smul_mem (z : ζ ∈ limits s ι O τ) (n : ℕ) : slopeAt s ^ n • ζ ∈ limits s ι O τ := by
  obtain ⟨𝒰, a, b⟩ := mapClusterPt_iff_ultrafilter.1 z
  refine h.smul_mem (a.trans inf_le_left) (pow_mem slopeAt_mem n) (mem_of_superset (le_principal_iff.1 (a.trans inf_le_right)) fun x o => ?_) b
  rwa [Set.mem_ofPred, ((mem_levi_iff_commute.1 x.levi).pow_right n).symm.mul_inv_cancel]

theorem comm_pow (z : ζ ∈ limits s ι O τ) (w : k • ζ ∈ limits s ι O τ) (n : ℕ) : k • slopeAt s ^ n • ζ = slopeAt s ^ n • k • ζ := by
  induction n with
  | zero => simp
  | succ n e => simpa only [pow_succ', mul_smul] using (h.comm _ (h.pow_smul_mem z n) _ (h.pow_smul_mem w n) k).1 e

theorem eventually_pow (z : ζ ∈ limits s ι O τ) (F : C(T, ℝ)) {r r' : ℝ} (d : r < r') :
    ∀ᶠ n in divisible, ∀ ζ' ∈ limits s ι O τ, r' ≤ F ζ' → r < F (slopeAt s ^ n • ζ') := by
  have one := h.pow_smul_mem z 1
  obtain ⟨u, m, e⟩ := h.conj _ z _ one
  have pow (n : ℕ) : slopeAt s ^ n • ζ = u ^ n • ζ := by
    induction n with
    | zero => simp
    | succ n i => rw [pow_add, mul_smul, ← e, ← h.comm_pow z (e ▸ one), i, pow_succ', mul_smul]
  have near : ∀ᶠ w in 𝓝 (1 : G), ∀ k ∈ G.level N, F (k • ζ) + r < F (k • w • ζ) + r' :=
    G.isCompact_level.eventually_forall_of_forall_eventually fun k _ => ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  filter_upwards [(isProfinite_level.tendsto_pow m).eventually near] with n a ζ' w b
  obtain ⟨k, m, rfl⟩ := h.conj _ z _ w
  rw [← h.comm_pow z w, pow]; linarith [a k m]

variable [CompactSpace T]

theorem smul_limit [l.NeBot] (t : l ≤ typical s ι ⊓ divisible.comap (·.n)) (o : ∀ᶠ x in l, x.γ ∈ O) (g : Tendsto (·.γ) l (𝓝 γ))
    (z : Tendsto (τ ·.y) l (𝓝 ζ)) : γ • ζ = ζ := by
  rw [le_inf_iff] at t
  have mem := mem_limits t.1 o z
  obtain ⟨v, u, m, rfl⟩ := h.small γ (h.compact.isClosed.mem_of_tendsto g o)
  by_contra ne
  obtain ⟨_, ⟨i, rfl⟩, d⟩ := isProfinite_level.exists_lt (𝓕 := Set.range f) (z := ζ) (by simpa using h.separates)
    (by rintro _ ⟨t, rfl⟩ g; simpa using h.move g t) (inv_mem m) fun e => ne (by rw [mul_smul, ← inv_smul_eq_iff.1 e, h.real _ mem])
  obtain ⟨r, a, d⟩ := exists_between d
  obtain ⟨r', b, d⟩ := exists_between d
  obtain ⟨r'', b', d⟩ := exists_between d
  let Good (n : ℕ) := ∀ ζ' ∈ limits s ι O τ, r'' ≤ f i ζ' → r' < f i (slopeAt s ^ n • ζ')
  let Y : Set (Periodic s ι) := {x | x.γ ∈ O ∧ f i (slopeAt s ^ x.n • τ x.y) ≤ r ∧ r'' ≤ f i (τ x.y) ∧ Good x.n}
  have most : Y ∈ l := by
    have k := g.inv.smul z
    rw [mul_inv_rev, mul_smul, ← map_inv, h.real _ mem] at k
    filter_upwards [o, (((f i).continuous.tendsto _).comp k).eventually_le_const a, (((f i).continuous.tendsto _).comp z).eventually_const_le d,
      (tendsto_iff_comap.2 t.2).eventually (h.eventually_pow mem (f i) b')] with x a b c d
    exact ⟨a, by rwa [← h.equivariant, x.slope_smul, h.equivariant], c, d⟩
  obtain ⟨W, w, c, pos, often⟩ : Large Y := by_contra fun n => compl_notMem most (t.1 (mem_typical.2 (by rwa [compl_compl])))
  have later (n) : {x | x ∈ Y → Good n → r' ≤ f i (slopeAt s ^ n • τ x.y)} ∈ typical s ι := mem_iff_ultrafilter.2 fun 𝒱 v =>
    𝒱.eventually_imp.2 fun y => eventually_imp_distrib_left.2 fun good =>
      have ⟨_, lim⟩ := exists_tendsto 𝒱 (τ ·.y)
      (((f i).continuous.tendsto _).comp (lim.const_smul _)).eventually_const_le <| good _ (mem_limits v (y.mono fun _ h => h.1) lim)
        (ge_of_tendsto (((f i).continuous.tendsto _).comp lim) (y.mono fun _ h => h.2.2.1))
  choose next many gt using fun M =>
    ((often.mp (eventually_many ((Set.finite_Iic M).eventually_all.2 fun n _ => later n) w pos)).and_eventually (eventually_gt_atTop M)).exists
  have mono : StrictMono (next^[·] 0) := strictMono_nat_of_lt_succ fun n => by rw [Function.iterate_succ_apply']; exact gt _
  refine h.bezout i W w _ (half_pos pos) r r' b (fun j => next^[j + 1] 0) (fun _ _ l => mono (Nat.succ_lt_succ l)) fun j => ?_
  simp only [Function.iterate_succ_apply', h.equivariant]
  refine (many _).mono ?_
  rintro _ ⟨x, ⟨y, k⟩, e, rfl⟩
  refine ⟨⟨x, y.1, e, rfl⟩, e ▸ y.2.1, fun j' lt => k _ (by simpa only [Function.iterate_succ_apply', Set.mem_Iic] using mono.monotone (Nat.succ_le_of_lt lt)) y ?_⟩
  have := (Fact.out : p.Prime).pos
  obtain ⟨_, x, y, e, -⟩ := (many (next^[j'] 0)).nonempty (by positivity)
  exact e ▸ y.1.2.2.2

end Laws
end SteinbergRankThree.Gauss.Parabolic
