import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.BoundedCoordinates
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.StructureSheaf

noncomputable section
namespace FormsAsCovers.Near.Lift
open GaussianFoundations.Laurent QuaternionForms Set Filter Topology MulOpposite Grand Tests Tests.Sec
open Grand.Variety (late Values ev emb beyond mem_beyond excess)
open Grand.Lift (Fixed Seen Across)
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span)
open scoped Grand.Lift
variable {K L P : Type} [OpField K] [OpField L] {d : ℕ} {T : Tower K d P} {U H : P → ℝ} {Q : T.Deg} {S : Set Site}

theorem Rk_beyond {κ : Type} [Fintype κ] (w : κ → ℕ → L) (k) : Rk (span Lᵐᵒᵖ (range w)) (beyond _ k) = .ofReal (Mx.rk (.of fun (i : Fin k) a => w a i)) := by
  rw [Mx.rk, Gauge.real, ENNReal.ofReal_toReal (Rk.ne_top _ _), Mx.img_eq_span]
  convert (Rk.map_bot (LinearMap.funLeft Lᵐᵒᵖ L (Fin.val (n := k))) (span _ (range w))).symm using 2
  · ext; simp [mem_beyond, funext_iff, Fin.forall_iff]
  · rw [Submodule.map_span, ← range_comp]; rfl

theorem Semi.norm_le {M : Type} [AddCommGroup M] [Module Kᵐᵒᵖ M] (f : Semi K L M) (x i) : .ofReal ‖f.Φ x i‖ ≤ Rk (Kᵐᵒᵖ ∙ x) ⊥ :=
  (Rk_img _).ge.trans <| by simpa using! Variety.Rk_image_le f.ψ ((Pi.evalAddMonoidHom _ i).comp f.Φ) (fun a x => congrFun (f.semi a x) i) {x} (Y := ⊥) (Y' := ⊥) (by simp)

theorem exists_gens (u : T.Near U Q) : ∃ (k : ℕ) (z : Fin k → ∀ n, (T.X n).Amb), (∀ a n, z a n ∈ (T.X n).Γ (Q n)) ∧
    ∀ᶠ n in late, (T.X n).Γ (Q n) = span _ (range (z · n)) := by
  obtain ⟨k, l⟩ := exists_nat_gt (T.vol U)
  have this n : ∃ z : Fin (k + 1) → _, (∀ a, z a ∈ (T.X n).Γ (Q n)) ∧ ((T.X n).vol (Q n) ≤ k → (T.X n).Γ (Q n) = span _ (range z)) := by
    by_cases l : (T.X n).vol (Q n) ≤ k; swap; exact ⟨0, by simp [l]⟩
    exact (Variety.exists_generators ((T.X n).fg_Γ (Q n)) k.succ_pos (((T.X n).Rk_Γ _).trans_le (ENNReal.ofReal_le_natCast.2 (l.trans (by simp))))).imp fun _ h =>
      ⟨h.1, fun _ => (le_of_Rk _ (Submodule.fg_span (toFinite _)) (by simpa using h.2)).antisymm (Submodule.span_le.2 (range_subset_iff.2 h.1))⟩
  choose z m e using this
  exact ⟨_, fun a n => z n a, fun a n => m n a, ((T.tendsto u).eventually_le_const l).mono e⟩

section
variable (c : ∀ n, Chart (T.X n)) (φ : Grand.Lift.Ultra L fun n => (c n).L)

theorem exists_semi : ∃ f : Semi (UltraPower (Values K) late) L T.AmbientModule₃, ∀ x i, f.Φ (ModuleUltraproduct.mk _ x) i = φ.toNHom fun n => (c n).f.Φ (x n) i := by
  have zero {x} (h : Tendsto (‖x ·‖) late (𝓝 0)) : φ.toNHom x = 0 := norm_eq_zero.1 (tendsto_nhds_unique (φ.tendsto x) h)
  obtain ⟨ψ, e⟩ : ∃ ψ : UltraPower (Values K) late →+* L, ∀ a, ψ (.mk late a) = φ.toNHom fun n => (c n).f.ψ (a n) :=
    ⟨_, RingHom.liftOfRightInverse_comp_apply (UltraPower.mk (F := Values K) late) _ (Function.rightInverse_surjInv (UltraPower.mk_surjective late))
      ⟨φ.toRingHom.comp (RingHom.pi fun n => (c n).f.ψ.comp (Pi.evalRingHom _ n)), fun a (z : _ = _) => zero (by simpa [z] using UltraPower.tendsto_rank late a)⟩⟩
  let Φ : (∀ n, (T.X n).Amb) →+ ℕ → L := .mk' (fun x i => φ.toNHom fun n => (c n).f.Φ (x n) i) fun _ _ => funext fun _ => by
    simp only [Pi.add_apply, map_add]; exact map_add φ.toNHom ..
  obtain ⟨F, k⟩ : ∃ F : T.AmbientModule₃ →+ ℕ → L, ∀ x, F (ModuleUltraproduct.mk _ x) = Φ x := ⟨QuotientAddGroup.lift _ Φ fun x m => funext fun i => zero <| by
    simpa using! (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (Tower.null_le m fun n => (c n).f.norm_le (x n) i) |>.congr fun _ =>
      ENNReal.toReal_ofReal (norm_nonneg _), fun _ => rfl⟩
  refine ⟨⟨ψ, F, (UltraPower.mk_surjective late).forall.2 fun a => (ModuleUltraproduct.mk_surjective _).forall.2 fun x => ?_⟩, fun x => congrFun (k x)⟩
  rw [ModuleUltraproduct.smul_mk, k, k, e]
  exact funext fun i => (congrArg φ.toNHom (funext fun n => congrFun ((c n).f.semi ..) i)).trans (map_mul φ.toNHom ..)

variable {c φ} {f : Semi (UltraPower (Values K) late) L T.AmbientModule₃} (e : ∀ x i, f.Φ (ModuleUltraproduct.mk _ x) i = φ.toNHom fun n => (c n).f.Φ (x n) i) (u : T.Near U Q)
include e u

theorem sees_lim {k} (h : ∀ᶠ n in late, (c n).f.Sees k ((T.X n).Γ (Q n))) : f.Sees k (T.limΓ Q) := by
  obtain ⟨_, z, m, gen⟩ := exists_gens u
  rw [Semi.Sees, Tower.Rk_limΓ u]
  refine ⟨ENNReal.ofReal_ne_top, le_trans ?_ ((Rk_beyond (fun a => f.Φ (ModuleUltraproduct.mk _ (z a))) k).ge.trans
    (Rk.mono_left (Submodule.span_le.2 (range_subset_iff.2 fun a => f.mem_up (X := T.limΓ Q) ⟨_, m a, rfl⟩))))⟩
  simp only [e]
  refine le_of_tendsto_of_tendsto (ENNReal.tendsto_ofReal (T.tendsto u)) (ENNReal.tendsto_ofReal (φ.tendsto_rk (c · |>.j) _)) ((h.and gen).mono fun n h => ?_)
  refine ((T.X n).Rk_Γ _).ge.trans (h.1.2.trans ?_)
  rw [h.2, Semi.up_span, ← range_comp, Rk_beyond]; rfl

theorem fixed_lim (l : ∀ n, (c n).S ⊆ S) : Fixed S (f.up (T.limΓ Q)) := fun g fix _ => smul_mem_of_span <| by
  obtain ⟨k, z, m, gen⟩ := exists_gens u
  rintro _ ⟨_, ⟨x, h, rfl⟩, rfl⟩
  obtain ⟨b, sum⟩ := skolem.1 <| gen.mono fun n gen => (Submodule.mem_span_range_iff_exists_fun (c n).Lᵐᵒᵖ (v := (c n).f.Φ ∘ (z · n))).1 <|
    (show (c n).f.up ((T.X n).Γ (Q n)) = _ by rw [gen, Semi.up_span, ← range_comp]).le ((c n).fixed _ g (fun _ m => fix _ (l n m)) _ ((c n).f.mem_up (h n)))
  convert sum_mem (t := .univ) fun a _ => Submodule.smul_mem _ (op (φ.toNHom fun n => (b n a).unop)) (f.mem_up (X := T.limΓ Q) ⟨_, m a, rfl⟩)
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, e, op_smul_eq_mul, ← map_smul, ← map_mul, ← map_sum]
  rw [← sub_eq_zero, ← map_sub]
  refine norm_eq_zero.1 (tendsto_nhds_unique (φ.tendsto _) (tendsto_const_nhds.congr' (sum.mono fun n s => (norm_eq_zero.2 (sub_eq_zero.2 ?_)).symm)))
  simpa using (congrFun s i).symm

end

structure IsThick (j : UltraPower K late →ₒ L) (σ : T.Ring →+* L) (S : Set Site) : Prop where
  countable : S.Countable
  subset : S ⊆ range odd
  const (a) : σ (fun _ => emb _ _ a) = ev (j a)
  smul {g h : 𝔖} : (∀ t, h (even t) = even (g t)) → (∀ t ∈ S, h t = t) → ∀ s, h • σ s = σ (g • s)
  lies {Z s} : (∀ n, Lies Z (s n)) → Lies (S ∪ even '' Z) (σ s)
  diffuse (v : ∀ n, (T.X n).F) {μ : ℝ → ℝ} : (∀ Λ > 0, ∀ᶠ n in late, μ Λ ≤ excess K Λ {v n} ∅) → Diffuse (σ fun n => UltraPower.diag late (v n)) S μ

theorem IsThick.lies_even {j} {σ : T.Ring →+* L} (h : IsThick j σ S) (s) : Lies (S ∪ range even) (σ s) := image_univ ▸ h.lies fun _ => Nominal.lies _

theorem fg_limΓ (u : T.Near U Q) : (T.limΓ Q).FG := let ⟨_, l⟩ := exists_nat_gt (T.vol U)
  (ModuleUltraproduct.tendsto_Rk (Y := ⊥) (fun n => (T.X n).fg_Γ _) (((T.tendsto u).eventually_le_const l).mono fun n l =>
    ((T.X n).Rk_Γ _).trans_le (ENNReal.ofReal_le_natCast.2 l))).1

theorem across_of_ambient {F : Type} [OpField F] [Algebra ℚ F] [Variety.Consts K F] {j : K →ₒ L} {σ : F →+* L} (h : Variety.IsAmbient j σ S) (a b) :
    Across (range odd) (σ a) (σ b) := by
  have : Grand.Lift.IsSpace (emb K F) j (σ.comp (Algebra.TensorProduct.rid ℚ ℚ F).toRingHom) S := by
    have fix (g : 𝔖) (r : ℚ) (s : F) : g • r • s = r • g • s := map_rat_smul (DistribSMul.toAddMonoidHom F g) r s
    exact ⟨by simp [h.const], fun p q s r => by simp [h.smul p q, fix], fun r o => h.lies (o.of fun g e => by simp [fix, e])⟩
  simpa using (this.lives h.subset (a ⊗ₜ 1)).2 (b ⊗ₜ 1)

variable (T H) in
structure Embedded where
  L : Type
  [field : OpField L]
  j : UltraPower K late →ₒ L
  σ : T.Ring →+* L
  S : Set Site
  thick : IsThick j σ S
  across (a b) : Across (range odd) (σ a) (σ b)
  f : Semi (UltraPower (Values K) late) L T.AmbientModule₃
  comm (s ξ) : f.Φ (s • ξ) = σ s • f.Φ ξ
  generators {U : P → ℝ} {Q : T.Deg} : T.Near U Q → ∃ s : Finset (ℕ → L), span Lᵐᵒᵖ s = f.up (T.limΓ Q) ∧ ∀ ξ ∈ s, Lies S ξ
  sees {U : P → ℝ} {Q : T.Deg} {c : ℝ} : T.Near U Q → c • H - U ∈ T.space.Convex → ∃ k, f.Sees k (T.limΓ Q)

attribute [instance] Embedded.field

theorem nonempty_embedded [Algebra ℚ K] [NeZero d] (h : T.Near H Q) (pos : 0 < T.vol H) : Nonempty (Embedded T H) := by
  obtain ⟨m, big, m0⟩ := (((((tendsto_pow_atTop (NeZero.ne d)).comp tendsto_natCast_atTop_atTop).atTop_mul_const pos).eventually_gt_atTop 1).and
    (eventually_ge_atTop 1)).exists
  obtain ⟨V, lt⟩ := exists_nat_gt ((m : ℝ) ^ d * T.vol H)
  choose c tight using fun n => exists_tight (T.X n) ((T.polytope h n).nsmul m) V n
  obtain ⟨L, _, ⟨φ⟩⟩ := Grand.Lift.exists_ultra fun n => (c n).L
  obtain ⟨f, e⟩ := exists_semi c φ
  have old n : (c n).S ⊆ odd '' (odd ⁻¹' ⋃ n, (c n).S) := fun t k => by
    obtain ⟨t, rfl⟩ := (c n).ambient.subset k; exact ⟨t, mem_iUnion_of_mem n k, rfl⟩
  obtain ⟨S, few, le, sub, gen⟩ := Variety.exists_sites_generators (Γ := fun Q : {Q // ∃ U, T.Near U Q} => f.up (T.limΓ Q))
    ((countable_iUnion fun n => (c n).ambient.countable).preimage odd.injective) (fun Q => f.fg (fg_limΓ Q.2.choose_spec)) fun Q => fixed_lim e Q.2.choose_spec old
  replace old n := (old n).trans le
  let σ : T.Ring →+* L := φ.toRingHom.comp (RingHom.pi fun n => (c n).σ.comp (Pi.evalRingHom _ n))
  let j : UltraPower K late →ₒ L := ⟨φ.toRingHom.comp (RingHom.pi fun n => (c n).j.toRingHom),
    fun g x => (congrArg φ.toNHom (funext fun n => map_smul (c n).j g x)).trans (map_smul φ.toNHom g _), RamanujanBound.norm_ringHom _⟩
  have comm s : ∀ ξ, f.Φ (s • ξ) = σ s • f.Φ ξ := (ModuleUltraproduct.mk_surjective _).forall.2 fun x => funext fun i => by
    rw [ModuleUltraproduct.act_mk, Pi.smul_apply, e, e]
    exact (congrArg φ.toNHom (funext fun n => congrFun ((c n).comm ..) i)).trans (map_mul φ.toNHom ..)
  refine ⟨L, j, σ, S, ⟨few, sub, fun a => (congrArg φ.toNHom (funext fun n => ((c n).ambient.const a).trans (Variety.map_ev ..).symm)).trans (Variety.map_ev j a),
    fun p q s => (map_smul φ.toNHom ..).symm.trans (congrArg φ.toNHom (funext fun n => (c n).ambient.smul p (fun _ m => q _ (old n m)) _)),
    fun o => lies_ultra φ fun n => ((c n).ambient.lies (o n)).mono (union_subset_union_left _ (old n)),
    fun v _ => .ultra φ (c · |>.j) fun n => ((c n).diffuse _).mono (old n)⟩, fun a b e f p q => ?_, f, comm, fun u => gen ⟨_, _, u⟩, fun {U R a} u k => ?_⟩
  · change Commute (move e (φ.toNHom _)) (move f (φ.toNHom _))
    simp only [← map_move _ φ.toNHom (map_smul φ.toNHom)]
    refine .map (Pi.commute_iff.2 fun n => ?_) φ.toNHom
    simp only [map_move _ (fun x : ∀ n, (c n).L => x n) fun _ _ => rfl]
    exact across_of_ambient (c n).ambient _ _ e f p q
  obtain ⟨i, l⟩ := exists_nat_ge a
  have near := Tower.near_nsmul (Tower.near_nsmul h m) (i + 1)
  obtain ⟨D, r⟩ : (i + 1) • m • H - U ∈ T.space.Convex := by
    convert add_mem k (T.space.Convex.smul_mem (r := (i + 1) * m - a) (by have : (1 : ℝ) ≤ m := mod_cast m0; nlinarith [i.cast_nonneg (α := ℝ)]) ⟨Q, h⟩) using 1
    module
  choose x below using fun n => (T.polytope r n).nonempty
  refine ⟨_, (sees_lim e near (k := i.pair ((i + 1) ^ d * V * 2 ^ (i + 1))) ?_).comap (a := DistribSMul.toLinearMap _ _ (fun n => (T.X n).unit (x n) : T.Ring)) (comm _)
    (Pi.isUnit_iff.2 fun n => AddChar.val_isUnit ..).smul_bijective.1 (Submodule.map_le_iff_le_comap.2 fun v m =>
      Tower.limΓ_le (T.add r u) near (sub_add_cancel ..).le ((Tower.Maps.of_mem fun n => (T.X n).unit_mem (below n)).smul u m))⟩
  filter_upwards [((T.tendsto h).const_mul ((m : ℝ) ^ d)).eventually_mem (Icc_mem_nhds big lt), Nat.hyperfilter_le_atTop (eventually_ge_atTop i)] with n a b
  exact tight n (by rwa [vol_nsmul _ (T.polytope h n)]) i b

end FormsAsCovers.Near.Lift
