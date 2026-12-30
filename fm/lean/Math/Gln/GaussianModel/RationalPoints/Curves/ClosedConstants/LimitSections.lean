import Gln.GaussianModel.RationalPoints.Curves.ClosedConstants.StepClosedField
import Gln.GaussianModel.RationalPoints.Curves.ClosedConstants.TensorFactor
import Gln.GaussianModel.Foundations.Integers.Main

noncomputable section
namespace GaussianFoundations.Points.Closed
open Lin.Sub Filter Topology Galois RiemannRochFamily Integers
variable {K K' : Lin} [World K] [World K'] {Z : Flow} {ι : Type} [Finite ι]

theorem _root_.GaussianFoundations.Ext.KeepsSlopes.step_map {φ : Ext K K'} (k : φ.KeepsSlopes) {Y' Y : K.Sub ι} (q : IsSubbundlePair Y' Y) (a) :
    step (φ Y') (φ Y) a = φ (step Y' Y a) := by
  have S : GaussianFoundations.Rigid.Scales (φ.toPartialRankEmbedding ⊤) 1 := ⟨zero_le_one, ⟨Class.closed_top, fun _ _ _ => trivial⟩, fun g Y _ => φ.map_perm g Y, fun _ => φ.bdl_iff.2,
    by simp +contextual [φ.ht_eq], fun _ _ h t => by simpa only [h0, HarderNarasimhanLattice.h0, Pi.zero_def, map_zero, one_mul, Emb.toPEmb_apply] using Ext.keepsSlopes_iff.1 k 0 h t⟩
  simpa using S.step_eq trivial trivial q (fun _ _ _ _ _ _ _ _ => trivial) one_pos a

variable [HasCopies K] {b : Probe.Bounds Z} {A : Z → K.Sub Unit} (h : Probe.Rich b Neutral A) (inj : A.Injective) (sym : Probe.Symmetric Neutral A)
include h inj sym

theorem exists_piece : ∃ (F : Piece K) (ρ : Acts Z F.toSubField), (∀ z, F.toSubField (A z)) ∧ (∀ u z, ρ u (A z) = A (z * u)) ∧
    ∀ (u) {ι : Type} [Finite ι] {X : K.Sub ι}, F.toSubField X → Bdl X → Bdl (ρ u X) ∧ ht (ρ u X) = Z.exp u * ht X := by
  obtain ⟨ρ, act⟩ := exists_acts h.continuous (.id Z) fun u => mem_symmetries (sym u)
  obtain ⟨L, _, φ, keeps, swaps, H⟩ := RichFamilyGivesCurve.out h inj sym
  obtain ⟨c, e, const, -⟩ := @H inferInstance
  replace e z : φ (A z) = c.A z := (congrFun e z).symm
  let Alg : SubField L := ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩
  have alg : fieldOf A ≤ .preimage φ.toFieldEmbedding Alg := fieldOf_le.2 ⟨fun _ _ _ n => c.alg_of_const (const n), fun z => show c.Alg (φ _) by simp [e]⟩
  refine ⟨⟨fieldOf A, constants_le_fieldOf A, fun _ _ Y' Y q y' y a => ?_, ?_⟩, ρ, fieldOf_self A, act, fun u _ _ X x b => ?_⟩
  · refine φ.mem_of_above keeps (swaps HasCopies.swaps) (c.alg_le (φ.closed_above (fieldOf A).closed)
      (fun _ _ _ h => φ.neutral_le_above (constants_le_fieldOf A) (c.C.neutral h)) (fun g z => ?_) ?_)
    · rw [← e, ← φ.map_perm]; exact φ.above_self ((fieldOf A).perm_mem g (fieldOf_self A z))
    · rw [← keeps.slopes.step_map q]; exact c.reg_le_alg (Constants.regular_step (φ.isSubbundlePair_map q) (c.reg_of_alg (alg y')) (c.reg_of_alg (alg y)) a)
  · refine le_trans (fieldOf_toClass A).le ((Class.closed_closure _).span_le.2 ⟨fun _ _ _ n => Class.le_closure _ ⟨constants_le_fieldOf A n, n.1⟩,
      fun p => Class.le_closure _ ⟨(fieldOf A).perm_mem _ (fieldOf_self A _), Invariant.bdl_perm _ (h.bdl _)⟩⟩)
  let T : PartialFieldEmb Alg L := ⟨c.tr u, fun _ _ _ => c.tr_perm ..⟩
  have tr : c.tr u (φ X) = φ (ρ u X) := fieldOf_ext (T.comp (φ.toFieldEmbedding.toPartialFieldEmb _) alg) (φ.toFieldEmbedding.compPartialFieldEmb (ρ u)) le_rfl le_rfl
    (fun n => (c.tr_const (const n)).trans (congrArg (φ ·) (ρ.const u n)).symm)
    (fun z => show c.tr u (φ _) = φ _ by rw [act, e, e, Curve.tr_code]; rfl) x
  have k := c.bundle_translate_and_height (X := φ X) (alg x) (φ.bdl_iff.2 b) u
  rw [tr, φ.bdl_iff] at k
  rwa [φ.ht_eq k.1, φ.ht_eq b] at k

theorem exists_stage {ε : ℝ} (pos : 0 < ε) (m : ℕ) (l : Finset Z) : ∃ P : Stage K 1 ε m, ∀ z ∈ l, P.Resolves (A z) := by
  obtain ⟨F, ρ, mem, act, scale⟩ := exists_piece h inj sym
  choose B e using fun z => F.exists_up (mem z)
  obtain ⟨_, o⟩ := (F.linear (A := B) (funext e ▸ Probe.Symmetric.linear (F := ⟨K, A⟩) sym h inj)).obeys
  have robust : Family.HasRobustPositions ⟨F.lin, B⟩ := fun γ p => by
    have p : (1 - γ) * ht (A 1) < ht (A 1) := mul_lt_of_lt_one_left (e 1 ▸ o.ht_pos 1) (sub_lt_self _ p)
    obtain ⟨δ, q, k⟩ := Metric.isOpen_iff.1 (Degrees.closed ((1 - γ) * ht (A 1))).isOpen_compl (A 1) (p.not_ge ·.2)
    refine (exists_nat_one_div_lt q).imp fun n lt ξ => ⟨ξ, by simp, fun X x d => ?_⟩
    generalize Z.real ξ = u at *
    have s := scale u⁻¹ (F.up_mem X) x
    have t := (scale u (mem 1) (h.bdl 1)).2
    rw [← F.up.dist_eq, ← (ρ u⁻¹).dist_eq (F.up_mem _) (F.up_mem _)] at d
    simp only [e, act, mul_inv_cancel, one_mul] at d t
    have := (not_le.1 fun l => k (d.trans_lt lt) ⟨s.1, l⟩).le
    rw [s.2, Z.exp_inv, le_inv_mul_iff₀ (Z.exp_pos u)] at this
    change _ * ht (F.up (B u)) ≤ ht (F.up X)
    rw [e, t]; linarith
  obtain ⟨ξ, P, r⟩ := exists_stage_resolves_of_robust o robust pos m l
  let u := (Z.real ξ)⁻¹
  let T : SitedFieldEmbedding F.lin K := (ρ u).toSitedFieldEmbedding
  have onto {ι : Type} [Finite ι] {Y : K.Sub ι} (y : F.toSubField Y) : ∃ X, T X = Y :=
    (F.exists_up (ρ.mem u⁻¹ y)).imp fun X x => show ρ u (F.up X) = Y by simp [x, y, ρ.one_apply]
  have S : Similar T (Z.exp u) := ⟨Z.exp_pos u, fun {_ _ X} => ⟨fun b => show Bdl (F.up X) by
      simpa [F.up_mem, ρ.one_apply] using (scale u⁻¹ (ρ.mem u (F.up_mem X)) b).1, fun b => (scale u (F.up_mem X) b).1⟩,
    fun b => (scale u (F.up_mem _) b).2, fun n => onto (F.const n), fun q a => onto (F.steps q (ρ.mem u (F.up_mem _)) (ρ.mem u (F.up_mem _)) a)⟩
  refine ⟨S.stage (by simp [u]) P, fun z m => ?_⟩
  rw [← show T (B (z * Z.real ξ)) = A z from show ρ u (F.up _) = _ by simp [e, act, u]]
  exact S.resolves _ P (r z m) (o.bdl _)

theorem exists_sections [Sheaves K'] (Λ : Limit.Power K K') :
    Nonempty (Sections (ModelUltralimit.constants ⟨Λ.1, Nat.hyperfilter_le_atTop⟩) fun z => Λ.emb (A z)) := by
  classical
  obtain ⟨z, dense⟩ := TopologicalSpace.exists_dense_seq Z
  choose P resolves using fun n => exists_stage h inj sym (tolerance_pos₂ n) n ((Finset.range n).image z)
  obtain ⟨S, c, f⟩ := Site.exists_large (eventually_countable_forall.2 fun n => (Site.eventually_subset (P n).countable).and
    (eventually_preFactor (E := (P n).E) (Neutral.finsetInf fun i _ => (P n).neutral_K i) ((P n).E_lt_top (tolerance_le₂ n))))
  let Ω : RiemannRochFamily.Tower := ⟨fun _ => K, K', _, ⟨Λ.1, Nat.hyperfilter_le_atTop⟩, P, S, c, fun n => (f n).1, fun n => (f n).2.some⟩
  obtain ⟨B, t, g, r⟩ := Ω.exists_resolved (Probe.Symmetric.linear (F := ⟨K, A⟩) sym h inj) (fun _ => .id K) (ξ := fun _ => 0)
    (fun _ => Real.exp_zero.symm) dense fun n i l => by
      rw [Z.real_zero, mul_one]; exact resolves n _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l))
  obtain rfl : B = fun z => Λ.emb (A z) := funext fun z => (t z).unique (by rw [Z.real_zero, mul_one]; exact Λ.to_emb _)
  exact ⟨RiemannRochFamily.Tower.toSections (Ω := Ω) fun x => ⟨g, r x⟩⟩

end GaussianFoundations.Points.Closed
