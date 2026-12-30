import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.Places
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.Compositum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Legs.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.CoverSquare
import Gln.GaussianModel.FormsAsCovers.Cover.ClassField.Main
noncomputable section
namespace FormsAsCovers.Summit.Total
open Filter Topology Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers NumberField
open GaussianFoundations (Lin World)

section
variable {P E : Type} {d : ℕ} [Meets d P] [AddCommGroup E] [Module ℚ E] {val : P → Val E} {v w : P → ℝ}

theorem isLimit_series (mem : ∀ ψ, (val · ψ) ∈ units P) {ι : Type} {ψ : ι → E} {a : ι → ℝ} (sum : Summable a) (le : ∀ i p, |val p (ψ i)| ≤ a i * majorant p) :
    IsConvex (∑' i, |val · (ψ i)|) ∧ Counted.IsLimit val (∑' i, |val · (ψ i)|) := by
  refine ⟨.tsum (fun i => (IsConvex.of_unit (mem _)).max (.of_unit (neg_mem (mem (ψ i))))) (fun i p => by simpa using le i p) sum, fun ε z => ?_⟩
  obtain ⟨s, l⟩ := ((tendsto_tsum_compl_atTop_zero a).eventually_lt_const z).exists
  refine ⟨fun G => ∑ i ∈ s, |G (ψ i)|, by fun_prop, fun p => ?_⟩
  have k : Summable (|val p <| ψ ·|) := .of_nonneg_of_le (fun _ => abs_nonneg _) (le · p) (sum.mul_right _)
  have := majorant_pos p
  beta_reduce
  grw [← k.sum_add_tsum_subtype_compl s, add_sub_cancel_left, abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _), ← le_weak, ← l, ← tsum_mul_right]
  exact (k.subtype _).tsum_le_tsum (le ·.1 p) ((sum.mul_right _).subtype _)
end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

variable (n) in
theorem exists_receives [Subsingleton (InfinitePlace (Fld n))] {Z : GaussianFoundations.Flow} (N : GaussianFoundations.Integers.Cover (thetaCode L) Z) (lie : Z.Lie) :
    ∃ (Y : GaussianFoundations.Flow) (M : GaussianFoundations.Integers.Cover (thetaCode L) Y) (S : Surface L n), S.F = .of M ∧ M.field = (Cover.ClassField.classField L n).field ⊔ N.field ∧
      Cover.ClassField.Receives n S.F ∧ ∀ χ, S.factor.isUnits.Agrees (0, χ) 1 := by
  obtain ⟨_, M, e, -, h, ⟨𝓜⟩, -⟩ := Cover.ClassField.exists_base n N lie
  obtain ⟨𝓣, two⟩ := CoverField.exists_two (F := .of M) n (Graph.Base.legField_base (L := L) (n := n) ▸ h.leg_le)
  have small {h} (m : h ∈ (𝓜.sqFactor 𝓣).H) {I : Type} (l : Filter I) : h.matrixSizes.Agree l 1 1 := fun ε e => .of_forall fun _ => by
    simpa using (((𝓜.sqFactor 𝓣).isUnits.agrees_one h m).trans ((𝓜.sqFactor 𝓣).isUnits.agrees_one h m).symm ε e).exists
  have U : Volume.IsUnits (CoverField.of M).sqScaling (CoverField.of M).sqSizes Variety.late (1 : (ℕ →₀ ℝ) → _) :=
    ⟨fun m _ => ⟨0, fun ε e => by simpa using small m (hyperfilter ℕ).toFilter ε e⟩, fun m _ _ => by simpa using! small m (hyperfilter ℕ).toFilter,
      fun m _ _ _ => by simpa using! small m (hyperfilter ℕ).toFilter⟩
  have one (χ) : ((𝓜.sqFactor 𝓣).adjoin U fun _ m _ => small m _).isUnits.Agrees (0, χ) 1 := fun h m => by simpa using! 𝓣.isUnits_sq.agrees_one h m
  exact ⟨_, M, ⟨_, 𝓜, 𝓣, two, 1, U, fun _ m _ => small m _, fun i => ⟨0, le_rfl, fun t _ h m => by
    simpa [Grand.Sizes.Agree, Grand.Sizes.Within] using! (one (.single i t) h m).symm⟩⟩, rfl, e, h, one⟩

variable {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n}

theorem Core.IsFull.range_eq [Subsingleton (InfinitePlace (Fld n))] {T : Core 𝓖 𝓗 S} (full : T.IsFull) (h : Cover.ClassField.Receives n S.F) {ι : Type} [Finite ι]
    (A : full.source.Ω.Sub ι) : ∃ X, full.source.𝓚.emb none X = A := by
  obtain ⟨c, e⟩ := T.exists_square h
  have : full.host.field ≤ (Square.part full none).emb.range := iSup_le fun
    | none => le_rfl
    | some _ => (GaussianFoundations.Galois.SitedFieldEmbedding.range_le _).2 fun _ _ X => by rw [← Square.incl_emb, e, Square.incl_emb full]; exact GaussianFoundations.Galois.SitedFieldEmbedding.range_self ..
  obtain ⟨X, -, k⟩ := this (GaussianFoundations.Galois.SubField.incl_mem _ A)
  exact ⟨X, full.host.ext ((full.has.incl_emb none X).trans k)⟩

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] (T : Total 𝓖 𝓗 S) (full : T.IsFull)

def lowExp (φ : Exponent (Graph.base n)) (χ : ℕ →₀ ℝ) : full.source.E := Pi.single (some ()) (-φ) + Pi.single none (-(0, χ))

@[simp] theorem val_lowExp (p φ χ) : T.val p (full.hom.exp (T.lowExp full φ χ)) = (T.place p).1.det.val φ + Over.extra (T.place p).2 χ := by
  have : full.hom.exp (T.lowExp full φ χ) = exponent 𝓖 𝓗 S (Square.basic n (φ, χ)) :=
    (map_add ..).trans (.trans congr($(Square.expMap_single (g := Core.lower) ..) + $(Square.expMap_single (g := Core.lower) ..)) (Square.exponent_basic (φ, χ)).symm)
  rw [this, val_exponent]; simp [Over.val, Pair.val, Square.basic]

theorem exists_lowExp (ψ) : ∃ φ χ, ∀ p, T.val p (full.hom.exp ψ) = (T.place p).1.det.val φ + Over.extra (T.place p).2 χ := by
  obtain ⟨b, r, χ, e⟩ : ∃ b r χ, parts 𝓖 𝓗 S (full.hom.exp ψ) = (0, b, r, χ) := ⟨_, _, _, Prod.ext (by simp [parts, Core.IsFull.hom, expMap]) rfl⟩
  have k {n} [HasField n] (c : Chain n) (a) : c.val (anomalyExponent a) = c.fieldAnomaly a := by simp [anomalyExponent, Chain.fieldAnomaly]
  have leg (q : Pair n) : q.det.val (legs (Graph.base n) r) = q.chain.val (legs n r) := by
    simp only [legs, Fintype.linearCombination_apply, Fin.sum_univ_two, map_add, map_rat_smul, Matrix.cons_val, ← Chain.fieldMirror_val, k, ← Pair.first, ← Pair.second]; rfl
  exact ⟨-(legs _ r + b), -χ, fun p => by have := leg (T.place p).1; simp [val, back, e, Over.val, Pair.val] at this ⊢; linarith⟩

theorem exists_size : ∃ v, IsConvex v ∧ 0 ≤ v ∧ v ≤ majorant ∧ Counted.IsLimit (fun p => (T.val p).comp full.hom.exp) v ∧
    ∀ ψ, ∃ M, ∀ p, |T.val p (full.hom.exp ψ)| ≤ M * v p := by
  set val := fun p => (T.val p).comp full.hom.exp
  have mem (ψ) : (val · ψ) ∈ units T.P := (T.mem_units _).2 ⟨_, rfl⟩
  have eq (p φ χ) : val p (T.lowExp full φ χ) = _ := T.val_lowExp full p φ χ
  obtain ⟨k, C, bound⟩ := T.places.dets.bound
  obtain ⟨l, -, ψ, sum, cube⟩ := Build.exists_cube (Graph.base n) k
  choose M pos le using fun i => (IsDivisor.of_unit (mem (T.lowExp full 0 (.single i 1)))).exists_le
  let f : ℕ ⊕ ℕ → full.source.E := Sum.elim (T.lowExp full · 0) (fun i => T.lowExp full 0 (.single i ((1 / 2) ^ i / M i))) ∘ Sum.map ψ id
  obtain ⟨a, sum, le⟩ : ∃ a, Summable a ∧ ∀ i p, |val p (f i)| ≤ a i * majorant p := by
    refine ⟨Sum.elim (fun i => |C| * Build.size k (ψ i)) ((1 / 2) ^ ·), .sum _ (sum.mul_left |C|) summable_geometric_two, ?_⟩
    rintro (i | i) p <;> have := majorant_pos p
    · have := (ψ i).val.gauge_nonneg k
      simp only [f, Function.comp, Sum.map_inl, Sum.elim_inl, eq, map_zero, add_zero]
      grw [Chain.val_apply, bound, ← Build.gauge_le_size, ← le_abs_self C]
    · have z := pos i
      have := le i p
      simp only [f, Function.comp, Sum.map_inr, Sum.elim_inr, eq, map_zero, zero_add, Over.extra, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single,
        smul_eq_mul, one_mul, id] at this ⊢
      grw [abs_mul, this, abs_of_pos (by positivity)]; exact le_of_eq (by field_simp)
  obtain ⟨r, z, small⟩ := exists_pos_mul_lt one_pos |∑' i, a i|
  obtain ⟨q, z, qr⟩ := exists_rat_btwn z
  have sm (p ψ) : |val p (q • ψ)| = q * |val p ψ| := by rw [Val.map_rat, abs_mul, abs_of_pos z]
  have s (p) : Summable (|val p <| f ·|) := .of_nonneg_of_le (fun _ => abs_nonneg _) (le · p) (sum.mul_right _)
  obtain ⟨c, lim⟩ := isLimit_series mem (ψ := (q • f ·)) (sum.mul_left (q : ℝ)) fun i p => by grw [sm, le, mul_assoc]
  refine ⟨_, c, fun _ => tsum_nonneg fun _ => abs_nonneg _, fun p => ?_, lim, fun θ => ?_⟩
  · have := majorant_pos p
    simp only [sm, tsum_mul_left]
    grw [(s p).tsum_le_tsum (le · p) (sum.mul_right _), tsum_mul_right, le_abs_self (∑' i, a i), qr]; nlinarith
  let B : Submodule ℝ (T.P → ℝ) := ⟨⟨⟨{u | ∃ M, ∀ p, |u p| ≤ M * ∑' i, |val p (f i)|}, fun ⟨M, x⟩ ⟨N, y⟩ => ⟨M + N, fun p => by dsimp; grw [abs_add_le, x, y, add_mul]⟩⟩,
    0, by simp⟩, fun c _ ⟨M, x⟩ => ⟨|c| * M, fun p => by dsimp; grw [abs_mul, x, mul_assoc]⟩⟩
  suffices (val · θ) ∈ B from let ⟨M, h⟩ := this; ⟨M / q, fun p => (h p).trans_eq (by simp only [sm, tsum_mul_left]; field_simp)⟩
  obtain ⟨φ, χ, e⟩ := T.exists_lowExp full θ
  refine Set.mem_of_eq_of_mem (funext e) (B.add_mem (x := fun p => (T.place p).1.det.val φ) (y := fun p => Over.extra (T.place p).2 χ) ?_ ?_)
  · obtain ⟨r, z, small⟩ := exists_pos_mul_lt one_pos (Build.size l φ)
    obtain ⟨b, one, e⟩ := cube ⟨r • φ, by rw [Build.size_smul, abs_of_pos z, mul_comm]; exact small.le⟩
    refine (B.smul_mem_iff z.ne').1 ⟨1, fun p => ?_⟩
    have := (e (T.place p).1.det).norm_le_of_bounded ((s p).comp_injective Sum.inl_injective).hasSum fun i => by
      simpa [f, eq] using mul_le_of_le_one_left (abs_nonneg _) (one i)
    simpa using this.trans (tsum_comp_le_tsum_of_inj (s p) (fun _ => abs_nonneg _) Sum.inl_injective)
  · convert B.sum_mem (t := χ.support) fun i _ => B.smul_mem (χ i * M i / (1 / 2) ^ i) (x := (val · (f (.inr i))))
      ⟨1, fun p => (one_mul (∑' i, |val p (f i)|)).symm ▸ (s p).le_tsum (.inr i) fun _ _ => abs_nonneg _⟩ with p
    simp only [Finset.sum_apply, Over.extra, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by have := pos i; simp [f, eq, Over.extra]; field_simp

abbrev IsSize (v : T.P → ℝ) : Prop := IsConvex v ∧ 0 ≤ v ∧ v ≤ majorant ∧ Counted.IsLimit (fun p => (T.val p).comp full.hom.exp) v ∧ ∀ ψ, ∃ M, ∀ p, |T.val p (full.hom.exp ψ)| ≤ M * v p

theorem exists_bestSize : letI ball (v : T.P → ℝ) := ∃ k C, ∀ f p, |(T.place p).1.det.G f| ≤ f.gauge k * (C * v p)
    ∃ v, T.IsSize full v ∧ ((∃ w, T.IsSize full w ∧ ball w) → ball v) :=
  (em (∃ w, T.IsSize full w ∧ ∃ k C, ∀ f p, |(T.place p).1.det.G f| ≤ f.gauge k * (C * w p))).elim (·.imp fun _ => .imp_right fun k _ => k)
    fun no => (T.exists_size full).imp fun _ k => ⟨k, (absurd · no)⟩

def toBase : T.counted.Base 1 :=
  have h := (T.exists_bestSize full).choose_spec.1
  have k := full.exists_degree.choose_spec
  { source := full.source
    hom := full.hom
    real c ψ := let ⟨φ, χ, e⟩ := T.exists_lowExp full ψ
      ⟨T.lowExp full (c • φ) (c • χ), fun p => (T.val_lowExp ..).trans (.trans (by simp [Over.extra, mul_add]) (congrArg _ (e p).symm))⟩
    m := 2 * frank n - 2
    dim := by have := T.rank; omega
    polytope := k.1
    pos := k.2.choose_spec.1
    numbers := k.2.choose_spec.2
    convex := h.1
    nonneg := h.2.1
    le := h.2.2.1
    limit := h.2.2.2.1
    bound := h.2.2.2.2, .. }

end FormsAsCovers.Summit.Total
