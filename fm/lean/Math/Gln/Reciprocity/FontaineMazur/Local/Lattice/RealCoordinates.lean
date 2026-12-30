import Gln.Reciprocity.FontaineMazur.Local.Lattice.RepresentationBoxes
import Gln.Reciprocity.FontaineMazur.Local.Lattice.RealDigitAction

noncomputable section

open Real NumberField Filter FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Boxes
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Lattice

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : Rep T B ι} {σ : InfinitePlace B.E} {real : Prop} {S : Scale ℕ} {M : ℕ → ℕ} {r r' : ℕ → InfinitePlace B.E → ℝ} {x g : ℕ → Pt K}

theorem readable_coarse (k : ℕ) : Readable B real k 1 := .inl rfl

theorem IsShape.of_near {n} (h : IsShape S n M r) (near : ∀ w, S.Small fun k => |r' k w - r k w|) : IsShape S n M r' := by
  have : S.Small fun k => |∑ w, 2 * r' k w - ∑ w, 2 * r k w| := (small_sum (s := .univ) fun w _ => (near w).const_mul 2).mono fun k => by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs ..).trans (by simp [← mul_sub])
  exact ⟨(h.lower.add this).mono fun _ => by grw [← neg_le_abs]; linarith, (h.upper.add this).mono fun _ => by grw [← le_abs_self]; linarith⟩

theorem IsShape.coarse {n} (h : IsShape S n M r) : IsShape S n (fun _ => 1) r :=
  ⟨h.lower.mono fun k => by simp only [Nat.cast_one, log_one]; linarith [log_natCast_nonneg (M k)], h.upper⟩

theorem Rep.mildMat_matrix (mem : ∀ k, T.gal (g k).sheet ∈ V.sub) (small : S.Small fun k => |(g k).u|) :
    MildMat S fun k => V.matrix k (g k) := fun j l => ⟨_, small.const_mul |V.β|, fun k => by
  refine (norm_mul_le_of_le (Complex.norm_of_nonneg (exp_pos _).le).le (V.norm_le (mem k) j l)).trans ?_
  rw [mul_one, ← abs_mul]; gcongr; exact le_abs_self _⟩

namespace Far

variable (F : Far V σ real) [OverLevels S] [∀ k, NeZero (M k)] (ok : ∀ k, Readable B real k (M k))
  (shape : IsShape levels (fun k => k) M r) (shape' : IsShape levels (fun k => k) M r') (far : ∀ k, 3 * F.far k ≤ (x k).u)

abbrev coarse := F.point readable_coarse shape.coarse

variable (S) in
include far in
theorem arrow_forget : S.Arrow (P := fun _ => G.points) (fun _ m => (m.1, 0)) (fun k => F.point ok shape k (x k))
    fun k => F.coarse shape k (x k) := by
  obtain ⟨_, _, C, system, bar⟩ := F.isBox S ok shape far
  refine bar.arrow ((F.admits S readable_coarse shape.coarse).isBar (F.isBox S _ shape.coarse far)
    ⟨system.tame, system.total, ?_, fun k => ?_⟩) (isAlmostHom_of_add (by simp)) (maps_of_mem ?_)
  · obtain ⟨top, fits, small, le⟩ := system.fits
    simp only [F.bad_eq, F.far_eq, F.gauge_eq] at fits le ⊢
    refine ⟨top, fun k c v ne => (fits k c v ne).imp_right <| .imp_right <| .imp_right <| lt_of_le_of_lt ?_, small, le⟩
    simp only [Gauge.dist, Tower.gauge_len]
    gcongr <;> first | exact T.lieDist_nonneg .. | exact NeZero.pos (M k)
  · obtain ⟨a, ha, b, hb, cls, mem, pos, le⟩ := system.spans k
    refine ⟨a, ha, b, hb, cls, mem, pos, fun j => (le j).trans (inv_anti₀ (by positivity) ?_)⟩
    rw [log_card_reg, log_card_reg]; gcongr; exact NeZero.pos (M k)
  · rintro j _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, Prod.ext (by simp only [F.ρ_eq]; rfl) (Subsingleton.elim ..)⟩

variable {β : ℕ → G.points.Pairing} [∀ k, (β k).IsLocal] (E : Elements S (P := fun _ => G.points) β)
  {m : E.El fun k => Matrix ι ι (Res B k)} {z : E.El fun k => Matrix ι ι (RealDigits (M k))}

variable (x) in
def Misses (kind : Bool) : Prop := ∀ p ∈ E.group fun k => F.point ok shape k (x k),
  E.map (fun k => QuotientAddGroup.mk' (tails ι (M k) kind (power B k (cutAt k (M k) (r k) kind)))) p = 0 → p = 0

variable [S.Moderate (Res B)] [S.Moderate fun k => ZMod (M k)]

local instance : S.Moderate fun _ => ZMod 1 := moderate_const

variable {F ok shape E} in
theorem Misses.graph (h : F.Misses x ok shape E true) (mem : E.pair 0 z ∈ E.group fun k => F.point ok shape k (x k)) : z = 0 :=
  (E.pair_eq_zero.1 <| h _ mem <| E.map_eq_zero_of_ker_le (f := fun _ => .fst _ _)
    (fun k a (e : a.1 = 0) => (QuotientAddGroup.eq_zero_iff _).2 fun j l => ⟨by simp [entry, e], trivial⟩) (by simp)).2

include far

theorem misses_of_deep {δ : ℕ → Λ} (E : Elements S (P := fun _ => G.points) fun k => G.pairingAt (δ k))
    (deep : S.Small fun k => (x k).u - log (size (δ k))) (kind : Bool) : F.Misses x ok shape E kind := fun p mem zero => by
  obtain ⟨p, rfl⟩ := E.exists_map (f := fun k => (tails ι (M k) kind (power B k (cutAt k (M k) (r k) kind))).subtype)
    (fun k b h => ⟨⟨b, (QuotientAddGroup.eq_zero_iff _).1 h⟩, rfl⟩) zero
  exact F.eq_zero_of_inner ok shape E far deep ((F.admits S ok shape).inner_tails (F.isBox S ok shape far) kind) (fun _ a => a.2) mem

theorem mem_coarse (mem : E.pair m z ∈ E.group fun k => F.point ok shape k (x k)) : E.pair m 0 ∈ E.group fun k => F.coarse shape k (x k) := by
  simpa using (F.arrow_forget S ok shape far).map_mem (fun _ => .prodMap (.id _) 0) mem

theorem exists_coordinates (miss : F.Misses x ok shape E true) (mem : E.pair m 0 ∈ E.group fun k => F.coarse shape k (x k)) :
    ∃ z, E.pair m z ∈ E.group fun k => F.point ok shape k (x k) := by
  have := F.isCrudeSubgroup S ok shape far
  have := F.isCrudeSubgroup S readable_coarse shape.coarse far
  obtain ⟨p, hp, e⟩ := E.surjOn_of_injOn (E.group fun k => F.point ok shape k (x k)) (E.group fun k => F.coarse shape k (x k))
    (E.map fun _ => .prodMap (.id _) 0) (E.forall_pair.2 fun m z h => by simpa using F.mem_coarse ok shape far E h)
    (E.forall_pair.2 fun m z h e => by
      obtain rfl : m = 0 := by simpa using e
      rw [miss.graph h, E.pair_zero])
    ((F.dim_eq _ _ E far).trans (F.dim_eq ok shape E far).symm).le _ mem
  obtain rfl : E.fst p = m := by simpa using e
  exact ⟨E.snd p, by simpa using hp⟩

theorem flat_mem (sub : ∀ k, T.gal (g k).sheet ∈ V.sub) (small : S.Small fun k => |(g k).u|) (far' : ∀ k, 3 * F.far k ≤ (x k * g k).u)
    (mem : E.pair m z ∈ E.group fun k => F.point ok shape k (x k * g k)) :
    E.pair (E.map (fun k => .mulLeft ((V.adic (T.gal (g k).sheet)).map (Ideal.Quotient.mk _))) m)
      (leftMap E (fun k => ((exp (V.β * (g k).u) : ℝ) : ℂ) • V.real (g k).sheet) z) ∈ E.group fun k => F.point ok shape k (x k) := by
  have := F.isCrudeSubgroup S ok shape far
  have := F.isCrudeSubgroup S ok shape far'
  have mild := V.mildMat_matrix sub small
  have := (F.arrow_flat S ok shape sub small far far').inducedElementHom_mem_group (isAlmostHom_act mild mildMat_one) mem
  rwa [almostHomMap_act E mild] at this

theorem scale_mem {a : ℕ → 𝓞 B.E} (ha : Sized S (fun k w => r' k w - r k w) fun k (_ : Unit) => B.emb (a k))
    (mem : E.pair m z ∈ E.group fun k => F.point ok shape k (x k)) :
    E.pair (E.map (fun k => DistribSMul.toAddMonoidHom _ (algebraMap _ B.Adic (a k))) m)
      (leftMap E (fun k => ((exp (r k σ - r' k σ) : ℝ) * B.emb (a k) σ) • 1) z) ∈ E.group fun k => F.point ok shape' k (x k) := by
  have := F.isCrudeSubgroup S ok shape far
  have := F.isCrudeSubgroup S ok shape' far
  have mild : MildMat S fun k => number B σ k (r' k - r k) (a k) • (1 : Mat ι (Res B k)) := mildMat_one.smul <|
    have ⟨c, hc, le⟩ := ha
    hc.mono fun k => by rw [norm_number, div_le_iff₀ (exp_pos _)]; exact le k () σ
  have := (F.arrow_scale S ok shape shape' far ha).inducedElementHom_mem_group (isAlmostHom_act mild mildMat_one) mem
  rw [almostHomMap_act E mild, E.map_congr (g := fun k => DistribSMul.toAddMonoidHom _ (algebraMap _ B.Adic (a k))) fun k m => by
    ext j l
    simp only [Matrix.smul_one_eq_diagonal, Matrix.diagonal_map Prod.fst_zero, AddMonoidHom.coe_mulLeft, Matrix.diagonal_mul]
    exact (Algebra.smul_def (algebraMap _ B.Adic (a k)) (m j l)).symm] at this
  simpa only [Matrix.smul_one_eq_diagonal, Matrix.diagonal_map Prod.snd_zero, number, Pi.sub_apply, neg_sub] using this

theorem mem_kernel_iff (near : ∀ w, S.Small fun k => |r k w - narrow σ (r' k) (M k) w|) (miss : F.Misses x ok shape E true)
    (miss' : F.Misses x ok shape' E false) :
    (E.pair m 0 ∈ E.group fun k => F.point ok shape' k (x k)) ↔ E.pair m 0 ∈ E.group fun k => F.coarse shape k (x k) := by
  have := F.isCrudeSubgroup S ok shape' far
  have := F.isCrudeSubgroup S readable_coarse shape.coarse far
  have total := small_sum (s := .univ) fun w _ => near w
  suffices e : (E.group fun k => F.coarse shape k (x k)).comap (E.map fun _ => .inl _ _) =
      (E.group fun k => F.point ok shape' k (x k)).comap (E.map fun _ => .inl _ _) by
    simpa using (SetLike.ext_iff.1 e m).symm
  refine E.eq_of_le_of_dim_le (fun m mem => ?_) ?_
  · obtain ⟨z, mem⟩ := F.exists_coordinates ok shape far E (m := m) miss (by simpa using mem)
    have := F.scale_mem ok shape shape' far E (a := fun _ => 1) (sized_of_small total fun k _ w => by
      have := (le_abs_self _).trans (Finset.single_le_sum (f := fun w => |r k w - narrow σ (r' k) (M k) w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w))
      have : narrow σ (r' k) (M k) w ≤ r' k w := sub_le_self _ (by positivity)
      simp only [map_one, Pi.one_apply, norm_one, one_le_exp_iff]; linarith) mem
    rw [leftMap_eq_zero E z fun j l => ⟨_, near σ, fun k => ?_⟩, E.map_congr (g := fun _ => .id _) (by simp)] at this
    · simpa using this
    obtain rfl | ne := eq_or_ne j l
    · simp only [map_one, Pi.one_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.norm_of_nonneg (exp_pos _).le]
      rw [← exp_log (precision_pos (M k)), ← exp_add, exp_le_exp]
      exact le_trans (by simp [narrow]; linarith) (le_abs_self _)
    · simp [ne, (exp_pos _).le]
  · have : S.Moderate fun k => Res B k ⧸ power B k (cutAt k (M k) (r' k) false) :=
      ‹S.Moderate (Res B)›.of_surjective _ fun _ => Ideal.Quotient.mk_surjective
    let f (k : ℕ) := ((Ideal.Quotient.mk (power B k (cutAt k (M k) (r' k) false))).mapMatrix (m := ι)).toAddMonoidHom
    refine (E.dim_le_of_injOn _ ⊤ (E.map f) (fun _ _ => trivial) fun m mem zero => ?_).trans <| le_trans ?_ <|
      E.dim_le_of_surjOn _ (E.group fun k => F.coarse shape k (x k)) (E.map fun _ => .inl _ _) fun p mem => ?_
    · refine E.map_injective (f := fun k => .inl _ (Matrix ι ι (RealDigits (M k)))) (fun _ _ _ e => congrArg Prod.fst e) ?_
      rw [map_zero]
      refine miss' _ mem ?_
      rw [← E.comp_map]
      exact E.map_eq_zero_of_ker_le (fun k a e => (QuotientAddGroup.eq_zero_iff _).2 fun j l =>
        ⟨Ideal.Quotient.eq_zero_iff_mem.1 (congrFun₂ e j l), rfl⟩) zero
    · rw [E.dim_top, coarse, F.dim_eq readable_coarse shape.coarse E far]
      refine E.value_le_of_le (((OverLevels.small (shape'.small_cutAt false)).add (total.const_mul 2)).const_mul (Fintype.card ι ^ 2)) fun k => ?_
      change log (Nat.card (ι → ι → _)) ≤ _
      rw [Nat.card_fun, Nat.card_fun, ← pow_mul, Nat.cast_pow, log_pow, log_card_quotient_power (show cutAt .. ≤ k from min_le_left ..),
        ← mul_add, ← sq, Nat.cast_pow, Nat.card_eq_fintype_card, cond_false, ← sum_narrow σ]
      gcongr
      have : ∑ w, 2 * narrow σ (r' k) (M k) w ≤ ∑ w, 2 * r k w + 2 * ∑ w, |r k w - narrow σ (r' k) (M k) w| := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun w _ => by linarith [neg_abs_le (r k w - narrow σ (r' k) (M k) w)]
      linarith [neg_abs_le (∑ w, 2 * narrow σ (r' k) (M k) w - cutAt k (M k) (r' k) false * B.unit)]
    · have : E.map (fun _ => .inl _ _) (E.fst p) = p := E.map_map_eq_self (fun _ _ => Prod.ext rfl (Subsingleton.elim ..)) p
      exact ⟨E.fst p, by rwa [AddSubgroup.mem_comap, this], this⟩

end Far

end FontaineMazurTheory.Local.Lattice
