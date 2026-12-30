import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.CellUltrapower
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.OneLeg
import Gln.GaussianModel.FormsAsCovers.NearClass.Matrices.DirectSums
noncomputable section
namespace FormsAsCovers.Summit.Prime.Residues
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Bound.Base Lin.Sub MeasureTheory Filter Topology
open GaussianFoundations.Galois (SubField)
open Grand.Volume (Exact const_iff)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {Z : Type} [MetricSpace Z] [MeasurableSpace Z] {R : Residues k Z}
  {x y a u v : R.ring} {σ : Z} {ε : ℝ} {T : Set Site} {n : ℕ}

variable (k) in
theorem swaps : k.Swaps ⊤ := (Exact.rich k).swaps_iff_le_exchangeable.2 fun _ _ X _ => Closed.mem_of_exact₂ k X

theorem mem_ring {x} : x ∈ R.ring ↔ ∀ σ, x ∈ integers (R.val σ) := by simp [mem_localRing]

theorem graph_res (σ) (x : R.ring) : (R.res σ x).graph = R.val σ x.1.graph := (has_value (mem_ring.1 x.2 σ)).symm

instance : SMul Laurent.Sym R.ring := ⟨fun g x => ⟨g • x.1, mem_ring.2 fun σ => ⟨g • R.res σ x, by simp [Has, R.val_perm, graph_res]⟩⟩⟩

@[simp] theorem coe_smul (g : Laurent.Sym) : (g • x).1 = g • x.1 := rfl

instance : MulSemiringAction Laurent.Sym R.ring where
  __ := Subtype.val_injective.distribMulAction R.ring.subtype.toAddMonoidHom fun _ _ => rfl
  smul_one _ := Subtype.ext (smul_one _)
  smul_mul _ _ _ := Subtype.ext (smul_mul' ..)

@[simp] theorem lies_coe : Lies T x.1 ↔ Lies T x := by simp only [Lies, Subtype.ext_iff, coe_smul]

instance : Nominal R.ring := ⟨fun x => lies_coe.1 (Nominal.lies x.1)⟩

theorem commute (h : x ⫫ y) : Commute x y := Subtype.ext (Apart.commute (x := x.1) (y := y.1) (by simpa [Laurent.Apart] using h))

theorem res_smul (g : Laurent.Sym) : R.res σ (g • x) = g • R.res σ x := Op.graph_inj.1 (by simp [graph_res, R.val_perm])

theorem res_const (h : k x.1.graph) : R.res σ x = x := Op.graph_inj.1 (by rw [graph_res, R.val_const σ h])

@[fun_prop] theorem continuous_res (x : R.ring) : Continuous (R.res · x) :=
  Op.isUniformEmbedding_graph.isInducing.continuous_iff.2 (by simpa only [Function.comp_def, graph_res] using R.continuous _)

variable (R) in
def con : Op k.lin →+* R.ring := (Grand.Variety.emb (Op k.lin) (Op Ω)).toRingHom.codRestrict _ fun c => const_mem le_top ((const_iff k).2 ⟨c, rfl⟩)

theorem const_con (c) : k (R.con c).1.graph := (const_iff k).2 ⟨c, rfl⟩

theorem con_smul (g : Laurent.Sym) (c) : R.con (g • c) = g • R.con c := Subtype.ext (map_smul (Grand.Variety.emb (Op k.lin) (Op Ω)) ..)

@[simp] theorem norm_con {K : Type} [OpField K] (φ : R.ring →+* K) (c) : ‖φ (R.con c)‖ = ‖c‖ := rank_hom (φ.comp R.con) c

variable (R) in
theorem exists_proj (X : Ω.Sub Unit) : ∃ e ∈ R.ring, e * e = e ∧ e.range = X ∧ k e.ker := by
  obtain ⟨p, -, rank⟩ := exists_idempotent (Op k.lin) (sub_nonneg.2 (rk_le_one X)) (sub_le_self _ (rk_nonneg X))
  obtain ⟨Q, const, rank⟩ : ∃ Q : Ω.Sub Unit, k Q ∧ rk Q = 1 - rk X := ⟨_, Grand.Volume.const_range k p, by simpa⟩
  obtain ⟨q, c, h⟩ := exists_transverse (Exact.rich k) le_top (swaps k) (N := X.prod Q) trivial (by simp [rank])
  have mem : k (pre q Q) := Class.map _ (Class.inf _ c (Class.comap _ const))
  have key (p : Spec Ω Ω) (fix : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, k X → p X = X) (e : p (X.prod Q) ⊓ p q.graph = ⊥) : p X ⊓ pre q Q = ⊥ := by
    rw [p.map_prod, fix c, fix const, ← rk_eq_zero, ← rk_kerAt, rk_eq_zero] at e
    exact bot_unique (e ▸ fun v m => mem_kerAt.2 (mem_prod.2 ⟨m.1, mem_pre.1 m.2⟩))
  have bot : X ⊓ pre q Q = ⊥ := key _ (fun _ => rfl) (h (.generic k))
  obtain ⟨e, i, range, ker⟩ := Op.exists_proj (X := X) (Y := pre q Q) <| .of_eq bot <| eq_of_le_of_rk_le le_top <| by
    have := (Stable.exc_img_eq_exc_pre q ⊤ Q).ge.trans (excess_mono₃ le_top le_rfl)
    rw [excess_of_ge₂ le_top, excess_of_ge₂ le_top] at this
    linarith [rk_sup_add_inf X (pre q Q), rk_eq_zero.2 bot, rk_le_one (⊤ : Ω.Sub Unit)]
  refine ⟨e, mem_ring.2 fun σ => mem_integers fun w m z => ?_, i, range, ker ▸ mem⟩
  have a := (R.val σ).le_comap (X := e.graph) (f := .snd) (Y := X) (Lin.Sub.map_le_iff.1 range.le) m
  have b := (R.val σ).le_comap (X := e.graph) (f := .snd - .fst) (Y := pre q Q) (ker ▸ fun v m => by
    have : e (v (.inl ())) = v (.inr ()) := (Op.rel_graph (v := v ∘ .inl) (w := v ∘ .inr)).1 (by simpa [Lin.Sub.Rel])
    simp [← this, Op.idem_apply i]) m
  rw [R.val_const σ mem] at b
  simpa using congrFun ((key _ (R.val_const σ) (h (R.pt σ))).le ⟨a, Set.mem_of_eq_of_mem (funext fun _ => by simp [z]) b⟩) ()

variable (R) in
theorem exists_columns (x : Op Ω) : ∃ (c : Op k.lin) (u : R.ring), c * c = c ∧ ‖c‖ = ‖x‖ ∧ x * R.con c * u = x := by
  obtain ⟨e, m, i, range, const⟩ := R.exists_proj x.ker
  obtain ⟨a, h⟩ := Grand.Volume.exists_range k const
  obtain ⟨b, reg⟩ := OpField.regular a
  refine ⟨a * b, 1 - ⟨e, m⟩, by rw [← mul_assoc, reg], ?_, Op.ext fun w => ?_⟩
  · have := congrArg rk h; have k := congrArg rk range
    simp only [Op.rk_range, Op.rk_ker, OpHom.rank_map] at this k
    rw [rank_mul_quasi reg]; linarith
  obtain ⟨z, eq⟩ : ∃ z, (R.con a).1 z = w - e w := Op.mem_range.1 (h.ge (x := fun _ => w - e w) (by simp [Op.idem_apply i]))
  change x ((R.con (a * b)).1 (w - e w)) = x w
  rw [← eq, ← Op.mul_apply (x := (R.con _).1), ← Subring.coe_mul, ← map_mul, reg, eq, map_sub, sub_eq_self]
  exact Op.mem_ker.1 (range.le (x := fun _ => e w) (by simp))

theorem exists_invertible (x : R.ring) : ∃ y : R.ring, IsUnit (x + y).1 ∧ ‖y.1‖ ≤ 1 - ‖x.1‖ := by
  obtain ⟨e, m, i, range, -⟩ := R.exists_proj x.1.ker
  obtain ⟨q, c, h⟩ := exists_transverse (Exact.rich k) le_top (swaps k) (N := x.1.ker.prod x.1.range) trivial (by simp)
  refine ⟨⟨q * e, mul_mem (const_mem le_top c) m⟩, isUnit_of_ker (Op.ker_eq_bot.2 ((injective_iff_map_eq_zero _).2 fun w (z : x.1 w + q (e w) = 0) => ?_)),
    (rank_mul_le_right q e).trans (by simpa using (congrArg rk range).le)⟩
  have bot : kerAt (x.1.ker.prod x.1.range) q = ⊥ := by rw [← rk_eq_zero, rk_kerAt, rk_eq_zero]; exact h (.generic k)
  have : e w = 0 := congrFun (bot.le (x := fun _ => e w) (mem_kerAt.2 (mem_prod.2 ⟨range.le (by simp),
    Op.mem_range.2 ⟨-w, by simpa [neg_eq_iff_add_eq_zero]⟩⟩))) ()
  exact ((Op.mem_range_idem i).1 (range.ge (x := fun _ => w) (by simpa [this] using z))).symm.trans this

structure IsColon (a v g : R.ring) : Prop where
  unit : IsUnit g.1
  solves : ∃ q, (v * q - a) * g = v
  dvd {x : R.ring} : v ∣ a * x → g ∣ x

def colon (a v : R.ring) : R.ring := Classical.epsilon (IsColon a v)

theorem isColon (a : R.ring) (h : IsUnit v.1) : IsColon a v (colon a v) := Classical.epsilon_spec <| by
  obtain ⟨q, c, z, m, e⟩ := exists_const (E := .range R.pt) (Exact.rich k) le_top (swaps k) (x := h.unit⁻¹.1 * a) trivial
  have unit := isUnit_iff_rank.2 ((Laurent.rank_le_one z).antisymm (by simpa [e] using rank_mul_le_right (q - h.unit⁻¹.1 * a) z))
  refine ⟨⟨z, m⟩, unit, ⟨⟨q, const_mem le_top c⟩, Subtype.ext (by simpa [← mul_assoc, mul_sub] using congrArg (v.1 * ·) e)⟩,
    fun {x} ⟨y, eq⟩ => ⟨⟨q, const_mem le_top c⟩ * x - y, Subtype.ext ((isUnit_of_mul (e ▸ isUnit_one)).mul_left_cancel ?_)⟩⟩
  change _ = _ * (z * (q * x - y))
  rw [← mul_assoc _ z, e, one_mul, sub_mul, mul_assoc, ← Subring.coe_mul _ a, eq]; simp [← mul_assoc]

variable (R) in
def miss (a v : R.ring) (σ : Z) : ℝ := 1 - ‖R.res σ (colon a v)‖

@[fun_prop] theorem continuous_miss : Continuous (R.miss a v) := by unfold miss; fun_prop

theorem miss_mem : R.miss a v σ ∈ Set.Icc 0 1 := by simp [miss, Laurent.rank_le_one]

theorem exists_solution (a) (u : IsUnit v.1) : ∃ h, a * colon a v = v * h ∧ ∀ σ, R.miss a v σ ≤ ‖R.res σ h‖ := by
  obtain ⟨q, e⟩ := (isColon a u).solves
  refine ⟨q * colon a v - 1, by rw [mul_sub, mul_one]; nth_rw 4 [← e]; noncomm_ring, fun σ => ?_⟩
  have := norm_sub_le (R.res σ q * R.res σ (colon a v)) (R.res σ (q * colon a v - 1))
  grw [rank_mul_le_right] at this
  simpa [miss, add_comm] using this

theorem miss_le (u : IsUnit v.1) (h : v ∣ a * x) : R.miss a v σ ≤ 1 - ‖R.res σ x‖ := by
  obtain ⟨y, rfl⟩ := (isColon a u).dvd h
  grw [miss, map_mul, rank_mul_le_left]

theorem miss_triangle (a) (p : IsUnit u.1) (q : IsUnit v.1) (σ) : R.miss a v σ ≤ R.miss a u σ + R.miss u v σ := by
  obtain ⟨⟨h, x, -⟩, j, y, -⟩ := And.intro (exists_solution a p) (exists_solution u q)
  obtain ⟨⟨l, z, -⟩, c, e⟩ := And.intro (exists_solution h (isColon u q).unit) (isColon h (isColon u q).unit).solves
  have := rank_mul_le_right (R.res σ (colon u v * c - h)) (R.res σ (colon h (colon u v)))
  rw [← map_mul, e] at this
  grw [miss_le q (x := colon a u * colon h (colon u v)) ⟨j * l, by rw [← mul_assoc, x, mul_assoc, z, ← mul_assoc, y, mul_assoc]⟩, map_mul, miss, miss]
  linarith [rank_sylvester (R.res σ (colon a u)) (R.res σ (colon h (colon u v)))]

theorem exists_general (l : ∀ σ, ‖R.res σ y‖ ≤ ‖R.res σ x‖) (p : 0 < ε) : ∃ q, ∀ σ, ‖R.res σ y‖ ≤ ‖R.res σ (x * q * y)‖ + ε := by
  classical
  let X (p : Bound.Base.Point k) := (p.val y.1.graph).map .snd
  let Y (p : Bound.Base.Point k) := (p.val x.1.graph).comap .inl
  obtain ⟨_, _, N, C, -, h⟩ : Tame ⊤ X := (Tame.val trivial).map _
  obtain ⟨q, c, h⟩ := Bound.Base.exists_general (Exact.rich k) le_top (swaps k) (X := fun p => if rk (X p) + rk (Y p) ≤ 1 then X p else ⊥) (Y := Y)
    ⟨_, _, N, C, trivial, fun p φ ψ => by beta_reduce; split; exacts [h .., by simp; positivity]⟩ ((Tame.val trivial).comap _)
    (fun p => by split; exacts [‹_›, by simpa using rk_le_one _]) p
  refine ⟨⟨q, const_mem le_top c⟩, fun σ => ?_⟩
  have e : X (R.pt σ) = (R.res σ y).range ∧ Y (R.pt σ) = (R.res σ x).ker := by simp only [Op.range, Op.ker, graph_res]; exact ⟨rfl, rfl⟩
  have := h (R.pt σ)
  rw [e.1, e.2, ite_eq_left (by simp only [Op.rk_range, Op.rk_ker]; linarith [l σ])] at this
  rw [← Op.rk_range (x := R.res σ (_ * _)), mul_assoc, map_mul, map_mul, ← img_range, rk_img, ← img_range, Stable.exc_img_eq_exc_pre, excess_eq_rank_sub_rank_inf₂, Op.rk_range]
  change rk ((R.res σ y).range ⊓ pre (R.res σ ⟨q, const_mem le_top c⟩) _) ≤ ε at this
  linarith

theorem exists_block {p : Op k.lin} (i : p * p = p) (l : ∀ σ, ‖p‖ ≤ ‖R.res σ x‖) (pos : 0 < ε) :
    ∃ a b, ∀ σ, 1 - ε ≤ ‖R.res σ (a * x * b + R.con (1 - p))‖ := by
  obtain ⟨b, h⟩ := exists_general (x := x) (y := R.con p) (by simpa) (half_pos pos)
  obtain ⟨a, j⟩ := exists_general (x := R.con p) (y := x * b * R.con p) (fun σ => by grw [map_mul, rank_mul_le_right]) (half_pos pos)
  refine ⟨R.con p * a, b * R.con p, fun σ => ?_⟩
  have I : R.res σ (R.con p) * R.res σ (R.con p) = R.res σ (R.con p) := by simp only [← map_mul, i]
  rw [map_add, rank_add_of_blocks (e := R.res σ (R.con p)) (f := R.res σ (R.con p)) (by simp [← mul_assoc, I]) (by simp [mul_sub, I]) (by simp [mul_assoc, I])
    (by simp [sub_mul, I]), norm_con, rank_one_sub i]
  specialize h σ; specialize j σ
  simp only [mul_assoc, norm_con] at h j ⊢; linarith

structure Squares (n : ℕ) (x v : R.ring) : Prop where
  eq : ∃ a b : Fin n → R.ring, v = ∑ l, a l * x * b l
  norm {K : Type} [OpField K] (φ : R.ring →+* K) : ‖φ v‖ = n * ‖φ x‖

theorem Squares.excess_img_le_mul_of_squares {L : Lin} [Ranked L] {ρ : R.ring →+* Op L} {X Y} (q : Squares n x v) (h : ∀ a, Keeps (ρ a) X) (j : ∀ a, Keeps (ρ a) Y) :
    exc (img (ρ v) X) Y ≤ n * exc (img (ρ x) X) Y := by
  obtain ⟨a, b, rfl⟩ := q.eq
  refine (Finset.le_sum_of_subadditive (fun x => exc (img (ρ x) X) Y) (by simp [excess_eq_zero₂.2 bot_le]) (fun _ _ => by grw [map_add, img_add_le, excess_sup_le₂]) ..).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun l _ => ?_).trans_eq (by rw [Finset.card_fin, nsmul_eq_mul]))
  simp only [map_mul, img_mul]
  exact (excess_mono₃ (img_mono (img_mono (h _))) (j _)).trans (Stable.exc_img_img_le ..)

theorem IsRow.exists_square : R.IsRow n x → ∃ v, Squares n x v := by
  rintro ⟨_, const, i, rank, left⟩
  obtain ⟨p, rfl⟩ := (const_iff k).1 const
  replace i : p * p = p := OpHom.injective _ ((map_mul ..).trans i)
  obtain ⟨c, u, -, size, e⟩ := R.exists_columns x
  obtain ⟨a, b, rfl⟩ := exists_factor (x := c) (y := p) (by simpa [size, left] using rank_mul_le_left (Grand.Variety.emb _ (Op Ω) p) x)
  replace e : x * R.con (a * p * b) * u = x := Subtype.ext e
  replace left : R.con p * x = x := Subtype.ext left
  obtain ⟨A, -⟩ := Near.Cells.exists_copies (n := n) i (by simpa using rank.le) Set.countable_empty (by simpa using Nominal.lies p)
  refine ⟨_, ⟨(R.con <| A.a ·), fun l => R.con (a * p * A.b l), rfl⟩, fun φ => ?_⟩
  let C : Near.Cells.Copies n (φ (R.con p)) := ⟨(φ <| R.con <| A.a ·), (φ <| R.con <| A.b ·), fun j l => by simp only [← map_mul, A.mul]; split <;> simp⟩
  refine .trans (by simp [Near.Cells.Copies.sum_apply, C, mul_assoc]) ((C.rank_sum C (x := φ (x * R.con (a * p))) (by rw [← map_mul, ← mul_assoc, left])
    (by simp only [← map_mul, mul_assoc, i])).trans (congrArg _ (le_antisymm (by grw [map_mul, rank_mul_le_left]) ?_)))
  nth_rw 1 [← e]; grw [map_mul R.con, ← mul_assoc, map_mul, map_mul, rank_mul_le_left, rank_mul_le_left]

end FormsAsCovers.Summit.Prime.Residues
