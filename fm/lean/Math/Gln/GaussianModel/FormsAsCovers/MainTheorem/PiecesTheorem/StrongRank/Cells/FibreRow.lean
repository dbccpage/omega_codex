import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Cells.SpecialFibre

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Ground.Cell (limit)
open Generic (gap koszul)
open scoped ENNReal

local notation "Cvx" => Grand.Limit.IsConvex

variable {B : Ground} {P ν : Type} [Limit.Divisors P] {d N K W m : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h}
  {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} {X Y Z X₁ Y₁ : c.Sub} {a : Deg H} {C l L ε : ℝ}

theorem idem_map {K : Type} [Ring K] {𝓡 : Subring K} {n} {E : Matrix (Fin n) (Fin n) 𝓡} (e : E * E = E) : E.map 𝓡.subtype * E.map 𝓡.subtype = E.map 𝓡.subtype := by rw [← Matrix.map_mul, e]

set_option maxHeartbeats 600000 in
theorem fixed_iff {K₀ K : Type} [OpField K₀] [OpField K] {𝓡 : Subring K₀} (ρ : Strong.Rep K 𝓡) {n} {x : Matrix Unit (Fin n) 𝓡} {y : Matrix (Fin n) Unit 𝓡} {D : Matrix Unit Unit 𝓡} {e : K}
    (one : y * D * x * y * D = y * D) (two : D * (x * y * D) = x * y * D) (back : y * x * y = y) (mem : ∀ t : Unit → K, e ∣ t () ↔ t ∈ power ρ.top _ ∧ (1 - D).map ρ.ψ *ᵥ t ∈ power ρ.bot _)
    {v} (row : v ∈ Mx.img ((y * x).map ρ.ψ)) : v ∈ Mx.img (y.map ρ.ψ * diagonal fun _ : Unit => e) ↔ v ∈ ρ.fixed (y * D * x) := by
  have go {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {M : Matrix β α 𝓡} {E : Matrix α α 𝓡} {E' : Matrix β β 𝓡} {v : α → K} (e : E' * M * E = M * E)
      (l : v ∈ power ρ.top _ ∧ (1 - E).map ρ.ψ *ᵥ v ∈ power ρ.bot _) : M.map ρ.ψ *ᵥ v ∈ power ρ.top _ ∧ (1 - E').map ρ.ψ *ᵥ M.map ρ.ψ *ᵥ v ∈ power ρ.bot _ := ⟨ρ.mem_top M l.1, by
    have := ρ.mem_bot ((1 - E' : Matrix β β 𝓡) * M) l.2
    rw [mulVec_mulVec, ← Matrix.map_mul] at this ⊢
    rwa [Matrix.mul_sub, Matrix.mul_one, show (1 - E' : Matrix β β 𝓡) * M * E = 0 by rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, e, sub_self], sub_zero] at this⟩
  refine ⟨fun ⟨t, k⟩ => ρ.mem_fixed.2 ?_, fun k => ?_⟩
  · rw [← k, Mx.lin_apply, ← mulVec_mulVec]; exact go one ((mem _).1 (by simp))
  obtain ⟨t, l⟩ := (mem _).2 (go (M := x) (E := y * D * x) (E' := D) (by simpa only [← Matrix.mul_assoc] using congrArg (· * x) two) (ρ.mem_fixed.1 k))
  obtain ⟨w, k⟩ := row
  refine ⟨fun _ => t, ?_⟩
  rw [Mx.lin_apply, ← mulVec_mulVec, show (diagonal (fun _ => e) *ᵥ fun _ : Unit => t) = x.map ρ.ψ *ᵥ v from funext fun _ => (mulVec_diagonal ..).trans l.symm, ← k]
  simp only [Mx.lin_apply, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.mul_assoc, back]

namespace Term
variable (S : F.Term p R f Θ W) (O : CellChoice f c) {T U : Set Site} (Λ : SheafLayout (B.rows ∪ T) U (R.twist S.cv)) {z : Op A.L} {Z' : c.Sub} (u : c.IsSub U Z) (u' : c.IsSub U Z') (le : Z ≤ Z')

theorem gives (m) : ((R.twist S.cv).acts h Λ.J).Gives (Λ.rep (m := m) h u u' le (O.φ m)).ψ (((R.twist S.cv).cone h c m).map (O.φ m)) := fun p q k =>
  Matrix.ext fun i j => congrArg (O.φ m) (Λ.ψ_act h p q k c m i j (congrFun₂ ((R.twist S.cv).gives h Λ.J p q k) i j))

theorem local_one (q : Cvx a.1) (i j) : B.IsLocal (A.ι (Q.act (a + S.o) (a + S.o) 1 i j)) ∧ Lies B.rows (Q.act (a + S.o) (a + S.o) 1 i j) :=
  ⟨Q.isLocal (.one (up S.cv q)) i j, ((lies_scalar 1 (.one (up S.cv q))).apply i).apply j⟩

abbrev raised (G : Generic.Part ((R.twist S.cv).nearCone Λ.J).module) := ((R.twist S.cv).base h Λ.J).up ((R.twist S.cv).farChart h Λ.J) G

abbrev fibre (G : Generic.Part ((R.twist S.cv).nearCone Λ.J).module) : (S.weak O).Parts := fun m =>
  ((R.twist S.cv).farChart h Λ.J).special h.matrices (Λ.rep (m := m) h u u' le (O.φ m)) (Acts.Gives.chart (S.gives O Λ u u' le m)) (S.raised Λ G)

variable {S Λ} {G : Generic.Part ((R.twist S.cv).nearCone Λ.J).module}

theorem raised_iff (q : Cvx a.1) {M : Matrix Unit (Fin (Q.n (a + S.o))) (Op A.L)} (row : ∀ v, v ∈ G.row a ↔ (M * S.π.app (a + S.o)) *ᵥ ((R.twist S.cv).nearCone Λ.J).val q v = 0) (v) :
    (((R.twist S.cv).farChart h Λ.J).proj h.matrices (S.raised Λ G) q).map h.ring.subtype *ᵥ v = v ↔
      ((R.twist S.cv).acts h Λ.J a a 1).map h.ring.subtype *ᵥ v = v ∧ M.map A.ι *ᵥ (S.π.app (a + S.o)).map A.ι *ᵥ v = 0 := by
  have o := 𝕐.all.one_mem_sub a
  rw [(R.twist S.cv).gives h Λ.J q q o, mulVec_mulVec, ← Matrix.map_mul]
  let β := (R.twist S.cv).base h Λ.J
  refine proj_iff (T := (M * S.π.app (a + S.o)).map A.ι) ((R.twist S.cv).gives h Λ.J) _ q (fun v => (β.mem_up ((R.twist S.cv).farChart h Λ.J) q v).trans ?_) v
  exact fixed_map (E := (β.I.proj splits_top G q).map (Subring.subtype ⊤)) A.ι.toRingHom
    ⟨idem_map (splits_top _).choose_spec.1, (((R.twist S.cv).nearCone Λ.J).mul q q q o o).trans (congrArg _ (mul_one _)),
      (Matrix.mul_assoc ..).trans (congrArg _ ((congrArg (fun s => _ * R.act _ _ fun _ => s) (moveHom Λ.J).map_one).trans (S.π.one (up S.cv q))))⟩
    (proj_iff (S := β.T) (C := (R.twist S.cv).nearCone Λ.J) (fun _ _ _ => rfl) splits_top q row) ((((R.twist S.cv).farCone Λ.J).val_step q q o v).symm.trans (Weak.Cone.val_eq ..))

variable (Λ) in
theorem far (t) : Q.site (Λ.J t) ∉ T := fun n => (Λ.off (even t)).1 (.inr (by rw [← Λ.site t]; rwa [S.site] at n))

variable (S Λ z a G) in
def IsRow : Prop := ∃ (x : Matrix Unit (Fin (Q.n (a + S.o))) (Op A.L)) (y : Matrix _ Unit (Op A.L)), (∀ i j, B.IsLocal (A.ι (x i j)) ∧ Lies B.rows (x i j)) ∧
  (∀ i j, B.IsLocal (A.ι (y i j)) ∧ Lies B.rows (y i j)) ∧ y * x = Q.act _ _ 1 ∧ (y * x * y = y ∧ x * y * x = x) ∧ (∃ t, z * (x * y) () () = t * z) ∧
  (∀ q v, v ∈ G.row a ↔ (z • x * S.π.app (a + S.o)) *ᵥ ((R.twist S.cv).nearCone Λ.J).val q v = 0) ∧ ∀ {c} (O : CellChoice f c) {X} m q, S.tuple.IsTrue c X →
    (S.sub O X m).row a = (Mx.img (look m Q O y * diagonal fun _ : Unit => O.φ m (od (proj X m)))).comap (S.down m O q)

variable (Λ) in
set_option maxHeartbeats 1000000 in
theorem isRow (k : S.tuple.IsKernel T z) {n} (mem : n ∈ Icc 1 W) : S.IsRow (a := n • Θ.𝔹.h) Λ z (F.generic p T S.π S.cv Λ.J z) := by
  obtain ⟨t, e, -⟩ := S.rows n mem
  obtain ⟨i, e⟩ : ∃ i : Finset (Fin (d + 1)) × ν, n • Θ.𝔹.h + S.o = g i.2 + #i.1 • (𝔸 i.2).h := ⟨(∅, t), by simp [e]⟩
  have out := (k.2.mono_left Set.subset_union_left).subset_compl_right
  have keeps x m l := keeps_ker.1 (k.keeps x m l)
  obtain ⟨x, l₁, l₂, e₁, e₂, e₃, iff⟩ : ∃ x : Matrix Unit (Fin (Q.n (n • Θ.𝔹.h + S.o))) (Op A.L), 
      letI y : Matrix (Fin (Q.n (n • Θ.𝔹.h + S.o))) Unit (Op A.L) := Q.act (g i.2 + #i.1 • (𝔸 i.2).h) (n • Θ.𝔹.h + S.o) 1 * F.col i
      (∀ i j, B.IsLocal (A.ι (x i j)) ∧ Lies B.rows (x i j)) ∧ (∀ i j, B.IsLocal (A.ι (y i j)) ∧ Lies B.rows (y i j)) ∧ y * x = Q.act _ _ 1 ∧ (y * x * y = y ∧ x * y * x = x) ∧
        (∃ t, z * (x * y) () () = t * z) ∧
        ∀ {v}, v ∈ F.zeros p T S.π z (n • Θ.𝔹.h + S.o) ↔ (z • x * S.π.app (n • Θ.𝔹.h + S.o)) *ᵥ v = 0 := by
    rw [e]; simp only [F.one_col]
    exact ⟨F.row i, fun x y => ⟨(F.row_mem (h := h) i x y).1, ((F.lies_row i).apply x).apply y⟩, fun x y => ⟨(F.col_mem (h := h) i x y).1, ((F.lies_col i).apply x).apply y⟩, F.col_row i,
      ⟨by rw [F.col_row, F.one_col], by rw [Matrix.mul_assoc, F.col_row, F.row_unit]⟩,
      keeps _ (one_mem i) ((((lies_mul (F.lies_row i) (F.lies_col i)).apply ()).apply ()).mono out), zeros_iff out keeps i⟩
  refine ⟨x, Q.act (g i.2 + #i.1 • (𝔸 i.2).h) (n • Θ.𝔹.h + S.o) 1 * F.col i, l₁, l₂, e₁, e₂, e₃, fun q v => ?_, fun {c} O X m q x => ?_⟩
  · rw [mem_generic out (far Λ) q]; exact iff
  rw [row_sub (m := m) (O := O) (i := i) x q p.one (e.trans (add_zero _).symm), show (fun _ : ℕ × ℕ × ℕ => (1 : Subring.center 𝕐.Ring).1) = 1 from rfl]

set_option maxHeartbeats 1600000 in
theorem IsRow.exists_idem (k : S.IsRow (a := a) Λ z G) (ker : S.tuple.IsKernel T z) (true : S.tuple.IsTrue c (Z ⊔ c.space (A.ι z) ⊓ Z')) (q : Cvx a.1) (m) {π : Matrix _ _ h.ring} {I : Matrix _ _ h.ring}
    (hπ : π.map h.ring.subtype = (S.π.app (a + S.o)).map A.ι) (hI : I.map h.ring.subtype = (Q.act (a + S.o) (a + S.o) 1).map A.ι) :
    ∃ E, (E * E = E ∧ I * E = E ∧ E * I = E) ∧ (z = 1 → E = 0) ∧ (∀ v, (((R.twist S.cv).farChart h Λ.J).proj h.matrices (S.raised Λ G) q).map h.ring.subtype *ᵥ v = v ↔
      ((R.twist S.cv).acts h Λ.J a a 1).map h.ring.subtype *ᵥ v = v ∧ ((I - E) * π).map h.ring.subtype *ᵥ v = 0) ∧
      (S.sub O (Z ⊔ c.space (A.ι z) ⊓ Z') m).row a = ((Λ.rep (m := m) h u u' le (O.φ m)).fixed E).comap (S.down m O q) := by
  obtain ⟨x₀, y₀, l₁, l₂, e₁, e₂, ⟨t, e₃⟩, row, sub⟩ := k
  obtain ⟨⟨x, hx, -⟩, ⟨y, hy, -, see⟩, e, idem, iff, val⟩ := And.intro (S.exists_lift (m := m) O Λ l₁) (And.intro (S.exists_lift (m := m) O Λ l₂) (Λ.exists_projection h (A.ι.lies_iff.2 ker.lies)))
  obtain ⟨r, ψ, i, range⟩ := val c m
  obtain rfl : y * x = I := Matrix.map_injective h.ring.subtype_injective (by simp only [hI, ← e₁, Matrix.map_mul, hx, hy])
  have back : x * y * x = x := Matrix.map_injective h.ring.subtype_injective (by simpa only [Matrix.map_mul, hx, hy] using congrArg (Matrix.map · A.ι) e₂.2)
  replace e₂ : y * x * y = y := Matrix.map_injective h.ring.subtype_injective (by simpa only [Matrix.map_mul, hx, hy] using congrArg (Matrix.map · A.ι) e₂.1)
  let D := diagonal fun _ : Unit => e
  replace e₃ : D * (x * y * D) = x * y * D := Matrix.ext fun _ _ => by
    simp only [D, diagonal_mul, mul_diagonal]
    exact Subtype.ext ((iff _).1 (by rw [Subring.coe_mul, show ((x * y) () ()).1 = A.ι ((x₀ * y₀) () ()) from
      congrFun₂ (by simp only [Matrix.map_mul, hx, hy] : (x * y).map h.ring.subtype = (x₀ * y₀).map A.ι) () (), ← mul_assoc, ← _root_.map_mul, e₃, _root_.map_mul, mul_assoc,
      (iff e).2 (congrArg Subtype.val idem), mul_zero]))
  have one : y * D * x * y * D = y * D := by simpa only [← Matrix.mul_assoc, e₂] using congrArg (y * ·) e₃
  refine ⟨y * D * x, ⟨by simp only [← Matrix.mul_assoc, one], by simp only [← Matrix.mul_assoc, e₂], ?_⟩, fun o => ?_, fun v => (raised_iff q (row q) v).trans (and_congr_right' ?_), ?_⟩
  · simpa only [← Matrix.mul_assoc] using congrArg (y * D * ·) back
  · simp [D, show e = 0 from Subtype.ext (by simpa [o] using (iff e).2 (congrArg Subtype.val idem))]
  · rw [Matrix.map_mul, ← mulVec_mulVec, hπ, show (z • x₀).map A.ι = A.ι z • x₀.map A.ι from Matrix.ext fun i j => _root_.map_mul A.ι z (x₀ i j), smul_mulVec, ← hx]
    generalize (S.π.app (a + S.o)).map A.ι *ᵥ v = w
    have k (t : Unit → _) : A.ι z • t = 0 ↔ D.map h.ring.subtype *ᵥ t = t := by simpa [funext_iff, D, Unique.forall_iff] using iff (t ())
    simp only [k, Matrix.map_sub _ (map_sub _), sub_mulVec, sub_eq_zero, Matrix.map_mul, ← mulVec_mulVec]
    refine ⟨fun l => by rw [l], fun l => ?_⟩
    have a := congrArg (Matrix.map · h.ring.subtype *ᵥ w) back; have b := congrArg (Matrix.map · h.ring.subtype *ᵥ x.map h.ring.subtype *ᵥ w) e₃
    simp only [Matrix.map_mul, ← mulVec_mulVec, ← l] at a b; rwa [a] at b
  let ρ := Λ.rep (m := m) h u u' le (O.φ m)
  have keeps {Z} (u : c.IsSub U Z) : FormsAsCovers.Tuples.Keeps r (Z m) := by
    obtain ⟨t, k⟩ := Λ.keeps_edge (m := m) h u e
    obtain ⟨i, l, -⟩ := Layout.edge_spec m u
    refine excess_eq_zero₂.1 ?_
    rw [← l, FormsAsCovers.Tuples.img_range, ← Deep.norm_one_sub_mul_eq_excess i, ← norm_hom od, _root_.map_mul, _root_.map_mul, ← ψ, k, ← mul_assoc, ← _root_.map_mul, one_sub_mul, i]; simp
  have mem (t : Unit → _) : O.φ m (od (proj (Z ⊔ c.space (A.ι z) ⊓ Z') m)) ∣ t () ↔ t ∈ power ρ.top _ ∧ (1 - D).map ρ.ψ *ᵥ t ∈ power ρ.bot _ :=
    (dvd_proj u u' i range ⟨keeps u, keeps u'⟩ le ((O.φ m).comp od) _).trans (by simp [ρ, D, QuaternionForms.mem_img, mulVec, dotProduct, Unique.forall_iff, ψ])
  obtain ⟨I, same, -, last⟩ := S.exists_lift (m := m) O Λ (S.local_one q)
  obtain rfl : I = y * x := Matrix.map_injective h.ring.subtype_injective (same.trans hI.symm)
  rw [sub O m q true, ← see]
  exact Submodule.ext fun v => fixed_iff ρ one e₃ e₂ mem (((range_down (S := S) (O := O) (m := m) q).trans (congrArg Mx.img last.symm)).le ⟨v, rfl⟩)

set_option maxHeartbeats 1600000 in
theorem IsRow.matches {G₁} (k : S.IsRow (a := a) Λ z G) (k₁ : S.IsRow (a := a) Λ 1 G₁) (ker : S.tuple.IsKernel T z) (ker₁ : S.tuple.IsKernel T 1) (out : Disjoint B.sites U) (q : Cvx a.1) {c' : B.Cell tripleUltrafilter}
    (same : ∀ ⦃w⦄, B.IsLocal w → Lies Uᶜ w → exc (FormsAsCovers.Tuples.img (c.loc m w) (Z' m)) (Z m) = exc (Z' m) (Z m) * ‖c'.loc m w‖) :
    Matches (𝕐 := 𝕐) (S.fibre O Λ u u' le G m) (S.fibre O Λ u u' le G₁ m) (S.sub O (Z ⊔ c.space (A.ι z) ⊓ Z') m) (S.sub O (Z ⊔ c.space (A.ι 1) ⊓ Z') m) a := by
  have true {z} (k : S.tuple.IsKernel T z) := ((Tuple.IsTrue.value Λ.few.2 out u).lattice ((k.cellKoszulLength_bot_eq_irr_ker h c).1.lattice (.value Λ.few.2 out u')).1).2
  have r := up S.cv q; have o := 𝕐.all.one_mem_sub a
  obtain ⟨⟨π, hπ, fix, see⟩, I, hI, -⟩ := And.intro (S.exists_lift (m := m) O Λ (S.π.isLocal · · r)) (S.exists_lift (m := m) O Λ (S.local_one q))
  obtain ⟨⟨E, e, -, y, top⟩, E₁, -, zero, x, bot⟩ := And.intro (k.exists_idem O u u' le ker (true ker) q m hπ hI) (k₁.exists_idem O u u' le ker₁ (true ker₁) q m hπ hI)
  obtain rfl := zero rfl
  have hP : ((R.twist S.cv).acts h Λ.J a a 1).map h.ring.subtype = (R.act (a + S.o) (a + S.o) 1).map A.ι :=
    ((R.twist S.cv).gives h Λ.J q q o).trans (congrArg (fun s => (R.act _ _ fun _ => s).map A.ι) (moveHom Λ.J).map_one)
  have mul {i j k} {x : Matrix (Fin i) (Fin j) h.ring} {y : Matrix _ (Fin k) _} {t : Matrix _ _ h.ring} {x' y' t'} (p : x.map h.ring.subtype = Matrix.map x' A.ι) (q : y.map h.ring.subtype = Matrix.map y' A.ι)
      (r : t.map h.ring.subtype = Matrix.map t' A.ι) (e : x' * y' = t') : x * y = t := Matrix.map_injective h.ring.subtype_injective (by simp only [r, ← e, Matrix.map_mul, p, q])
  have last := mul hI hπ hπ ((S.π.comm (.one r)).symm.trans (S.π.one r))
  have := sandwich (Λ.rep (m := m) h u u' le (O.φ m)) ((h.loc c' m).comp (moved h Λ.first)) (exc_nonneg (Z' m) (Z m)) (fun T => ⟨Λ.rank_rep h u u' le _ same T,
    (h.rk_loc_le c' m (T.map (moved h Λ.first))).trans (Weak.Action.rk_map (moveHom Λ.first : UltraPower B.E tripleUltrafilter →+* _) (T.map h.ring.subtype)).le⟩)
    (by rw [hI, Mx.rk_map (φ := A.ι) A.ι.rank_map, RingHom.coe_comp, ← Matrix.map_map, fix, ← Q.dim_module h c' m r, ← Model.reach_one, reach_eq _ r r (𝕐.all.one_mem_sub _)]
        exact (Weak.Action.rk_map ..).trans_le ((S.full c' m r).trans_eq (congrArg (Mx.rk <| Matrix.map · (c'.loc m)) hπ.symm)))
    ⟨mul hP hP hP ((R.mul (.one r) (.one r)).trans (congrArg _ (mul_one _))), mul hπ hP hπ (S.π.one r), last⟩ e ⟨(h.matrices _).choose_spec.1, (h.matrices _).choose_spec.1⟩
    (by simpa only [sub_zero, last] using! x) y
  let D := ((R.twist S.cv).cone h c m).map (O.φ m)
  replace see := see.trans (show _ = (S.onto O m).app a from congrArg (fun g : _ →+* _ => ((c.mat m (S.π.app (a + S.o))).map g).map (O.φ m)) (show Q.hide = R.hide by simp only [Inner.hide, S.site]))
  simp only [S.gives O Λ u u' le m q q o, see] at this
  simp only [Matches, ← Rk.map_eq (D.val_injective q), ← Submodule.map_le_map_iff_of_injective (D.val_injective q)]
  rw [top, bot, Chart.row_special _ _ _ _ q, Chart.row_special _ _ _ _ q]
  simp only [← D.range_val q, ← Submodule.map_comap_eq, D] at this
  exact this

end Term

end FormsAsCovers.Summit.Prime.Inner.Folding
