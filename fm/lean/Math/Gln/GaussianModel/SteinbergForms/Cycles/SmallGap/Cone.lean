import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.SplitQuotientInequalities

noncomputable section
namespace SteinbergForms.Cycle.Small
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter
open GaussianFoundations.Laurent (Op)
open SteinbergForms.Twigs (mat mat_mul mat_apply op_mul op_sum op_one op_zero op_sub op_add op_neg)
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι α β : Type} [MulAction G P] [Fintype ι] [Fintype α] [Fintype β]
  {S : Variety Ω G P} {F : S.Ground} {𝒜 : FormsOn K ι F} {A U V : Set Site} {E E' : 𝒜.Line}
set_option linter.unusedSectionVars false
variable {γ : Type} [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] {a : ℕ} {x : ι × Fin 2 → ℝ} {η δ w : ℝ}
open Matrix (diagonal fromBlocks)

def Maps (U : Set Site) (L : α → 𝒜.Line) (L' : β → 𝒜.Line) (f : Matrix β α (Op K)) : Prop := ∀ i j, f i j ∈ 𝒜.Hom (L j) (L' i) ∧ On U (f i j).graph

namespace Maps
variable {L : α → 𝒜.Line} {L' : β → 𝒜.Line} {L'' : γ → 𝒜.Line} {f : Matrix β α (Op K)} {g : Matrix γ β (Op K)}

theorem zero : Maps U L L' 0 := fun _ _ => ⟨zero_mem _, op_zero⟩
theorem mono (h : Maps U L L' f) (l : U ⊆ V) : Maps V L L' f := fun i j => (h i j).imp_right (On.mono · l)
theorem neg (h : Maps U L L' f) : Maps U L L' (-f) := fun i j => (h i j).imp neg_mem op_neg
theorem mul (k : Maps U L' L'' g) (h : Maps U L L' f) : Maps U L L'' (g * f) := fun i j =>
  ⟨sum_mem fun l _ => 𝒜.comp_mem (k i l).1 (h l j).1, op_sum fun l => op_mul (k i l).2 (h l j).2⟩
theorem diagonal {L' : α → 𝒜.Line} {q : α → Op K} (h : ∀ i, q i ∈ 𝒜.Hom (L i) (L' i) ∧ On U (q i).graph) : Maps U L L' (diagonal q) := fun i j => by
  obtain rfl | n := eq_or_ne i j; exacts [by simpa using h i, by simp [n]]
theorem isMap (h : Maps U L L' f) : 𝒜.IsMap L L' f := (h · · |>.1)

theorem twist (h : Maps U L L' f) (a : ∀ j, 𝒜.sites (L j) ⊆ U) (b : ∀ i, 𝒜.sites (L' i) ⊆ U) (l : 𝒜.IsLine E) (d : Disjoint U (𝒜.sites E)) :
    Maps U (L · * E) (L' · * E) f := fun i j =>
  ⟨twist_mem (h i j).1 l (d.mono_left (Set.union_subset (a j) (b i))) (On.mono (h i j).2 d.subset_compl_right), (h i j).2⟩

end Maps

@[simp] theorem mat_fromBlocks {N : Lin} {α' β' : Type} [Fintype α'] [Fintype β'] (a : Matrix α α' (Op N)) (b : Matrix α β' _) (c : Matrix β α' _) (d) (y z) :
    mat (fromBlocks a b c d) (Sum.elim y z) = Sum.elim (mat a y + mat b z) (mat c y + mat d z) := by ext (i | i) <;> simp

namespace Pre
variable {Y : Pre 𝒜 α} {X : Pre 𝒜 β} {Z : Pre 𝒜 γ} {f : ℕ → Matrix α β (Op K)} {g : ℕ → Matrix β γ (Op K)}

structure IsMap (Y : Pre 𝒜 α) (X : Pre 𝒜 β) (f : ℕ → Matrix α β (Op K)) (U : Set Site) : Prop where
  target : Y.Valid U
  source : X.Valid U
  maps : ∀ a, Maps U X.line Y.line (f a)
  ker : ∀ a, (mat (diagonal (X.q a))).ker ≤ (mat (diagonal (Y.q a) * f a)).ker
  comm : ∀ a, diagonal (Y.q (a - 1)) * (Y.d a * f a) = diagonal (Y.q (a - 1)) * (f (a - 1) * X.d a)

@[simps -fullyApplied] def cone (Y : Pre 𝒜 α) (X : Pre 𝒜 β) (f : ℕ → Matrix α β (Op K)) : Pre 𝒜 (α ⊕ β) :=
  ⟨Sum.elim Y.line X.line, Sum.elim Y.line' X.line', fun a => Sum.elim (Y.q a) (X.q (a - 1)), fun a => fromBlocks (Y.d a) (f (a - 1)) 0 (-X.d (a - 1))⟩

theorem Split.cone (y : Y.Split U w) (z : X.Split U w) : (Y.cone X f).Split U w := fun a => Sum.forall.2 ⟨y a, z _⟩

theorem Split.mono (y : Y.Split U w) (c : V.Countable) (l : U ⊆ V) : Y.Split V w := fun a i => (y a i).mono (c.mono Set.sdiff_subset) (Set.sdiff_subset_sdiff_left l) le_rfl

namespace IsMap
variable (h : Y.IsMap X f U)
include h

theorem mono (c : V.Countable) (l : U ⊆ V) : Y.IsMap X f V := ⟨h.target.mono c l, h.source.mono c l, fun a => (h.maps a).mono l, h.ker, h.comm⟩

theorem cone : (Y.cone X f).Valid U := by
  have y := h.target; have z := h.source
  refine ⟨y.countable, Sum.forall.2 ⟨y.line, z.line⟩, Sum.forall.2 ⟨y.line', z.line'⟩, Sum.forall.2 ⟨y.width, z.width⟩, fun a => Sum.forall.2 ⟨y.q a, z.q _⟩, ?_,
    by simp [y.zero, z.zero], fun a v m => ?_, fun a => ?_⟩
  · rintro a (i | i) (j | j); exacts [y.d .., h.maps .., ⟨zero_mem _, op_zero⟩, (z.d ..).imp neg_mem op_neg]
  · obtain ⟨u, v, rfl⟩ := exists_elim v
    simp only [Small.mem_ker, cone_q, cone_d, ← Matrix.fromBlocks_diagonal, Matrix.fromBlocks_multiply, mat_fromBlocks, ← Sum.elim_zero_zero, Sum.elim_eq_iff, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, Twigs.mat_zero, Lin.Map.zero_apply] at m ⊢
    exact ⟨by rw [Small.mem_ker.1 (y.ker a (Small.mem_ker.2 m.1)), Small.mem_ker.1 (h.ker _ (Small.mem_ker.2 m.2)), add_zero],
      by simpa [funext_iff] using z.ker _ (Small.mem_ker.2 m.2)⟩
  · simp [← Matrix.fromBlocks_diagonal, Matrix.fromBlocks_multiply, y.square, z.square, Matrix.mul_add, h.comm]

theorem comp (k : X.IsMap Z g U) : Y.IsMap Z (fun a => f a * g a) U := by
  have e {a v} (z : mat (diagonal (X.q a)) v = 0) := Small.mem_ker.1 (h.ker a (Small.mem_ker.2 z))
  refine ⟨h.target, k.source, fun a => (h.maps a).mul (k.maps a), fun a v m => ?_, fun a => ?_⟩
  · have := Small.mem_ker.1 (k.ker a m); rw [mat_mul] at this; rw [← Matrix.mul_assoc, mat_mul]; exact Small.mem_ker.2 (e this)
  rw [← Matrix.mul_assoc (Y.d a), ← Matrix.mul_assoc, h.comm, ← sub_eq_zero]
  convert Twigs.mat_injective (a₁ := diagonal (Y.q (a - 1)) * f (a - 1) * (X.d a * g a - g (a - 1) * Z.d a)) (a₂ := 0) (Lin.Map.ext fun v => ?_) using 1
  · simp only [Matrix.mul_sub, Matrix.mul_assoc]
  rw [mat_mul, Twigs.mat_zero]; exact e (by rw [← Lin.Map.comp_apply, ← mat_mul, Matrix.mul_sub, k.comm, sub_self, Twigs.mat_zero]; rfl)

end IsMap

variable [Fact 𝒜.Tied] {R : Real 𝒜}

structure Within (Y : Pre 𝒜 α) (R : Real 𝒜) (U : Set Site) (E : 𝒜.Line) : Prop where
  valid : Y.Valid U
  isLine : 𝒜.IsLine E
  off : Disjoint U (𝒜.sites E)
  sub : U ⊆ R.U
  mem : ∀ i, Y.line i * E ∈ R.lines
  mem' : ∀ i, Y.line' i * E ∈ R.lines

theorem Valid.within (y : Y.Valid U) (l : 𝒜.IsLine E) (d : Disjoint U (𝒜.sites E)) (o : Disjoint A (U ∪ 𝒜.sites E))
    (pos : ∀ i s, 0 < 𝒜.width (Y.line i) s + 𝒜.width E s) : ∀ᶠ R in large 𝒜 A, Y.Within R U E := by
  have k {L} (h : 𝒜.IsLine L ∧ 𝒜.sites L ⊆ U) (p : ∀ s, 0 < 𝒜.width L s + 𝒜.width E s) :=
    Ample.large (A := A) ⟨𝒜.isLine_mul.2 ⟨h.1, l, d.mono_left h.2⟩, 𝒜.width_mul .. ▸ p, by rw [𝒜.sites_mul]; sites [h.2]⟩
  filter_upwards [eventually_all.2 fun i => k (y.line i) (pos i), eventually_all.2 fun i => k (y.line' i) fun s => by linarith [pos i s, y.width i s],
    large_subset y.countable (o.mono_right Set.subset_union_left)] with R a b c using ⟨y, l, d, c, a, b⟩

abbrev diff (Y : Pre 𝒜 α) (R : Real 𝒜) (E a) := R.map (Y.line · * E) (Y.line · * E) (Y.d a)
abbrev null (Y : Pre 𝒜 α) (R : Real 𝒜) (E a) := (R.map (Y.line · * E) (Y.line' · * E) (diagonal (Y.q a))).ker

namespace Within
variable (y : Y.Within R U E)
include y

theorem mat (z : X.Within R U E) {f} (m : Maps U X.line Y.line f) : R.Mat (X.line · * E) (Y.line · * E) f :=
  ⟨z.mem, y.mem, fun i j => ⟨z.mem j, y.mem i, (m.twist (z.valid.line · |>.2) (y.valid.line · |>.2) y.isLine y.off i j).1, On.mono (m i j).2 y.sub⟩⟩

theorem q (a) : R.Mat (Y.line · * E) (Y.line' · * E) (diagonal (Y.q a)) := ⟨y.mem, y.mem', fun i j =>
  ⟨y.mem j, y.mem' i, (Maps.twist (y.valid.diag a) (y.valid.line · |>.2) (y.valid.line' · |>.2) y.isLine y.off i j).1, On.mono (y.valid.diag a i j).2 y.sub⟩⟩

theorem d (a) : R.Mat (Y.line · * E) (Y.line · * E) (Y.d a) := y.mat y (y.valid.d a)

theorem hom_eq : hom (Y.diff R E) (R.space (Y.line · * E)) (Y.null R E) a = R.sec.scale * Y.h E a := by
  rw [Acts.hom_eq ⟨fun _ => (y.d _).mem _, fun {a x} m => Small.mem_ker.2 (((y.d a).map_mul (y.q _) x).trans ((y.q a).ker_le' ((y.d a).mul (y.q _)) (y.valid.ker a) (Small.mem_ker.1 m))),
    fun {a x} _ => Small.mem_ker.2 (by rw [(y.d a).map_mul (y.d _), ((y.d a).mul (y.d _)).map_mul (y.q _), y.valid.square]; simp)⟩]
  simp only [(y.d _).image, (y.q a).exc_ker_eq_scale_mul_len, (y.d _).excess_range_ker (y.q _), Pre.h, mul_sub]

theorem cone (z : X.Within R U E) (h : Y.IsMap X f U) : (Y.cone X f).Within R U E :=
  { y with valid := h.cone, mem := Sum.forall.2 ⟨y.mem, z.mem⟩, mem' := Sum.forall.2 ⟨y.mem', z.mem'⟩ }

theorem null (z : X.Within R U E) (h : Y.IsMap X f U) {v} (m : v ∈ X.null R E a) : R.map (X.line · * E) (Y.line · * E) (f a) v ∈ Y.null R E a :=
  Small.mem_ker.2 (((y.mat z (h.maps a)).map_mul (y.q a) v).trans ((z.q a).ker_le' ((y.mat z (h.maps a)).mul (y.q a)) (h.ker a) (Small.mem_ker.1 m)))

theorem comm (z : X.Within R U E) (h : Y.IsMap X f U) (a v) : Y.diff R E (a + 1) (R.map (X.line · * E) (Y.line · * E) (f (a + 1)) v) -
    R.map (X.line · * E) (Y.line · * E) (f a) (X.diff R E (a + 1) v) ∈ Y.null R E a := by
  have m (a) := y.mat z (h.maps a)
  rw [Small.mem_ker, map_sub, (m _).map_mul (y.d _), (z.d _).map_mul (m _), ((m _).mul (y.d _)).map_mul (y.q _), ((z.d _).mul (m _)).map_mul (y.q _)]
  exact sub_eq_zero.2 congr(R.map _ _ $(h.comm (a + 1)) v)

end Within

theorem cone_diff (y z) : (Y.cone X f).diff R E (a + 1) (Sum.elim y z) =
    Sum.elim (Y.diff R E (a + 1) y + R.map (X.line · * E) (Y.line · * E) (f a) z) (R.map (X.line · * E) (X.line · * E) (-X.d a) z) := by
  ext (i | i) <;> simp [Real.map]

theorem cone_null (y z) : Sum.elim y z ∈ (Y.cone X f).null R E (a + 1) ↔ y ∈ Y.null R E (a + 1) ∧ z ∈ X.null R E a := by
  simp only [Small.mem_ker, Real.map_diagonal, funext_iff, Sum.forall]; rfl

theorem cone_space (y z) : Sum.elim y z ∈ R.space ((Y.cone X f).line · * E) ↔ y ∈ R.space (Y.line · * E) ∧ z ∈ R.space (X.line · * E) := by
  simp only [Real.space, mem_piSubspace, Sum.forall]; rfl

theorem IsMap.le_comp (h : Y.IsMap X f U) (k : X.IsMap Z g U) (py : ∀ i s, 0 < 𝒜.width (Y.line i) s + x s) (px : ∀ i s, 0 < 𝒜.width (X.line i) s + x s)
    (pz : ∀ i s, 0 < 𝒜.width (Z.line i) s + x s) (b : (X.cone Z g).HomologyLe (a + 2) x η) (c : (Y.cone X f).HomologyLe (a + 2) x δ) :
    (Y.cone Z fun a => f a * g a).HomologyLe (a + 2) x (η + δ) := by
  obtain ⟨E, l, rfl, d⟩ := 𝒜.exists_apart x h.target.countable
  obtain ⟨R, y, x, z⟩ := ((h.target.within (A := ∅) l d (by simp) py).and ((h.source.within l d (by simp) px).and (k.source.within l d (by simp) pz))).exists
  refine ((h.comp k).cone.le l d).mono (le_trans (le_of_mul_le_mul_left ?_ R.sec.scale_pos) (add_le_add (b k.cone l d rfl) (c h.cone l d rfl)))
  rw [mul_add, ← (y.cone z (h.comp k)).hom_eq, ← (x.cone z k).hom_eq, ← (y.cone x h).hom_eq]
  have neg {β} [Fintype β] [DecidableEq β] {X : Pre 𝒜 β} (x : X.Within R U E) (a v) : R.map (X.line · * E) (X.line · * E) (-X.d a) v = -X.diff R E a v := by
    simpa using (x.mat x .zero).map_sub (x.d a) v
  have comp (a) := (x.mat z (k.maps a)).map_mul (y.mat x (h.maps a))
  refine quotRank_le_add_of_exact ((R.map (X.line · * E) (Y.line · * E) (f (a + 2))).prod 1) (.prod 1 (R.map (Z.line · * E) (X.line · * E) (g (a + 1)))) ?_ ?_ ?_ <;>
    intro v m <;> obtain ⟨u, v, rfl⟩ := exists_elim v <;> simp only [Lin.Map.prod_apply, Sum.elim_inl, Sum.elim_inr, Lin.Map.one_apply]
  · obtain ⟨p, i, j⟩ := mem_sup_image.1 m; obtain ⟨p, q, rfl⟩ := exists_elim p
    rw [cone_diff, ← Sum.elim_sub_sub, cone_null] at j
    refine mem_sup_image.2 ⟨Sum.elim (R.map (X.line · * E) (Y.line · * E) (f (a + 2 + 1)) p) q, (cone_space ..).2 ⟨(y.mat x (h.maps _)).mem _, ((cone_space ..).1 i).2⟩, ?_⟩
    rw [cone_diff, ← Sum.elim_sub_sub, cone_null, ← comp]
    exact ⟨by convert sub_mem (y.null x h j.1) (y.comm x h _ p) using 1; simp only [map_sub, map_add]; abel, j.2⟩
  all_goals have i := (cone_space ..).1 m.1; have j : _ ∈ null _ R E (a + 1) := mem_preimage.1 m.2; rw [cone_diff, cone_null, neg z, neg_mem_iff, ← comp] at j
  · refine ⟨(cone_space ..).2 ⟨i.1, (x.mat z (k.maps _)).mem _⟩, mem_preimage.2 ?_⟩
    rw [cone_diff, neg x]; exact (cone_null (a := a) ..).2 ⟨j.1, neg_mem (by simpa only [sub_add_cancel] using add_mem (x.comm z k a v) (x.null z k j.2))⟩
  · intro m; obtain ⟨p, r, s⟩ := mem_sup_image.1 m; obtain ⟨p, q, rfl⟩ := exists_elim p
    rw [cone_diff, ← Sum.elim_sub_sub, cone_null, neg x, sub_neg_eq_add] at s; rw [cone_space] at r
    refine ⟨Sum.elim q v, ⟨(cone_space ..).2 ⟨r.2, i.2⟩, mem_preimage.2 ?_⟩, mem_sup_image.2 ⟨Sum.elim p 0, (cone_space ..).2 ⟨r.1, zero_mem _⟩, ?_⟩⟩
    · rw [cone_diff, neg z, add_comm (X.diff R E _ q)]; exact (cone_null (a := a) ..).2 ⟨s.2, neg_mem j.2⟩
    · rw [cone_diff, ← Sum.elim_sub_sub, ← Sum.elim_sub_sub, cone_null]; simp only [Sum.elim_inl, Sum.elim_inr, map_zero, sub_self]
      exact ⟨by convert s.1 using 1; abel, zero_mem _⟩

end Pre
end SteinbergForms.Cycle.Small
