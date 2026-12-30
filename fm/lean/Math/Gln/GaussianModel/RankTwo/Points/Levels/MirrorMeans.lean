import Gln.GaussianModel.RankTwo.Points.Levels.RandomColumns
import Gln.GaussianModel.RankTwo.Points.Levels.JointBlocks
import Gln.GaussianModel.RankTwo.Points.Values.Basic

noncomputable section
namespace RankTwoForms.Points.Levels
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Lin.Sub Filter Topology Finset
open Weight (IsLimit IsFinite)

variable {P α β ι : Type} [Finite α] [Finite β] [Finite ι] {n : ℕ}

structure IsLength {K : Lin} [Tensor K] [ValuedField K] (Φ : (Fin n → K.Sub ι) → (β → K.Sub Unit) → ℝ) : Prop where
  mem {P σ : Type} [Finite σ] {V : Functions P} {X : P → K.Sub σ} {A : P → Fin n → K.Sub ι} {E : P → β → K.Sub Unit} :
    V.Joint X → (∀ r, Made X (A · r)) → (∀ b, Made X (E · b)) → V.Mem fun z => Φ (A z) (E z)
  bdd : Bdd fun z : _ × _ => Φ z.1 z.2
  le : ∃ C ≥ 0, ∀ A B E, Φ A E ≤ Φ B E + C * ∑ r, dist (A r) (B r)

omit [Finite β] in
theorem IsLength.abs_sub_le {K : Lin} [Tensor K] [ValuedField K] {Φ : (Fin n → K.Sub ι) → (β → _) → ℝ} (h : IsLength Φ) {T : Type} {w : Weight T} {v : Weight P}
    {pt : T → Fin n → P} (law : ∀ r f, (w fun z => f (pt z r)) = v f) (E : T → _) : ∃ C ≥ 0, ∀ A B : P → _,
    |(w fun z => Φ (A <| pt z ·) (E z)) - w fun z => Φ (B <| pt z ·) (E z)| ≤ C * v fun z => dist (A z) (B z) := by
  obtain ⟨C, o, le⟩ := h.le
  have b (A : P → _) : Bdd fun z => Φ (A <| pt z ·) (E z) := h.bdd.imp fun _ b _ => b (_, _)
  have k (A B : P → _) := w.mono (fun z => le (A <| pt z ·) (B <| pt z ·) (E z)) (b A) ((b B).add (by fun_prop))
  refine ⟨C * n, by positivity, fun A B => abs_sub_le_iff.2 ⟨?_, ?_⟩⟩
  · simpa [law _ fun z => dist (A z) (B z), mul_assoc, add_comm] using k A B
  · simpa [dist_comm (B _), law _ fun z => dist (A z) (B z), mul_assoc, add_comm] using k B A

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) (Λ : Planes.Levels W) (s : β → Shape) (r : β → Fin n) (l : ℝ)

abbrev Tuple (n : ℕ) := F.I → Lattices.Lat × ℕ × (Fin n → ℕ)

def columns (n : ℕ) : Weight (Tuple F n) := (F.lattice.prod ((F.slope.pow n).prod F.slope)).map fun a i => (a.1 i, a.2.2 i, (a.2.1 · i))

def rows (n : ℕ) : Weight (Tuple F n) := (F.lattice.prod (F.slope.prod (F.slope.pow n))).map fun a i => (a.1 i, a.2.1 i, (a.2.2 · i))

theorem isLimit_rows (n) : IsLimit F.𝒰 (fun i => columnLaw (F.p i) n) (rows F n) :=
  have h := Weight.isLimit_ultralimit F.𝒰 fun i => slopes (F.p i)
  (Weight.isLimit_ultralimit F.𝒰 fun _ => .ofMeasure MeasureTheory.volume).map₂ (h.map₂ (h.pow n) fun _ => Prod.mk) fun _ => Prod.mk

theorem isLimit_columns (n) : IsLimit F.𝒰 (fun i => columnLaw (F.p i) n) (columns F n) := by
  have h := Weight.isLimit_ultralimit F.𝒰 fun i => slopes (F.p i)
  have : IsLimit _ _ (columns F n) :=
    (Weight.isLimit_ultralimit F.𝒰 fun _ => .ofMeasure MeasureTheory.volume).map₂ ((h.pow n).map₂ h fun _ y x => (x, y)) fun _ => Prod.mk
  convert this using 2
  ext f; simp only [columnLaw, Weight.map_apply, Weight.prod_apply]
  exact Weight.congr _ fun l => IsFinite.comm _ _ fun x y => f (l, x, y)

def explicitAt (l : F.I → ℝ) (z : Tuple F n) (b : β) : F.K.Sub Unit := F.limit.lim fun i => explicit Λ (l i) (s b) (intEmb auxMu * ((z i).2.1 - (z i).2.2 (r b)))⁻¹

def columnPt (z : Tuple F n) (r : Fin n) : F.Pt := fun i => crossing (F.p i) (z i).1 ((z i).2.2 r) (z i).2.1

def rowPt (z : Tuple F n) (r : Fin n) : F.Pt := fun i => crossing (F.p i) (z i).1 (z i).2.1 ((z i).2.2 r)

def EqualMeans (A A' : F.Pt → F.K.Sub ι) : Prop := ∀ Φ, IsLength Φ →
  (columns F n fun z => Φ (A <| columnPt F z ·) (explicitAt F Λ s r (F.p · * l) z)) = rows F n fun z => Φ (A' <| rowPt F z ·) (explicitAt F Λ s r (fun _ => l) z)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} (R : S.Realises Y) {X : Ω.Sub ι}

def Mirrors (X : Ω.Sub ι) : Prop := ∀ f, F.Embeds R f → (F.sample R f).IsGeneric F.w → ∀ A A', (F.sample R f).Values F.w (fnOver S f X) A →
  (F.sample R f).Values F.w (fnOver S f (S.mirror X)) A' → EqualMeans F Λ s r l A A'

omit [Finite β] in
theorem mirrors_of_near (h : ∀ f, F.Embeds R f → (F.sample R f).IsGeneric F.w → ∀ ε > 0, ∃ X' B B', dist X X' ≤ ε ∧ (F.sample R f).Values F.w (fnOver S f X') B ∧
    (F.sample R f).Values F.w (fnOver S f (S.mirror X')) B' ∧ EqualMeans F Λ s r l B B') : Mirrors F Λ s r l R X := fun f emb gen A A' a a' Φ len => by
  obtain ⟨C, o, c⟩ := len.abs_sub_le (w := columns F n) (v := F.w) (pt := columnPt F)
    (fun r f => F.lattice.congr fun l => F.slope.pow_eval (f := fun y => F.slope fun x => f (F.point l y x)) r) (explicitAt F Λ s r (F.p · * l))
  obtain ⟨C', o', c'⟩ := len.abs_sub_le (w := rows F n) (v := F.w) (pt := rowPt F)
    (fun r f => F.lattice.congr fun l => F.slope.congr fun y => F.slope.pow_eval (f := fun x => f (F.point l y x)) r) (explicitAt F Λ s r fun _ => l)
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (C + C')
  obtain ⟨X', B, B', near, b, b', same⟩ := h f emb gen δ d
  replace c := c A B; replace c' := c' A' B'
  grw [gen.mean_dist a b, ← fnEmb_apply, ← fnEmb_apply, Emb.dist_eq, near, same Φ len] at c
  grw [gen.mean_dist a' b', ← fnEmb_apply, ← fnEmb_apply, Emb.dist_eq, Emb.dist_eq, near] at c'
  exact (dist_triangle_right ..).trans ((add_le_add c c').trans (by linarith))

omit [Finite β] in
theorem isClosed_mirrors : IsClosed {X : Ω.Sub ι | Mirrors F Λ s r l R X} := isClosed_of_closure_subset fun _ m => mirrors_of_near F Λ s r l R fun f emb gen ε e =>
  let ⟨X', h, d⟩ := Metric.mem_closure_iff.1 m ε e
  let ⟨B, _, b, _⟩ := gen.exists_values (fnOver_mem S f X')
  let ⟨B', _, b', _⟩ := gen.exists_values (fnOver_mem S f (S.mirror X'))
  ⟨X', B, B', d.le, b, b', h f emb gen B B' b b'⟩

def valueAt (Y : Rules W) (C : L.Sub (α × Unit ⊕ ι)) (c : α → Equiv.Perm Site) (x : α → Letter) (z : F.Pt) : F.K.Sub ι :=
  (F.limit.lim fun _ => C).relImage <| pi fun j => perm (c j) (F.member Y (fun i => (x j).1.elim (far (F.p i) (z i)) (fun a => .ofPoint a.g (F.p i).leg 1 a.sheet)) (x j).2)

theorem values_valueAt {f} (emb : F.Embeds R f) {C : Ω.Sub (α × Unit ⊕ ι)} (h : R.base C) (c x) : (F.sample R f).Values F.w
    (fnOver S f (C.relImage (pi fun j => perm (c j) (S.letter (x j))))) (valueAt F Y.toRules (R.emb C) c x) := by
  have k (x : Letter) : (F.sample R f).Values F.w (fnOver S f (S.letter x)) fun z =>
      F.member Y.toRules (fun i => x.1.elim (far (F.p i) (z i)) (fun a => .ofPoint a.g (F.p i).leg 1 a.sheet)) x.2 := by
    obtain ⟨_ | g, m⟩ := x
    exacts [(F.sample R f).values_member _ m, by simpa only [emb.value _ _ _] using! (F.sample R f).values_of_const F.w (S.const_value g.g m (e := g.sheet))]
  have b := (F.sample R f).values_of_const F.w (C := C) (R.const_eq ▸ R.base.le_adjoin _ h)
  rw [emb.base h] at b
  simp only [← fnEmb_apply, Hom.map_relImage, Lax.map_pi, SitedFieldEmbedding.map_perm]
  exact Tracks.image (Tracks.finsetInf (fun j => ((k (x j)).copy (c j)).comap _) _) b

variable [ValuedLimits] [HasCopies L] {Θ : Integers.Theta L} [Reciprocal Θ Y.toRules] [SmallExcess Y.toRules] (same : ∀ p, Θ.primes.div p = W.primes.div p)
  {l} (pos : 0 < l)
include same pos

theorem typical_equalMeans {C : L.Sub (α × Unit ⊕ ι)} (h : Neutral C) (off : On Λ.sitesᶜ C) {c : α → Equiv.Perm Site} (d : ∀ j, Disjoint (c j '' Y.sites) Λ.sites)
    (x : α → Letter) : ∀ᶠ F in typicalFar W,
    EqualMeans F Λ s r l (valueAt F Y.toRules C c x) (valueAt F Y.toRules C c fun j => ((x j).1.map Anchor.mirror, (x j).2.mirror)) := by
  let D : Block Y.toRules Λ (Fin n × α) β _ := ⟨(c ·.2), C, s, fun _ => d _, h, off⟩
  let X (k : ℕ × ℕ) (p) (z : Lattices.Lat × _) :=
    (D.copies k.1 k.2).onColumn (x ·.2.2 |>.2) (fun j => (x j.2.2).1.elim (.inr j.2.1) .inl) (r ·.2) l p (basis z.1, z.2)
  let X' (k : ℕ × ℕ) (p) (z : Lattices.Lat × _) :=
    (D.copies k.1 k.2).onRow (x ·.2.2 |>.2) (fun j => (x j.2.2).1.elim (.inr j.2.1) .inl) (r ·.2) l p (basis z.1, z.2)
  filter_upwards [eventually_countable_forall.2 fun k : ℕ × ℕ =>
    (D.copies k.1 k.2).typical_alike (x ·.2.2 |>.2) (fun j => (x j.2.2).1.elim (.inr j.2.1) .inl) (r ·.2) same pos] with F alike Φ len
  let A (x : α → Letter) (z : Fin n → F.Pt) (j : Fin n × α) :=
    perm (c j.2) (F.member Y.toRules (fun i => (x j.2).1.elim (far (F.p i) (z j.1 i)) (fun a => .ofPoint a.g (F.p i).leg 1 a.sheet)) (x j.2).2)
  have e (k z) : (F.limit.lim fun i => X k (F.p i) (z i)) =
      blocks k.1 k.2 (A x (columnPt F z)) (F.limit.lim fun _ => C) (explicitAt F Λ s r (F.p · * l) z) :=
    (Block.lim_eval ..).trans <| congrFun (congrArg₂ block (funext fun j => by simp only [A]; cases (x j.2.2).1 <;> rfl) (by simp [Block.copies, D])) _
  have e' (k z) : (F.limit.lim fun i => X' k (F.p i) (z i)) = blocks k.1 k.2 (A (fun j => ((x j).1.map Anchor.mirror, (x j).2.mirror)) (rowPt F z))
      (F.limit.lim fun _ => C) (explicitAt F Λ s r (fun _ => l) z) :=
    (Block.lim_eval ..).trans <| congrFun (congrArg₂ block (funext fun j => by simp only [A]; cases (x j.2.2).1 <;> rfl) (by simp [Block.copies, D])) _
  have mem {P : Type} {V : Functions P} {A : P → Fin n × α → _} {E : P → β → _} (h : V.Joint fun z => block (A z) (F.limit.lim fun _ => C) (E z)) :=
    have k := made_block A (F.limit.lim fun _ => C) E
    len.mem (A := fun z r => (F.limit.lim fun _ => C).relImage (pi fun j => A z (r, j))) h (fun r => k.2.1.relImage (.pi fun j => k.1 (r, j))) k.2.2
  refine ((isLimit_columns F n).unique (isLimit_rows F n) ?_ (len.bdd.imp fun _ b _ => b (_, _))).trans
    (Weight.congr_ae _ ?_ (len.bdd.imp fun _ b _ => b (_, _)) (len.bdd.imp fun _ b _ => b (_, _)))
  · refine mem (V := .measurable _) (A := fun z => A x (columnPt F z)) (joint_block fun a b => ?_)
    simp only [← e (a, b)]; exact measurable_tests_lim F fun i => X (a, b) (F.p i)
  · filter_upwards [(isLimit_rows F n).ae_forall (fun k => measurableSet_alike F (fun i => X k (F.p i)) fun i => X' k (F.p i))
      fun k => alike k _ (isLimit_rows F n)] with z h
    simp only [e, e'] at h
    exact (mem (sameBlocks h) :)

theorem typical_mirrors (off : On Λ.sitesᶜ X) : ∀ᶠ F in typicalFar W, Mirrors F Λ s r l R X := by
  suffices ∀ ε > 0, ∀ᶠ F in typicalFar W, ∃ X', Mirrors F Λ s r l R X' ∧ dist X X' < ε from
    (eventually_forall_pos this fun _ _ _ _ l => Exists.imp fun _ => .imp_right (·.trans_le l)).mono fun F h =>
      (isClosed_mirrors F Λ s r l R).closure_subset (Metric.mem_closure_iff.2 h)
  intro ε e
  obtain ⟨k, c, x, C, base, near⟩ := R.base.exists_expr_pi (A := S.letter) (X := X) (R.generate ▸ trivial) e
  obtain ⟨⟨T, sub, hT, fix⟩, U, hU, on⟩ := And.intro off (Site.exists_large (eventually_on C))
  obtain ⟨g, fixes, dis⟩ := exists_perm_disjoint hT (hU.union (Set.countable_iUnion fun j => Y.countable.image (c j))) Λ.finite.countable
    (Set.subset_compl_iff_disjoint_left.1 sub)
  rw [← (perm g).dist_eq, fix g fixes, Hom.map_relImage, Lax.map_pi] at near
  simp only [← perm_mul] at near
  simp only [Set.image_union, Set.image_iUnion, Set.disjoint_union_right, Set.disjoint_iUnion_right, ← Set.image_comp] at dis
  replace base := R.base.perm_mem g base
  filter_upwards [typical_equalMeans Λ s r same pos (Y := Y) (R.neutral base) (R.emb.on base (On.mono (On.image on g) dis.1.subset_compl_left))
    (c := (g * c ·)) (fun j => (dis.2 j).symm) x] with F h
  refine ⟨_, mirrors_of_near F Λ s r l R fun f emb _ δ d => ⟨_, _, _, (dist_self _).trans_le d.le, values_valueAt F R emb base _ x, ?_, h⟩, near⟩
  have (x : Letter) : S.mirror (S.letter x) = S.letter (x.1.map Anchor.mirror, x.2.mirror) := by obtain ⟨_ | g, m⟩ := x <;> simp [Members.letter, Anchor.mirror]
  simpa only [Hom.map_relImage, Lax.map_pi, SitedFieldEmbedding.map_perm, this, R.mirror_base base] using values_valueAt F R emb base _ _

end RankTwoForms.Points.Levels
