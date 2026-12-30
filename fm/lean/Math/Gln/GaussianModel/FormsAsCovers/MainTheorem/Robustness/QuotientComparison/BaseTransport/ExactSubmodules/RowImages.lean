import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.CellLinearity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.QuotientRows

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Along
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Summit.Model Summit.Model.Over Matrix
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Summit.Prime (stack)
open Summit.Prime.Strong (flatten mul_flatten)
open Summit.Prime.Pairs (Stays columns)
variable {B : Summit.Prime.Ground} {K I ι κ : Type} [OpField K] [Countable I] [Fintype ι] [DecidableEq ι] [Fintype κ] {m : ℕ} {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} {T : Set Site}
  {G : Site ↪ Site} {k : ι → ℕ} {φ : Op (c.Λ m).L →+* K}

def cols (C : ∀ l, Matrix (Fin (k l)) Unit K) : (ι → K) →ₗ[Kᵐᵒᵖ] Fin (Fintype.card (Σ l, Fin (k l))) → K := flatten ∘ₗ .piMap fun l => Mx.lin (C l) ∘ₗ .pi fun _ => .id

variable {Z : Set K} {α β : Type} [Fintype α] [Fintype β] {U V : Submodule Kᵐᵒᵖ (α → K)}

def IsWellBehaved (Z : Set K) (x : K) : Prop := Lies (.range odd) x ∧ ∀ z ∈ Z, Commute z x

omit [Fintype β] in
theorem commute_mulVec {M : Matrix β α K} {z : K} (h : ∀ i j, Commute z (M i j)) (v) : M *ᵥ z • v = z • (M *ᵥ v) :=
  funext fun i => (Finset.sum_congr rfl fun j _ => ((h i j).left_comm _).symm).trans (Finset.mul_sum ..).symm

namespace IsScalar
omit [Fintype α] [Fintype β] in
theorem image (h : IsScalar Z T U) (f : (α → K) →ₗ[Kᵐᵒᵖ] β → K) (x : ∀ (g : 𝔖) v, f (spare g • v) = spare g • f v) (y : ∀ z ∈ Z, ∀ v, f (z • v) = z • f v) : IsScalar Z T (U.map f) :=
  ⟨h.fg.map _, fun g k _ ⟨v, m, e⟩ => ⟨_, h.stays g k v m, e ▸ x g v⟩, fun z k _ ⟨v, m, e⟩ => ⟨_, h.keeps z k v m, e ▸ y z k v⟩⟩

theorem map (h : IsScalar Z T U) {M : Matrix β α K} (q : ∀ i j, IsWellBehaved Z (M i j)) : IsScalar Z T (U.map (Mx.lin M)) :=
  h.image _ (Summit.Prime.Inner.Folding.spare_mulVec (q · · |>.1)) fun z k => commute_mulVec (q · · |>.2 z k)

theorem cols {V} (h : IsScalar Z T V) {C : ∀ l, Matrix (Fin (k l)) Unit K} (q : ∀ l i j, IsWellBehaved Z (C l i j)) : IsScalar Z T (V.map (cols C)) :=
  h.image _ (fun g v => funext fun _ => congrFun (Summit.Prime.Inner.Folding.spare_mulVec (q _ · · |>.1) g fun _ => v _) _)
    fun z m v => funext fun _ => congrFun (commute_mulVec (q _ · · |>.2 z m) fun _ => v _) _

omit [Fintype α] in
theorem bot : IsScalar (α := α) Z T ⊥ := ⟨Submodule.fg_bot, fun _ _ _ (e : _ = _) => by simp [e], by simp⟩

omit [Fintype α] in
theorem sup (h : IsScalar Z T U) (k : IsScalar Z T V) : IsScalar Z T (U ⊔ V) := by
  refine ⟨h.fg.sup k.fg, fun g i v m => ?_, fun g i v m => ?_⟩ <;> obtain ⟨x, p, y, q, rfl⟩ := Submodule.mem_sup.1 m <;> rw [smul_add]
  exacts [Submodule.add_mem_sup (h.stays g i x p) (k.stays g i y q), Submodule.add_mem_sup (h.keeps g i x p) (k.keeps g i y q)]

theorem heap {A : ∀ l, Submodule Kᵐᵒᵖ (Fin (k l) → K)} (h : ∀ l, IsScalar Z T (A l)) : IsScalar Z T (heap A) :=
  ⟨(Rk_heap (h · |>.fg)).1, fun g i _ ⟨v, m, e⟩ => ⟨spare g • v, fun l t => (h l).stays g i _ (m l t), e ▸ rfl⟩, fun z i _ ⟨v, m, e⟩ => ⟨z • v, fun l t => (h l).keeps z i _ (m l t), e ▸ rfl⟩⟩

theorem img {W : Matrix α κ K} (x : ∀ g : 𝔖, (∀ t ∈ T, g t = t) → ∃ C : Matrix κ κ K, spare g • W = W * C) (y : ∀ z ∈ Z, ∃ C : Matrix κ κ K, z • W = W * C) : IsScalar Z T (Mx.img W) := by
  refine ⟨fg_img _, ?_, ?_⟩ <;> rintro g i _ ⟨v, rfl⟩
  · obtain ⟨C, e⟩ := x g i
    exact ⟨C *ᵥ spare g • v, (mulVec_mulVec _ W C).trans (e ▸ funext fun _ => by simp [mulVec, dotProduct, Finset.smul_sum])⟩
  obtain ⟨C, e⟩ := y g i
  exact ⟨C *ᵥ v, (mulVec_mulVec _ W C).trans (e ▸ smul_mulVec ..)⟩
end IsScalar

variable (G φ) in
def IsMatrixImage (V : Submodule Kᵐᵒᵖ (ι → K)) : Prop := ∃ (T : _) (W : Matrix ι ι _), c.HasSpan m T W ∧ V = Mx.img (W.map (φ.comp (moveHom G)))

variable (c) in
abbrev fixedCell : B.Cell (pure ()) := c.along (fun _ => ()) (Ultrafilter.eq_of_le (le_pure_iff.2 (mem_map.2 (univ_mem' fun _ => rfl))))

theorem isMatrixImage_columns {X : c.Sub ι} (h : (fixedCell c).IsSub T X) (count : T.Countable) : IsMatrixImage G φ (Values.grow (φ.comp (moveHom G)) (columns (X m))) := by
  obtain ⟨A, e⟩ : ∃ A : Matrix ι ι (Op (c.Λ m).L), Op.null A = X m := Op.exists_null (X m)
  have eq {A : Matrix ι ι _} (e : Op.null A = X m) := (congrArg columns e).symm.trans (Summit.Prime.Pairs.columns_null A)
  have fg : (columns (X m)).FG := by
    obtain ⟨S, reg, -⟩ := Mx.regular A
    rw [eq e, show (Mx.lin A).ker = Mx.img (1 - S * A) from le_antisymm (fun v (z : A *ᵥ v = 0) => ⟨v, by rw [Mx.lin_apply, sub_mulVec, ← mulVec_mulVec, z]; simp⟩)
      (by rintro _ ⟨v, rfl⟩; exact (mulVec_mulVec ..).trans (by simp [mul_sub, ← mul_assoc, reg]))]
    exact fg_img _
  obtain ⟨W, on, span⟩ := Stays.liesOn (U := columns (X m)) (fun g fix v i => (eq (A := spare g • A)
    ((show Op.null (spare g • A) = perm (spare g) (Op.null A) by simp [Op.null]).trans (e ▸ (Summit.Prime.on_even_iff count).1 (h.lies m) g fix))).ge <| funext fun l => by
      simpa [mulVec, dotProduct, Finset.smul_sum] using congrArg (spare g • ·) (congrFun ((eq e).le i) l)) count fg
  replace span := span.trans ((le_of_zero fg ((Rk.closure_left ..).trans (Rk.eq_zero le_rfl))).antisymm (Rk.le_closure _))
  refine ⟨T, W, ⟨count, lies_pi.2 (lies_pi.2 <| on ·), fun a l => ?_⟩, by rw [← span, Values.grow_img]⟩
  have mem (j) : (W · j) ∈ columns (X m) := span.le ⟨Pi.single j 1, by ext; simp⟩
  choose C spec using fun j => span.ge (show (c.ρ m (B.ofFixed I a) * W · j) ∈ columns (X m) from fun v => h.keeps m (a := B.ofFixed _ a) (lies_pi.2 fun _ => l) _ (mem j v))
  exact ⟨.of fun i j => C j i, Matrix.ext fun i j => (congrFun (spec j) i).symm⟩

theorem isSub_box {X : ι → c.Sub} (h : ∀ l, c.IsSub T (X l)) : c.IsSub T fun m => FormsAsCovers.Tuples.Stable.box (X · m) := Summit.Prime.Ground.Cell.isSub_iff.2 fun m => by
  have (l : ι) := Summit.Prime.Ground.Cell.isSub_iff.1 (h l) m
  unfold FormsAsCovers.Tuples.Stable.box; in_class

theorem isSub_along {J : Type} [Countable J] {𝒮 : Ultrafilter J} {π : I → J} (e : 𝒰.map π = 𝒮) {X : c.Sub} (k : (c.along π e).IsSub T X) : (fixedCell c).IsSub T X :=
  ⟨k.lies, fun m a o => k.keeps m (a := B.pull (fun _ => ()) a) (lies_pi.2 fun _ => o.apply ())⟩

theorem isMatrixImage_boxes {X Y : ι → c.Sub} {R : c.Sub ι} (x : ∀ l, ∃ T : Set Site, T.Countable ∧ (fixedCell c).IsSub T (X l))
    (y : ∀ l, ∃ T : Set Site, T.Countable ∧ (fixedCell c).IsSub T (Y l)) (count : T.Countable) (sub : c.IsSub T R) :
    IsMatrixImage G φ (Values.grow (φ.comp (moveHom G)) (columns (FormsAsCovers.Tuples.Stable.box (X · m) ⊔ R m ⊓ FormsAsCovers.Tuples.Stable.box (Y · m)))) := by
  choose U cU x using x; choose V cV y using y
  have le (l) := Set.union_subset_iff.1 (Set.subset_union_of_subset_right (Set.subset_iUnion (fun l => U l ∪ V l) l) T)
  replace sub : (fixedCell c).IsSub T R := sub.along _
  have := (isSub_box fun l => (x l).mono (le l).1).sup ((sub.mono Set.subset_union_left).inf (isSub_box fun l => (y l).mono (le l).2))
  exact isMatrixImage_columns (c := c) (X := fun m => FormsAsCovers.Tuples.Stable.box (X · m) ⊔ R m ⊓ FormsAsCovers.Tuples.Stable.box (Y · m)) this (count.union (Set.countable_iUnion fun l => (cU l).union (cV l)))

theorem IsMatrixImage.isScalar {V E} (h : IsMatrixImage (ι := ι) G φ V) (screen : AgreesOnSites E G B.sites)
    (fix : ∀ g : 𝔖, (∀ t ∈ T, g t = t) → ∀ x, spare g • φ (QuaternionForms.move G x) = φ (QuaternionForms.move G x)) : IsScalar (scalars m c (φ.comp (moveHom E))) T V := by
  obtain ⟨_, W, span, rfl⟩ := h
  refine .img (fun g i => ⟨1, (Matrix.ext fun _ _ => fix g i _).trans (Matrix.mul_one _).symm⟩) ?_
  rintro _ ⟨a, off, rfl⟩
  obtain ⟨C, e⟩ := screen.keeps B.countable span off
  exact ⟨C.map φ, .trans (Matrix.ext fun _ _ => (_root_.map_mul φ ..).symm) ((congrArg (Matrix.map · φ) e).trans Matrix.map_mul)⟩

theorem keeps_fresh {C : Submodule Kᵐᵒᵖ (β → K)} (x : Weak.Invariant U) (inv : Weak.Invariant C) (fg : C.FG) {z : K} {S : Set Site} (few : S.Countable) (count : T.Countable)
    (kept : ∀ v ∈ C, z • v ∈ C) {M : Matrix β α K} (maps : ∀ v ∈ U, M *ᵥ v ∈ C) (comm : ∀ γ : 𝔖, (∀ t ∈ S, γ t ∉ T) → ∀ i j, Commute (spare γ • z) (M i j)) {v} (mem : v ∈ U) :
    M *ᵥ z • v ∈ C := by
  classical
  let W (s : Finset (𝔖 × U)) : Matrix α s K := .of fun i p => spare p.1.1 • z * p.1.2.1 i
  have col (g : 𝔖) {v} (m : v ∈ U) : (spare g • z) • v ∈ ⨆ s, Mx.img (W s) :=
    Submodule.mem_iSup_of_mem {(g, (⟨v, m⟩ : U))} ⟨Pi.single ⟨_, Finset.mem_singleton_self _⟩ 1, by ext; simp [W]⟩
  have gen {γ : Type} [Fintype γ] {W : Matrix α γ K} {V : Submodule Kᵐᵒᵖ _} (h : ∀ p, (W · p) ∈ V) : Mx.img W ≤ V := by
    rintro _ ⟨t, rfl⟩; exact Set.mem_of_eq_of_mem (by ext; simp [mulVec, dotProduct]) (V.sum_mem (t := .univ) fun p _ => V.smul_mem (.op (t p)) (h p))
  have le : Rk (⨆ s, Mx.img (W s)) ⊥ ≤ Rk ((⨆ s, Mx.img (W s)) ⊓ C.comap (Mx.lin M)) ⊥ := by
    rw [Rk.iSup_left (Monotone.directed_le fun s t l => gen fun p => ⟨Pi.single ⟨p, Finset.mem_of_subset l p.2⟩ 1, by ext; simp [W]⟩)]
    refine iSup_le fun s => ?_
    obtain ⟨J, off⟩ := Summit.Prime.Pairs.exists_avoid count
    obtain ⟨g, e⟩ := Site.exists_extend (Set.countable_iUnion fun p : s => few.image p.1.1) J.injective.injOn
    rw [Mx.Rk_img, ← Mx.rk_copy (spare g), ← Mx.Rk_img]
    refine Rk.mono_left (gen fun p => Set.mem_of_eq_of_mem (y := (spare (g * p.1.1) • z) • spare g • p.1.2.1) (by ext; simp [W, mul_smul])
      ⟨col _ (x g _ p.1.2.2), Submodule.mem_comap.2 ?_⟩)
    rw [Mx.lin_apply, commute_mulVec (comm _ fun t n => (e _ (Set.mem_iUnion.2 ⟨p, t, n, rfl⟩)).symm ▸ off _)]
    generalize g * p.1.1 = γ
    exact Set.mem_of_eq_of_mem (by ext; simp) (inv γ _ (kept _ (inv γ⁻¹ _ (maps _ (x g _ p.1.2.2)))))
  rw [← Rk.add_of_le (inf_le_left (b := C.comap (Mx.lin M))) bot_le, Rk.self_inf] at le
  refine le_of_zero fg (le_zero_iff.1 (((Rk.anti_right (Submodule.map_comap_le ..)).trans (Rk.map_le (Mx.lin M) ..)).trans
    (ENNReal.le_of_add_le_add_right finite (le.trans (zero_add _).ge)))) ⟨_, col 1 mem, congrArg (M *ᵥ ·) (by simp)⟩

end FormsAsCovers.Summit.Robustness.Along
