import Gln.GaussianModel.Ramanujan.Variety.ZariskiCovering
import Gln.GaussianModel.Ramanujan.Variety.Points.Topology

noncomputable section
namespace RamanujanBound.Variety.Covering
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {Γ : Type} [Group Γ] {C : X.Covering Γ} {x y : X.Point} {γ δ : Γ}
  {S : Set X.Point}

namespace Piece
variable {T U : C.Piece}

theorem le_def : T ≤ U ↔ T.pts ⊆ U.pts := .rfl
theorem mem_base : x ∈ T.base ↔ ∃ γ, (x, γ) ∈ T.pts := .rfl
theorem isClosed_base (T : C.Piece) : IsClosed T.base := T.closed
theorem base_subset (T : C.Piece) : T.base ⊆ C.Z := fun _ ⟨_, h⟩ => T.mem_Z h
@[gcongr] theorem base_mono (h : T ≤ U) : T.base ⊆ U.base := fun _ => Exists.imp fun _ m => h m
@[simp] theorem pts_bot : (⊥ : C.Piece).pts = ∅ := rfl
@[simp] theorem base_bot : (⊥ : C.Piece).base = ∅ := by simp [base]
@[simp] theorem pts_inf [IsNoetherianRing X.A] : (T ⊓ U).pts = T.pts ∩ U.pts := rfl
@[simp] theorem base_smul : (δ • T).base = T.base := Set.ext fun x => ((mul_left_surjective δ⁻¹).exists (p := fun γ => (x, γ) ∈ T.pts)).symm
theorem base_eq_empty : T.base = ∅ ↔ T = ⊥ := by simp [Piece.ext_iff, Set.eq_empty_iff_forall_notMem, mem_base]

theorem eq_of_le (h : T ≤ U) (b : U.base ⊆ T.base) : T = U :=
  h.antisymm fun ⟨_, γ⟩ m => (b ⟨γ, m⟩).elim fun _ n => U.unique (h n) m ▸ n

@[simp] theorem smul_le_smul : δ • T ≤ δ • U ↔ T ≤ U :=
  ⟨fun h ⟨x, γ⟩ m => by simpa using h (a := (x, δ * γ)) (by simpa), fun h _ m => h m⟩

@[simp] theorem smul_bot : δ • (⊥ : C.Piece) = ⊥ := rfl
theorem smul_inf [IsNoetherianRing X.A] : δ • (T ⊓ U) = δ • T ⊓ δ • U := rfl

theorem disjoint_smul (T : C.Piece) (h : γ ≠ δ) : Disjoint (γ • T).pts (δ • T).pts :=
  Set.disjoint_left.2 fun _ a b => h (by simpa using T.unique a b)

def restrict (T : C.Piece) (S : Set X.Point) (h : IsClosed S) : C.Piece where
  pts := {p | p ∈ T.pts ∧ p.1 ∈ S}
  mem_Z m := T.mem_Z m.1
  closed := by convert T.closed.inter h using 1; ext; simp
  spec m l := ⟨T.spec m.1 l, Point.mem_of_isClosed h m.2 l⟩
  unique m n := T.unique m.1 n.1

@[simp] theorem mem_restrict {h : IsClosed S} : (x, γ) ∈ (T.restrict S h).pts ↔ (x, γ) ∈ T.pts ∧ x ∈ S := .rfl
@[simp] theorem base_restrict {h : IsClosed S} : (T.restrict S h).base = T.base ∩ S := by ext; simp [base]
theorem restrict_le {h : IsClosed S} : T.restrict S h ≤ T := fun _ => And.left

def union {ι : Type*} [Finite ι] (T : ι → C.Piece) (h : ∀ i j x γ δ, (x, γ) ∈ (T i).pts → (x, δ) ∈ (T j).pts → γ = δ) : C.Piece where
  pts := {p | ∃ i, p ∈ (T i).pts}
  mem_Z := fun ⟨i, m⟩ => (T i).mem_Z m
  closed := by convert isClosed_iUnion_of_finite fun i => (T i).closed using 1; ext; simpa using exists_comm
  spec := fun ⟨i, m⟩ l => ⟨i, (T i).spec m l⟩
  unique := fun ⟨i, m⟩ ⟨j, n⟩ => h i j _ _ _ m n

@[simp] theorem mem_union {ι : Type*} [Finite ι] {T : ι → C.Piece} {h p} : p ∈ (union T h).pts ↔ ∃ i, p ∈ (T i).pts := .rfl
@[simp] theorem base_union {ι : Type*} [Finite ι] {T : ι → C.Piece} {h} : (union T h).base = ⋃ i, (T i).base := by ext; simpa [base] using exists_comm

@[simp] theorem mem_comap {f : Map Y X} {y : Y.Point} : (y, γ) ∈ (T.comap f).pts ↔ (f.pt y, γ) ∈ T.pts := .rfl
@[simp] theorem base_comap (f : Map Y X) : (T.comap f).base = f.pt ⁻¹' T.base := rfl
theorem comap_smul (f : Map Y X) : (δ • T).comap f = δ • T.comap f := rfl
theorem comap_inf [IsNoetherianRing X.A] [IsNoetherianRing Y.A] (f : Map Y X) : (T ⊓ U).comap f = T.comap f ⊓ U.comap f := rfl
@[gcongr] theorem comap_mono (f : Map Y X) (h : T ≤ U) : T.comap f ≤ U.comap f := fun _ m => h m

end Piece

@[simp] theorem mem_closure {h : x ∈ C.Z} : (y, δ) ∈ (C.closure x h γ).pts ↔ x ≤ y ∧ δ = γ * C.move x y := .rfl
@[simp] theorem base_closure {h : x ∈ C.Z} : (C.closure x h γ).base = .Ici x := by ext; simp [Piece.base]
theorem self_mem_closure (h : x ∈ C.Z) : (x, γ) ∈ (C.closure x h γ).pts := by simp [C.move_self h]

@[simp] theorem closure_le {h : x ∈ C.Z} {T : C.Piece} : C.closure x h γ ≤ T ↔ (x, γ) ∈ T.pts :=
  ⟨fun l => l (self_mem_closure h), fun m ⟨_, _⟩ n => (mem_closure.1 n).2 ▸ T.spec m n.1⟩

@[simp] theorem smul_closure {h : x ∈ C.Z} : δ • C.closure x h γ = C.closure x h (δ * γ) := by
  ext ⟨y, ε⟩; simp [inv_mul_eq_iff_eq_mul, mul_assoc]

variable [IsNoetherianRing X.A]

namespace Piece

instance instWellFoundedLT : WellFoundedLT C.Piece :=
  StrictMono.wellFoundedLT (f := fun T : C.Piece => (⟨T.base, T.closed⟩ : TopologicalSpace.Closeds X.Point))
    fun _ _ h => lt_of_le_not_ge (base_mono h.le) fun b => h.ne (eq_of_le h.le b)

theorem exists_generic (T : C.Piece) : ∃ t : Finset (X.Point × Γ), ↑t ⊆ T.pts ∧ ∀ y δ, (y, δ) ∈ T.pts → ∃ p ∈ t, p.1 ≤ y ∧ δ = p.2 * C.move p.1 y := by
  classical
  obtain ⟨t, ht⟩ := exists_finset_generic T.closed
  choose! c hc using fun x (h : x ∈ t) => (ht x).2 ⟨x, h, le_rfl⟩
  refine ⟨t.image fun x => (x, c x), by simpa [Set.subset_def] using hc, fun y δ m => ?_⟩
  obtain ⟨x, hx, l⟩ := (ht y).1 ⟨δ, m⟩
  exact ⟨_, Finset.mem_image_of_mem _ hx, l, T.unique m (T.spec (hc x hx) l)⟩

theorem finite_meet (T U : C.Piece) : {δ : Γ | (T.pts ∩ (δ • U).pts).Nonempty}.Finite := by
  obtain ⟨t, ht⟩ := exists_finset_generic (T.closed.inter U.closed)
  choose! c hc using fun x (h : x ∈ t) => ((ht x).2 ⟨x, h, le_rfl⟩).1
  choose! d hd using fun x (h : x ∈ t) => ((ht x).2 ⟨x, h, le_rfl⟩).2
  refine (t.finite_toSet.image fun x => c x * (d x)⁻¹).subset fun δ ⟨⟨y, γ⟩, a, b⟩ => ?_
  obtain ⟨x, hx, l⟩ := (ht y).1 ⟨⟨_, a⟩, _, b⟩
  obtain rfl := T.unique a (T.spec (hc x hx) l)
  have e : d x = δ⁻¹ * c x := mul_right_cancel ((U.unique (U.spec (hd x hx) l) b).trans (mul_assoc ..).symm)
  exact ⟨x, hx, by simp [e]⟩

theorem finite_inf_ne_bot (T U : C.Piece) : {δ : Γ | T ⊓ δ • U ≠ ⊥}.Finite := by
  simpa [Piece.ext_iff, Set.nonempty_iff_ne_empty] using T.finite_meet U

theorem iUnion_base_inf (T U : C.Piece) : ⋃ δ : Γ, (T ⊓ δ • U).base = T.base ∩ U.base :=
  Set.ext fun _ => Set.mem_iUnion.trans ⟨fun ⟨_, _, a, b⟩ => ⟨⟨_, a⟩, _, b⟩, fun ⟨⟨γ, a⟩, δ, b⟩ => ⟨γ * δ⁻¹, γ, a, by simpa⟩⟩

theorem disjoint_base_inf (T U : C.Piece) (h : γ ≠ δ) : Disjoint (T ⊓ γ • U).base (T ⊓ δ • U).base :=
  Set.disjoint_left.2 fun _ ⟨_, a, b⟩ ⟨_, c, d⟩ => Set.disjoint_left.1 (U.disjoint_smul h) b (T.unique c a ▸ d)

theorem exists_image [IsNoetherianRing Y.A] (f : Map Y X) (T : (C.comap f).Piece) :
    ∃ t : Finset C.Piece, ∀ y γ, (y, γ) ∈ T.pts → ∃ U ∈ t, (f.pt y, γ) ∈ U.pts := by
  classical
  obtain ⟨t, l, ht⟩ := T.exists_generic
  refine ⟨t.attach.image fun p => C.closure (f.pt p.1.1) (f.le_pt.2 (T.mem_Z (l p.2))) p.1.2, fun y γ m => ?_⟩
  obtain ⟨p, hp, l, e⟩ := ht y γ m
  exact ⟨_, Finset.mem_image_of_mem _ (t.mem_attach ⟨p, hp⟩), f.pt_mono l, e⟩

end Piece

variable (C)

theorem exists_pieces (h : IsClosed S) (l : S ⊆ C.Z) : ∃ t : Finset C.Piece, ⋃ T ∈ t, T.base = S := by
  classical
  obtain ⟨t, ht⟩ := exists_finset_generic h
  refine ⟨t.attach.image fun x : t => C.closure x.1 (l ((ht x).2 ⟨x, x.2, le_rfl⟩)) 1, ?_⟩
  rw [Finset.set_biUnion_finset_image]
  ext y; simp [ht]

theorem exists_skeleton (h : IsClosed S) : ∃ (t : Finset X.Point) (η : X.Point → X.Point), ∀ x ∈ S,
    η x ∈ t ∧ η x ∈ S ∧ η x ≤ x ∧ ∀ y, x ≤ y → ∃ z ∈ t, η x ≤ z ∧ η y ≤ z ∧ z ≤ y := by
  classical
  obtain ⟨t, ht⟩ := exists_finset_generic h
  choose! η mem le using fun x => (ht x).1
  choose u hu using fun a b : X.Point => exists_finset_generic ((isClosed_Ici (a := a)).inter (isClosed_Ici (a := b)))
  refine ⟨t ∪ t.biUnion fun a => t.biUnion (u a), η, fun x hx => ⟨by simp [mem x hx], (ht _).2 ⟨_, mem x hx, le_rfl⟩, le x hx, fun y l => ?_⟩⟩
  have hy := Point.mem_of_isClosed h hx l
  obtain ⟨z, hz, l⟩ := (hu (η x) (η y) y).1 ⟨(le x hx).trans l, le y hy⟩
  obtain ⟨a, b⟩ := (hu _ _ z).2 ⟨z, hz, le_rfl⟩
  exact ⟨z, Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, mem x hx, Finset.mem_biUnion.2 ⟨_, mem y hy, hz⟩⟩), a, b, l⟩

theorem exists_finite_move : ∃ (c : X.Point → Γ) (t : Finset Γ), ∀ x ∈ C.Z, ∀ y, x ≤ y → c x * C.move x y * (c y)⁻¹ ∈ t := by
  classical
  obtain ⟨t, η, h⟩ := exists_skeleton (isClosed_zeros C.I)
  refine ⟨fun x => C.move (η x) x, (t ×ˢ t ×ˢ t).image fun p => C.move p.1 p.2.2 * (C.move p.2.1 p.2.2)⁻¹, fun x hx y l => ?_⟩
  obtain ⟨xt, xZ, lx, H⟩ := h x hx
  obtain ⟨yt, yZ, -⟩ := h y (mem_zeros_of_le hx l)
  obtain ⟨z, zt, a, b, c⟩ := H y l
  refine Finset.mem_image.2 ⟨(η x, η y, z), by simp [xt, yt, zt], ?_⟩
  rw [C.move_mul xZ lx l, ← C.move_mul xZ a c]
  beta_reduce
  rw [← C.move_mul yZ b c]
  group

theorem exists_trivial (x : X.Point) : ∃ (s : X.Form) (c : X.Point → Γ), s.val ∈ X.irr ∧ s.val ∉ x.ideal ∧
    ∀ y ∈ C.Z, ∀ z, y ≤ z → s.val ∉ z.ideal → c y * C.move y z = c z := by
  obtain ⟨t, η, h⟩ := exists_skeleton (isClosed_zeros C.I)
  obtain ⟨s, irr, n, sub⟩ := exists_chart (x := x)
    ((t.finite_toSet.inter_of_left {z | ¬ z ≤ x}).isClosed_biUnion fun z _ => isClosed_Ici (a := z)).isOpen_compl (by simp)
  refine ⟨s, fun y => (C.move (η y) x)⁻¹ * C.move (η y) y, irr, n, fun y hy z l hz => ?_⟩
  obtain ⟨-, yZ, ly, H⟩ := h y hy
  obtain ⟨-, zZ, -⟩ := h z (mem_zeros_of_le hy l)
  obtain ⟨w, wt, a, b, c⟩ := H z l
  have d : w ≤ x := by_contra fun n => sub hz (Set.mem_biUnion (x := w) ⟨wt, n⟩ c)
  beta_reduce
  rw [mul_assoc, C.move_mul yZ ly l, ← C.move_mul yZ a c, ← C.move_mul zZ b c, ← C.move_mul yZ a d, ← C.move_mul zZ b d]
  group

end RamanujanBound.Variety.Covering
