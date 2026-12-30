import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.UltrapowerEmbedding
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.IndependentCopies
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct

namespace SteinbergRankThree.Descent.OrderedCopies
open GaussianFoundations GaussianFoundations.Galois Maass Filter

variable {k K F A A' : Lin} [Tensor k] [Complete k] [Tensor K] [Complete K] [Tensor F] [Complete F] [Tensor A] [Tensor A'] {ι I J : Type} [Finite ι] {n : ℕ}

def Views (E : SubField F) (h : SitedFieldEmbedding F A) (P Q : SubField A) : Prop :=
  ∃ (I : Type) (𝒰 : Ultrafilter I) (σ : PartialFieldEmb Q (FieldUltrapower 𝒰 F)),
    (∀ {ι : Type} [Finite ι] (X : F.Sub ι), σ (h X) = udiag 𝒰 F X) ∧ ∀ {ι : Type} [Finite ι] {X : A.Sub ι}, P X → E.upow 𝒰 (σ X)

theorem exists_ultrapower_eq_iff {e : SitedFieldEmbedding K F} {𝒰 : Ultrafilter I} {X : (FieldUltrapower 𝒰 F).Sub ι} : (∃ Y, e.upow 𝒰 Y = X) ↔ e.range.upow 𝒰 X := by
  rw [← SitedFieldEmbedding.range_apply, SitedFieldEmbedding.range_uprod]

theorem views {e : SitedFieldEmbedding K F} (C : OrderedCopies e n) {j} (l : j < n) : Views e.range (C.high j) (C.field j) (C.field (j + 1)) := by
  simpa only [exists_ultrapower_eq_iff, Views] using C.view j l

theorem exists_choices (𝒱 : Ultrafilter J) (𝒰 : Ultrafilter I) : ∃ (D : Type) (𝒲 : Ultrafilter D) (f : D → J → I),
    Tendsto (fun p : D × J => (p.2, f p.1 p.2)) (uiter 𝒲 fun _ => 𝒱) (uiter 𝒱 fun _ => 𝒰) := by
  classical
  choose pick mem using fun s : Finset (Set I) => (s.eventually_all.2 fun S _ => eventually_imp_distrib_left.2
    fun m : S ∈ 𝒰 => eventually_mem_set.2 (Ultrafilter.mem_coe.2 m)).exists
  refine ⟨J → Finset (Set I), .of atTop, fun T j => pick (T j), fun S m => eventually_uiter.2 ?_⟩
  filter_upwards [Ultrafilter.of_le atTop (eventually_ge_atTop fun j => ({{i | (j, i) ∈ S}} : Finset (Set I)))] with T l
  exact (eventually_uiter.1 m).mono fun j => mem _ _ (l j (Finset.mem_singleton_self _))

namespace Views
variable {E : SubField F} {h : SitedFieldEmbedding F A} {P Q : SubField A} (v : Views E h P Q)
include v

theorem comap {h' : SitedFieldEmbedding F A'} {P' Q' : SubField A'} (τ : PartialFieldEmb Q' A) (high : ∀ {ι : Type} [Finite ι] (X : F.Sub ι), τ (h' X) = h X)
    (p : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : A'.Sub ι⦄, P' X → P (τ X)) (q : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : A'.Sub ι⦄, Q' X → Q (τ X)) : Views E h' P' Q' :=
  have ⟨I, 𝒰, σ, diag, low⟩ := v
  ⟨I, 𝒰, σ.comp τ q, by simp [high, diag], fun x => low (p x)⟩

variable (l : P ≤ Q) (m : ∀ {ι : Type} [Finite ι] (X : F.Sub ι), Q (h X)) (𝒱 : Ultrafilter J)
include l m

theorem exists_flatten : ∃ (I : Type) (𝒰 : Ultrafilter I) (σ : PartialFieldEmb (Q.upow 𝒱) (FieldUltrapower (uiter 𝒱 fun _ => 𝒰) F)),
    (∀ {ι : Type} [Finite ι] (X : J → F.Sub ι) [HasLim X], σ (ulim 𝒱 fun j => h (X j)) = ulim _ fun p => X p.1) ∧
      ∀ {ι : Type} [Finite ι] {X : (FieldUltrapower 𝒱 A).Sub ι}, P.upow 𝒱 X → E.upow _ (σ X) := by
  obtain ⟨I, 𝒰, σ, diag, low⟩ := v
  refine ⟨I, 𝒰, (FieldUltraproduct.flatten 𝒱 (fun _ => 𝒰) fun _ _ => F).compPartialFieldEmb (σ.upow 𝒱), fun X _ => ?_, ?_⟩
  · have := HasLim.comp X (Prod.fst : J × I → J)
    simpa [m, diag] using FieldUltraproduct.flatten_ultralimit (𝒰 := 𝒱) (𝒱 := fun _ => 𝒰) fun j _ => X j
  · rintro ι _ _ ⟨X, _, x, rfl⟩
    have := HasLim.partialFieldEmb_apply (fun _ => σ) fun j => l (x j)
    refine (FieldUltraproduct.uprod_flatten (F := fun _ _ => E)).2 ?_
    change SubField.uprod 𝒱 _ (σ.upow 𝒱 _)
    rw [PartialFieldEmb.uprod_ultralimit _ fun j => l (x j)]
    exact SubField.uprod_ultralimit (.of_forall fun j => low (x j))

theorem diag : Views E ((udiag 𝒱 A).comp h) (P.upow 𝒱) (Q.upow 𝒱) :=
  have ⟨_, _, σ, high, low⟩ := v.exists_flatten l m 𝒱
  ⟨_, _, σ, fun X => by simpa using high fun _ => X, low⟩

theorem upow : Views (E.upow 𝒱) (h.upow 𝒱) (P.upow 𝒱) (Q.upow 𝒱) := by
  obtain ⟨I, 𝒰, σ, high, low⟩ := v.exists_flatten l m 𝒱
  obtain ⟨D, 𝒲, f, t⟩ := exists_choices 𝒱 𝒰
  refine ⟨D, 𝒲, ((FieldUltraproduct.iterate 𝒲 (fun _ => 𝒱) fun _ _ => F).comp (FieldUltraproduct.reindex (fun _ => F) t)).compPartialFieldEmb σ, fun X => ?_, fun x => ?_⟩
  · obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    have := HasLim.comp X (Prod.fst : J × I → J); have := HasLim.comp X (Prod.snd : D × J → J)
    simp [high]
  · obtain ⟨Y, _, y, eq⟩ := low x
    have := HasLim.comp Y fun p : D × J => (p.2, f p.1 p.2)
    refine (FieldUltraproduct.uprod_iterate (F := fun _ _ => E) (Y := FieldUltraproduct.reindex _ t (σ _))).2 ?_
    rw [← eq, FieldUltraproduct.reindex_ultralimit]; exact SubField.uprod_ultralimit (.of_forall fun _ => y _)

end Views

noncomputable def upow {e : SitedFieldEmbedding K F} (C : OrderedCopies e n) (𝒱 : Ultrafilter J) : OrderedCopies (e.upow 𝒱) n where
  A := FieldUltrapower 𝒱 C.A
  field j := (C.field j).upow 𝒱
  mono _ _ l := SubField.ultrapower_mono (C.mono l)
  rich j l := (C.rich j l).upow 𝒱
  high j := (C.high j).upow 𝒱
  low_mem j l _ _ X := by
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    simp only [SitedFieldEmbedding.uprod_ultralimit]; exact SubField.uprod_ultralimit (.of_forall fun _ => C.low_mem j l _)
  high_mem j l _ _ X := by
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    simp only [SitedFieldEmbedding.uprod_ultralimit]; exact SubField.uprod_ultralimit (.of_forall fun _ => C.high_mem j l _)
  view j l := by
    simpa only [exists_ultrapower_eq_iff, Views, SitedFieldEmbedding.range_uprod] using (C.views l).upow (C.mono j.le_succ) (C.high_mem j l) 𝒱

variable {𝒰 : Ultrafilter I} {e : SitedFieldEmbedding K (FieldUltrapower 𝒰 k)}

def Between (C : OrderedCopies e n) : Prop := ∃ (c : SitedFieldEmbedding k C.A) (J : Type) (𝒱 : Ultrafilter J) (ρ : SitedFieldEmbedding C.A (FieldUltrapower 𝒱 k)),
  ∀ {ι : Type} [Finite ι] (X : k.Sub ι), C.field 0 (c X) ∧ ρ (c X) = udiag 𝒱 k X

variable [IsRich k] {i : SitedFieldEmbedding k K} (swaps : i.range.Swaps ⊤) (const : ∀ {ι : Type} [Finite ι] (X : k.Sub ι), e (i X) = udiag 𝒰 k X)
  (comm : ∀ {ι J : Type} [Finite ι] (𝒱 : Ultrafilter J) (Y : K.Sub ι) (X),
    rk ((udiag 𝒱 k).upow 𝒰 (e Y) ⊓ udiag 𝒰 _ X) = rk (udiag 𝒱 _ (e Y) ⊓ (udiag 𝒰 k).upow 𝒱 X))
include swaps const comm

theorem Between.exists_succ {C : OrderedCopies e n} (h : C.Between) : ∃ C' : OrderedCopies e (n + 1), C'.Between := by
  obtain ⟨c, J, 𝒱, ρ, h⟩ := h
  let a := ((udiag 𝒰 k).upow 𝒱).comp ρ
  let b := (udiag 𝒱 _).comp e
  let Φ (j) := (C.field j).image a ⊔ b.range
  have base {ι : Type} [Finite ι] (j) (X : k.Sub ι) : C.field j (c X) := C.mono j.zero_le (h X).1
  obtain ⟨τ, left, right⟩ := (a.transfer (udiag 𝒰 C.A)).exists_sup (b.transfer ((c.upow 𝒰).comp e)) <| by
    intro ι _ Y X y x
    obtain ⟨Y, rfl⟩ := b.range_apply.1 y; obtain ⟨X, rfl⟩ := a.range_apply.1 x
    refine .trans ?_ (comm 𝒱 Y (ρ X))
    obtain ⟨W, _, eq⟩ := exists_ultralimit_eq (e Y)
    rw [← (ρ.upow 𝒰).rk_eq]; simp [← eq, h]
  have maps (j) : Φ j ≤ τ.preimage ((C.field j).upow 𝒰) := by
    refine sup_le ?_ (b.range_le.2 fun _ _ Y => τ.preimage_apply.2 ⟨SubField.sup_right (b.range_self Y), ?_⟩)
    · intro ι _ X x
      obtain ⟨X, x, rfl⟩ := SubField.image_apply.1 x
      exact τ.preimage_apply.2 ⟨SubField.sup_left (a.range_self X), by simpa [left (a.range_self X)]⟩
    · obtain ⟨W, _, eq⟩ := exists_ultralimit_eq (e Y)
      rw [right (b.range_self Y), SitedFieldEmbedding.transfer_apply, SitedFieldEmbedding.comp_apply, ← eq, SitedFieldEmbedding.uprod_ultralimit]
      exact SubField.uprod_ultralimit (.of_forall fun _ => base j _)
  refine ⟨⟨FieldUltrapower 𝒱 (FieldUltrapower 𝒰 k), fun j => if j ≤ n then Φ j else ⊤, fun j m l => ?_, fun j _ => ?_, fun j => if j < n then a.comp (C.high j) else udiag 𝒱 _,
    fun j _ _ _ X => ?_, fun j _ _ _ X => ?_, fun j l => ?_⟩, b.comp i, _, _, FieldUltraproduct.flatten 𝒱 (fun _ => 𝒰) fun _ _ => k, fun X => ⟨?_, ?_⟩⟩
  · dsimp only; split_ifs
    exacts [sup_le_sup_right ((SubField.gc a).monotone_l (C.mono l)) _, le_top, by omega, le_top]
  · split_ifs with l
    · have r := (C.rich j l).image a
      refine r.hasPackingsAndSwaps_of_le_of_le le_sup_left <| sup_le le_baseConstantPart <| r.swaps_iff_le_exchangeable.1 <| (swaps.image b).mono ?_ le_rfl
      exact (SubField.gc b _ _).2 (i.range_le.2 fun _ _ X => SubField.image_apply.2 ⟨_, base j X, by simp [a, b, h, const]⟩)
    · exact rich_top
  · rw [ite_eq_left n.zero_le]; split_ifs with l
    exacts [SubField.sup_left ⟨_, C.low_mem j l X, rfl⟩, SubField.sup_right (b.range_self X)]
  · simp only [Nat.add_one_le_iff]; split_ifs with l
    exacts [SubField.sup_left ⟨_, C.high_mem j l X, rfl⟩, trivial]
  · simp only [exists_ultrapower_eq_iff]
    change Views e.range _ (if j ≤ n then Φ j else ⊤) (if j < n then Φ (j + 1) else ⊤)
    rw [ite_eq_left (Nat.le_of_lt_succ l)]; split_ifs with l
    · exact ((C.views l).diag (C.mono j.le_succ) (C.high_mem j l) 𝒰).comap (τ.restrict fun _ _ _ x => (maps _ x).1)
        (fun X => (left (a.range_self _)).trans (a.transfer_apply _)) (fun _ _ _ x => (maps _ x).2) fun _ _ _ x => (maps _ x).2
    · have : Φ j ≤ e.range.upow 𝒱 := sup_le ((SubField.gc a _ _).2 fun _ _ X _ => exists_ultrapower_eq_iff.1 ⟨i.upow 𝒱 (ρ X), by
        obtain ⟨W, _, eq⟩ := exists_ultralimit_eq (ρ X); simp [a, ← eq, const]⟩) (b.range_le.2 fun _ _ X => SubField.subfieldUltrapower_udiag_iff.2 (e.range_self X))
      exact ⟨J, 𝒱, .refl _, fun _ => rfl, fun x => this x⟩
  · simp only [Nat.zero_le, ↓reduceIte]; exact SubField.sup_right (b.range_self _)
  · simpa [b, const] using FieldUltraproduct.flatten_ultralimit (𝒰 := 𝒱) (𝒱 := fun _ => 𝒰) fun _ _ => X

theorem exists_between : ∀ n, ∃ C : OrderedCopies e n, C.Between
  | 0 => ⟨⟨FieldUltrapower 𝒰 k, fun _ => ⊤, monotone_const, fun _ _ => rich_top, fun _ => .id _, nofun, nofun, nofun⟩, udiag 𝒰 k, I, 𝒰, .id _, fun _ => ⟨trivial, rfl⟩⟩
  | n + 1 => (exists_between n).elim fun _ => Between.exists_succ swaps const comm

end SteinbergRankThree.Descent.OrderedCopies

namespace SteinbergRankThree.Constants.Small
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass

variable {L k K : Lin} [World L] [Tensor k] [Complete k] [IsRich k] [Tensor K] [Complete K] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}
  {𝔽 : SmallField N} {𝓔 : Enlargement 𝔽 k K} {ξ : PartialFieldEmb 𝔽.field k} {I : Type} {𝒰 : Ultrafilter I} {z : I → Z} {e : SitedFieldEmbedding K (FieldUltrapower 𝒰 k)}

theorem IsFlat.orderedCopies (flat : IsFlat 𝔽) (h : 𝓔.IsValues ξ z e) (n : ℕ) : Nonempty (Descent.OrderedCopies e n) :=
  (Descent.OrderedCopies.exists_between (flat.swaps 𝓔) h.const (fun 𝒱 => flat.limits_comm h 𝒱) n).nonempty

end SteinbergRankThree.Constants.Small
