import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.SpecialLinearGroup
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.LabelledRing

noncomputable section
namespace FormsAsCovers.Blur.Different
open Grand GaussianFoundations GaussianFoundations.Galois 𝔸 Diagonal Hodge Filter Topology
open scoped Matrix.Norms.Elementwise Pointwise

variable {P : Type} [Fintype P] [DecidableEq P] {q : P → ℕ} [∀ p, Fact (q p).Prime] {k m n a : ℕ}

variable (q k m) in
@[ext] structure Depth where
  cell : Subgroup (Special q k)
  isCell : IsCell cell
  le : cell ≤ level q k m

instance : Preorder (Depth q k m) := .lift fun l => OrderDual.toDual l.cell
instance : OrderBot (Depth q k m) := { bot := ⟨_, isCell_level m, le_rfl⟩, bot_le := Depth.le }
instance : IsDirectedOrder (Depth q k m) := ⟨fun a b => ⟨⟨_, a.isCell.inf b.isCell, inf_le_left.trans a.le⟩, fun _ => And.left, fun _ => And.right⟩⟩

variable [HasField n] [NeZero n] (ι : ∀ p, Fld n →+* ℚ_[q p]) (inj : q.Injective) (two : 2 ≤ frank n) {E : Set (Label n)} (compact : IsCompact E) (off : ∀ p, E ⊆ away (ι p))

variable (m) in
def cells : Cells n (Special q (frank n)) (Depth q (frank n) m) where
  label := labels ι inj
  cell := Depth.cell
  anti _ _ := id
  compact l := l.isCell.compact.image (continuous_labels ι inj)
  index l := l.cell.relIndex (level q (frank n) m)
  index_bot := Subgroup.relIndex_self _
  cosets {l l'} le := (l'.isCell.exists_cosets l.isCell).imp fun _ => .imp fun _ => .imp_left fun e => by
    rw [← e, mul_comm, Subgroup.relIndex_mul_relIndex l'.cell l.cell _ le l.le]
  conj g l₀ := (eventually_ge_atTop ⟨_, (isCell_level m).inf (l₀.isCell.conj g), inf_le_left⟩).mono fun l (le : l.cell ≤ _ ⊓ _) => by
    have : conjugate g⁻¹ l.cell ≤ l₀.cell := fun h k => by simpa [mul_assoc] using mem_conjugate.1 (le (mem_conjugate.1 k)).2
    exact ⟨⟨_, l.isCell.conj g⁻¹, this.trans l₀.le⟩, this, (isCell_level m).relIndex_conj (perfect two) l.isCell l.le (this.trans l₀.le), by simp [mul_assoc]⟩
  E := E
  isCompact := compact
  comm _ k := (Subgroup.mem_centralizer_singleton_iff.1 (labels_mem ι inj fun p => Subgroup.mem_centralizer_singleton_iff.2 (commute_away (off p k) _).eq.symm)).symm
  inj {x x' g g'} k k' e := funext fun p => by
    rw [labels_eq ι inj g p, labels_eq ι inj g' p, mul_assoc, mul_assoc] at e
    exact eq_of_label (mul_mem (labels_mem_away ι inj (by simp)) (off p k)) (mul_mem (labels_mem_away ι inj (by simp)) (off p k')) e

variable {L : Lin} [World L] [Arith L] {S : Square L n} {β : Set (Label n)} {𝔾 : Subgroup (Label n)} {C : ℝ}

theorem glues_iUnion {Ω J : Type} [Fintype Ω] [Fintype J] [Nonempty J] {A : Ω → Set (Label n)} {U : Ω × J → Set (Label n)} (pure : S.IsPure) (h : S.Glues 1 C U)
    (cover : ∀ ω, A ω ⊆ ⋃ j, U (ω, j)) (sep : ∀ ω j, S.Separated 1 (U (ω, j)) (A ω \ U (ω, j))) : S.Glues 1 C A := fun D d => by
  have near := (S.G.comap_le (LinearMap.funLeft S.Λ S.Amb (Prod.fst : Ω × J → Ω)) ..).trans (h D d).le
  refine S.G.zero_trans (Y := (S.Γ ((C, C) + D)).map (.pi fun _ => .id) ⊔ .pi .univ fun ω => ⨅ j, S.ideal (U (ω, j)) 1 ((C, C) + D))
    (nonpos_iff_eq_zero.1 (le_trans (S.G.mono ?_ ?_) near)) (nonpos_iff_eq_zero.1 ((S.G.sup_sup ..).trans ?_))
  · exact fun ξ k i _ => k i.1 trivial
  · intro ξ k
    obtain ⟨_, ⟨η, x, rfl⟩, ζ, y, e⟩ := Submodule.mem_sup.1 k
    refine Submodule.mem_sup.2 ⟨_, ⟨η, x, rfl⟩, fun ω => ξ ω - η, fun ω _ => (Submodule.mem_iInf _).2 fun j => ?_, funext fun _ => add_sub_cancel ..⟩
    exact Set.mem_of_eq_of_mem (sub_eq_of_eq_add' (congrFun e (ω, j)).symm) (y (ω, j) trivial)
  rw [S.G.self, zero_add, S.G.pi]
  refine (Finset.sum_eq_zero fun ω _ => ?_).le
  obtain ⟨_, -, _, _, p⟩ := Square.exists_partition (cover ω) (sep ω)
  have := p.inf_eq_zero pure ((C, C) + D)
  simp only [Square.ideal_rels] at this
  exact this

theorem isSmall (pure : S.IsPure) (z : a ≠ 0) (large : ∀ p, IsLarge (ι p)) (sep : S.HasSeparation 𝔾 a 1 β) (steps : ∀ p i, label (ι p) (step i) ∈ 𝔾)
    (dense : ∀ p g m, ∃ b, label (ι p) b ∈ 𝔾 ∧ ‖Subtype.val (p := (Matrix.det · = 1)) g - b.1‖ ≤ rad (q p) m)
    (apart : ∀ A ⊆ β, ∀ A' ⊆ β, IsCompact A → IsCompact A' → Disjoint A A' → S.Separated 1 A A') (sub : labels ι inj '' level q (frank n) m * E ⊆ β) :
    ∃ C, (cells m ι inj two compact off).IsSmall S C := by
  set 𝓒 := cells m ι inj two compact off
  have box (X) : 𝓒.box X .univ = labels ι inj '' X * E := by rw [Cells.box, Set.inter_univ]; rfl
  replace apart A (x : A ⊆ 𝓒.set ⊥) A' (y : A' ⊆ 𝓒.set ⊥) := apart A ((x.trans (box _).le).trans sub) A' ((y.trans (box _).le).trans sub)
  let E' (p) := labels ι inj '' (level q (frank n) m ∩ {g | g p = 1}) * E
  have update {g p u} (x : g ∈ level q (frank n) m) (y : ‖u.1 - 1‖ ≤ rad (q p) (m + 1)) : Function.update g p u ∈ level q (frank n) m :=
    (Function.forall_update_iff g fun p u => ‖u.1 - 1‖ ≤ rad (q p) (m + 1)).2 ⟨y, fun p _ => x p⟩
  obtain ⟨C, pos, glues⟩ := ((eventually_ge_atTop 0).and <| different (E := E') sep z m.succ_pos large
    (fun p => (((isCell_level m).compact.inter_right (isClosed_eq (continuous_apply p) continuous_const)).image (continuous_labels ι inj)).mul compact)
    (fun p => Set.mul_subset_iff.2 (Set.forall_mem_image.2 fun _ x _ y => mul_mem (labels_mem_away ι inj x.2) (off p y))) (by
      rintro p _ ⟨_, ⟨u, near, rfl⟩, _, ⟨_, ⟨g, ⟨x, e : _ = _⟩, rfl⟩, y, k, rfl⟩, rfl⟩
      refine sub ⟨_, ⟨_, update x near, rfl⟩, y, k, ?_⟩
      rw [labels_eq ι inj _ p, Function.update_idem, ← e]; simp [mul_assoc]) steps).exists
  refine ⟨C, apart, pos, fun {l k} c distinct => ?_⟩
  obtain ⟨M, le : level q (frank n) (m + M) ≤ l.cell⟩ := ((tendsto_atTop_mono (Nat.le_add_left · m) tendsto_id).eventually (eventually_level (l.isCell.isOpen.mem_nhds (one_mem _)))).exists
  obtain ⟨j, d, -, unique⟩ := (isCell_level (m + M)).exists_cosets l.isCell
  let X (i : Fin k × Fin (j + 1)) := 𝓒.shift (c i.1 * d i.2, 1) ⟨_, isCell_level (m + M), le.trans l.le⟩
  have mem {i h} : h ∈ X i ↔ (c i.1 * d i.2 : Special q (frank n))⁻¹ * h ∈ level q (frank n) (m + M) := Iff.of_eq (congrArg (· ∈ level q (frank n) (m + M)) (mul_one _))
  have mem' {i h} : h ∈ X i ↔ (d i.2).1⁻¹ * ((c i.1).1⁻¹ * h) ∈ level q (frank n) (m + M) := by rw [mem, mul_inv_rev, mul_assoc]
  have inside {i h} (x : h ∈ X i) : (c i.1).1⁻¹ * h ∈ l.cell := by simpa using mul_mem (d i.2).2 (le (mem'.1 x))
  have same {i i' h} (x : h ∈ X i) (y : h ∈ X i') : i = i' := by
    have e : i.1 = i'.1 := distinct _ _ (show _ ∈ l.cell by simpa [mul_assoc] using mul_mem (inside x) (inv_mem (inside y)))
    exact Prod.ext e ((unique _ (inside x)).unique (mem'.1 x) (e ▸ mem'.1 y))
  have first {i h} (x : h ∈ X i) : h ∈ level q (frank n) m := by simpa using (level q (frank n) m).mul_mem (c i.1).2 (l.le (inside x))
  have this (i) : ∃ b ∈ X i, ∀ p, label (ι p) (b p) ∈ 𝔾 := by
    choose b x y using fun p => dense p ((c i.1 * d i.2 : Special q (frank n)) p) (m + M + 1)
    exact ⟨b, mem.2 ((inv_mul_mem_level ((level q (frank n) m).mul_mem (c i.1).2 (l.le (d i.2).2))).2 fun p => (norm_sub_rev ..).trans_le (y p)), x⟩
  choose b centre good using this
  have near {i h} : h ∈ X i ↔ ∀ p, ‖(h p).1 - (b i p).1‖ ≤ rad (q p) (m.succ + M) := by
    rw [Nat.succ_add, ← inv_mul_mem_level (first (centre i)), mem, ← QuotientGroup.eq, ← QuotientGroup.eq, QuotientGroup.eq.2 (mem.1 (centre i))]
  have tight (i) : IsCompact (𝓒.box (X i) .univ) := box _ ▸ (𝓒.compact_shift ..).mul compact
  have small (i) : 𝓒.box (X i) .univ ⊆ 𝓒.set ⊥ := 𝓒.box_mono (fun _ => first) le_rfl
  have cover (i) : 𝓒.box {h | (c i).1⁻¹ * h ∈ 𝓒.cell l} .univ ⊆ ⋃ j, 𝓒.box (X (i, j)) .univ := by
    rintro _ ⟨_, ⟨h, x, rfl⟩, y⟩; exact Set.mem_iUnion.2 ((unique _ x).exists.imp fun j x => ⟨_, ⟨h, mem'.2 x, rfl⟩, y⟩)
  refine glues_iUnion (U := fun i => 𝓒.box (X i) .univ) pure (glues _ (fun p i => b i p) M (fun p i => good i p) (fun p i => first (centre i) p) ?_
    fun i _ x => same (centre i) (near.2 x)) cover fun i j => (apart _ (small (i, j)) (⋃ j' ∈ ({j}ᶜ : Set _), 𝓒.box (X (i, j')) .univ) (Set.iUnion₂_subset fun _ _ => small _) (tight _)
      ((Set.toFinite _).isCompact_biUnion fun _ _ => tight _) (Set.disjoint_iUnion₂_right.2 fun j' ne => 𝓒.disjoint_box (.inl (Set.disjoint_left.2 fun _ x y =>
        ne (congrArg Prod.snd (same y x)))))).mono le_rfl fun h x => ?_
  · rintro p i _ ⟨_, ⟨h, x, rfl⟩, y, k, rfl⟩
    exact ⟨_, ⟨h p, near.1 x p, rfl⟩, _, ⟨_, ⟨Function.update h p 1, ⟨update (first x) ((level q (frank n) m).one_mem p), by simp⟩, rfl⟩, y, k.1, rfl⟩,
      (mul_assoc ..).symm.trans (congrArg (· * y) (labels_eq ι inj h p).symm)⟩
  · obtain ⟨j', y⟩ := Set.mem_iUnion.1 (cover i x.1)
    exact Set.mem_biUnion (x := j') (fun (e : j' = j) => x.2 (e ▸ y)) y

end FormsAsCovers.Blur.Different
