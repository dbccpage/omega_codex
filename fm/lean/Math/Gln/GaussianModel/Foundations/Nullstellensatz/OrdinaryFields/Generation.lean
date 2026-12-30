import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.OrdinaryFields
import Gln.GaussianModel.Foundations.Nullstellensatz.OrdinaryFields.Packings
import Gln.GaussianModel.Foundations.Nullstellensatz.OrdinaryFields.Numbers
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Ordinary
open Galois Lin.Sub Filter Topology Function
open Laurent (Op)
open Lines.Example (lin mod Local slice exists_local)

variable {F : Type} [Field F] {B ι : Type} [Finite B] [Nontrivial B] [Finite ι] {K L : Lin} [Tensor K] [Tensor L] {s : Site} {S : Finset Site}

omit [Finite B] [Nontrivial B] in
theorem within_update (s : Site) : Lines.Example.Within {s} fun (b : B) η => update η s b := fun _ _ _ => by simp [Finset.piecewise_singleton]

def basis (s : Site) : (lin F B).Sub (B ⊕ Unit) := (within_update s).graph F

omit [Nontrivial B] in
theorem isPacking_basis (s) : IsPacking (basis (F := F) (B := B) s) :=
  (within_update s).isPacking (· s) (by simp) (fun η => ⟨η s, η, by simp⟩) fun b => ⟨(update · s b), by simp⟩

theorem on_basis (s) : On {s} (basis (F := F) (B := B) s) := by simpa using! (within_update (B := B) s).on (K := F)

theorem local_entries {X : (lin F B).Sub ι} (h : Local S (mod X)) (s) : Local (S.erase s) (mod (entries (basis s) X)) := fun x => by
  have p := isPacking_basis (F := F) (B := B) s
  have m (x) : x ∈ mod (entries (basis s) X) ↔ ∀ c, (fun i η => x (i, η s) (update η s c)) ∈ mod X :=
    ((p.along _).mem_pack_iff (x := fun q η => x q.1 (update η s q.2)) (mem_packAlong.2 fun _ _ _ => rfl)).trans <|
      mem_left.trans <| forall_congr' fun c => (p.along _).mem_unpack_iff (mem_packAlong.2 fun _ _ _ => by simp)
  have e (c d ω) : slice (insert s S) ω (fun i η => x (i, η s) (update η s c)) = fun i η => slice (S.erase s) (update ω s c) x (i, η s) (update η s d) := by
    ext i η; simp only [Lines.Example.slice_apply, Finset.piecewise_insert_self]; congr 1; ext t; grind [Finset.piecewise]
  simp only [m]; replace h := h.mono (S.subset_insert s)
  exact ⟨fun k ω c => by simpa only [e _ c, update_eq_self] using (h _).1 (k (ω s)) ω, fun k c => (h _).2 fun ω => e c c ω ▸ k _ c⟩

theorem local_of_on {X : (lin F B).Sub ι} (o : On ∅ X) : Local ∅ (mod X) := by
  obtain ⟨S, h⟩ := exists_local X
  induction S using Finset.induction with
  | empty => exact h
  | insert s S n ih =>
    replace h := local_entries h s
    rw [S.erase_insert n, entries_of_indep (isPacking_basis s) (On.indep o (on_univ _) (by simp))] at h
    have m (x : ι → (lin F B).M) : (fun p => x p.1) ∈ mod (X.left B) ↔ x ∈ mod X := mem_left.trans (forall_const (b := x ∈ mod X) B)
    exact ih fun x => (m x).symm.trans ((h _).trans (forall_congr' fun ω => m (slice S ω x)))

def scalarMod (a : F) : Submodule F (Lines.Example.Vec F B (Unit ⊕ Unit)) := (a • LinearMap.proj (.inl ())).eqLocus (LinearMap.proj (.inr ()))

omit [Finite B] in
theorem local_scalar (a : F) : Local ∅ (scalarMod (B := B) a) := fun x => by simp [scalarMod, funext_iff]

def scalarOp (a : F) : Op (lin F B) :=
  ⟨DistribSMul.toAddMonoidHom _ a, (local_scalar a).sub, fun v w => (Laurent.unit_fun_eq (v := fun i => a • v i)).symm⟩

variable (F B) in
def scalar : F →+* numbers (lin F B) :=
  .codRestrict (.mk' ⟨⟨scalarOp, Op.ext (one_smul F)⟩, fun a b => Op.ext (mul_smul a b)⟩ fun a b => Op.ext (add_smul a b)) _ fun a => mem_numbers.2 <| by
    convert Local.on (X := (local_scalar (B := B) a).sub) (local_scalar a)
    · simp
    · exact Lin.Sub.ext fun v => Sum.elim_comp_inl_inr v ▸ Op.rel_graph

theorem scalar_surjective : Surjective (scalar F B) := fun a => by
  obtain ⟨ω⟩ : Nonempty (Site → B) := inferInstance
  have l := local_of_on (mem_numbers.1 a.2)
  have m (v) : v ∈ mod a.1.graph ↔ a.1 (v (.inl ())) = v (.inr ()) := Sum.elim_comp_inl_inr v ▸ Op.rel_graph
  have one := (l _).1 ((m (Sum.elim 1 fun _ => a.1 1)).2 rfl) ω
  refine ⟨a.1 1 ω, Subtype.ext (Op.ext fun v => ((m (Sum.elim (fun _ => v) fun _ => a.1 1 ω • v)).1 ((l _).2 fun η => ?_)).symm)⟩
  convert (mod _).smul_mem (v η) one using 1
  ext (_ | _) _ <;> simp [mul_comm]

theorem exists_number (j : SitedFieldEmbedding K L) {a : numbers L} (h : ∃ Y, j Y = a.1.graph) : ∃ b, mapNumbers j b = a := by
  obtain ⟨Y, y⟩ := h
  obtain ⟨b, rfl⟩ := (Op.exists_graph (Γ := Y)).2 ⟨j.eq_iff.1 (by simp [y]), j.eq_iff.1 (by simp [y])⟩
  exact ⟨⟨b, mem_numbers.2 (j.on_iff.1 (y ▸ mem_numbers.1 a.2))⟩, Subtype.ext (Op.graph_inj.1 (by simp [y]))⟩

variable {e : SitedFieldEmbedding (lin F B) K}

theorem IsDense.numbers (d : IsDense e) : Surjective ((mapNumbers e).comp (scalar F B)) := .comp (g := mapNumbers e) (fun a => by
  have o := mem_numbers.1 a.2
  obtain ⟨Y, y⟩ : ∃ Y, e Y = a.1.graph := by
    by_contra! n
    obtain ⟨Y, l⟩ := (d _).exists_dist_lt a.1.graph one_pos
    obtain ⟨S, h⟩ := exists_local Y
    replace h := h.on
    refine l.not_ge ?_; clear l
    induction S using Finset.induction generalizing Y with
    | empty => exact le_of_not_gt fun l => n Y (eq_of_dist_lt_one o (by simpa using h) l).symm
    | insert s S _ ih =>
      have p := (isPacking_basis s).hom e.toHom
      refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (Nat.card_pos (α := B)))
      rw [← dist_entries p, entries_of_indep p (On.indep o (on_univ _) (by simp))]
      obtain ⟨T, t⟩ := exists_local Y
      refine le_dist_left (P := (On S).image e.toHom) (fun _ ⟨Z, z, q⟩ => q ▸ ih Z z) ⟨_, On.mono (On.inter (local_entries t s).on
        (entries_mem (On.mono (on_basis s) (by simp)) h)) (by grind), map_entries e⟩
  exact exists_number e ⟨Y, y⟩) scalar_surjective

variable [Complete K] [Complete L]

theorem IsDense.rich (d : IsDense e) : Rich K := by
  refine ⟨hasPackings_of_packing ((isPacking_basis (Classical.arbitrary _)).hom e.toHom) trivial, fun g R _ f ι _ X _ ε pos => ?_⟩
  obtain ⟨Y, l⟩ := (d ι).exists_dist_lt X (half_pos pos)
  obtain ⟨Θ, p, o, t⟩ := Lines.Example.exists_swap g Y (on_univ Y)
  replace p := p.hom e.toHom; replace t : turn (e Θ) (e Y) = perm g (e Y) := by simpa using congrArg (e ·) t
  refine ⟨e Θ, trivial, e.on (On.mono o fun s m r => m.2 (f s r)), p, (dist_triangle_right _ _ (turn (e Θ) (e Y))).trans_lt ?_⟩
  rw [dist_turn p, t, Emb.dist_eq]; linarith

structure Plain (e : SitedFieldEmbedding (lin F B) K) : Prop where
  off {ι : Type} [Finite ι] (s : Site) (X : K.Sub ι) : On {s}ᶜ (entries (e (basis s)) X)
  near {ι : Type} [Finite ι] (X : K.Sub ι) : X ∈ closure (Set.range fun S : Finset Site => nearestOn S X)

theorem IsDense.plain (d : IsDense e) (j : SitedFieldEmbedding K L) (g : j.range.IsGalois) : Plain (j.comp e) := by
  have key {P : Class L} {R : Set Site} (n : R.Countable) (c : P.Closed) (h : ∀ (ι : Type) [Finite ι] (X : (lin F B).Sub ι), P (j (e X))) (o : On Rᶜ ≤ P)
      {ι : Type} [Finite ι] (X : L.Sub ι) : P X :=
    mem_of_galois g (d.rich.image j) n c (fun _ _ _ ⟨Y, _, q⟩ => q ▸ d.mem (c.preimage j.toEmb) (h _) Y) o X
  refine ⟨fun s X => ?_, fun {ι} _ X => Metric.mem_closure_range_iff.2 fun ε pos => ?_⟩
  · have p := (isPacking_basis s).hom (j.comp e).toHom
    refine key (Set.countable_singleton s) (closed_entriesIn p (On.closed {s}ᶜ)) (fun _ _ Y => ?_) (fun _ _ Y o => ?_) X
    · obtain ⟨S, h⟩ := exists_local Y
      simpa [entriesIn, -SitedFieldEmbedding.on_iff] using (j.comp e).on (On.mono (T := {s}ᶜ) (local_entries h s).on (by simp))
    · change On _ (entries _ Y); rw [entries_of_indep p (On.indep_compl ((j.comp e).on (on_basis s)) o).symm]; exact (On _).left o
  obtain ⟨R, r, o⟩ := exists_on X
  let P : Class L := ⟨fun X => ∃ S : Finset Site, On (S ∪ Rᶜ) X, ⟨∅, by simp⟩,
    fun ⟨S, h⟩ ⟨T, k⟩ => ⟨S ∪ T, (On _).inf (On.mono h (by grind)) (On.mono k (by grind))⟩, fun ⟨S, h⟩ => ⟨S, (On _).map h⟩, fun ⟨S, h⟩ => ⟨S, (On _).comap h⟩⟩
  obtain ⟨Y, ⟨S, y⟩, l⟩ := Metric.mem_closure_iff.1 (key r P.closed_closure (fun _ _ Y => subset_closure ((exists_local Y).imp fun _ h => On.inl (j.on (e.on h.on))))
    (fun _ _ Y o => subset_closure ⟨∅, On.inr o⟩) X) ε pos
  exact ⟨S, (dist_nearestOn o y (by grind)).trans_lt l⟩

omit [Complete K] in
theorem Plain.mem (h : Plain e) {M N : Class K} (m : ∀ s, M (e (basis s))) (n : ∀ s, N (e (basis s))) (l : ∀ a : numbers K, M a.1.graph → N a.1.graph)
    {X : K.Sub ι} (o : On S X) (x : M X) : N X := by
  induction S using Finset.induction generalizing ι with
  | empty => exact mem_of_numbers (fun a o => l ⟨a, mem_numbers.2 o⟩) (by simpa using o) x
  | insert s S _ ih =>
    exact mem_of_entries ((isPacking_basis s).hom e.toHom) (n s)
      (ih (On.mono (On.inter (h.off s X) (entries_mem (On.mono (e.on (on_basis s)) (by simp)) o)) (by grind)) (entries_mem (m s) x))

theorem IsDense.plain_self (d : IsDense e) : Plain e := d.plain (.id K) (by convert isGalois_top (Ω := K); ext; simp)

theorem IsDense.exists_eq (d : IsDense e) {X : K.Sub ι} (o : On S X) : ∃ Y, e Y = X :=
  (d.plain_self.mem (M := ⊤) (N := .image e.toHom ⊤) (fun _ => trivial) (fun _ => ⟨_, trivial, rfl⟩)
    (d.numbers.forall.2 fun a _ => ⟨_, trivial, (graph_mapNumbers e (scalar F B a)).symm⟩) o trivial).imp fun _ => And.right

theorem Plain.le (h : Plain e) {M N : SubField K} (m : ∀ s, M (e (basis s))) (n : ∀ s, N (e (basis s))) (l : ∀ a : numbers K, M a.1.graph → N a.1.graph) :
    M ≤ N := by
  intro ι _ X x
  obtain ⟨X, rfl⟩ := M.exists_incl x
  exact closure_minimal (Set.range_subset_iff.2 fun S => h.mem (S := S) m n l (nearestOn_on ..) (by simp [nearestOn_map])) (N.closed ι) (h.near _)

omit [Complete K] in
open Polynomial in
theorem mem_range_of_action [IsSepClosed F] {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] (ρ : Action G K) (φ : F →+* numbers K)
    (h : ∀ a : numbers K, ρ.fixed a.1.graph → a ∈ φ.range) (a) : a ∈ φ.range := by
  classical
  let _ := (isField_numbers (L := K)).toField
  have fin := ((IsLocallyConstant.iff_eventually_eq fun g => mapNumbers (ρ g) a).2 fun g =>
    (Metric.tendsto_nhds.1 ((ρ.continuous a.1.graph).tendsto g) 1 one_pos).mono fun k l =>
      Subtype.ext (Op.graph_inj.1 (eq_of_dist_lt_one (mem_numbers.1 (Subtype.prop _)) (mem_numbers.1 (Subtype.prop _)) (by simpa)))).range_finite
  let p := ∏ x ∈ fin.toFinset, (X - C x)
  have inv (g) : p.map (mapNumbers (ρ g)) = p := by
    have i := (mapNumbers (ρ g)).injective
    have : fin.toFinset.map ⟨_, i⟩ = fin.toFinset := Finset.map_eq_of_subset <| Finset.forall_mem_map.2 fun x m => by
      obtain ⟨k, rfl⟩ := fin.mem_toFinset.1 m
      exact fin.mem_toFinset.2 ⟨k * g, Subtype.ext (Op.graph_inj.1 (by simp [ρ.mul_apply]))⟩
    conv_rhs => unfold p; rw [← this]
    simp [p, Polynomial.map_prod]
  obtain ⟨q, e⟩ := (mem_lifts p).1 ((lifts_iff_coeff_lifts (f := φ) p).2 fun n => h _ (ρ.fixed_apply.2 fun g => by rw [← graph_mapNumbers, ← coeff_map, inv]))
  have s : q.Separable := (separable_map φ).1 (e ▸ separable_prod_X_sub_C_iff'.2 fun _ _ _ _ => id)
  exact (IsSepClosed.splits_of_separable q s).mem_range_of_isRoot s.ne_zero (by rw [e, isRoot_prod]; exact ⟨a, fin.mem_toFinset.2 ⟨1, Subtype.ext (Op.graph_inj.1 (by simp))⟩, by simp⟩)

theorem IsDense.separablyClosed [IsSepClosed F] (d : IsDense e) : SeparablyClosed K := fun E g ι _ X => by
  refine SitedFieldEmbedding.range_apply _ |>.1 ((d.plain E.j g).le (M := ⊤) (fun _ => trivial) (fun _ => E.j.range_self _) (fun a _ => ?_) trivial)
  obtain ⟨G, _, _, _, _, _, ρ, -, f⟩ := g
  obtain ⟨b, rfl⟩ := mem_range_of_action ρ ((mapNumbers E.j).comp ((mapNumbers e).comp (scalar F B))) (fun a m => by
    obtain ⟨b, rfl⟩ := exists_number E.j ((SitedFieldEmbedding.range_apply _).1 (f ▸ m)); exact (d.numbers b).imp fun _ q => congrArg (mapNumbers E.j) q) a
  simp

end GaussianFoundations.Nullstellensatz.Ordinary
