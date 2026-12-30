import Gln.GaussianModel.Foundations.LargeExtensions.Defs
import Gln.GaussianModel.Foundations.Limit.TiltedDegreeBounds

noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub
variable {L L' : Lin} [World L] [World L'] {ι κ : Type} [Finite ι] [Finite κ]

instance : CoeFun (Copy L' L) fun _ => ∀ {ι : Type} [Finite ι], L'.Sub ι → L.Sub ι := ⟨fun c => @PHom.toFun _ _ _ c.emb.toPHom⟩

theorem Copy.neutral (c : Copy L' L) {Y : L'.Sub ι} (d : c.dom Y) (h : Neutral Y) : Neutral (c Y) :=
  neutral_iff_le.2 (h.2 ▸ c.ht_le d h.1)

theorem Ext.Keeps.slopes {L L' : Lin} [Sited L] [Degrees L] [Sited L'] [Degrees L'] {φ : Ext L L'} (k : φ.Keeps) : φ.KeepsSlopes :=
    fun _ _ _ _ _ _ _ b' b l h X x l' l'' => le_of_forall_pos_le_add fun ε e => by
  obtain ⟨a, p, h⟩ := Limit.exists_bound b' b l h e
  simpa [excess_eq_zero₂.2 l', excess_eq_zero₂.2 l''] using k p h X x

instance [Integers.Large L] : HasCopies L := by
  refine ⟨Integers.Large.swaps, fun {L'} _ φ k s σ _ X V Y => ?_⟩
  obtain ⟨P, _, i, j, -, -, -, h⟩ := Integers.Large.copy φ k.slopes s X V Y
  choose y x U u v using h
  choose F e using fun (ι : Type) [Finite ι] => (i.isometry (ι := ι)).injective.hasLeftInverse
  simp only [Function.LeftInverse] at e
  refine ⟨⟨.image i.toHom ⊤, Class.closed_top.image i.toEmb, fun g _ ⟨Z, _, e⟩ => ⟨_, trivial, e ▸ i.map_perm g Z⟩,
    ⟨⟨fun Y => j (F _ Y), ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, fun n => ?_, ?_⟩
  · rintro ι _ _ _ ⟨X, -, rfl⟩ ⟨Y, -, rfl⟩; simp only [← Hom.map_inf, e]
  · rintro ι κ _ _ f _ ⟨X, -, rfl⟩; simp only [← Hom.map_map, e]
  · rintro ι κ _ _ f _ ⟨X, -, rfl⟩; simp only [← Hom.map_comap, e]
  · rintro ι _ _ ⟨X, -, rfl⟩; simp [e]
  · rintro ι _ g _ ⟨X, -, rfl⟩; simp only [← Ext.map_perm, e]
  · rintro ι _ _ ⟨X, -, rfl⟩; simp +contextual [e, Ext.bdl_iff, Ext.ht_eq]
  · obtain ⟨Z, a, b⟩ := x n
    exact ⟨by simpa using y n, ⟨Z, trivial, a⟩, by simp only [← a, e, b]⟩
  · rintro ι _ n _ ⟨X, -, rfl⟩; simp only [← u, i.vol_eq]; simp only [← v, e, j.vol_eq]

namespace Ext
variable (φ : Ext L L')

private structure TransferCondition (L L' : Lin) [World L] where
  ι : Type
  [finite : Finite ι]
  X : L.Sub ι
  D : ι → L.Div
  Y : L'.Sub ι

attribute [local instance] TransferCondition.finite

private def meets (r : TransferCondition L L') : Set (Copy L' L) :=
  {c | c.dom r.Y ∧ c (φ r.X) = r.X ∧ ∀ Z, c.dom Z → vol r.D (c Z) = vol (fun i => φ.div (r.D i)) Z}

def copies : Filter (Copy L' L) := countableGenerate (Set.range φ.meets)

instance : CountableInterFilter φ.copies := inferInstanceAs (CountableInterFilter (countableGenerate _))

private theorem meets_mem (r : TransferCondition L L') : ∀ᶠ c in φ.copies, c ∈ φ.meets r := CountableGenerateSets.basic ⟨r, rfl⟩

theorem neBot_copies [HasCopies L] (k : φ.Keeps) (s : (Neutral : Class L').HasSwaps) : φ.copies.NeBot := by
  refine forall_mem_nonempty_iff_neBot.1 fun t ht => ?_
  obtain ⟨S, sub, c, le⟩ := mem_countableGenerate_iff.1 ht
  obtain ⟨f, hf⟩ := (c.insert (φ.meets ⟨Unit, ⊥, 0, ⊥⟩)).exists_eq_range (Set.insert_nonempty ..)
  have ex n : ∃ r, φ.meets r = f n := Set.insert_subset (Set.mem_range_self _) sub (hf ▸ Set.mem_range_self n)
  choose r hr using ex
  obtain ⟨V, hV⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range fun p : Σ n, (r n).ι => (r p.1).D p.2)
  choose e he using fun n i => hV ⟨⟨n, i⟩, rfl⟩
  obtain ⟨c, h, v⟩ := HasCopies.copy φ k s (fun n => (r n).X) V fun n => (r n).Y
  refine ⟨c, le fun u hu => ?_⟩
  obtain ⟨n, rfl⟩ : u ∈ Set.range f := hf ▸ Set.mem_insert_of_mem _ hu
  exact hr n ▸ ⟨(h n).1, (h n).2.2, fun Z hZ => by simpa only [he] using v (e n) hZ⟩

theorem eventually_dom (Y : L'.Sub ι) : ∀ᶠ c in φ.copies, c.dom Y := (φ.meets_mem ⟨ι, ⊥, 0, Y⟩).mono fun _ h => h.1
theorem eventually_fix (X : L.Sub ι) : ∀ᶠ c : Copy L' L in φ.copies, c (φ X) = X := (φ.meets_mem ⟨ι, X, 0, ⊥⟩).mono fun _ h => h.2.1

theorem eventually_vol (D : ι → L.Div) : ∀ᶠ c : Copy L' L in φ.copies, ∀ Z, c.dom Z → vol D (c Z) = vol (fun i => φ.div (D i)) Z :=
  (φ.meets_mem ⟨ι, ⊥, D, ⊥⟩).mono fun _ h => h.2.2

variable {T : Type*} [TopologicalSpace T] [TopologicalSpace.SeparableSpace T]

theorem eventually_forall_dom {Y : T → L'.Sub ι} (h : Continuous Y) : ∀ᶠ c in φ.copies, ∀ t, c.dom (Y t) := by
  obtain ⟨s, c, d⟩ := TopologicalSpace.exists_countable_dense T
  filter_upwards [(eventually_countable_ball c).2 fun t _ => φ.eventually_dom (Y t)] with c hc
  exact d.induction hc ((c.closed ι).preimage h)

theorem eventually_forall_fix {X : T → L.Sub ι} (h : Continuous X) : ∀ᶠ c : Copy L' L in φ.copies, ∀ t, c (φ (X t)) = X t := by
  obtain ⟨s, c, d⟩ := TopologicalSpace.exists_countable_dense T
  have k := φ.continuous.comp h
  filter_upwards [(eventually_countable_ball c).2 fun t _ => φ.eventually_fix (X t), φ.eventually_forall_dom k] with c hc dom
  exact d.induction hc (isClosed_eq (c.emb.continuous dom k) h)

def above (F : Class L) : Class L' where
  Mem Y := ∀ᶠ c : Copy L' L in φ.copies, F (c Y)
  top := by simp
  inf {_ _ X Y} h h' := by
    filter_upwards [h, h', φ.eventually_dom X, φ.eventually_dom Y] with c h h' d d' using c.emb.map_inf d d' ▸ F.inf h h'
  map {_ _ _ _ f X} h := by filter_upwards [h, φ.eventually_dom X] with c h d using c.emb.map_map f d ▸ F.map h
  comap {_ _ _ _ f X} h := by filter_upwards [h, φ.eventually_dom X] with c h d using c.emb.map_comap f d ▸ F.comap h

variable {F : Class L}

theorem above_iff {Y : L'.Sub ι} : φ.above F Y ↔ ∀ᶠ c : Copy L' L in φ.copies, F (c Y) := .rfl

theorem closed_above (h : F.Closed) : (φ.above F).Closed := fun ι _ => IsSeqClosed.isClosed fun X Y m l => by
  filter_upwards [eventually_countable_forall.2 m, eventually_countable_forall.2 fun n => φ.eventually_dom (X n), φ.eventually_dom Y] with c m d d'
  exact h.of_tendsto ((c.emb.tendsto_iff (.of_forall d) d').2 l) (.of_forall m)

theorem above_self {X : L.Sub ι} (h : F X) : φ.above F (φ X) := (φ.eventually_fix X).mono fun _ e => e.symm ▸ h

theorem neutral_le_above (h : Neutral ≤ F) : Neutral ≤ φ.above F := fun _ _ Y n => (φ.eventually_dom Y).mono fun c d => h (c.neutral d n)

theorem exists_near [HasCopies L] (k : φ.Keeps) (s : (Neutral : Class L').HasSwaps) {Y : L'.Sub ι} (h : φ.above F Y) (X : L.Sub ι) :
    ∃ U, F U ∧ rk U = rk Y ∧ exc X U = exc (φ X) Y ∧ dist X U = dist (φ X) Y := by
  have := φ.neBot_copies k s
  obtain ⟨c, m, e, d, d'⟩ := (Filter.Eventually.and h ((φ.eventually_fix X).and ((φ.eventually_dom (φ X)).and (φ.eventually_dom Y)))).exists
  exact ⟨_, m, c.emb.rk_eq d', by rw [← c.emb.exc_apply_apply d d', e], by rw [← c.emb.dist_eq d d', e]⟩

theorem mem_of_above [HasCopies L] (k : φ.Keeps) (s : (Neutral : Class L').HasSwaps) {X : L.Sub ι} (h : φ.above F (φ X)) : F X := by
  obtain ⟨U, m, -, -, e⟩ := φ.exists_near k s h X
  rwa [show X = U by simpa using e]

theorem exists_ht_le [HasCopies L] (k : φ.Keeps) (s : (Neutral : Class L').HasSwaps) {Y : L'.Sub ι} (h : Bdl Y) (X : L.Sub ι) :
    ∃ U, Bdl U ∧ ht U ≤ ht Y ∧ dist X U = dist (φ X) Y := by
  have := φ.neBot_copies k s
  obtain ⟨c, e, d, d'⟩ := ((φ.eventually_fix X).and ((φ.eventually_dom (φ X)).and (φ.eventually_dom Y))).exists
  exact ⟨_, (c.ht_le d' h).1, (c.ht_le d' h).2, by rw [← c.emb.dist_eq d d', e]⟩

end Ext
end GaussianFoundations
