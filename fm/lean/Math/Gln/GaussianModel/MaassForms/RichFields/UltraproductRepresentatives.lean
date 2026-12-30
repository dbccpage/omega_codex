import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.MaassForms.RichFields.SubspaceComparison
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology
variable {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] {L : Lin} {S : Set Site}

theorem _root_.GaussianFoundations.Galois.SubField.exists_on_dist_le_distOver [Sited L] [Complete L] (F : SubField L) (c : S.Countable) {X : L.Sub ι} (x : F X) :
    ∃ Z, F Z ∧ On S Z ∧ dist Z X ≤ distOver S X X := by
  have h : Supermodular (fun Y : L.Sub ι => F Y) fun Y => -distOver S Y X := by
    refine ⟨⟨X, x⟩, F.toClass.sup, F.inf, fun {A B} _ _ => ?_, fun t => (F.closed ι).inter
      (isClosed_le continuous_const (continuous_distOver c continuous_id continuous_const).neg), 0, by simp⟩
    have e Y := eventually_distOver c Y X
    obtain ⟨g, -, a, b, s, i⟩ := exists_freshPerm c ((e A).and ((e B).and ((e (A ⊔ B)).and (e (A ⊓ B)))))
    rw [a, b, s, i]; generalize perm g X = Y
    simp only [dist_eq_two_mul_excess, exc]
    have := rk_sup_add_inf (A ⊔ Y) (B ⊔ Y); rw [← sup_sup_distrib_right] at this
    linarith [rk_sup_add_inf A B, rk_mono (le_inf (sup_le_sup_right (inf_le_left (a := A) (b := B)) Y) (sup_le_sup_right inf_le_right Y))]
  have o := h.on_leastMax c fun g f Y y => ⟨F.perm_mem g y, by rw [distOver_perm_left c f]⟩
  exact ⟨_, h.least.mem, o, distOver_of_on_left c o X ▸ neg_le_neg_iff.1 (h.least.le x)⟩

theorem HasLim.splice {C : Type*} [Countable C] (X : C → ∀ i, (K i).Sub ι) [∀ c, HasLim (X c)] (q : I → C) : HasLim fun i => X (q i) i := by
  choose S c o using fun n => HasLim.exists_on (X n)
  exact .of_on (Set.countable_iUnion c) fun i => On.mono (o _ i) (Set.subset_iUnion S _)

section
variable (𝒰) (c : S.Countable) (X Y : ∀ i, (K i).Sub ι) [HasLim X] [HasLim Y]
include c

theorem tendsto_excessOver_ulim : Tendsto (fun i => excessOver₂ S (X i) (Y i)) 𝒰 (𝓝 (excessOver₂ S (ulim 𝒰 X) (ulim 𝒰 Y))) := by
  obtain ⟨A, a, x⟩ := HasLim.exists_on X; obtain ⟨B, b, y⟩ := HasLim.exists_on Y
  obtain ⟨g, f, d⟩ := exists_copy (T := B \ S) c (b.mono Set.sdiff_subset) a disjoint_sdiff_self_right
  have l : A ∩ g '' B ⊆ S := by
    rintro _ ⟨m, s, n, rfl⟩
    by_cases q : s ∈ S
    exacts [(f s q).symm ▸ q, (Set.disjoint_left.1 d m ⟨s, ⟨n, q⟩, rfl⟩).elim]
  rw [excOver_eq c f (On.indepOver (on_ultralimit (.of_forall x)) (On.image (on_ultralimit (.of_forall y)) g) l), ← ultralimit_perm]
  exact (tendsto_exc_ultralimit 𝒰 X _).congr fun i => (excOver_eq c f (On.indepOver (x i) (On.image (y i) g) l)).symm

theorem tendsto_distOver_ultralimit : Tendsto (fun i => distOver S (X i) (Y i)) 𝒰 (𝓝 (distOver S (ulim 𝒰 X) (ulim 𝒰 Y))) :=
  (tendsto_excessOver_ulim 𝒰 c X Y).add (tendsto_excessOver_ulim 𝒰 c Y X)

variable {𝒰 X} in
theorem on_ultralimit_iff : On S (ulim 𝒰 X) ↔ Tendsto (fun i => distOver S (X i) (X i)) 𝒰 (𝓝 0) :=
  ⟨fun o => (distOver_eq_zero c).2 ⟨rfl, o⟩ ▸ tendsto_distOver_ultralimit 𝒰 c X X,
    fun h => ((distOver_eq_zero c).1 (tendsto_nhds_unique (tendsto_distOver_ultralimit 𝒰 c X X) h)).2⟩

end

variable {F : ∀ i, SubField (K i)} {P : ∀ i, Class (K i)} {Y : (FieldUltraproduct 𝒰 K).Sub ι}

variable (𝒰 P) in
def _root_.GaussianFoundations.Class.uprod : Class (FieldUltraproduct 𝒰 K) where
  Mem Y := ∃ X, HasLim X ∧ (∀ i, P i (X i)) ∧ ulim 𝒰 X = Y
  top := ⟨fun _ => ⊤, inferInstance, by simp⟩
  inf := by rintro _ _ _ _ ⟨X, _, x, rfl⟩ ⟨Y, _, y, rfl⟩; exact ⟨_, inferInstance, fun i => (P i).inf (x i) (y i), ultralimit_inf X Y⟩
  map := by rintro _ _ _ _ f _ ⟨X, _, x, rfl⟩; exact ⟨_, inferInstance, fun i => (P i).map (x i), ultralimit_map₂ X f⟩
  comap := by rintro _ _ _ _ f _ ⟨X, _, x, rfl⟩; exact ⟨_, inferInstance, fun i => (P i).comap (x i), ultralimit_comap X f⟩

theorem _root_.GaussianFoundations.Class.uprod_apply : Class.uprod 𝒰 P Y ↔ ∃ X, HasLim X ∧ (∀ i, P i (X i)) ∧ ulim 𝒰 X = Y := .rfl

@[simp] theorem _root_.GaussianFoundations.Class.uprod_top (Y : (FieldUltraproduct 𝒰 K).Sub ι) : Class.uprod 𝒰 (fun _ => ⊤) Y :=
  let ⟨X, s, e⟩ := exists_ultralimit_eq Y; ⟨X, s, fun _ => trivial, e⟩

theorem _root_.GaussianFoundations.Class.uprod_toClass : Class.uprod 𝒰 (fun i => (F i).toClass) = (SubField.uprod 𝒰 F).toClass := rfl

section
variable [∀ i, Complete (K i)]

theorem exists_ultralimit_mem_on (y : SubField.uprod 𝒰 F Y) (o : On S Y) :
    ∃ X, HasLim X ∧ (∀ i, F i (X i)) ∧ (∀ i, On S (X i)) ∧ ulim 𝒰 X = Y := by
  obtain ⟨X, _, x, rfl⟩ := y
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  choose Z z t d using fun i => (F i).exists_on_dist_le_distOver c (x i)
  have := HasLim.of_on c t
  exact ⟨Z, this, z, fun i => On.mono (t i) l, ultralimit_eq_iff.2 (squeeze_zero (fun _ => dist_nonneg) d ((on_ultralimit_iff c).1 o))⟩

theorem exists_ultralimit_on (o : On S Y) : ∃ X, HasLim X ∧ (∀ i, On S (X i)) ∧ ulim 𝒰 X = Y :=
  let ⟨X, s, _, h⟩ := exists_ultralimit_mem_on (F := fun _ => ⊤) (by simp) o; ⟨X, s, h⟩

theorem _root_.GaussianFoundations.Class.uprod_on : Class.uprod 𝒰 (fun _ => On S) Y ↔ On S Y :=
  ⟨fun ⟨_, _, o, e⟩ => e ▸ on_ultralimit (.of_forall o), exists_ultralimit_on⟩

theorem _root_.GaussianFoundations.Class.uprod_inf_on : Class.uprod 𝒰 (fun i => (F i).toClass ⊓ On S) Y ↔ SubField.uprod 𝒰 F Y ∧ On S Y :=
  ⟨fun ⟨X, s, o, e⟩ => ⟨⟨X, s, fun i => (o i).1, e⟩, e ▸ on_ultralimit (.of_forall fun i => (o i).2)⟩,
    fun h => let ⟨X, s, x, o, e⟩ := exists_ultralimit_mem_on h.1 h.2; ⟨X, s, fun i => ⟨x i, o i⟩, e⟩⟩

end

section
variable {A B : ∀ i, (K i).Sub ι} [HasLim A] [HasLim B]

theorem exists_ultralimit_mem_between (y : Class.uprod 𝒰 P Y) (a : ∀ i, P i (A i)) (b : ∀ i, P i (B i)) (l : ∀ i, A i ≤ B i)
    (lo : ulim 𝒰 A ≤ Y) (hi : Y ≤ ulim 𝒰 B) : ∃ X, HasLim X ∧ (∀ i, P i (X i)) ∧ (∀ i, A i ≤ X i) ∧ (∀ i, X i ≤ B i) ∧ ulim 𝒰 X = Y := by
  obtain ⟨X, _, x, rfl⟩ := y
  exact ⟨fun i => A i ⊔ X i ⊓ B i, inferInstance, fun i => by in_class, fun _ => le_sup_left, fun i => sup_le (l i) inf_le_right, by simp [lo, hi]⟩

theorem exists_ultralimit_between (l : ∀ i, A i ≤ B i) (lo : ulim 𝒰 A ≤ Y) (hi : Y ≤ ulim 𝒰 B) :
    ∃ X, HasLim X ∧ (∀ i, A i ≤ X i) ∧ (∀ i, X i ≤ B i) ∧ ulim 𝒰 X = Y :=
  let ⟨X, s, _, h⟩ := exists_ultralimit_mem_between (Class.uprod_top Y) (fun _ => trivial) (fun _ => trivial) l lo hi; ⟨X, s, h⟩

theorem exists_ultralimit_le (h : Y ≤ ulim 𝒰 B) : ∃ X, HasLim X ∧ (∀ i, X i ≤ B i) ∧ ulim 𝒰 X = Y :=
  let ⟨X, s, _, h⟩ := exists_ultralimit_between (A := fun _ => ⊥) (by simp) (by simp) h; ⟨X, s, h⟩

theorem exists_ultralimit_ge (h : ulim 𝒰 A ≤ Y) : ∃ X, HasLim X ∧ (∀ i, A i ≤ X i) ∧ ulim 𝒰 X = Y :=
  let ⟨X, s, l, _, h⟩ := exists_ultralimit_between (B := fun _ => ⊤) (by simp) h (by simp); ⟨X, s, l, h⟩

end

theorem exists_ultralimit_monotone_on [Unbounded (𝒰 : Filter I)] {T : Type*} [Preorder T] {D : Set T} (c : D.Countable)
    {Y : T → (FieldUltraproduct 𝒰 K).Sub ι} (m : MonotoneOn Y D) (y : ∀ t ∈ D, Class.uprod 𝒰 P (Y t)) : ∃ X : T → ∀ i, (K i).Sub ι,
      (∀ t, HasLim (X t)) ∧ (∀ t i, P i (X t i)) ∧ (∀ i, Monotone (X · i)) ∧ ∀ t ∈ D, ulim 𝒰 (X t) = Y t := by
  classical
  have := c.to_subtype
  choose R _ p e using fun t : D => y t t.2
  let X (s : Finset D) (t : T) i := (s.filter (·.1 ≤ t)).sup (R · i)
  have hX s t : HasLim (X s t) := HasLim.finsetSup (X := fun i d => R d i) _
  have h (s : Finset D) t (n : t ∈ s) : ulim 𝒰 (X s t) = ulim 𝒰 (R t) := by
    refine (ultralimit_finsetSup _ fun i d => R d i).trans ?_
    simp only [e]
    exact le_antisymm (Finset.sup_le fun d l => m d.2 t.2 (Finset.mem_filter.1 l).2) (Finset.le_sup (f := fun d : D => Y d) (by simpa))
  obtain ⟨q, hq⟩ := exists_diagonal (l := (𝒰 : Filter I)) (A := fun _ => Finset D)
    (p := fun (c : D × ℕ) i s => dist (X s c.1 i) (R c.1 i) ≤ 1 / (c.2 + 1)) fun s =>
      (s.eventually_all.2 fun c n => (ultralimit_eq_iff.1 (h _ _ (s.mem_image_of_mem Prod.fst n))).eventually_le_const
        (Nat.one_div_pos_of_nat (n := c.2))).mono fun _ h => ⟨_, h⟩
  have s t := HasLim.splice (X · t) q
  refine ⟨fun t i => X (q i) t i, s, fun t i => (P i).finsetSup fun _ _ => p _ i,
    fun i a b l => Finset.sup_mono (Finset.monotone_filter_right _ fun _ _ h => h.trans l), fun t n => eq_of_forall_dist_le fun ε pos => ?_⟩
  obtain ⟨k, l⟩ := exists_nat_one_div_lt pos
  have := s t
  exact e ⟨t, n⟩ ▸ (dist_ultralimit_le (hq (⟨t, n⟩, k))).trans l.le

theorem exists_ultralimit_monotone [Unbounded (𝒰 : Filter I)] {T : Type*} [Preorder T] [Countable T] {Y : T → (FieldUltraproduct 𝒰 K).Sub ι} (m : Monotone Y)
    (y : ∀ t, Class.uprod 𝒰 P (Y t)) :
    ∃ X : T → ∀ i, (K i).Sub ι, (∀ t, HasLim (X t)) ∧ (∀ t i, P i (X t i)) ∧ (∀ i, Monotone (X · i)) ∧ ∀ t, ulim 𝒰 (X t) = Y t := by
  simpa using exists_ultralimit_monotone_on Set.countable_univ (m.monotoneOn _) fun t _ => y t

theorem _root_.GaussianFoundations.Galois.SubField.uprod_udiag_of_iSup [Tensor L] {C : Sort*} {G : C → SubField L} {F : I → SubField L}
    (h : ∀ c, ∀ᶠ i in 𝒰, G c ≤ F i) {X : L.Sub ι} (x : (⨆ c, G c) X) : SubField.uprod 𝒰 F (udiag 𝒰 L X) :=
  iSup_le (f := G) (a := (SubField.uprod 𝒰 F).preimage (udiag 𝒰 L))
    (fun c => by intro ι _ X x; exact SubField.uprod_ultralimit (X := fun _ => X) ((h c).mono fun _ l => l x)) x

theorem _root_.GaussianFoundations.Galois.SubField.uprod_sup_le (F F' : ∀ i, SubField (K i)) :
    SubField.uprod 𝒰 F ⊔ .uprod 𝒰 F' ≤ .uprod 𝒰 fun i => F i ⊔ F' i :=
  sup_le (SubField.uprod_mono (.of_forall fun _ => le_sup_left)) (SubField.uprod_mono (.of_forall fun _ => le_sup_right))

end Maass
