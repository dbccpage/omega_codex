import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.SmallHeights.Main
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.JointHeights.PolynomialGrowth

noncomputable section
namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology Asymptotics Lin.Sub

variable {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {Ω : Lin} [Tensor Ω] {k : SubField Ω} {H : Count.Sizes k} {w : I → ℝ}
  {X Y : I → Ω.Sub ι} {d : ℕ} {𝒯 : Sys Ω → Prop} {φ : Scaling k}

variable (𝒰 H w) in
def JointlyBounded (X : I → Ω.Sub ι) : Prop := ∀ h ∈ H, (∀ i, Bdl (h.emb.total (X i))) ∧ (fun i => ht (h.emb.total (X i))) =O[𝒰] w

theorem JointlyBounded.const (c : ∀ i, k (X i)) : JointlyBounded 𝒰 H w X := fun h _ =>
  ⟨fun i => (h.neutral (c i)).1, (isBigO_zero ..).congr_left fun i => (h.neutral (c i)).2.symm⟩

theorem JointlyBounded.of_le {Z : I → Ω.Sub κ} (x : JointlyBounded 𝒰 H w X) (y : JointlyBounded 𝒰 H w Y)
    (l : ∀ (L : Lin) [World L] (j : SitedFieldEmbedding Ω L) i, Bdl (j (X i)) → Bdl (j (Y i)) → Bdl (j (Z i)) ∧ ht (j (Z i)) ≤ ht (j (X i)) + ht (j (Y i))) :
    JointlyBounded 𝒰 H w Z := fun h m =>
  have l i := l _ h.emb.total i ((x h m).1 i) ((y h m).1 i)
  ⟨fun i => (l i).1, (IsBigO.of_norm_le fun i => (Real.norm_of_nonneg (ht_nonneg (l i).1)).trans_le (l i).2).trans ((x h m).2.add (y h m).2)⟩

variable (𝒰 H w) in
def Sum.sequences : Class (FieldUltrapower 𝒰 Ω) where
  Mem A := ∃ X, HasLim X ∧ JointlyBounded 𝒰 H w X ∧ ulim 𝒰 X = A
  top := ⟨fun _ => ⊤, inferInstance, .const fun _ => k.top, by simp⟩
  inf := by
    rintro _ _ _ _ ⟨X, _, x, rfl⟩ ⟨Y, _, y, rfl⟩
    exact ⟨fun i => X i ⊓ Y i, inferInstance, x.of_le y fun _ _ _ _ a b => by simpa using And.intro (Bdl.inf a b) (ht_inf_le a b), by simp⟩
  map := by
    rintro _ _ _ _ f _ ⟨X, _, x, rfl⟩
    exact ⟨fun i => (X i).map f, inferInstance, x.of_le x fun _ _ _ _ a _ => by
      simpa using And.intro (Bdl.map (f := f) a) (le_add_of_le_of_nonneg (ht_map_le f a) (ht_nonneg a)), by simp⟩
  comap := by
    rintro _ _ _ _ f _ ⟨X, _, x, rfl⟩
    exact ⟨fun i => (X i).comap f, inferInstance, x.of_le x fun _ _ _ _ a _ => by
      simpa using And.intro (Bdl.comap (f := f) a) (le_add_of_le_of_nonneg (ht_comap_le f a) (ht_nonneg a)), by simp⟩

variable (𝒰 H w) in
def jointHeights : SubField (FieldUltrapower 𝒰 Ω) :=
  ⟨(Sum.sequences 𝒰 H w).closure, Class.closed_closure _, fun g _ m => map_mem_closure (perm g).continuous m (by
    rintro _ ⟨X, _, x, rfl⟩
    exact ⟨fun i => perm g (X i), inferInstance, x.of_le x fun _ _ j _ a _ => by simp [j.map_perm, a, ht_perm g a, ht_nonneg a], by simp⟩)⟩

theorem jointHeights_iff {A : (FieldUltrapower 𝒰 Ω).Sub ι} :
    jointHeights 𝒰 H w A ↔ A ∈ closure {A | ∃ X, HasLim X ∧ JointlyBounded 𝒰 H w X ∧ ulim 𝒰 X = A} := Iff.rfl

theorem JointlyBounded.mem [HasLim X] (x : JointlyBounded 𝒰 H w X) : jointHeights 𝒰 H w (ulim 𝒰 X) := subset_closure ⟨X, ‹_›, x, rfl⟩

variable (𝒰 H w) in
def separateHeights : SubField (FieldUltrapower 𝒰 Ω) := ⨅ h : H, (boundedHeights 𝒰 (fun _ => h.1.L) w).preimage (.uprod 𝒰 fun _ => h.1.emb.total)

theorem const_le_jointHeights : .uprod 𝒰 (fun _ => k) ≤ jointHeights 𝒰 H w := by
  rintro _ _ _ ⟨X, _, c, rfl⟩; exact (JointlyBounded.const c).mem

theorem jointHeights_rich_of_hasPackings (p : k.HasPackings) (s : k.Swaps ⊤) : (jointHeights 𝒰 H w).Rich :=
  Heights.rich_of_uprod_le (fun _ => p) (fun _ => s) const_le_jointHeights

theorem joint_le_separate : jointHeights 𝒰 H w ≤ separateHeights 𝒰 H w := le_iInf fun h => by
  refine (Class.Closed.closure_le (P := Sum.sequences 𝒰 H w) (SubField.closed _)).2 ?_
  rintro _ _ _ ⟨X, _, x, rfl⟩
  refine SubField.preimage_apply.2 ?_
  rw [SitedFieldEmbedding.uprod_ultralimit]
  exact boundedHeights_ulim_of_isBigO (x h h.2).1 (x h h.2).2

theorem Sum.le_of_unit {F F' : SubField Ω} (p : k.HasPackings) (l : k ≤ F) (l' : k ≤ F') (h : ∀ X : Ω.Sub Unit, F X → F' X) : F ≤ F' := fun ι _ X x => by
  obtain e | e := isEmpty_or_nonempty ι
  · rw [show X = ⊤ from top_unique fun y _ => Subsingleton.elim 0 y ▸ zero_mem X]; exact F'.top
  obtain ⟨S, s, o⟩ := exists_on X
  obtain ⟨Φ, φ, m, o'⟩ := Class.Ample.exists_packing ⟨⟨k.closed, k.perm_mem⟩, p⟩ ι s
  refine (show F'.toClass.Ample from ⟨⟨F'.closed, F'.perm_mem⟩, p.mono l'⟩).of_inf_pow (On.indep_compl o o').base φ.base_ne_bot ?_
  rw [← φ.packs.unpack_pack]
  exact F'.toClass.unpack (l' m) (h _ (F.toClass.pack (l m) x))

variable [Complete Ω] [Unbounded (𝒰 : Filter I)] (u : H.UpLow d 𝒯) (r : k.Rich) (e : ∀ h ∈ H, φ.Scales h) (pos : ∀ i, 0 < w i)
include u r e pos

theorem jointHeights_eq : jointHeights 𝒰 H w = separateHeights 𝒰 H w := by
  refine joint_le_separate.antisymm (Sum.le_of_unit (SubField.HasPackings.uprod fun _ => r.1) (const_le_jointHeights.trans joint_le_separate)
    const_le_jointHeights fun A a => Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq A
  obtain ⟨δ, δ0, C, joint⟩ := exists_joint u r e (half_pos p)
  have tame (h : H) : Tame 𝒰 w fun i => h.1.emb.total (X i) := by
    have m := SubField.iInf_apply.1 a h
    rwa [SubField.preimage_apply, SitedFieldEmbedding.uprod_ultralimit, boundedHeights_ulim_iff_tame pos] at m
  choose c bound using fun h => tame h δ δ0
  obtain ⟨s, s0, big⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun h => eventually_ge_atTop (c h))).exists
  have near : ∀ᶠ i in 𝒰, ∃ B : {B // HtLe H B (|C| * s * w i)}, dist B.1 (X i) ≤ ε / 2 := (eventually_all.2 bound).mono fun i b => by
    have w0 := pos i
    obtain ⟨B, l, h⟩ := joint (s * w i) (by positivity) (X i) fun h m =>
      (b ⟨h, m⟩).imp fun _ z => ⟨z.1, z.2.1, (div_le_iff₀ w0).1 (z.2.2.trans (big _))⟩
    exact ⟨⟨B, h.mono (by grw [← le_abs_self, mul_assoc])⟩, l⟩
  have some (i : I) : Nonempty {B // HtLe H B (|C| * s * w i)} := ⟨⊤, (HtLe.const k.top).mono (by have := pos i; positivity)⟩
  obtain ⟨B, near⟩ := skolem.1 near
  obtain ⟨T, cT, o⟩ := HasLim.exists_on X
  obtain ⟨g, F, fix, f, -, on⟩ := Limit.exists_gather cT fun i => on_univ (B i).1
  have := HasLim.of_on f on
  refine ⟨_, ⟨fun i => perm (g i) (B i).1, this, fun h m => ?_, rfl⟩, (dist_ultralimit_le (near.mono fun i l => ?_)).trans_lt (half_lt_self p)⟩
  · have b i := (B i).2.copy (g i) h m
    exact ⟨fun i => (b i).1, (IsBigO.of_norm_le fun i => (Real.norm_of_nonneg (ht_nonneg (b i).1)).trans_le (b i).2).trans (isBigO_const_mul_self ..)⟩
  · rwa [← On.fixed (o i) (fix i), Emb.dist_eq, dist_comm]

theorem algClosedIn_jointHeights (s : k.Swaps ⊤) (swaps : ∀ h ∈ H, (Neutral : Class h.L).HasSwaps) : AlgClosedIn (jointHeights 𝒰 H w) ⊤ :=
  fun _ _ _ _ x => (jointHeights_eq u r e pos).ge <| SubField.iInf_apply.2 fun h =>
    algClosedIn_boundedHeights (fun _ => swaps h h.2) pos trivial (x.map (jointHeights_rich_of_hasPackings r.1 s) _ (joint_le_separate.trans (iInf_le _ h)))

end FormsAsCovers.Tuples
