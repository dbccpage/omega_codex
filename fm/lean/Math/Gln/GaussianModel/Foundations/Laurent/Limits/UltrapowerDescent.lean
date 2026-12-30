import Gln.GaussianModel.Foundations.Laurent.Series.Ultrapower
import Gln.GaussianModel.Foundations.Laurent.Limits.Descent
import Gln.GaussianModel.Foundations.Laurent.Limits.RegularExtensions

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Filter Topology
variable {ι F : Type} [OpField F] (U : Ultrafilter ι)

namespace UltraPower

def pairs : Ultrafilter (ι × ι) := U.bind fun i => U.map (i, ·)

def tuples : ℕ → Ultrafilter (List ι)
  | 0 => pure []
  | n + 1 => U.bind fun i => (tuples n).map (i :: ·)

theorem eventually_pairs {p : ι × ι → Prop} : (∀ᶠ x in pairs U, p x) ↔ ∀ᶠ i in U, ∀ᶠ j in U, p (i, j) := .rfl
theorem eventually_tuples {p : List ι → Prop} {n} : (∀ᶠ x in tuples U (n + 1), p x) ↔ ∀ᶠ i in U, ∀ᶠ x in tuples U n, p (i :: x) := .rfl

theorem exists_indices : ∃ (V : Ultrafilter (List ι)) (f : ℕ → List ι → ι), ∀ k l, k < l → Tendsto (fun x => (f k x, f l x)) V (pairs U) := by
  obtain ⟨o⟩ := nonempty_of_neBot U.1
  have one {p : ι → Prop} (h : ∀ᶠ i in U, p i) (n k) (l : k < n) : ∀ᶠ x in tuples U n, p (List.getD x k o) := by
    induction n generalizing k with
    | zero => omega
    | succ n q => rw [eventually_tuples]; cases k; exacts [by simpa, .of_forall fun _ => q _ (by omega)]
  refine ⟨(hyperfilter ℕ).bind (tuples U), fun k x => x.getD k o, fun k l kl s m => (?_ : ∀ᶠ n in hyperfilter ℕ, ∀ᶠ x in tuples U n, (List.getD x k o, List.getD x l o) ∈ s)⟩
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop l)] with n (ln : l < n)
  induction n generalizing k l with
  | zero => omega
  | succ n q =>
    obtain _ | l := l; · omega
    rw [eventually_tuples]; cases k
    exacts [((eventually_pairs U).1 m).mono fun i h => one h n l (by omega), .of_forall fun _ => q _ l (by omega) (by omega)]

theorem tendsto_fst : Tendsto Prod.fst (pairs U).1 U := tendsto_iff_eventually.2 (by simp [eventually_pairs])
theorem tendsto_snd : Tendsto Prod.snd (pairs U).1 U := tendsto_iff_eventually.2 (by simp [eventually_pairs])

variable [Countable ι]

def first : UltraPower F U →ₒ UltraPower F (pairs U) := reindex _ (tendsto_fst U)

def second : UltraPower F U →ₒ UltraPower F (pairs U) := reindex _ (tendsto_snd U)

@[simp] theorem first_diag (x : F) : first U (diag U x) = diag _ x := reindex_diag x
@[simp] theorem second_diag (x : F) : second U (diag U x) = diag _ x := reindex_diag x

theorem sameConstants_diag : (diag (F := F) U).SameConstants := OpHom.sameConstants_of_dense (denseRange_mk U) fun g S x c f => by
  obtain ⟨y, r⟩ := countable_iff_exists_subset_range.1 (countable_range (uncurry x))
  refine (OpField.swaps g S y c f).imp fun θ ⟨u, l, e⟩ => ⟨u, l, fun n => ?_⟩
  rw [← mk_const, smul_mk, ← map_mul, ← map_mul]; congr 1; ext i
  obtain ⟨m, h⟩ := r ⟨(n, i), rfl⟩; simpa [h] using e m

theorem mem_range_diag {x : UltraPower F U} : x ∈ range (diag U) ↔ first U x = second U x := by
  refine ⟨by rintro ⟨x, rfl⟩; simp, fun h => (diag U).isometry.isClosedEmbedding.isClosed_range.closure_subset (Metric.mem_closure_range_iff.2 fun ε p => ?_)⟩
  obtain ⟨x, rfl⟩ := mk_surjective U x
  rw [first, second, reindex_mk, reindex_mk, mk_eq_mk] at h
  obtain ⟨i, l⟩ := ((eventually_pairs U).1 (h.eventually_le_const (half_pos p))).exists
  refine ⟨x i, lt_of_le_of_lt ?_ (half_lt_self p)⟩
  rw [dist_eq_norm', ← mk_const, ← map_sub]; exact le_of_tendsto (tendsto_rank U _) l

theorem mem_range_map_diag {X : Ser (UltraPower F U)} : X ∈ range (Ser.map (diag U)) ↔ Ser.map (first U) X = Ser.map (second U) X :=
  (Ser.mem_range_map (σ := fun _ : Unit => first U) (τ := fun _ => second U) (sameConstants_diag U) fun _ => (mem_range_diag U).trans (by simp)).trans (by simp)

theorem regular : (Ser.map (diag (F := F) U)).Regular := fun X h => (mem_range_map_diag U).2 <| eq_of_forall_dist_le fun ε p => by
  obtain ⟨V, f, t⟩ := exists_indices U
  have u (k) : Tendsto (f k) V U := (tendsto_fst U).comp (t k _ k.lt_succ_self)
  obtain ⟨S, -, c, m⟩ := OpHom.exists_conjugates h (Ser.map (diag V))
  obtain ⟨_, -, n, s, l⟩ := c.tendsto_subseq fun k => m (Ser.map (reindex _ (u k))) (by simp)
  obtain ⟨k, l⟩ := Metric.cauchySeq_iff.1 l.cauchySeq ε p
  rw [← (Ser.map (reindex _ (t _ _ (s k.lt_succ_self)))).isometry.dist_eq]
  simp only [first, second, Ser.map_map, reindex_comp_reindex]
  exact (l k le_rfl _ k.le_succ).le

end UltraPower

namespace Cover
open UltraPower
variable [Countable ι] {U} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {Y Z : Cover (Ser F) G} {Γ : Subgroup G}

@[simp] theorem hasGroup_ultra : (Y.image (Ser.map (diag U))).HasGroup Γ ↔ Y.HasGroup Γ := (regular U).hasGroup_iff

@[simp] theorem reduces_ultra : (Y.image (Ser.map (diag U))).Reduces Γ ↔ Y.Reduces Γ := (regular U).reduces_iff
@[simp] theorem connected_ultra : (Y.image (Ser.map (diag U))).Connected ↔ Y.Connected := (regular U).connected_iff
@[simp] theorem iso_ultra : Y.image (Ser.map (diag U)) ≋ Z.image (Ser.map (diag U)) ↔ Y ≋ Z := (regular U).iso_iff
@[simp] theorem iso_one_ultra : Y.image (Ser.map (diag U)) ≋ 1 ↔ Y ≋ 1 := (regular U).iso_one_iff

end Cover
end GaussianFoundations.Laurent
