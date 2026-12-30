import Gln.GaussianModel.SteinbergForms.Local.TestRank
import Gln.GaussianModel.SteinbergForms.Theta.TensorProduct
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main

noncomputable section
namespace SteinbergForms.Local
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Theta Lin.Sub
open SteinbergRankThree.Datum (ℓ)
variable {k K : Lin} [Tensor k] [Tensor K] {A I ι : Type}

def lower (η : ℝ) (x : ι → Family K A) (l : ι) : Family K A := fun w => (x l w).comap fun a => (a.1, a.2 - η)

@[simp] theorem lower_zero (x : ι → Family K A) : lower 0 x = x := by unfold lower; simp

theorem lower_lower (η η') (x : ι → Family K A) : lower η (lower (η' - η) x) = lower η' x := by unfold lower; simp

omit [Tensor k] in
theorem config_lower (T : Test k ι A) (η) (x : ι → Family K A) :
    T.config (lower η x) = (Config.tensor fun b => x (T.label b) (T.degree b)).comap fun j => (T.factor j, T.site j, T.order j - η) := by
  simp only [Test.config, lower, Config.tensor_comap]; rfl

theorem exists_square (T : Test k ι A) : ∃ U : Test k ι A, ∀ {K : Lin} [Tensor K] (j : SitedFieldEmbedding k K) x, U.count j x = T.count j x ^ 2 := by
  obtain ⟨S, s, o⟩ := exists_on_family T.mark
  obtain ⟨u, d, -⟩ := Config.exists_apart (fun _ : Bool => ⟨S, s, T.mark, o⟩) countable_empty
  obtain ⟨U, e⟩ := Test.exists_of_finite (fun b : Bool × _ => T.label b.2) (T.degree_pos ·.2) (fun a : Bool × _ => ((a.1, T.factor a.2), T.site a.2, T.order a.2))
    fun a => perm (u a.1) (T.mark a.2)
  refine ⟨U, fun {K} _ j x => ?_⟩
  obtain ⟨g, ap, off⟩ := Config.exists_apart (fun b : Bool × _ => x (T.label b.2) (T.degree b.2)) (countable_iUnion fun i => s.image (u i))
  let C (i) := (Config.join fun b => (x (T.label b) (T.degree b)).move (g (i, b))).comap fun a => (T.factor a, T.site a, T.order a)
  let Y (i a) := j (perm (u i) (T.mark a))
  have on (i a) : On (u i '' S) (Y i a) := j.on (On.image (o a) _)
  have D (i i') : Disjoint (C i).sites (u i' '' S) := disjoint_iUnion_left.2 fun b => disjoint_iUnion_right.1 (off (i, b)) i'
  have E (i) : rk ((C i).sol (Y i)) = T.count j x := by
    rw [← Config.count_eq (Config.off_of_disjoint (D i i) (on i)), Config.Apart.equiv_tensor (g := fun b => g (i, b)) fun a b h => @ap (i, a) (i, b) (by simpa)]
    simp only [Y, SitedFieldEmbedding.map_perm, Config.count_perm]; rfl
  rw [e, ← ap.equiv_tensor, Config.count_eq (Config.off_of_disjoint (by exact disjoint_iUnion_left.2 off) fun a : Bool × _ => On.mono (on a.1 a.2) (subset_iUnion (u · '' S) a.1)), sq]
  nth_rw 1 [← E false, ← E true]
  rw [← Indep.rk_inf (On.indep ((C false).on_sol (on false)) ((C true).on_sol (on true)) ?_)]
  · congr 1; exact eq_of_forall_le_iff fun X => by simp only [le_inf_iff, Config.le_sol, Prod.forall, Bool.forall_bool]; rfl
  · exact disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨disjoint_iUnion_left.2 fun a => disjoint_iUnion_right.2 fun b => @ap (false, a) (true, b) (by simp), D ..⟩,
      disjoint_union_right.2 ⟨(D ..).symm, d (by simp)⟩⟩

namespace Sections
variable [SteinbergRankThree.Datum] {σ : Scale} {n : ℕ} {H Δ : Type} [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]}
  (𝒮 : Sections σ A toH mat) [ValuedField K] [AdicField σ K] {𝒱 : Ultrafilter I} (V : ValuedPow 𝒱 1 K) {C s η : ℝ}

def Converges (g : I → H) (U : I → Tubes n) (x : Family V.K A) : Prop := ∀ w, ∃ (C : ℝ) (M : ∀ m, 𝒮.Reader (A × ℝ) Unit (g m) w),
  (∀ m j, IsInt ((M m).mat () j)) ∧ (∀ D, ∀ᶠ m in 𝒱, (M m).Good () id (U m) C D) ∧ IsLimit V (fun m => (M m).mat ()) (x w)

theorem exists_converges {D : I → ℝ} (t : Tendsto D 𝒱 atTop) (g) {U : I → Tubes n} (r : ∀ m, 𝒮.Readable (U m) C) : ∃ x, 𝒮.Converges V g U x := by
  choose S M y G using fun w m => r m (g m) w (D m)
  choose x L using fun w => exists_isLimit V fun m => (M w m).mat (y w m)
  exact ⟨x, fun w => ⟨C, fun m => ⟨_, _, fun _ => (M w m).mat (y w m)⟩, fun m j => ((G w m).reads j).int,
    fun E => (t.eventually_ge_atTop E).mono fun m l => have k := (G w m).mono le_rfl l; ⟨k.1, k.2, k.3, k.4⟩, L w⟩⟩

variable {𝒮 V} (T : Test k ι A) {g g' : I → ι → H} {U U' : I → ι → Tubes n} {x x' : ι → Family V.K A}

theorem exists_count (h : ∀ l, 𝒮.Converges V (g · l) (U · l) (x l)) : ∃ M : ∀ m, 𝒮.Model Unit T (g m), (∀ᶠ C in atTop, ∀ D, ∀ᶠ m in 𝒱, (M m).Good () (U m) C D) ∧
    ∀ η (Y : I → Fin T.m → K.Sub Unit) [∀ j, HasLim (K := fun _ => K) (Y · j)],
      1 - ((T.config (lower η x)).count fun j => V.lim (Y · j)) = limTest 𝒱 (fun m => (M m).mats () η) Y := by
  choose C M i G L using fun b => h (T.label b) (T.degree b)
  refine ⟨fun m b => M b m, ?_, fun η Y _ => ?_⟩
  · filter_upwards [eventually_all.2 fun b => eventually_ge_atTop (C b)] with C l D using eventually_all.2 fun b => (G b D).mono fun _ h => h.mono (l b) le_rfl
  rw [T.config_eq, sub_eq_iff_comm]
  exact (IsLimit.tensor (fun b => (L b).comap fun j => (T.site j, T.order j - η)) (fun m b _ => i b m _) (fun j => (T.factor j, j)) Y).symm

theorem count_le_count (h : ∀ l, 𝒮.Converges V (g · l) (U · l) (x l)) (h' : ∀ l, 𝒮.Converges V (g' · l) (U' · l) (x' l))
    (c : ∀ᶠ C in atTop, ∀ N ∈ 𝓝 1, ∀ D l, ∀ᶠ m in 𝒱, Covers toH mat N C D (g m l) (U m l) (g' m l) (U' m l)) {η'} (a : -1 ≤ η) (l : η < η') (b : η' ≤ 1)
    (Y : I → Fin T.m → K.Sub Unit) [∀ j, HasLim (K := fun _ => K) (Y · j)] [Finite ι] :
    ((T.config (lower η x)).count fun j => V.lim (Y · j)) ≤ (T.config (lower η' x')).count fun j => V.lim (Y · j) := by
  obtain ⟨⟨M, G, e⟩, M', G', e'⟩ := And.intro (exists_count T h) (exists_count T h')
  obtain ⟨C, G, G', c⟩ := (G.and (G'.and c)).exists
  rw [← sub_le_sub_iff_left 1, e, e', limTest_le_iff]
  intro θ p s o
  obtain ⟨t, o, q⟩ := exists_between o
  obtain ⟨N, i, H⟩ := 𝒮.compare K T (sub_pos.2 q)
  obtain ⟨Θ, H, k⟩ := ((H C).and (eventually_ge_atTop θ)).exists
  filter_upwards [G _, G' _, eventually_all.2 (c N i (4 * Θ / (η' - η))), limTest_le_iff.1 le_rfl Θ (p.trans_le k) t o] with m G G' c B
  exact (test_mono _ _ p k).trans ((H a l b le_rfl G G' c (Y m)).trans (by unfold Model.test; linarith))

variable (Y : Fin T.m → K.Sub Unit)

theorem sub_count_le (h : ∀ l, 𝒮.Converges V (g · l) (U · l) (x l)) (r : ∀ᶠ m in 𝒱, (∀ l, 𝒮.Readable (U m l) C) ∧ 𝒮.rank T Y (g m) (U m) ≤ s) (o : η ∈ Ioc 0 1) :
    1 - ((T.config (lower η x)).count fun j => V.diag one_pos (Y j)) ≤ s := by
  obtain ⟨M, G, e⟩ := exists_count T h
  obtain ⟨C, G, l, c⟩ := (G.and ((eventually_ge_atTop C).and (eventually_ge_atTop 0))).exists
  simp only [V.diag_apply]; rw [e η fun _ => Y, limTest_le_iff]
  intro θ p t q
  obtain ⟨N, i, H⟩ := 𝒮.test_le_rank K T (sub_pos.2 q)
  obtain ⟨Θ, H, k⟩ := ((H C).and (eventually_ge_atTop θ)).exists
  filter_upwards [G (8 * Θ / η), r] with m G r
  exact (test_mono _ _ p k).trans ((H η o _ le_rfl (fun j => (r.1 j).mono l) G (fun j => (Shift.refl (r.1 j).anti c).covers i) Y).trans (by linarith [r.2]))

theorem tendsto_count {g : ι → H} {U : ι → Tubes n} (h : ∀ l, 𝒮.Converges V (fun _ => g l) (fun _ => U l) (x l)) (r : ∀ l, 𝒮.Readable (U l) C) :
    Tendsto (fun η => (T.config (lower η x)).count fun j => V.diag one_pos (Y j)) (𝓝[>] 0) (𝓝 (1 - 𝒮.rank T Y g U)) := by
  refine tendsto_order.2 ⟨fun s l => ?_, fun s l => ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with η o
    linarith [sub_count_le T Y (g := fun _ => g) (U := fun _ => U) h (.of_forall fun _ => ⟨r, le_rfl⟩) o]
  obtain ⟨M, G, e⟩ := exists_count T (g := fun _ => g) (U := fun _ => U) h
  obtain ⟨⟨C, G, c⟩, t, l, o⟩ := And.intro (G.and (eventually_ge_atTop 0)).exists (exists_between l)
  obtain ⟨ε, p, L⟩ := le_test r (sub_lt_comm.1 l)
  obtain ⟨B, L⟩ := L C
  filter_upwards [Ioc_mem_nhdsGT p] with η i
  have : 1 - t ≤ limTest 𝒱 (fun m => (M m).mats () η) fun _ => Y := le_limTest_iff.2 fun u k => ⟨max B 1, by positivity,
    (G B).mono fun m G => k.le.trans (L η ⟨by linarith [i.1], i.2⟩ _ (le_max_left ..) G fun j => .refl (r j).anti c)⟩
  simp only [V.diag_apply]; linarith [e η fun _ => Y]

variable (𝒮) in
theorem exists_rank_sq (T : Test K ι A) : ∃ Q : Test K ι A, ∀ g U C, (∀ l, 𝒮.Readable (U l) C) → 𝒮.rank Q Q.mark g U = 1 - (1 - 𝒮.rank T T.mark g U) ^ 2 := by
  obtain ⟨Q, e⟩ := exists_square T
  obtain ⟨V, -⟩ := exists_valuedPow (hyperfilter ℕ) K one_pos
  refine ⟨Q, fun g U C r => ?_⟩
  choose x h using fun l => 𝒮.exists_converges V (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop) (fun _ => g l) fun _ => r l
  linarith [tendsto_nhds_unique ((tendsto_count Q Q.mark h r).congr fun η => e _ _) ((tendsto_count T T.mark h r).pow 2)]

end Sections
end SteinbergForms.Local
