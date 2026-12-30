import Gln.GaussianModel.RankTwo.Points.Values.Basic
import Gln.GaussianModel.RankTwo.Points.Values.GenericityBaseChange
import Gln.GaussianModel.RankTwo.Points.Values.GenericMeanCriterion02

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Lin.Sub Filter Topology Finset Equiv Stable

variable {Ω L L' : Lin} [Tensor Ω] [Tensor L] [Tensor L'] {S : GenericSurface Ω} {k n N : ℕ}

theorem Test.map_block (t : Test) (σ : SitedFieldEmbedding L L') (a z) : σ (t.block a z) = t.block (fun g m => σ (a g m)) fun i m => σ (z i m) := by
  refine (σ.map_sigma _).trans (congrArg Lin.Sub.sigma (funext fun b => ?_))
  rcases t.x b with ⟨_ | _, _⟩ <;> simp

namespace Stable

omit [Tensor L] in
theorem exists_mat_common (N k : ℕ) : ∃ φ : Mat (Σ _ : Fin (N + 1) × Fin k, Unit) (Fin (N + 1)), ∀ {L : Lin} [Ranked L] (A : Fin (N + 1) → Fin k → L.Sub Unit),
    rk ((Lin.Sub.sigma fun a : _ × _ => A a.1 a.2).map φ) = ∑ i, rk (univ.sup (A i)) - rk (univ.inf fun i => univ.sup (A i)) := by
  let s : Mat (Σ _ : Fin (N + 1) × Fin k, Unit) (Σ _ : Fin (N + 1), Unit) := .of fun x i => ∑ a, x ⟨(i.1, a), ()⟩
  let d : Mat (Σ _ : Fin (N + 1), Unit) (Fin (N + 1)) := .of fun x i => x ⟨i, ()⟩ - x ⟨0, ()⟩
  refine ⟨d.comp s, fun {L} _ A => ?_⟩
  have a : (Lin.Sub.sigma fun a : _ × _ => A a.1 a.2).map s = Lin.Sub.sigma fun i => univ.sup (A i) := by
    ext x; simp only [Lin.Sub.mem_map, Lin.Sub.mem_sigma, mem_finsetSup, s, Mat.of_app]
    refine ⟨fun ⟨y, m, e⟩ i => ⟨_, fun a => m (i, a), by ext; simp [← e]⟩, fun h => ?_⟩
    choose y m e using h
    exact ⟨fun a => y a.1.1 a.1.2 a.2, fun _ => m .., funext fun i => by simpa using congrFun (e i.1) ()⟩
  have b (X : Fin (N + 1) → L.Sub Unit) : Lin.Sub.sigma X ⊓ ker d = (inter X).map (.pull fun _ => ()) := by
    ext x; simp only [Lin.Sub.mem_map, Lin.Sub.mem_sigma, Lin.Sub.mem_inf, Lin.Sub.mem_inter]
    refine ⟨fun ⟨m, e⟩ => ?_, by rintro ⟨y, m, rfl⟩; simpa [d, funext_iff]⟩
    have e : ∀ i, x ⟨i, ()⟩ = x ⟨0, ()⟩ := by simpa [d, funext_iff, sub_eq_zero] using e
    exact ⟨fun _ => x ⟨0, ()⟩, fun i => e i ▸ m i, funext fun i => by simpa using (e i.1).symm⟩
  have := rk_exact d (Lin.Sub.sigma fun i => univ.sup (A i))
  rw [b, rk_map_eq (fun x _ e => funext fun _ => by simpa using congrFun e ⟨0, ()⟩), rk_sigma] at this
  rw [← Lin.Sub.map_map, a, ← this, show (inter fun i => univ.sup (A i)) = univ.inf fun i => univ.sup (A i) by ext; simp]; ring

variable (S) in
abbrev commonTest (u : Fin k → Member) (x : Fin (N + 1) → ℕ ⊕ Fin n) : Test :=
  ⟨n, fun a : Fin (N + 1) × Fin k => place S a.2, fun a => ((x a.1).map S.generic id, u a.2), (exists_mat_common N k).choose⟩

instance : SecondCountableTopology Member := TopologicalSpace.secondCountableTopology_induced ..

variable (S) in
def countableTests : Set Test := .range fun a : Σ k N n, (Fin k → ℕ) × (Fin (N + 1) → ℕ ⊕ Fin n) => commonTest S (TopologicalSpace.denseSeq Member ∘ a.2.2.2.1) a.2.2.2.2

variable [Complete Ω] (f : SitedFieldEmbedding S.const.lin L) {w : Weight (Pt L S)} [w.IsMean]

def testRank (t : Test) (z : Fin t.n → Pt L S) : ℝ := rk ((t.block (fun g m => f (S.const.toLin (S.value g m))) fun i => (z i).value).map t.mat)

theorem isJoint_testRank (t : Test) : IsJoint (Pt.block t.p (t.x · |>.2)) (testRank f t) := by
  unfold testRank; simpa only [rk_map_eq_excess] using isJoint_block t.p _ t.x _

theorem limitMean_pow_testRank (t : Test) : (late f).pow t.n (testRank f t) = t.generic S := (pow_map ..).trans <| Weight.congr _ fun z => by
  change rk ((t.block _ fun i m => f _).map _) = _
  rw [← t.map_block f, ← Hom.map_map, f.rk_eq, ← S.const.incl.rk_eq, Hom.map_map, t.map_block]; simp

theorem testRank_common (u : Fin k → Member) (x : Fin (N + 1) → ℕ ⊕ Fin n) (z) : testRank f (commonTest S u x) z =
    (N + 1) * (1 - (1 / 2) ^ k) - rk (common (Pt.ker u) fun i => (x i).elim (fun n => fixedPt f (S.generic n)) z) := by
  have := (exists_mat_common N k).choose_spec fun i a => perm (place S a) (((x i).elim (fun n => fixedPt f (S.generic n)) z).value (u a))
  refine Eq.trans ?_ (this.trans (congrArg (· - _) ((sum_congr rfl fun i _ => Pt.rk_ker u _).trans (by simp; ring))))
  unfold testRank Test.block blockOf
  congr! 4 with a
  dsimp only; cases x a.1 <;> rfl

theorem generic_of_countableTests (c : ∀ m, ∀ ε > 0, ∀ᶠ u in 𝓝 m, (w fun x => dist (x.value u) (x.value m)) ≤ ε)
    (le : ∀ t ∈ countableTests S, t.n = 1 → w.pow t.n (testRank f t) ≤ t.generic S)
    (ge : ∀ t ∈ countableTests S, (∀ a, (t.x a).1.isRight) → t.generic S ≤ w.pow t.n (testRank f t)) : Generic f w := by
  have mem {k N n} {u : Fin k → Member} (d : ∀ a, u a ∈ Set.range (TopologicalSpace.denseSeq Member)) (x : Fin (N + 1) → ℕ ⊕ Fin n) : commonTest S u x ∈ countableTests S := by
    choose j e using d; exact funext e ▸ ⟨⟨k, N, n, j, x⟩, rfl⟩
  have b {α : Type} [Finite α] (p : α → Perm Site) {m} (d : ∀ a, m a ∈ Set.range (TopologicalSpace.denseSeq Member)) : Below w.ae (late f) (Pt.block p m) :=
    below_of_share f p m fun k u n g => by
      have := le _ (mem (u := m ∘ u) (fun _ => d _) (Fin.cons (.inr (0 : Fin 1)) fun i => .inl (g i))) rfl
      have e (z : Fin 1 → Pt L S) : (fun i => (Fin.cons (α := fun _ => ℕ ⊕ Fin 1) (.inr 0) (fun i => .inl (g i)) i).elim (fun n => fixedPt f (S.generic n)) z) =
          Fin.cons (z 0) fun i => fixedPt f (S.generic (g i)) := funext (Fin.cases rfl fun _ => rfl)
      rw [← limitMean_pow_testRank f, funext (testRank_common f _ _)] at this
      simp [e, common_cons, Weight.pow_succ_apply] at this
      simp [Weight.share, excess_eq_rank_sub_rank_inf₂]; linarith
  refine generic_of_dense (TopologicalSpace.denseRange_denseSeq Member) c fun α _ p m C d =>
    ((b p d).le C).antisymm (le_of_common f p m (fun _ _ => b _ fun _ => d _) (fun k u n => ?_) C)
  obtain _ | n := n
  · simp
  have := ge _ (mem (u := m ∘ u) (N := n) (fun _ => d _) .inr) fun _ => rfl
  rw [← limitMean_pow_testRank f, funext (testRank_common f _ _)] at this
  simp at this; linarith

end Stable

namespace Sample
variable [Complete Ω] {f : SitedFieldEmbedding S.const.lin L} (Q : Sample S f) {w : Weight Q.P} [w.IsMean]

abbrev pt (z : Q.P) : Pt L S := ⟨Q.value z, Q.on_value z, Q.rk_value z⟩

theorem generic_map_of_tests (c : Q.IsContinuous w) (le : ∀ t ∈ countableTests S, t.n = 1 → (w.pow t.n fun z => rk ((Q.block t z).map t.mat)) ≤ t.generic S)
    (ge : ∀ t ∈ countableTests S, (∀ a, (t.x a).1.isRight) → t.generic S ≤ w.pow t.n fun z => rk ((Q.block t z).map t.mat)) : Generic f (w.map Q.pt) :=
  Stable.generic_of_countableTests f (fun m ε e => (c m ε e).mono fun _ h => by simpa using w.mono_ae h) (fun t => pow_map w Q.pt _ ▸ le t) fun t => pow_map w Q.pt _ ▸ ge t

variable [Complete L]

variable (f) in
theorem limitMean_excess_block {α : Type} [Finite α] (p : α → Perm Site) (m C) :
    (late f fun x => exc (x.block p m) C) = exc (blockOf (fun m => fnOver S f (S.member m)) p m) (Fun.const L C) := by
  refine (ultrafilterLimitMean_eq (tendsto_exc_ultralimit _ (fun n => (fixedPt f (S.generic n)).block p m) fun _ => C)).trans ?_
  simp [fnOver_member, Pt.block, blockOf]

theorem generic_iff : Generic f (w.map Q.pt) ↔ TendsToType w.ae (fun _ => (Fun.const L).invOn) Q.value fun m => fnOver S f (S.member m) := by
  refine ⟨fun h α _ p m => ?_, fun h α _ p m C => ?_⟩
  · rintro _ ⟨C, -, rfl⟩
    have := Fintype.ofFinite α
    have t := (h.tendsto p m C).const_sub (Fintype.card α * (1 / 2) : ℝ)
    rw [limitMean_excess_block] at t
    simpa [Function.comp_def, excess_eq_rank_sub_rank_inf₂, rk_sigma, Q.rk_value, fnOver, SitedFieldEmbedding.invOn_apply] using t
  · rw [limitMean_excess_block]
    simpa [SitedFieldEmbedding.invOn_apply] using w.eq_of_tendsto (h.tendsto_excess (Tracks.sigma fun a => (Tracks.gen (B := Q.value) (m a)).copy (p a)) (.const ⟨C, trivial, rfl⟩))

theorem type_eq_of_countable_tests (c : Q.IsContinuous w) (h : ∀ t ∈ countableTests S, Tendsto (fun z => rk ((Q.block t z).map t.mat)) (w.pow t.n).ae (𝓝 (t.generic S))) :
    TendsToType w.ae (fun _ => (Fun.const L).invOn) Q.value fun m => fnOver S f (S.member m) :=
  Q.generic_iff.1 (Q.generic_map_of_tests c (fun t m _ => by simp [Weight.eq_of_tendsto _ (h t m)]) fun t m _ => by simp [Weight.eq_of_tendsto _ (h t m)])

end Sample
end RankTwoForms.Points
