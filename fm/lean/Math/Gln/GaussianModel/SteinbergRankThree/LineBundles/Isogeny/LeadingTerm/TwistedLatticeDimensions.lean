import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.AdditionLaw
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.Multiaffine
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.LatticeDimension
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.SegreRankOne

noncomputable section
namespace SteinbergRankThree.Isogeny.Leading
open GaussianFoundations Maass RankTwoForms Half Lam Bundles MeasureTheory Submodule fwdDiff
open scoped NNReal ENNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K]

theorem periodic {V G : Type} [AddCommGroup V] [Module (Bop K)ᵐᵒᵖ V] [AddCommMonoid G] (N : G → Submodule (UnitBallSubring₆ K) V) (φ : Bool → V →ₗ[UnitBallSubring₆ K] V) (μ)
    (f : ∀ a, latticeDim (N a) ≠ ⊤) (h : ∀ b a, (N a).map (φ b) = N (a + μ) ⊓ (φ !b).ker) (a) :
    (latticeDim (N (a + μ + μ) ⊓ (φ true).ker)).toReal - (latticeDim (N a ⊓ (φ true).ker)).toReal = (latticeDim (N (a + μ))).toReal - (latticeDim (N a)).toReal ∧
    (latticeDim ((N (a + μ + μ)).map (φ true))).toReal - (latticeDim ((N a).map (φ true))).toReal = (latticeDim (N (a + μ + μ))).toReal - (latticeDim (N (a + μ))).toReal := by
  have e (b a) : (latticeDim (N (a + μ) ⊓ (φ !b).ker)).toReal + (latticeDim (N a ⊓ (φ b).ker)).toReal = (latticeDim (N a)).toReal := by
    have := f a
    rw [← latticeDim_map_add (φ b) (N a), h] at this ⊢; exact (ENNReal.add_ne_top.1 this).elim ENNReal.toReal_add |>.symm
  have := e true a; have := e false (a + μ); have := e true (a + μ + μ)
  simp only [h, Bool.not_true, Bool.not_false] at *; constructor <;> linarith

variable [AdicField σ K] {B J P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H]
  {G : Type} [AddCommMonoid G] {L : Label K P Γ H} [Tate] [Fintype B] [Fintype J] (D : TwistData₂ K B J) (y : B → Character P Γ)
  (T : G → Submodule (UnitBallSubring₆ K) L.Fun) (d : B → G)

abbrev twisted (a : G) := D.twist L.toJets (y ·) (T (a + D.margin d))

def count (a : G × (J →₀ ℕ)) : ℝ := (latticeDim (twisted D y T d a.1 a.2)).toReal

variable {D y T d} (F : D.Fits L y T d) {Φ : L.End} {μ : G}

omit [Fintype B] [Fintype J] in
theorem solves (k : D.Commutes L y Φ) {b s} (e : D.eqn L.toJets (y ·) b s = 0) : D.eqn L.toJets (y ·) b (Φ s) = 0 :=
  (LinearMap.congr_fun (k.eqn b).symm s).trans (by simp [e])

theorem deg_twisted (h : HasDeg T Φ μ) (k : D.Commutes L y Φ) (c) : HasDeg (twisted D y T d · c) Φ μ := fun a =>
  spread_le (U := fun c => (twisted D y T d (a + μ) c).comap (Φ.restrictScalars _))
    (by intro s ⟨m, n⟩; rw [twisted, TwistData₂.twist, spread_zero]; exact ⟨h.mem m, mem_solutions.2 fun b => solves k (mem_solutions.1 n b)⟩)
    (fun _ i n s m => Set.mem_of_eq_of_mem (s := twisted D y T d _ _) (LinearMap.congr_fun (k.z i n) s) (smul_mem_spread m i n)) c

include F

theorem twisted_le (a c) : ∃ b, twisted D y T d a c ≤ T b ⊓ D.solutions _ L.toJets (y ·) := by
  let μ : (J →₀ ℕ) →ₗ[ℕ] G := Finsupp.linearCombination ℕ fun i => 2 • (d (D.pencil i).a + d (D.pencil i).b)
  use a + D.margin d + μ c
  rw [twisted, TwistData₂.twist]
  refine spread_le (U := fun c => T (a + D.margin d + μ c) ⊓ D.solutions _ L.toJets (y ·)) (by rw [map_zero, add_zero]) (fun c i n s m => ?_) c
  rw [map_add, Finsupp.linearCombination_single, one_smul, ← add_assoc]
  exact ⟨F.deg_z i n m.1, mem_solutions.2 fun b => solves (TwistData₂.commutes_z y F.avoid i n) (mem_solutions.1 m.2 b)⟩

theorem twisted_ne_top (a c) : latticeDim (twisted D y T d a c) ≠ ⊤ :=
  (twisted_le F a c).elim fun b l => ne_top_of_le_ne_top (F.finite b) (latticeDim_mono (l.trans inf_le_left))

omit F in
theorem affine_net {q : Fin 2 → L.End} (n : IsNet T q μ) (f : ∀ a, latticeDim (T a) ≠ ⊤) : IsAffine (fun a => (latticeDim (T a)).toReal) μ := fun a => by
  simpa [ENNReal.toReal_add, f, two_nsmul, add_assoc] using congrArg ENNReal.toReal <|
    latticeDim_pencil (N := fun n => T (a + n • μ)) (kosExact_end.1 (n.exact a)) (n.commute ..) fun _ k _ m => (n.deg k).mem m

theorem affine_pencil (i) : IsAffine (count D y T d) (0, .single i 1) := fun (a, c) => by
  have e := F.twist_pencil a i c
  have := latticeDim_pencil (q := D.z L.toJets (y ·) i) (N := fun n => twisted D y T d a (c + Finsupp.single i n)) (by exact e)
    ((TwistData₂.commutes_z y F.avoid i 0).z i 1) fun _ k _ m => by rw [Finsupp.single_add, ← add_assoc]; exact smul_mem_spread m i k
  simpa only [ENNReal.toReal_add (twisted_ne_top F _ _) (twisted_ne_top F _ _), count, Prod.mk_add_mk, add_assoc, ← Finsupp.single_add, add_zero,
    Finsupp.single_zero, ENNReal.toReal_mul, ENNReal.toReal_ofNat] using congrArg ENNReal.toReal this

theorem latticeDim_segre (i a c) :
    latticeDim ((pi .univ fun _ => twisted D y T d a c).map (act (D.segre L.toJets (y ·) i))) = latticeDim (twisted D y T d a (c + .single i 1)) := by
  let z : (Fin 2 → L.Fun) →ₗ[UnitBallSubring₆ K] L.Fun := ∑ k, (D.z L.toJets (y ·) i k).restrictScalars _ ∘ₗ .proj k
  trans latticeDim ((pi .univ fun _ => twisted D y T d a c).map z)
  · refine le_antisymm (latticeDim_map_le fun s k e => funext fun r => (act_apply ..).trans (F.syzygy (k · trivial) (by simpa [z] using e) r))
      (latticeDim_map_le fun s _ e => ?_)
    simpa [z, TwistData₂.z, add_add_add_comm] using congr($e 0 + L.left (D.t i) ($e 1))
  congr 1; ext s
  refine .trans ?_ (mem_spread_succ fun _ _ => (TwistData₂.commutes_z y F.avoid _ _).z).symm
  simp [z, Fin.exists_fin_succ_pi, and_assoc]; rfl

theorem image_segre {i} {c : J →₀ ℕ} (n : c i = 0) {M} (h : M = D.segre L.toJets (y ·) i ∨ M = adj (D.segre L.toJets (y ·) i)) (a) :
    (pi .univ fun _ => twisted D y T d a c).map (act M) =
      (pi .univ fun _ => twisted D y T d (a + 2 • (d (D.pencil i).a + d (D.pencil i).b)) c) ⊓ (act (adj M)).ker := by
  have g (k l) := deg_twisted (d := d) (F.deg_segre i k l) (TwistData₂.commutes_segre y F.avoid i k l) c
  have z := TwistData₂.segre_mul_adj y F.avoid i
  have x (s) := F.segre_exact n (M := adj M) (by obtain rfl | rfl := h; exacts [.inr rfl, .inl (adj_adj _)]) (a := a) (s := s)
  generalize D.segre L.toJets (y ·) i = m at g z h
  have ⟨g, z⟩ : (∀ k l, HasDeg (twisted D y T d · c) (M k l) (2 • (d (D.pencil i).a + d (D.pencil i).b))) ∧ adj M * M = 0 := by
    obtain rfl | rfl := h
    exacts [⟨g, z.2⟩, ⟨by simp [adj, -smul_add, g, (g _ _).neg], by simp [z]⟩]
  refine le_antisymm ?_ fun s ⟨k, e⟩ => ?_
  · rintro _ ⟨s, k, rfl⟩
    refine ⟨fun r _ => ?_, funext fun r => ?_⟩
    · rw [act_apply]; exact sum_mem fun l _ => g r l (k l trivial)
    · simp only [act_apply, map_sum]; rw [Finset.sum_comm]
      simpa [Matrix.mul_apply, -Fin.sum_univ_two] using congr(act $z s r)
  · obtain ⟨r, k, e⟩ := x s (k · trivial) fun r => (act_apply ..).symm.trans (congrFun e r)
    exact ⟨r, fun l _ => k l, funext fun l => by simpa only [adj_adj, act_apply] using e l⟩

theorem count_segre {i} {c : J →₀ ℕ} (n : c i = 0) (e : 2 • (d (D.pencil i).a + d (D.pencil i).b) = μ) (a) :
    count D y T d (a + μ + μ, c + .single i 1) - count D y T d (a, c + .single i 1) = 2 * (count D y T d (a + μ + μ, c) - count D y T d (a + μ, c)) := by
  have := (periodic (fun a => pi .univ fun _ : Fin 2 => twisted D y T d a c)
    (fun b => act (bif b then D.segre L.toJets (y ·) i else adj (D.segre L.toJets (y ·) i))) μ
    (fun _ => by rw [latticeDim_two]; exact ENNReal.mul_ne_top (by simp) (twisted_ne_top F _ _))
    (fun b _ => by cases b <;> simp only [cond, Bool.not, image_segre F n (.inl rfl), image_segre F n (.inr rfl), e, adj_adj]) a).2
  simpa only [cond, latticeDim_segre F, latticeDim_two, mul_sub, count, ENNReal.toReal_mul, ENNReal.toReal_ofNat] using this

theorem count_halves {l : List B} (n : l.Nodup) (u : ∀ b, b ∈ l) :
    mixed (l.map (2 • d ·)) (fun a => (latticeDim (T (a + D.margin d))).toReal) = mixed (l.map (4 • d ·)) fun a => count D y T d (a, 0) := by
  classical
  let N (S : Finset B) (a) := T (a + D.margin d) ⊓ S.inf fun b => ((D.eqn L.toJets (y ·) b).restrictScalars (UnitBallSubring₆ K)).ker
  convert mixed_steps (2 • d ·) (4 • d ·) (fun S a => (latticeDim (N S a)).toReal) (fun S b o => funext fun a => ?_) n using 4
  · simp [N]
  · refine congrArg (latticeDim · |>.toReal) (Submodule.ext fun _ => ?_); simp [N, TwistData₂.twist, mem_solutions, u]
  let θ := (finePoint L.toJets (y b)).η
  let η := (D.point L.toJets (y ·) b false).η
  let φ (e) := bif e then θ - η else θ + η
  have c : D.Commutes L y η := TwistData₂.commutes_point y F.avoid b false _ (by simp [Pt.coords, η])
  suffices ∀ e a, (N S a).map ((φ e).restrictScalars _) = N S (a + 2 • d b) ⊓ ((φ !e).restrictScalars _).ker by
    have := (periodic (N S) (fun e => (φ e).restrictScalars _) _ (fun _ => ne_top_of_le_ne_top (F.finite _) (latticeDim_mono inf_le_left)) this a).1
    rw [add_assoc, ← add_smul] at this
    simpa only [fwdDiff, N, Finset.inf_insert, inf_assoc, inf_comm (S.inf _), φ, Bool.cond_true, θ, η, TwistData₂.eqn] using this.symm
  refine fun e a => le_antisymm ?_ fun s ⟨k, z⟩ => ?_
  · rintro _ ⟨s, ⟨k, z⟩, rfl⟩
    have x : θ (η s) = η (θ s) := LinearMap.congr_fun (c.fine b θ (by simp [Pt.coords, θ])).symm s
    have w : η (η s) = θ (θ s) := LinearMap.congr_fun (TwistData₂.sq_eq y F.avoid b) s
    have m {Φ : L.End} (h : HasDeg T Φ (2 • d b)) (c : D.Commutes L y Φ) : Φ s ∈ N S (a + 2 • d b) :=
      ⟨h.mem k, mem_finsetInf.2 fun b o => solves c (mem_finsetInf.1 z b o)⟩
    have p := m (F.deg b) (TwistData₂.commutes_fine y F.avoid (y b) fun w => (Tate.point w).η)
    have q := m (F.deg_η b false) c
    cases e; exacts [⟨add_mem p q, by simp [φ, x, w, add_comm]⟩, ⟨sub_mem p q, by simp [φ, x, w, add_comm]⟩]
  · obtain ⟨r, m, l, rfl⟩ := F.eqn_exact o (bif e then -1 else 1) k.1 (mem_finsetInf.1 k.2) (by cases e <;> simpa [φ] using z)
    exact ⟨r, ⟨m, mem_finsetInf.2 l⟩, by cases e <;> simp [φ, θ, η, sub_eq_add_neg]⟩

end SteinbergRankThree.Isogeny.Leading
