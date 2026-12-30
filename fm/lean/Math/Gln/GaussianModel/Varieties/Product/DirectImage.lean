import Gln.GaussianModel.Varieties.Product.DirectImageStage
import Gln.GaussianModel.Varieties.Relation.Tuples
import Gln.GaussianModel.Cohomology.Classes.Product.Sites

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Product
open GaussianCohomology GaussianFoundations.Laurent Filter Topology TensorProduct Module Marked
open Fintype (card)

variable {S T : Blocks} {F R α I J K L : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [DecidableEq α] (γ : Germs F R)

instance instNeBotProdCurry_gaussianModel_1 {l : Filter I} {k : Filter J} [l.NeBot] [k.NeBot] : (l.curry k).NeBot :=
  ⟨fun h => (Eventually.exists (f := l) (h.le (mem_bot (s := ∅)))).elim fun _ => k.empty_notMem⟩

theorem tendsto_curry {l : Filter I} {k : Filter J} {f : I → J → ℝ} {g : I → ℝ} {c} (a : ∀ i, Tendsto (f i) k (𝓝 (g i))) (b : Tendsto g l (𝓝 c)) :
    Tendsto (fun p => f p.1 p.2) (l.curry k) (𝓝 c) := fun _ h => (b.eventually (eventually_mem_nhds_iff.2 h)).mono fun i h => a i h

theorem copy_const (e) (c : Qbar) : RamanujanBound.copyAlong e (algebraMap Qbar R c) = algebraMap Qbar R c := (copyAlg (k := Qbar) (R := R) e).commutes c

theorem mul_const {A : Type} [Ring A] [Algebra Qbar A] (c : Qbar) (v : A) : v * algebraMap Qbar A c = c • v := by rw [Algebra.smul_def, Algebra.commutes]

theorem round_add (a : S.ι → ℝ) (b : S.ι → ℕ) (i) : γ.round (fun k => a k + b k) i = fun k => γ.round a i k + b k * γ.un S i k :=
  funext fun k => .trans (by simp [Germs.round, add_mul, -Blocks.cast_units]) (Int.ceil_add_intCast ..)

theorem round_elim (a : S.ι → ℝ) (b : T.ι → ℝ) (i) : γ.round (S := S.prod T) (Sum.elim a b) i = Sum.elim (γ.round a i) (γ.round b i) := funext (Sum.rec (fun _ => rfl) fun _ => rfl)

def Shows (m : J → S.Mark) (l : L → S.Mark) (ν : L → F) (a : S.ι → ℝ) (c : ℝ) (G : Option J → F) : Prop := ∀ s, ∀ ε > 0, ∀ᶠ t : Finset L in atTop,
  γ.IsNear (S.volume <| γ.n ·) (fun i => space m (fun k : t => l k) (γ.un S i) (γ.round a i) fun k => γ.lift (ν k) i) c G s ε

variable {γ} {m : J → S.Mark} {l : L → S.Mark} {ν : L → F} {a : S.ι → ℝ} {c : ℝ} {G : Option J → F}

theorem tendsto_family [Finite K] [Fintype I] {φ} {d : I → S.ι → ℝ} (t : Problem.Tame φ d) {P : ℕ → K → S.Mark × (α → R)} {W : K → S.Mark × (α → F)} (e : ∀ i k, (P i k).1 = (W k).1)
    (h : ∀ k a, γ.HasGerm (fun i => (P i k).2 a) ((W k).2 a)) : Tendsto (fun i => γ.scaled φ (.range (P i)) i) γ.filter (𝓝 (γ.limit φ (.range W))) :=
  (γ.tendsto_limit t (W · |>.1) (W · |>.2) (fun k a i => (P i k).2 a) h).congr fun i => by simp only [← e i]

theorem is_ite (p : Prop) [Decidable p] (x : F) : γ.HasGerm (fun i => if p then evens (γ.lift x i) else 0) (if p then evens x else 0) := by split_ifs; exacts [(γ.is_lift x).copy _, .zero]

theorem is_oddPart (x : F) : γ.HasGerm (fun i => odds (γ.lift x i)) (odds x) := (γ.is_lift x).copy _

theorem tendsto_pushed [Finite K] [Fintype I] {φ} {d : I → T.ι → ℝ} (t : Problem.Tame φ d) (j : K → Option J) (r) (G) (f : K → α → F) :
    Tendsto (fun i => γ.scaled φ (pushed j r (γ.stage G i) fun k a => γ.lift (f k a) i) i) γ.filter (𝓝 (γ.limit φ (pushed j r G f))) := by
  unfold pushed
  refine tendsto_family t (fun _ _ => rfl) ?_
  rintro (k | k) a <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
  · exact is_ite ..
  refine (is_oddPart _).mul (.copy ?_ _)
  cases j k; exacts [.one, γ.is_lift _]

theorem tendsto_joint [Finite K] [Finite L] [Fintype I] {φ} {d : I → (S.prod T).ι → ℝ} (t : Problem.Tame φ d) (m : J → S.Mark) (l) (j : K → _) (r) (ν : L → F) (f : K → α → F) :
    Tendsto (fun i => γ.scaled φ (joint m l j r (fun k => γ.lift (ν k) i) fun k a => γ.lift (f k a) i) i) γ.filter (𝓝 (γ.limit φ (joint m l j r ν f))) := by
  unfold joint
  refine tendsto_family t (fun _ _ => rfl) ?_
  rintro (k | k) a <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
  exacts [is_ite .., is_oddPart _]

set_option maxHeartbeats 400000 in
theorem Shows.push (h : Shows γ m l ν a c G) (j : K → Option J) (r : K → T.Mark) (f : K → α → F) (b) : γ.dim (joint m l j r ν f) (Sum.elim a b) = c * γ.dim (pushed j r G f) b ∧
    ((∀ d ≥ Sum.elim a b, γ.defect (joint m l j r ν f) d = 0) → c * γ.defect (pushed j r G f) b ≤ 0) := by
  classical
  let 𝓕 : Filter (Finset K × Finset L) := atTop.curry atTop
  let P (p : (Finset K × Finset L) × ℕ) := pushed (fun k : p.1.1 => j k) (r ·) (γ.stage G p.2) fun k a => γ.lift (f k a) p.2
  let Q (p : (Finset K × Finset L) × ℕ) := joint m (fun k : p.1.2 => l k) (fun k : p.1.1 => j k) (r ·) (fun k => γ.lift (ν k) p.2) fun k a => γ.lift (f k a) p.2
  have inK (k : K) : ∀ᶠ p in 𝓕, k ∈ p.1 := (eventually_ge_atTop {k}).mono fun _ h => Eventually.of_forall (f := atTop) fun _ => Finset.singleton_subset_iff.1 h
  have inL (k : L) : ∀ᶠ p in 𝓕, k ∈ p.2 := Eventually.of_forall (f := atTop) fun _ => (eventually_ge_atTop {k}).mono fun _ => Finset.singleton_subset_iff.1
  have TP {ι : Type} [Fintype ι] {φ : Problem T R α → (T.ι → ℕ) → ℝ} {d : ι → T.ι → ℝ} (t : Problem.Tame φ d) :
      Tendsto (fun p => γ.scaled φ (P p) p.2) (𝓕.curry γ.filter) (𝓝 (γ.limit φ (pushed j r G f))) := by
    refine tendsto_curry (fun p : Finset K × Finset L => tendsto_pushed t (fun k : p.1 => j k) (r ·) G (f ·)) (γ.tendsto_limit_of_subset t (fun _ => ?_) ?_) <;> rintro _ ⟨k | k, rfl⟩
    exacts [⟨.inl k, rfl⟩, ⟨.inr k, rfl⟩, .of_forall fun _ => ⟨.inl k, rfl⟩, (inK k).mono fun _ h => ⟨.inr ⟨k, h⟩, rfl⟩]
  have TQ {ι : Type} [Fintype ι] {φ : Problem (S.prod T) R α → ((S.prod T).ι → ℕ) → ℝ} {d : ι → (S.prod T).ι → ℝ} (t : Problem.Tame φ d) :
      Tendsto (fun p => γ.scaled φ (Q p) p.2) (𝓕.curry γ.filter) (𝓝 (γ.limit φ (joint m l j r ν f))) := by
    have h (p : Finset K × Finset L) := tendsto_joint (γ := γ) t m (fun k : p.2 => l k) (fun k : p.1 => j k) (fun k => r k.1) (fun k => ν k.1) fun k => f k.1
    refine (tendsto_curry (l := 𝓕) (c := γ.limit φ (joint m l j r ν f)) h ?_ :)
    refine γ.tendsto_limit_of_subset t (fun _ => ?_) ?_ <;> rintro _ ⟨k | k, rfl⟩
    exacts [⟨.inl (k.1, k.2), rfl⟩, ⟨.inr k, rfl⟩, (inL k.1).mono fun _ h => ⟨.inl (⟨_, h⟩, k.2), rfl⟩, (inK k).mono fun _ h => ⟨.inr ⟨k, h⟩, rfl⟩]
  let H (p : (Finset K × Finset L) × ℕ) := (Frame.prod S T R).hom (γ.n p.2) (γ.round b p.2) fun h => (Q p).sol (γ.un _ p.2) (Sum.elim (γ.round a p.2) h)
  have lim {A B : (Finset K × Finset L) × ℕ → ℝ} {D : ℕ → ℝ} {x y : ℝ} (t : Tendsto (fun p => B p / T.vol (T.units (γ.n p.2))) (𝓕.curry γ.filter) (𝓝 x)) (bd : ∀ i, D i / T.vol (T.units (γ.n i)) ≤ y)
      (k : ∀ ε > 0, ∀ᶠ p in 𝓕.curry γ.filter, |A p / S.volume (γ.n p.2) - c * B p| ≤ ε * D p.2) :
      Tendsto (fun p => A p / (S.prod T).vol ((S.prod T).units (γ.n p.2))) (𝓕.curry γ.filter) (𝓝 (c * x)) := by
    refine (t.const_mul c).congr_dist (tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le dist_nonneg, fun ε p => ?_⟩)
    obtain ⟨η, p, l⟩ := exists_pos_mul_lt p y
    refine (k η p).mono fun q h => lt_of_le_of_lt ?_ l
    have := γ.vol_pos T q.2
    rw [show (S.prod T).vol _ = S.vol (S.units (γ.n q.2)) * T.vol (T.units (γ.n q.2)) from S.vol_prod T _, ← div_div, ← mul_div_assoc, dist_comm, Real.dist_eq, ← sub_div, abs_div,
      abs_of_pos this, ← S.cast_volume, mul_comm y]
    exact ((div_le_div_of_nonneg_right h this.le).trans_eq (mul_div_assoc ..)).trans (mul_le_mul_of_nonneg_left (bd _) p.le)
  have close (ε) (p : 0 < ε) : ∀ᶠ p in 𝓕.curry γ.filter,
      |Problem.size (Sum.elim a b) (Q p) (γ.un _ p.2) / S.volume (γ.n p.2) - c * Problem.size b (P p) (γ.un _ p.2)| ≤ ε * (card α * finrank Qbar (T.sections (γ.round b p.2))) ∧
      |H p / S.volume (γ.n p.2) - c * (P p).homology (γ.un _ p.2) (γ.round b p.2)| ≤
        ε * (3 * card α * ∑ U : Finset (Fin (T.width + 1)), (finrank Qbar (T.sections fun k => γ.round b p.2 k + U.card * γ.un T p.2 k) : ℝ)) :=
    Eventually.of_forall (f := atTop) fun s : Finset K => (h (s.image j).eraseNone ε p).mono fun t h => Eventually.mono h fun i h => by
      have := (Frame.prod S T R).close (.self T R) (by exact fun c v => (congrArg (v * · ⊗ₜ 1) (copy_const _ c)).trans (mul_const ..))
        (by exact fun c v => (congrArg (v * ·) (copy_const _ c)).trans (mul_const ..)) h (j := fun k : s => j k) (fun k => Finset.mem_insertNone.2 fun _ e => Finset.mem_eraseNone.2 (Finset.mem_image.2 ⟨k, k.2, e⟩))
        (fun k => ((r k).ideal (γ.un T i)).map T.reduce) (fun k a => γ.lift (f k a) i) (γ.n i) (γ.round b i)
      · simp only [← sol_pushed _ _ _ _ (γ.un_pos_blocks T i)] at this
        rw [← sol_pushed _ _ _ _ (γ.un_pos_blocks T i)] at this
        simp only [Set.mem_ofPred_eq, H, Q, homology_eq, sol_joint _ _ _ _ _ _ (γ.un_pos_blocks _ i)]
        rwa [Problem.size, sol_joint _ _ _ _ _ _ (γ.un_pos_blocks _ i)]
  obtain ⟨C, hC⟩ := Classical.axiomOfChoice fun b => (γ.exists_finrank_le (S := T) b).imp fun _ => And.right
  refine ⟨tendsto_nhds_unique (TQ (Problem.tame_size _)) (lim (D := fun i => card α * finrank Qbar (T.sections (γ.round b i))) (y := card α * C b) (TP (Problem.tame_size b))
    (fun i => (mul_div_assoc ..).trans_le (mul_le_mul_of_nonneg_left (hC b i) (Nat.cast_nonneg _))) fun ε p => (close ε p).mono fun _ => (·.1)), fun z => ?_⟩
  let d (x : Finset (Fin (T.width + 1)) × Fin ((S.prod T).width + 2)) (k : (S.prod T).ι) : ℝ := Sum.elim a b k + (k.elim (fun _ => x.2) fun _ => x.2 + x.1.card : ℕ)
  have t := ((tendsto_finsetSum .univ fun x _ => (TQ (Problem.tame_homology (d x))).trans (congrArg 𝓝 (z (d x) fun k => le_add_of_nonneg_right (Nat.cast_nonneg _))).le).const_mul
    (2 ^ card (Fin (T.width + 1)))).const_mul (Jets.loss (Fin ((S.prod T).width + 1)) 1)
  rw [Finset.sum_const_zero, mul_zero, mul_zero] at t
  refine le_of_tendsto_of_tendsto' (lim (A := H) (D := fun i => 3 * card α * ∑ U : Finset (Fin (T.width + 1)), (finrank Qbar (T.sections fun k => γ.round b i k + U.card * γ.un T i k) : ℝ))
    (y := 3 * card α * ∑ U : Finset (Fin (T.width + 1)), C (b · + U.card)) (TP (Problem.tame_homology b)) (fun i => ?_) fun ε p => (close ε p).mono fun _ => (·.2)) t fun p => ?_
  · rw [mul_div_assoc, Finset.sum_div]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun U _ => ?_) (by positivity); rw [← round_add γ b fun _ => U.card]; exact hC ..
  simp only [Germs.scaled, ← Finset.sum_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (hom_le _ _ _ fun U q l => .trans ?_ (Finset.single_le_sum (fun _ _ => Problem.homology_nonneg) (Finset.mem_univ (U, ⟨q, Nat.lt_succ_of_le l⟩)))) (γ.vol_pos ..).le
  rw [← round_elim, ← round_add]

theorem shows_empty (h : γ.Models m a c G) : Shows γ m Empty.elim Empty.elim a c G := fun s ε p => .of_forall fun t =>
  Germs.isNear_iff.2 <| (Germs.isNear_iff.1 (h.2 s ε p)).mono fun i h v => by
    obtain ⟨e, k⟩ : ∃ e, (odds : R →+* R) = RamanujanBound.copyAlong e := ⟨_, rfl⟩
    convert h v using 4
    rw [← solve_copy ((S.lineSpace R (γ.un S i) (γ.round a i)).reindex m) e, ← k, Marked.solve, Marked.solve]
    exact congrArg (fun A : Submodule R _ => rdim R A) (congrArg₂ _ (Submodule.ext fun _ => (mem_space ..).trans (and_iff_left (·.1.elim))) (iInf_congr fun j => by cases j <;> rfl))

end GaussianVarieties.Product
