import Gln.GaussianModel.Varieties.Relation.TwistedTest
import Gln.GaussianModel.Varieties.Relation.JetLowerBound
import Gln.GaussianModel.Varieties.Relation.GenericJetBasis
import Gln.GaussianModel.Varieties.Relation.ToricResolution

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked MulOpposite TensorProduct
open RamanujanBound (IsHard copyAlong)
variable {S : Blocks} {F R J α β : Type} [OpField F] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

namespace Omega

theorem sol_translate {y : Marked F F S.Mark F} (z : y.mark .zero = ⊥) (Q : Set (_ × (α → F))) (G : Option J → F) : y.sol (Omega.translate Q G).conds =
    markedSolutionSubmodule (y.top ⊓ (y.act (op (G none))).ker) (y.act <| op ·) (fun k => (y.mark k.1).comap (y.act (op (k.2.elim 1 (G ·))))) Q := by
  ext; simp only [mem_conds, mem_markedSolutionSubmodule, Omega.translate, Set.mem_union, or_imp, forall_and, Problem.ker, Set.forall_mem_range, Set.forall_mem_image]
  simp [z, Matrix.diagonal_apply, apply_ite op, apply_ite y.act, DFunLike.ite_apply, forall_and, and_assoc, -Prod.forall]

omit [OpField F] [DecidableEq α] in
theorem markedSolutionSubmodule_union [OpField R] {V : Type} [AddCommGroup V] [Module R V] (top : Submodule R V) (act mark) (A B : Set (J × (α → F))) :
    markedSolutionSubmodule top act mark (A ∪ B) = markedSolutionSubmodule top act mark A ⊓ markedSolutionSubmodule top act mark B := by rw [markedSolutionSubmodule, iInf_union, inf_inf_distrib_left]; rfl

omit [DecidableEq α] in
theorem excess_pi_baseChange_le [OpField R] [Algebra Qbar R] {A : Submodule R (BivariateModule S R α)} [FinDim R A] {I D : Submodule Qbar _} [Module.Finite Qbar D] (h : ∀ z ∈ A, ∀ a l, slice l (z a) ∈ I ⊔ D) :
    exc A (.pi .univ fun _ => I.baseChange R) ≤ Fintype.card α * Module.finrank Qbar D := by
  rw [← Submodule.ker_mkQ (I.baseChange R), ← LinearMap.ker_compLeft, exc_ker_eq_rdim_map]
  refine (realModuleDim_mono (B := .pi .univ fun _ : α => (D.baseChange R).map (I.baseChange R).mkQ) ?_).trans (by grw [Marked.rdim_submodule_pi_eq_sum, realDim_map_le₂, rdim_baseChange_eq_finrank]; simp)
  rintro _ ⟨z, m, rfl⟩ a _; exact (Submodule.comap_map_mkQ ..).ge ((baseChange_sup ..).le (mem_baseChange.2 (h z m a)))

theorem mem_twoSided {n} (pos : 0 < n) {c : ℝ} (h : c ≤ 0) (k m z) : z ∈ twoSided (S.units n) (corner S c k) m :=
  have := axes_mem_corner pos (v := 0) k (Nat.ceil_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _))).le
  Ideal.mem_sup_left (Ideal.mem_of_dvd _ (a := Algebra.TensorProduct.includeLeft (S := Qbar) (S.reduce (S.axes Qbar 0 0))) (by simp [Blocks.axes, ← Algebra.TensorProduct.one_def])
    (Ideal.mem_map_of_mem _ this))

theorem twoSided_mono {n} {m m' k : S.Mark} (h : ideal n m ≤ ideal n m') : twoSided (S.units n) m k ≤ twoSided (S.units n) m' k := sup_le_sup_right (Ideal.map_mono h) _

variable (W : Problem S F α) (s : ℕ × ℝ)

abbrev Sided (β : Type) := (S.Mark × Option (needed W s)) × (β → F)

def needed.corner (k : S.ι) : needed W s := ⟨Omega.corner S (s.1 - s.2) k, .inr k, rfl⟩

def frozen : Set (Sided W s α) := .range fun w : W => ((.zero, some (needed.of W s (.inr w))), w.1.2)

def vanishing : Set (Sided W s α) := .range fun p : S.ι × α => ((corner S s.1 p.1, none), Pi.single p.2 1)

def diagonal : Set (Sided W s α) := .range fun p : S.Spot × α => ((p.1.dual s.2, some (needed.of W s (.inl p))), Pi.single p.2 1)

def crossed : Set (Sided W s α) := (.range fun w : W => ((w.1.1, none), w.1.2)) ∪ .range fun p : S.ι × α => ((.zero, some (needed.corner W s p.1)), Pi.single p.2 1)

end Omega

namespace Germs
open Omega
variable [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] {γ : Germs F R} {W V : Problem S F α} {a N : ℕ} {δ w : ℝ} {b : S.ι → ℝ} {G : Option (needed W (a, δ)) → F}
  {e : GaussianFoundations.Site ↪ GaussianFoundations.Site} (model : γ.Models (·.1) (fun _ => a) N G) (apart : ∀ w ∈ W, ∀ a, Lies (Set.range e)ᶜ (w.2 a, γ.lift (w.2 a)))
  (count : W.Countable) (big : ∀ i, Module.finrank Qbar (S.sections (γ.round (fun _ => a) i)) ≤ N * S.volume (γ.n i)) (d : δ ∈ Set.Ioc 0 1)

section
variable [IsHard (lin F)] [γ.HasSections] (γ)
omit [IsHard (lin R)]

theorem dim_le_card {U : Problem S F Unit} (x : W.Countable) (y : U.Countable) (pos : ∀ k, 0 < b k) (h : ∀ u ∈ U, ∀ k, (u.1, Pi.single k (u.2 ())) ∈ W) :
    γ.dim W b ≤ Fintype.card α * γ.dim U b := by
  obtain ⟨c, p, y, -, e⟩ := γ.exists_dim_model ((x.image Prod.fst).union (y.image Prod.fst)) pos
  grw [e W fun w m => .inr (.inl ⟨w, m, rfl⟩), e U fun w m => .inr (.inr ⟨w, m, rfl⟩), realModuleDim_mono (A := y.sol W.conds) (B := .pi .univ fun _ => (y.sol U.conds).map (.proj ()))
    fun r m k _ => ⟨fun _ => r k, ?_, rfl⟩, Marked.rdim_submodule_pi_eq_sum, realDim_map_le₂]
  · simp; linarith
  rw [SetLike.mem_coe, mem_conds]; rw [mem_conds] at m
  exact ⟨fun _ => m.1 k, fun u t => by have := m.2 _ (h u t k); rw [form_apply, Finset.sum_eq_single k (by simp +contextual) (by simp)] at this; simpa using this⟩

theorem dim_graph_le {A B I : Set (_ × (α → F))} {G : Option J → F} (ca : A.Countable) (cb : B.Countable) (ci : I.Countable) (cv : V.Countable) (pos : ∀ k, 0 < b k)
    (h : ∀ y : Marked F F S.Mark F, y.mark .zero = ⊥ → y.sol V.conds ≤ y.sol (Omega.translate B G).conds) :
    γ.dim (Omega.translate A G) b + γ.dim V b - γ.dim (graph (Omega.translate A G) V (Omega.translate I G)) b ≤
      γ.dim (Omega.translate A G) b + γ.dim (Omega.translate B G) b - γ.dim (Omega.translate (graph A B I) G) b := by
  obtain ⟨c, p, y, z, e⟩ := γ.exists_dim_model ((cv.image Prod.fst).union (((ca.union cb).union ci).image (·.1.1))) pos
  have one {Q} (s : Q ⊆ A ∪ B ∪ I) : ∀ w ∈ Omega.translate Q G, w.1 = .zero ∨ w.1 ∈ Prod.fst '' V ∪ (·.1.1) '' (A ∪ B ∪ I) := by
    rintro _ (⟨_, rfl⟩ | ⟨q, m, rfl⟩); exacts [.inl rfl, .inr (.inr ⟨q, s m, rfl⟩)]
  rw [e _ (one (Q := A) (by grind)), e _ (one (Q := B) (by grind)), e V (by grind), e (graph _ _ _), e (Omega.translate _ _), sol_eq_markedSolutionSubmodule _ (graph _ _ _), sol_translate z (graph _ _ _),
    realDim_graph (by simp), realDim_graph (by simp)]
  · rw [← sol_eq_markedSolutionSubmodule, ← sol_eq_markedSolutionSubmodule, ← sol_eq_markedSolutionSubmodule, ← sol_translate z, ← sol_translate z, ← sol_translate z]
    linear_combination c * excess_mono₄ (sup_le_sup_left (h y z) (y.sol (Omega.translate A G).conds)) (le_refl (y.sol (Omega.translate I G).conds))
  · rintro _ (⟨_, rfl⟩ | ⟨_, (⟨q, m, rfl⟩ | ⟨q, m, rfl⟩) | ⟨q, m, rfl⟩, rfl⟩) <;> first | exact .inl rfl | exact .inr (.inr ⟨q, by grind, rfl⟩)
  · rintro _ ((⟨q, m, rfl⟩ | ⟨q, m, rfl⟩) | ⟨q, m, rfl⟩); exacts [one (by grind) q m, .inr (.inl ⟨q, m, rfl⟩), one (by grind) q m]

end

variable (γ b) in
abbrev sided (Q : Set (Sided W (a, δ) β)) (i : ℕ) := square (γ.round (fun _ => a) i) (γ.n i) (·.1) (S.sections (γ.round b i)) (γ.rise i) Q

omit [DecidableEq α] [DecidableEq β] [Fintype α] [IsHard (lin R)] in
theorem mem_sided {Q : Set (Sided W (a, δ) β)} {i z} (h : z ∈ γ.sided b Q i) (m j f) (k : ((m, j), f) ∈ Q) {m'} (e : j.elim .zero (·.1) = m') :
    ∑ a, z a * γ.rise i (f a) ⊗ₜ 1 ∈ ((twoSided (γ.un S i) m m').restrictScalars Qbar).baseChange R := by subst e; have := (mem_markedSolutionSubmodule.1 h).2 _ k; exact this

omit [IsHard (lin R)] in
theorem entry_mem {Q : Set (Sided W (a, δ) α)} {i z} (h : z ∈ γ.sided b Q i) (m j k) (c : ((m, j), Pi.single k 1) ∈ Q) {m'} (e : j.elim .zero (·.1) = m') :
    z k ∈ ((twoSided (γ.un S i) m m').restrictScalars Qbar).baseChange R := by
  convert mem_sided h _ _ _ c e using 1; rw [Finset.sum_eq_single k] <;> simp +contextual [← Algebra.TensorProduct.one_def]

omit [DecidableEq α] [IsHard (lin R)] in
theorem sided_union (A B t : Set (Sided W (a, δ) α)) (i) : rdim R (γ.sided b (A ∩ t) i) - rdim R (γ.sided b ((A ∪ B) ∩ t) i) = exc (γ.sided b (A ∩ t) i) (γ.sided b (B ∩ t) i) :=
  congrArg (fun P : Submodule R (BivariateModule S R α) => _ - rdim R P) ((congrArg (γ.sided b · i) (Set.union_inter_distrib_right A B t)).trans (markedSolutionSubmodule_union ..))

attribute [local irreducible] twoSided Blocks.thick Submodule.baseChange

include model apart count big

theorem tendsto_sided {T : Type} {l : Filter T} {Q : Set (Sided W (a, δ) β)} {P : T → Set _} (fin : ∀ t, (P t).Finite) (sub : ∀ t, P t ⊆ Q) (all : ∀ q ∈ Q, ∀ᶠ t in l, q ∈ P t)
    (good : ∀ q ∈ Q, ∀ k, q.2 k = 0 ∨ q.2 k = 1 ∨ ∃ w ∈ W, ∃ j, q.2 k = w.2 j) (b) :
    Tendsto (fun k : T × ℕ => rdim R (γ.sided b (P k.1) k.2) / S.volume (γ.n k.2) ^ 2) (l.curry γ.filter) (𝓝 (N * γ.dim (Omega.translate Q (copyAlong e <| G ·)) b)) := by
  have := count.to_subtype
  have : Countable (needed W (a, δ)) := (Set.countable_range _).to_subtype
  refine tendsto_nhds.2 fun O o m => ((γ.tendsto_dim_of_subset (V := fun t => Omega.translate (P t) (copyAlong e <| G ·)) (l := l)
    (fun t => Set.union_subset_union_right _ (Set.image_mono (sub t))) (fun _ => Or.rec (fun m => .of_forall fun _ => .inl m) fun ⟨q, m, e⟩ =>
      (all q m).mono fun _ m => .inr ⟨q, m, e⟩) b).const_mul (N : ℝ) |>.eventually (o.mem_nhds m)).mono fun t m => tendsto_square model big (fin t) (fun i q m k x => ?_) b (o.mem_nhds m)
  unfold rise; split_ifs with p r; exacts [.zero_right _, .one_right _, let ⟨w, m, j, h⟩ := ((good q (sub t m) k).resolve_left p).resolve_left r
    Apart.commute ⟨_, RamanujanBound.lies_copyAlong e x, h ▸ (lies_prod.1 (apart w m j)).2.apply i⟩]

theorem tendsto_graph {A B : Set (Sided W (a, δ) α)} (x : A ∪ B ⊆ frozen W _ ∪ vanishing W _ ∪ diagonal W _ ∪ crossed W _) (b) :
    letI T {β : Type} [Fintype β] [DecidableEq β] (P : Finset (Sided W (a, δ) α) → Set (Sided W (a, δ) β)) (Q) :=
      Tendsto (fun k : _ × ℕ => rdim R (γ.sided b (P k.1) k.2) / S.volume (γ.n k.2) ^ 2) (atTop.curry γ.filter) (𝓝 (N * γ.dim (Omega.translate (α := β) Q (copyAlong e <| G ·)) b))
    T (A ∩ ·) A ∧ T (fun t => graph (A ∩ t) (B ∩ t) (diagonal W _ ∩ t)) (graph A B (diagonal W _)) := by
  have fin (A : Set (Sided W (a, δ) α)) (t : Finset (Sided W (a, δ) α)) := t.finite_toSet.inter_of_right A
  have all (A : Set (Sided W (a, δ) α)) (q) (m : q ∈ A) : ∀ᶠ t : Finset (Sided W (a, δ) α) in atTop, q ∈ A ∩ t := (eventually_ge_atTop {q}).mono fun _ l => ⟨m, by simpa using l⟩
  have unit (j k : α) {p} : (Pi.single j 1 : α → F) k = 0 ∨ (Pi.single j 1 : α → F) k = 1 ∨ p := by by_cases e : k = j <;> simp [e]
  have good : ∀ q ∈ frozen W (a, δ) ∪ vanishing W _ ∪ diagonal W _ ∪ crossed W _, ∀ k, q.2 k = 0 ∨ q.2 k = 1 ∨ ∃ w ∈ W, ∃ j, q.2 k = w.2 j := by
    rintro _ (((⟨w, rfl⟩ | ⟨w, rfl⟩) | ⟨w, rfl⟩) | ⟨w, rfl⟩ | ⟨w, rfl⟩) k <;> first | exact .inr (.inr ⟨w.1, w.2, k, rfl⟩) | exact unit w.2 k
  refine ⟨tendsto_sided model apart count big (fin A) (by simp) (all A) (fun q m => good q (x (.inl m))) b, tendsto_sided model apart count big (P := fun t : Finset (Sided W (a, δ) α) => graph (A ∩ t) (B ∩ t) (diagonal W _ ∩ t))
    (fun t => (((fin ..).image _).union ((fin ..).image _)).union ((fin ..).image _)) (fun t => by unfold graph; gcongr <;> simp) ?_ ?_ b⟩ <;>
    rintro _ ((⟨q, m, rfl⟩ | ⟨q, m, rfl⟩) | ⟨q, m, rfl⟩)
  exacts [(all _ q m).mono fun _ m => .inl (.inl ⟨q, m, rfl⟩), (all _ q m).mono fun _ m => .inl (.inr ⟨q, m, rfl⟩), (all _ q m).mono fun _ m => .inr ⟨q, m, rfl⟩,
    Sum.rec (good q (x (.inl m))) fun _ => .inl rfl, Sum.rec (fun _ => .inl rfl) (good q (x (.inr m))), Sum.rec (good q (.inl (.inr m))) (good q (.inl (.inr m)))]

include d

set_option maxHeartbeats 500000 in
theorem Upper.dim_le {c} (h : γ.Upper V a c b w δ) (sub : V ⊆ W) (fin : V.Finite) {A B : Set (Sided W (a, δ) α)}
    (cases : c = 0 ∧ A = frozen W _ ∧ B = A ∨ c = a ∧ A = frozen W _ ∪ vanishing W _ ∧ B = crossed W _) :
    letI D {β : Type} [Fintype β] [DecidableEq β] (Q) := N * γ.dim (Omega.translate (α := β) Q (copyAlong e <| G ·)) (b · + c)
    D A - D (A ∪ diagonal W _) ≤ S.jetRank δ * w ∧ D A + D B - D (graph A B (diagonal W _)) ≤ S.jetRank δ * w := by
  classical
  have : ((atTop : Filter (Finset (Sided W (a, δ) α))).curry γ.filter.1).NeBot := ⟨fun h => (Eventually.exists (f := atTop) (h.le (mem_bot (s := ∅)))).elim fun _ h => γ.filter.empty_notMem h⟩
  have within : frozen W _ ⊆ A := by grind
  have key : ∀ᶠ k : Finset (Sided W (a, δ) α) × ℕ in atTop.curry γ.filter, exc (γ.sided (b · + c) (A ∩ k.1) k.2 ⊔ γ.sided (b · + c) (B ∩ k.1) k.2) (γ.sided (b · + c) (diagonal W (a, δ) ∩ k.1) k.2) /
      S.volume (γ.n k.2) ^ 2 ≤ (size S (γ.pos k.2) d).rank / S.volume (γ.n k.2) * w := by
    have mem (q : Sided W (a, δ) α) : ∀ᶠ t : Finset (Sided W (a, δ) α) in atTop, q ∈ t := (eventually_ge_atTop {q}).mono (by simp)
    refine eventually_curry_iff.2 ?_
    filter_upwards [(eventually_all_finite fin).2 fun v _ => eventually_all.2 fun m : v ∈ W =>
      (mem ((.zero, some (needed.of W _ (.inr ⟨v, m⟩))), v.2)).and (mem ((v.1, none), v.2)), eventually_all.2 fun p : S.ι × α =>
      (mem ((corner S a p.1, none), Pi.single p.2 1)).and (mem ((.zero, some (needed.corner W _ p.1)), Pi.single p.2 1))] with t x y
    filter_upwards [h d] with i h
    have vol := γ.volume_pos S i
    have single (z : BivariateModule S R α) (k) : ∑ j, LinearMap.mulRight R (γ.rise i ((Pi.single k 1 : α → F) j) ⊗ₜ 1) (z j) = z k := by
      rw [Finset.sum_eq_single k] <;> simp +contextual [← Algebra.TensorProduct.one_def]
    rw [div_le_iff₀ (by positivity)]
    refine .trans (b := exc _ (.pi .univ fun _ => ((S.thick (γ.n i) δ).restrictScalars Qbar).baseChange R)) (sub_le_sub_left (realModuleDim_mono (le_inf inf_le_left fun z m => ?_)) _)
      (le_of_le_of_eq (b := (size S (γ.pos i) d).rank * (w * S.volume (γ.n i))) ?_ (by field_simp))
    · refine mem_markedSolutionSubmodule.2 ⟨fun k => (sup_le inf_le_left inf_le_left : _ ≤ Submodule.pi .univ _) m.1 k trivial, ?_⟩
      rintro _ ⟨⟨p, rfl⟩, -⟩
      rw [single]; exact mem_baseChange.2 fun l => ((room_spec S).2.2.1 δ d).symm.le _ p.1 (mem_baseChange.1 (m.2 p.2 trivial) l)
    have left (z) (m : z ∈ γ.sided (b · + c) (A ∩ t) i) : Side (c - δ) (V.map (γ.rise i)) z (twoSided (γ.un S i)) := by
      refine ⟨Set.forall_mem_image.2 fun v k => mem_sided m .zero (some (needed.of W _ (.inr ⟨v, sub k⟩))) v.2 ⟨within ⟨⟨v, sub k⟩, rfl⟩, (x v k (sub k)).1⟩ rfl,
        fun j k => mem_baseChange.2 fun l => ?_⟩
      obtain ⟨rfl, -⟩ | ⟨rfl, rfl, -⟩ := cases
      · exact mem_twoSided (γ.pos i) (c := (0 : ℕ) - δ) (by simp [d.1.le]) ..
      have := entry_mem m (corner S c j) none k ⟨.inr ⟨(j, k), rfl⟩, (y (j, k)).1⟩ (m' := .zero) rfl
      exact twoSided_mono (corner_le (c := c) (c' := c - δ) (γ.pos i) (by gcongr; linarith [d.1])) (mem_baseChange.1 this l)
    obtain ⟨-, -, rfl⟩ | ⟨rfl, -, rfl⟩ := cases
    · have := h _ ⊥ (sup_le inf_le_left bot_le) left (by simp [Side]); rwa [sup_idem, ← sup_bot_eq (γ.sided ..)]
    · exact h _ _ (sup_le inf_le_left inf_le_left) left fun z m => ⟨Set.forall_mem_image.2 fun v k => mem_sided m v.1 none v.2 ⟨.inl ⟨⟨v, sub k⟩, rfl⟩, (x v k (sub k)).2⟩ rfl,
        fun j k => entry_mem m .zero (some (needed.corner W _ j)) k ⟨.inr ⟨(j, k), rfl⟩, (y (j, k)).2⟩ rfl⟩
  have lim (A B x) := tendsto_graph (A := A) (B := B) model apart count big x (b · + c)
  have rank := ((tendsto_rank (S := S) γ.pos γ.tendsto d).mul_const w).comp (Filter.tendsto_snd.mono_left (curry_le_prod (l := (atTop : Filter (Finset (Sided W (a, δ) α))))))
  obtain ⟨x, y⟩ := lim A B (by grind)
  refine ⟨le_of_tendsto_of_tendsto (x.sub (lim _ ∅ (by grind)).1) rank (key.mono fun k => le_trans ?_),
    le_of_tendsto_of_tendsto ((x.add (lim B ∅ (by grind)).1).sub y) rank (key.mono fun k => le_of_eq_of_le ?_)⟩ <;> dsimp only
  · rw [← sub_div, sided_union]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact excess_mono₄ (A := γ.sided (b · + c) (A ∩ k.1) k.2 ⊔ γ.sided (b · + c) (B ∩ k.1) k.2) (fun _ => Submodule.mem_sup_left) le_rfl
  · rw [← add_div, ← sub_div, realDim_graph (by simp), sub_sub_cancel]

set_option maxHeartbeats 500000 in
theorem Lower.le_dim (h : γ.Lower W a b w δ) (ha : S.room ≤ a) (hb : ∀ k, S.room ≤ b k + a) : letI A := frozen W (a, δ) ∪ vanishing W _
    S.jetRank δ * w ≤ N * γ.dim (Omega.translate A (copyAlong e <| G ·)) (b · + a) - N * γ.dim (Omega.translate (A ∪ diagonal W _) (copyAlong e <| G ·)) (b · + a) := by
  classical
  have : ((atTop : Filter (Finset (Sided W (a, δ) α))).curry γ.filter.1).NeBot := ⟨fun h => (Eventually.exists (f := atTop) (h.le (mem_bot (s := ∅)))).elim fun _ h => γ.filter.empty_notMem h⟩
  have lim (A) (x) := (tendsto_graph (A := A) (B := ∅) model apart count big x (b · + a)).1
  refine le_of_forall_pos_le_add fun ε pos => le_of_tendsto_of_tendsto (((tendsto_rank γ.pos γ.tendsto d).mul_const w).comp (Filter.tendsto_snd.mono_left curry_le_prod))
    (((lim (frozen W _ ∪ vanishing W _) (by grind)).sub (lim (frozen W _ ∪ vanishing W _ ∪ diagonal W _) (by grind))).add_const ε) (eventually_curry_iff.2 ?_)
  obtain ⟨η, p, lt⟩ := exists_pos_mul_lt pos (Fintype.card α)
  obtain ⟨B, ia, ib⟩ := ((γ.exists_Icc (S := S) fun _ => Nat.cast_le.2 ha).and (γ.exists_Icc hb)).exists
  obtain ⟨s, near⟩ := ((room_spec S).2.2.1 δ d).symm.near B p
  filter_upwards [eventually_ge_atTop ((s ×ˢ .univ).image fun p : S.Spot × α => ((p.1.dual δ, some (needed.of W (a, δ) (.inl p))), Pi.single p.2 1))] with t sub
  filter_upwards [h d (W ∩ (fun q : Sided W (a, δ) α => (q.1.2.elim .zero (·.1), q.2)) '' t) (by simp) ((t.finite_toSet.image _).inter_of_right _), γ.tendsto.eventually near] with i h near
  obtain ⟨D, _, small, near⟩ := near _ (ib i) _ (ia i)
  have vol := γ.volume_pos S i
  have single (z : BivariateModule S R α) (k) : ∑ j, LinearMap.mulRight R (γ.rise i ((Pi.single k 1 : α → F) j) ⊗ₜ 1) (z j) = z k := by
    rw [Finset.sum_eq_single k] <;> simp +contextual [← Algebra.TensorProduct.one_def]
  specialize h (γ.sided (b · + a) ((frozen W (a, δ) ∪ vanishing W _) ∩ t) i) fun z top side => mem_markedSolutionSubmodule.2 ⟨top, by
    rintro _ ⟨⟨v, rfl⟩ | ⟨p, rfl⟩, m⟩
    · have := side.1 (v.1.1, γ.rise i ∘ v.1.2) ⟨v, ⟨v.2, _, m, rfl⟩, rfl⟩; exact this
    · rw [single]; exact side.2 p.1 p.2⟩
  have thick := excess_pi_baseChange_le (A := γ.sided (b · + a) (diagonal W (a, δ) ∩ t) i) (I := (S.thick (γ.n i) δ).restrictScalars Qbar) (D := D) fun z m k l =>
    near _ (mem_baseChange.1 ((mem_markedSolutionSubmodule.1 m).1 k) l) fun p s => mem_baseChange.1 (entry_mem m (p.dual δ) (some (needed.of W _ (.inl (p, k)))) k
      ⟨⟨(p, k), rfl⟩, sub (Finset.mem_image.2 ⟨(p, k), by simpa, rfl⟩)⟩ (m' := p.mark) rfl) l
  grw [small, ← mul_assoc _ η, lt.le] at thick
  replace h := h.trans ((excess_triangle₅ _).trans (add_le_add_right thick _))
  dsimp only [Function.comp]
  rw [← sub_div, sided_union, div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
  exact le_of_eq_of_le (by field_simp) h

end Germs
end GaussianVarieties
