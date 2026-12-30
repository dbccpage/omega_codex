import Gln.GaussianModel.Varieties.Product.Projection
import Gln.GaussianModel.Varieties.Product.Syzygy
import Gln.GaussianModel.Varieties.CycleClasses.SubspaceGap
import Gln.GaussianModel.Varieties.Relation.OmegaAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
namespace GaussianVarieties.Product
open GaussianCohomology GaussianFoundations.Laurent Filter Topology TensorProduct Function Marked GaussianVarieties.Class
open Omega (rows)
open Fintype (card)

variable {S T : Blocks} {F F' R κ α ν I J : Type} [OpField F] [Algebra Qbar F] [OpField F'] [OpField R] [Algebra Qbar R] [Fintype κ] [Fintype α] [Fintype ν] [DecidableEq κ] [DecidableEq α]

theorem tendsto_of_approx {l : Filter I} {k : Filter J} [l.NeBot] {f : J → ℝ} {g : I → J → ℝ} {c : I → ℝ} {x} (a : ∀ s, Tendsto (g s) k (𝓝 (c s))) (b : Tendsto c l (𝓝 x))
    (h : Tendsto (fun p => f p.2 - g p.1 p.2) (l.curry k) (𝓝 0)) : Tendsto f k (𝓝 x) := by
  replace h := h.add (tendsto_curry a b)
  simp only [sub_add_cancel, zero_add] at h
  exact fun _ m => (Eventually.exists (f := l) (h m)).choose_spec

theorem map_pi {V V' : Type} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] (f : V →ₗ[R] V') (A : I → Submodule R V) :
    (Submodule.pi .univ A).map (f.compLeft I) = .pi .univ fun i => (A i).map f := SetLike.coe_injective (Set.piMap_image_univ_pi (fun _ => ⇑f) (A ·))

theorem sum_zero : Blocks.Mark.sum (.zero : S.Mark) (.zero : T.Mark) = .zero := funext (Sum.rec (fun _ => rfl) fun _ => rfl)

theorem tendsto_zero {l : Filter I} {f : I → ℝ} (C : ℝ) (p : ∀ i, 0 ≤ f i) (h : ∀ ε > 0, ∀ᶠ i in l, f i ≤ C * ε) : Tendsto f l (𝓝 0) :=
  tendsto_order.2 ⟨fun _ l => .of_forall (l.trans_le <| p ·), fun _ p => have ⟨η, p, l⟩ := exists_pos_mul_lt p C; (h η p).mono fun _ h => h.trans_lt l⟩

namespace Projection
variable (p : Projection S T) (ε : κ × α ≃ ν)

def cross (B : Problem S F κ) (N : Problem T F α) : Problem T F ν :=
  .image2 (fun w a => (p.mark w.1, fun x => if (ε.symm x).2 = a then w.2 (ε.symm x).1 else 0)) B .univ ∪
    .image2 (fun w k => (w.1, fun x => if (ε.symm x).1 = k then w.2 (ε.symm x).2 else 0)) N .univ

theorem map_cross {φ : F → F'} (h : φ 0 = 0) (B N) : (p.cross ε B N).map φ = p.cross ε (B.map φ) (N.map φ) := by
  simp only [cross, Problem.map, Set.image_union, Set.image_image2, Set.image2_image_left, Prod.map, comp_def, apply_ite φ, h, id]

theorem cross_range (m : I → _) (c : I → κ → F) (m' : J → _) (c' : J → α → F) : p.cross ε (.range fun k => (m k, c k)) (.range fun k => (m' k, c' k)) = .range fun k : I × α ⊕ J × κ =>
    (k.elim (p.mark <| m ·.1) (m' ·.1), fun x => k.elim (fun k => if (ε.symm x).2 = k.2 then c k.1 (ε.symm x).1 else 0) fun k => if (ε.symm x).1 = k.2 then c' k.1 (ε.symm x).2 else 0) := by
  ext; simp [cross]

theorem finite_cross {B : Problem S F κ} {N : Problem T F α} (a : B.Finite) (b : N.Finite) : (p.cross ε B N).Finite := (a.image2 _ Set.finite_univ).union (b.image2 _ Set.finite_univ)

theorem countable_cross {B : Problem S F κ} {N : Problem T F α} (a : B.Countable) (b : N.Countable) : (p.cross ε B N).Countable :=
  (a.image2 Set.countable_univ _).union (b.image2 Set.countable_univ _)

theorem mem_cross {n} (pos : 0 < n) {B : Problem S R κ} {N v} : v ∈ sols (T.units n) (p.cross ε B N) ↔ v ∘ ε ∈ p.meet (sols (S.units n) B) (sols (T.units n) N) := by
  have A (m) (x : R ⊗[Qbar] T.Ring) : x ∈ ((((p.mark m).ideal (T.units n)).map T.reduce).restrictScalars Qbar).baseChange R ↔
      ∀ c, onto R R (p.slice c) x ∈ (((m.ideal (S.units n)).map S.reduce).restrictScalars Qbar).baseChange R :=
    (mem_tens (R := R)).trans ((forall_congr' fun _ => p.mem_mark pos).trans (forall_comm.trans (forall_congr' fun _ => .trans (by simp only [left_over]; rfl) (mem_tens (R := R)).symm)))
  have C (c x) (r : R) : onto R R (p.slice c) (x * r ⊗ₜ 1) = onto R R (p.slice c) x * r ⊗ₜ 1 := x.inductionOn (by simp) (by simp +contextual [add_mul])
  simp only [mem_meet, mem_sols, cross, Set.mem_union, or_imp, forall_and, Set.forall_mem_image2, ← ε.sum_comp, ε.symm_apply_apply, ite_tmul, mul_ite, mul_zero, A, column_apply, comp_apply]
  refine .and ?_ ?_
  · simp only [Fintype.sum_prod_type, Fintype.sum_ite_eq', map_sum, C]; tauto
  · simp only [Fintype.sum_prod_type_right, Fintype.sum_ite_eq']; tauto

theorem excess_cross₂ {n} (pos : 0 < n) {b k} (h : p.Spanned b k) (θ θ' : R →ₐ[Qbar] R) {B B' : Problem S R κ} {N N' : Problem T R α} (a : B.Finite) (a' : B'.Finite) (c : N.Finite) (c' : N'.Finite) :
    exc ((p.cross ε (B.map θ) (N.map θ')).sol (T.units n) b) ((p.cross ε (B'.map θ) (N'.map θ')).sol (T.units n) b) ≤
      card α * k * exc (B.sol (S.units n) (b ∘ p.index)) (B'.sol (S.units n) (b ∘ p.index)) + card κ * exc (N.sol (T.units n) b) (N'.sol (T.units n) b) := by
  rw [← Omega.excess_solutions_eq_excess_sol θ a a', ← Omega.excess_solutions_eq_excess_sol θ' c c']
  refine .trans ?_ h.excess_meet_le
  simp only [solutions_eq]
  refine (excess_mono₄ (A := (p.cross ε (B.map θ) (N.map θ')).sol (T.units n) b) le_rfl (B := (p.cross ε (B.map θ) (N.map θ')).sol (T.units n) b ⊓
    (p.meet (sols (S.units n) (B'.map θ)) (sols (T.units n) (N'.map θ'))).comap (.funLeft R _ ε)) (by exact fun v m => ⟨m.1.1, (p.mem_cross ε pos).2 m.2⟩)).trans ?_
  rw [excess_inf_self₃, ← excess_map_eq_excess_comap]
  exact excess_mono₄ (by rintro _ ⟨v, m, rfl⟩; exact ⟨fun _ t => m.1 _ t, (p.mem_cross ε pos).1 m.2⟩) le_rfl

variable (γ : Germs F R)

theorem round_index (a : T.ι → ℝ) (i) : γ.round a i ∘ p.index = γ.round (a ∘ p.index) i := funext fun k => by simp [Germs.round, Blocks.units, p.moving]

theorem exists_spanned (a : T.ι → ℝ) : ∃ C ≥ (0 : ℝ), ∀ i, ∃ k, p.Spanned (γ.round a i) k ∧ k * S.volume (γ.n i) ≤ C * T.volume (γ.n i) :=
  (p.finite a).imp fun _ => .imp_right fun h i => (h _ (γ.pos i)).imp fun _ ⟨t, l, h⟩ => ⟨⟨t, h⟩, by rwa [S.cast_volume, T.cast_volume]⟩

variable {γ} [Algebra Qbar F'] {γ' : Germs F' R} (ψ : γ.Hom γ')

theorem round_hom (a : S.ι → ℝ) (i) : γ.round a (ψ.index i) = γ'.round a i := by unfold Germs.round Germs.un; rw [ψ.n_eq]

set_option maxHeartbeats 600000 in
theorem tendsto_cross {B : Problem S F κ} {N : Problem T _ α} {P Q} (hP : γ.Lifts B P) (hQ : γ'.Lifts N Q) [Fintype I] {φ} {d : I → _} (t : Problem.Tame φ d) :
    Tendsto (fun i => γ'.scaled φ (p.cross ε ((P (ψ.index i)).map evens) ((Q i).map odds)) i) γ'.filter (𝓝 (γ'.limit φ (p.cross ε ((B.map ψ.emb).map evens) (N.map odds)))) := by
  classical
  let V (s : Finset B × Finset N) (i) := p.cross ε (Problem.map evens (.range fun k : s.1 => (k.1.1.1, fun a => γ.lift (k.1.1.2 a) (ψ.index i))))
    (Problem.map odds (.range fun k : s.2 => (k.1.1.1, fun a => γ'.lift (k.1.1.2 a) i)))
  let W (i) := p.cross ε ((P (ψ.index i)).map evens) ((Q i).map odds)
  let E (a i) (V W : Problem T R ν) := exc (V.sol (γ'.un T i) (γ'.round a i)) (W.sol (γ'.un T i) (γ'.round a i)) / T.volume (γ'.n i)
  have null (a) : Tendsto (fun q : _ × ℕ => E a q.2 (W q.2) (V q.1 q.2) + E a q.2 (V q.1 q.2) (W q.2)) ((atTop ×ˢ atTop).curry γ'.filter) (𝓝 0) := by
    obtain ⟨C, -, h⟩ := p.exists_spanned γ' a
    refine tendsto_zero (2 * (card α * C + card κ)) (fun _ => by apply add_nonneg <;> exact div_nonneg excess_nonneg₅ (Nat.cast_nonneg _)) fun η pos =>
      ((Germs.Lifts.near (m := fun k : B => k.1.1) (c := (·.1.2)) (by simpa using hP) (fun _ _ => γ.is_lift _) (a ∘ p.index) pos).prod_mk
        (Germs.Lifts.near (m := fun k : N => k.1.1) (c := (·.1.2)) (by simpa using hQ) (fun _ _ => γ'.is_lift _) a pos)).mono fun s k => ((ψ.tendsto.eventually k.1).and k.2).mono fun i k => ?_
    obtain ⟨n, sp, l⟩ := h i
    rw [round_hom, Germs.un, ← ψ.n_eq, ← p.round_index] at k
    rw [Set.mem_ofPred_eq, mul_assoc, two_mul]
    have {B B' : Problem S R κ} {N N' : Problem T R α} (f : B.Finite) (f' : B'.Finite) (g : N.Finite) (g' : N'.Finite) (x : exc (B.sol (γ'.un S i) (γ'.round a i ∘ p.index)) (B'.sol (γ'.un S i) (γ'.round a i ∘ p.index)) ≤ η * S.volume (γ'.n i))
        (y : exc (N.sol (γ'.un T i) (γ'.round a i)) (N'.sol (γ'.un T i) (γ'.round a i)) ≤ η * T.volume (γ'.n i)) := (div_le_iff₀ (a := (card α * C + card κ) * η) (γ'.volume_pos T i)).2 <|
      (p.excess_cross₂ ε (γ'.pos i) sp (halved R).left (halved R).right f f' g g').trans <|
        (add_le_add (mul_le_mul_of_nonneg_left x (by positivity)) (mul_le_mul_of_nonneg_left y (by positivity))).trans (by linear_combination card α * η * l)
    exact add_le_add (this (hP.finite _) (Set.finite_range _) (hQ.finite i) (Set.finite_range _) k.1.1 k.2.1) (this (Set.finite_range _) (hP.finite _) (Set.finite_range _) (hQ.finite i) k.1.2 k.2.2)
  let U (s : Finset B × Finset N) := p.cross ε (.range fun k : s.1 => (k.1.1.1, fun a => evens (ψ.emb (k.1.1.2 a)))) (.range fun k : s.2 => (k.1.1.1, fun a => odds (k.1.1.2 a)))
  have sub (s) : U s ⊆ p.cross ε ((B.map ψ.emb).map evens) (N.map odds) := by
    refine Set.union_subset_union (Set.image2_subset_right ?_) (Set.image2_subset_right ?_) <;> rintro _ ⟨k, rfl⟩
    exacts [⟨_, ⟨k.1.1, k.1.2, rfl⟩, rfl⟩, ⟨k.1.1, k.1.2, rfl⟩]
  replace null := tendsto_finsetSum .univ fun k _ => null (d k)
  rw [Finset.sum_const_zero] at null
  refine tendsto_of_approx (l := atTop ×ˢ atTop) (g := fun s i => γ'.scaled φ (V s i) i) (c := fun s => γ'.limit φ (U s)) (fun s => ?_)
    (γ'.tendsto_limit_of_subset t sub ?_) (squeeze_zero_norm (fun q => ?_) null)
  · simp only [V, U, Problem.map_range, cross_range]
    refine γ'.tendsto_limit t _ _ _ ?_
    rintro (k | k) x <;> dsimp only [Sum.elim] <;> split_ifs
    exacts [mk_copyAlong _ _ _ |>.trans ((congrArg _ (ψ.mk_lift _)).trans (map_copyAlong γ'.emb.toOpHom ..).symm), Germs.HasGerm.zero, (γ'.is_lift _).copy _, Germs.HasGerm.zero]
  · rintro _ (⟨_, ⟨_, ⟨w, m, rfl⟩, rfl⟩, a, t, rfl⟩ | ⟨_, ⟨w, m, rfl⟩, a, t, rfl⟩)
    · exact ((eventually_ge_atTop ({⟨w, m⟩} : Finset B)).prod_inl _).mono fun s h => .inl ⟨_, ⟨⟨_, Finset.singleton_subset_iff.1 h⟩, rfl⟩, a, t, rfl⟩
    · exact ((eventually_ge_atTop ({⟨w, m⟩} : Finset N)).prod_inr _).mono fun s h => .inr ⟨_, ⟨⟨_, Finset.singleton_subset_iff.1 h⟩, rfl⟩, a, t, rfl⟩
  have this (V W) : |γ'.scaled φ (V ∪ W) q.2 - γ'.scaled φ V q.2| ≤ ∑ k, E (d k) q.2 V W := by
    simp only [E, γ'.excess_sol_eq_scaled_sub_mul_volume, mul_div_cancel_right₀ _ (γ'.volume_pos T _).ne', Germs.scaled, ← sub_div, ← Finset.sum_div, abs_div, abs_of_pos (γ'.vol_pos T _)]
    exact div_le_div_of_nonneg_right (abs_sub_comm (φ V _) _ ▸ t.sub_le _ Set.subset_union_left) (γ'.vol_pos ..).le
  rw [Finset.sum_add_distrib]
  exact (dist_triangle_left (α := ℝ) ..).trans (add_le_add (this ..) (Set.union_comm .. ▸ this ..))

end Projection
end GaussianVarieties.Product
