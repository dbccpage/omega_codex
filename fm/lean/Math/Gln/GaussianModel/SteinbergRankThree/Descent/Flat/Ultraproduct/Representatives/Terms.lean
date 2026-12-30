import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Translates
import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.Classes
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives

noncomputable section

namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter Topology

variable {G : HaarGroup}

structure Terms (B F : Base G) (𝓕 : Family F.V) where
  emb : PartialFieldEmb B.v.field (FieldUltrapower 𝓕.𝒰 F.Ω)
  lift {ι : Type} [Finite ι] {K' : B.Ω.Sub ι} : B.v.const K' → ∃ K : ℕ → F.Ω.Sub ι, (∀ n, F.v.const (K n)) ∧ emb K' = ulim 𝓕.𝒰 K
  limit {K : ℕ → F.Ω.Sub Unit} : (∀ n, F.v.const (K n)) → ∃ K', B.v.const K' ∧ emb K' = ulim 𝓕.𝒰 K
  frame {T'} : T' ∈ B.v.frames → ∃ T : ℕ → Frame F.Ω G F.P, (∀ n, T n ∈ F.v.frames) ∧ (∀ n, (T n).width = 𝓕.unit n * T'.width) ∧
    ∀ ψ, emb (T'.K B.v.pt ψ) = ulim 𝓕.𝒰 fun n => (T n).K F.v.pt (𝓕.unit n • ψ)

namespace Terms
variable {B F : Base G} {𝓕 : Family F.V} (σ : Terms B F 𝓕) {ι : Type} [Finite ι] {X Y : ℕ → Sys F.Ω} {X' Y' : Sys B.Ω}
  {N A : ℕ → F.Ω.Sub Unit} {N' A' : B.Ω.Sub Unit} {Λ : ℝ}

theorem emb_mem {A' : B.Ω.Sub ι} (a : B.v.field A') : SubField.uprod 𝓕.𝒰 (fun _ => F.v.field) (σ.emb A') := by
  refine PartialFieldEmb.mem_of_adjoin σ.emb (fun K c => ?_) (fun p => ?_) a
  · obtain ⟨K, k, e⟩ := σ.lift c
    exact ⟨K, inferInstance, fun n => F.v.const_le (k n), e.symm⟩
  · obtain ⟨T, m, -, e⟩ := σ.frame p.1.2
    exact ⟨_, inferInstance, fun n => F.v.field_K (m n) _, (e _).symm⟩

structure Lifts (A : ℕ → F.Ω.Sub Unit) (A' : B.Ω.Sub Unit) : Prop where
  terms : ∀ᶠ n in 𝓕.𝒰, F.v.field (A n)
  mem : B.v.field A'
  eq : σ.emb A' = ulim 𝓕.𝒰 A

theorem exists_lifts (a : B.v.field A') : ∃ A, σ.Lifts A A' := let ⟨A, _, m, e⟩ := σ.emb_mem a; ⟨A, .of_forall m, a, e.symm⟩

theorem lift_const (c : B.v.const N') : ∃ N, (∀ n, F.v.const (N n)) ∧ σ.Lifts N N' :=
  let ⟨N, m, e⟩ := σ.lift c; ⟨N, m, .of_forall fun n => F.v.const_le (m n), B.v.const_le c, e⟩

structure Rep (X : ℕ → Sys F.Ω) (X' : Sys B.Ω) : Prop where
  terms : 𝓕.Over X
  «over» : X'.Over B.V.const B.V.field
  lifts : ∃ N A N' A', σ.Lifts N N' ∧ σ.Lifts A A' ∧ (∀ᶠ n in 𝓕.𝒰, sys (N n) (A n) = X n) ∧ sys N' A' = X'

variable {σ}

namespace Lifts
variable (h : σ.Lifts N N')
include h

theorem tendsto (k : σ.Lifts A A') : Tendsto (fun n => exc (N n) (A n)) 𝓕.𝒰 (𝓝 (exc N' A')) := by
  rw [← σ.emb.exc_apply_apply h.mem k.mem, h.eq, k.eq]; exact tendsto_exc_ultralimit ..

theorem inf (k : σ.Lifts A A') : σ.Lifts (fun n => N n ⊓ A n) (N' ⊓ A') :=
  ⟨(h.1.and k.1).mono fun _ m => F.v.field.inf m.1 m.2, B.v.field.inf h.2 k.2, by rw [σ.emb.map_inf h.2 k.2, ultralimit_inf, h.3, k.3]⟩

theorem sup (k : σ.Lifts A A') : σ.Lifts (fun n => N n ⊔ A n) (N' ⊔ A') :=
  ⟨(h.1.and k.1).mono fun _ m => Class.sup _ m.1 m.2, Class.sup _ h.2 k.2, by rw [σ.emb.map_sup h.2 k.2, ultralimit_sup, h.3, k.3]⟩

theorem perm (g) : σ.Lifts (fun n => perm g (N n)) (perm g N') :=
  ⟨h.1.mono fun _ => F.v.field.perm_mem g, B.v.field.perm_mem g h.2, by rw [σ.emb.map_perm g h.2, ultralimit_perm, h.3]⟩

theorem act (g : G) : σ.Lifts (fun n => F.v.act g (N n)) (B.v.act g N') := by
  classical
  let τ := PartialFieldEmb.uprod 𝓕.𝒰 fun _ => F.v.act g
  have e : σ.emb (B.v.act g N') = τ (σ.emb N') := by
    refine PartialFieldEmb.ext_adjoin (σ.emb.comp (B.v.act g) fun _ _ _ => (Surface.Var.Map.act B.v g).field) (τ.comp σ.emb fun _ _ _ => σ.emb_mem)
      (fun K c => ?_) (fun p => ?_) h.mem <;> change σ.emb (B.v.act g _) = τ (σ.emb _)
    · obtain ⟨K, k, e⟩ := σ.lift c
      rw [B.v.act_const g c, e, PartialFieldEmb.uprod_ultralimit _ fun n => F.v.const_le (k n)]
      simp only [F.v.act_const g (k _)]
    · obtain ⟨T, m, -, e⟩ := σ.frame p.1.2
      rw [B.v.act_K g p.1.2, Frame.K_smul, e, e, PartialFieldEmb.uprod_ultralimit _ fun n => F.v.field_K (m n) _]
      simp only [F.v.act_K g (m _), Frame.K_smul]; congr! 3; ext; simp
  refine ⟨h.1.mono fun _ => (Surface.Var.Map.act F.v g).field, (Surface.Var.Map.act B.v g).field h.2, ?_⟩
  have c : ∀ᶠ n in 𝓕.𝒰, N n = if F.v.field (N n) then N n else ⊥ := h.1.mono fun _ m => by simp [m]
  rw [e, h.3, ultralimit_congr₄ c, PartialFieldEmb.uprod_ultralimit _ fun n => by split_ifs <;> simp [*]]
  exact ultralimit_congr₄ (c.mono fun _ e => congrArg _ e.symm)

theorem rep (k : σ.Lifts A A') (c : ∀ᶠ n in 𝓕.𝒰, F.v.const (N n)) (c' : B.v.const N') (p : 0 < exc N' A') :
    σ.Rep (fun n => sys (N n) (A n)) (sys N' A') :=
  ⟨(c.and (k.1.and ((h.tendsto k).eventually_const_lt p))).mono fun _ => Sys.over_sys.2, Sys.over_sys.2 ⟨c', k.2, p⟩, _, _, _, _, h, k, by simp, rfl⟩

end Lifts

variable (σ) in
theorem lifts_top : σ.Lifts (fun _ => ⊤) ⊤ := ⟨by simp, by simp, by simp⟩

variable (σ) in
theorem exists_rep (x : X'.Over B.V.const B.V.field) : ∃ X, σ.Rep X X' := by
  obtain ⟨N', A', rfl⟩ := X'.exists_rep
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 x
  obtain ⟨N, c, h⟩ := σ.lift_const n
  obtain ⟨A, k⟩ := σ.exists_lifts a
  exact ⟨_, h.rep k (.of_forall c) n p⟩

namespace Rep

theorem one : σ.Rep 1 1 := σ.lifts_top.rep (A := fun _ => ⊥) (A' := ⊥) ⟨by simp, by simp, by simp⟩ (by simp) (by simp) (by simp)

variable (h : σ.Rep X X')
include h

theorem mul (k : σ.Rep Y Y') : σ.Rep (X * Y) (X' * Y') := by
  refine ⟨h.1.mul k.1, h.2.mul k.2, ?_⟩
  obtain ⟨N, A, N', A', n, a, x, rfl⟩ := h.3
  obtain ⟨M, C, M', C', m, c, y, rfl⟩ := k.3
  have sites (N A : ℕ → F.Ω.Sub Unit) (N' A' : B.Ω.Sub Unit) : ∃ U : Set Site, U.Countable ∧ (∀ i, On U (N i)) ∧ (∀ i, On U (A i)) ∧ On U N' ∧ On U A' :=
    have ⟨_, a, n⟩ := HasLim.exists_on N
    have ⟨_, b, d⟩ := HasLim.exists_on A
    have ⟨_, c, k⟩ := Site.exists_large ((eventually_on N').and (eventually_on A'))
    ⟨_, (a.union b).union c, fun i => On.inl (On.inl (n i)), fun i => On.inl (On.inr (d i)), On.inr k.1, On.inr k.2⟩
  obtain ⟨U, u, n₁, a₁, n₂, a₂⟩ := sites N A N' A'
  obtain ⟨W, w, m₁, c₁, m₂, c₂⟩ := sites M C M' C'
  obtain ⟨g, off⟩ := Site.exists_disjoint w u
  have {Ω : Lin} [Tensor Ω] {N A M C : Ω.Sub Unit} (n : On U N) (a : On U A) (m : On W M) (c : On W C) :
      sys (N ⊓ perm g M) (A ⊔ perm g C) = sys N A * sys M C := by rw [← sys_mul_of_disjoint off n a (On.image m g) (On.image c g), sys_perm]
  exact ⟨_, _, _, _, n.inf (m.perm g), a.sup (c.perm g), 
    (x.and y).mono fun i e => (this (n₁ i) (a₁ i) (m₁ i) (c₁ i)).trans (congrArg₂ _ e.1 e.2), this n₂ a₂ m₂ c₂⟩

theorem pow : ∀ m : ℕ, σ.Rep (X ^ m) (X' ^ m)
  | 0 => by simpa using one
  | m + 1 => by simpa only [pow_succ] using (pow m).mul h

theorem act (g : G) : σ.Rep (F.v.shift (fun _ => g) X) (X'.map (B.v.act g).toPPoint) := by
  refine ⟨h.1.mono fun _ => (Surface.Var.Map.act F.v g).towerHom.over, (Surface.Var.Map.act B.v g).towerHom.over h.2, ?_⟩
  obtain ⟨N, A, N', A', n, a, e, rfl⟩ := h.3
  refine ⟨_, _, _, _, n.act g, a.act g, ?_, (Sys.map_sys (B.v.act g).toPPoint n.mem a.mem).symm⟩
  filter_upwards [e, n.1, a.1] with i e n a
  rw [Surface.Var.shift, ← e]; exact (Sys.map_sys (F.v.act g).toPPoint n a).symm

theorem tendsto (l : 0 ≤ Λ) : Tendsto (fun n => (X n).hull F.V.const Λ) 𝓕.𝒰 (𝓝 (X'.hull B.V.const Λ)) := by
  obtain ⟨x, x', N, A, N', A', n, a, e, rfl⟩ := h
  replace x := x.congr (e.mono fun _ => Eq.symm)
  refine Tendsto.congr' (EventuallyEq.fun_comp e (Sys.hull · F.V.const Λ)) ?_
  obtain ⟨c, -, p⟩ := Sys.over_sys.1 x'
  simp only [Function.comp_def, Sys.hull_sys]
  have cost {K K'} (k : σ.Lifts K K') := (n.tendsto k).add ((k.tendsto a).const_mul Λ)
  refine Tendsto.div (tendsto_order.2 ⟨fun b lt => ?_, fun b lt => ?_⟩) (n.tendsto a) p.ne'
  · have (i : ℕ) : ∃ K, F.v.const K ∧ (F.v.const (N i) → rawHull F.V.const Λ (N i) (A i) = exc (N i) K + Λ * exc K (A i)) := by
      by_cases c : F.v.const (N i)
      exacts [have m := isMinimiser c l (A i); ⟨_, m.mem, fun _ => m.eq⟩, ⟨⊥, by simp [c]⟩]
    choose K k e using this
    obtain ⟨K', k', q⟩ := σ.limit k
    filter_upwards [x, (cost ⟨.of_forall fun i => F.v.const_le (k i), B.v.const_le k', q⟩).eventually_const_lt (lt.trans_le (rawHull_le l k'))] with i x lt
    rwa [e i (Sys.over_sys.1 x).1]
  · have m := isMinimiser c l A'
    obtain ⟨K, k, q⟩ := σ.lift_const m.mem
    exact ((cost q).eventually_lt_const (m.eq ▸ lt)).mono fun i => (rawHull_le l (k i)).trans_lt

end Rep
end Terms
end SteinbergRankThree.Descent.Base
