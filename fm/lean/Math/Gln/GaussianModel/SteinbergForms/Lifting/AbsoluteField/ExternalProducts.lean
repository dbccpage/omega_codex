import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.ApproximateIsomorphism
import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.KunnethForFibres

noncomputable section

namespace SteinbergForms.Lifting.Field
open Finset GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass SteinbergForms.Cycle Function Topology MeasureTheory
open Filter hiding curry
open RankTwoForms (ValuedField)
open Lin.Map (mem_image mem_preimage image_le_iff)
open Maass.Reduction.ValuationRanks.Valuations (diag)

variable {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [NeZero n] {U V W : Set Site} {α β α' β' I : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
  [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β'] {x big : ℝ}

def CloseOn (U : Set Site) (ε : ℝ) (φ : K.Map α β) (ψ : K.Map β α) (X : K.Sub α) (Y : K.Sub β) : Prop := ∃ A B,
  ((On U X ∧ On U Y) ∧ (On U φ.graph ∧ On U ψ.graph) ∧ On U A ∧ On U B) ∧ exc X A ≤ ε ∧ exc Y B ≤ ε ∧ A ≤ X ∧ (∀ v ∈ X, φ v ∈ Y) ∧
    (∀ v ∈ A, φ v ∈ B ∧ ψ (φ v) = v) ∧ ∀ v ∈ B, ψ v ∈ A ∧ φ (ψ v) = v

namespace CloseOn
variable {φ : K.Map α β} {ψ : K.Map β α} {X : K.Sub α} {Y : K.Sub β} {ε δ : ℝ}

theorem of (o : On U X ∧ On U Y) (p : On U φ.graph ∧ On U ψ.graph) (maps : ∀ v ∈ X, φ v ∈ Y) (le : exc X (ψ.comp φ - 1).ker + exc Y (φ.image X) ≤ ε) :
    CloseOn U ε φ ψ X Y := by
  let A := X ⊓ (ψ.comp φ - 1).ker
  have a : On U A := Class.inf _ o.1 (((Class.HasMap.comp p.2 p.1).sub .one).preimage (Class.bot _))
  rw [show exc X (ψ.comp φ - 1).ker = exc X A by simp [A, excess_eq_rank_sub_rank_inf₂]] at le
  have e {v} (p : v ∈ A) : ψ (φ v) = v := by simpa [sub_eq_zero] using p.2
  refine ⟨A, φ.image A, ⟨o, p, a, Class.HasMap.image p.1 a⟩, le.trans' (by simp), ?_, inf_le_left, maps, fun v p => ⟨mem_image.2 ⟨v, p, rfl⟩, e p⟩, fun _ k => ?_⟩
  · grw [excess_triangle₄ _ (φ.image X), Lin.Map.excess_image_le₄]; linarith
  obtain ⟨v, p, rfl⟩ := mem_image.1 k
  rw [e p]; exact ⟨p, rfl⟩

variable (h : CloseOn U ε φ ψ X Y)
include h

theorem close : Close ε φ ψ X Y := let ⟨A, B, _, k⟩ := h; ⟨A, B, k⟩

theorem box {φ' : K.Map α' β'} {ψ' X' Y'} (k : CloseOn Uᶜ δ φ' ψ' X' Y') :
    Close (ε * Fintype.card β' + Fintype.card β * δ + ε * δ) (boxMap φ φ') (boxMap ψ ψ') (box X X') (box Y Y') := by
  obtain ⟨⟨A, B, ⟨h, s, o⟩, a, b, p⟩, A', B', ⟨k, t, o'⟩, a', b', q⟩ := And.intro h k
  have lim {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {X A : K.Sub α} {Y B : K.Sub β} {r s : ℝ} (a : exc X A ≤ ε) (b : exc Y B ≤ δ) (l : A ≤ X)
      (m : B ≤ Y) (o : On U X ∧ On U A) (o' : On Uᶜ Y ∧ On Uᶜ B) (x : rk A ≤ r) (y : rk B ≤ s) : exc (Field.box X Y) (Field.box A B) ≤ ε * s + r * δ + ε * δ := by
    have e (X : K.Sub α) (Y : K.Sub β) : Field.box X Y = X.tens Y := by ext; simp [mem_box]
    have := (exc_nonneg ..).trans a; have := (exc_nonneg ..).trans b; have := rk_nonneg A; have := rk_nonneg B; have := rk_nonneg Y
    rw [excess_of_le₂ ‹_›, sub_le_iff_le_add] at a b
    rw [excess_of_le₂ fun _ v => mem_box.2 ((mem_box.1 v).imp (l <| · ·) (m <| · ·)), e, e, Tensor.rk_tens o.1 o'.1, Tensor.rk_tens o.2 o'.2]
    grw [a, b, ← x, ← y]; linarith
  have small {α β : Type} [Fintype α] [Fintype β] {φ : K.Map α β} {ψ : K.Map β α} {A : K.Sub α} (h : ∀ v ∈ A, ψ (φ v) = v) : rk A ≤ Fintype.card β :=
    ((rk_mono fun v p => show v ∈ ψ.range from Lin.Map.mem_image.2 ⟨φ v, trivial, h v p⟩).trans (Lin.Map.rk_image_le ..)).trans (by simp)
  have maps {α β α' β' : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β'] {f : K.Map α β}
      {g : K.Map α' β'} {X Y X' Y'} (a : ∀ v ∈ X, f v ∈ Y) (b : ∀ v ∈ X', g v ∈ Y') (o : On U f.graph) (o' : On Uᶜ g.graph) (x : On U X) (y : On Uᶜ Y') v
      (m : v ∈ Field.box X X') : boxMap f g v ∈ Field.box Y Y' := by
    simp only [mem_box, boxMap_apply] at m ⊢
    exact ⟨fun q => a _ (apply_mem_off x o' m.1 q), apply_mem_off y (by rwa [compl_compl]) fun p => b _ (m.2 p)⟩
  have inv {α β α' β' : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β'] {f : K.Map α β}
      {f' : K.Map β α} {g : K.Map α' β'} {g' : K.Map β' α'} {X X'} (a : ∀ v ∈ X, f' (f v) = v) (b : ∀ v ∈ X', g' (g v) = v) (o : On U f.graph) (o' : On Uᶜ g'.graph) v
      (m : v ∈ Field.box X X') : boxMap f' g' (boxMap f g v) = v := funext fun z => by
    rw [mem_box] at m
    simp only [boxMap_apply, ← apply_comm o o', b _ (m.2 _), a _ (m.1 _)]
  exact ⟨_, _, lim a a' p.1 q.1 ⟨h.1, o.1⟩ ⟨k.1, o'.1⟩ (small (p.2.2.1 · · |>.2)) (small (q.2.2.1 · · |>.2)),
    lim b b' (fun v m => (p.2.2.2 v m).2 ▸ p.2.1 _ (p.1 (p.2.2.2 v m).1)) (fun v m => (q.2.2.2 v m).2 ▸ q.2.1 _ (q.1 (q.2.2.2 v m).1)) ⟨h.2, o.2⟩ ⟨k.2, o'.2⟩
      ((rk_mono le_top).trans (by simp)) ((rk_mono le_top).trans (by simp)),
    fun _ v => mem_box.2 ((mem_box.1 v).imp (p.1 <| · ·) (q.1 <| · ·)), maps p.2.1 q.2.1 s.1 t.1 h.1 k.2,
    fun v z => ⟨maps (p.2.2.1 · · |>.1) (q.2.2.1 · · |>.1) s.1 t.1 o.1 o'.2 v z, inv (p.2.2.1 · · |>.2) (q.2.2.1 · · |>.2) s.1 t.2 v z⟩,
    fun v z => ⟨maps (p.2.2.2 · · |>.1) (q.2.2.2 · · |>.1) s.2 t.2 o.2 o'.1 v z, inv (p.2.2.2 · · |>.2) (q.2.2.2 · · |>.2) s.2 t.1 v z⟩⟩

end CloseOn

theorem exists_regular_off {f : K.Map α β} (c : U.Countable) (o : On Uᶜ f.graph) : ∃ g : K.Map β α, On Uᶜ g.graph ∧ ∀ v, f (g (f v)) = f v := by
  obtain ⟨g, k⟩ := RankTwoForms.Prevaluation.exists_section (.of K) f.graph.relSymm
  have e : (f.comp g).comp f = f := DFunLike.ext _ _ fun v => by simpa using k (f v) v
  obtain ⟨π, a, b⟩ := exists_perm_off c o g.graph
  replace a : (perm π).onMap f = f := Lin.Map.graph_injective (by rwa [← Hom.map_graph])
  exact ⟨(perm π).onMap g, by rwa [← Hom.map_graph], fun v => by simpa [a] using congr((perm π).onMap $e v)⟩

open RankTwoForms.ValuedField in
theorem exists_packs {κ : Type} [Fintype κ] [DecidableEq κ] {A : Nets κ n} {σ τ : (κ → ℕ) → Type} [∀ a, Fintype (σ a)] [∀ a, DecidableEq (σ a)] [∀ a, Fintype (τ a)]
    (ρ : Action A.degrees τ (IntegralOperators K)) (u : ∀ a, Packing K (σ a) U) (e : ∀ a, τ a ≃ σ a) : ∃ R, Packs R ρ u e ∧ ∀ a b s, (R.act a b s).act (ball 0) ≤ ball 0 := by
  obtain ⟨f, eq, int⟩ : ∃ f : ∀ a b, A.B → K.Map (σ a) (σ b), (∀ a b s v, f a b s v = (u b).swap (matMap (ρ.act a b · · s) ((u a).swap v ∘ e a) ∘ (e b).symm)) ∧
      ∀ a b s, (f a b s).act (ball 0) ≤ ball 0 :=
    ⟨fun a b s => (u b).swap.comp <| .comp (.ofMat (.pull (e b).symm)) <| (matMap (ρ.act a b · · s)).comp <| .comp (.ofMat (.pull (e a))) (u a).swap,
      fun _ _ _ _ => by simp [-matMap_apply, comp_def], fun _ _ _ => by
        simp only [act_comp, act_ofMat, Packing.swap]; grw [matMap_le, map_ball_le, matMap_le, map_ball_le, matMap_le]⟩
  refine ⟨⟨f, fun _ _ => DFunLike.ext _ _ fun v => ?_, fun m k => DFunLike.ext _ _ fun v => ?_⟩, fun _ _ _ _ _ => by simp [eq, comp_assoc], int⟩
  · rw [Lin.Map.add_apply, eq, eq, eq, ← map_add]; congr 1; ext; simp [sum_add_distrib]
  simp only [Lin.Map.comp_apply, eq, Packing.swap_swap, comp_assoc, Equiv.symm_comp_self, comp_id, ← ρ.act_mul m k, ← matMap_comp]

namespace Frames

def IsScalar (X : Frames K n) : Prop := ∃ c : K.Map Unit Unit, On ∅ c.graph ∧ (∀ a, X.rep.act a a X.cut.ϖ = (diag _ c).comp (X.rep.act a a 1)) ∧
  ∃ δ > 0, ∀ (ι : Type) [Finite ι] (M : K.Mod ι), (diag ι c).act M ≤ RankTwoForms.ValuedField.Data.twist δ M

theorem nonempty_box {k : Lin} [Tensor k] [Complete k] [IsRich k] {c : SitedFieldEmbedding k K} (triv : IsTrivialValuationOn c) (q : ℚ →+* IntegralOperators K) {X : Bool → Frames K n} (h : ∀ c, (X c).IsScalar)
    (apart : Disjoint (X true).sites (X false).sites) : Nonempty (Box X) := by
  obtain ⟨u, d⟩ : ∃ u : ∀ c, (X c).Units, Disjoint (u true).factor.sites (u false).factor.sites := by
    obtain ⟨u, a, -⟩ := (X true).exists_units triv (X false).countable
    obtain ⟨v, b, -⟩ := (X false).exists_units triv u.factor.countable
    exact ⟨Bool.rec v u, (apart.union_left a).union_right b.symm⟩
  obtain ⟨R, packs, int⟩ := exists_packs (both u q d).action (fun _ => ((u true).get _).prod ((u false).get _) (d.mono le_sup_right le_sup_right)) (coords u q d)
  have pure {a b} {s : ∀ c, (X c).Y.B} (m : ∀ c, s c ∈ (X c).Y.nets.hom (curry a c) (curry b c)) v : R.act a b (Nets.pi.pure (X · |>.Y.nets) s) v =
      fun z => (X true).rep.act (curry a true) _ (s true) (fun p => (X false).rep.act (curry a false) _ (s false) (fun q => v (p, q)) z.2) z.1 := by
    obtain ⟨w, rfl⟩ := (Involutive.surjective (Packing.swap_swap (((u true).get _).prod ((u false).get _) (d.mono le_sup_right le_sup_right)))) v
    exact Involutive.injective (Packing.swap_swap _) (funext ((coords u q d b).surjective.forall.2 fun y =>
      (congrFun (packs a b _ (pure_mem_hom m) w) y).symm.trans (packs_pure u q d m w y)))
  refine ⟨R, { integral := fun _ => int .., small := fun i => ?_ }, fun m v p q => congrFun (pure m v) (p, q)⟩
  obtain ⟨c, o, eq, δ, pos, le⟩ := h i
  refine ⟨δ, pos, fun a M => .trans (le_of_eq ?_) (le ..)⟩
  rw [← ValuedField.act_comp]; congr 1
  have one := pure (a := a) (b := a) (s := 1) (X · |>.one_mem _)
  rw [map_one] at one
  refine DFunLike.ext _ _ fun v => (pure (s := Pi.mulSingle i (X i).cut.ϖ) (fun c => ?_) v).trans ?_
  · obtain rfl | z := eq_or_ne c i; exacts [by simpa using! (X c).cut.parts.pow_hom 1 _, by simpa [z] using (X c).one_mem _]
  rw [Lin.Map.comp_apply, one]
  cases i <;> ext z <;> simp [eq, Maass.Reduction.ValuationRanks.Valuations.diag]
  exact (apply_comm (g := (X true).rep.act (curry a true) (curry a true) 1) o (by simp)
    (fun _ p => (X false).rep.act (curry a false) (curry a false) 1 (fun q => v (p, q)) z.2) () z.1).symm

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {j : PartialFieldEmb F.const K} {𝒰 : Ultrafilter I}
  {e : G → ℝ} {X : Frames K n} {A B : K.Sub Unit} {D : SubField K}

theorem stable_frame (X : Frames K n) : X.rep.Stable X.frame := Rep.stable_iff.2 ⟨fun a b s m => image_le_iff.2 fun v _ => mem_preimage.2 (mem_image.2
  ⟨X.rep.act a b s v, trivial, by rw [← Lin.Map.comp_apply, ← X.rep.act_mul (X.one_mem b) m, one_mul]⟩), fun a v m => by simp [act_one m]⟩

theorem stable_mix {rel} (h : X.rep.Stable rel) (x : On X.sitesᶜ A) (y : On X.sitesᶜ B) : X.rep.Stable (X.mix rel A B) :=
  have k {Q} {A : K.Sub Unit} (h : X.rep.Stable Q) (o : On X.sitesᶜ A) : X.rep.Stable fun a => Q a ⊓ A.pow _ := Rep.stable_iff.2 ((Rep.stable_iff.1 h).imp
    (fun h a b s m => image_le_iff.2 fun v p => mem_preimage.2 ⟨h a b s m (mem_image.2 ⟨v, p.1, rfl⟩),
      Lin.Sub.mem_pow.2 (apply_mem_off o (by simpa using X.lies m) (v := fun _ => v) (Lin.Sub.mem_pow.1 p.2))⟩) fun h a => inf_le_of_left_le (h a))
  (k X.stable_frame x).sup (k h y)

theorem Box.stable {X : Bool → Frames K n} (R : Box X) {Y Z} (s : (X true).rep.Stable Y) (t : (X false).rep.Stable Z) (y : ∀ a, On (X false).sitesᶜ (Y a))
    (z : ∀ a, On (X true).sitesᶜ (Z a)) (o : ∀ c, On (X c).sitesᶜ A) : R.rep.Stable fun _ => box (Y _) (Z _) ⊓ A.pow _ := by
  rw [Rep.stable_iff] at s t ⊢
  refine ⟨fun a b r h => image_le_iff.2 fun v ⟨p, q⟩ => mem_preimage.2 ?_, fun a v m => ?_⟩
  · refine induction_pure (A := (X · |>.Y.nets)) true h ?_ (fun s t h k a b => by rw [R.rep.act_add h k]; exact add_mem a b) fun r h => ?_
    · rw [show R.rep.act a b 0 = 0 by simpa using R.rep.act_add (a := a) (b := b) (zero_mem _) (zero_mem _)]; exact zero_mem _
    have lies c := (compl_compl (X c).sites).symm ▸ (X c).lies (h c)
    replace p := mem_box.1 p
    simp only [Lin.Sub.mem_inf, mem_box, Lin.Sub.mem_pow, Prod.forall, R.act_pure h]
    exact ⟨⟨fun k => s.1 _ _ _ (h true) (mem_image.2 ⟨_, apply_mem_off (y _) (lies false) p.1 k, rfl⟩),
      apply_mem_off (z _) (lies true) fun k => t.1 _ _ _ (h false) (mem_image.2 ⟨_, p.2 k, rfl⟩)⟩, fun i k =>
        apply_mem_off (o true) (lies true) (v := fun _ => _) (fun i => apply_mem_off (o false) (lies false) (v := fun _ k => v (i, k)) (fun _ => Lin.Sub.mem_pow.1 q _) k) i⟩
  have p k := s.2 _ ((mem_box.1 m.1).1 k); have q k := t.2 _ ((mem_box.1 m.1).2 k)
  simp only [Lin.Map.mem_preimage, Lin.Sub.mem_bot, Lin.Map.sub_apply, sub_eq_zero] at p q ⊢
  exact funext fun z => (R.act_pure (s := 1) (X · |>.one_mem _) v z.1 z.2).trans (by simp [p, q])

end Frames
end SteinbergForms.Lifting.Field
