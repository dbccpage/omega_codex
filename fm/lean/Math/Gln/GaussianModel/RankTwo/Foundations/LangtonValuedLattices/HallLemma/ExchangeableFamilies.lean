import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Packing
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.LatticeBasis
import Gln.GaussianModel.MaassForms.RichFields.Hall.BidiagonalBlock

namespace RankTwoForms.ValuedField.Hall
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {E K : Lin} [Tensor E] [Tensor K] [ValuedField K] {α β : Type*} {ι κ : Type} [Finite ι] [Finite κ] {T R : Set Site} {t : ℝ}

theorem left_le_pow {Y : K.Mod ι} {C : K.Mod Unit} (l : Y ≤ C.pow ι) : Y.left κ ≤ C.pow _ := fun _ m => mem_pow.2 fun q => mem_pow.1 (l (mem_left.1 m q.2)) q.1

variable (E K) in
structure Frame where
  e : SitedFieldEmbedding E K
  (U W : Set Site)
  C : K.Sub Unit
  subset : W ⊆ U
  on_sites : On W C

def Frame.plain (e : SitedFieldEmbedding E K) (U : Set Site) : Frame E K := ⟨e, U, ∅, ⊤, Set.empty_subset _, Class.top _⟩

def Presented (φ : α → Frame E K) (V : α → K.Mod ι) : Prop := ∃ (μ : Type) (_ : Finite μ) (Ψ : E.Sub (μ ⊕ ι)),
  ∀ a, On (φ a).Wᶜ Ψ ∧ ∃ Y, (Lies (φ a).U Y ∧ Y ≤ (sub (φ a).C).pow μ) ∧ (sub ((φ a).e Ψ)).relImage Y = V a

namespace Presented
variable {φ : α → Frame E K} {V W : α → K.Mod ι}

theorem of_lies (h : ∀ a, Lies (φ a).U (V a)) (l : ∀ a, V a ≤ (sub (φ a).C).pow ι) : Presented φ V :=
  ⟨ι, inferInstance, ker (.fst - .snd), fun a => ⟨by in_class, _, ⟨h a, l a⟩, by ext; simp [Lin.Sub.Rel, sub_eq_zero]⟩⟩

theorem of_sub {G : E.Sub ι} (o : ∀ a, On (φ a).Wᶜ G) : Presented φ fun a => sub ((φ a).e G) :=
  ⟨ι, inferInstance, G.comap .snd, fun a => ⟨Class.comap _ (o a), ⊥, ⟨Class.bot _, bot_le⟩, by ext; simp [Lin.Sub.Rel]⟩⟩

theorem const {U} (V : K.Mod ι) : Presented (fun _ : α => .plain (.id K) U) fun _ => V :=
  let ⟨R, h⟩ := exists_image V; ⟨ι, inferInstance, R, fun _ => ⟨by simp [Frame.plain], _, ⟨lies_ball _ 0, by simp [Frame.plain]⟩, h⟩⟩

theorem comp (h : Presented φ V) (f : β → α) : Presented (fun b => φ (f b)) fun b => V (f b) := let ⟨μ, i, Ψ, h⟩ := h; ⟨μ, i, Ψ, fun _ => h _⟩

protected theorem comap (h : Presented φ V) (f : Mat κ ι) : Presented φ fun a => (V a).comap f :=
  let ⟨μ, i, Ψ, h⟩ := h; ⟨μ, i, Ψ.comap (.prod 1 f), fun a => ⟨Class.comap _ (h a).1, (h a).2.imp fun _ h => ⟨h.1, by ext; simp [← h.2, Lin.Sub.Rel]⟩⟩⟩

protected theorem map (h : Presented φ V) (f : Mat ι κ) : Presented φ fun a => (V a).map f :=
  let ⟨μ, i, Ψ, h⟩ := h
  ⟨μ, i, relComp (ker (f.comp .fst - .snd)) Ψ, fun a => ⟨Class.relComp _ (by in_class) (h a).1, (h a).2.imp fun _ h => ⟨h.1, by
    rw [Hom.map_relComp, Hom.map_relComp, relImage_relComp, h.2]; ext; simp [Lin.Sub.Rel, sub_eq_zero]⟩⟩⟩

protected theorem inf (h : Presented φ V) (k : Presented φ W) : Presented φ fun a => V a ⊓ W a := by
  obtain ⟨⟨μ, _, Ψ, h⟩, ν, _, Φ, k⟩ := And.intro h k
  refine ⟨μ ⊕ ν, inferInstance, Ψ.comap (.prod .fst 1) ⊓ Φ.comap (.prod .snd 1), fun a => ?_⟩
  obtain ⟨⟨_, Y, y, h⟩, _, Z, z, k⟩ := And.intro (h a) (k a)
  refine ⟨by in_class, Y.prod Z, ⟨Class.prod _ y.1 z.1, fun _ m =>
    mem_pow.2 (Sum.forall.2 ⟨mem_pow.1 (y.2 (mem_prod.1 m).1), mem_pow.1 (z.2 (mem_prod.1 m).2)⟩)⟩, ?_⟩
  ext; simp [← h, ← k, Lin.Sub.Rel]
  exact ⟨fun ⟨_, a, b⟩ => ⟨⟨_, a.1, b.1⟩, _, a.2, b.2⟩, fun ⟨⟨u, a⟩, v, b⟩ => ⟨Sum.elim u v, ⟨a.1, b.1⟩, a.2, b.2⟩⟩

protected theorem sup (h : Presented φ V) (k : Presented φ W) : Presented φ fun a => V a ⊔ W a := by
  convert ((h.comap .fst).inf (k.comap .snd)).map (.fst + .snd) using 2
  ext; simp [Lin.Sub.mem_sup]
  exact ⟨fun ⟨u, a, v, b, c⟩ => ⟨Sum.elim u v, ⟨a, b⟩, c⟩, fun ⟨_, a, c⟩ => ⟨_, a.1, _, a.2, c⟩⟩

protected theorem left (h : Presented φ V) : Presented φ fun a => (V a).left κ := by
  obtain ⟨μ, _, Ψ, h⟩ := h
  refine ⟨μ × κ, inferInstance, inter fun k : κ => Ψ.comap (.prod (.pull (·, k)) (.pull (·, k))), fun a => ?_⟩
  obtain ⟨o, Y, y, h⟩ := h a
  refine ⟨Class.inter _ fun _ => Class.comap _ o, Y.left κ, ⟨Class.left _ y.1, left_le_pow y.2⟩, ?_⟩
  ext; simp [← h, Lin.Sub.Rel]
  exact ⟨fun ⟨_, a, b⟩ k => ⟨_, a k, b k⟩, fun h => by choose u a b using h; exact ⟨fun q => u q.2 q.1, a, b⟩⟩

protected theorem tens (h : Presented φ V) {G : E.Sub κ} (o : ∀ a, On (φ a).Wᶜ G) : Presented φ fun a => (V a).tens (sub ((φ a).e G)) := by
  simpa [Lin.Sub.tens] using h.left.inf (of_sub (G := G.right ι) fun a => Class.right _ (o a))

protected theorem move (h : Presented φ V) {σ : Equiv.Perm Site} (f : ∀ a, ∀ s ∈ (φ a).U, σ s = s) : Presented φ fun a => move σ (V a) :=
  let ⟨μ, i, Ψ, h⟩ := h
  ⟨μ, i, perm σ Ψ, fun a => ⟨on_perm.2 (On.mono (h a).1 fun x n m => n (σ.injective (f a _ ((φ a).subset m)) ▸ m)),
    (h a).2.imp fun _ h => ⟨h.1, by simp [← h.2, Lies.fixed h.1.1 (f a)]⟩⟩⟩

end Presented

theorem len_relImage_near {R R' : K.Sub (ι ⊕ κ)} {Y : K.Mod ι} {C : K.Sub Unit} (h : 0 ≤ t) (y : Y ≤ (sub C).pow ι) (v : (sub R).relImage Y ≤ (sub C).pow κ)
    (i : Indep R C) (j : Indep R' C) : len ((sub R).relImage Y) ((sub R').relImage Y ⊔ twist t ((sub R).relImage Y)) ≤ t * (exc R R' * rk C) := by
  rw [relImage, len_map_sup_twist, ← excess_inf_pow₃ i j,
    show exc (R ⊓ C.pow _) (R' ⊓ C.pow _) = exc (R ⊓ C.pow _) R' by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_right, inf_right_comm]]
  have l : sub R' ⊓ (Y.comap .fst ⊓ sub R) ≤ ((sub R').relImage Y).comap .snd := fun x m => mem_comap.2 ⟨x, ⟨m.2.1, m.1⟩, rfl⟩
  have s : span (Y.comap .fst ⊓ sub R) ≤ R ⊓ C.pow _ := span_le_iff.2 fun x m => by
    have a := y (mem_comap.1 m.1); have b := v ⟨x, m, rfl⟩
    simp only [Hom.map_inf, Lax.map_pow]
    exact ⟨m.2, mem_pow.2 (Sum.forall.2 ⟨by simpa [mem_pow] using a, by simpa [mem_pow] using b⟩)⟩
  generalize Y.comap .fst ⊓ sub R = V at *
  refine (len_mono_right V (sup_le_sup_right l _) ⟨t, le_sup_right⟩).trans ?_
  have e : len V (sub R' ⊔ twist t V) = len (V ⊔ sub R') (twist t (V ⊔ sub R')) := by rw [Hom.map_sup, twist_sub, len_sup_of_le le_sup_right, sup_comm]
  rw [len_inf_sup_twist _ _ h, e, len_twist_eq_freeRk _ h, freeRk, Hom.map_sup, span_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (rk_mono (sup_le_sup_right s _)) (rk_mono (le_core_iff.2 le_sup_right))) h

theorem relImage_turn_le {Θ : K.Sub (Unit ⊕ Unit)} {Y : K.Mod ι} (p : IsPacking Θ) (c : Unimodular Θ) (R : K.Sub (ι ⊕ κ)) (a : Apart Y (sub Θ)) :
    (sub (turn Θ R)).relImage Y ≤ turn (sub Θ) ((sub R).relImage Y) := fun y m => by
  obtain ⟨x, b, m⟩ := mem_relImage.1 m
  rw [map_turn] at m
  obtain ⟨z, m, r⟩ := mem_turn.1 m
  exact mem_turn.2 ⟨z ∘ .inr, mem_relImage.2 ⟨z ∘ .inl, (mem_iff_of_packing p c (x := fun _ => z ∘ .inl) fun i => r (.inl i)).1 b (),
    by simpa [Lin.Sub.Rel] using m⟩, fun i => r (.inr i)⟩

theorem exists_exchange {k : SubField E} (h : k.Rich) (all : ⊤ ≤ old k) {α : β → Type*} {ι : β → Type} [∀ b, Finite (ι b)] {s : Set β} (φ : ∀ b, α b → Frame E K)
    (V : ∀ b, α b → K.Mod (ι b)) (θ ε : ∀ b, α b → ℝ) (cT : T.Countable) (cR : R.Countable)
    (f : (s.Finite ∧ ∀ b ∈ s, Presented (φ b) (V b) ∧ ∃ η > 0, ∀ a, θ b a * (η * rk (φ b a).C) ≤ ε b a) ∨ T = ∅) :
    ∃ (Θ : E.Sub (Unit ⊕ Unit)) (Q : Set Site) (σ : Equiv.Perm Site), Q.Countable ∧ Disjoint (T ∪ R) Q ∧ k Θ ∧ IsPacking Θ ∧ On (T ∪ Q) Θ ∧ σ ⁻¹' T ⊆ Q ∧
      (∀ x ∉ T ∪ Q, σ x = x) ∧ ∀ b ∈ s, ∀ a, 0 ≤ θ b a → 0 ≤ ε b a → Neutral k (φ b a).e → Disjoint (T ∪ Q) (φ b a).U → V b a ≤ (sub (φ b a).C).pow _ →
        Lies Qᶜ (V b a) → len (move σ (V b a)) (turn (sub ((φ b a).e Θ)) (V b a) ⊔ twist (θ b a) (move σ (V b a))) ≤ ε b a := by
  obtain ⟨f, tame⟩ | rfl := f
  · obtain ⟨σ, d, fix⟩ := Maass.Hall.exists_exchange cT cR
    obtain ⟨n, num, rfl⟩ := f.fin_embedding
    rw [Set.forall_mem_range] at tame
    choose pres η pos small using tame
    choose μ _ Ψ pres using pres
    obtain ⟨δ, pos, less⟩ := Pi.exists_forall_pos_add_lt (x := 0) pos
    obtain ⟨Θ, c, off, p, near⟩ := h.exists_swap_family (X := Ψ) (fun _ => all trivial) σ (R := R \ T) (cR.mono Set.sdiff_subset)
      (fun x _ => fix x (by grind)) pos
    obtain ⟨Q, l, cQ, o⟩ := On.exists_countable off
    replace fix : ∀ x ∉ T ∪ (Q \ T ∪ σ ⁻¹' T), σ x = x := fun x n => fix x fun m => n (m.imp_right .inr)
    refine ⟨Θ, Q \ T ∪ σ ⁻¹' T, σ, (cQ.mono Set.sdiff_subset).union (cT.preimage σ.injective), by sites, c, p, by sites,
      by simp, fix, Set.forall_mem_range.2 fun b a t _ u out v _ => ?_⟩
    obtain ⟨oΨ, Y, ⟨y, le⟩, eq⟩ := pres b a
    refine le_trans ?_ (small b a)
    generalize φ _ a = φ, V _ a = V at u out v oΨ y le eq ⊢
    obtain ⟨e, U, W, C, s, oC⟩ := φ
    dsimp only at *
    have f : ∀ x ∈ U, σ x = x := fun x m => fix x (out.notMem_of_mem_right m)
    have fC : perm σ C = C := On.fixed (On.mono oC s) f
    have : On Q (e Θ) := by simpa using o
    have i : Indep (e (Ψ b)) C := (On.indep_compl oC (by simpa)).symm
    have w : move σ V = (sub (perm σ (e (Ψ b)))).relImage Y := by simp [← eq, Lies.fixed y f]
    refine (len_mono_right _ (sup_le_sup_right (eq ▸ relImage_turn_le (p.hom e.toHom) (u.unimodular c) _ (by sites)) _) ⟨_, le_sup_right⟩).trans ?_
    rw [w]
    refine (len_relImage_near t le (by simpa [w, fC] using (move σ).mono v) (fC ▸ i.perm σ) (by unfold turn pack packAlong; sites)).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((excess_le_dist₂ ..).trans ?_) (rk_nonneg _)) t
    rw [← map_turn, ← e.map_perm, Emb.dist_eq, dist_comm]; exact (near b).le.trans (by simpa using (less b).le)
  · obtain ⟨Θ, p, c, off⟩ := h.ample.exists_packing Unit cR
    obtain ⟨Q, l, cQ, o⟩ := On.exists_countable off
    refine ⟨Θ, Q, 1, cQ, by sites, c, p, by sites, by simp, by simp, fun b _ a _ pos u _ _ v => ?_⟩
    have : On Q ((φ b a).e Θ) := by simpa using o
    exact (len_of_le (le_sup_of_le_left ((move_one _).trans (packed_left (p.hom (φ b a).e.toHom) (u.unimodular c)).symm).le)).trans_le pos

end RankTwoForms.ValuedField.Hall
