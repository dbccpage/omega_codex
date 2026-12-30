import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.BlockImprovement
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.ExchangeableFamilies

noncomputable section
namespace RankTwoForms.ValuedField.Hall
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {E K : Lin} [Tensor E] [Tensor K] [ValuedField K] {κ : Type} [Finite κ] {k : SubField E} {T R : Set Site} {r δ η : ℝ}

theorem exists_larger [Complete E] (h : k.Rich) {G N : E.Sub κ} (g : k G) (n : k N) (l : G ≤ N) (lo : rk G ≤ r) (hi : r ≤ rk N) (cT : T.Countable)
    (cR : R.Countable) (o : On T G) (o' : On T N) : ∃ (C : E.Sub κ) (Q : Set Site), Q.Countable ∧ Disjoint R Q ∧ k C ∧ On (T ∪ Q) C ∧ G ≤ C ∧ C ≤ N ∧ rk C = r := by
  obtain ⟨C, c, a, b, e⟩ := h.exists_between g n l lo hi
  obtain ⟨σ, Q, f, q, -, d, x⟩ := exists_perm_fresh cT cR C
  exact ⟨_, Q, q, d, k.perm_mem σ c, x, On.fixed o f ▸ (perm σ).mono a, On.fixed o' f ▸ (perm σ).mono b, by simpa⟩

variable (E K κ) in
structure Family where
  ι : Type
  [finite : Finite ι]
  α : Type 1
  φ : α → Frame E K
  p : α → Pencil K ι κ

attribute [instance] Family.finite

structure Family.Tame (F : Family E K κ) : Prop where
  x : Presented F.φ fun a => (F.p a).X
  z : Presented F.φ fun a => (F.p a).Z
  j : Presented F.φ fun a => (F.p a).J
  error : ∃ η > 0, ∀ a, (F.p a).θ * (η * rk (F.φ a).C) ≤ (F.p a).ε

theorem Family.Tame.scale {F : Family E K κ} (h : F.Tame) (d : 0 < δ) : ∃ η > 0, ∀ a, (F.p a).θ * (η * rk (F.φ a).C) ≤ δ * (F.p a).ε :=
  let ⟨η, p, h⟩ := h.error; ⟨δ * η, mul_pos d p, fun a => by linear_combination δ * h a⟩

def Serves (k : SubField E) (s : Set (Family E K κ)) (T Q : Set Site) (r δ : ℝ) (G : E.Sub κ) : Prop :=
  ∀ F ∈ s, ∀ a, Neutral k (F.φ a).e → Disjoint (T ∪ Q) (F.φ a).U → (F.p a).X ≤ (sub (F.φ a).C).pow _ → (F.p a).Valid T Q r →
    (F.p a).Bound ((F.φ a).e G) δ

variable (K κ k) in
def Good (T : Set Site) (r δ : ℝ) : Prop := ∀ s : Set (Family E K κ), (s.Finite ∧ ∀ F ∈ s, F.Tame) ∨ T = ∅ → ∀ R : Set Site, R.Countable →
  ∃ (G : E.Sub κ) (Q : Set Site), Q.Countable ∧ Disjoint R Q ∧ k G ∧ On (T ∪ Q) G ∧ rk G ≤ r ∧ Serves k s T Q r δ G

theorem Good.mono (h : Good K κ k T r δ) (l : δ ≤ η) : Good K κ k T r η := fun s f R c =>
  let ⟨G, Q, q, d, g, o, e, b⟩ := h s f R c
  ⟨G, Q, q, d, g, o, e, fun F m a n u x v => le_trans (b F m a n u x v) (by have := len_nonneg (F.p a).X (F.p a).Z; gcongr)⟩

variable [Complete E] (rich : k.Rich)
include rich

theorem Good.exact (h : Good K κ k T r δ) (hi : r ≤ Nat.card κ) (cT : T.Countable) (s : Set (Family E K κ)) (f : (s.Finite ∧ ∀ F ∈ s, F.Tame) ∨ T = ∅)
    (cR : R.Countable) : ∃ (G : E.Sub κ) (Q : Set Site), Q.Countable ∧ Disjoint R Q ∧ k G ∧ On (T ∪ Q) G ∧ rk G = r ∧ Serves k s T Q r δ G := by
  obtain ⟨G, Q, q, d, g, o, e, b⟩ := h s f R cR
  obtain ⟨C, Q', q', d', c, o', l, -, e⟩ := exists_larger rich g k.top le_top e (by simpa) (cT.union q) cR o (Class.top _)
  refine ⟨C, Q ∪ Q', q.union q', by sites, c, by sites, e, fun F m a n u x v => le_trans (b F m a n (by sites) x (v.mono (by simp))) ?_⟩
  grw [len_mono_left (tens_mono le_rfl (sub.mono ((F.φ a).e.mono l))) _ (inf_le_left.trans_within v.within)]

variable (all : ⊤ ≤ old k)
include all

theorem Good.improve [Nonempty κ] (h : Good K κ k T r δ) (hi : r ≤ Nat.card κ) (cT : T.Countable) (d0 : 0 < δ) (d1 : δ ≤ 1) : Good K κ k T r (δ - δ ^ 2 / 2) := by
  intro s f R cR
  have n : (0 : ℝ) < Nat.card κ := Nat.cast_pos.2 Nat.card_pos
  obtain ⟨G, Q₁, c₁, e₁, k₁, o₁, r₁, b₁⟩ := h.exact rich hi cT s f cR
  have kernel {F : Family E K κ} (t : F.Tame) := ((t.x.comp (Subtype.val (p := fun a => Disjoint (T ∪ Q₁) (F.φ a).U))).tens
    fun a => On.compl o₁ (a.2.symm.mono_left (F.φ a).subset)).inf (t.j.comp _)
  obtain ⟨Θ, Q₂, σ, c₂, e₂, k₂, pΘ, o₂, off, fix, near⟩ := exists_exchange rich all (α := fun F : Family E K κ => {a // Disjoint (T ∪ Q₁) (F.φ a).U})
    (fun F a => F.φ a) (fun F a => (F.p a).X.tens (sub ((F.φ a).e G)) ⊓ (F.p a).J) (fun F a => (F.p a).θ) (fun F a => δ * (F.p a).ε) cT (cR.union c₁)
    (f.imp_left (.imp_right fun t F m => ⟨kernel (t F m), ((t F m).scale d0).imp fun _ h => ⟨h.1, fun _ => h.2 _⟩⟩))
  let next (F : Family E K κ) : Family E K κ :=
    ⟨_, {a : {a // Disjoint (T ∪ Q₁) (F.φ a).U} // Disjoint (T ∪ Q₂) (F.φ a).U}, (F.φ ·.1), fun a => (F.p a.1).next ((F.φ a.1).e G) σ⟩
  have tame {F : Family E K κ} (t : F.Tame) : (next F).Tame :=
    have z := (((kernel t).comp fun a : (next F).α => a.1).move fun a x m => fix x (a.2.notMem_of_mem_right m)).sup (t.z.left.comp _)
    ⟨t.x.left.comp _, z, z.left.sup ((t.j.left.comap _).comp _), (t.scale n).imp fun _ h => ⟨h.1, fun _ => h.2 _⟩⟩
  have c₀ := cR.union (cT.union (c₁.union c₂))
  obtain ⟨G', Q₃, c₃, e₃, k₃, o₃, r₃, b₃⟩ := h (next '' s) (f.imp_left fun t => ⟨t.1.image _, Set.forall_mem_image.2 fun F m => tame (t.2 F m)⟩) _ c₀
  obtain ⟨Φ, pΦ, k₄, o₄⟩ := rich.ample.exists_packing (κ ⊕ κ) (c₀.union c₃)
  obtain ⟨Q₄, e₄, c₄, o₄⟩ := On.exists_countable o₄
  clear f
  have oH : On (T ∪ (Q₁ ∪ Q₂ ∪ Q₃)) (block Θ G G') := block_mem _ (by sites) (by sites) (by sites)
  refine ⟨pack (packAlong κ Φ) (block Θ G G'), Q₁ ∪ Q₂ ∪ Q₃ ∪ Q₄, ((c₁.union c₂).union c₃).union c₄, by sites,
    Class.pack _ (Class.packAlong _ k₄) (block_mem _ k₂ k₁ k₃), Class.pack _ (Class.packAlong _ (by sites)) (by sites), ?_, fun F m a u d x v => ?_⟩
  · grw [pΦ.rk_packAlong (by sites), rk_block pΘ, Nat.card_sum, Nat.cast_add, div_le_iff₀ (by positivity)]; nlinarith
  have := v.step (G := (F.φ a).e G) (G' := (F.φ a).e G') cT d0 d1 (by simpa) (pΘ.hom (F.φ a).e.toHom) (pΦ.hom (F.φ a).e.toHom) (u.unimodular k₂) (u.unimodular k₄)
    (by simpa) (by simpa) (by simpa) (by simpa) (by sites) (by sites) (by sites) off fix (b₁ F m a u (by sites) x (v.mono (by sites)))
    (b₃ _ ⟨F, m, rfl⟩ ⟨⟨a, by sites⟩, show Disjoint _ (F.φ a).U by sites⟩ u (show Disjoint _ (F.φ a).U by sites) (left_le_pow x))
    (near F m ⟨a, by sites⟩ v.depth (mul_nonneg d0.le v.pos) u (show Disjoint _ (F.φ a).U by sites) (inf_le_left.trans (inf_le_left.trans (left_le_pow x))))
  simpa [block] using this

theorem good (lo : 0 ≤ r) (hi : r ≤ Nat.card κ) (cT : T.Countable) (d : 0 < δ) : Good K κ k T r δ := by
  have start {η} (l : (Nat.card κ : ℝ) ≤ η * Nat.card κ) : Good K κ k T r η := fun s _ R _ =>
    ⟨⊥, ∅, by simp, by simp, k.toClass.bot, Class.bot _, by rwa [rk_bot], fun F _ a _ _ _ v => by
      generalize F.p a = p at *
      have h := v.above _ le_rfl .rfl (by sites [v.x])
      grw [len_self, len_mono_right _ v.ker (Within.left ⟨_, v.kills⟩), len_left _ _ ⟨_, v.kills⟩] at h
      unfold Pencil.Bound
      linarith [v.pos, len_nonneg (p.X.tens (sub ((F.φ a).e ⊥))) p.J, mul_le_mul_of_nonneg_right l (len_nonneg p.X p.Z)]⟩
  cases isEmpty_or_nonempty κ
  · exact start (by simp)
  have key (m : ℕ) : ∃ η ≤ 1, Good K κ k T r η ∧ (η ≤ δ ∨ η ≤ 1 - m * (δ ^ 2 / 2)) := by
    induction m with
    | zero => exact ⟨1, le_rfl, start (by simp), by simp⟩
    | succ m ih =>
      obtain ⟨η, l, g, h⟩ := ih
      obtain s | s := le_or_gt η δ
      exacts [⟨η, l, g, .inl s⟩, ⟨_, by nlinarith, g.improve rich all hi cT (d.trans s) l, .inr (by push_cast; nlinarith [h.resolve_left s.not_ge])⟩]
  obtain ⟨m, l⟩ := exists_nat_ge (1 / (δ ^ 2 / 2))
  obtain ⟨η, -, g, h⟩ := key m
  exact g.mono (h.elim id fun _ => by linarith [(div_le_iff₀ (by positivity)).1 l])

end RankTwoForms.ValuedField.Hall
