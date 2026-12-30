import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Packing

noncomputable section
namespace RankTwoForms.ValuedField.Hall
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {X : K.Mod ι} {J : K.Mod (ι × κ)} {T Q R : Set Site} {r c δ η : ℝ}

def exchange (ι κ : Type) : (ι × κ) × κ ≃ (ι × κ) × κ := ⟨fun q => ((q.1.1, q.2), q.1.2), fun q => ((q.1.1, q.2), q.1.2), fun _ => rfl, fun _ => rfl⟩

def copies (J : K.Mod (ι × κ)) : K.Mod ((ι × κ) × κ) := (J.left κ).reindex (exchange ι κ)

@[simp] theorem mem_copies {x} : x ∈ copies J ↔ ∀ k, (fun q => x ((q.1, k), q.2)) ∈ J := by simp [copies, exchange]

theorem copies_left (X : K.Mod ι) : copies (X.left κ) = (X.left κ).left κ := by ext; simpa using forall_comm

theorem within_copies (w : X.left κ ≲ J) : (X.left κ).left κ ≲ copies J := copies_left (κ := κ) X ▸ w.left.reindex _

section
variable {L : Lin} (Θ : L.Sub (Unit ⊕ Unit)) (G G' : L.Sub κ)

def shift (κ : Type) : Mat ((κ ⊕ κ) × κ ⊕ κ × κ) (κ × (κ ⊕ κ)) := .of (fun x q => q.2.elim (fun m => x (.inl (.inl q.1, m)))
  fun m => x (.inl (.inr m, q.1)) + x (.inr (q.1, m))) fun _ _ ⟨_, m⟩ => by cases m <;> simp

def block : L.Sub (κ × (κ ⊕ κ)) :=
  (((G.comap .fst ⊓ inter fun k : κ => Θ.comap (.prod (.pull fun _ => k) (.pull fun _ => k))).left κ).prod (G'.left κ)).map (shift κ)

variable {Θ G G'}

theorem block_mem (P : Class L) (a : P Θ) (b : P G) (c : P G') : P (block Θ G G') :=
  P.map (P.prod (P.left (P.inf (P.comap b) (P.inter fun _ => P.comap a))) (P.left c))

theorem rk_block [Ranked L] (p : IsPacking Θ) : rk (block Θ G G') ≤ Nat.card κ * (rk G + rk G') := by
  grw [block, rk_map_le, rk_prod, rk_left, rk_left, ← mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add_left ((rk_map_eq (f := .fst) fun x m z => ?_).ge.trans (rk_mono (map_le_iff.2 inf_le_left))) _) (by positivity)
  simp [funext_iff] at m z
  ext (k | k)
  exacts [z k, congrFun ((p.packs.zero_iff (m.2 k)).1 (funext fun _ => z k)) ()]

end

theorem len_block {Θ : K.Sub (Unit ⊕ Unit)} (p : IsPacking Θ) (c : Unimodular Θ) (G G' : K.Sub κ) (a : Apart X (sub Θ)) (w : X.left κ ≲ J) :
    Nat.card κ * len (X.tens (sub G)) J + len ((turn (sub Θ) (X.tens (sub G) ⊓ J)).left κ ⊔ (X.left κ).tens (sub G')) (copies J) ≤
      len ((X.tens (sub (block Θ G G'))).reindex (Equiv.prodAssoc ..).symm) (J.left _) := by
  let f₁ : Mat ((ι × κ) × (κ ⊕ κ)) ((ι × κ) × κ) := .pull fun q => (q.1, .inl q.2)
  let f₂ : Mat ((ι × κ) × (κ ⊕ κ)) ((ι × κ) × κ) := .pull fun q => ((q.1.1, q.2), .inr q.1.2)
  set A := reindex (Equiv.prodAssoc ..).symm (X.tens (sub (block Θ G G'))) with e
  have key {u v z} (hu : u ∈ (X.tens (sub G)).left κ) (hv : ∀ q, Sum.elim (fun _ => u q) (fun _ => v q) ∈ sub Θ) (hz : z ∈ (X.left κ).tens (sub G')) :
      ∃ x ∈ A, f₁.app x = u ∧ f₂.app x = v + z := by
    simp only [mem_left, mem_tens] at hu hz
    refine ⟨fun q => q.2.elim (fun m => u (q.1, m)) fun m => (v + z) ((q.1.1, m), q.1.2), mem_reindex.2 (mem_tens.2 ⟨?_, fun i => ?_⟩),
      by simp [f₁], by ext; simp [f₂]⟩
    · rintro ⟨k, m | m⟩
      exacts [(hu m).1 k, add_mem ((mem_iff_of_packing p c (x := fun _ i => u ((i, m), k)) fun i => hv ((i, m), k)).2 fun _ => (hu k).1 m) (hz.1 k m)]
    · rw [block, Hom.map_map]
      refine ⟨Sum.elim (fun q => q.1.elim (fun k => u ((i, k), q.2)) fun k => v ((i, k), q.2)) fun q => z ((i, q.2), q.1), ?_, by ext ⟨k, m | m⟩ <;> simp [shift]⟩
      simp [hv, (hu _).2, hz.2]
  have l : A ≲ J.left _ := LE.le.trans_within (fun x m => mem_left.2 fun s => mem_left.2 fun k => (mem_tens.1 (mem_reindex.1 m)).1 (k, s)) w.left
  clear_value A; clear e
  have j : J.left (κ ⊕ κ) = (J.left κ).comap f₁ ⊓ (copies J).comap f₂ := by ext; simp [f₁, f₂]
  rw [j] at l ⊢
  have w₁ : A.map f₁ ≲ J.left κ := map_within_iff.2 (l.trans_le inf_le_left)
  have w₂ : (A ⊓ (J.left κ).comap f₁).map f₂ ≲ copies J := map_within_iff.2 (l.mono inf_le_left inf_le_right)
  rw [len_inf_eq _ _ _ l, ← len_map _ _ _ w₁, ← len_map _ _ _ w₂, ← len_left _ _ (show X.tens (sub G) ≲ J from inf_le_left.trans_within w)]
  refine add_le_add (len_mono_left (fun u m => ?_) _ w₁) (len_mono_left (fun y m => ?_) _ w₂)
  · choose v hv using fun q => ((p.hom sub).packs.source fun _ => u q).2
      (by simp [← Hom.map_packBase, show packBase Θ = ⊤ from rk_eq_card.1 (by simp [p.rk_base])])
    exact (key (v := (v · ())) m hv (zero_mem _)).imp fun _ h => ⟨h.1, h.2.1⟩
  · obtain ⟨v, n, z, hz, rfl⟩ := mem_sup.1 m
    choose u hu hv using fun k => mem_turn.1 (mem_left.1 n k)
    obtain ⟨x, m, a, b⟩ := key (u := fun q => u q.2 q.1) (mem_left.2 fun k => (hu k).1) (fun q => hv q.2 q.1) hz
    exact ⟨x, ⟨m, mem_comap.2 (a ▸ mem_left.2 fun k => (hu k).2)⟩, b⟩

def Above (T : Set Site) (r : ℝ) (X : K.Mod ι) (J : K.Mod (ι × κ)) (c : ℝ) : Prop := ∀ Y ≤ X, X ≲ Y → Lies Tᶜ Y → c ≤ r * len X Y + len (Y.left κ) J

theorem Above.copies [Nonempty κ] (h : Above T r X J c) (cT : T.Countable) (w : X.left κ ≲ J) : Above T r (X.left κ) (copies J) (Nat.card κ * c) := by
  intro Y l v o
  obtain ⟨U, cU, x⟩ := exists_lies X; obtain ⟨V, cV, j⟩ := exists_lies J; obtain ⟨W, cW, y⟩ := exists_lies Y
  obtain ⟨Φ, p, k, off⟩ := (const_isRich (K := K)).ample.exists_packing κ (cT.union (cU.union (cV.union cW)))
  replace k := unimodular_const k
  have e : packed Φ (X.left κ) = X := packed_left p k
  have := h (packed Φ Y) (e ▸ packed_mono l) (e ▸ packed_within v) (lies_packed (by sites) o)
  have i (A : K.Mod (ι × κ)) : (Hall.copies A).reindex (exchange ι κ) = A.left κ := by ext; simp [exchange]
  have w₁ := (left_mono l).trans_within (within_copies w)
  have w₂ : Hall.copies Y ≲ J.left κ := i J ▸ w₁.reindex _
  rw [← len_reindex (exchange ι κ) _ _ w₁, i, ← Hall.copies, ← len_packed p _ _ v, ← len_packed p _ _ w₂ (by unfold Hall.copies; sites), e]
  grw [this, mul_add, mul_left_comm]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
  conv_lhs => rw [← packed_left (Y := J) p k]
  refine len_mono_left (fun x m => ?_) _ (packed_within w₂)
  choose u a b using fun k => mem_pack.1 (mem_left.1 m k)
  exact mem_pack.2 ⟨fun q => u q.1.2 (q.1.1, q.2), mem_copies.2 a, mem_packAlong.2 fun q => mem_packAlong.1 (b q.2) q.1⟩

theorem Above.quot (h : Above T r X J c) (lo : 0 ≤ r) (w : X.left κ ≲ J) {Z} (l : Z ≤ X) (o : Lies Tᶜ Z) : Above T r X (Z.left κ ⊔ J) (c - len (Z.left κ) J) := by
  intro Y i v y
  have := h (Y ⊔ Z) (sup_le i l) (by within) (by sites)
  grw [len_mono_right X (le_sup_left (a := Y) (b := Z)), left_sup, len_sup_eq ..] at this
  linarith

variable (K ι κ) in
structure Pencil where
  (X Z : K.Mod ι)
  J : K.Mod (ι × κ)
  (θ ε c : ℝ)

namespace Pencil
variable (p : Pencil K ι κ) (G : K.Sub κ) (σ : Equiv.Perm Site)

structure Valid (T Q : Set Site) (r : ℝ) : Prop where
  le : p.Z ≤ p.X
  kills : twist p.θ p.X ≤ p.Z
  ker : p.Z.left κ ≤ p.J
  depth : 0 ≤ p.θ
  pos : 0 ≤ p.ε
  above : Above T r p.X p.J p.c
  x : Lies (T ∪ Q)ᶜ p.X
  z : Lies (T ∪ Q)ᶜ p.Z
  j : Lies Qᶜ p.J

def Bound (δ : ℝ) : Prop := p.c ≤ len (p.X.tens (sub G)) p.J + δ * (Nat.card κ * len p.X p.Z) + p.ε

def next : Pencil K (ι × κ) κ := let Z := move σ (p.X.tens (sub G) ⊓ p.J) ⊔ p.Z.left κ
  ⟨p.X.left κ, Z, Z.left κ ⊔ copies p.J, p.θ, Nat.card κ * p.ε, Nat.card κ * p.c - len (Z.left κ) (copies p.J)⟩

variable {p G σ}

theorem Valid.within (v : p.Valid T Q r) : p.X.left κ ≲ p.J := (Within.left ⟨_, v.kills⟩).trans_le v.ker

theorem Valid.mono (v : p.Valid T Q r) (l : R ⊆ Q) : p.Valid T R r := { v with x := by sites [v.x], z := by sites [v.z], j := by sites [v.j] }

theorem Valid.step [Nonempty κ] {Q₁ Q₂ Q₃ Q₄ : Set Site} {G' : K.Sub κ} {Θ : K.Sub (Unit ⊕ Unit)} {Φ : K.Sub ((κ ⊕ κ) ⊕ Unit)}
    (v : p.Valid T (Q₁ ∪ Q₂ ∪ Q₃ ∪ Q₄) r) (cT : T.Countable) (d0 : 0 < δ) (d1 : δ ≤ 1) (r₁ : rk G = r) (pΘ : IsPacking Θ) (pΦ : IsPacking Φ) (k₂ : Unimodular Θ) (k₄ : Unimodular Φ)
    (o₁ : On (T ∪ Q₁) G) (o₂ : On (T ∪ Q₂) Θ) (o₃ : On (T ∪ Q₃) G') (o₄ : On Q₄ Φ) (e₂ : Disjoint (T ∪ Q₁) Q₂) (e₃ : Disjoint (T ∪ Q₁ ∪ Q₂) Q₃)
    (e₄ : Disjoint (T ∪ Q₁ ∪ Q₂ ∪ Q₃) Q₄) (off : σ ⁻¹' T ⊆ Q₂) (fix : ∀ x ∉ T ∪ Q₂, σ x = x) (b₁ : p.Bound G δ)
    (b₃ : (p.next G σ).Valid T Q₃ r → (p.next G σ).Bound G' δ) (near : let V := p.X.tens (sub G) ⊓ p.J
      Lies Q₂ᶜ V → len (move σ V) (turn (sub Θ) V ⊔ twist p.θ (move σ V)) ≤ δ * p.ε) : p.Bound (pack (packAlong κ Φ) (block Θ G G')) (δ - δ ^ 2 / 2) := by
  have n : (0 : ℝ) < Nat.card κ := Nat.cast_pos.2 Nat.card_pos
  have w := v.within
  obtain ⟨le, kills, ker, depth, pos, above, x, z, j⟩ := v
  have oH : On (T ∪ (Q₁ ∪ Q₂ ∪ Q₃)) (block Θ G G') := block_mem _ (by sites) (by sites) (by sites)
  have big := len_block pΘ k₂ G G' (by sites) w
  generalize block Θ G G' = H at *
  let V := p.X.tens (sub G) ⊓ p.J; let Z := move σ V ⊔ p.Z.left κ
  have wz : p.X ≲ p.Z := ⟨_, kills⟩
  have wc := within_copies w
  have lo : 0 ≤ r := r₁ ▸ rk_nonneg _
  have oV : Lies (Q₂ ∪ Q₃)ᶜ V := by unfold V; sites
  have lV : move σ V ≤ p.X.left κ := ((move σ).mono (inf_le_left.trans inf_le_left)).trans (Lies.fixed (S := (T ∪ Q₂)ᶜ) (by sites) fix).le
  have lZ : Z ≤ p.X.left κ := sup_le lV (left_mono le)
  have oZ : Lies (T ∪ Q₃)ᶜ Z := Class.sup _ (lies_move.2 (Lies.mono oV fun _ n m => m.elim (fun m => n (.inl (off m))) fun m =>
    n (.inr (σ.injective (fix _ fun k => e₃.notMem_of_mem_right m (k.imp_left .inl)) ▸ m)))) (by sites)
  have kills' : twist p.θ (p.X.left κ) ≤ p.Z.left κ := by simpa using left_mono (κ := κ) kills
  have ker' : (p.Z.left κ).left κ ≤ copies p.J := fun x m => mem_copies.2 fun k => ker (by simp_all only [mem_left, implies_true])
  have size : len (p.X.left κ) Z = Nat.card κ * len p.X p.Z - len p.X p.Z * r + len (p.X.tens (sub G)) p.J := by
    have a := len_move σ V (p.Z.left κ)
    rw [Lies.fixed (S := (T ∪ Q₂)ᶜ) (X := p.Z.left κ) (by sites) fix] at a
    rw [← len_left _ _ wz, ← r₁, ← len_tens _ _ wz, len_eq_of_le_left lV _ wz.left, a, len_eq_of_le_right (p.X.tens _) ker (inf_le_left.trans_within wz.left)]
    ring
  have cheap := above _ le wz (by sites)
  replace b₃ := b₃ ⟨lZ, kills'.trans le_sup_right, le_sup_left, depth, mul_nonneg n.le pos, (above.copies cT w).quot lo wc lZ (by sites),
    show Lies _ (p.X.left κ) by sites, oZ, show Lies _ (Z.left κ ⊔ (p.J.left κ).reindex _) by sites⟩
  replace near : len (move σ V) (turn (sub Θ) V ⊔ p.Z.left κ) ≤ δ * p.ε := (near (Lies.mono oV (by sites))).trans'
    (len_mono_right _ (sup_le_sup_left (((twist _).mono lV).trans kills') _) ⟨_, le_sup_right⟩)
  have lT : turn (sub Θ) V ≤ p.X.left κ := (packed_mono (left_mono (inf_le_left.trans inf_le_left))).trans (packed_left pΘ k₂).le
  have packs : len ((p.X.tens (sub H)).reindex (Equiv.prodAssoc ..).symm) (p.J.left _) ≤ Nat.card (κ ⊕ κ) * len (p.X.tens (sub (pack (packAlong κ Φ) H))) p.J := by
    rw [← len_packed pΦ _ _ (LE.le.trans_within (fun x m => mem_left.2 fun s => mem_left.2 fun k => (mem_tens.1 (mem_reindex.1 m)).1 (k, s)) w.left),
      packed_left pΦ k₄]
    refine mul_le_mul_of_nonneg_left (len_mono_left (fun y m => ?_) _ (inf_le_left.trans_within w)) (by positivity)
    obtain ⟨u, a, b⟩ := mem_pack.1 m
    rw [mem_reindex, mem_tens] at a; rw [mem_packAlong] at b
    rw [Hom.map_pack, Hom.map_packAlong]
    exact mem_tens.2 ⟨fun k => (mem_iff_of_packing pΦ k₄ (x := fun s i => u ((i, k), s)) fun i => b (i, k)).2 fun s => a.1 (k, s),
      fun i => mem_pack.2 ⟨_, a.2 i, mem_packAlong.2 fun k => b (i, k)⟩⟩
  have lG : (p.X.left κ).tens (sub G') ≤ (p.X.left κ).left κ := inf_le_left
  have far : len ((p.X.left κ).tens (sub G') ⊔ Z.left κ) (copies p.J) ≤
      len ((turn (sub Θ) V).left κ ⊔ (p.X.left κ).tens (sub G')) (copies p.J) + Nat.card κ * (δ * p.ε) := by
    grw [← near, ← len_left _ _ (lV.trans_within (wz.left.trans_le le_sup_right))]
    simp only [Z, left_sup]
    have a := left_mono (κ := κ) lV; have b := left_mono (κ := κ) lT; have c := (wz.left (κ := κ)).left (κ := κ)
    generalize (move σ V).left κ = A, (turn (sub Θ) V).left κ = B, (p.X.left κ).tens (sub G') = C, (p.Z.left κ).left κ = D,
      (p.X.left κ).left κ = E, copies p.J = F at a b c lG wc ker' ⊢
    clear * - a b c lG wc ker'
    rw [← sup_assoc, len_sup_of_le ker', add_comm]
    refine (len_mono_left (show C ⊔ A ≤ A ⊔ (B ⊔ C) by order) _).trans ?_
    rw [len_sup_eq A _ _]
    exact add_le_add_left (len_mono_right _ (show B ⊔ D ≤ _ by order)) _
  rw [len_sup_eq _ _ _ ((sup_le lG (left_mono lZ)).trans_within wc)] at far
  dsimp only [next, Bound, Z, V] at b₁ b₃ size far ⊢
  rw [size] at b₃; rw [len_of_le ker] at cheap; rw [Nat.card_sum, Nat.cast_add] at packs
  refine le_of_mul_le_mul_left ?_ n
  linarith [mul_le_mul_of_nonneg_left b₁ (mul_nonneg n.le (sub_nonneg.2 d1)), mul_le_mul_of_nonneg_left cheap (mul_pos n d0).le]

end Pencil
end RankTwoForms.ValuedField.Hall
