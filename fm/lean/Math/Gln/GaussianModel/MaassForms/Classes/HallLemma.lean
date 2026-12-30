import Gln.GaussianModel.Foundations.Sites.Main

noncomputable section
namespace Maass.Falls
open GaussianFoundations Lin.Sub Finset

variable {L : Lin} {α U V : Type} [Finite U] [Finite V]

theorem app_mem {U V : Type} (f : Mat U V) {N : L.Sub Unit} {x : U → L.M} (h : ∀ u, (fun _ => x u) ∈ N) (v) : (fun _ => f.app x v) ∈ N := by
  have e : f.app x v = _ := f.app_natural ((Pi.evalAddMonoidHom _ ()).comp N.group.subtype) (fun u => ⟨_, h u⟩) v
  rw [e]; exact (f.app (M := N.group) (fun u => ⟨_, h u⟩) v).2

structure Conditions (α : Type) where
  (U E : Type)
  [finiteU : Fintype U]
  [finiteE : Fintype E]
  colour : E → α
  row : Mat U E

attribute [instance] Conditions.finiteU Conditions.finiteE

namespace Conditions
variable (F G : Conditions α) (N : L.Sub Unit) (A : α → L.Sub Unit)

def solutions : L.Sub F.U := N.pow F.U ⊓ (Lin.Sub.pi fun e => A (F.colour e)).comap ((Mat.pull Prod.fst).comp F.row)

theorem mem_solutions {x} : x ∈ F.solutions N A ↔ (∀ u, (fun _ => x u) ∈ N) ∧ ∀ e, (fun _ => F.row.app x e) ∈ A (F.colour e) := by simp [solutions]

def Weighs (μ : (α → ℝ) → ℝ) : Prop := ∀ f, ∑ e, f (F.colour e) = Fintype.card F.U * μ f

@[reducible] def next (o : Mat G.U V) [Fintype V] : Conditions α where
  U := F.E × G.U ⊕ V × F.U
  E := F.E × G.E ⊕ V × F.E
  colour := Sum.elim (G.colour ·.2) (F.colour ·.2)
  row := .of (fun x => Sum.elim (fun e => G.row.app (fun t => x (.inl (e.1, t))) e.2)
    fun e => F.row.app (fun u => x (.inr (e.1, u))) e.2 - o.app (fun t => x (.inl (e.2, t))) e.1) (by rintro _ _ _ _ g x (_ | _) <;> simp [Mat.app_natural])

end Conditions

variable [Ranked L]

theorem rk_fst_inr (Z : L.Sub (U ⊕ V)) : rk Z = rk (Z.map .fst) + rk (Z.comap .inr) := by
  rw [← rk_exact .fst Z, add_comm, ← rk_map_eq (f := .inr (ι := U)) (X := Z.comap .inr) fun x _ h => by simpa [funext_iff] using h]
  congr 2; ext x
  refine ⟨fun ⟨m, z⟩ => ?_, by rintro ⟨y, m, rfl⟩; exact ⟨m, by simp [Pi.zero_def]⟩⟩
  have e : Mat.inr.app (x ∘ .inr) = x := by ext (i | i) <;> simp_all [funext_iff]
  exact ⟨_, mem_comap.2 (e.symm ▸ m), e⟩

theorem rk_snd_inl (Z : L.Sub (U ⊕ V)) : rk Z = rk (Z.map .snd) + rk (Z.comap .inl) := by
  rw [← rk_exact .snd Z, add_comm, ← rk_map_eq (f := .inl (κ := V)) (X := Z.comap .inl) fun x _ h => by simpa [funext_iff] using h]
  congr 2; ext x
  refine ⟨fun ⟨m, z⟩ => ?_, by rintro ⟨y, m, rfl⟩; exact ⟨m, by simp [Pi.zero_def]⟩⟩
  have e : Mat.inl.app (x ∘ .inl) = x := by ext (i | i) <;> simp_all [funext_iff]
  exact ⟨_, mem_comap.2 (e.symm ▸ m), e⟩

theorem excess_comap_integerMatrix (f : Mat U V) (Z : L.Sub U) (J : L.Sub V) : exc Z (J.comap f) = exc (Z.map f) J := by
  have := rk_exact f (Z ⊓ J.comap f)
  rw [map_inf_comap, inf_assoc, inf_of_le_right (comap_mono f bot_le)] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f Z]

theorem copies {E : Type} [Fintype E] {P : Class L} {N : L.Sub Unit} {A : E → L.Sub Unit} {c s : ℝ}
    (h : ∀ K, P K → K ≤ N → c * rk K - ∑ e, exc K (A e) ≤ s) (V : Type) [Finite V] :
    ∀ Z : L.Sub V, P Z → Z ≤ N.pow V → c * rk Z - ∑ e, exc Z ((A e).pow V) ≤ Nat.card V * s := by
  let p (V : Type) := ∀ [Finite V] (Z : L.Sub V), P Z → Z ≤ N.pow V → c * rk Z - ∑ e, exc Z ((A e).pow V) ≤ Nat.card V * s
  have equiv {U V} (e : U ≃ V) (h : p U) : p V := fun Z z l => by
    have := Finite.of_equiv _ e.symm
    have w (A : L.Sub Unit) : (A.pow V).reindex e.symm = A.pow U := by ext; simp [e.symm.surjective.forall]
    have x (A : L.Sub Unit) : exc (Z.reindex e.symm) (A.pow U) = exc Z (A.pow V) := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← w, rk_reindex, ← rk_reindex e.symm (Z ⊓ _)]; rfl
    simpa only [x, rk_reindex, Nat.card_congr e] using h (Z.reindex e.symm) (P.comap z) (w N ▸ comap_mono _ l)
  refine Finite.induction_empty_option (P := p) equiv (fun Z _ _ => ?_) (fun {V} _ ih => equiv (Equiv.optionEquivSumPUnit V).symm fun Z z l => ?_) V
  · simp [show Z = ⊥ from le_bot_iff.1 fun _ _ => Subsingleton.elim _ _, rk_bot, excess_eq_rank_sub_rank_inf₂]
  have a := ih (Z.map .fst) (P.map z) (map_le_iff.2 fun x m => by simpa using fun i => mem_pow.1 (l m) (.inl i))
  have b := h (Z.comap .inr) (P.comap z) fun x m => by simpa using mem_pow.1 (l m) (.inr ())
  have x (A : L.Sub Unit) : exc (Z.map .fst) (A.pow V) + exc (Z.comap .inr) A ≤ exc Z (A.pow _) := by
    have a : (Z ⊓ A.pow _).map .fst ≤ Z.map .fst ⊓ A.pow V :=
      le_inf (map_mono _ inf_le_left) (map_le_iff.2 fun x m => by simpa using fun i => mem_pow.1 m.2 (.inl i))
    have b : (Z ⊓ A.pow _).comap .inr ≤ Z.comap .inr ⊓ A := fun x m => ⟨m.1, by simpa using mem_pow.1 m.2 (.inr ())⟩
    simp only [excess_eq_rank_sub_rank_inf₂]; linarith [rk_mono a, rk_mono b, rk_fst_inr Z, rk_fst_inr (Z ⊓ A.pow _)]
  have := sum_le_sum (s := univ) fun e _ => x (A e)
  rw [sum_add_distrib] at this; rw [rk_fst_inr Z, Nat.card_sum, Nat.card_unique (α := Unit)]; push_cast; linarith

namespace Conditions
variable {F : Conditions α} {μ : (α → ℝ) → ℝ} {δ s : ℝ} {N : L.Sub Unit} {A : α → L.Sub Unit}

theorem Weighs.le_rk (w : F.Weighs μ) (N K : L.Sub Unit) (A : α → L.Sub Unit) :
    Fintype.card F.U * (rk (N ⊓ K) - μ fun a => exc K (A a)) ≤ rk (F.solutions N A) := by
  let g : Mat F.U (F.E × Unit) := (Mat.pull Prod.fst).comp F.row
  have a : ((N ⊓ K).pow F.U).map g ≤ Lin.Sub.pi fun _ => K := map_le_iff.2 fun x m => mem_pi.2 fun e => by
    simpa [g] using app_mem F.row (N := K) (fun u => (mem_pow.1 m u).2) e
  have b : exc (Lin.Sub.pi fun _ => K) (Lin.Sub.pi fun e => A (F.colour e)) = ∑ e, exc K (A (F.colour e)) := by
    simp only [excess_eq_rank_sub_rank_inf₂, sum_sub_distrib, ← rk_pi]; congr 2; ext; simp [forall_and]
  have c := excess_mono₃ a (le_refl (Lin.Sub.pi fun e => A (F.colour e)))
  rw [b, w fun a => exc K (A a), ← excess_comap_integerMatrix, excess_eq_rank_sub_rank_inf₂, rk_pow, Nat.card_eq_fintype_card] at c
  have : (N ⊓ K).pow F.U ⊓ (Lin.Sub.pi fun e => A (F.colour e)).comap g ≤ F.solutions N A :=
    inf_le_inf_right _ fun x m => mem_pow.2 fun u => (mem_pow.1 m u).1
  linarith [rk_mono this]

def Bound (μ : (α → ℝ) → ℝ) (P : Class L) (N : L.Sub Unit) (A : α → L.Sub Unit) (s : ℝ) : Prop :=
  P N ∧ (∀ a, P (A a)) ∧ ∀ K, P K → K ≤ N → rk K - μ (fun a => exc K (A a)) ≤ s

structure Good (F : Conditions α) (μ : (α → ℝ) → ℝ) (δ : ℝ) : Prop where
  weighs : F.Weighs μ
  le {L : Lin} [Ranked L] {P : Class L} {N A s} : Bound μ P N A s → rk (F.solutions N A) ≤ Fintype.card F.U * (s + δ)

theorem Good.mono {η} (h : F.Good μ δ) (l : δ ≤ η) : F.Good μ η := ⟨h.1, fun b => (h.2 b).trans (by gcongr)⟩

theorem Good.paths (h : F.Good μ δ) [Nonempty F.U] (one : 1 ≤ μ 1) (n : ℕ) : ∃ (G : Conditions α) (V : Type) (_ : Fintype V) (_ : Nonempty V) (o : Mat G.U V),
    G.Good μ δ ∧ Fintype.card G.U = Fintype.card V * ∑ i ∈ range n, μ 1 ^ i ∧ ∀ {L : Lin} [Ranked L] {P : Class L} {N A s}, Bound μ P N A s →
      rk (G.solutions N A) + n * δ * Fintype.card V ≤ Fintype.card G.U * (s + δ) + rk ((G.solutions N A).map o) := by
  induction n with
  | zero =>
    have z {L : Lin} [Ranked L] (Z : L.Sub Empty) : rk Z = 0 := le_antisymm (by simpa using rk_le_card Z) (rk_nonneg _)
    exact ⟨⟨Empty, Empty, nofun, 0⟩, Unit, inferInstance, inferInstance, 0, ⟨fun _ => by simp, by simp [z]⟩, by simp, by simp [z]⟩
  | succ n ih =>
    obtain ⟨G, V, _, _, o, g, card, le⟩ := ih
    have E : Fintype.card F.E = Fintype.card F.U * μ 1 := by simpa using h.1 1
    refine ⟨F.next G o, V × F.U, inferInstance, inferInstance, .snd, ⟨fun f => ?_, fun {L _ P N A s} b => ?_⟩, ?_, fun {L _ P N A s} b => ?_⟩
    · simp [Fintype.sum_prod_type, h.1 f, g.1 f]; ring
    · have x : ((F.next G o).solutions N A).map .fst ≤ (G.solutions N A).right F.E := map_le_iff.2 fun x => by
        rw [mem_solutions]; simp +contextual [mem_solutions]
      have y : ((F.next G o).solutions N A).comap .inr ≤ (F.solutions N A).right V := fun x => by
        rw [Lin.Sub.mem_comap, mem_solutions]; simp +contextual [mem_solutions, ← Pi.zero_def]
      grw [rk_fst_inr, x, y, rk_right, rk_right, g.2 b, h.2 b]; simp; linarith
    · rw [geom_sum_succ]; simp [card, E]; ring
    · have x : ((F.next G o).solutions N A).comap .inl ≤ .pi fun e => G.solutions N A ⊓ ((A (F.colour e)).pow V).comap o := fun x => by
        rw [Lin.Sub.mem_comap, mem_solutions]; simp +contextual [mem_solutions, ← Pi.zero_def, ← Pi.neg_def]
      have y := copies (P := P) (N := N) (A := fun e => A (F.colour e)) (c := Fintype.card F.U) (s := Fintype.card F.U * s)
        (fun K k l => by rw [h.1 fun a => exc K (A a), ← mul_sub]; gcongr; exact b.2.2 K k l) V ((G.solutions N A).map o)
        (P.map (P.inf (P.pow b.1) (P.comap (P.pi fun _ => b.2.1 _)))) (map_le_iff.2 fun x m => mem_pow.2 (app_mem o (mem_pow.1 m.1)))
      replace x := rk_mono x
      simp only [← excess_comap_integerMatrix] at y; simp [excess_eq_rank_sub_rank_inf₂] at x y
      have := mul_nonneg (mul_nonneg (Fintype.card F.U).cast_nonneg (sub_nonneg.2 one)) (sub_nonneg.2 (g.2 b))
      have := mul_le_mul_of_nonneg_left (le b) (Fintype.card F.U).cast_nonneg
      rw [rk_snd_inl]; simp; rw [E] at y ⊢; linarith

theorem exists_good (F : Conditions α) [Nonempty F.U] (w : F.Weighs μ) (one : 1 ≤ μ 1) (d : 0 < δ) : ∃ F : Conditions α, Nonempty F.U ∧ F.Good μ δ := by
  have start : F.Good μ 1 := ⟨w, fun {L _ P N A s} b => by
    have z : μ (fun _ => 0) = 0 := by simpa using (w fun _ => 0).symm
    have : 0 ≤ s := by simpa [rk_bot, z, excess_eq_rank_sub_rank_inf₂] using b.2.2 ⊥ P.bot bot_le
    exact (rk_le_card _).trans (by simpa [Fintype.card_pos])⟩
  obtain ⟨n, big⟩ := exists_nat_ge (2 / δ)
  have pos : 0 < ∑ i ∈ range n, μ 1 ^ i := geom_sum_pos (by linarith) (Nat.cast_pos.1 (big.trans_lt' (by positivity))).ne'
  generalize e : ∑ i ∈ range n, μ 1 ^ i = r at pos
  have all (m : ℕ) : ∀ η ≥ δ, 1 ≤ η + m * r⁻¹ → ∃ F : Conditions α, Nonempty F.U ∧ F.Good μ η := by
    induction m with
    | zero => exact fun η _ l => ⟨F, ‹_›, start.mono (by simpa using l)⟩
    | succ m ih =>
      intro η l u; push_cast at u
      have := inv_pos.2 pos
      obtain ⟨F, _, h⟩ := ih (η + r⁻¹) (by linarith) (by linarith)
      obtain ⟨G, V, _, _, o, g, card, le⟩ := h.paths one n
      rw [e] at card
      refine ⟨G, Fintype.card_pos_iff.1 ((Nat.cast_pos (α := ℝ)).1 (by rw [card]; positivity)), g.1, fun {L _ P N A s} b => ?_⟩
      have x := (le b).trans (add_le_add le_rfl (rk_le_card _))
      have y : 2 ≤ n * (η + r⁻¹) := ((div_le_iff₀ d).1 big).trans (by gcongr; linarith)
      have z : Fintype.card G.U * r⁻¹ = Fintype.card V := by simp [card, pos.ne']
      rw [Nat.card_eq_fintype_card] at x; linarith [mul_le_mul_of_nonneg_right y (Fintype.card V).cast_nonneg]
  obtain ⟨m, l⟩ := exists_nat_ge r
  exact all m δ le_rfl (by linarith [(le_mul_inv_iff₀ pos).2 ((one_mul r).trans_le l)])

end Conditions
end Maass.Falls
