import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.ApproximateIsomorphisms

noncomputable section

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open Finset

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {M : Mod k} {j : SitedFieldEmbedding k L} {P Y Z : L.Sub Unit}
  {ι X : Type} [Fintype ι] [Fintype X] {η : ℝ}

structure Mod.Cuts (M : Mod k) (j : SitedFieldEmbedding k L) (P Y : L.Sub Unit) : Prop where
  definable : ∃ D, Definable (M.naturalOrOffSiteOperators j) D ∧ Y = P ⊓ D
  keeps : ∃ T : Set Site, T.Countable ∧ ∀ a ∈ M.ring, Lies (M.sites ∪ Tᶜ) a → Keeps (up j a) Y

theorem Mod.definable_off (o : On M.sitesᶜ Z) : Definable (M.naturalOrOffSiteOperators j) Z := by
  obtain ⟨p, -, rfl, l⟩ := exists_idem_off M.countable o
  exact img_top (a := p) ▸ .img (.inr l) .top

theorem Mod.Cuts.bot : M.Cuts j P ⊥ := ⟨⟨⊥, .bot, by simp⟩, ∅, by simp⟩

theorem Mod.Cuts.inf_off (h : M.Cuts j P Y) (o : On M.sitesᶜ Z) : M.Cuts j P (Y ⊓ Z) := by
  obtain ⟨⟨D, d, e⟩, T, c, h⟩ := h
  refine ⟨⟨_, d.inf (M.definable_off o), by rw [e, inf_assoc]⟩, ?_⟩
  obtain ⟨U, l, u, f⟩ := o
  exact ⟨T ∪ U, c.union u, fun a m o => (h a m (o.mono (by grind))).inf
    (keeps_of_lies (S := U) ⟨U, le_rfl, u, f⟩ ((up j).lies_iff.2 (o.mono (by grind))))⟩

theorem Mod.sameFactors_of_cuts {P'} {G : Grading ∅ P} {G' : Grading ∅ P'} (h : ∀ l, M.Cuts j P (G.step l)) (h' : ∀ l, M.Cuts j P' (G'.step l))
    {a : ι → Op k} (n : NearIso η G.total G'.total (fun i => G.gr (up j (a i))) fun i => G'.gr (up j (a i))) : M.SameFactors j a η P P' := by
  choose T c t using fun l => (h l).keeps
  choose T' c' t' using fun l => (h' l).keeps
  obtain ⟨U, u, o⟩ := exists_lies (G.e, G'.e)
  rw [lies_prod] at o
  refine ⟨_, u.union (Set.countable_iUnion fun l => (c l).union (c' l)), { G with keeps := ?_ }, { G' with keeps := ?_ },
    fun i => ⟨(o.1.apply i).mono (by grind), (o.2.apply i).mono (by grind)⟩, fun l => (h l).definable, fun l => (h' l).definable, n⟩
  · rintro l _ ⟨a, m, rfl⟩; exact t l a m.1 (Lies.mono m.2 fun _ h => h.imp_right (by simp +contextual))
  · rintro l _ ⟨a, m, rfl⟩; exact t' l a m.1 (Lies.mono m.2 fun _ h => h.imp_right (by simp +contextual))

structure Mod.Splits (M : Mod k) (j : SitedFieldEmbedding k L) (P Z : L.Sub Unit) (n : ℕ) (f : ℕ → Op L) : Prop where
  orth : OrthogonalIdempotents f
  zero {i} : n ≤ i → f i = 0
  off : On M.sitesᶜ Z
  range_eq : (∑ i ∈ range n, f i).range = P ⊓ Z
  cuts (l) : M.Cuts j P (∑ i ∈ range l, f i).range

variable [DecidableEq X] {n : ℕ} {f : X → ℕ → Op L} {Z : X → L.Sub Unit}

theorem Mod.exists_mean (o : On M.sites P) (h : ∀ x, M.Splits j P (Z x) n (f x)) (one : ∑ x, rk (Z x) = 1) :
    ∃ (α β : X → Op L) (G : Grading ∅ P), (∀ x y i, β x * α y * f y i = if x = y then f y i else 0) ∧ (∀ l, M.Cuts j P (G.step l)) ∧
      ∀ b, Lies M.sites b → G.gr b = ∑ x, α x * (∑ i ∈ range n, f x i * b * f x i) * β x := by
  choose w wi wr wo using fun x => exists_idem_off M.countable (h x).off
  obtain ⟨α, β, l, ba, z, ab⟩ := exists_isometries M.countable wi wo (by simpa [← wr] using one)
  rw [lies_prod] at l
  have δ x y i : β x * α y * f y i = if x = y then f y i else 0 := by
    split_ifs with e
    · let G : Grading ∅ _ := ⟨n, f y, (h y).orth, (h y).zero, (h y).range_eq, by simp⟩
      rw [e, ba, ← range_le_idem (wi y), wr, ← show G.total * f y i = f y i from G.total_mul_e]
      exact Op.range_mul_le.trans (by simp)
    · simp [z e]
  have ma v x (m : (fun _ => v) ∈ P) := keeps_iff.1 (keeps_of_lies o (l.1.apply x)) v m
  have whole v : ∑ x, α x (β x v) = v := by simpa using congrArg (· v) ab
  have r l : (∑ i ∈ range l, ∑ x, α x * f x i * β x).range = univ.inf fun x => pre (β x) (∑ i ∈ range l, f x i).range := by
    ext v; simp only [mem_finsetInf, mem_univ, forall_const, mem_pre]
    refine ⟨fun m x => ?_, fun m => Op.mem_range.2 ⟨v (), ?_⟩⟩
    · obtain ⟨u, e⟩ := Op.mem_range.1 m
      refine Op.mem_range.2 ⟨β x u, ?_⟩
      simp only [← e, ← Op.mul_apply]; congr 1; simp [mul_sum, sum_mul, ← mul_assoc, δ]
    · simp only [Op.mem_range_idem (h _).orth.isIdempotentElem_sum] at m
      rw [sum_comm, Op.sum_apply]; simp only [← sum_mul, ← mul_sum, Op.mul_apply, m, whole]
  have p (D : X → L.Sub Unit) : (univ.inf fun x => pre (β x) (P ⊓ D x)) = P ⊓ univ.inf fun x => pre (β x) (D x) := by
    ext v; simp only [mem_finsetInf, mem_univ, forall_const, mem_pre, Lin.Sub.mem_inf, forall_and]
    refine and_congr_left fun _ => ⟨fun m => ?_, fun m x => keeps_iff.1 (keeps_of_lies o (l.2.apply x)) _ m⟩
    convert sum_mem (t := univ) fun x _ => ma _ x (m x); ext; simp [whole]
  refine ⟨α, β, ⟨n, fun i => ∑ x, α x * f x i * β x, ?_, fun l => by simp [(h _).zero l], ?_, by simp⟩, δ, fun s => ?_, fun b m => ?_⟩
  · refine OrthogonalIdempotents.iff_mul_eq.2 fun i i' => ?_
    have this x y : α x * f x i * β x * (α y * f y i' * β y) = α x * (f x i * (β x * α y * f y i')) * β y := by noncomm_ring
    simp [sum_mul_sum, this, δ, (h _).orth.mul_eq]
  · simp only [r, (h _).range_eq, p, inf_eq_left]
    refine fun v _ => mem_finsetInf.2 fun x _ => mem_pre.2 (wr x ▸ Op.mem_range.2 ⟨β x (v ()), ?_⟩)
    have : w x * β x = β x := by
      conv_rhs => rw [← mul_one (β x), ← ab, mul_sum, Fintype.sum_eq_single x fun y n => by simp [← mul_assoc, z n.symm], ← mul_assoc, ba]
    exact congrArg (· (v ())) this
  · choose D d e using fun x => ((h x).cuts s).definable
    choose T c t using fun x => ((h x).cuts s).keeps
    obtain ⟨U, u, c', l⟩ := l.2.exists_countable
    rw [Grading.step, r]
    refine ⟨⟨_, ?_, by simp only [e]; exact p D⟩, _, c'.union (Set.countable_iUnion c), fun a m o => .finsetInf fun x _ => ?_⟩
    · exact inf_induction .top (fun _ h _ k => h.inf k) fun x _ => .pre (.inr ((l.apply x).mono u)) (d x)
    have t := keeps_iff.1 (t x a m (o.mono fun _ h => h.imp_right (by simp +contextual)))
    have := (((up j).lies_iff.2 o).apart (l.apply x) (by grind)).commute
    exact keeps_iff.2 fun v m => by simpa only [mem_pre, ← Op.mul_apply, this.eq] using t _ (mem_pre.1 m)
  · have this x y i : α x * f x i * β x * b * (α y * f y i * β y) = α x * (f x i * b * (β x * α y * f y i)) * β y := by
      rw [mul_assoc _ (β x), ← (m.apart (l.2.apply x) disjoint_compl_right).commute.eq]; noncomm_ring
    simp only [Grading.gr, sum_mul, mul_sum, this, δ]; rw [sum_comm]; simp

theorem exists_inner {κ : Type} [Countable κ] [Nonempty κ] (g : Laurent.Sym) (z : κ → Op L) : ∃ τ : (Op L)ˣ, ∀ i, g • z i = τ * z i * τ⁻¹ := by
  obtain ⟨e, s⟩ := exists_surjective_nat κ
  obtain ⟨_, ⟨τ, rfl⟩, -, h⟩ := OpField.swaps g ∅ (z ∘ e) Set.countable_empty (by simp)
  exact ⟨τ, s.forall.2 fun n => (Units.eq_mul_inv_iff_mul_eq _).2 (h n).symm⟩

theorem Mod.exists_mean_copies (o : On M.sites P) (g : X → Laurent.Sym) (h : ∀ x, M.Splits j P (Z x) n fun i => (g x)⁻¹ • f x i)
    (one : ∑ x, rk (Z x) = 1) {b : ι → Op L} (l : ∀ i, Lies M.sites (b i)) :
    ∃ (α β : X → Op L) (G : Grading ∅ P), (∀ x y i, β x * α y * f y i = if x = y then f y i else 0) ∧ (∀ l, M.Cuts j P (G.step l)) ∧
      ∀ u, G.gr (b u) = ∑ x, α x * (∑ i ∈ range n, f x i * g x • b u * f x i) * β x := by
  obtain ⟨α, β, G, δ, c, e⟩ := M.exists_mean o h one
  choose τ t using fun x => exists_inner (g x)⁻¹ (Sum.elim (f x) (g x • b ·))
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, inv_smul_smul, forall_and] at t
  refine ⟨fun x => α x * τ x, fun x => (τ x)⁻¹ * β x, G, fun x y i => ?_, c, fun u => ?_⟩
  · have := congrArg (fun z : Op L => (τ x)⁻¹.1 * z * τ y) (δ x y i)
    split_ifs at this ⊢ with e
    · subst e; simpa [t.1, mul_assoc] using this
    · simpa [t.1, mul_assoc] using this
  · rw [e _ (l u)]; refine sum_congr rfl fun x _ => ?_
    conv_lhs => rw [t.2 x u]
    simp [t.1, mul_sum, sum_mul, mul_assoc]

end FormsAsCovers.Tuples
