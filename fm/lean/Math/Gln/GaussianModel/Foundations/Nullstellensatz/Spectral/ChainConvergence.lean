import Gln.GaussianModel.Foundations.Nullstellensatz.Spectral.Chains

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Spectrum
open Filter Topology Galois MeasureTheory Equiv Lin.Sub
variable {K L Ω : Lin} [Sited K] [Sited L] [Tensor Ω] {V : ℕ → Type} {ι κ : Type} [Finite ι] [Finite κ] {i : SitedFieldEmbedding K L} {B : Family V L} {A A' : L.Sub ι}

theorem Scalars.top (s : Scalars i) : Free (⊤ : L.Sub ι) := by simpa using s.free (⊤ : K.Sub ι)
theorem Scalars.bot (s : Scalars i) : Free (⊥ : L.Sub ι) := by simpa using s.free (⊥ : K.Sub ι)
theorem Scalars.ker (s : Scalars i) (f : Mat ι κ) : Free (ker f : L.Sub ι) := by simpa using s.free (.ker f : K.Sub ι)

theorem rk_lax (S : Subquot L Unit) (h : Free A) (b : Indep A S.bot) (t : Indep A S.top) : rk (S.lax A) = rk A :=
  mul_left_cancel₀ S.size_pos.ne' ((S.rk_induce (X := A.left Unit)).trans (by rw [← tens, ← tens, h b, h t, Subquot.size]; ring))

theorem FreePacking.rk_eq {Φ : L.Sub (ι ⊕ Unit)} (p : FreePacking Φ) (d : Indep A Φ) : Nat.card ι * rk (pack Φ A) = rk A := by
  have := p.nonempty
  rw [← p.packs.rk_unpack, p.packs.unpack_pack, rk_free_pow p.base d.base, p.rk_base]; exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')

theorem FreePacking.sup {Φ : L.Sub (ι ⊕ Unit)} (p : FreePacking Φ) (d : Indep A Φ) (d' : Indep A' Φ) : pack Φ A ⊔ pack Φ A' = pack Φ (A ⊔ A') :=
  have := p.nonempty
  eq_of_le_of_rk_le (sup_le (pack_mono le_sup_left) (pack_mono le_sup_right)) <| le_of_mul_le_mul_left (a := (Nat.card ι : ℝ)) (by
    have := rk_sup_add_inf (pack Φ A) (pack Φ A'); rw [← p.packs.pack_inf] at this
    linear_combination p.rk_eq (d.sup_left d') + p.rk_eq (d.inf_left d') - p.rk_eq d - p.rk_eq d' + rk_sup_add_inf A A' - Nat.card ι * this)
    (Nat.cast_pos.2 Nat.card_pos)

theorem FreePacking.pow {Φ : L.Sub (ι ⊕ Unit)} (p : FreePacking Φ) {X : L.Sub Unit} (d : Indep Φ X) : pack Φ (X.pow ι) = X := by
  have := p.nonempty
  have n : (Nat.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have t {ι : Type} [Finite ι] (A : L.Sub ι) : rk (A.tens X) = rk (A ⊓ X.pow ι) := by
    rw [show A.tens X = (A ⊓ X.pow ι).left Unit by ext; simp [Unique.forall_iff]]; simp
  have r : rk (pack Φ (X.pow ι)) = rk X := mul_left_cancel₀ n ((p.rk_eq ((Apart Φ).pow d.symm)).trans (rk_pow X))
  have e := p.rk_pack (X.pow ι) d
  rw [t, t, pow_unit, inf_right_comm, inf_idem, ← p.packs.unpack_pack, p.packs.rk_unpack] at e
  exact (eq_of_le_of_rk_le inf_le_left e.ge).symm.trans (eq_of_le_of_rk_le inf_le_right (e.trans r).ge)

theorem exists_block (s : Scalars i) (b : ∀ n a, Free (B n a)) {n} (e : Term V n) : ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (A : L.Sub α)
    (g : Mat β α) (f : Mat β (Fin n)), Free A ∧ ∀ M (φ : Lax L M), e.induce B φ = ((φ A).comap g).map f := by
  let p {ι : Type} [Finite ι] (C : ∀ M, Lax L M → M.Sub ι) := ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (A : L.Sub α) (g : Mat β α)
    (f : Mat β ι), Free A ∧ ∀ M (φ : Lax L M), C M φ = ((φ A).comap g).map f
  have key {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) {C D} : p C → p D → p fun M φ => C M φ ⊓ .comap m (D M φ) := by
    rintro ⟨α, β, _, _, A, g, f, a, e⟩ ⟨α', β', _, _, A', g', f', a', e'⟩
    refine ⟨_, _, inferInstance, inferInstance, (A.prod A').prod ⊥, (g.prod g').pair (f'.comp .snd - m.comp (f.comp .fst)), f.comp .fst,
      free_prod (free_prod a a') s.bot, fun M φ => ?_⟩
    beta_reduce; rw [e, e']; clear e e' p a a' b; ext x
    simp only [Lin.Sub.mem_map, Lin.Sub.mem_inf, Lin.Sub.mem_comap, (Equiv.sumArrowEquivProdArrow β β' M.M).symm.surjective.exists]
    simp [Equiv.sumArrowEquivProdArrow, ← Pi.sub_def, sub_eq_zero]; grind
  have top {ι : Type} [Finite ι] : p fun M _ => (⊤ : M.Sub ι) := ⟨ι, ι, ‹_›, ‹_›, ⊤, 1, 1, s.top, by simp⟩
  change p fun M φ => e.induce B φ
  induction e with
  | @var n a => exact ⟨Fin n, Fin n, inferInstance, inferInstance, B _ a, 1, 1, b _ a, by simp⟩
  | top => exact top
  | inf e e' h k => simpa using key 1 h k
  | comap m e h => simpa using key m top h
  | map m e h => obtain ⟨α, β, _, _, A, g, f, a, e⟩ := h; exact ⟨α, β, ‹_›, ‹_›, A, g, m.comp f, a, fun M φ => by simp [e M φ, Lin.Sub.map_map]⟩
  | copy k e h => obtain ⟨α, β, _, _, A, g, f, a, e⟩ := h; exact ⟨α, β, ‹_›, ‹_›, perm k A, g, f, a.perm k, fun M φ => e M _⟩

theorem induce_good {φ : Lax L Ω} (h : Good φ) {n} (e : Term V n) : e.induce B φ = e.eval fun n a => φ (B n a) := by
  suffices ∀ (ψ : Lax L Ω) g, (∀ (ι : Type) [Finite ι] (X : L.Sub ι), ψ X = perm g (φ X)) → e.induce B ψ = perm g (e.eval fun n a => φ (B n a)) by
    simpa using this φ 1
  induction e with
  | copy k e ih => exact fun ψ g q => (ih _ (g * k) (by simp [q, h.map_perm, perm_mul])).trans (perm_mul ..)
  | inf _ _ a b => intro ψ g q; simp [a ψ g q, b ψ g q]
  | map _ _ a | comap _ _ a => intro ψ g q; simp [a ψ g q]
  | _ => intro ψ g q; simp [q]

variable [Complete L]

structure At (x : Stone L) (φ : Lax L Ω) : Prop extends Good φ where
  eq {a b} : Free a → Free b → rk (φ a ⊔ φ b) = theta a b x

structure Nears (R : ∀ (M : Lin) [Ranked M], Lax L M → ℝ) (f : Stone L → ℝ) (h : Subquot L Unit → ℝ) : Prop where
  continuous : Continuous f
  measurable : Measurable f
  point {Ω : Lin} [Tensor Ω] {x} {φ : Lax L Ω} : At x φ → R Ω φ = f x
  piece (S : Subquot L Unit) : ∀ᶠ k in far, R S.lin (S.lax.comp (perm k).toLax) = h S
  small : Small fun S => ∫ x, |f x - h S| ∂pieceLaw S

variable (L) in
abbrev whole : Subquot L Unit := ⟨⊥, ⊤, bot_le.lt_of_ne fun h => by simpa [rk_bot] using congrArg rk h⟩

variable (s : Scalars i)
include s

theorem exists_at (x : Stone L) : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (φ : Lax L Ω), At x φ :=
  let ⟨Ω, t, c, φ, g, e⟩ := exists_point s x; ⟨Ω, t, c, φ, g, e⟩

theorem nears_inf (a : Free A) (a' : Free A') : ∃ f h, Nears (fun _ _ φ => rk (φ A ⊓ φ A')) f h ∧ rk (A ⊓ A') ≤ ∫ x, f x ∂pieceLaw (whole L) := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · have z {M : Lin} [Ranked M] (X : M.Sub ι) : rk X = 0 := ((rk_le_card X).trans (by simp)).antisymm (rk_nonneg X)
    exact ⟨0, 0, ⟨continuous_const, measurable_const, fun _ => z _, fun _ => .of_forall fun _ => z _, by simpa using Small.sum (L := L) (J := Empty) (e := 0) nofun 0⟩, by simp [z]⟩
  obtain ⟨Φ, p, d, d'⟩ := s.exists_packing ι A A'
  have q := s.freePacking p
  have b := q.free_pack a d; have b' := q.free_pack a' d'
  have sc := isLevelFunctionOf_theta_specFlag b b'; have m := sc.1; have c := sc.continuous
  have n : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  refine ⟨fun x => rk A + rk A' - Nat.card ι * theta (pack (i Φ) A) (pack (i Φ) A') x,
    fun S => rk A + rk A' - Nat.card ι * (onPiece (pack (i Φ) A) (pack (i Φ) A') S.bot S.top / S.size), ⟨by fun_prop, by fun_prop, fun {Ω _ x φ} g => ?_, fun S => ?_, ?_⟩, ?_⟩
  · obtain ⟨p', x, e⟩ := s.map_pack g.toGood p a d; obtain ⟨-, y, f⟩ := s.map_pack g.toGood p a' d'
    rw [← g.eq b b', e, f, ← p'.packs.pack_sup x.base y.base, p'.rk_pack (x.sup_left y), mul_div_cancel₀ _ n.ne', ← g.rk_eq a, ← g.rk_eq a', ← rk_sup_add_inf]; ring
  · filter_upwards [onPiece_eq (pack (i Φ) A) (pack (i Φ) A') S.bot S.top, eventually_indep A S.bot, eventually_indep A S.top, eventually_indep A' S.bot,
      eventually_indep A' S.top, eventually_indep (i Φ) S.bot, eventually_indep (i Φ) S.top] with k e i₁ i₂ i₃ i₄ x y
    replace q := s.freePacking (p.perm k); replace d := d.perm k; replace d' := d'.perm k
    rw [SitedFieldEmbedding.map_perm] at q
    have r := rk_sup_add_inf (S.lax (perm k A)) (S.lax (perm k A'))
    rw [rk_lax S (a.perm k) i₁ i₂, rk_lax S (a'.perm k) i₃ i₄, Emb.rk_eq, Emb.rk_eq] at r
    simp only [Hom.map_pack, Lax.comp_apply] at e ⊢
    generalize perm k (i Φ) = Ψ, perm k A = C, perm k A' = C' at *
    have x' : Indep (S.bot.pow ι) Ψ := (Apart Ψ).pow x.symm; have y' : Indep (S.top.pow ι) Ψ := (Apart Ψ).pow y.symm
    have u := q.rk_eq (((d.inf_left y').sup_left (d'.inf_left y')).sup_left x')
    rw [← q.sup ((d.inf_left y').sup_left (d'.inf_left y')) x', ← q.sup (d.inf_left y') (d'.inf_left y'), q.packs.pack_inf, q.packs.pack_inf, q.pow x, q.pow y] at u
    have v := S.rk_raise (S.lax C ⊔ S.lax C')
    rw [S.raise_sup, S.raise_lax, S.raise_lax, ← sup_sup_distrib_right] at v
    have := S.size_pos
    rw [e, exc]; field_simp; linear_combination S.size * r + u + v
  · refine (Small.sum (fun _ => small_theta b b') (.replicate (Nat.card ι) ())).mono fun S => ?_
    simp [← mul_sub, integral_const_mul, abs_sub_comm]
  · have l := (isMean (loose b) (loose b')).le (bot_le (a := ⊤))
    rw [onPiece_of_indep ((Apart _).prod (Class.bot _) (Class.top _)).symm, excess_bot₂, inf_top_eq, inf_top_eq, q.sup d d'] at l
    rw [integral_sub (integrable_const _) (integrable_stone _), integral_const_mul, sc.integral]
    simp [meanOn_specFlag b b', Subquot.size, rk_bot]; nlinarith [q.rk_eq (d.sup_left d'), rk_sup_add_inf A A']

theorem nears_comap (a : Free A) (g : Mat κ ι) : ∃ f h, Nears (fun _ _ φ => rk ((φ A).comap g)) f h := by
  obtain ⟨f, h, n, -⟩ := nears_inf s (A := .map (.pair (1 : Mat κ κ) g) ⊤) (by simpa using s.free (.map (.pair (1 : Mat κ κ) g) ⊤)) (free_prod s.top a)
  refine ⟨f, h, ?_⟩; convert n using 1; funext M _ φ
  have k {M : Lin} : (⊤ : M.Sub κ).map (.pair (1 : Mat κ κ) g) = .ker (g.comp .fst - .snd : Mat (κ ⊕ ι) ι) := le_antisymm (map_le_iff.2 fun x _ => by simp)
    fun x m => ⟨fun k => x (.inl k), trivial, by simp [sub_eq_zero] at m; simp [m, funext_iff]⟩
  have e := (φ.map_le ⊤ (.pair (1 : Mat κ κ) g)).antisymm (by rw [φ.map_top, k, k]; exact (φ.comap_le ..).trans (by rw [φ.map_bot]))
  rw [← e, ← map_inf_comap, rk_map_eq fun x _ h => funext fun k => by simpa using congrFun h (.inl k)]; simp [comap_pair_prod]

variable (b : ∀ n a, Free (B n a))
include b

theorem nears_term (e) : Nears (fun _ _ φ => rk (e.2.induce B φ)) (typeAt B · e) (B.pieceType · e) := by
  suffices ∃ f h, Nears (fun _ _ φ => rk (e.2.induce B φ)) f h by
    obtain ⟨f, h, n⟩ := this
    convert n with x S
    · obtain ⟨Ω, _, _, φ, g⟩ := exists_at s x
      rw [← n.point g, ← isTypeAt s b x g.toGood g.eq, induce_good g.toGood]; rfl
    · exact (tendsto_nhds_of_eventually_eq (n.piece S)).limUnder_eq
  obtain ⟨α, β, _, _, A, g, m, a, q⟩ := exists_block s b e.2
  obtain ⟨f, h, n⟩ := nears_comap s a g; obtain ⟨f', h', n'⟩ := nears_comap s (free_prod a s.bot) (g.pair m)
  have r M [Ranked M] (φ : Lax L M) : rk (e.2.induce B φ) = rk ((φ A).comap g) - rk ((φ (A.prod ⊥)).comap (g.pair m)) := by
    simp only [q, Lax.map_prod, Lax.map_bot, comap_pair_prod]; linarith [rk_exact m ((φ A).comap g)]
  have := n.1; have := n.2; have := n'.1; have := n'.2
  refine ⟨fun x => f x - f' x, fun S => h S - h' S, by fun_prop, by fun_prop, fun g => by rw [r, n.point g, n'.point g],
    fun S => ((n.piece S).and (n'.piece S)).mono fun k e => by rw [r, e.1, e.2], (n.small.add n'.small).mono fun S => ?_⟩
  rw [← integral_add (integrable_stone S) (integrable_stone S)]
  exact integral_mono (integrable_stone S) (integrable_stone S) fun x => (sub_sub_sub_comm (f x) .. ▸ abs_sub ..:)

theorem continuous_typeAt : Continuous (typeAt B) := continuous_pi fun e => (nears_term s b e).1

theorem small_type {F : TermValueList V → ℝ} (c : Continuous F) (m : Measurable F) :
    Small fun S => |S.size * F (B.pieceType S) - ∫ x, F (typeAt B x) ∂pieceLaw S| := .of_le fun ε p => by
  have pos (t : Multiset _) (τ τ' : TermValueList V) : 0 ≤ (t.map fun e => |τ e - τ' e|).sum := Multiset.sum_nonneg (Multiset.forall_mem_map_iff.2 fun _ _ => abs_nonneg _)
  obtain ⟨t, h⟩ := ((TermValueList.isCompact_box (V := V)).prod TermValueList.isCompact_box).elim_directed_cover
    (fun t : Multiset _ => {x : TermValueList V × TermValueList V | |F x.2 - F x.1| < (t.map fun e => |x.1 e - x.2 e|).sum + ε})
    (fun t => isOpen_lt (by fun_prop) ((continuous_multiset_sum _ fun _ _ => by fun_prop).add continuous_const))
    (fun x _ => Set.mem_iUnion.2 <| by
      by_cases e : x.1 = x.2; · exact ⟨0, by simpa [e]⟩
      obtain ⟨e, n⟩ := Function.ne_iff.1 e
      obtain ⟨k, l⟩ := exists_lt_nsmul (abs_sub_pos.2 n) |F x.2 - F x.1|
      exact ⟨.replicate k e, by simpa using lt_add_of_lt_of_pos l p⟩)
    fun t u => ⟨t + u, fun x h => by simp at h ⊢; linarith [pos u x.1 x.2], fun x h => by simp at h ⊢; linarith [pos t x.1 x.2]⟩
  refine ⟨_, .sum (fun e => (nears_term s b e).small) t, fun S => ?_⟩
  have := continuous_typeAt s b; have := measurable_typeAt s b
  have int : Integrable (fun x => (t.map fun e => |typeAt B x e - B.pieceType S e|).sum + ε) (pieceLaw S) ∧
      ∫ x, (t.map fun e => |typeAt B x e - B.pieceType S e|).sum + ε ∂pieceLaw S = (t.map fun e => ∫ x, |typeAt B x e - B.pieceType S e| ∂pieceLaw S).sum + ε * S.size := by
    clear h
    induction t using Multiset.induction with
    | empty => simp [mul_comm]
    | cons e t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, add_assoc]
      exact ⟨.add (integrable_stone S) ih.1, by rw [integral_add (integrable_stone S) ih.1, ih.2]⟩
  refine le_trans ?_ ((norm_integral_le_of_norm_le (f := fun x => F (B.pieceType S) - F (typeAt B x)) int.1 (.of_forall fun x =>
    le_of_lt (h (a := (typeAt B x, B.pieceType S)) ⟨?_, fun e _ => ?_⟩))).trans int.2.le)
  · rw [integral_sub (integrable_const _) (integrable_stone S)]; simp
  · obtain ⟨Ω, _, _, φ, g⟩ := exists_at s x
    exact isTypeAt s b x g.toGood g.eq ▸ Family.type_mem_box _
  · obtain ⟨k, q⟩ := ((nears_term s b e).piece S).exists
    exact Set.mem_of_eq_of_mem q.symm ⟨rk_nonneg _, (rk_le_card _).trans (by simp)⟩

end GaussianFoundations.Nullstellensatz.Spectrum
