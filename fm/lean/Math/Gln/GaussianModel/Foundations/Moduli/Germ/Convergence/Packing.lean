import Gln.GaussianModel.Foundations.Moduli.Germ.Convergence.Slabs

noncomputable section
namespace GaussianFoundations.Moduli.Germ
open Lin.Sub Set
variable {Ω : Lin} [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] {Φ : Ω.Sub (ι ⊕ Unit)} {Φ' : Ω.Sub (κ ⊕ Unit)} {ε : ℝ}

theorem exists_product (h : IsPacking Φ) (h' : IsPacking Φ') (i : Indep Φ Φ') : ∃ Ψ : Ω.Sub (ι × κ ⊕ Unit), IsPacking Ψ ∧
    (∀ P : Class Ω, P Φ → P Φ' → P Ψ) ∧ ∀ X, pack Ψ X = pack Φ (pack (packAlong ι Φ') X) := by
  let Ψ : Ω.Sub (ι × κ ⊕ Unit) := ((packAlong ι Φ').comap .fst ⊓ Φ.comap (.pull (Sum.map .inr id))).map (.pull (Sum.map .inl id))
  have mem x z : Sum.elim x z ∈ Ψ ↔ ∃ y, Sum.elim x y ∈ packAlong ι Φ' ∧ Sum.elim y z ∈ Φ := by
    have (x : ι × κ → Ω.M) (y : ι → Ω.M) (z : Unit → Ω.M) : (fun k => Sum.elim (Sum.elim x y) z (Sum.map .inr id k)) = Sum.elim y z ∧
      (fun k => Sum.elim (Sum.elim x y) z (Sum.map .inl id k)) = Sum.elim x z := by constructor <;> ext (_ | _) <;> rfl
    have ex {α β : Type} (P : (α ⊕ β → Ω.M) → Prop) : (∃ f, P f) ↔ ∃ a b, P (Sum.elim a b) :=
      ⟨fun ⟨f, h⟩ => ⟨f ∘ .inl, f ∘ .inr, by simpa⟩, fun ⟨_, _, h⟩ => ⟨_, h⟩⟩
    simp only [Ψ, Lin.Sub.mem_map, ex, Lin.Sub.mem_inf, Lin.Sub.mem_comap, Mat.pull_app, this, Sum.elim_inl, Sum.elim_eq_iff]
    exact ⟨by rintro ⟨_, y, _, h, rfl, rfl⟩; exact ⟨y, h⟩, fun ⟨y, h⟩ => ⟨x, y, z, h, rfl, rfl⟩⟩
  have p := h.packs; have p' := h'.along ι
  have P : Packs Ψ (packBase Φ' ⊓ packBase Φ) := by
    refine ⟨fun x => ?_, fun z => ?_, fun m => ?_⟩
    · rw [pow_inf, ← p'.unpack_top, ← p'.unpack_inf_pow (Indep.base ((Apart Φ).packAlong i.symm)), mem_unpack]
      simp only [mem, top_inf_eq, ← p.source]; grind
    · obtain ⟨y, m⟩ := p.target z; obtain ⟨x, k⟩ := p'.target y
      exact ⟨x, (mem ..).2 ⟨y, k, m⟩⟩
    · obtain ⟨y, k, m⟩ := (mem ..).1 m
      exact (p'.zero_iff k).trans (p.zero_iff m)
  have zero {f} (m : f ∈ Ψ) : (fun i => f (.inl i)) = 0 ↔ (fun i => f (.inr i)) = 0 := P.zero_iff (by convert m; ext (_ | _) <;> rfl)
  refine ⟨Ψ, ⟨⟨_, P.map_fst⟩, P.map_snd, ?_, ?_⟩, fun P a b => P.map (P.inf (P.comap (P.packAlong b)) (P.comap a)), fun X => ?_⟩
  iterate 2 exact le_bot_iff.1 fun f m => by have := zero m.1; have k := m.2; clear m mem P; simp_all [funext_iff]
  ext z; simp only [mem_pack, mem]; grind

theorem exists_unpacking (h : IsPacking Φ) : ∃ j : Ω.Sub Unit → Ω.Sub ι, Scales j (Nat.card ι) ∧ ∀ X, Indep X Φ → j (pack Φ X) = X := by
  have p := h.packs; have q := h.along ι; have := h.nonempty
  refine ⟨fun Y => pack (packAlong ι Φ) ((unpack Φ Y).left ι), ⟨Nat.cast_pos.2 Nat.card_pos, fun X Y => ?_, fun Y => ?_⟩, fun X i => ?_⟩
  · rw [p.unpack_inf, left_inf, q.pack_inf]
  · rw [← q.rk_unpack, q.unpack_pack, inf_eq_left.2 (by rw [← Lin.Sub.pow_left]; exact left_mono (p.unpack_le Y)), rk_left, p.rk_unpack]
  · beta_reduce; rw [p.unpack_pack, left_inf, Lin.Sub.pow_left, q.pack_inf_base, h.pack_left i]

theorem close_of_packed [Complete Ω] {Ψ : Ω.Sub (ι × κ ⊕ Unit)} (h : IsPacking Ψ) {V : Slabs (Ω.Sub ι)} {V' : Slabs (Ω.Sub κ)}
    (i : V.All (Indep · Ψ)) (i' : V'.All (Indep · Ψ)) (v : V.rough.Valid) (v' : V'.rough.Valid) (a : V.rough.Apart V'.rough)
    (C : (V.map (fun X => pack Ψ (X.left κ)) (Nat.card ι : ℝ)⁻¹).Close (V'.map (fun X => pack Ψ (X.right ι)) (Nat.card κ : ℝ)⁻¹) ε) :
    V.rough.Close ε V'.rough := by
  obtain ⟨j, s, inv⟩ := exists_unpacking h
  obtain ⟨_, _⟩ := nonempty_prod.1 h.nonempty
  have p : (Nat.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have p' : (Nat.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have e r : (V.map (fun X => pack Ψ (X.left κ)) (Nat.card ι : ℝ)⁻¹).map j (r * Nat.card ι) = V.map (·.left κ) r :=
    (V.map_map ..).trans (i.map_congr (fun X i => inv _ (by indep)) (by field_simp))
  have e' r : (V'.map (fun X => pack Ψ (X.right ι)) (Nat.card κ : ℝ)⁻¹).map j (r * Nat.card κ) = V'.map (·.right ι) r :=
    (V'.map_map ..).trans (i'.map_congr (fun X i => inv _ (by indep)) (by field_simp))
  obtain ⟨G, g⟩ := C.graph
  rw [Nat.card_prod, Nat.cast_mul] at s
  have g := s.isGraph (q := 1 * Nat.card ι) (q' := 1 * Nat.card κ) g (by simp)
  have n := s.near.2 C.left; have n' := s.near.2 C.right
  rw [e, e'] at g; rw [mul_comm, e, scales_left.near] at n; rw [e', scales_right.near] at n'
  exact g.rough.close a (n.rough v) (n'.rough v')

omit [Tensor Ω] in
theorem Slabs.All.rough {V : Slabs (Ω.Sub ι)} {P : Class Ω} (h : V.All (P ·)) : V.rough.In P :=
  have m i {Y} (k : P Y) : P (V.induce i Y) := P.inf (P.sup k (h _).2.2.2) (h _).2.2.2
  ⟨P.pi fun _ => (h _).2.2.2, fun _ => ⟨P.pi fun _ => m _ (h _).2.1, P.pi fun _ => m _ (h _).1, P.pi fun _ => m _ (h _).2.2.1⟩⟩

theorem Slabs.rough_perm (V : Slabs (Ω.Sub ι)) (g) : (V.map (perm g ·) 1).rough = V.rough.map (perm g ·) := by
  simp only [Slabs.rough, Rough.map, unit_map, one_mul, Lax.map_pi, A, X, M, induce, Hom.map_inf, Hom.map_sup]; rfl

theorem close_of_packed₂ [Complete Ω] {S} (h : IsPacking Φ) (h' : IsPacking Φ') (o : On S Φ) (o' : On Sᶜ Φ') {V : Slabs (Ω.Sub ι)} {V' : Slabs (Ω.Sub κ)}
    (i : V.All fun X => On S X ∧ Indep X Φ) (i' : V'.All fun X => On Sᶜ X ∧ Indep X Φ') (v : V.rough.Valid) (v' : V'.rough.Valid)
    (C : (V.map (pack Φ) (Nat.card ι : ℝ)⁻¹).Close (V'.map (pack Φ') (Nat.card κ : ℝ)⁻¹) ε) : V.rough.Close ε V'.rough := by
  obtain ⟨Ψ, p, m, e⟩ := exists_product h h' ⟨S, o, o'⟩
  refine close_of_packed p (i.imp fun X k => Indep.symm (m (Apart X) k.2.symm (Indep.symm ⟨S, k.1, o'⟩)))
    (i'.imp fun X k => Indep.symm (m (Apart X) ⟨S, o, k.1⟩ k.2.symm)) v v' ⟨S, (i.imp fun _ k => k.1).rough, (i'.imp fun _ k => k.1).rough⟩ ?_
  rwa [i.map_congr (g := pack Φ) (fun X k => by rw [e, h'.pack_left ⟨S, k.1, o'⟩]) rfl,
    i'.map_congr (g := pack Φ') (fun X k => by rw [e, h'.pack_right, h.packs.pack_pow ⟨S, o, Class.pack _ o' k.1⟩, pow_unit]) rfl]

end GaussianFoundations.Moduli.Germ
