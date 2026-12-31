import Gln.GaussianModel.RankTwo.Planes.Codes.ReducedTests

noncomputable section
namespace RankTwoForms.Planes.Codes
open GaussianFoundations Maass Filter Reduction
open Fintype (card)
variable {τ : Scale} {Q : Width τ} {ι ι' : τ → Type} [∀ i, Fintype (ι i)] {T κ μ μ' : Type} [Finite κ] [Finite μ] {L K : Lin} [World L] {W : AllFields τ L}
  {J : Set Site} {c : κ → T} {c' : μ → T}

structure IsColourPreserving (J : Set Site) (c : κ → T) (c' : μ → T) (f : L.Map κ μ) : Prop where
  neutral : Neutral.HasMap f
  on : (On J).HasMap f
  mapsTo {X} : (∀ t, On Jᶜ (X t)) → ∀ x ∈ coloured c X, f x ∈ coloured c' X
  mod (V) : ∃ g : (Red V).Map κ μ, Reduces (red V) f g ∧ ∀ X, (∀ t, RedOn V Jᶜ (X t)) → ∀ x ∈ coloured c X, g x ∈ coloured c' X

theorem IsColourPreserving.comp [Finite μ'] {c'' : μ' → T} {f : L.Map κ μ} {g} (k : IsColourPreserving J c' c'' g) (h : IsColourPreserving J c c' f) : IsColourPreserving J c c'' (g.comp f) :=
  ⟨k.neutral.comp h.neutral, k.on.comp h.on, fun o x m => k.mapsTo o _ (h.mapsTo o x m), fun V =>
    let ⟨f, r, h⟩ := h.mod V; let ⟨g, s, k⟩ := k.mod V; ⟨g.comp f, s.comp r, fun X o x m => k X o _ (h X o x m)⟩⟩

theorem op_coloured [∀ i, DecidableEq (ι i)] {R} [RingClosed R] (𝒜 : Acts Q R K) {A : Space Q ι κ} {B : Space Q ι μ}
    (e : ∀ i u, c' (B.emb i u).1 = c (A.emb i u).1) {X} (s : ∀ t, 𝒜.Stable (X t)) (x) (h : x ∈ coloured c X) : 𝒜.op A B (fun _ => 1) x ∈ coloured c' X := by
  have := Fintype.ofFinite κ
  rw [mem_coloured] at *; intro k'
  rw [Acts.op_apply, ← Finset.sum_fn]; refine sum_mem fun k _ => ?_
  have E := Entries.part A B (Entries.one (P := R)) k' k
  by_cases o : c' k' = c k
  · exact s _ _ E _ (o ▸ h k)
  rw [𝒜.act_congr E (b := fun _ => 0) (.of_forall fun i => ?_)]; · simp
  ext p q
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  have := e i u
  simp only [Matrix.one_apply]; grind

theorem exists_colouredBase (F : Frame W Q) (l : F.sites ⊆ J) (A : Space Q ι κ) (B : Space Q ι' μ') (j : ∀ i, ι i ↪ ι' i) (r : μ' ≃ μ) (c : κ → T) (c' : μ → T)
    (e : ∀ i u, c' (r (B.emb i (j i u)).1) = c (A.emb i u).1) : ∃ f g, IsColourPreserving J c c' f ∧ IsColourPreserving J c' c g ∧ (∀ x ∈ F.sub A, g (f x) = x) ∧
      ∀ Z : L.Sub Unit, On F.sitesᶜ Z → ∀ x ∈ Z.pow κ, f x ∈ Z.pow μ := by
  classical
  let C : Space Q ι μ := ⟨fun i u => (B.emb i (j i u)).map r id, B.inj.mono fun i h => (r.injective.prodMap fun _ _ => id).comp (h.comp (j i).2)⟩
  have l := Set.compl_subset_compl.2 l
  have k {κ μ : Type} [Finite κ] [Finite μ] {c : κ → T} {c' : μ → T} (A : Space Q ι κ) (B : Space Q ι μ) (e : ∀ i u, c' (B.emb i u).1 = c (A.emb i u).1) :
      IsColourPreserving J c c' (F.op A B fun _ => 1) :=
    ⟨F.neutral_op A B .one, (F.on_op A B .one).mono fun _ _ _ h => On.mono h ‹_›, fun o => op_coloured _ e fun t => F.stable (On.mono (o t) l), fun V =>
      ⟨_, F.reduces A B .one, fun X o => op_coloured _ e fun t => F.stable_mod (o t _ ⟨RedOn.closed _, fun _ _ _ h => On.redOn (On.mono h l)⟩)⟩⟩
  refine ⟨_, _, k A C e, k C A fun i u => (e i u).symm, fun x h => ?_, fun Z o x => F.op_mem_pow _ _ .one (F.stable o)⟩
  simpa [F.op_op _ _ _ .one .one] using (F.mem_sub A).1 h

theorem nonempty_block {t : ℝ} (h : Q.Ratio (fun i => card (ι i)) t) (l : t < 1) : Nonempty (Space Q ι Unit) :=
  Space.nonempty ((h.eventually_lt_const l).mono fun i h => by simpa using ((div_lt_one (mod_cast Q.pos i)).1 h).le)

theorem exists_squeeze [Fintype T] {F F' : Frame W Q} (d : Disjoint F.sites F'.sites) {ι : T → τ → Type} [∀ t i, Fintype (ι t i)] (A : ∀ t, Space Q (ι t) κ)
    {z : ℝ} (p : 0 < z) (h : ∀ t, Q.Ratio (fun i => card (ι t i)) z) : ∃ (m : ℕ) (Z : L.Sub Unit) (f : L.Map (Fin m × T × κ) T) (g : _),
      Neutral Z ∧ On F'.sites Z ∧ m * rk Z = (4 * z)⁻¹ ∧ IsColourPreserving (F.sites ∪ F'.sites) (·.2.1) id f ∧ IsColourPreserving (F.sites ∪ F'.sites) id (·.2.1) g ∧
      ∀ x ∈ (F.sub (.pi A) ⊓ Z.pow _).right (Fin m), g (f x) = x := by
  obtain ⟨m, big⟩ := exists_nat_ge z⁻¹
  have m0 := (inv_pos.2 p).trans_le big
  rw [inv_le_iff_one_le_mul₀ p] at big
  have copies {ι : τ → Type} [∀ i, Fintype (ι i)] {t} (h : Q.Ratio (fun i => card (ι i)) t) (m : ℕ) : Q.Ratio (fun i => card (Fin m × ι i)) (m * t) :=
    (h.const_mul _).congr fun i => by simp [mul_div_assoc]
  have B t := (nonempty_space (copies (h t) m)).some
  have r : Q.Ratio (fun i => card (Fin ⌊(4 * (m * z))⁻¹ * Q i⌋₊)) (4 * (m * z))⁻¹ := by simpa only [Fintype.card_fin] using Q.ratio_floor (by positivity)
  obtain ⟨S⟩ := nonempty_block r (inv_lt_one_of_one_lt₀ (by linarith))
  obtain ⟨C⟩ := nonempty_block (copies r (⌊m * z⌋₊ + 1)) ((div_lt_one (by positivity)).2 (by push_cast; linarith [Nat.floor_le (zero_le_one.trans big)]))
  obtain ⟨f, g, a, b, e, s⟩ := exists_colouredBase (J := F.sites ∪ F'.sites) F (by simp) ((Space.pi A).copies (Fin m)) (.pi B)
    (fun _ => ⟨fun u => ⟨u.2.1, u.1, u.2.2⟩, Function.LeftInverse.injective (g := fun u => (u.2.1, ⟨u.1, u.2.2⟩)) fun _ => rfl⟩)
    (Equiv.prodPUnit _).symm (·.2.1) (·.1.1) fun _ _ => rfl
  obtain ⟨f', g', a', b', e', -⟩ := exists_colouredBase (J := F.sites ∪ F'.sites) F' (by simp) (S.copies (T × Fin (⌊m * z⌋₊ + 1))) (C.copies T)
    (fun _ => (Equiv.prodAssoc ..).toEmbedding) (Equiv.prodPUnit _) (·.1.1) id fun _ _ => rfl
  refine ⟨m, F'.sub S, _, _, F'.neutral_sub S, F'.on_sub S, by rw [F'.rk_sub S r]; field, a'.comp a, b.comp b', fun x h => ?_⟩
  rw [Lin.Sub.right_inf, ← Acts.sub_copies] at h
  have := s _ (On.compl (F'.on_sub S) d) x (by simpa using h.2)
  exact (congrArg g (e' (f x) (by simpa using fun t b => Lin.Sub.mem_pow.1 this ((t, b), ())))).trans (e x h.1)

end RankTwoForms.Planes.Codes
