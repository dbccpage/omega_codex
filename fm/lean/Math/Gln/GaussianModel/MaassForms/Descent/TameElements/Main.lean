import Gln.GaussianModel.MaassForms.Descent.TameElements.CoordinateAlgebra

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

namespace Elements
variable {L L' : Lin} [Tensor L] [Tensor L'] {ι κ : Type} [Finite ι] [Finite κ]

theorem exists_fEmb (r : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι → Prop) (total : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), ∃ Y, r X Y)
    (rank : ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {Y}, r X Y → rk Y = rk X)
    (inf : ∀ {ι : Type} [Finite ι] {X X' : L.Sub ι} {Y Y'}, r X Y → r X' Y' → r (X ⊓ X') (Y ⊓ Y'))
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y}, r X Y → r (X.map f) (Y.map f))
    (comap : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y}, r X Y → r (X.comap f) (Y.comap f))
    (move : ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι} {Y}, r X Y → r (perm g X) (perm g Y)) :
    ∃ σ : SitedFieldEmbedding L L', ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {Y}, r X Y → σ X = Y := by
  choose σ s using @total
  have e {ι : Type} [Finite ι] {X : L.Sub ι} {Y} (h : r X Y) : σ X = Y := by
    have := rank (inf (s X) h)
    rw [inf_idem] at this
    exact (eq_of_le_of_rk_le inf_le_left (by rw [this, rank (s X)])).symm.trans (eq_of_le_of_rk_le inf_le_right (by rw [this, rank h]))
  exact ⟨⟨⟨.mk' σ (fun X Y => e (inf (s X) (s Y))) (fun f X => e (map f (s X))) fun f X => e (comap f (s X)), fun X => rank (s X)⟩,
    fun g X => e (move g (s X))⟩, e⟩

variable (G : HaarGroup) (k₀ : Lin) [Tensor k₀] [Complete k₀] in
structure Setting where
  (S S' : Scene G)
  j : SitedFieldEmbedding k₀ S.Ω
  j' : SitedFieldEmbedding k₀ S'.Ω
  φ : Frobenius k₀
  e : G ≃ₜ* G
  F : SubField S.Ω
  far : Tendsto e (farAt G S'.x) (farAt G S.x)

variable {G : HaarGroup} {k₀ : Lin} [Tensor k₀] [Complete k₀] (D : Setting G k₀)

namespace Setting

structure Good (A : ℤ → D.S.Ω.Sub ι) (A' : ℤ → D.S'.Ω.Sub ι) (b : G → k₀.Sub ι) : Prop where
  left : IsCoordinate D.S.v D.j D.φ D.S.x A b
  right : IsCoordinate D.S'.v D.j' D.φ D.S'.x A' fun g => b (D.e g)
  mem (n g) : D.F (D.S.v.tr g (A n))

namespace Good
variable {D} {A B : ℤ → D.S.Ω.Sub ι} {A' B' : ℤ → D.S'.Ω.Sub ι} {b c : G → k₀.Sub ι} (h : D.Good A A' b)
include h

protected theorem inf (k : D.Good B B' c) : D.Good (fun n => A n ⊓ B n) (fun n => A' n ⊓ B' n) fun g => b g ⊓ c g :=
  ⟨h.1.inf k.1, h.2.inf k.2, fun n g => (D.S.v.tr g).map_inf (h.1.bdl n).1 (k.1.bdl n).1 ▸ D.F.inf (h.3 n g) (k.3 n g)⟩

protected theorem map (f : Mat ι κ) : D.Good (fun n => (A n).map f) (fun n => (A' n).map f) fun g => (b g).map f :=
  ⟨h.1.map f, h.2.map f, fun n g => (D.S.v.tr g).map_map f (h.1.bdl n).1 ▸ D.F.map (h.3 n g)⟩

protected theorem comap (f : Mat κ ι) : D.Good (fun n => (A n).comap f) (fun n => (A' n).comap f) fun g => (b g).comap f :=
  ⟨h.1.comap f, h.2.comap f, fun n g => (D.S.v.tr g).map_comap f (h.1.bdl n).1 ▸ D.F.comap (h.3 n g)⟩

protected theorem perm (σ) : D.Good (fun n => perm σ (A n)) (fun n => perm σ (A' n)) fun g => perm σ (b g) :=
  ⟨h.1.perm σ, h.2.perm σ, fun n g => (D.S.v.tr g).map_perm σ (h.1.bdl n).1 ▸ D.F.perm_mem σ (h.3 n g)⟩

protected theorem tr (u : G) : D.Good (fun n => D.S.v.tr u (A n)) (fun n => D.S'.v.tr (D.e.symm u) (A' n)) fun g => b (u * g) :=
  ⟨h.1.tr u, by simpa using h.2.tr (D.e.symm u), fun n g => by rw [D.S.v.tr_tr _ _ (h.1.bdl n).1]; exact h.3 ..⟩

theorem frob (m : ℤ) : D.Good (fun n => A (n + m)) (fun n => A' (n + m)) fun g => D.φ.pow m (b g) := ⟨h.1.frob m, h.2.frob m, fun _ => h.3 _⟩

end Good

theorem exists_lin (top : ∀ (ι : Type) [Finite ι], ∃ A A' b, D.Good (ι := ι) A A' b ∧ A 0 = ⊤) :
    ∃ (R : Lin) (_ : Tensor R) (ρ : SitedFieldEmbedding R D.S.Ω) (ρ' : SitedFieldEmbedding R D.S'.Ω) (φ : ℤ → SitedFieldEmbedding R R), ∀ {ι : Type} [Finite ι],
      (∀ X : R.Sub ι, ∃ A A' b, D.Good A A' b ∧ A 0 = ρ X) ∧ ∀ {A A' b}, D.Good (ι := ι) A A' b →
        (∃ X, A 0 = ρ X) ∧ ∀ {X}, A 0 = ρ X → ρ' X = A' 0 ∧ ∀ n, A n = ρ (φ n X) := by
  obtain ⟨R, _, ρ, r, s⟩ : ∃ (R : Lin) (_ : Tensor R) (ρ : SitedFieldEmbedding R D.S.Ω), (∀ {ι : Type} [Finite ι] (X : R.Sub ι), ∃ A A' b, D.Good A A' b ∧ A 0 = ρ X) ∧
      ∀ {ι : Type} [Finite ι] {A A' b}, D.Good (ι := ι) A A' b → ∃ X, A 0 = ρ X := by
    let P : Class D.S.Ω := ⟨fun X => ∃ A A' b, D.Good A A' b ∧ A 0 = X, top _, fun ⟨_, _, _, h, e⟩ ⟨_, _, _, k, e'⟩ => ⟨_, _, _, h.inf k, by rw [← e, ← e']⟩,
      fun ⟨_, _, _, h, e⟩ => ⟨_, _, _, h.map _, congrArg _ e⟩, fun ⟨_, _, _, h, e⟩ => ⟨_, _, _, h.comap _, congrArg _ e⟩⟩
    have p {ι : Type} [Finite ι] (g) {X : D.S.Ω.Sub ι} : P X → P (perm g X) := fun ⟨_, _, _, h, e⟩ => ⟨_, _, _, h.perm g, by rw [← e]⟩
    let t := P.linTensor p
    exact ⟨P.lin, t, ⟨P.emb, P.incl_perm p⟩, P.incl_mem, fun h => ⟨P.toLin _ ⟨_, _, _, h, rfl⟩, rfl⟩⟩
  obtain ⟨ρ', e'⟩ := exists_fEmb (L := R) (fun X Y => ∃ A A' b, D.Good A A' b ∧ A 0 = ρ X ∧ A' 0 = Y)
    (fun X => let ⟨_, _, _, h, e⟩ := r X; ⟨_, _, _, _, h, e, rfl⟩)
    (fun ⟨_, _, _, h, a, b⟩ => by simpa [a, b] using tendsto_nhds_unique (h.2.tendsto_rk 0) ((h.1.tendsto_rk 0).comp D.far))
    (fun ⟨_, _, _, h, a⟩ ⟨_, _, _, k, b⟩ => ⟨_, _, _, h.inf k, by simp [a, b]⟩) (fun f _ _ ⟨_, _, _, h, a⟩ => ⟨_, _, _, h.map f, by simp [a]⟩)
    (fun f _ _ ⟨_, _, _, h, a⟩ => ⟨_, _, _, h.comap f, by simp [a]⟩) fun g _ _ ⟨_, _, _, h, a⟩ => ⟨_, _, _, h.perm g, by simp [a]⟩
  choose φ e using fun n => exists_fEmb (L := R) (L' := R) (fun X Y => ∃ A A' b, D.Good A A' b ∧ A 0 = ρ X ∧ A n = ρ Y)
    (fun X => let ⟨_, _, _, h, e⟩ := r X; (s (h.frob n)).imp fun _ y => ⟨_, _, _, h, e, by simpa using y⟩)
    (fun ⟨_, _, _, h, a, b⟩ => by simpa [a, b] using tendsto_nhds_unique (h.1.tendsto_rk n) (h.1.tendsto_rk 0))
    (fun ⟨_, _, _, h, a⟩ ⟨_, _, _, k, b⟩ => ⟨_, _, _, h.inf k, by simp [a, b]⟩) (fun f _ _ ⟨_, _, _, h, a⟩ => ⟨_, _, _, h.map f, by simp [a]⟩)
    (fun f _ _ ⟨_, _, _, h, a⟩ => ⟨_, _, _, h.comap f, by simp [a]⟩) fun g _ _ ⟨_, _, _, h, a⟩ => ⟨_, _, _, h.perm g, by simp [a]⟩
  refine ⟨R, ‹_›, ρ, ρ', φ, ⟨r, fun h => ⟨s h, fun a => ⟨e' ⟨_, _, _, h, a, rfl⟩, fun n => ?_⟩⟩⟩⟩
  obtain ⟨Y, y⟩ := s (h.frob n)
  rw [zero_add] at y
  rwa [e n ⟨_, _, _, h, a, y⟩]

theorem exists_frobenius (top : ∀ (ι : Type) [Finite ι], ∃ A A' b, D.Good (ι := ι) A A' b ∧ A 0 = ⊤) :
    ∃ (R : Lin) (_ : Tensor R) (ρ : SitedFieldEmbedding R D.S.Ω) (ρ' : SitedFieldEmbedding R D.S'.Ω) (φ : Frobenius R), φ.q = D.φ.q ∧
      (∀ {ι : Type} [Finite ι] (X : R.Sub ι), ∃ b, D.Good (fun n => ρ (φ.pow n X)) (fun n => ρ' (φ.pow n X)) b) ∧
      ∀ {ι : Type} [Finite ι] {A A' b}, D.Good (ι := ι) A A' b → ∃ X, ∀ n, ρ (φ.pow n X) = A n ∧ ρ' (φ.pow n X) = A' n := by
  obtain ⟨R, _, ρ, ρ', φ, h⟩ := D.exists_lin top
  have e {ι : Type} [Finite ι] {A A' b X} (g : D.Good (ι := ι) A A' b) (a : A 0 = ρ X) (n) : ρ (φ n X) = A n ∧ ρ' (φ n X) = A' n :=
    have := ((h.2 g).2 a).2 n
    ⟨this.symm, by simpa using ((h.2 (g.frob n)).2 (X := φ n X) (by simpa)).1⟩
  refine ⟨R, ‹_›, ρ, ρ', ⟨φ, fun X => ?_, fun m n X => ?_, _, D.φ.one_lt⟩, rfl, fun X => ?_, fun g => (h.2 g).1.imp fun _ => e g⟩ <;>
    obtain ⟨A, A', b, g, a⟩ := h.1 X
  · rw [← ρ.eq_iff, (e g a 0).1, a]
  · rw [← ρ.eq_iff, (e g a _).1, (e (g.frob n) (by simp [e g a]) m).1]
  · exact ⟨b, by simpa only [e g a]⟩

end Setting
end Elements

theorem exists_tame {G : HaarGroup} {k₀ : Lin} [Tensor k₀] [Complete k₀] [IsRich k₀] (S S' : Scene G) {j : SitedFieldEmbedding k₀ S.Ω} {j' : SitedFieldEmbedding k₀ S'.Ω}
    {φ : Frobenius k₀} (e : G ≃ₜ* G) {I : Type} {A A'} {b : I → G → k₀.Sub Unit} (F : SubField S.Ω) (far : farAt G S'.x = (farAt G S.x).comap e)
    (c : AreCoordinates S.v j φ S.x A b) (c' : AreCoordinates S'.v j' φ S'.x A' fun i g => b i (e g)) (l : j.range ≤ F)
    (m : ∀ i n g, F (S.v.tr g (A i n))) :
    ∃ (R : Lin) (_ : Tensor R) (𝒯 : Tame G k₀ R) (ρ : SitedFieldEmbedding R S.Ω) (ρ' : SitedFieldEmbedding R S'.Ω), 𝒯.Realises S (.refl G) ρ ∧ 𝒯.Realises S' e ρ' ∧
      (∀ i n, ∃ B, ρ B = A i n ∧ ρ' B = A' i n) ∧ ∀ (ι : Type) [Finite ι], (∀ A : R.Sub ι, F (ρ A)) ∧
        ∀ X : k₀.Sub ι, ρ (𝒯.const X) = j X ∧ ρ' (𝒯.const X) = j' X ∧ ∀ n, 𝒯.frob.pow n (𝒯.const X) = 𝒯.const (φ.pow n X) := by
  let D : Elements.Setting G k₀ := ⟨S, S', j, j', φ, e, F, far ▸ tendsto_comap⟩
  have const {ι : Type} [Finite ι] (X : k₀.Sub ι) : D.Good (fun n => j (φ.pow n X)) (fun n => j' (φ.pow n X)) fun _ => X :=
    ⟨.of_const c.const X, .of_const c'.const X, fun n g => (S.v.val_const (g • S.v.pt) (c.const (φ.pow n X))).symm.subst (l (j.range_self _))⟩
  obtain ⟨R, _, ρ, ρ', ψ, q, good, all⟩ := D.exists_frobenius fun _ _ => ⟨_, _, _, const ⊤, by simp⟩
  dsimp only [D] at ρ ρ'
  choose value good using @good
  choose tr t using fun (ι : Type) (_ : Finite ι) g (X : R.Sub ι) => all ((good X).tr g)
  obtain ⟨i, s⟩ := Elements.exists_fEmb (L := k₀) (L' := R) (fun X Y => ∀ n, ρ (ψ.pow n Y) = j (φ.pow n X) ∧ ρ' (ψ.pow n Y) = j' (φ.pow n X))
    (fun X => all (const X)) (fun h => by simpa using congrArg rk (h 0).1) (by simp +contextual) (by simp +contextual) (by simp +contextual)
    (by simp +contextual)
  replace s (ι : Type) [Finite ι] (n) (X : k₀.Sub ι) : ρ (ψ.pow n (i X)) = j (φ.pow n X) ∧ ρ' (ψ.pow n (i X)) = j' (φ.pow n X) :=
    let ⟨_, y⟩ := all (const X); s y ▸ y n
  have s₀ {ι : Type} [Finite ι] (X : k₀.Sub ι) : ρ (i X) = j X ∧ ρ' (i X) = j' X := by simpa only [Frobenius.pow_zero] using s ι 0 X
  have co (a) := all (show D.Good _ _ _ from ⟨c.coordinate a, c'.coordinate a, m a⟩)
  refine ⟨R, ‹_›, ⟨i, ψ, farAt G S.x, value, @tr, fun n g X => ρ.eq_iff.1 ?_⟩, ρ, ρ',
    Elements.realises (j.range_le.2 @c.const) q (fun ι _ n X => (s ι n X).1) (fun X => (good X).1) comap_id.symm (fun g X => ?_) c.separates
      (Set.range_subset_iff.2 fun a => let ⟨_, h⟩ := co a; ⟨_, (h 0).1⟩),
    Elements.realises (j'.range_le.2 @c'.const) q (fun ι _ n X => (s ι n X).2) (fun X => (good X).2) far (fun g X => ?_) c'.separates
      (Set.range_subset_iff.2 fun a => let ⟨_, h⟩ := co a; ⟨_, (h 0).2⟩),
    fun a n => let ⟨_, h⟩ := co a; ⟨_, h n⟩, fun ι _ => ⟨fun X => ?_, fun X => ⟨(s₀ X).1, (s₀ X).2, fun n => ρ.eq_iff.1 ((s ι n X).1.trans (s₀ _).1.symm)⟩⟩⟩
  · rw [(t _ _ g X n).1]; simpa only [ψ.pow_zero] using (t _ _ g (ψ.pow n X) 0).1.symm
  · simpa [ψ.pow_zero] using (t _ _ g X 0).1.symm
  · simpa [ψ.pow_zero, D] using (t _ _ (e g) X 0).2.symm
  · simpa [ψ.pow_zero, D, S.v.tr_one (S.W.field _)] using (good X).mem 0 1

end Maass.Descent
