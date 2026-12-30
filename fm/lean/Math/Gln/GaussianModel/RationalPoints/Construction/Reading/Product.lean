import Gln.GaussianModel.RationalPoints.Construction.Reading.InnerProducts

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Galois Topology
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap pi ker
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] {ι κ σ τ E U X : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] [Variety k X]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]

theorem commute_of_rk [Uncountable k] {Y : Type} [Variety k Y] {P : LPoint X K} {Q : LPoint Y K} [P.Full] [Q.Full]
    (h : ∀ j l, rk ((P.lines j).tens (Q.lines l)) = 1) : P.Commute Q := by
  have key {X Y : Type} [Variety k X] [Variety k Y] {P : LPoint X K} {Q : LPoint Y K} [P.Full] [Q.Full]
      (c : ∀ j l, ∀ a ∈ (P.point (Variety.proj · j)).ring, ∀ b ∈ (Q.point (Variety.proj · l)).ring, Commute b a) {μ : Type} [Finite μ]
      (F : Y → Submodule k (μ → k)) : P.Flat (Q F) := fun ι κ _ _ f A B a b e z n => by
    have := Fintype.ofFinite κ
    obtain ⟨m, r, s⟩ := LPoint.splits (P := P) (fun j r m => LPoint.mem_keepers (P := Q)
      (fun l => by rw [LPoint.lines, ← Q.point_line (.proj l)]; exact Point.mem_keepers.2 (c j l r m)) F) f a b e
    rw [mem_tens] at n
    exact mem_scalarMap.2 ⟨fun i => ∑ a, m i.1 a (z (a, i.2)), mem_tens.2 ⟨fun j => (s fun a => z (a, j)).1, fun i => fun_sum_mem fun a _ => r i a _ (n.2 a)⟩,
      funext fun i => by simpa using congrFun ((s _).2 (n.1 i.2)) i.1⟩
  have c j l a p b q := Point.commute_ring (P := P.point (Variety.proj · j)) (Q := Q.point (Variety.proj · l)) (a := a) (b := b)
    (by rw [P.point_line (.proj j), Q.point_line (.proj l)]; exact h j l) p q
  exact ⟨fun _ => key (fun j l a p b q => (c j l a p b q).symm) _, fun _ => key (fun l j b q a p => c j l a p b q) _⟩

namespace FlatSheafReading
variable {W : FlatSheaf k (Fin 2 → E) K} (y : FlatSheafReading σ W) {u : E}

section
variable {E' : Type} [AddCommGroup E'] [Module ℝ E'] [ShiftRightModule S E'] {K' : Lin} [Ranked K'] [Module k K'.M] [Linear k K'] {W' : FlatSheaf k (Fin 2 → E') K'}

def Extends (y' : FlatSheafReading τ W') (φ : Emb K' K) (e : τ → σ) : Prop :=
  ∀ H i j, (y.div H fun p => line (p (i, e j))) = φ (y'.div H fun p => line (p (i, j)))

variable {y} {y' : FlatSheafReading τ W'} {φ : Emb K' K} [φ.KeepsScalars k] {e : τ → σ}

theorem Extends.apply (h : y.Extends y' φ e) (H) {A : (Fin 2 × τ → M k) → Submodule k (ι → k)} (b : Subbundle A) :
    (y.div H fun p => A fun j => p (j.1, e j.2)) = φ (y'.div H A) := by
  have : ((y.div H).map fun p (j : Fin 2 × τ) => p (j.1, e j.2)) = (y'.div H).hom φ.toHom :=
    LPoint.ext_line (by simp) fun j => (LPoint.map_lines ..).trans (h H j.1 j.2)
  simpa [b] using congr($this A)

theorem Extends.point (h : y.Extends y' φ e) (H i) {a b} (r : ∀ p : σ → M k, M.row b p = M.row a fun j => p (e j)) {A : M k → Submodule k (ι → k)} (s : Subbundle A) :
    y.point H i b A = φ (y'.point H i a A) := by
  rw [y.point_apply s, y'.point_apply s, ← h.apply H (s.comp _)]; simp only [row_onAxis, r]

end

variable [Uncountable k] {E₁ E₂ : Type} [AddCommGroup E₁] [Module ℝ E₁] [ShiftRightModule S E₁] [AddCommGroup E₂] [Module ℝ E₂] [ShiftRightModule S E₂] {K₁ K₂ : Lin}
  [Ranked K₁] [Module k K₁.M] [Linear k K₁] [Ranked K₂] [Module k K₂.M] [Linear k K₂] {W₁ : FlatSheaf k (Fin 2 → E₁) K₁} {W₂ : FlatSheaf k (Fin 2 → E₂) K₂}
  {f₁ : ShiftEquivariantMap (Fin 2 → E) (Fin 2 → E₁)} {f₂ : ShiftEquivariantMap (Fin 2 → E) (Fin 2 → E₂)} {l : Emb K₁ K} {r : Emb K₂ K} {π₁ : E →+ E₁} {π₂ : E →+ E₂}

omit [Uncountable k] in
theorem rk_line (H j) : rk (y.div H fun p => line (p j)) = 1 := by rw [← LPoint.point_line _, Point.rk_line]

private theorem exists_joint {P : LPoint (Fin 2 × σ → M k) K} {Q : LPoint (Fin 2 × τ → M k) K} [P.Full] [Q.Full] (c : P.Commute Q) :
    ∃ R : LPoint (Fin 2 × (σ ⊕ τ) → M k) K, R.Full ∧ 
      (∀ φ : (Fin 2 × σ → M k) → M k, Morphism φ → (R fun p => line (φ fun j => p (j.1, .inl j.2))) = P fun p => line (φ p)) ∧
      ∀ φ : (Fin 2 × τ → M k) → M k, Morphism φ → (R fun p => line (φ fun j => p (j.1, .inr j.2))) = Q fun p => line (φ p) := by
  have m : Morphism fun (p : (Fin 2 × σ → M k) × (Fin 2 × τ → M k)) (j : Fin 2 × (σ ⊕ τ)) => j.2.elim (fun a => p.1 (j.1, a)) fun a => p.2 (j.1, a) :=
    .pi fun ⟨i, j⟩ => by cases j <;> dsimp <;> fun_prop
  refine ⟨(P.prod Q).map _ m, inferInstance, fun φ n => ?_, fun φ n => ?_⟩ <;> rw [LPoint.map_apply _ m (Subbundle.line.comp _)]
  exacts [by simpa using c.prod_fst (n.pull .line), by simpa using c.prod_snd (n.pull .line)]

theorem exists_prod (y₁ : FlatSheafReading σ W₁) (y₂ : FlatSheafReading τ W₂) (p : W.IsProduct W₁ W₂ f₁ f₂ l r) (e₁ : ∀ x i, f₁ x i = π₁ (x i)) (e₂ : ∀ x i, f₂ x i = π₂ (x i)) :
    ∃ y : FlatSheafReading (σ ⊕ τ) W, y.Extends y₁ l .inl ∧ y.Extends y₂ r .inr := by
  have := p.scalars_left; have := p.scalars_right
  have c H : ((y₁.div H).hom l.toHom).Commute ((y₂.div H).hom r.toHom) := commute_of_rk fun _ _ => by simp [p.rk_tens, rk_line]
  choose P full a b using fun H => exists_joint (c H)
  simp only [LPoint.hom_apply] at a b
  have a₁ H i j := a H _ (.apply (i, j))
  have b₁ H i j := b H _ (.apply (i, j))
  dsimp only at a₁ b₁
  refine ⟨⟨⟨P, full, fun H n => LPoint.ext_line (by simp) ?_⟩, ?_, ?_, ?_⟩, a₁, b₁⟩
  · rintro ⟨i, j | j⟩ <;> rw [LPoint.map_lines] <;> simp only [LPoint.lines, Variety.proj_pi]
    · rw [a₁, a _ _ ((Morphism.apply (i, j)).nsmul n), y₁.div_apply H n (Subbundle.line.comp _)]
    · rw [b₁, b _ _ ((Morphism.apply (i, j)).nsmul n), y₂.div_apply H n (Subbundle.line.comp _)]
  · rintro H ⟨i, j | j⟩ x <;> simp only [a₁, b₁]
    exacts [p.fin_left (y₁.fin_line ..), p.fin_right (y₂.fin_line ..)]
  · rintro H i (j | j) x z <;> simp only [a₁, b₁]
    exacts [p.neutral_left (y₁.axis H i j (by simp [e₁, z])), p.symm.neutral_left (y₂.axis H i j (by simp [e₂, z]))]
  · rintro H (j | j) x z
    · rw [a H _ (.sub (.apply (0, j)) (.apply (1, j)))]; exact p.neutral_left (y₁.diag H j (by simp [e₁, z]))
    · rw [b H _ (.sub (.apply (0, j)) (.apply (1, j)))]; exact p.symm.neutral_left (y₂.diag H j (by simp [e₂, z]))

variable {y}

omit [Uncountable k] in
theorem Invariant.left {y₁ : FlatSheafReading τ W₁} {G} (h : y₁.Invariant G) (p : W.IsProduct W₁ W₂ f₁ f₂ l r)
    (e : ∀ H j, (∃ i, (y.div H).lines j = l ((y₁.div H).lines i)) ∨ ∃ A, (y.div H).lines j = r A) : y.Invariant (l G) := by
  refine ⟨fun _ => p.neutral_left (h.1 _), fun H j => ?_⟩
  obtain ⟨i, e⟩ | ⟨A, e⟩ := e H j
  · rw [e, ← l.map_pow, ← l.map_inf, l.rk_eq, l.rk_eq, h.2 H i]
  · rw [e, ← tens_unit, rk_reindex, p.symm.rk_tens, ← r.rk_eq, ← e, l.rk_eq]; simp [LPoint.lines, rk_line]

theorem Labelled.scale_left {y₁ : FlatSheafReading τ W₁} {g} (h : y₁.Labelled (π₁ u) g) (p : W.IsProduct W₁ W₂ f₁ f₂ l r) (e₁ : ∀ x i, f₁ x i = π₁ (x i))
    (i : ∀ {G}, y₁.Invariant G → y.Invariant (l G)) {a b} (e : y.point 1 0 b pencil = l (y₁.point 1 0 a pencil)) :
    Scale y.Invariant (y.eta 1 b · u) fun s => (g.map (rowHeight a)).image l (.Iic s) := scale_of_label (fun _ => i (h.invariant_map _)) fun s => by
  have x : f₁ (Pi.single 0 u) = Pi.single 0 (π₁ u) := by simp [funext_iff, e₁]
  have n := (h.invariant {m | rowHeight a m ≤ s}).fin (f₁ (Pi.single 0 u))
  have f := y₁.fin_point (x := f₁ (Pi.single 0 u)) (H := 1) (i := 0) (a := a) (A := pencil)
  have t : W₁.IsStep (f₁ (Pi.single 0 u)) (y₁.point 1 0 a pencil) s (g {m | rowHeight a m ≤ s}) := by simpa [x] using h.step 1 0 a s
  obtain ⟨a, b, c, d⟩ := t
  rw [← p.h1_left ⟨by in_class, by in_class, by simp⟩] at a d
  rw [← p.h0_left ⟨by in_class, by in_class, by simp⟩] at b c
  rw [e, Label.image_apply, g.map_apply measurableSet_Iic]
  exact ⟨by simpa using! a, by simpa using! b, by simpa using! c, by simpa using! d⟩

theorem Labelled.exists_prod [Complete K] [FiniteDimensional ℝ E] [S.Growth] {y₁ : FlatSheafReading σ W₁} {y₂ : FlatSheafReading τ W₂} {g₁ g₂}
    (h₁ : y₁.Labelled (π₁ u) g₁) (h₂ : y₂.Labelled (π₂ u) g₂) (flat : W.IsFlat) (p : W.IsProduct W₁ W₂ f₁ f₂ l r) (e₁ : ∀ x i, f₁ x i = π₁ (x i))
    (e₂ : ∀ x i, f₂ x i = π₂ (x i)) : ∃ (y : FlatSheafReading (σ ⊕ τ) W) (g : _), y.Labelled u g ∧ y.Extends y₁ l .inl ∧ y.Extends y₂ r .inr ∧
      (∃ c, g.map (·.submatrix .inl .inl) c = g₁.image l) ∧ ∃ c, g.map (·.submatrix .inr .inr) c = g₂.image r := by
  classical
  have := p.scalars_left; have := p.scalars_right
  obtain ⟨y, x₁, x₂⟩ := y₁.exists_prod y₂ p e₁ e₂
  have i₁ {G} (h : y₁.Invariant G) : y.Invariant (l G) := h.left p fun | H, (i, .inl j) => .inl ⟨(i, j), x₁ H i j⟩ | H, (i, .inr j) => .inr ⟨_, x₂ H i j⟩
  have i₂ {G} (h : y₂.Invariant G) : y.Invariant (r G) := h.left p.symm fun | H, (i, .inr j) => .inl ⟨(i, j), x₂ H i j⟩ | H, (i, .inl j) => .inr ⟨_, x₁ H i j⟩
  have s₁ a b r := h₁.scale_left (a := a) (b := b) p e₁ i₁ (x₁.point 1 0 r .pencil)
  have s₂ a b r := h₂.scale_left (a := a) (b := b) p.symm e₂ i₂ (x₂.point 1 0 r .pencil)
  obtain ⟨g, h⟩ := y.exists_labelled (u := u) flat <| by
    rintro (j | j) G p
    · rw [(p.scale flat).unique (s₁ (Pi.single j 1) _ (by simp))]; exact fun s => ⟨_, i₁ (h₁.invariant_map _), Label.isCompl _ measurableSet_Iic⟩
    · rw [(p.scale flat).unique (s₂ (Pi.single j 1) _ (by simp))]; exact fun s => ⟨_, i₂ (h₂.invariant_map _), Label.isCompl _ measurableSet_Iic⟩
  have key {ρ : Type} [Fintype ρ] (e : ρ → σ ⊕ τ) (g' : Label K (Matrix ρ ρ ℂ)) (p : ∀ᵐ m ∂g'.law, m.IsHermitian) (i : ∀ B, y.Invariant (g' B))
      (b : (ρ → GaussianInt) → _) (r : ∀ a m, rowHeight a (m.submatrix e e) = rowHeight (b a) m)
      (s : ∀ a, Scale y.Invariant (y.eta 1 (b a) · u) fun s => g' (rowHeight a ⁻¹' .Iic s)) : ∃ c, g.map (·.submatrix e e) c = g' := by
    have c : Measurable fun m : Matrix _ _ ℂ => m.submatrix e e := measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun l => Isotropic.measurable_entry (e j) (e l)
    refine ⟨c, ext_rows ?_ p fun a => ?_⟩
    · simp only [Matrix.IsHermitian.ext_iff, ae_all_iff]
      exact fun j l => (ae_map_iff c.aemeasurable (measurableSet_eq_fun (continuous_star.measurable.comp (Isotropic.measurable_entry l j))
        (Isotropic.measurable_entry j l))).2 (h.2.mono fun _ p => p.1.apply ..)
    · simp only [Label.map_map, r]
      exact (s a).label_unique h.invariant_map (Scale.forall_events y.isLat y.closed_invariant (by simp [i])) (congrFun ((h.scale _).unique (s a))) (by simp)
  exact ⟨y, g, h, x₁, x₂,
    key _ _ (h₁.2.mono fun _ p => p.1) (fun B => i₁ (h₁.1 B)) (Sum.elim · 0) (by simp [rowHeight]) fun a => by simpa using s₁ a (Sum.elim a 0) (by simp [M.row]),
    key _ _ (h₂.2.mono fun _ p => p.1) (fun B => i₂ (h₂.1 B)) (Sum.elim 0) (by simp [rowHeight]) fun a => by simpa using s₂ a (Sum.elim 0 a) (by simp [M.row])⟩

end FlatSheafReading
end GaussianFoundations.Points.Construction
