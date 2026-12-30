import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.FlatModuleNumbers.PolynomialExtension

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Numbers
open Filter Set
variable {M M' : Weights} {C C' : Coefficients} {δ ε γ : M.Vert} {a c : M.Λ} {U : Set C.X} {U' : Set C'.X} {n n' : ℕ}

theorem nonneg_left (h : δ ⊓ ε = 0) : 0 ≤ δ := h ▸ inf_le_left
theorem nonneg_right (h : δ ⊓ ε = 0) : 0 ≤ ε := h ▸ inf_le_right

theorem inf_nsmul (h : δ ⊓ ε = 0) (n : ℕ) : n • ε ⊓ δ = 0 := by
  refine le_antisymm ?_ (le_inf (nsmul_nonneg (nonneg_right h) n) (nonneg_left h))
  induction n with
  | zero => simp
  | succ n k =>
    refine (le_inf inf_le_right (sub_nonpos.1 (le_trans (le_inf ?_ ?_) k))).trans h.le
    · simp [succ_nsmul]
    · exact (sub_le_self _ (nonneg_right h)).trans inf_le_right

variable (F : Factor M C) (F' : Factor M C')

@[simp] theorem bump_empty : F.bump ∅ = 0 := by simpa using F.bump_union (U := ∅) (U' := ∅) .empty .empty (by simp)

theorem cut {ι : Type} {κ : C.X → ι} (fin : (range κ).Finite) (k : ∀ i, MeasurableSet (κ ⁻¹' {i})) (m : MeasurableSet U) (p : M.Vert → Prop)
    (zero : p 0) (one : ∀ x ∈ U, ∀ δ, 0 ≤ δ → δ ≤ n • F.bump (U ∩ κ ⁻¹' {κ x}) → p δ)
    (add : ∀ δ ε, 0 ≤ δ → 0 ≤ ε → (∀ j, U ⊆ C.colour ⁻¹' {j} → δ ⊓ ε = 0) → p δ → p ε → p (δ + ε)) (h : 0 ≤ δ) (l : δ ≤ n • F.bump U) : p δ := by
  classical
  suffices ∀ (s : Finset ι) δ, 0 ≤ δ → δ ≤ n • F.bump (U ∩ κ ⁻¹' s) → p δ from this fin.toFinset δ h (by simpa)
  have z (δ) (h : 0 ≤ δ) (l : δ ≤ n • F.bump ∅) : p δ := h.antisymm (by simpa using l) ▸ zero
  intro s
  induction s using Finset.induction with
  | empty => simpa using z
  | insert i s o ih =>
    intro δ h l
    have mi := m.inter (k i)
    have ms : MeasurableSet (U ∩ κ ⁻¹' s) := m.inter (by simpa using s.measurableSet_biUnion fun i _ => k i)
    have d : Disjoint (U ∩ κ ⁻¹' {i}) (U ∩ κ ⁻¹' s) := by grind
    rw [Finset.coe_insert, insert_eq, preimage_union, inter_union_distrib_left, F.bump_union mi ms d, smul_add] at l
    have h₁ := le_inf h (nsmul_nonneg (F.bump_nonneg mi) n)
    have h₂ : 0 ≤ δ - δ ⊓ n • F.bump (U ∩ κ ⁻¹' {i}) := by simp
    have l₂ : δ - δ ⊓ n • F.bump (U ∩ κ ⁻¹' {i}) ≤ n • F.bump (U ∩ κ ⁻¹' s) := by
      rw [sub_le_comm]; exact le_inf (sub_le_self _ (nsmul_nonneg (F.bump_nonneg ms) n)) (sub_le_iff_le_add.2 l)
    refine add_sub_cancel _ δ ▸ add _ _ h₁ h₂ (fun j c => le_antisymm ?_ (le_inf h₁ h₂)) ?_ (ih _ h₂ l₂)
    · exact (inf_le_inf inf_le_right l₂).trans (inf_nsmul (inf_nsmul (F.bump_inf (j := j) mi ms d (by grind)) n) n).le
    · obtain e | ⟨x, u, rfl⟩ := (U ∩ κ ⁻¹' {i}).eq_empty_or_nonempty
      exacts [z _ h₁ (e ▸ inf_le_right), one x u _ h₁ inf_le_right]

theorem measurable_colour (j) : MeasurableSet (C.colour ⁻¹' {j}) := C.measurable_colour (.singleton j)

theorem cut_colours (p : M.Vert → Prop) (zero : p 0) (add : ∀ δ ε, 0 ≤ δ → 0 ≤ ε → p δ → p ε → p (δ + ε)) (h : 0 ≤ δ)
    (one : ∀ ε j (n : ℕ), 0 ≤ ε → ε ≤ δ → ε ≤ n • F.bump (C.colour ⁻¹' {j}) → p ε) : p δ := by
  obtain ⟨n, l⟩ := M.le_unit δ
  exact cut F (n := n) (toFinite _) measurable_colour .univ (fun ε => ε ≤ δ → p ε) (fun _ => zero)
    (fun x _ ε h l k => one ε (C.colour x) n h k (by simpa using l))
    (fun _ _ h k _ a b l => add _ _ h k (a ((le_add_of_nonneg_right k).trans l)) (b ((le_add_of_nonneg_left h).trans l))) h (F.bump_univ ▸ l) le_rfl

def Adds {A : Type} [Add A] (D : M.Vert → A) : Prop := ∀ ⦃δ ε⦄, δ ⊓ ε = 0 → D (δ + ε) = D δ + D ε

theorem Adds.zero {A : Type} [AddCommGroup A] {D : M.Vert → A} (h : Adds D) : D 0 = 0 := by simpa using h (inf_idem 0)

def Fits (a : M.Λ) (δ : M.Vert) : Prop := a ∈ M.nef ∧ ∃ ε, δ ⊓ ε = 0 ∧ a + M.wt (δ + ε) ∈ M.nef

theorem Fits.nonneg : Fits a δ → 0 ≤ δ := fun ⟨_, _, h, _⟩ => nonneg_left h

theorem Fits.add : Fits a δ → c ∈ M.nef → Fits (a + c) δ := fun ⟨m, ε, h, n⟩ k => ⟨add_mem m k, ε, h, add_right_comm a _ c ▸ add_mem n k⟩

theorem Fits.left : Fits a (δ + ε) → δ ⊓ ε = 0 → Fits a δ := fun ⟨m, γ, h, n⟩ k => by
  refine ⟨m, ε + γ, le_antisymm ?_ (le_inf (nonneg_left k) (add_nonneg (nonneg_right k) (nonneg_right h))), add_assoc δ .. ▸ n⟩
  refine (le_inf inf_le_left (sub_nonpos.1 (le_trans (le_inf ?_ ?_) h.le))).trans k.le
  · exact (sub_le_self _ (nonneg_right k)).trans (inf_le_left.trans (le_add_of_nonneg_right (nonneg_right k)))
  · exact sub_le_iff_le_add'.2 inf_le_right

theorem large_fits (h : 0 ≤ δ) : ∀ᶠ a in large M, Fits a δ := large_nef.and ((large_add _).mono fun _ m => ⟨0, inf_eq_right.2 h, m⟩)

def Close {S : Type} (z : C.X → S → ℝ) (θ : ℝ) (δ : M.Vert) (v : S → ℝ) : Prop :=
  ∃ (U : Set C.X) (j : Fin C.m) (n : ℕ), MeasurableSet U ∧ U ⊆ C.colour ⁻¹' {j} ∧ δ ≤ n • F.bump U ∧ ∀ x ∈ U, ∀ t, |z x t - v t| ≤ θ

def Mild {S : Type} (z : C.X → S → ℝ) : Prop := ∀ t, Measurable (z · t) ∧ ∃ K, ∀ x, z x t ∈ Icc 0 K

theorem mild (C : Coefficients) : Mild C.coef := fun t => ⟨C.measurable t, C.bounded.imp fun _ h x => ⟨C.nonneg x t, h x t⟩⟩

variable {S : Type} [Finite S] {z : C.X → S → ℝ}

theorem abs_le_of_small (hz : Mild z) {D W : M.Vert → ℝ} (d : Adds D) (w : Adds W) (m : MeasurableSet U) {j} (c : U ⊆ C.colour ⁻¹' {j}) {η : ℝ} (p : 0 < η)
    (f : Fits a δ) (l : δ ≤ n • F.bump U) (h : ∀ ε ≤ δ, Fits a ε → ∀ x ∈ U, Close F z η ε (z x) → |D ε| ≤ W ε) : |D δ| ≤ W δ := by
  choose r K b using hz
  let κ (x t) := ⌊z x t / η⌋
  have k (i) : MeasurableSet (κ ⁻¹' {i}) := (measurable_pi_iff.2 fun t => ((r t).div_const η).floor) (.singleton i)
  have fin : (range κ).Finite := (Finite.pi fun t => finite_Icc 0 ⌊K t / η⌋).subset <| range_subset_iff.2 fun x t _ =>
    ⟨Int.floor_nonneg.2 (div_nonneg (b t x).1 p.le), Int.floor_mono (by grw [(b t x).2])⟩
  refine cut F fin k m (fun ε => ε ≤ δ → Fits a ε → |D ε| ≤ W ε) (by simp [d.zero, w.zero]) (fun x u ε _ l o f => ?_)
    (fun ε γ p q e u v l f => ?_) f.nonneg l le_rfl f
  · refine h ε o f x u ⟨_, j, n, m.inter (k _), inter_subset_left.trans c, l, fun y e t => ?_⟩
    have := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun e.2 t)
    rw [← sub_div, abs_div, abs_of_pos p, div_lt_one p] at this; exact this.le
  · specialize e j c
    grw [d e, w e, abs_add_le, u ((le_add_of_nonneg_right q).trans l) (f.left e),
      v ((le_add_of_nonneg_left p).trans l) ((add_comm ε γ ▸ f).left (inf_comm ε γ ▸ e))]

theorem abs_le_of_near (hz : Mild z) {D A W : M.Vert → ℝ} (d : Adds D) (b : Adds A) (w : Adds W) (m : MeasurableSet U) (m' : MeasurableSet U') {j j'}
    (c : U ⊆ C.colour ⁻¹' {j}) (c' : U' ⊆ C'.colour ⁻¹' {j'}) (f : Fits a δ) (l : δ ≤ n • F.bump U) (l' : δ ≤ n' • F'.bump U')
    (h : ∀ η ≥ 0, ∀ ε, Fits a ε → ∀ x ∈ U, ∀ x' ∈ U', Close F z η ε (z x) → F'.Near η ε (C'.coef x') → |D ε| ≤ A ε + η * W ε) : |D δ| ≤ A δ := by
  refine le_of_forall_pos_le_add fun θ p => ?_
  obtain ⟨η, p, k⟩ := exists_pos_mul_lt p (W δ)
  have v : Adds fun ε => A ε + η * W ε := fun _ _ e => by simp only [b e, w e]; ring
  grw [← k, mul_comm]
  exact abs_le_of_small F hz d v m c p f l fun ε o f x u ⟨V, j, n, r, s, t, z⟩ => abs_le_of_small F' (mild C') d v m' c' p f (o.trans l') fun γ o f x' u' =>
    h η p.le γ f x u x' u' ⟨V, j, n, r, s, o.trans t, z⟩

structure Cocycle (g : M.Vert → M.Λ → ℝ) : Prop where
  poly {δ : M.Vert} : 0 ≤ δ → g δ ∈ poly M
  add {δ ε : M.Vert} : 0 ≤ δ → 0 ≤ ε → g (δ + ε) = g δ + move (M.wt δ) (g ε)
  adds : Adds g

theorem Cocycle.ext (hz : Mild z) {g g' W : M.Vert → M.Λ → ℝ} (u : Cocycle g) (v : Cocycle g') (w : Adds W) (p : 0 ≤ δ)
    (h : ∀ η ≥ 0, ∀ a ε x x', Fits a ε → Close F z η ε (z x) → F'.Near η ε (C'.coef x') → |g ε a - g' ε a| ≤ η * W ε a) : g δ = g' δ := by
  have z : g 0 = g' 0 := by rw [u.adds.zero, v.adds.zero]
  have s (δ ε) (p : 0 ≤ δ) (q : 0 ≤ ε) (h : g δ = g' δ) (k : g ε = g' ε) : g (δ + ε) = g' (δ + ε) := by rw [u.add p q, v.add p q, h, k]
  refine cut_colours F (fun δ => g δ = g' δ) z s p fun ε j n p _ l => cut_colours F' (fun δ => g δ = g' δ) z s p fun γ j' n' p o l' => ?_
  refine poly_ext (u.poly p) (v.poly p) ((large_fits p).mono fun a f => sub_eq_zero.1 (abs_nonpos_iff.1 ?_))
  exact abs_le_of_near F F' hz (D := fun ε => g ε a - g' ε a) (A := 0) (W := (W · a)) (fun _ _ e => by simp [u.adds e, v.adds e]; ring)
    (by simp [Adds]) (fun _ _ e => by simp [w e]) (measurable_colour j) (measurable_colour j') le_rfl le_rfl f (o.trans l) l'
    fun η p ε f x _ x' _ => by simpa using h η p a ε x x' f

end SteinbergRankThree.Bundles.Curves.Numbers
