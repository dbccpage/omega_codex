import Gln.GaussianModel.Ramanujan.Module.ProductOfLines.PartialProduct

noncomputable section
namespace RamanujanBound.Lines
open CategoryTheory Limits Axes Axes.Large Real Finset Filter Topology
open scoped UpperHalfPlane

variable {r : ℕ} {R : Type} [Ring R] [BigLength R] {I : Finset (Fin r)} {j : Fin r}
  {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {T : Type*} [Category T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

def massBound (I : Finset (Fin r)) (z : Fin r → ℍ) : ℝ := (∏ i ∈ I, factor (z i)) * 2

theorem massBound_pos (I : Finset (Fin r)) (z) : 0 < massBound I z := mul_pos (prod_pos fun _ _ => factor_pos _) two_pos

structure IsFamily (I : Finset (Fin r)) (ι : D → (lines r).Mod R) (σ : (Fin r → ℍ) → Stability D) : Prop where
  Z (z E) : (σ z).Z E = charge I z (ι E)
  mass (z E) : (σ z).mass E ≤ massBound I z * total (ι E) ∧ total (ι E) ≤ massBound I z * (σ z).mass E
  raises (z) : (σ z).Raises (standard r R) ι (-∑ i ∈ I, low (z i))
  lowers (z) : (σ z).Lowers (standard r R) ι (∑ i ∈ I, top (z i))
  cont (z) : ∀ ε > 0, ∀ᶠ z' in 𝓝 z, (σ z).Turns (σ z') id ε
  congr {z z'} : (∀ i ∈ I, z i = z' i) → σ z = σ z'

namespace IsFamily
variable [IsTriangulated D] [IsTriangulated T] {ι : D → (lines r).Mod R} {κ : T → (lines r).Mod R}
  {σ : (Fin r → ℍ) → Stability D} {τ : (Fin r → ℍ) → Stability T}

theorem add {U : D ⥤ T} {s : D ⥤ D} (h : IsFamily (I.erase j) κ τ) (m : j ∈ I) (S : ∀ E, Splits j (ι E) (κ (U.obj (s.obj E))) (κ (U.obj E)))
    (a : ∀ z, (σ z).Adds (τ z) U s (z j)) (c : ∀ {z z'}, (∀ i ∈ I, z i = z' i) → σ z = σ z') : IsFamily I ι σ := by
  have Z (z E) : (σ z).Z E = charge I z (ι E) := by rw [(a z).charge, h.Z, h.Z, (S E).charge_eq m]
  have mass (z E) : (σ z).mass E ≤ massBound I z * total (ι E) ∧ total (ι E) ≤ massBound I z * (σ z).mass E := by
    have e : massBound I z = factor (z j) * massBound (I.erase j) z := by rw [massBound, ← mul_prod_erase _ _ m, mul_assoc]; rfl
    have := factor_pos (z j)
    have := massBound_pos (I.erase j) z
    have p := h.mass z (U.obj (s.obj E))
    have q := h.mass z (U.obj E)
    rw [e, (S E).total_eq]
    exact ⟨by linear_combination (a z).mass_le_factor E + factor (z j) * (p.1 + q.1),
      by linear_combination massBound (I.erase j) z * (a z).le_factor_mass E + p.2 + q.2⟩
  refine ⟨Z, mass, fun z θ E b => ?_, fun z θ E b => ?_, fun z ε p => ?_, c⟩
  · rw [← add_sum_erase _ _ m]
    exact ((S E).isBelow (h.raises z ((a z).of_below b).1) (h.raises z ((a z).of_below b).2)).mono
  · rw [← add_sum_erase _ _ m]
    exact ((S E).isAbove (h.lowers z ((a z).of_above b).1) (h.lowers z ((a z).of_above b).2)).mono
  obtain ⟨β, b, η, q, near⟩ := Stability.Adds.near U s (z j)
  obtain ⟨δ, d, l⟩ := _root_.exists_between (lt_min (Stability.rigidBound_pos b.1 b.2) (half_pos p))
  rw [lt_min_iff] at l
  have k := massBound_pos I z
  filter_upwards [((continuous_apply j).tendsto z).eventually near, h.cont z η q, eventually_charge (R := R) I z (div_pos d k)] with z' n t w
  refine (Stability.rigid (n (a z) (a z') t) (fun E => ?_) b.2 d.le l.1).mono (by linarith [l.2])
  rw [Z, Z]
  refine (w _).trans ((mul_le_mul_of_nonneg_left (mass z E).2 (div_pos d k).le).trans (le_of_eq ?_))
  field_simp

theorem comap (h : IsFamily I ι σ) (F : T ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.IsEquivalence] :
    IsFamily I (fun E => ι (F.obj E)) fun z => (σ z).comap F where
  Z z _ := h.Z z _
  mass z E := by rw [Stability.mass_comap]; exact h.mass ..
  raises z _ _ b := h.raises z b
  lowers z _ _ b := h.lowers z b
  cont z ε p := (h.cont z ε p).mono fun _ t => ⟨fun _ _ b => t.1 b, fun _ _ b => t.2 b⟩
  congr e := by rw [h.congr e]

end IsFamily

variable (r R) in
def base : Stability (Part R (∅ : Finset (Fin r))) where
  toSlicing := (standard r R).restrict _ fun θ E h => by
    have k {j a} (m) (e : a j = 0) (n) := add_eq_zero.1 ((cohomologyLength_eq_add_of_cuts ((standard r R).cuts θ E) m n).symm.trans (h j (by simp) a e n))
    exact ⟨fun j _ => vanishes_of_box fun a m e n => (k m e n).1, fun j _ => vanishes_of_box fun a m e n => (k m e n).2⟩
  Z E := charge ∅ default E.obj
  additive := (charge_additive _ _).comp (along R ∅).ι
  sector {_ _ E} a b l p :=
    have p := mt (IsZero.of_full_of_faithful_of_isZero (along R ∅).ι E) p
    ⟨total E.obj, (total_nonneg _).lt_of_ne' (mt total_eq_zero.1 p), charge_heart ⟨a, b⟩ l p _⟩

theorem base_mass (E : Part R (∅ : Finset (Fin r))) : (base r R).mass E ≤ 2 * total E.obj ∧ total E.obj ≤ 2 * (base r R).mass E := by
  induction E using (base r R).thin_induction (w := π / 3) (hw := by positivity) with
  | thin θ E h =>
    have e : ‖(base r R).Z E‖ = total E.obj := by
      by_cases p : IsZero E.obj
      · rw [total_eq_zero.2 p, norm_eq_zero]; exact (charge_additive _ _).zero p
      obtain ⟨t, -, e⟩ := charge_heart ⟨h.1, h.2⟩ (by angles) p default
      exact (congrArg _ e).trans (by simp [total_nonneg])
    have := (base r R).mass_mul_cos_le (θ := θ) (w := π / 3) h.mono (by angles)
    rw [cos_pi_div_three] at this
    constructor <;> linarith [(base r R).norm_Z_le E, le_of_abs_le ((base r R).abs_proj_le θ E), total_nonneg E.obj]
  | cut θ A E B t a b =>
    rw [(base r R).mass_cuts t, total_cuts (A := A.obj) (E := E.obj) (V := B.obj) ⟨t.1.map (along R ∅).ι, t.2, t.3⟩]
    constructor <;> linarith [a.1, a.2, b.1, b.2]

def Twists (j : Fin r) (s : D → D) (σ : (Fin r → ℍ) → Stability D) : Prop := ∀ z,
  (∀ θ E, (σ z).below θ E ↔ (σ (Function.update z j ((1 : ℝ) +ᵥ z j))).below θ (s E)) ∧
    (σ z).Turns (σ (Function.update z j ((1 : ℝ) +ᵥ z j))) id (4 / (z j).im)

theorem IsFamily.step [IsTriangulated D] [IsTriangulated T] {ι : D → (lines r).Mod R} {κ : T → (lines r).Mod R} {τ : (Fin r → ℍ) → Stability T}
    {i : T ⥤ D} {U : D ⥤ T} {s : D ⥤ D} [i.Full] [i.Faithful] [U.CommShift ℤ] [U.IsTriangulated] [s.CommShift ℤ] [s.IsTriangulated]
    [s.IsEquivalence] (h : IsFamily (I.erase j) κ τ) (m : j ∈ I) (L : IsLine i U s) (S : ∀ E, Splits j (ι E) (κ (U.obj (s.obj E))) (κ (U.obj E)))
    (c : ∀ {ρ : Slicing D} {ε}, ρ.Turns (standard r R) ι ε → ρ.Complete fun E => ‖ι E‖) : ∃ σ, IsFamily I ι σ ∧ Twists j s.obj σ := by
  have ex (ρ : Set.range τ) (w : ℍ) : ∃ σ : Stability D, σ.Adds ρ.1 U s w := by
    obtain ⟨_, z, rfl⟩ := ρ
    have c := c (ρ := L.glue (τ z)) ⟨.mono (fun _ E b => (S E).isBelow (h.raises z b.1) (h.raises z b.2)) (le_max_left _ _),
      .mono (fun _ E b => (S E).isAbove (h.lowers z b.1) (h.lowers z b.2)) (le_max_right _ _)⟩
    have n := (τ z).isNorm
    have N : IsNorm fun E => (τ z).mass ((s ⋙ U).obj E) + (τ z).mass (U.obj E) := by
      refine ⟨fun t => by linarith [n.le_add (t.map (s ⋙ U)), n.le_add (t.map U)], fun A => ?_, ?_⟩
      · exact congrArg₂ _ ((n.iso (((s ⋙ U).commShiftIso (1 : ℤ)).app A)).trans (n.shift_one _))
          ((n.iso ((U.commShiftIso (1 : ℤ)).app A)).trans (n.shift_one _))
      · intro A
        rw [add_eq_zero_iff_of_nonneg (n.nonneg _) (n.nonneg _), n.eq_zero, n.eq_zero]
        exact ⟨fun h => L.isZero h.1 h.2, fun h => ⟨(s ⋙ U).map_isZero h, U.map_isZero h⟩⟩
    obtain ⟨C, p, k⟩ := exists_total_le r
    have q := massBound_pos (I.erase j) z
    refine (Slicing.pair (L.turns₀ _) (L.turns₁ _) (c.of_le (c := C * massBound (I.erase j) z) (c' := C * massBound (I.erase j) z) N
      (fun E => ?_) fun E => ?_) (w.im_pos.trans_le (im_le_norm' w)) (w.im_pos.trans_le (im_le_norm w))
      ((low_neg w).le.trans (top_nonneg w)) (top_lt w)).imp fun _ h => h.1 <;> rw [Functor.comp_obj]
    · linear_combination (k R (ι E)).2 + C * ((S E).total_eq + (h.mass z (U.obj (s.obj E))).2 + (h.mass z (U.obj E)).2)
    · linear_combination massBound (I.erase j) z * ((k R (ι E)).1 - (S E).total_eq) + (h.mass z (U.obj (s.obj E))).1 + (h.mass z (U.obj E)).1
  choose σ a using ex
  refine ⟨fun z => σ ⟨τ z, z, rfl⟩ (z j), h.add m S (fun z => a ⟨τ z, z, rfl⟩ _) fun e => ?_, fun z => ?_⟩
  · simp only [e j m, h.congr fun i m => e i (mem_of_mem_erase m)]
  have e : τ (Function.update z j ((1 : ℝ) +ᵥ z j)) = τ z := h.congr fun i m => Function.update_of_ne (ne_of_mem_erase m) ..
  simp only [e, Function.update_self]
  exact ⟨fun θ E => by rw [(a _ (z j)).eq_comap L (a _ _)]; rfl, Stability.Adds.turns_vadd (a _) _⟩

theorem exists_family_step (m : j ∈ I) {τ : (Fin r → ℍ) → Stability (Part R (I.erase j))} (h : IsFamily (I.erase j) (·.obj) τ) :
    ∃ σ : (Fin r → ℍ) → Stability (Part R I), IsFamily I (·.obj) σ ∧ Twists j (Part.lower R m).obj σ :=
  have ⟨_, _, _, L, S⟩ := Part.exists_line (R := R) m; h.step m L S Part.complete

variable (R) in
theorem exists_family (I : Finset (Fin r)) : ∃ σ : (Fin r → ℍ) → Stability (Part R I), IsFamily I (·.obj) σ := by
  induction I using Finset.eraseInduction with | H I h
  obtain rfl | ⟨j, m⟩ := I.eq_empty_or_nonempty
  · exact ⟨fun _ => base r R, fun _ _ => rfl, fun z E => by simpa [massBound] using base_mass E, fun _ _ _ b => Slicing.below.mono b (by simp),
      fun _ _ _ b => Slicing.above.mono b (by simp), fun _ _ p => .of_forall fun _ => (Slicing.Turns.refl _).mono, fun _ => rfl⟩
  · exact (exists_family_step m (h j m).choose_spec).imp fun _ h => h.1

end RamanujanBound.Lines
