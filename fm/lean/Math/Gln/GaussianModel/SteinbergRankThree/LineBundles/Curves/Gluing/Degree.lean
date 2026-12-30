import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Gluing.Measures

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Gluing
open CategoryTheory NefGradedModule
universe u
variable {M : Weights} {C : Coefficients} {F : Factor M C} {n : ℕ} {j : Fin C.m} {R : Type u} [Ring R] [Length R] {P Q : NefGradedModule M R}
  [g : Fact P.Good] [Fact Q.Good] {A B : Def F P}

theorem layers (p : Def F P → Prop) (bot : p ⊥) (step : ∀ j L L', Piece (eqn F 1 j .univ) L L' → (∀ B ≤ L, vec B ≤ vec L) → p L' → p L) : p ⊤ := by
  by_contra top
  let q (φ : M.Vert) := ∃ (δ : eff F) (L : Def F P), δ.1 = φ ∧ Onto δ ⊤ L.1 ∧ ¬p L
  have round (n : ℕ) (h : q (n • M.unit)) (j) (l : j ≤ C.m) : q (n • M.unit + F.bump {x | C.colour x < j}) := by
    induction j with
    | zero => simpa [bump_empty] using h
    | succ j h =>
      obtain ⟨δ, L, e, o, z⟩ := h (by omega)
      lift j to Fin C.m using l
      refine ⟨δ + eqn F 1 j .univ, _, ?_, o.trans (onto_image _ L), fun h => z (step j _ _ ⟨image_le _ L, (onto_image _ L).kills⟩ (fun B => ?_) h)⟩
      · rw [AddSubmonoid.coe_add, e, coe_eqn F 1 j .univ, one_smul, add_assoc,
          ← F.bump_union (C.measurable_colour (t := .Iio j) trivial) (measurable_cell j .univ) (U := {x | C.colour x < j.1}) (by grind)]
        congr 2; ext; simp [le_iff_lt_or_eq (α := Fin _)]
      · refine vec_le_of_onto o n fun t => ?_
        convert F.le_base j t using 2
        rw [e, show {x | C.colour x < j.1} = C.colour ⁻¹' .Iio j from rfl, map_add, map_nsmul]; abel
  have all (n : ℕ) : q (n • M.unit) := by
    induction n with
    | zero => exact ⟨0, ⊤, by simp, .zero, top⟩
    | succ n h => simpa [succ_nsmul, F.bump_univ] using round n h _ le_rfl
  obtain ⟨n, k⟩ := g.out.torsion
  obtain m | m := C.m.eq_zero_or_pos
  · have : M.unit = 0 := by rw [← F.bump_univ, ← bump_empty (F := F)]; congr; ext x; exact (m ▸ C.colour x).elim0
    refine top (le_bot_iff (a := (⊤ : Def F P)) |>.1 (fun a x _ => ?_) ▸ bot)
    simpa using congr($(k a a (by simp [this])) x)
  obtain ⟨δ, L, e, o, z⟩ := all n
  exact z (step ⟨0, m⟩ L ⊥ ⟨bot_le, o.cancel ((Kills.of_act (e ▸ k)).trans .refl)⟩ (fun _ => vec_le_of_onto o n (by simpa [e] using curve_le_base ⟨0, m⟩)) bot)

def mass (j : Fin C.m) (A B : Def F P) : ℝ := integral (charge 1 j A B) C.coef

theorem Piece.mass_inf_sup (h : Piece (eqn F 1 j .univ) A B) (K) : mass j A B = mass j (A ⊓ K) (B ⊓ K) + mass j (A ⊔ K) (B ⊔ K) := by
  rw [mass, h.charge_inf_sup K]; exact (h.inf K).isCharge.integral_add tame_coef (h.sup K).isCharge

@[simp] theorem mass_self : mass j A A = 0 := by simpa using (Piece.refl (A := A)).mass_inf_sup (j := j) A

variable (F P) in
theorem exists_deg : ∃ d : Def F P → ℝ, d ⊥ = 0 ∧ ∀ j A B, Piece (eqn F 1 j .univ) A B → d A - d B = mass j A B := by
  have := layers (fun L => ∃ d : Def F P → ℝ, d ⊥ = 0 ∧ ∀ j A B, Piece (eqn F 1 j .univ) A B → d A - d B = mass j (A ⊓ L) (B ⊓ L)) ⟨0, by simp⟩ ?_
  · simpa only [inf_top_eq] using this
  refine fun i L L' l _ ⟨d, z, e⟩ => ⟨fun A => d A + mass i (L ⊓ A) (L' ⊓ A), by simpa, fun j A B h => ?_⟩
  have square {j} {A B L L' : Def F P} (h : Piece (eqn F 1 j .univ) A B) (l : L' ≤ L) : Piece (eqn F 1 j .univ) (A ⊓ L) (B ⊓ L ⊔ A ⊓ L') ∧
      mass j (A ⊓ L) (B ⊓ L) = mass j (A ⊓ L') (B ⊓ L') + mass j (A ⊓ L) (B ⊓ L ⊔ A ⊓ L') := by
    have := And.intro ((h.inf L).sup (A ⊓ L')) ((h.inf L).mass_inf_sup (A ⊓ L'))
    rwa [sup_eq_left.2 (inf_le_inf_left A l), inf_eq_right.2 (inf_le_inf_left A l), inf_inf_inf_comm, inf_eq_left.2 h.le, inf_eq_right.2 l] at this
  obtain ⟨p, x⟩ := square h l.le
  obtain ⟨q, y⟩ := square l h.le
  rw [show L' ⊓ A ⊔ L ⊓ B = B ⊓ L ⊔ A ⊓ L' by ac_rfl] at q y
  replace e := e j A B h
  rw [inf_comm A L] at p x ⊢
  have : mass j _ _ = mass i _ _ := p.agree q
  linarith

def deg : Def F P → ℝ := (exists_deg F P).choose

@[simp] theorem deg_bot : deg (⊥ : Def F P) = 0 := (exists_deg F P).choose_spec.1

theorem Piece.deg_sub (h : Piece (eqn F 1 j .univ) A B) : deg A - deg B = mass j A B := (exists_deg F P).choose_spec.2 j A B h

theorem eq_of_pieces (f : Def F P → ℝ) (h : ∀ j A B, Piece (eqn F 1 j .univ) A B → f A = f B) (A) : f A = f ⊥ := by
  simpa using layers (fun L => f (L ⊓ A) = f ⊥) (by simp) fun j _ _ p _ => (h j _ _ (p.inf A)).trans

theorem deg_sup_add_inf (A K : Def F P) : deg (A ⊔ K) + deg (A ⊓ K) = deg A + deg K := by
  have := eq_of_pieces (fun A => deg (A ⊔ K) + deg (A ⊓ K) - deg A)
    (fun j A B h => by linarith [h.deg_sub, (h.inf K).deg_sub, (h.sup K).deg_sub, h.mass_inf_sup K]) A
  simp at this; linarith

theorem deg_ker_add_map (u : P ⟶ Q) (A : Def F P) : deg (A ⊓ Def.comap u ⊥) + deg (Def.map u A) = deg A := by
  have := eq_of_pieces (fun A => deg (A ⊓ Def.comap u ⊥) + deg (Def.map u A) - deg A) (fun j A B h => ?_) A
  · simpa [(Def.gc u).l_bot, sub_eq_zero] using this
  have : _ = mass j _ _ + mass j _ _ := (h.inf (Def.comap u ⊥)).isCharge.integral_add tame_coef (h.map u).isCharge
  rw [← h.charge_ker_map, ← mass] at this
  linarith [h.deg_sub, (h.inf (Def.comap u ⊥)).deg_sub, (h.map u).deg_sub]

theorem deg_eq_of_null (l : B ≤ A) (h : A.1.hilbert ≤ B.1.hilbert) : deg A = deg B := by
  have v {D} (l : B ≤ D) (r : D ≤ A) : vec D = vec B := congrArg (vector F F.base) (((Sub.hilbert_mono g.out r).trans h).antisymm (Sub.hilbert_mono g.out l))
  have c (j) {D E} (p : B ≤ E) (q : E ≤ D) (r : D ≤ A) : charge 1 j D E = 0 := funext fun U => by
    obtain ⟨X, x, y, e⟩ := exists_charge q 1 j U
    simp [e, v (p.trans x) (y.trans r), v (p.trans q) r]
  have := eq_of_pieces (fun D => deg (D ⊓ A ⊔ B)) (fun j D E h => ?_) ⊤
  · simpa [l] using this
  replace h := (h.inf A).sup B
  rw [← sub_eq_zero, h.deg_sub, mass, c j le_sup_right h.le (sup_le inf_le_right l), ← c j le_rfl le_rfl l, ← mass, mass_self]

theorem deg_quot {c} (h : ∀ x t, C.coef x t ≤ c) (A : Def F P) : deg (⊤ : Def F P) - deg A ∈ Set.Icc 0 (c * (∑ t, vec (⊤ : Def F P) t - ∑ t, vec A t)) := by
  have := layers (fun L => deg (L ⊔ A) - deg A ∈ Set.Icc 0 (c * (∑ t, vec (L ⊔ A) t - ∑ t, vec A t))) (by simp) fun j L L' p q r => ?_
  · simpa using this
  replace p := p.sup A
  have : |mass j _ _ - _| ≤ _ := p.isCharge.integral_near tame_coef (v := fun _ => c / 2) (θ := c / 2) (fun U => ?_) fun U _ z => ?_
  · rw [charge_eq .univ p .refl, ← p.deg_sub] at this
    simp only [dotProduct, ← Finset.mul_sum, Pi.sub_apply, Finset.sum_sub_distrib, abs_le] at this
    constructor <;> linarith [r.1, r.2]
  · obtain ⟨D, l, r, e⟩ := exists_charge p.le 1 j U
    rw [e, show L ⊔ A = L ⊔ D by order, show vec (L ⊔ D) - vec D = vec L - vec (L ⊓ D) by linear_combination vec_sup_add_inf L D]
    exact sub_nonneg.2 (q _ inf_le_left)
  · obtain rfl | ⟨x, m⟩ := U.eq_empty_or_nonempty
    exacts [(z p.isCharge.empty).elim, ⟨x, m, fun t => abs_le.2 ⟨by linarith [C.nonneg x t], by linarith [h x t]⟩⟩]

theorem deg_le_top (A : Def F P) : deg A ≤ deg (⊤ : Def F P) := sub_nonneg.1 (deg_quot C.bounded.choose_spec A).1

theorem Piece.deg_eq (h : Piece (eqn F (n + 1) j .univ) A B) : deg A - deg B = integral (charge (n + 1) j A B) C.coef := by
  induction n generalizing B with
  | zero => exact h.deg_sub
  | succ n e =>
    obtain ⟨D, p, q⟩ := split (eqn_add F (n + 1) j 1 _ ▸ h)
    rw [h.charge_inf_sup D, inf_eq_right.2 p.le, inf_eq_left.2 q.le, sup_eq_left.2 p.le, sup_eq_right.2 q.le, p.charge_add, add_comm (n + 1),
      q.charge_add, q.isCharge.integral_add tame_coef p.isCharge, ← e p, ← mass, ← q.deg_sub]; ring

theorem vec_top (j : Fin C.m) (t) : vec (⊤ : Def F P) t = central P.hilbert F.base (F.curve t) :=
  g.out.form_eq F.cone_mem (F.curve_mem t) (curve_le_base j t)

theorem deg_near {U v θ} (u : MeasurableSet U) (l : U ⊆ C.colour ⁻¹' {j}) (s : P.Supported (F.bump U)) (h : ∀ x ∈ U, ∀ t, |C.coef x t - v t| ≤ θ) :
    |deg (⊤ : Def F P) - v ⬝ᵥ vec (⊤ : Def F P)| ≤ θ * ∑ t, vec (⊤ : Def F P) t := by
  obtain ⟨n, s⟩ := s
  have p : Piece (eqn F n j U) (⊤ : Def F P) ⊥ := ⟨le_top, .of_act (by rwa [coe_eqn F n j u, Set.inter_eq_right.2 l])⟩
  replace p : Piece (eqn F (n + 1) j U) (⊤ : Def F P) ⊥ := eqn_add F .. ▸ p.trans .refl
  have q : Piece (eqn F (n + 1) j .univ) (⊤ : Def F P) ⊥ := eqn_compl F _ j u ▸ p.trans .refl
  have := q.isCharge.integral_near tame_coef (v := v) (θ := θ) (fun V => ?_) fun V m z => ?_
  · simpa [← q.deg_eq, charge_eq .univ q .refl] using this
  · obtain ⟨D, -, -, e⟩ := exists_charge q.le (n + 1) j V
    exact e ▸ sub_nonneg.2 (vec_le_top j D)
  · obtain ⟨D, a, b⟩ := q.cut m
    rw [charge_eq m a b, sub_ne_zero] at z
    obtain ⟨x, y, w⟩ := Set.not_disjoint_iff.1 fun d => z (a.vec_eq (p.upper bot_le le_top) (coprime_of_disjoint m u d))
    exact ⟨x, y, h x w⟩

end SteinbergRankThree.Bundles.Curves.Gluing
