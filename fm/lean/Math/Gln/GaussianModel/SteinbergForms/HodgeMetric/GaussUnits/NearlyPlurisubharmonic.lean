import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Schwarz.AffinoidVertices
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.AffinoidAtlas

noncomputable section

namespace SteinbergForms.Atom

open Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Potential Filling.Chow Filling.Schwarz
open Filling.Cells (apart)
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups Pointwise NNReal

variable [SteinbergRankThree.Datum] {n : ℕ} {B C S U V W : Set (Pt n)} {f g : Pt n → ℝ} {c δ ε : ℝ}

namespace SubOn

theorem const (c : ℝ) : SubOn U fun _ => c := ⟨_, univ_mem, .const c⟩

theorem add : SubOn U f → SubOn U g → SubOn U fun z => f z + g z
  | ⟨V, v, h⟩, ⟨W, w, k⟩ => ⟨_, inter_mem v w, by simpa using (h.smul (U := V ∩ W) 1 (by simp +contextual)).add (k.smul 1 (by simp))⟩

theorem const_mul (p : 0 ≤ c) : SubOn U f → SubOn U (c * f ·) | ⟨V, v, h⟩ => ⟨V, v, h.const_mul p⟩

end SubOn

theorem exists_weight (h : f ∈ logs U) : ∃ V ∈ around U, ∃ g, (∀ c : ℝ, IsWeight V (c * g ·)) ∧ Slow U g ∧ ∀ z ∈ U, g z = f z := by
  refine Submodule.span_induction ?_ ⟨_, univ_mem, fun _ => 0, fun _ => .const _, .const _, fun _ _ => rfl⟩ ?_ ?_ h
  · rintro G ⟨s, g, m, ⟨c, p, l⟩, e⟩
    have a : s.Analytic {z | c / 2 < ‖g z‖₊} g := .of_polys m
    obtain ⟨R, b⟩ := a.exists_le
    refine ⟨{z | c / 2 < ‖g z‖₊}, (Slow.poly m).gt l (half_lt_self p), fun z => lg (max ‖g z‖₊ (c / 2)), fun t => ?_,
      (Slow.poly m).map (Φ := fun x => lg (max x (c / 2))) (Continuous.logb (by fun_prop) fun _ => by positivity),
      fun z m => by rw [e z m]; dsimp only; rw [max_eq_left ((half_le_self p.le).trans (l z m))]⟩
    obtain o | o := le_total 0 t
    · exact ((IsWeight.of_nef (V := {z | c / 2 < ‖g z‖₊}) (s := s) (w := (‖g ·‖₊)) ⟨{g}, by simpa using a, by simp⟩ ⟨_, half_pos p, fun _ h => le_of_lt h⟩).const_mul o).congr
        fun z h => by simp only [max_eq_left h.out.le]
    refine ((IsWeight.of_nef (V := {z | c / 2 < ‖g z‖₊}) (s := s) (w := fun z => ‖g z‖₊⁻¹) ⟨{g⁻¹}, by simpa using a.inv (half_pos p) fun _ h => le_of_lt h, by simp⟩
      ⟨(R + 1)⁻¹, by positivity, fun z h => inv_anti₀ ((half_pos p).trans h) (le_add_right (b z h))⟩).const_mul (neg_nonneg.2 o)).congr
        fun z h => by simp only [max_eq_left h.out.le, log_inv₂, neg_mul_neg]
  · rintro _ _ - - ⟨V, a, f, h, s, e⟩ ⟨W, b, g, k, t, d⟩
    have sub {V W : Set (Pt n)} {f} (h : IsWeight V f) (l : W ⊆ V) : IsWeight W f := by
      refine ⟨by simpa using h.1.smul (U := W) 1 (by simpa using! l), h.2.imp fun _ h z m => h z (l m), ?_⟩
      refine Tendsto.eventually (f := Prod.map (inclusion l) (inclusion l)) (tendsto_iInf.2 fun f => tendsto_iInf.2 ?_) h.3
      rintro ⟨f, m, rfl⟩
      exact tendsto_comap_iff.2 (tendsto_iInf' _ (tendsto_iInf' (mem_analyticOn (analytic_mono₂ m l)) tendsto_comap))
    exact ⟨_, inter_mem a b, fun z => f z + g z, fun c => by simpa only [mul_add] using (sub (h c) inter_subset_left).add (sub (k c) inter_subset_right),
      s.map₂ t continuous_add, fun z m => congr($(e z m) + $(d z m))⟩
  · rintro c _ - ⟨_, a, f, h, s, e⟩
    exact ⟨_, a, (c * f ·), fun t => by simpa only [mul_assoc] using h (t * c), s.map (continuous_const_mul c), fun z m => congr(c * $(e z m))⟩

namespace NearSub

theorem near (h : NearSub U δ g) (l : ∀ z ∈ U, |f z - g z| ≤ c) (e : c + δ ≤ ε := by linarith) : NearSub U ε f :=
  h.imp fun _ => .imp_right fun h z m => (abs_sub_le ..).trans ((add_le_add (l z m) (h z m)).trans e)

theorem mono (h : NearSub U δ f) (l : δ ≤ ε := by linarith) : NearSub U ε f := h.near (c := 0) (by simp)

theorem congr (h : NearSub U ε g) (e : ∀ z ∈ U, f z = g z) : NearSub U ε f := h.near (c := 0) (by simp +contextual [e])

theorem of_logs (h : f ∈ logs U) : NearSub U 0 f :=
  let ⟨V, v, g, w, _, e⟩ := exists_weight h; ⟨g, ⟨V, v, by simpa using (w 1).1⟩, by simp +contextual [e]⟩

theorem const (c : ℝ) : NearSub U 0 fun _ => c := ⟨_, .const c, by simp⟩

theorem add : NearSub U ε f → NearSub U δ g → NearSub U (ε + δ) fun z => f z + g z
  | ⟨_, a, h⟩, ⟨_, b, k⟩ => ⟨_, a.add b, fun z m => by grw [add_sub_add_comm, abs_add_le, h z m, k z m]⟩

theorem add_logs (h : NearSub U ε f) (k : g ∈ logs U) : NearSub U ε fun z => f z + g z := (h.add (of_logs k)).mono

theorem const_mul (p : 0 ≤ c) : NearSub U ε f → NearSub U (c * ε) (c * f ·)
  | ⟨_, a, h⟩ => ⟨_, a.const_mul p, fun z m => by grw [← mul_sub, abs_mul, h z m, abs_of_nonneg p]⟩

theorem sum {α : Type*} {f : α → Pt n → ℝ} {e : α → ℝ} (s : Finset α) (h : ∀ j ∈ s, NearSub U (e j) (f j)) :
    NearSub U (∑ j ∈ s, e j) fun z => ∑ j ∈ s, f j z := by
  induction s using Finset.cons_induction with
  | empty => exact const 0
  | cons j s _ ih => rw [Finset.forall_mem_cons] at h; simpa using h.1.add (ih h.2)

variable [NeZero n]

theorem smul {γ : SL(n, ℚ_[ℓ])} (b : Leaf.Bounded U) : NearSub (γ • U) ε f → NearSub U ε fun z => f (γ • z)
  | ⟨g, ⟨V, v, a⟩, h⟩ => ⟨fun z => g (γ • z), ⟨{z | γ • z ∈ V},
    (close_smul b (isCompact_singleton (x := γ)) (N := {p | p.2 ∈ V}) (by simpa using! v)).mono fun _ h => h γ rfl, a.smul γ fun _ => id⟩,
    fun _ m => h _ (smul_mem_smul_set m)⟩

theorem rough (p : 0 < ε) : NearSub U ε f → Rough U f (2 * ε) | ⟨_, ⟨_, v, a⟩, h⟩ => NearPsh.rough ⟨_, a.psh v, h⟩ (by linarith)

end NearSub

variable [NeZero n]

theorem face {κ : Type} [Finite κ] {a b : κ → Pt n → ℝ≥0} (h : Walled S W C) (k : ∀ i, Modulus W (a i) ∧ Modulus W (b i) ∧ Above W (b i))
    (few : Nat.card κ < 2 * n - 1) (e : V = {z ∈ W | ∀ i, a i z ≤ b i z}) (l : V ⊆ S) (p : 0 < ε) (s : Affinoid V → NearSub V ε f) {x} (m : x ∈ V) :
    ∃ z ∈ V, z ∈ C ∧ f x ≤ f z + 3 * ε := by
  obtain ⟨A, H⟩ := h.peak k e l
  obtain ⟨g, ⟨_, v, s⟩, near⟩ := s A
  obtain ⟨z, i, c, l⟩ := H g (s.psh v) x m ε p
  exact ⟨z, i, c.resolve_right ((ncard_le_card _).trans_lt few).not_ge, by linarith [(abs_le.1 (near x m)).2, (abs_le.1 (near z i)).1]⟩

theorem eventually_fine {𝒜} (h : 𝒜 ∈ fine B) : ∀ᶠ r in 𝓝[>] 0, ∀ y ∈ B, ∀ U : Set (Pt n), (∀ z ∈ U, apart y z ≤ r) → U ∈ 𝒜 := by
  obtain ⟨N, m, h⟩ := fine_iff.1 h
  have : tight n ⊓ 𝓟 {p | p.1 ∈ B} ≤ close B := le_close (mem_inf_of_right (mem_principal_self _)) fun s g m a b l =>
    mem_inf_of_left <| (tight_near m (zero_le.trans_lt l)).mono fun p h =>
      ⟨fun k => by simpa using (IsUltrametricDist.nnnorm_add_le_max (g p.2 - g p.1) (g p.1)).trans_lt (max_lt (by rwa [← nnnorm_neg, neg_sub]) (k.trans_lt l)),
        fun k => by simpa using (IsUltrametricDist.nnnorm_add_le_max (g p.1 - g p.2) (g p.2)).trans_lt (max_lt h (k.trans_lt l))⟩
  exact (exists_radius (eventually_inf_principal.1 (this m))).mono fun r k y i U l => h y i U fun z j => k z y (Filling.Cells.apart_comm y z ▸ l z j) i

end SteinbergForms.Atom
