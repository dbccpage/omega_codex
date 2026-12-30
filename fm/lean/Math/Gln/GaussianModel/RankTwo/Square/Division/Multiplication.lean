import Gln.GaussianModel.RankTwo.Square.Division.ThinDiagonal
import Gln.GaussianModel.Foundations.CurveSquare.Convexity.RiemannSumBoundsCost

noncomputable section
namespace RankTwoForms.Multiply
open GaussianFoundations GaussianFoundations.Rules Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Rules.Square L Z} {F G : Factor C} {N X Y : L.Sub Unit} {α χ ψ φ a b a' b' : Z → ℝ} {u u' v v' δ : ℝ}

def box (F G : Factor C) (v v' : ℝ) (a b : Z → ℝ) : L.Sub Unit := F.K a ⊓ F.T v ⊓ (G.K b ⊓ G.T v')

def Below (F G : Factor C) (X Y : L.Sub Unit) : Prop := ∀ ε > 0, ∀ᶠ α in C.thin, F.width * G.width * exc X (Y ⊔ G.Γ (F.K α)) ≤ ε * mass α

theorem box_anti (p : IsProfile a) (q : IsProfile b) (p' : IsProfile a') (q' : IsProfile b') (l : a ≤ a') (k : b ≤ b') :
    box F G v v' a' b' ≤ box F G v v' a b := inf_le_inf (inf_le_inf_right _ (F.K_anti p p' l)) (inf_le_inf_right _ (G.K_anti q q' k))

theorem excess_trans₂ {D N' : L.Sub Unit} {s t : ℝ} (h : F.width * G.width * exc X (N ⊔ D) ≤ s) (k : F.width * G.width * exc N' (Y ⊔ D) ≤ t) (l : N ≤ N') :
    F.width * G.width * exc X (Y ⊔ D) ≤ s + t := by
  have e : exc X (Y ⊔ D) ≤ exc X (N ⊔ D) + exc N' (Y ⊔ D) := by
    linarith [excess_triangle₄ X (N ⊔ D) (Y ⊔ D), excess_sup_le₂ N D (Y ⊔ D), excess_eq_zero₂.2 (le_sup_right : D ≤ Y ⊔ D), excess_mono₃ l (le_refl (Y ⊔ D))]
  linarith [mul_le_mul_of_nonneg_left e (mul_pos F.width_pos G.width_pos).le]

theorem Below.of_le (l : X ≤ Y) : Below F G X Y := fun ε e => (C.eventually_diagonal one_pos).mono fun α t => by
  rw [excess_eq_zero₂.2 (le_sup_of_le_left l), mul_zero]; exact (mul_pos e t.mass_pos).le

theorem Below.trans (h : Below F G X N) (k : Below F G N Y) : Below F G X Y := fun ε e => by
  filter_upwards [h _ (half_pos e), k _ (half_pos e)] with α h k
  linarith [excess_trans₂ h k le_rfl]

theorem Below.swap (h : Below G F X Y) (d : Disjoint F.sites G.sites) : Below F G X Y := fun ε e => by
  filter_upwards [h ε e, C.eventually_diagonal one_pos] with α h t
  rwa [Factor.symm d t.fin.1, t.adj, mul_comm F.width]

variable [C.Wide]

variable (C) in
theorem exists_pair (p : IsProfile φ) (e : 0 < δ) : ∃ χ ψ ρ, C.Fin χ ∧ C.Fin ψ ∧ IsProfile ρ ∧ Within χ ψ ∧ ψ ≤ ρ ∧ φ ≤ ρ ∧
    mass ρ ≤ mass φ + δ ∧ mass ρ ≤ mass χ + 2 * δ := by
  obtain ⟨g, q, c, -, near⟩ := p.exists_continuous isOpen_univ (Set.subset_univ _) e
  have o := IsOpenProfile.of_continuous q c
  obtain ⟨χ₀, w, m, -⟩ := o.exists_within e
  obtain ⟨ψ, eψ, w, wψ⟩ := C.exists_elementary w o
  obtain ⟨χ, eχ, w, wχ⟩ := C.exists_elementary w eψ.isOpen
  replace near : mass (φ ⊔ g) - mass (φ ⊓ g) < δ := (dist₁_eq p.2 q.2).ge.trans_lt near
  refine ⟨χ, ψ, φ ⊔ g, eχ.fin, eψ.fin, p.sup q, wχ, le_sup_of_le_right (wψ.le o), le_sup_left, ?_, ?_⟩
  · linarith [mass_mono (p.inf q) p inf_le_left]
  · linarith [mass_mono (p.inf q) q inf_le_right, mass_mono w.1 wχ.1 (w.le eχ.isOpen)]

variable (d : Disjoint F.sites G.sites) (l : v ≤ F.width) (l' : v' ≤ G.width) (p : IsProfile a) (q : IsProfile b)
include d l l' p q

theorem rk_box_inf (o : IsOpenProfile α) : F.width * G.width * rk (box F G v v' a b ⊓ G.Γ (F.K α)) = C.V α (v - mass a) (v' - mass b) := by
  have c : C.Const (G.Γ (F.K α) ⊓ F.T v ⊓ G.T v') := by member
  obtain ⟨y, f, g, dom, e⟩ := (F.val_K.and <| G.val_K.and <| (C.eventually_dom (C.const_alg c)).and (C.val_const c)).exists
  have := (f _ p).1; have := (g _ q).1
  rw [show box F G v v' a b ⊓ G.Γ (F.K α) = G.Γ (F.K α) ⊓ F.T v ⊓ G.T v' ⊓ (F.K a ⊓ G.K b) by unfold box; ac_rfl,
    ← (C.val y).rk_eq (by in_class), PHom.map_inf _ dom (by in_class), e, PHom.map_inf _ ‹_› ‹_›, (f _ p).2, (g _ q).2,
    ← C.degree_graph y p, ← C.degree_graph y q, ← F.h0_van_K _ o l, ← G.rk_sections (by member) (by member) l', G.Γ_inf, G.Γ_inf,
    G.Γ_eq (F.van _), G.Γ_eq (F.T _), mul_assoc]
  congr 3; ac_rfl

theorem exc_box_sub_mem_Icc (f : C.Fin α) (s : comass α = mass α) (x : mass a + mass α ≤ v) (y : mass b + mass α ≤ v') :
    F.width * G.width * exc (box F G v v' a b) (G.Γ (F.K α)) - mass α * (v - mass a + (v' - mass b) - mass α) ∈ Set.Icc 0 (C.E α) := by
  have m := mass_nonneg f.profile
  have r : F.width * G.width * rk (box F G v v' a b) = (v - mass a) * (v' - mass b) := by
    rw [box, F.indep.rk_inf, mul_mul_mul_comm, F.rk_K_T p l, G.rk_K_T q l', max_eq_left (by linarith), max_eq_left (by linarith)]
  have up := C.V_le f.1 (v - mass a) (v' - mass b)
  have low := f.le_V (w := v - mass a) (w' := v' - mass b) (by linarith) (by linarith)
  rw [max_eq_left (by linarith), max_eq_left (by linarith)] at up
  rw [s] at up low
  rw [excess_eq_rank_sub_rank_inf₂, mul_sub, r, rk_box_inf d l l' p q f.1]
  constructor <;> linarith

theorem excess_box_box_le (p' : IsProfile a') (q' : IsProfile b') (t : C.Diagonal δ α) (k : u ≤ F.width) (le : box F G u v' a' b' ≤ box F G v v' a b)
    (h : mass a + mass α ≤ v ∧ mass b + mass α ≤ v' ∧ mass a' + mass α ≤ u ∧ mass b' + mass α ≤ v') :
    F.width * G.width * exc (box F G v v' a b) (box F G u v' a' b' ⊔ G.Γ (F.K α)) ≤ (v - u + (mass a' - mass a) + (mass b' - mass b) + δ) * mass α := by
  have h₁ := (exc_box_sub_mem_Icc d l l' p q t.fin t.comass h.1 h.2.1).2
  have h₂ := (exc_box_sub_mem_Icc d k l' p' q' t.fin t.comass h.2.2.1 h.2.2.2).1
  rw [exc, ← sup_assoc, sup_of_le_left le]
  unfold exc at h₁ h₂
  linarith [t.E_le]

theorem excess_transfer_factor (t : C.Diagonal δ α) (fχ : C.Fin χ) (fψ : C.Fin ψ) (x : mass a + mass ψ + mass α ≤ v) (y : mass b + mass χ + mass α ≤ v')
    (lead : ∀ {F H : Factor C}, Disjoint F.sites H.sites → H.Γ (F.K ψ) ≤ F.K α ⊔ H.K (Z.adj χ)) :
    F.width * G.width * exc (box F G v v' (a + ψ) b) (box F G v v' a (b + χ) ⊔ G.Γ (F.K α)) ≤ δ * mass α := by
  have key := excess_diagonal_le t.fin fχ fψ lead d p q
  clear lead
  have pψ := fψ.profile; have pχ := fχ.profile; have := t.mass_pos; have := mass_nonneg pψ; have := mass_nonneg pχ
  have h₀ := (exc_box_sub_mem_Icc d l l' p q t.fin t.comass (by linarith) (by linarith)).2
  have h₂ := (exc_box_sub_mem_Icc d l l' p (q.add pχ) t.fin t.comass (by linarith) (by rwa [mass_add q pχ])).1
  have e (F : Factor C) {a ψ v} (p : IsProfile a) (q : IsProfile ψ) (l : v ≤ F.width) (x : mass a + mass ψ ≤ v) :
      F.width * exc (F.K a ⊓ F.T v) (F.K (a + ψ)) = mass ψ := by
    rw [excess_eq_rank_sub_rank_inf₂, inf_right_comm, inf_of_le_right (F.K_anti p (p.add q) (le_add_of_nonneg_right q.1)), mul_sub, F.rk_K_T p l,
      F.rk_K_T (p.add q) l, mass_add p q, max_eq_left (by linarith [mass_nonneg q]), max_eq_left (by linarith)]; ring
  have corner : F.width * G.width * exc (box F G v v' a b) (G.K (b + χ) ⊔ F.K (a + ψ)) = mass ψ * mass χ := by
    rw [box, sup_comm, Convex.excess_product (S := F.sites) (by member) (by member) (by member) (by member), mul_mul_mul_comm, e F p pψ l (by linarith),
      e G q pχ l' (by linarith)]
  have count {B₀ B₁ B₂ D D' K : L.Sub Unit} (l₁ : B₁ ≤ B₀) (l₂ : B₂ ≤ B₀) (k₁ : B₁ ≤ K) (k₂ : B₂ ≤ K) (h : B₀ ⊓ D ≤ D') :
      exc B₁ (B₂ ⊔ D) + exc B₂ D + exc B₀ K ≤ exc B₀ D + exc D' K := by
    have e₁ := excess_mono₃ (sup_le (le_inf l₁ k₁) (le_inf l₂ k₂)) (le_refl D)
    have e₂ := excess_mono₃ h (le_refl K)
    rw [excess_eq_rank_sub_rank_inf₂ (B₀ ⊓ K), inf_right_comm, exc, sup_assoc] at e₁
    rw [excess_eq_rank_sub_rank_inf₂ (B₀ ⊓ D)] at e₂
    rw [excess_eq_rank_sub_rank_inf₂ B₀, excess_eq_rank_sub_rank_inf₂ B₀, exc, exc]
    linarith
  have := mul_le_mul_of_nonneg_left (count (K := G.K (b + χ) ⊔ F.K (a + ψ)) (D := G.Γ (F.K α)) (D' := G.Γ (F.K α) ⊓ G.K b ⊓ F.K a)
    (box_anti (F := F) (G := G) (v := v) (v' := v') p q (p.add pψ) q (le_add_of_nonneg_right pψ.1) le_rfl)
    (box_anti p q p (q.add pχ) le_rfl (le_add_of_nonneg_right pχ.1)) (le_sup_of_le_right (inf_le_of_left_le inf_le_left))
    (le_sup_of_le_left (inf_le_of_right_le inf_le_left)) (by clear * -; unfold box; order)) (mul_pos F.width_pos G.width_pos).le
  rw [mass_add q pχ] at h₂
  linarith [t.E_le]

theorem below_move (r : IsProfile φ) (x : mass (a + φ) < v) (y : mass (b + φ) < v') : Below F G (box F G v v' (a + φ) b) (box F G v v' a (b + φ)) := by
  intro ε e
  rw [mass_add ‹_› r] at x y
  obtain ⟨δ, hδ, s⟩ := exists_pos_mul_lt (lt_min e (lt_min (sub_pos.2 x) (sub_pos.2 y))) 6
  simp only [lt_min_iff] at s
  obtain ⟨χ, ψ, ρ, fχ, fψ, pρ, w, lψ, lφ, m₁, m₂⟩ := exists_pair C r hδ
  obtain ⟨η, hη, lead⟩ := Factor.leading C w fψ.1
  have pψ := fψ.profile; have pχ := fχ.profile
  have := mass_mono pψ pρ lψ; have := mass_mono pχ pψ (w.le fψ.1); have := mass_nonneg r
  filter_upwards [C.eventually_diagonal hδ, C.eventually_diagonal hη, C.eventually_mass_le hδ] with α t t' m
  have h₁ := excess_box_box_le d l l' (p.add r) q (p.add pρ) q t l (box_anti (p.add r) q (p.add pρ) q (by gcongr) le_rfl)
  have h₂ := excess_transfer_factor d l l' p q t fχ fψ (by linarith) (by linarith) fun d => by simpa using lead d t'.thin .zero .zero
  have h₃ := excess_box_box_le d l l' p (q.add pχ) p (q.add pρ) t l (box_anti p (q.add pχ) p (q.add pρ) le_rfl (add_le_add le_rfl ((w.le fψ.1).trans lψ)))
  rw [mass_add p r, mass_add p pρ] at h₁
  rw [mass_add q pχ, mass_add q pρ] at h₃
  have := excess_trans₂ (h₁ (by and_intros <;> linarith)) (excess_trans₂ h₂ (h₃ (by and_intros <;> linarith)) le_rfl)
    (box_anti (p.add pψ) q (p.add pρ) q (by gcongr) le_rfl)
  refine le_trans ?_ (this.trans (by nlinarith [t.mass_pos]))
  exact mul_le_mul_of_nonneg_left (excess_mono₃ le_rfl (sup_le_sup_right (box_anti p (q.add r) p (q.add pρ) le_rfl (by gcongr)) _))
    (mul_pos F.width_pos G.width_pos).le

theorem multiply (p' : IsProfile a') (q' : IsProfile b') (e : a + b = a' + b') (x' : mass a' < v) (y' : mass b' < v') :
    Below F G (box F G v v' a b) (box F G v v' a' b') := by
  obtain x | x := le_or_gt v (mass a); exact .of_le (by simp [box, F.K_inf_T_eq_bot p l x])
  obtain y | y := le_or_gt v' (mass b); exact .of_le (by simp [box, G.K_inf_T_eq_bot q l' y])
  obtain ⟨n, hn⟩ := exists_nat_gt (mass a / (v' - max (mass b) (mass b')))
  have gap := sub_pos.2 (max_lt y y')
  have pos : (0 : ℝ) < n := (div_nonneg (mass_nonneg p) gap.le).trans_lt hn
  rw [div_lt_comm₀ gap pos, div_eq_inv_mul] at hn
  suffices ∀ k : ℕ, ∀ t : ℝ, t = k * (n : ℝ)⁻¹ → t ≤ 1 → Below F G (box F G v v' a b) (box F G v v' ((1 - t) • a + t • a') ((1 - t) • b + t • b')) by
    simpa using this n 1 (mul_inv_cancel₀ pos.ne').symm le_rfl
  replace pos := (inv_pos.2 pos).le
  generalize (n : ℝ)⁻¹ = h at *
  intro k
  induction k with
  | zero => rintro t rfl -; exact .of_le (by simp)
  | succ k ih =>
    rintro _ rfl le
    rw [Nat.cast_succ, add_one_mul] at le ⊢
    refine (ih _ rfl (by linarith)).trans ?_
    have t0 : 0 ≤ k * h := by positivity
    generalize k * h = t at *
    have m {a a' : Z → ℝ} {t : ℝ} (p : IsProfile a) (p' : IsProfile a') (t0 : 0 ≤ t) (t1 : t ≤ 1) :
        IsProfile ((1 - t) • a + t • a') ∧ mass ((1 - t) • a + t • a') ≤ max (mass a) (mass a') := by
      refine ⟨(p.smul (sub_nonneg.2 t1)).add (p'.smul t0), ?_⟩
      rw [mass_add (p.smul (sub_nonneg.2 t1)) (p'.smul t0), mass_smul, mass_smul]
      exact Convex.combo_le_max _ _ (sub_nonneg.2 t1) t0 (sub_add_cancel ..)
    have pc := (p.smul (sub_nonneg.2 le)).add (p'.smul t0)
    have e₁ : (1 - (t + h)) • a + t • a' + h • a = (1 - t) • a + t • a' := by module
    have e₂ : (1 - (t + h)) • b + (t + h) • b' + h • a' = (1 - t) • b + t • b' + h • a := by linear_combination (norm := module) -h • e
    have e₃ : (1 - (t + h)) • a + t • a' + h • a' = (1 - (t + h)) • a + (t + h) • a' := by module
    obtain ⟨pb, mb⟩ := m q q' t0 (by linarith)
    have y : mass ((1 - t) • b + t • b' + h • a) < v' := by rw [mass_add pb (p.smul pos), mass_smul]; linarith
    have s₁ := below_move d l l' pc pb (p.smul pos) (e₁ ▸ (m p p' t0 (by linarith)).2.trans_lt (max_lt x x')) y
    have s₂ := (below_move d.symm l' l (m q q' (add_nonneg t0 pos) le).1 pc (p'.smul pos) (e₂ ▸ y)
      (e₃ ▸ (m p p' (add_nonneg t0 pos) le).2.trans_lt (max_lt x x'))).swap d
    rw [e₁] at s₁
    rw [e₂, e₃, box, box, inf_comm (G.K _ ⊓ _), inf_comm (G.K _ ⊓ _)] at s₂
    exact s₁.trans s₂

end RankTwoForms.Multiply
