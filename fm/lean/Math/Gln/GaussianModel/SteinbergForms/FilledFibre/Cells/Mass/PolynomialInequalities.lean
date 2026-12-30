import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.Embedding

noncomputable section
namespace SteinbergForms.Filling.Cells
open SteinbergRankThree.Half Set SteinbergForms.Leaf Mass MvPolynomial
open Filter hiding map
open SteinbergForms.Local hiding Pt sum_le add_le sub_le
open SteinbergRankThree.Datum (ℓ)

variable [SteinbergRankThree.Datum] {S α ι : Type} [Fintype ι] {n k : ℕ} {Y : Set S} {u : α → S → Cl} {P : S → Set (Pt n)} {ρ : S → ι → Pt n → ℝ} {R ε c : ℝ}

theorem Mass.near_coords (h : Saturated Y u) {F} (m : F ∈ both n u) (l : R < 1) (p : 0 < ε) :
    ∃ k, ∃ G ∈ ring (coords n u k), ∀ y ∈ Y, ∀ z : Pt n, ‖z.entry‖ ≤ R → ‖G (y, z) - F (y, z)‖ ≤ ε :=
  let ⟨k, r⟩ := (eventually_regular (P := fun _ => {z | ‖z.entry‖ ≤ R}) h.le l (fun _ _ _ => id) m).exists
  let ⟨G, a, b⟩ := (regular.closed r).2 ε p
  ⟨k, G, a, fun y m z o => b (y, z) ⟨m, o⟩⟩

theorem IsSize.exists_coords {ρ : S → Pt n → ℝ} (a : IsSize Y u ρ) (h : Saturated Y u) (l : R < 1) (p : 0 < ε) :
    ∃ G, (∀ᶠ k in atTop, G ∈ ring (coords n u k)) ∧ ∀ y ∈ Y, ∀ z : Pt n, ‖z.entry‖ ≤ R → max ‖G (y, z)‖ ε = max (ρ y z) ε :=
  let ⟨_, m, e⟩ := (a R l).exists_mem p
  let ⟨k, G, a, b⟩ := near_coords h m l p
  ⟨G, (eventually_ge_atTop k).mono fun _ l => coords_mono l a, fun y m z o => (max_of_near (b y m z o)).trans (e (y, z) ⟨m, o⟩)⟩

omit [SteinbergRankThree.Datum] in
theorem Mass.le_iff_of_max {a b : ℝ} (e : max a ε = max b ε) (l : ε ≤ c) : a ≤ c ↔ b ≤ c := by simpa [l] using congr($e ≤ c)

theorem Mass.entry_le {z : Pt n} (h : ‖z.entry‖ ≤ R) (i j) : ‖z.entry i j‖ ≤ R := (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans h)

theorem Mass.entry_gen (a) (i j : Fin n) (t) : (·.entry i j t) ∈ Kummer.generators n a := ⟨mem_polyAlg.1 (entry_mem_polyAlg i j t), by simp⟩

variable [NeZero n]

variable (n) in
theorem Mass.exists_box (l : R < 1) : ∃ a, (∀ z : Pt n, ‖z.entry‖ ≤ R → z ∈ Kummer.box n a) ∧ ∃ R < 1, ∀ z ∈ Kummer.box n a, ‖z.entry‖ ≤ R := by
  obtain ⟨δ, δ₀, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((tendsto_value Cl 1).eventually_le_const (pow_pos inv_p_pos 2))
  obtain ⟨a, s⟩ := (eventually_smul_le Cl l δ₀).exists
  obtain ⟨R, o, b⟩ := exists_box_le a
  exact ⟨a, fun z h i j => by simpa using H (mem_closedBall_zero_iff.2 (s _ (entry_le h i j))), R, o,
    fun z m => by simpa only [pi_norm_le_iff_of_nonempty] using fun i j => b _ (m i j)⟩

namespace Pieces
variable (h : Pieces Y u P ρ)
include h

theorem exists_inv {d} (m : d ∈ ring (coords n u k)) (p : 0 < c) (l : ∀ p ∈ total Y P, c ≤ ‖d p‖) (e : 0 < ε) :
    ∃ g ∈ both n u, ∀ p ∈ total Y P, ‖1 - d p * g p‖ ≤ ε := by
  obtain ⟨R, R₁, bdd⟩ := h.bdd
  obtain ⟨a, sub, R', o, sup⟩ := exists_box n R₁
  obtain ⟨J, _, φ, size, sel⟩ := h.select
  let τ := Sum.elim φ fun i y => ρ y i
  choose E mem same using fun j => (show IsSize Y u (τ j) from j.rec size h.size).exists_coords h.saturated o one_pos
  let v (j : Kummer.generators n a ⊕ α) (p : S × Pt n) := Sum.elim (·.1 p.2) (u · p.1) j
  have le (k) : ring (coords n u k) ≤ ring v :=
    Algebra.adjoin_le (range_subset_iff.2 (Sum.rec (fun p => mem_ring v (.inl ⟨_, entry_gen a p.1 p.2 _⟩)) fun a => mem_ring v (.inr a)))
  have key (y) (m : y ∈ Y) (z) (o : z ∈ Kummer.box n a) : (∀ j, ‖E j (y, z)‖ ≤ 1) ↔ z ∈ P y := by
    simp only [le_iff_of_max (same _ y m z (sup z o)) le_rfl]; rw [(sel y m).1]; exact Sum.forall
  obtain ⟨g, i, b⟩ := exists_inv_cut (u := v) (saturated_prod h.saturated saturated_box) (fun j => (mem j).exists.elim (le · ·)) (le k m) p e
    fun q m o => l q ⟨m.1, (key _ m.1 _ m.2).1 o⟩
  exact ⟨g, Algebra.adjoin_le (range_subset_iff.2 (Sum.rec (fun f => Algebra.subset_adjoin (.inr ⟨f.1, mem_polyAlg.2 f.2.1, rfl⟩))
    fun a => Algebra.subset_adjoin (.inl ⟨a, rfl⟩))) i, fun q m => have o := sub _ (bdd _ m.1 _ m.2); b q ⟨m.1, o⟩ ((key _ m.1 _ o).2 m.2)⟩

theorem inv_mem {F} (m : F ∈ limits (both n u) (total Y P)) (p : 0 < c) (l : ∀ p ∈ total Y P, c ≤ ‖F p‖) : F⁻¹ ∈ limits (both n u) (total Y P) := by
  refine ⟨⟨c⁻¹, by positivity, fun q m => by simpa using inv_anti₀ p (l q m)⟩, fun ε e => ?_⟩
  obtain ⟨R, R₁, bdd⟩ := h.bdd
  have δ : 0 < min (c / 2) (ε * c * c) := by positivity
  obtain ⟨f, i, a⟩ := m.2 _ δ
  obtain ⟨k, d, i, b⟩ := near_coords h.saturated i R₁ δ
  have near (q) (m : q ∈ total Y P) := le_min_iff.1 (near_trans (x := toC (d q)) (by rw [← map_sub, norm_toC]; exact b _ m.1 _ (bdd _ m.1 _ m.2)) (a q m))
  have big (q) (m : q ∈ total Y P) : c ≤ ‖d q‖ := by rw [← norm_toC, norm_eq_of_near (y := F q) (by linarith [near q m, l q m])]; exact l q m
  obtain ⟨g, i, b⟩ := h.exists_inv i p big (mul_pos e p)
  refine ⟨g, i, fun q m => ?_⟩
  have z := norm_pos_iff.1 (p.trans_le (big q m))
  refine near_trans (y := toC (d q)⁻¹) ?_ ?_
  · grw [← map_sub, norm_toC, norm_sub_rev, ← one_div, div_sub' z, norm_div, b q m, ← big q m, mul_div_cancel_right₀ _ p.ne']
  · grw [map_inv₀, Pi.inv_apply, inv_sub_inv ((map_ne_zero _).2 z) (norm_pos_iff.1 (p.trans_le (l q m))), norm_div, norm_sub_rev, (near q m).2, norm_mul, norm_toC, ← big q m, ← l q m]
    · apply le_of_eq; field_simp
    · exact mul_pos p (p.trans_le (l q m))

theorem exists_inv_form : ∃ j k, ∃ I ∈ ring (coords n u k), ∀ p ∈ total Y P, ‖1 - form (.of p.2.log) j * I p‖ ≤ (ℓ : ℝ)⁻¹ ^ 2 := by
  obtain ⟨R, R₁, bdd⟩ := h.bdd
  obtain ⟨j, c, p, l⟩ := h.smooth
  have m := form_mem (A := both n u) (L := fun p => .of p.2.log) (fun a b => Algebra.subset_adjoin (.inr ⟨_, Algebra.subset_adjoin (.inr ⟨(a, b), rfl⟩), rfl⟩)) j
  obtain ⟨_, r⟩ := (eventually_regular h.saturated.le R₁ bdd m).exists
  obtain ⟨N, N₀, b⟩ := (regular.closed r).1
  have δ := div_pos (pow_pos inv_p_pos 2) N₀
  obtain ⟨g, i, a⟩ := (h.inv_mem (limits.of_mem m b) p fun q m => (l _ m.1 _ m.2).trans (norm_toC _).ge).2 _ δ
  obtain ⟨k, I, i, near⟩ := near_coords h.saturated i R₁ δ
  simp only [Pi.inv_apply, ← map_inv₀, ← map_sub, norm_toC] at a
  refine ⟨j, k, I, i, fun q m => ?_⟩
  have := norm_mul_le_of_le (b q m) (near_trans (near _ m.1 _ (bdd _ m.1 _ m.2)) (a q m))
  rwa [mul_sub, mul_inv_cancel₀ (norm_pos_iff.1 (p.trans_le (l _ m.1 _ m.2))), mul_div_cancel₀ _ N₀.ne', norm_sub_rev] at this

theorem exists_model (p : 0 < ε) (l : R < 1) : ∃ Z : ι → S × Pt n → Cl, (∀ y ∈ Y, Agrees (P y ∪ {z | ‖z.entry‖ ≤ R}) (ρ y) ε fun i z => Z i (y, z)) ∧
    ∀ᶠ k in atTop, Nonempty (Model Y u P Z k) := by
  obtain ⟨r, r₁, bdd⟩ := h.bdd
  obtain ⟨R', lt, R₁⟩ := exists_between (max_lt l (max_lt r₁ one_pos))
  rw [max_lt_iff] at lt
  have big (y) (m : y ∈ Y) (z) (o : z ∈ P y) : ‖z.entry‖ ≤ R' := (le_max_of_le_left (bdd y m z o)).trans lt.2.le
  choose Z mem same using fun i => (h.size i).exists_coords h.saturated R₁ (lt_min p one_pos)
  refine ⟨Z, fun y m i z o => by simpa [max_assoc] using congr(max $(same i y m z (o.elim (big y m z) (le_trans · lt.1.le))) ε), ?_⟩
  obtain ⟨J, _, φ, size, sel⟩ := h.select
  choose Φ mem' same' using fun j => (size j).exists_coords h.saturated R₁ one_half_pos
  obtain ⟨j, k₀, I, i, inv⟩ := h.exists_inv_form
  filter_upwards [eventually_all.2 mem, eventually_all.2 mem', eventually_ge_atTop k₀, Residue.eventually_radius (ι := Unit) (le_max_right ..) lt.2 R₁]
    with k mem mem' le ⟨ϱ, ϱ₀, ϱ₁, rad⟩
  replace rad (x : Roots Cl) : (‖x ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - 1‖ ≤ ‖ϱ‖ → ‖x‖ ≤ R') ∧ (‖x‖ ≤ max r 0 → ‖x ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - 1‖ < ‖ϱ‖) := by
    have := rad fun _ => Roots.up x
    rwa [show coordAt k (fun _ : Unit => Roots.up x) = fun _ => toC (x ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - 1) by ext; simp [coordAt], pi_norm_const, pi_norm_const, norm_toC,
      Roots.norm_up] at this
  choose F hF using fun j => exists_of_mem_ring (mem' j)
  obtain ⟨I, hI⟩ := exists_of_mem_ring (coords_mono le i)
  obtain ⟨-, N, N₀, b⟩ := (exists_lipschitz I).imp fun _ => Exists.imp fun _ => And.imp_right fun h w l => (h w l).1
  obtain ⟨_, i, near⟩ := (form_mem (logs_mem (k := k) (t := id) (U := {t : Fin n × Fin n → Cl | ∀ p, ‖t p - 1‖ ≤ ‖ϱ‖})
    (fun p => closed.of_mem (mem_ring (fun p (t : Fin n × Fin n → Cl) => t p) p) fun t m => le_of_near ((m p).trans ϱ₁.le) norm_one.le) ϱ₁ fun _ => id) j).2 _ (div_pos (pow_pos inv_p_pos 2) N₀)
  obtain ⟨L, hL⟩ := exists_of_mem_ring i
  obtain ⟨G, hG⟩ : ∃ G, ∀ y ∈ Y, ∀ t : Fin n × Fin n → Cl, (∀ p, ‖t p - 1‖ ≤ ‖ϱ‖) →
      ‖ℓ * eval (Sum.elim t (u · y)) G - (1 - form (logs k t) j * eval (Sum.elim t (u · y)) I)‖ ≤ (ℓ : ℝ)⁻¹ ^ 2 := by
    refine ⟨(ℓ : Cl)⁻¹ • (1 - rename .inl L * I), fun y m t o => ?_⟩
    have := norm_mul_le_of_le (near t o) (b (Sum.elim t (u · y)) (Sum.rec (fun p => le_of_near ((o p).trans ϱ₁.le) norm_one.le) (h.saturated.le · y m)))
    rw [div_mul_cancel₀ _ N₀.ne', sub_mul, norm_sub_rev, ← hL] at this
    simpa [eval_rename] using this
  replace same (i y m z o) := le_iff_of_max (same i y m z o) (min_le_right ..)
  refine nonempty_model (j := j) h.saturated (by simpa using h.card) h.bdd mem ϱ₀ ϱ₁ (fun o : Option J => o.elim G F) I (fun y m z a b c => ?_) (fun y m z o => ?_)
    fun y m t a b => le_trans (le_of_near' ((hG y m t a).trans sq_le_inv.le) ((norm_mul_le_of_le norm_ell.le (b none)).trans (mul_one _).le)) inv_p_le_half
  · have o : ‖z.entry‖ ≤ R' := by simpa only [pi_norm_le_iff_of_nonempty] using fun i j => (rad _).1 (a (i, j))
    exact (sel y m).1.ge ⟨fun j => (le_iff_of_max (same' j y m z o) one_half_lt_one.le).1 (hF j _ ▸ b (some j)), fun i => (same i y m z o).1 (c i)⟩
  have a (p : Fin n × Fin n) := (rad _).2 (le_max_of_le_left (entry_le (bdd y m z o) p.1 p.2))
  refine ⟨a, Option.rec ?_ fun j => ?_, fun i => (same i y m z (big y m z o)).2 (((sel y m).1.le o).2 i)⟩
  · have := (le_of_near (hG y m (zeta k · z) fun p => (a p).le) (by have := inv (y, z) ⟨m, o⟩; rw [← hI] at this; rwa [logs_zeta])).trans_lt sq_le_inv
    rwa [norm_mul, norm_ell, mul_lt_iff_lt_one_right inv_p_pos] at this
  · rw [Option.elim_some, hF]
    exact (le_max_left ..).trans_lt ((same' j y m z (big y m z o)).trans_lt (max_lt ((sel y m).2 z o j) one_half_lt_one))

end Pieces
end SteinbergForms.Filling.Cells
