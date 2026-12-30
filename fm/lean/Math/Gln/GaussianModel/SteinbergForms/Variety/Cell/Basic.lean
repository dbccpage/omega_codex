import Gln.GaussianModel.SteinbergForms.Variety.Cell.Defs

noncomputable section

namespace SteinbergForms
open Maass Filter Topology Set
open scoped Pointwise

variable {G : DimGroup} {I : Type*} {ψ φ A B C : Cell G} {u g : G} {a b s t w : Width} {c δ ε : ℝ} {V : Set G} {f : Profile G}

namespace Width

@[simp] theorem pos_const : Pos (fun _ => c) ↔ 0 < c := by simp [Pos]

@[simp] theorem pos_one : Pos 1 := fun _ => one_pos

theorem Pos.le (p : w.Pos) : 0 ≤ w := fun i => (p i).le

theorem Pos.mono (p : a.Pos) (l : a ≤ b) : b.Pos := fun i => (p i).trans_le (l i)

theorem Pos.add (p : a.Pos) (q : 0 ≤ b) : (a + b).Pos := p.mono (le_add_of_nonneg_right q)

theorem Pos.mul (p : a.Pos) (q : b.Pos) : (a * b).Pos := fun i => mul_pos (p i) (q i)

theorem Pos.div (p : a.Pos) (q : b.Pos) : (a / b).Pos := fun i => div_pos (p i) (q i)

theorem Pos.inv (p : a.Pos) : a⁻¹.Pos := fun i => inv_pos.2 (p i)

theorem Pos.smul (p : a.Pos) (q : 0 < c) : (c • a).Pos := fun i => mul_pos q (p i)

theorem Pos.isUnit (p : a.Pos) : IsUnit a := Pi.isUnit_iff.2 fun i => (p i).ne'.isUnit

theorem Pos.div_iff (q : t.Pos) : (a / t).Pos ↔ a.Pos := forall_congr' fun i => div_pos_iff_of_pos_right (q i)

theorem le_least : c ≤ w.least ↔ ∀ i, c ≤ w i := by simp [least]

theorem least_le (w : Width) (i) : w.least ≤ w i := le_least.1 le_rfl i

theorem Pos.least (p : w.Pos) : 0 < w.least := lt_min (p 0) (p 1)

@[simp] theorem least_const : least (fun _ => c) = c := min_self c

@[gcongr] theorem least_mono (l : a ≤ b) : a.least ≤ b.least := min_le_min (l 0) (l 1)

theorem le_norm (w : Width) (i) : w i ≤ ‖w‖ := (le_abs_self _).trans (norm_le_pi_norm w i)

theorem le_of_norm_le (l : ‖a‖ ≤ b.least) : a ≤ b := fun i => (a.le_norm i).trans (le_least.1 l i)

end Width

namespace DimGroup
variable (G)

theorem vol_pos (p : w.Pos) : 0 < G.vol w := Finset.prod_pos fun i _ => pow_pos (p i) _

theorem vol_nonneg (p : 0 ≤ w) : 0 ≤ G.vol w := Finset.prod_nonneg fun i _ => pow_nonneg (p i) _

@[gcongr] theorem vol_mono (p : 0 ≤ a) (l : a ≤ b) : G.vol a ≤ G.vol b := by
  unfold vol; gcongr with i; exacts [fun i _ => pow_nonneg (p i) _, p i, l i]

theorem vol_mul (a b : Width) : G.vol (a * b) = G.vol a * G.vol b := by simp only [vol, Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]

theorem vol_div (a b : Width) : G.vol (a / b) = G.vol a / G.vol b := by simp only [vol, Pi.div_apply, div_pow, Finset.prod_div_distrib]

@[simp] theorem vol_const (c : ℝ) : G.vol (fun _ => c) = c ^ (2 * G.m) := by simp [vol, ← pow_mul, mul_comm]

@[simp] theorem vol_one : G.vol 1 = 1 := by simp [vol]

@[simp] theorem vol_zero : G.vol 0 = 0 := by simp [vol, G.m_pos.ne']

theorem vol_smul (c : ℝ) (w : Width) : G.vol (c • w) = c ^ (2 * G.m) * G.vol w := G.vol_const c ▸ G.vol_mul (fun _ => c) w

@[fun_prop] theorem continuous_vol : Continuous G.vol := by unfold vol; fun_prop

theorem exists_vol_add_le (a : Width) : ∃ C ≥ 0, ∀ w : Width, 1 ≤ w.least → |G.vol (w + a) / G.vol w - 1| ≤ C / w.least := by
  obtain ⟨K, k⟩ := (ContDiff.locallyLipschitz (𝕂 := ℝ) (f := fun b => G.vol (1 + b)) (by unfold vol; fun_prop)).locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact (isCompact_closedBall (0 : Width) ‖a‖)
  refine ⟨K * ‖a‖, by positivity, fun w l => ?_⟩
  have p : w.Pos := fun i => one_pos.trans_le (Width.le_least.1 l i)
  have n : ‖a / w‖ ≤ ‖a‖ / w.least := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [Pi.div_apply, norm_div, Real.norm_of_nonneg (p i).le]; gcongr; exacts [norm_le_pi_norm a i, w.least_le i]
  have h := k.dist_le_mul (a / w) (mem_closedBall_zero_iff.2 (n.trans (div_le_self (norm_nonneg _) l))) 0 (by simp)
  rw [← vol_div, show (w + a) / w = 1 + a / w from funext fun i => by simp [add_div, (p i).ne'], mul_div_assoc]
  grw [← n]; simpa [Real.dist_eq] using h

end DimGroup

namespace Cell

instance instMulActionCarrier : MulAction G (Cell G) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]

@[simp] protected theorem zero_le (ψ : Cell G) : 0 ≤ ψ := bot_le

@[simp] theorem le_zero : ψ ≤ 0 ↔ ψ = 0 := le_bot_iff

@[simp] theorem zero_sup (ψ : Cell G) : 0 ⊔ ψ = ψ := bot_sup_eq ψ

@[simp] theorem sup_zero (ψ : Cell G) : ψ ⊔ 0 = ψ := sup_bot_eq ψ

theorem ne_zero : ψ ≠ 0 ↔ ∃ u a, (u, a) ∈ ψ := by simp [Cell.ext_iff]

theorem disjoint_def : Disjoint ψ φ ↔ ∀ u a, (u, a) ∈ ψ → (u, a) ∉ φ := by simp [_root_.disjoint_iff, Cell.ext_iff]

@[simp] theorem mem_finsetSup {s : Finset I} {ψ : I → Cell G} {p} : p ∈ s.sup ψ ↔ ∃ i ∈ s, p ∈ ψ i := by
  induction s using Finset.cons_induction <;> simp [*]

@[simp] theorem about_one (ψ : Cell G) : ψ.about 1 = ψ := by ext; simp

@[simp] theorem about_zero (g : G) : (0 : Cell G).about g = 0 := rfl

theorem about_about (ψ : Cell G) (g h : G) : (ψ.about g).about h = ψ.about (g * h) := by ext; simp [mul_assoc]

theorem about_sup (ψ φ : Cell G) (g : G) : (ψ ⊔ φ).about g = ψ.about g ⊔ φ.about g := rfl

theorem about_sub (ψ φ : Cell G) (g : G) : (ψ - φ).about g = ψ.about g - φ.about g := by ext; simp [mem_sub]

theorem about_lower (ψ : Cell G) (δ) (g : G) : (ψ.lower δ).about g = (ψ.about g).lower δ := by ext; simp

theorem translate_about (g : G) (ψ : Cell G) (h : G) : g • ψ.about h = (g • ψ).about h := by ext; simp [mul_assoc]

@[gcongr] theorem about_mono (l : ψ ≤ φ) (g : G) : ψ.about g ≤ φ.about g := fun _ h => l h

@[simp] theorem translate_zero (g : G) : g • (0 : Cell G) = 0 := rfl

theorem translate_sup (g : G) (ψ φ : Cell G) : g • (ψ ⊔ φ) = g • ψ ⊔ g • φ := rfl

theorem translate_lower (g : G) (ψ : Cell G) (δ) : g • ψ.lower δ = (g • ψ).lower δ := by ext; simp

@[gcongr] theorem translate_mono (l : ψ ≤ φ) (g : G) : g • ψ ≤ g • φ := fun _ h => l h

@[simp] theorem star_zero : (0 : Cell G).star = 0 := rfl

@[simp] theorem star_star (ψ : Cell G) : ψ.star.star = ψ := by ext; simp

theorem star_lower (ψ : Cell G) (δ) : (ψ.lower δ).star = ψ.star.lower δ := by ext; simp

theorem star_translate (g : G) (ψ : Cell G) : (g • ψ).star = ψ.star.about g⁻¹ := by ext; simp

@[gcongr] theorem star_mono (l : ψ ≤ φ) : ψ.star ≤ φ.star := fun _ h => l h

theorem lower_le_self (ψ : Cell G) (δ) : ψ.lower δ ≤ ψ := fun _ h => mem_of_le h.2 h.1 fun _ => by simp

@[simp] theorem lower_zero_eq (ψ : Cell G) : ψ.lower 0 = ψ := by ext; simpa using pos

@[gcongr] theorem lower_le_lower (l : ψ ≤ φ) (d : ε ≤ δ) : ψ.lower δ ≤ φ.lower ε :=
  fun _ h => ⟨h.1, mem_of_le (l h.2) (h.1.add fun _ => le_sup_right) fun _ => by beta_reduce; gcongr⟩

theorem lower_lower (ψ : Cell G) (d : 0 ≤ δ) (e : 0 ≤ ε) : (ψ.lower δ).lower ε = ψ.lower (ε + δ) := by
  ext; simp only [mem_lower, max_eq_left d, max_eq_left e, max_eq_left (add_nonneg e d), add_assoc]
  exact and_congr_right fun p => and_iff_right (p.add fun _ => e)

theorem sub_le (C A : Cell G) : C - A ≤ C := fun _ ⟨q, _, r, _, m⟩ => mem_of_le m q (le_add_of_nonneg_left r.le)

@[gcongr] theorem sub_mono (l : ψ ≤ φ) (k : B ≤ A) : ψ - A ≤ φ - B := fun _ ⟨q, a, r, n, m⟩ => ⟨q, a, r, fun h => n (k h), l m⟩

@[simp] protected theorem sub_zero (C : Cell G) : C - 0 = C := (sub_le ..).antisymm fun _ m =>
  let ⟨δ, d, h⟩ := exists_add_mem m; ⟨pos m, fun _ => δ, fun _ => d, id, by rwa [add_comm]⟩

@[simp] protected theorem sub_self (C : Cell G) : C - C = 0 := le_zero.1 fun _ ⟨q, _, r, n, m⟩ => n (mem_of_le m r (le_add_of_nonneg_right q.le))

theorem sup_sub_sup_le (B C A : Cell G) : B ⊔ C - B ⊔ A ≤ C - A := fun _ ⟨q, a, r, n, m⟩ =>
  ⟨q, a, r, n ∘ .inr, m.resolve_left fun h => n (.inl (mem_of_le h r (le_add_of_nonneg_right q.le)))⟩

theorem inf_sub_inf_le (B C A : Cell G) : B ⊓ C - B ⊓ A ≤ C - A := fun _ ⟨q, a, r, n, m⟩ =>
  ⟨q, a, r, fun h => n ⟨mem_of_le m.1 r (le_add_of_nonneg_right q.le), h⟩, m.2⟩

@[simp] theorem one_scale (ψ : Cell G) : (1 : Width) • ψ = ψ := by ext; simp

@[simp] theorem real_one_smul (ψ : Cell G) : (1 : ℝ) • ψ = ψ := ψ.one_scale

@[simp] theorem scale_zero (t : Width) : t • (0 : Cell G) = 0 := by ext; simp

@[simp] protected theorem smul_zero (c : ℝ) : c • (0 : Cell G) = 0 := scale_zero _

theorem scale_of_not (n : ¬t.Pos) (ψ : Cell G) : t • ψ = 0 := by ext; simp [n]

theorem smul_of_nonpos (n : c ≤ 0) (ψ : Cell G) : c • ψ = 0 := scale_of_not (by simpa) ψ

theorem scale_scale (p : t.Pos) (s : Width) (ψ : Cell G) : t • s • ψ = (t * s) • ψ := by
  ext; simp only [mem_scale, p, true_and, div_div]; exact and_congr_left' (forall_congr' fun i => (mul_pos_iff_of_pos_left (p i)).symm)

theorem scale_comm (t s : Width) (ψ : Cell G) : t • s • ψ = s • t • ψ := by ext; simp only [mem_scale, div_right_comm _ t, and_left_comm]

theorem smul_scale (p : 0 < c) (t : Width) (ψ : Cell G) : c • t • ψ = (c • t) • ψ := scale_scale (fun _ => p) ..

protected theorem smul_smul (p : 0 < c) (δ : ℝ) (ψ : Cell G) : c • δ • ψ = (c * δ) • ψ := smul_scale p ..

theorem inv_scale (p : t.Pos) (ψ : Cell G) : t⁻¹ • t • ψ = ψ := by rw [scale_scale p.inv, p.isUnit.inv_mul_cancel, one_scale]

theorem scale_inv (p : t.Pos) (ψ : Cell G) : t • t⁻¹ • ψ = ψ := by rw [scale_comm, inv_scale p]

theorem scale_sup (t : Width) (ψ φ : Cell G) : t • (ψ ⊔ φ) = t • ψ ⊔ t • φ := by ext; simp [and_or_left]

theorem scale_inf (t : Width) (ψ φ : Cell G) : t • (ψ ⊓ φ) = t • ψ ⊓ t • φ := by ext; simp only [mem_scale, mem_inf]; tauto

theorem scale_about (t : Width) (ψ : Cell G) (g : G) : t • ψ.about g = (t • ψ).about g := by ext; simp

theorem scale_translate (t : Width) (g : G) (ψ : Cell G) : t • g • ψ = g • t • ψ := by ext; simp

theorem scale_star (t : Width) (ψ : Cell G) : t • ψ.star = (t • ψ).star := by ext; simp

@[gcongr] theorem scale_mono (t : Width) (l : ψ ≤ φ) : t • ψ ≤ t • φ := le_def.2 fun _ _ h => mem_scale.2 ((mem_scale.1 h).imp_right (l ·))

@[gcongr] theorem smul_mono (c : ℝ) (l : ψ ≤ φ) : c • ψ ≤ c • φ := scale_mono _ l

theorem mul_mem_scale (p : t.Pos) : (u, t * a) ∈ t • ψ ↔ (u, a) ∈ ψ := by simp [p, p.isUnit.mul_div_cancel_left]

theorem scale_le_scale (l : s ≤ t) (ψ : Cell G) : s • ψ ≤ t • ψ := le_def.2 fun _ _ h =>
  have ⟨p, m⟩ := mem_scale.1 h
  mem_scale.2 ⟨p.mono l, mem_of_le m ((pos h).div (p.mono l)) fun i => div_le_div_of_nonneg_left (pos h i).le (p i) (l i)⟩

theorem smul_le_smul (l : c ≤ δ) (ψ : Cell G) : c • ψ ≤ δ • ψ := scale_le_scale (fun _ => l) ψ

theorem scale_sub (p : t.Pos) (ψ φ : Cell G) : t • (ψ - φ) = t • ψ - t • φ := by
  ext u b
  obtain ⟨b, rfl⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.1 p.isUnit).2 b
  have e (a) : (t * a).Pos ↔ a.Pos := forall_congr' fun i => mul_pos_iff_of_pos_left (p i)
  rw [mul_mem_scale p, mem_sub, mem_sub, Iff.comm, (IsUnit.isUnit_iff_mulLeft_bijective.1 p.isUnit).2.exists]
  simp only [← mul_add, mul_mem_scale p, e]

theorem scale_box (p : t.Pos) (f : Fin 2 → Profile G) : t • box f = box fun i => t i • f i := by
  ext; simp only [mem_scale, mem_box, p, p.div_iff, true_and, Pi.div_apply, div_lt_iff₀' (p _), Divisor.smul_apply, max_eq_left (p _).le]

theorem smul_cube (p : 0 < c) (f : Profile G) : c • cube f = cube (c • f) := scale_box (fun _ => p) _

theorem mem_scale_cube (p : t.Pos) : (u, a) ∈ t • cube f ↔ a.Pos ∧ ∀ i, a i < t i * f u := by
  simp only [cube, scale_box p, mem_box, Divisor.smul_apply, max_eq_left (p _).le]

@[gcongr] theorem box_mono {f k : Fin 2 → Profile G} (l : f ≤ k) : box f ≤ box k := fun _ h => ⟨h.1, fun i => (h.2 i).trans_le (l i _)⟩

@[gcongr] theorem cube_mono {k : Profile G} (l : f ≤ k) : cube f ≤ cube k := box_mono fun _ => l

theorem le_peak (m : (u, a) ∈ ψ) : a ≤ ψ.peak := fun i => le_ciSup (f := fun p : ψ => p.1.2 i)
  (.mono (by rintro _ ⟨p, rfl⟩; exact ⟨p, subset_closure p.2, rfl⟩) (ψ.isCompact.bddAbove_image (f := fun p => p.2 i) (by fun_prop))) ⟨_, m⟩

theorem lt_peak (m : (u, a) ∈ ψ) (i) : a i < ψ.peak i := let ⟨_, d, h⟩ := exists_add_mem m; (lt_add_of_pos_right _ d).trans_le (le_peak h i)

@[simp] theorem peak_nonneg (ψ : Cell G) (i) : 0 ≤ ψ.peak i := Real.iSup_nonneg fun p => (pos p.2 i).le

theorem peak_apply_le {i} (p : 0 ≤ c) (h : ∀ u a, (u, a) ∈ ψ → a i ≤ c) : ψ.peak i ≤ c := Real.iSup_le (fun q => h _ _ q.2) p

theorem peak_le (p : 0 ≤ w) (h : ∀ u a, (u, a) ∈ ψ → a ≤ w) : ψ.peak ≤ w := fun i => peak_apply_le (p i) fun u a m => h u a m i

@[gcongr] theorem peak_mono (l : ψ ≤ φ) : ψ.peak ≤ φ.peak := peak_le φ.peak_nonneg fun _ _ m => le_peak (l m)

@[simp] theorem peak_zero : (0 : Cell G).peak = 0 := (peak_le le_rfl (by simp)).antisymm (peak_nonneg 0)

theorem peak_pos : ψ.peak.Pos ↔ ψ ≠ 0 := ⟨by rintro p rfl; simpa using p 0, fun n => let ⟨_, _, m⟩ := ne_zero.1 n; (pos m).mono (le_peak m)⟩

theorem peak_comap (ψ : Cell G) (e t q) : (ψ.comap e t q).peak = ψ.peak / t := by
  refine (peak_le (fun i => div_nonneg (ψ.peak_nonneg i) (q i).le) fun _ _ m i => (le_div_iff₀ (q i)).2 (le_peak (mem_comap.1 m) i)).antisymm
    fun i => (div_le_iff₀ (q i)).2 (peak_apply_le (mul_nonneg (peak_nonneg ..) (q i).le) fun u a m => (div_le_iff₀ (q i)).1 ?_)
  exact le_peak (u := e.symm u) (a := a / t) (by simpa [q.isUnit.div_mul_cancel]) i

@[simp] theorem peak_translate (g : G) (ψ : Cell G) : (g • ψ).peak = ψ.peak := (peak_comap ..).trans (div_one _)

@[simp] theorem peak_about (g : G) (ψ : Cell G) : (ψ.about g).peak = ψ.peak := (peak_comap ..).trans (div_one _)

@[simp] theorem peak_star (ψ : Cell G) : ψ.star.peak = ψ.peak := (peak_comap ..).trans (div_one _)

theorem scale_eq (p : t.Pos) (ψ : Cell G) : t • ψ = ψ.comap (.refl G) t⁻¹ p.inv := dite_eq_left p

theorem peak_scale (p : t.Pos) (ψ : Cell G) : (t • ψ).peak = t * ψ.peak := by rw [scale_eq p, peak_comap, div_inv_eq_mul, mul_comm]

@[simp] theorem peak_smul (c : ℝ) (ψ : Cell G) : (c • ψ).peak = max c 0 • ψ.peak := by
  obtain p | p := le_or_gt c 0
  · simp [smul_of_nonpos, p]
  · rw [max_eq_left p.le]; exact peak_scale (fun _ => p) ψ

@[simp] theorem peak_sup (ψ φ : Cell G) : (ψ ⊔ φ).peak = ψ.peak ⊔ φ.peak :=
  (peak_le (le_sup_of_le_left ψ.peak_nonneg) fun _ _ m => (mem_sup.1 m).elim (le_sup_of_le_left ∘ le_peak) (le_sup_of_le_right ∘ le_peak)).antisymm
    (sup_le (peak_mono le_sup_left) (peak_mono le_sup_right))

theorem peak_box_le (f : Fin 2 → Profile G) (i) : (box f).peak i ≤ (f i).peak :=
  peak_apply_le (f i).peak_nonneg fun _ _ m => (m.2 i).le.trans ((f i).le_peak _)

theorem mem_supp (m : (u, a) ∈ ψ) : u ∈ ψ.supp := subset_closure ⟨a, m⟩

theorem supp_subset_iff (c : IsClosed V) : ψ.supp ⊆ V ↔ ∀ u a, (u, a) ∈ ψ → u ∈ V := c.closure_subset_iff.trans (by simp [subset_def])

theorem isCompact_supp (ψ : Cell G) : IsCompact ψ.supp :=
  (ψ.isCompact.image continuous_fst).closure_of_subset fun _ ⟨_, m⟩ => ⟨_, subset_closure m, rfl⟩

@[gcongr] theorem supp_subset (l : ψ ≤ φ) : ψ.supp ⊆ φ.supp := closure_mono fun _ ⟨a, m⟩ => ⟨a, l m⟩

@[simp] theorem supp_zero : (0 : Cell G).supp = ∅ := by simp [supp]

theorem supp_sup_eq (ψ φ : Cell G) : (ψ ⊔ φ).supp = ψ.supp ∪ φ.supp := by simp only [supp, ← closure_union, mem_sup, exists_or]; rfl

theorem supp_comap (ψ : Cell G) (e t q) : (ψ.comap e t q).supp = e ⁻¹' ψ.supp := by
  rw [supp, supp, e.preimage_closure]
  exact congrArg _ (Set.ext fun u => ⟨fun ⟨_, m⟩ => ⟨_, m⟩, fun ⟨a, m⟩ => ⟨a / t, by simpa [q.isUnit.div_mul_cancel]⟩⟩)

theorem supp_star_eq (ψ : Cell G) : ψ.star.supp = ψ.supp⁻¹ := supp_comap ..

theorem supp_translate_eq (g : G) (ψ : Cell G) : (g • ψ).supp = (g⁻¹ * ·) ⁻¹' ψ.supp := supp_comap ..

theorem supp_about_eq (g : G) (ψ : Cell G) : (ψ.about g).supp = (· * g⁻¹) ⁻¹' ψ.supp := supp_comap ..

theorem supp_scale (p : t.Pos) (ψ : Cell G) : (t • ψ).supp = ψ.supp := by rw [scale_eq p, supp_comap]; rfl

theorem supp_scale_subset (t : Width) (ψ : Cell G) : (t • ψ).supp ⊆ ψ.supp := by by_cases p : t.Pos <;> simp [supp_scale, scale_of_not, p]

theorem supp_smul_subset (c : ℝ) (ψ : Cell G) : (c • ψ).supp ⊆ ψ.supp := supp_scale_subset ..

theorem supp_box_subset (f : Fin 2 → Profile G) (i) : (box f).supp ⊆ tsupport (f i) := closure_mono fun _ ⟨_, m⟩ => ((m.1 i).trans (m.2 i)).ne'

theorem supp_cube_subset (f : Profile G) : (cube f).supp ⊆ tsupport f := supp_box_subset _ 0

end Cell
end SteinbergForms
