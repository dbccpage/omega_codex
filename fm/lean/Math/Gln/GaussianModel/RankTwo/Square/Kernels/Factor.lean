import Gln.GaussianModel.RankTwo.Square.Kernels.Profile
import Gln.GaussianModel.RankTwo.Square.Kernels.Flow

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Integers Lin.Sub Filter Topology MeasureTheory Set Real
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} {Q : Square Θ}
  {φ ψ χ : Posn → ℝ} {t : Posn} {w w' : ℝ} {S : Set Site} {A X Y : L.Sub ι} {α : Type}

namespace Factor
variable (F : Q.Factor)

theorem width_pos : 0 < F.width := F.raw.width_pos
@[simp] theorem width_ne_zero : F.width ≠ 0 := F.width_pos.ne'
theorem countable : F.sites.Countable := F.raw.countable
theorem eq_of_le (l : X ≤ Y) (h : F.width * rk Y ≤ F.width * rk X) : X = Y := eq_of_le_of_rk_le l (le_of_mul_le_mul_left h F.width_pos)

def copy (g : Equiv.Perm Site) : Q.Factor := ⟨F.raw.copy g⟩
@[simp] theorem copy_width (g) : (F.copy g).width = F.width := rfl
@[simp] theorem copy_sites (g) : (F.copy g).sites = g '' F.sites := rfl
@[simp] theorem copy_T (g w) : (F.copy g).T w = perm g (F.T w) := rfl
@[simp] theorem copy_K (g φ) : (F.copy g).K φ = perm g (F.K φ) := rfl

@[simp] theorem on_T (w) : On F.sites (F.T w) := F.raw.on_T w
@[simp] theorem neutral_T (w) : Neutral (F.T w) := F.raw.neutral_T w
@[simp] theorem bundle_T (w) : Bdl (F.T w) := (F.neutral_T w).1
@[simp] theorem ht_T (w) : ht (F.T w) = 0 := (F.neutral_T w).2
@[simp] theorem T_mem (w) : Θ.field (F.T w) := Θ.neutral_mem (F.neutral_T w)
@[simp] theorem tr_T (t w) : Θ.tr t (F.T w) = F.T w := Θ.tr_neutral t (F.neutral_T w)
@[gcongr] theorem T_mono (l : w ≤ w') : F.T w ≤ F.T w' := F.raw.T_mono l
@[simp] theorem T_width : F.T F.width = ⊤ := F.raw.T_width
theorem T_of_width_le (l : F.width ≤ w) : F.T w = ⊤ := top_unique (F.T_width ▸ F.T_mono l)
theorem T_of_nonpos (l : w ≤ 0) : F.T w = ⊥ := F.raw.T_of_nonpos l
theorem rk_T (p : 0 ≤ w) (l : w ≤ F.width) : F.width * rk (F.T w) = w := (F.raw.rk_T l).trans (max_eq_left p)

@[simp] theorem on_K (φ) : On F.sites (F.K φ) := F.raw.on_K _
theorem alg_K (φ) : Q.curve.Alg (F.K φ) := F.raw.alg_K _
@[simp] theorem K_mem (φ) : Θ.field (F.K φ) := Q.mem_of_alg (F.alg_K φ)
theorem indep_K (o : On F.sitesᶜ A) (φ) : Indep A (F.K φ) := (On.indep_compl (F.on_K φ) o).symm
theorem indep_T (o : On F.sitesᶜ A) (w) : Indep A (F.T w) := (On.indep_compl (F.on_T w) o).symm
@[simp] theorem K_zero : F.K 0 = ⊤ := F.raw.K_zero

theorem tr_K (p : Profile φ) (t) : Θ.tr t (F.K φ) = F.K (shift t φ) := by
  rw [Q.tr_eq_curve_tr t (F.alg_K φ), K, K, shift_comp_out]; exact F.raw.tr_K p.raw _

theorem continuous_K_shift (p : Profile φ) : Continuous fun t => F.K (shift t φ) := by simpa only [F.tr_K p] using Θ.continuous_tr (F.K_mem φ)

theorem rk_K_T_max (p : Profile φ) (l : w ≤ F.width) : F.width * rk (F.K φ ⊓ F.T w) = max (w - mass φ) 0 := mass_comp_out (φ := φ) ▸ F.raw.rk_K_T p.raw l
theorem rk_K_max (p : Profile φ) : F.width * rk (F.K φ) = max (F.width - mass φ) 0 := by simpa using F.rk_K_T_max p le_rfl
theorem rk_K_T (p : Profile φ) (m : mass φ ≤ w) (l : w ≤ F.width) : F.width * rk (F.K φ ⊓ F.T w) = w - mass φ := by simp [F.rk_K_T_max p l, m]
theorem rk_K (p : Profile φ) (m : mass φ ≤ F.width) : F.width * rk (F.K φ) = F.width - mass φ := by simp [F.rk_K_max p, m]
theorem corank_kernel_eq_mass_div_width (p : Profile φ) (m : mass φ ≤ F.width) : 1 - rk (F.K φ) = mass φ / F.width := by
  rw [eq_div_iff F.width_ne_zero]; linarith [F.rk_K p m]
theorem width_mul_corank_kernel_le (p : Profile φ) : F.width * (1 - rk (F.K φ)) ≤ mass φ := by linarith [F.rk_K_max p, le_max_left (F.width - mass φ) 0]
theorem K_inf_T_eq_bot (p : Profile φ) (m : w ≤ mass φ) (l : w ≤ F.width) : F.K φ ⊓ F.T w = ⊥ := F.raw.K_inf_T_eq_bot p.raw l (by simpa)

section
variable (p : Profile φ) (q : Profile ψ)
include p q

theorem K_sup : F.K (φ ⊔ ψ) = F.K φ ⊓ F.K ψ := F.raw.K_sup p.raw q.raw
theorem K_add (d : φ ⊓ ψ = 0) : F.K (φ + ψ) = F.K φ ⊓ F.K ψ := sup_eq_add d ▸ F.K_sup p q
theorem K_anti (l : φ ≤ ψ) : F.K ψ ≤ F.K φ := F.raw.K_anti p.raw q.raw fun _ => l _
theorem K_add_le_left : F.K (φ + ψ) ≤ F.K φ := F.K_anti p (p.add q) (le_add_of_nonneg_right q.1)
theorem K_add_le_right : F.K (φ + ψ) ≤ F.K ψ := add_comm ψ φ ▸ F.K_add_le_left q p
theorem width_mul_exc_kernel_le : F.width * exc (F.K φ) (F.K ψ) ≤ mass (φ ⊔ ψ) - mass φ := by simpa only [← mass_comp_out] using! F.raw.width_mul_excess_kernel_le p.raw q.raw
theorem dist_K_le : F.width * dist (F.K φ) (F.K ψ) ≤ ∫ σ, |φ σ - ψ σ| := (F.raw.dist_K_le p.raw q.raw).trans_eq dist_comp_out_eq_integral

theorem K_congr (e : φ =ᵐ[volume] ψ) : F.K φ = F.K ψ := dist_le_zero.1 <| nonpos_of_mul_nonpos_right
  ((F.dist_K_le p q).trans_eq (integral_eq_zero_of_ae (e.mono fun _ e => by simp [e]))) F.width_pos

theorem K_anti_ae (l : φ ≤ᵐ[volume] ψ) : F.K ψ ≤ F.K φ :=
  F.K_congr (p.sup q) q (l.mono fun _ => sup_eq_right.2) ▸ F.K_anti p (p.sup q) le_sup_left

theorem K_T_sup (m : mass (φ ⊔ ψ) ≤ w) (l : w ≤ F.width) : F.K φ ⊓ F.T w ⊔ F.K ψ ⊓ F.T w = F.K (φ ⊓ ψ) ⊓ F.T w := by
  have a := (mass_mono p (p.sup q) le_sup_left).trans m
  refine F.eq_of_le (sup_le (inf_le_inf_right _ (F.K_anti (p.inf q) p inf_le_left)) (inf_le_inf_right _ (F.K_anti (p.inf q) q inf_le_right))) ?_
  have := congrArg (F.width * ·) (rk_sup_add_inf (F.K φ ⊓ F.T w) (F.K ψ ⊓ F.T w))
  simp only [← inf_inf_distrib_right, ← F.K_sup p q] at this
  linarith [F.rk_K_T (p.sup q) m l, F.rk_K_T p a l, F.rk_K_T q ((mass_mono q (p.sup q) le_sup_right).trans m) l,
    F.rk_K_T (p.inf q) ((mass_mono (p.inf q) p inf_le_left).trans a) l, mass_sup_add_inf p q]

theorem K_inf (m : mass (φ ⊔ ψ) ≤ F.width) : F.K (φ ⊓ ψ) = F.K φ ⊔ F.K ψ := by simpa using (F.K_T_sup p q m le_rfl).symm

theorem K_T_sup_K (k : φ ≤ ψ) (m : mass ψ ≤ w) (l : w ≤ F.width) : F.K φ ⊓ F.T w ⊔ F.K ψ = F.K φ := by
  have a := (mass_mono p q k).trans m
  refine F.eq_of_le (sup_le inf_le_left (F.K_anti p q k)) ?_
  have := congrArg (F.width * ·) (rk_sup_add_inf (F.K φ ⊓ F.T w) (F.K ψ))
  rw [inf_right_comm, inf_eq_right.2 (F.K_anti p q k)] at this
  linarith [F.rk_K_T q m l, F.rk_K_T p a l, F.rk_K q (m.trans l), F.rk_K p (a.trans l)]
end

theorem T_sup_K (p : Profile φ) (m : mass φ ≤ w) : F.T w ⊔ F.K φ = ⊤ := by
  obtain l | l := le_total w F.width
  · simpa using F.K_T_sup_K .zero p p.1 m l
  · simp [F.T_of_width_le l]

theorem tendsto_K {β : Type*} {l : Filter β} {f : β → Posn → ℝ} (p : Profile φ) (q : ∀ᶠ n in l, Profile (f n))
    (t : Tendsto (fun n => ∫ σ, |f n σ - φ σ|) l (𝓝 0)) : Tendsto (fun n => F.K (f n)) l (𝓝 (F.K φ)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (q.mono fun _ q => (le_div_iff₀' F.width_pos).2 (F.dist_K_le q p)) (by simpa using t.div_const F.width)

theorem corank_sup_kernel_pow (p : Profile φ) (m : mass φ ≤ F.width) (o : On F.sitesᶜ A) :
    F.width * (Nat.card ι - rk (A ⊔ (F.K φ).pow ι)) = mass φ * (Nat.card ι - rk A) := by
  rw [rk_sup_pow (F.indep_K o φ)]; linear_combination (rk A - Nat.card ι) * F.rk_K p m

theorem corank_sup_kernel_pow_le (p : Profile φ) (o : On F.sitesᶜ A) : F.width * (Nat.card ι - rk (A ⊔ (F.K φ).pow ι)) ≤ mass φ * (Nat.card ι - rk A) := by
  rw [rk_sup_pow (F.indep_K o φ)]; linarith [mul_le_mul_of_nonneg_right (F.width_mul_corank_kernel_le p) (sub_nonneg.2 (rk_le_card A))]

variable {s : Finset α} {φ : α → Posn → ℝ} {A Y : α → L.Sub ι} {a : α}

theorem marked_le (m : a ∈ s) : F.marked s φ A w ≤ A a ⊔ (F.K (φ a)).pow ι := inf_le_right.trans (Finset.inf_le (f := fun a => A a ⊔ _) m)

theorem marked_mem {P : Galois.SubField L} (l : Θ.field ≤ P) (m : ∀ a ∈ s, P (A a)) : P (F.marked s φ A w) := by
  have := l (F.T_mem w); have := fun a => l (F.K_mem (φ a))
  unfold marked; in_class; exact m _ ‹_›

theorem on_marked (l : F.sites ⊆ S) (m : ∀ a ∈ s, On S (A a)) : On S (F.marked s φ A w) := by
  have := On.mono (F.on_T w) l; have := fun a => On.mono (F.on_K (φ a)) l
  unfold marked; in_class; exact m _ ‹_›

variable (p : ∀ a ∈ s, Profile (φ a))
include p

theorem le_rk_marked (o : ∀ a ∈ s, On F.sitesᶜ (A a)) (n : 0 ≤ w) (l : w ≤ F.width) :
    Nat.card ι * w - ∑ a ∈ s, mass (φ a) * (Nat.card ι - rk (A a)) ≤ F.width * rk (F.marked s φ A w) := by
  induction s using Finset.cons_induction with
  | empty => simp [marked, mul_left_comm, F.rk_T n l]
  | cons a s _ ih =>
    simp only [Finset.forall_mem_cons] at p o
    rw [marked, Finset.inf_cons, inf_left_comm, ← marked, Finset.sum_cons]
    have := (rk_sup_add_inf (A a ⊔ (F.K (φ a)).pow ι) (F.marked s φ A w)).ge.trans (add_le_add_left (rk_le_card _) _)
    linarith [ih p.2 o.2, F.corank_sup_kernel_pow_le p.1 o.1, mul_le_mul_of_nonneg_left this F.width_pos.le]

theorem K_sum_le (m : a ∈ s) : F.K (∑ a ∈ s, φ a) ≤ F.K (φ a) := F.K_anti (p a m) (.sum p) (Finset.single_le_sum (f := φ) (fun a m => (p a m).1) m)

theorem K_T_le_marked : (F.K (∑ a ∈ s, φ a) ⊓ F.T w).pow ι ≤ F.marked s φ A w :=
  le_inf (pow_mono inf_le_right) (Finset.le_inf fun _ m => le_sup_of_le_right (pow_mono (inf_le_left.trans (F.K_sum_le p m))))

theorem marked_sup_K (q : Profile ψ) (e : ∀ a ∈ s, φ a ⊓ ψ = 0) (m : ∑ a ∈ s, mass (φ a) + mass ψ ≤ w) (l : w ≤ F.width) :
    F.marked s φ A w ⊔ (F.K ψ).pow ι = ⊤ := by
  have r := Profile.sum p; have z := sum_inf_eq_zero q.1 e
  rw [← mass_sum p] at m
  have := F.K_T_sup r q (by rwa [sup_eq_add z, mass_add r q]) l
  rw [z, K_zero, top_inf_eq] at this
  refine top_unique (le_trans ?_ (sup_le_sup_right (F.K_T_le_marked p) _))
  rw [← pow_sup, ← pow_top, ← F.T_sup_K q (w := w) (by linarith [r.mass_nonneg])]
  exact pow_mono (sup_le (this.ge.trans (sup_le_sup_left inf_le_left _)) le_sup_right)

variable (d : (s : Set α).Pairwise fun a b => φ a ⊓ φ b = 0)
include d

theorem K_sum : F.K (∑ a ∈ s, φ a) = s.inf fun a => F.K (φ a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n ih =>
    simp only [Finset.forall_mem_cons] at p
    rw [Finset.sum_cons, Finset.inf_cons, ← ih p.2 (d.mono (by simp)), F.K_add p.1 (.sum p.2)]
    exact (inf_comm ..).trans (sum_inf_eq_zero p.1.1 fun b m => d (by simp [m]) (by simp) (by grind))

theorem rk_marked_any (m : ∑ a ∈ s, mass (φ a) ≤ w) (l : w ≤ F.width) :
    F.width * rk (F.marked s φ A w) = Nat.card ι * w - ∑ a ∈ s, F.width * (Nat.card ι - rk (A a ⊔ (F.K (φ a)).pow ι)) := by
  induction s using Finset.cons_induction with
  | empty => simp [marked, mul_left_comm, F.rk_T m l]
  | cons a s n ih =>
    simp only [Finset.forall_mem_cons, Finset.sum_cons] at p m
    rw [marked, Finset.inf_cons, inf_left_comm, ← marked, Finset.sum_cons, inf_comm]
    have := congrArg (F.width * ·) (rk_sup_add_inf (F.marked s φ A w) (A a ⊔ (F.K (φ a)).pow ι))
    rw [sup_left_comm, F.marked_sup_K p.2 p.1 (fun b m => d (by simp [m]) (by simp) (by grind)) (by linarith) l, sup_top_eq, rk_top] at this
    linarith [ih p.2 (d.mono (by simp)) (by linarith [p.1.mass_nonneg])]

theorem rk_marked (o : ∀ a ∈ s, On F.sitesᶜ (A a)) (m : ∑ a ∈ s, mass (φ a) ≤ w) (l : w ≤ F.width) :
    F.width * rk (F.marked s φ A w) = Nat.card ι * w - ∑ a ∈ s, mass (φ a) * (Nat.card ι - rk (A a)) := by
  rw [F.rk_marked_any p d m l, Finset.sum_congr rfl fun a k =>
    F.corank_sup_kernel_pow (p a k) (((Finset.single_le_sum (fun a m => (p a m).mass_nonneg) k).trans m).trans l) (o a k)]

theorem marked_sup_K_of_mem (m : ∑ a ∈ s, mass (φ a) ≤ w) (l : w ≤ F.width) (k : a ∈ s) :
    F.marked s φ A w ⊔ (F.K (φ a)).pow ι = A a ⊔ (F.K (φ a)).pow ι := by
  classical
  have := F.marked_sup_K (s := s.erase a) (A := A) (fun b m => p b (by grind)) (p a k) (fun b m => d (by grind) k (by grind))
    ((Finset.sum_erase_add _ _ k).trans_le m) l
  rw [← Finset.insert_erase k, marked, Finset.inf_insert, inf_left_comm, ← marked, inf_sup_assoc_of_le _ le_sup_right, this, inf_top_eq]

end Factor

variable (Q)

theorem exists_factor_eq (c : S.Countable) {n : ℕ} (p : 0 < n) : ∃ F : Q.Factor, F.width = n ∧ Disjoint S F.sites :=
  (Q.curve.square.exists_factor_eq c p).elim fun F h => ⟨⟨F⟩, h⟩

theorem exists_factor (c : S.Countable) (w : ℝ) : ∃ F : Q.Factor, w ≤ F.width ∧ Disjoint S F.sites :=
  (Q.curve.square.exists_factor c w).elim fun F h => ⟨⟨F⟩, h⟩

theorem exists_factor_off (X : L.Sub ι) (w : ℝ) : ∃ F : Q.Factor, w ≤ F.width ∧ On F.sitesᶜ X :=
  (exists_on X).elim fun _ ⟨c, o⟩ => (Q.exists_factor c w).imp fun _ h => ⟨h.1, On.compl o h.2.symm⟩

instance : Nonempty Q.Factor := (Q.exists_factor countable_empty 0).nonempty

end RankTwoForms.Square
