import Gln.GaussianModel.QuaternionForms.TheoremOfTheSquare.CommutingEquations.Length

namespace QuaternionForms.Square
open Finset
open scoped Pointwise

variable {R G : Type} [CommMonoid R] [Stage R] {A : Finset G} {L Y : Sub R} {X U : G → R} {q w w' : R} {d : G → G → ℕ}
  {a b c g i m n B M S β : ℕ} {u : Stage.N R}

structure Sheets (B : ℕ) (d : G → G → ℕ) (X : G → R) (w : R) : Prop where
  near (σ ρ : G) : Bin B (X σ) (X ρ) (w ^ d σ ρ)
  far {σ ρ : G} : σ ≠ ρ → Bin B (w ^ (d σ ρ + 2)) (X σ) (X ρ)

structure Break (d : G → G → ℕ) (A : Finset G) (n S : ℕ) : Prop where
  card : #A ≤ n
  le {σ ρ} : σ ∈ A → ρ ∈ A → d σ ρ ≤ d ρ ρ
  sum {ρ} : ρ ∈ A → ∑ σ ∈ A, (d σ ρ + 2) ≤ S

def Interp (L : Sub R) (q : R) (X : G → R) (A : Finset G) : Prop := ∀ x : G → Stage.N R, ∃ u, ∀ σ ∈ A, u - q • x σ ∈ L ⊔ ⟪X σ⟫

theorem interp_of_le [DecidableEq G] (p : ∀ σ ∈ A, ⟪q⟫ ≤ L ⊔ ⟪X σ⟫ ⊔ ⟪∏ ρ ∈ A.erase σ, X ρ⟫) : Interp L q X A := fun x => by
  choose! y e using fun σ m => mem_sup_im.1 (p σ m (smul_mem_im (u := x σ)))
  refine ⟨∑ σ ∈ A, (∏ ρ ∈ A.erase σ, X ρ) • y σ, fun σ m => ?_⟩
  rw [← sum_erase_add _ _ m, add_sub_assoc]
  exact add_mem (sum_mem fun ρ n => Submodule.mem_sup_right (im_le_of_dvd (dvd_prod_of_mem _ (by grind)) smul_mem_im)) (sub_mem_comm_iff.1 (e σ m))

theorem Interp.mono (p : Interp L q X A) (l : ⟪w⟫ ≤ L ⊔ ⟪q⟫) : Interp L w X A := fun x => by
  choose y e using fun σ => mem_sup_im.1 (l (smul_mem_im (u := x σ)))
  exact (p y).imp fun u h σ m => by simpa using sub_mem (h σ m) (Submodule.mem_sup_left (e σ))

namespace Sheets

theorem interp (p : Sheets B d X w) (k : Break d A n S) (r : ∀ σ j, Lat (L ⊔ ⟪X σ ^ j⟫) w) (l : 2 * a < B) :
    Interp L (w ^ ((a + n + 1) * S)) (X · ^ a) A := by
  classical
  refine interp_of_le fun σ m => (le_weightedPow_right ?_).trans
    (le_gauss (i := d σ σ + 2) (s := fun ρ => (a + 1) * (d ρ σ + 2)) (r σ) fun ρ o j _ => ?_)
  · have h := k.sum m
    rw [← sum_erase_add _ _ m] at h
    rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul]; grw [← h, card_erase_le, k.card]; ring_nf; omega
  have := p.far (ne_of_mem_erase o) a j (a + j + 1) (by omega) (by omega)
  rw [← pow_mul] at this
  exact (im_pow_le (by nlinarith only [k.le (mem_of_mem_erase o) m])).trans (this.trans (by sups))

theorem sep (p : Sheets B d X w) (r : ∀ σ j, Lat (L ⊔ ⟪X σ ^ j⟫) w) (l : 2 * a < B) (h : ∀ σ ∈ A, u ∈ L ⊔ ⟪X σ ^ a⟫) :
    u ∈ L ⊔ ⟪(∏ σ ∈ A, X σ) ^ a⟫ := by
  rw [← prod_pow]
  induction A using Finset.cons_induction with
  | empty => simp
  | cons σ A o q =>
    rw [forall_mem_cons] at h; rw [prod_cons, mul_comm]
    refine Reg.inf_le (.prod fun ρ m => (r σ a).pow (d ρ σ + 2) (t := a + a + 1) ?_) ⟨q h.2, h.1⟩
    exact (p.far (σ := ρ) (ρ := σ) (by grind) a a _ (by omega) (by omega)).trans (by sups)

theorem small (p : Sheets B d X w) {σ ρ : G} (hσ : σ ∈ A) (hρ : ρ ∈ A) (r : ∀ (A : Finset G) j, Reg (L ⊔ ⟪(∏ σ ∈ A, X σ) ^ j⟫) w)
    (hS : S ≤ ∑ τ ∈ A, min i (d τ σ)) (hd : i + g ≤ d σ ρ) (hg : 0 < g) (hM : 0 < M) (hB : M * β + m + 1 ≤ B)
    (hm : m + (β + 1) * (i + g) + 2 * S ≤ c + M * β * g) (zero : Y ≤ L ⊔ ⟪X σ ^ (M * β)⟫)
    (l : ∀ j < M, Y ≤ L ⊔ ⟪(∏ σ ∈ A, X σ) ^ ((j + 1) * β)⟫ ⊔ ⟪w ^ (c - j * β * S)⟫) : Y ≤ L ⊔ ⟪X ρ ^ β⟫ ⊔ ⟪w ^ m⟫ := by
  have r' (j) : Reg (L ⊔ ⟪X σ ^ j⟫) w := by simpa using r {σ} j
  have dvd {τ} (o : τ ∈ A) : ⟪(∏ σ ∈ A, X σ) ^ (M * β)⟫ ≤ ⟪X τ ^ (M * β)⟫ := im_le_of_dvd (pow_dvd_pow_of_dvd (dvd_prod_of_mem _ o) _)
  have hβ := Nat.le_mul_of_pos_left β hM
  have h := split_chain (J := fun j => L ⊔ ⟪(∏ σ ∈ A, X σ) ^ (j * β)⟫) (T := L ⊔ pw (X σ) w i (c - 2 * S))
    (fun _ _ _ => sup_le_sup_left (im_pow_le (by gcongr)) _) (fun _ _ _ => by gcongr) (fun _ => r _ _) (by simp) l fun j o => by
      have := Nat.mul_le_mul_right β o.le
      rw [smul_sup]; sups
      refine smul_le_sup_weightedPow (le_sup_of_le_right (le_weightedPow_right le_rfl)) (gauss_le (fun τ _ => p.near τ σ) r' (by omega) i) ?_
      grw [← hS, Nat.sub_mul]; omega
  have dσ := dvd hσ; have dρ := (dvd hρ).trans (im_pow_le hβ)
  generalize ⟪(∏ σ ∈ A, X σ) ^ (M * β)⟫ = P at h dσ dρ
  have : Y ≤ P ⊔ (L ⊔ pw (X σ) w i (c - 2 * S)) ⊓ (L ⊔ ⟪X σ ^ (M * β)⟫) := by rw [← sup_inf_assoc_of_le _ (by sups)]; order
  have near {j} (o : j ≤ m + 1) : ⟪X σ ^ (M * β + j)⟫ ≤ ⟪X ρ ^ β⟫ ⊔ ⟪w ^ ((M * β + j - (β + 1)) * (i + g))⟫ := by
    grw [(p.near σ ρ).sub β (by omega), ← pow_mul]; exact sup_le_sup_left (im_pow_le (by rw [mul_comm, Nat.sub_sub]; gcongr)) _
  refine this.trans (sup_le (by sups) ((split_chain (J := fun j => L ⊔ ⟪X σ ^ (M * β + j)⟫) (s := fun j => c - 2 * S - (M * β + j) * i)
    (n := m + 1) (fun _ _ _ => by dsimp only; sups) (fun _ _ _ => by dsimp only; gcongr) (fun _ => r' _) inf_le_right
    (fun j _ => inf_le_left.trans (by grw [pw_le_pow_sup_pow (M * β + j)]; sups)) fun j o => ?_).trans (sup_le ?_ le_rfl)))
  · have : m ≤ c - 2 * S - (M * β + j) * i + (M * β + j - (β + 1)) * (i + g) := by
      rw [Nat.sub_mul, mul_add (M * β + j), add_mul _ j g]; omega
    grw [near o.le, smul_sup, smul_sup, smul_im (s := w ^ _), ← pow_add]; sups
  · have : m * 1 ≤ (M * β + (m + 1) - (β + 1)) * (i + g) := Nat.mul_le_mul (by omega) (by omega)
    grw [near le_rfl]; sups

end Sheets

structure Two (B c : ℕ) (d : G → G → ℕ) (L : Sub R) (X U : G → R) (w w' : R) : Prop where
  x : Sheets B d X w
  u : Sheets B d U w'
  lat (A A' : Finset G) (a b : ℕ) : Lat (L ⊔ ⟪(∏ σ ∈ A, X σ) ^ a⟫ ⊔ ⟪(∏ σ ∈ A', U σ) ^ b⟫) w
  le {m : ℕ} : m ≤ B → ⟪w ^ (m + c)⟫ ≤ L ⊔ ⟪w' ^ m⟫

namespace Two
variable (p : Two B c d L X U w w')
include p

theorem lat_sup_prod_pow_sup_pow (A : Finset G) (b σ a) : Lat (L ⊔ ⟪(∏ σ ∈ A, U σ) ^ b⟫ ⊔ ⟪X σ ^ a⟫) w := by simpa [sup_right_comm] using p.lat {σ} A a b

theorem lat_sup_pow_sup_pow (l : 1 ≤ B) (σ a α b) : Lat (L ⊔ ⟪X σ ^ a⟫ ⊔ ⟪U α ^ b⟫) w' :=
  .of_le (by simpa using p.lat {σ} {α} a b) ((p.le l).trans (by sups))

theorem interp (k : Break d A n S) (ha : 2 * a < B) (hb : 2 * b < B) (hS : (b + n + 1) * S ≤ B) (hm : (a + b + 2 * n + 2) * S + c ≤ m)
    (x : G → G → Stage.N R) : ∃ u, ∀ σ ∈ A, ∀ α ∈ A, u - w ^ m • x σ α ∈ L ⊔ ⟪X σ ^ a⟫ ⊔ ⟪U α ^ b⟫ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
  choose y e using fun σ => (p.u.interp k (p.lat_sup_pow_sup_pow (by omega) σ a) hb).mono ((p.le hS).trans (by sups)) (w ^ m • x σ)
  refine (p.x.interp k (p.lat_sup_prod_pow_sup_pow A b) ha y).imp fun u h σ hσ α hα => ?_
  have := im_le_of_dvd (pow_dvd_pow_of_dvd (dvd_prod_of_mem U hα) b)
  convert add_mem (SetLike.le_def.1 (by sups) (h σ hσ)) (Stage.smul_mem (w ^ ((a + n + 1) * S)) (e σ α hα)) using 1
  simp only [smul_sub, Pi.smul_apply, smul_smul, ← pow_add, sub_add_sub_cancel]; ring_nf

theorem bound (k : Break d A n S) (ha : 2 * a < B) (hb : 2 * b < B) (hS : (b + n + 1) * S ≤ B)
    (h : ∀ σ ∈ A, ∀ α ∈ A, Y ≤ L ⊔ ⟪X σ ^ a⟫ ⊔ ⟪U α ^ b⟫ ⊔ ⟪w ^ m⟫) :
    Y ≤ L ⊔ ⟪(∏ σ ∈ A, X σ) ^ a⟫ ⊔ ⟪(∏ σ ∈ A, U σ) ^ b⟫ ⊔ ⟪w ^ (m - ((a + b + 2 * n + 2) * S + c))⟫ := fun u hu => by
  obtain l | l := le_total m ((a + b + 2 * n + 2) * S + c)
  · simp [l]
  choose! x e using fun σ hσ α hα => mem_sup_im.1 (h σ hσ α hα hu)
  obtain ⟨y, f⟩ := p.interp k ha hb hS le_rfl x
  refine mem_sup_im.2 ⟨y, sup_right_comm L .. ▸ p.x.sep (p.lat_sup_prod_pow_sup_pow A b) ha fun σ hσ => sup_right_comm L .. ▸
    p.u.sep (p.lat_sup_pow_sup_pow (by omega) σ a) hb fun α hα => ?_⟩
  simpa [smul_sub, smul_smul, ← pow_add, l] using sub_mem (e σ hσ α hα) (Stage.smul_mem (w ^ (m - ((a + b + 2 * n + 2) * S + c))) (f σ hσ α hα))

end Two
end QuaternionForms.Square
