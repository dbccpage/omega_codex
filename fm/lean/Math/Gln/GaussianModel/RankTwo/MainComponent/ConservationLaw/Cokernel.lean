import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.Column
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.RankAsLengthLimit

noncomputable section
namespace RankTwoForms.Component.JetRanks
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Polynomial Points.Grid
open Integers.Orbits (Ordinary)
open GaussianFoundations.Motives (Qbar)
open Module (End)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {B : Primes τ} {𝒜 : Ordinary Q R K} {M n : ℕ}
  {E : Plane B 𝒜 M} {ι κ μ ρ γ : Type} [Finite ι] [Finite κ] [Finite μ] {ε : ℝ} {i i' w w' m θ t : ℝ} {k q : ℕ}

namespace Mesh
variable (G : Mesh E ρ γ n ε) (s : Finset ρ) (Y : K.Mod Unit) (Z : ρ → K.Mod κ)

def defect : ℝ := (n : ℝ)⁻¹ * ∑ r ∈ s, len (Y.pow κ) (Z r) - len (G.ring κ Y) (G.van s Z)

variable [Avoids E.all Y] [Bounded Y] [∀ r, Full (Z r)]

theorem defect_twist (t) : (G.defect s (twist t Y) fun r => twist t (Z r)) = G.defect s Y Z := by
  simp (disch := within) only [defect, ring, Plane.mod, ← Lax.map_pow, act_twist, ← twist_van, len_twist]

theorem defect_le_add {Y'} [Avoids E.all Y'] (l : Y' ≤ Y) : G.defect s Y Z ≤ (G.defect s Y fun r => Y'.pow κ ⊔ Z r) + G.defect s Y' Z := by
  have := len_add_le (X := G.ring κ Y') (Y := G.ring κ Y) (act_mono _ (Lin.Sub.pow_mono l)) ((E.mod_le Y').trans (G.pow_le_van Y' fun r => le_sup_left (b := Z r)))
    (G.van_mono (subset_refl s) fun _ => le_sup_right)
  simp only [defect, fun r => len_eq_of_le_left (Lin.Sub.pow_mono (κ := κ) l) (Z r), sum_add_distrib]; linarith

variable [∀ r, Avoids E.sites (Z r)]

theorem defect_anti {Z' : ρ → K.Mod κ} [∀ r, Avoids E.sites (Z' r)] (l : ∀ r, Z r ≤ Z' r) : G.defect s Y Z' ≤ G.defect s Y Z := by
  have := G.len_le_sum Y Z Z' (s := s) (X := G.ring κ Y ⊓ _) (inf_le_of_left_le (E.mod_le Y)) inf_le_right
  simp only [defect, fun r => len_eq_of_le_right (Y.pow κ) (l r), sum_add_distrib, len_eq_of_le_right (G.ring κ Y) (G.van_mono (subset_refl s) l)]; linarith

variable [g : G.Good] [PolyClosed R] [Q.Linear]

theorem step_le {S T : Finset ρ} {X} [Bounded X] (d : Disjoint S T) (hS : S ⊆ s) (hT : T ⊆ s) (z : 0 ≤ w) (fit : #S * (n : ℝ)⁻¹ + w ≤ 1) (l : i ≤ i')
    (h : E.mod (E.box κ i (#S * (n : ℝ)⁻¹ + w)) Y ≤ X) : len (X ⊓ tail 𝒜 κ i' Y) (G.van s Z) + len (E.mod (E.box κ i w) Y) (G.van T fun r => tail 𝒜 κ i' Y ⊔ Z r) +
      (n : ℝ)⁻¹ * ∑ r ∈ S, (len (tail 𝒜 κ i Y) (Z r) - len (tail 𝒜 κ i' Y) (Z r)) ≤ len (X ⊓ tail 𝒜 κ i Y) (G.van s Z) := by
  have le : tail 𝒜 κ i' Y ≤ tail 𝒜 κ i Y := by unfold tail; gcongr
  have a := G.len_le_inf Y (fun r => tail 𝒜 κ i' Y ⊔ Z r) (i := i) d z le_rfl fit
  have b := G.sum_le_len Y (fun r => tail 𝒜 κ i' Y ⊔ Z r) (i := i) (le_add_of_nonneg_right z) fit
  have c := len_add_le (inf_le_inf_left X le) (inf_le_of_right_le (G.tail_le_van Y fun r => le_sup_left (b := Z r))) (G.van_mono (subset_refl s) fun _ => le_sup_right)
  have e := len_mono (le_inf h (E.box_le Y)) (le_inf (G.van_mono hS fun r => le_refl (tail 𝒜 κ i' Y ⊔ Z r)) (G.van_mono hT fun _ => le_rfl)) within_of_full
  rw [len_inf_eq _ _ _ within_of_full] at e
  simp only [fun r => len_eq_of_le_left le (Z r), add_sub_cancel_right]; linarith

theorem stairs_le (e : Fin k ↪ ρ) {T : Finset ρ} {J : ℕ} (hT : ∀ r ∈ T, ∃ a, e a = r ∧ J ≤ a / q) (pos : 0 < q) (hm : 0 < m) (hq : q * (n : ℝ)⁻¹ * M = 2 * (m * E.unit))
    (z : 0 ≤ w) (fit : k * (n : ℝ)⁻¹ + w ≤ 1) (p : 0 ≤ θ) (hi : 0 ≤ i) (l : w * M + θ < 2 * (i * E.unit)) (kill : ∀ r, (twist θ Y).pow κ ≤ Z r) :
    G.defect (univ.map e) Y Z + ∑ j ∈ range J, len (E.mod (E.box κ (i + j * m) w) Y) (G.van T fun r => tail 𝒜 κ (i + j * m + m) Y ⊔ Z r) ≤
      (n : ℝ)⁻¹ * ∑ a, len (Y.pow κ) (tail 𝒜 κ (i + (a.1 / q + 1 : ℕ) * m) Y ⊔ Z (e a)) := by
  let X := G.ring κ Y ⊔ (twist θ Y).pow κ
  let u (a) (j : ℕ) := len (tail 𝒜 κ (i + j * m) Y) (Z (e a))
  have key (j : ℕ) : len (X ⊓ tail 𝒜 κ (i + j * m) Y) (G.van (univ.map e) Z) +
      ∑ j ∈ range (min J j), len (E.mod (E.box κ (i + j * m) w) Y) (G.van T fun r => tail 𝒜 κ (i + j * m + m) Y ⊔ Z r) +
        (n : ℝ)⁻¹ * ∑ a, (u a (min (a.1 / q + 1) j) - u a j) ≤ len (G.ring κ Y) (G.van (univ.map e) Z) := by
    induction j with
    | zero => simpa using (len_mono_left (Y := X) inf_le_left _).trans (len_sup_of_le (G.pow_le_van (s := univ.map e) _ kill)).le
    | succ j ih =>
      have c : #{a : Fin k | a / q < j} ≤ j * q := by simp [Nat.div_lt_iff_lt_mul pos, Fin.card_filter_val_lt]
      have := G.step_le (univ.map e) Y Z (S := .map e {a | a / q < j}) (T := if j < J then T else ∅) (X := X) (i := i + j * m)
        (by rw [disjoint_left]; have := e.injective; grind) (by grind) (by grind) z (by grw [card_map, card_le_univ]; simpa) (le_add_of_nonneg_right hm.le)
        (G.box_le_ring Y (by positivity) p (by positivity) (by grw [card_map, c]; push_cast; linear_combination l + j * hq))
      have b : ∑ a, (u a (min (a.1 / q + 1) (j + 1)) - u a (j + 1)) = ∑ a, (u a (min (a.1 / q + 1) j) - u a j) + ∑ a with a.1 / q < j, (u a j - u a (j + 1)) := by
        rw [sum_filter, ← sum_add_distrib]; congr 1 with a; split_ifs with h
        · rw [min_eq_left (by omega), min_eq_left h]; ring
        · rw [min_eq_right (by omega), min_eq_right (by omega)]; simp
      rw [b]; rw [sum_map] at this; simp only [u, Nat.cast_succ, add_one_mul, ← add_assoc] at ih ⊢; split_ifs at this with h
      · rw [min_eq_right h, sum_range_succ]; rw [min_eq_right h.le] at ih; linarith
      · rw [min_eq_left (by omega)] at ih ⊢; rw [van.eq_1 _ ∅, inf_empty, len_top] at this; linarith
  obtain ⟨j, a, b, c⟩ := ((eventually_ge_atTop J).and ((eventually_all.2 fun a : Fin k => eventually_ge_atTop (a.1 / q + 1)).and
    ((tendsto_natCast_atTop_atTop.atTop_mul_const hm).eventually_ge_atTop (Nat.card κ : ℝ)))).exists
  have := key j
  simp only [u, min_eq_left a, min_eq_left (b _), show tail 𝒜 κ (i + j * m) Y = ⊥ by rw [tail, 𝒜.deep_eq_bot (by linarith)]; simp, inf_bot_eq, len_bot, sub_zero] at this
  rw [defect, sum_map, sum_congr rfl fun a _ => len_eq_of_le_left (X := Y.pow κ) (Y := tail 𝒜 κ (i + (a.1 / q + 1 : ℕ) * m) Y) inf_le_left (Z (e a)), sum_add_distrib]; linarith

variable [Fintype γ] [Full Y]

variable (κ) in
abbrev coker (Y' : K.Mod Unit) : ℝ := G.defect s Y fun r => Y'.pow κ ⊔ sub ((G.disc r).rel κ)

theorem coker_le_add (Y' Y'') [Avoids E.all Y'] [Full Y''] (l : Y' ≤ Y) (l' : Y'' ≤ Y') : G.coker κ s Y Y'' ≤ G.coker κ s Y Y' + G.coker κ s Y' Y'' := by
  simpa only [← sup_assoc, sup_of_le_left (Lin.Sub.pow_mono (κ := κ) l')] using G.defect_le_add s Y (fun r => Y''.pow κ ⊔ sub ((G.disc r).rel κ)) l

theorem coker_twist (t Y') [Full Y'] : G.coker κ s (twist t Y) (twist t Y') = G.coker κ s Y Y' := by
  simpa using G.defect_twist s Y (fun r => Y'.pow κ ⊔ sub ((G.disc r).rel κ)) t

theorem coker_ball_le (e : Fin k ↪ ρ) {T : Finset ρ} {J : ℕ} [Nonempty μ] (hT : ∀ r ∈ T, ∃ a, e a = r ∧ J ≤ a / q) (pos : 0 < q)
    (hq : q * (n : ℝ)⁻¹ * M = 2 * (Nat.card μ * E.unit)) (z : 0 ≤ w) (fit : k * (n : ℝ)⁻¹ + w ≤ 1) (p : 0 < t) (hi : 0 ≤ i) (l : w * M < 2 * (i * E.unit))
    (big : Fintype.card γ * ε < Nat.card κ) (late : i + J * Nat.card μ ≤ i') (early : i' ≤ Nat.card κ) : G.coker κ (univ.map e) (ball 0) (ball t) ≤
      t * ((n : ℝ)⁻¹ * ∑ a, (G.disc (e a)).count κ (ball 0) (i + (a.1 / q + 1 : ℕ) * Nat.card μ) - J * G.rank μ (G.window κ μ i') w T) := by
  have many {θ} (z : 0 ≤ θ) (N : ℕ) : G.coker κ (univ.map e) (ball 0) (ball ((N + 1) * θ)) ≤ (N + 1) * G.coker κ (univ.map e) (ball 0) (ball θ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have := G.coker_le_add (κ := κ) (univ.map e) (ball 0) (twist θ (ball 0)) (twist θ (ball ((N + 1) * θ))) (twist_le _ z) (by gcongr; positivity)
      rw [coker_twist, twist_ball, twist_ball, add_zero] at this; rw [Nat.cast_succ, add_one_mul _ θ, add_comm]; linarith
  have le (j) (m : j ∈ range J) : i + j * Nat.card μ + Nat.card μ ≤ i' := le_trans (by rw [add_assoc, ← add_one_mul]; gcongr; exact mod_cast mem_range.1 m) late
  have lim := (((tendsto_finsetSum univ fun a _ => tendsto_gens ((ball 0).pow κ) (tail 𝒜 κ (i + (a.1 / q + 1 : ℕ) * Nat.card μ) (ball 0) ⊔ sub ((G.disc (e a)).rel κ))).const_mul
    (n : ℝ)⁻¹).sub (tendsto_finsetSum (range J) fun j m => G.tendsto_rank (μ := μ) (w := w) T big (by positivity) ((le j m).trans early))).const_mul t
  have small : Tendsto (fun N : ℕ => t / (N + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop), .of_forall fun _ => by rw [Set.mem_Ioi]; positivity⟩
  refine (ge_of_tendsto (lim.comp small) ((small.eventually (Ioo_mem_nhdsGT (sub_pos.2 l))).mono fun N m => ?_)).trans ?_; swap
  · unfold Disc.count; gcongr
    simpa using card_nsmul_le_sum (range J) _ _ fun j m => G.rank_anti (μ := μ) (w := w) T big (by positivity) ((le_add_of_nonneg_right (by simp)).trans (le j m))
  have eq : t = (N + 1) * (t / (N + 1)) := by field_simp
  rw [Function.comp_apply]; generalize t / (N + 1) = θ at m eq; have := m.1
  have key := G.stairs_le (ball 0) (fun r => (ball θ).pow κ ⊔ sub ((G.disc r).rel κ)) e hT pos (mod_cast Nat.card_pos) hq z fit m.1.le hi (by linarith [m.2]) (by simp)
  rw [eq]; refine (many m.1.le N).trans ?_; rw [mul_assoc]; gcongr
  simp only [← sum_div, ← mul_div_assoc, ← sub_div, mul_div_cancel_left₀ _ this.ne']
  simpa only [coker, ball_pow, twist_ball, add_zero, sup_assoc, sup_comm (ball θ), le_sub_iff_add_le] using key

theorem sub_le_coker (z : 0 ≤ t) : G.defect s Y (G.level κ Y univ (t + θ)) - G.defect s Y (G.level κ Y univ θ) ≤ G.coker κ s Y (twist t Y) := by
  have := G.defect_le_add s Y (G.level κ Y univ (t + θ)) (twist_le Y z)
  rw [← G.defect_twist s Y (G.level κ Y univ θ) t]; simp only [level, Disc.twist_level] at this ⊢
  exact (sub_le_iff_le_add.2 this).trans (G.defect_anti s Y _ fun r => sup_le_sup_left (Disc.rel_le_level ..) _)

variable (κ) in
def columnLen (θ : ℝ) (c : γ) : ℝ := len (G.ring κ Y) (G.van s (G.level κ Y {c} θ))

theorem le_defect_sub {σ δ : ℝ} {C : Finset γ} {s'} (sub : s ⊆ s') (h : ∀ r c, rk (G.A r c) ≤ 1 - σ) (p : 0 ≤ δ) (l : #C * ε ≤ t) (l' : t ≤ Nat.card κ) :
    (n : ℝ)⁻¹ * (#s * (#C * ε * δ * σ)) - ∑ c ∈ C, (G.columnLen κ s' Y (δ + t * E.unit) c - G.columnLen κ s' Y (t * E.unit) c) ≤
      G.defect s Y (G.level κ Y univ (δ + t * E.unit)) - G.defect s Y (G.level κ Y univ (t * E.unit)) := by
  have le (C r) : G.level κ Y univ (δ + t * E.unit) r ≤ G.level κ Y C (t * E.unit) r := Disc.level_mono _ _ (subset_univ _) (by simpa)
  have a := G.defect_anti s Y (G.level κ Y univ (δ + t * E.unit)) fun r => le_inf (le univ r) (Disc.level_mono _ _ (subset_univ C) le_rfl)
  have b := card_nsmul_le_sum s _ _ fun r _ => (G.disc r).le_len_level' Y (h r) p l l'
  have (s) (c) : G.columnLen κ s Y (δ + t * E.unit) c - G.columnLen κ s Y (t * E.unit) c =
      len (G.ring κ Y) (twist δ (G.ring κ Y) ⊔ G.van s (G.level κ Y {c} (δ + t * E.unit))) := by
    rw [columnLen, columnLen, ← len_twist δ _ (G.van s (G.level κ Y {c} (t * E.unit))) within_of_full, len_eq_of_le_left (twist_le _ p) _ within_of_full]; simp [twist_van]
  have c : len (G.ring κ Y ⊓ G.van s (G.level κ Y univ (t * E.unit))) (G.van s (G.level κ Y C (δ + t * E.unit))) ≤
      ∑ c ∈ C, (G.columnLen κ s' Y (δ + t * E.unit) c - G.columnLen κ s' Y (t * E.unit) c) := by
    rw [G.van_level Y s C]; refine (len_finsetInf_le _ _ _ fun _ _ => within_of_full).trans (sum_le_sum fun c _ => ?_)
    rw [this]; refine le_trans ?_ (len_mono_right _ (sup_le_sup_left (G.van_mono sub fun _ => le_rfl) _) within_of_full)
    rw [← this, columnLen, len_eq_of_le_right (G.ring κ Y) (G.van_mono (subset_refl s) fun r => (G.disc r).level_mono Y (subset_refl {c}) (le_add_of_nonneg_left p)) within_of_full,
      columnLen, add_sub_cancel_left]
    exact len_mono_left (inf_le_inf_left _ (G.van_mono subset_rfl fun r => Disc.level_mono _ _ (subset_univ _) le_rfl)) _
  have d (Z Z' : ρ → K.Mod κ) : (G.van s fun r => Z r ⊓ Z' r) = G.van s Z ⊓ G.van s Z' := by ext; simp [van, mem_preact, forall_and]
  simp (disch := within) only [defect, d, len_inf_eq, sum_add_distrib] at a ⊢
  rw [nsmul_eq_mul] at b; grw [b]; linarith

theorem pieces_le {N : K.Mod Unit} [Avoids E.all N] [Bounded N] [Full N] {σ x : ℝ} {C : Finset γ} (r) (h : ∀ c, rk (G.A r c) ≤ 1 - σ) (p : 0 ≤ t) (up : Y ≤ N) (down : twist t N ≤ Y)
    (l : #C * ε ≤ x) (l' : x ≤ Nat.card κ) (z : 0 ≤ i) (late : t + t + x * E.unit ≤ i * E.unit) :
    len (N.pow κ) (tail 𝒜 κ i N ⊔ (Y.pow κ ⊔ sub ((G.disc r).rel κ))) + len (Y.pow κ) (tail 𝒜 κ i Y ⊔ ((twist t N).pow κ ⊔ sub ((G.disc r).rel κ))) ≤
      t * ((G.disc r).count κ Y i + 2 * (G.disc r).count κ N i - 2 * (#C * ε * σ)) := by
  have a := (G.disc r).le_len_level' N h (add_nonneg p p) l l'
  have b := len_sup_twist_mono (inf_le_left (a := N.pow κ) (b := (G.disc r).level κ N univ (x * E.unit))) (sup_le (((G.disc r).tail_le_level N z).trans
    (Disc.level_mono _ _ (subset_refl C) late)) (Disc.rel_le_level ..)) (add_nonneg p p) within_of_full
  rw [sup_of_le_left (by rw [Hom.map_inf, Disc.twist_level]; exact inf_le_of_right_le (Disc.level_mono _ _ (subset_univ _) le_rfl))] at b
  have m : tail 𝒜 κ i Y ⊔ sub ((G.disc r).rel κ) ≤ tail 𝒜 κ i N ⊔ sub ((G.disc r).rel κ) := by unfold tail; gcongr
  replace up := Lin.Sub.pow_mono (κ := κ) up; replace down := Lin.Sub.pow_mono (κ := κ) down
  simp only [sup_left_comm (tail ..), Disc.count, ← Lax.map_pow] at down ⊢
  generalize tail 𝒜 κ i N ⊔ _ = Z at b m ⊢; generalize tail 𝒜 κ i Y ⊔ _ = Z' at m ⊢
  have c := len_sup_twist_le (N.pow κ) Z p; have d := len_sup_twist_le (Y.pow κ) Z' p
  have split {A B C : K.Mod κ} [Bounded A] [Full C] (Z) (h : B ≤ A) (k : C ≤ B) : len A (Z ⊔ C) = len A (B ⊔ Z) + len B (Z ⊔ C) := by
    rw [len_eq_of_le_left h _ within_of_full, sup_comm Z, ← sup_assoc, sup_of_le_left k]
  have up' := twist_le_twist (le_refl t) up; have down' := twist_le_twist (le_refl t) down
  rw [← twist_twist, split Z (down.trans up) (down'.trans up'), split Z up' down', sup_comm _ Z, sup_comm _ Z] at b; rw [split Z' down up'] at d
  have e := split Z up down
  have f := len_mono_right (twist t (N.pow κ)) (sup_le_sup_right m (twist t (Y.pow κ)))
  have g : len (twist t (Y.pow κ)) (Z ⊔ twist t (twist t (N.pow κ))) ≤ len (Y.pow κ) (Z ⊔ twist t (N.pow κ)) := by
    rw [← len_twist t (Y.pow κ) _ within_of_full, Hom.map_sup]; exact len_mono_right _ (sup_le_sup_right (twist_le _ p) _)
  linarith

end Mesh
end RankTwoForms.Component.JetRanks
