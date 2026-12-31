import Gln.GaussianModel.RankTwo.SecondReduction.Frames.StaircaseLatticeLimit
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.DensityForPieces
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.SemistableLattices.Defs
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Exponent
import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Planes Orbits ValuedField Filter Topology Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {P α κ : Type} [Finite κ] [Fintype α] {𝒜 : Ordinary Q R K}
  {g : Weight P} {A : P → K.Sub Unit} {C : K.Sub Unit} {ρ : α → ℝ} {b k γ δ η θ : ℝ} {M X : α → K.Mod Unit} {T : Set Site} {Fn : Class K}

def Flat (g : Weight P) (A : P → K.Sub Unit) (ρ : α → ℝ) (δ θ : ℝ) (M : α → K.Mod Unit) : Prop :=
  ∀ Y, twist θ (univ.sup M) ≤ Y → (g fun z => len (univ.sup M) (Y ⊔ sub (A z))) ≤ ∑ a, ρ a * len (M a) Y + δ * θ

theorem flat_of_off [l : HasLim A] (t : T.Countable) (o : ∀ z, On Tᶜ (A z)) (m : ∀ a, Lies Tᶜ (M a)) (p : 0 ≤ θ)
    (h : ∀ Y ≤ univ.sup M, Lies Tᶜ Y → twist θ (univ.sup M) ≤ Y → (g fun z => len (univ.sup M) (Y ⊔ sub (A z))) ≤ ∑ a, ρ a * len (M a) Y + δ * θ) :
    Flat g A ρ δ θ M := fun Y i => by
  have n : Lies Tᶜ (univ.sup M) := Class.finsetSup _ fun a _ => m a
  obtain ⟨S, off, s, m⟩ := Lies.exists_countable_family m
  obtain ⟨U, u, a⟩ := l.out
  obtain ⟨e, fix, y⟩ := exists_move_off (s.union (u.mono (Set.inter_subset_left (t := Tᶜ)))) t (Set.union_subset off Set.inter_subset_right) Y
  have m (a) := Lies.fixed (Lies.inl (m a)) fix
  have a (z) := On.fixed (On.inr (On.inter (a z) (o z))) fix
  have k : move e (univ.sup M) = univ.sup M := by simp only [Hom.map_finsetSup, m]
  have i' : twist θ (univ.sup M) ≤ move e Y ⊓ univ.sup M := le_inf (by simpa only [move_twist, k] using (move e).mono i) (twist_le _ p)
  have v : univ.sup M ≲ move e Y ⊓ univ.sup M := ⟨_, i'⟩
  have h := (g.lenShare_mono (B := fun z => move e Y ⊔ sub (A z)) (C := fun z => move e Y ⊓ univ.sup M ⊔ sub (A z))
    (fun _ => sup_le_sup_right inf_le_left _) (le_refl (univ.sup M))).trans (h _ inf_le_right (Class.inf _ y n) i')
  convert h using 3 with z a
  · rw [Weight.lenShare]; congr! 2 with z; rw [← len_move e, k, Hom.map_sup, move_sub, a]
  · rw [len_inf_of_le (le_sup (mem_univ _)), ← len_move e, m]

theorem Flat.add (h : Flat g A ρ δ θ M) (h' : Flat g A ρ δ k M) (r : 0 ≤ ρ) (p : 0 ≤ θ) : Flat g A ρ δ (θ + k) M := fun Y i => by
  have v : univ.sup M ≲ Y := ⟨_, i⟩
  have h := h (twist θ (univ.sup M) ⊔ Y) le_sup_left
  have h' := h' (twist (-θ) Y) (twist_le_iff.1 (by rwa [twist_twist]))
  have l (a) : M a ≤ univ.sup M := le_sup (mem_univ a)
  generalize univ.sup M = S at *
  have e (z) : len S (Y ⊔ sub (A z)) = len S (twist θ S ⊔ Y ⊔ sub (A z)) + len S (twist (-θ) Y ⊔ sub (A z)) := by
    rw [len_eq_of_le_left (twist_le S p) (Y ⊔ sub (A z)), len_twist_left θ S (Y ⊔ sub (A z)), sup_assoc, Hom.map_sup, twist_sub]
  have s := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left (show len (M a) (twist θ S ⊔ Y) + len (M a) (twist (-θ) Y) ≤ len (M a) Y by
    have := l a
    rw [len_eq_of_le_left (twist_le (M a) p) Y, len_twist_left θ (M a) Y]; gcongr) (r a)
  simp only [mul_add, sum_add_distrib] at s
  simp only [e, g.map_add]; linarith

theorem exists_small_depth (p : 0 < k) (q : 0 < θ) : ∃ s ∈ Set.Ioc 0 k, ∀ {ρ : α → ℝ} {δ M}, 0 ≤ ρ → Flat g A ρ δ s M → Flat g A ρ δ θ M := by
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt (θ / k) one_lt_two
  rw [div_lt_iff₀ p] at l
  induction n generalizing θ with
  | zero => exact ⟨θ, ⟨q, by linarith⟩, fun _ => id⟩
  | succ n ih => exact (ih (half_pos q) (by rw [pow_succ] at l; linarith)).imp fun s h =>
    ⟨h.1, fun r f => by simpa using (h.2 r f).add (h.2 r f) r (half_pos q).le⟩

theorem flat_of_small (h : ∀ θ ∈ Set.Ioc 0 k, Flat g A ρ δ θ M) (r : 0 ≤ ρ) (p : 0 < k) (q : 0 < θ) : Flat g A ρ δ θ M :=
  have ⟨s, m, f⟩ := exists_small_depth (g := g) (A := A) (α := α) p q; f r (h s m)

theorem Flat.eventually [g.IsMean] (h : Flat g A ρ δ k X) (r : 0 ≤ ρ) (p : 0 < k) (e : 0 < η) : ∀ᶠ M in 𝓝 X, Flat g A ρ (δ + η) k M := by
  have t : Tendsto (fun M => univ.sup M) (𝓝 X) (𝓝 (univ.sup X)) := .finset_sup_nhds_apply fun a _ => (continuous_apply a).tendsto X
  have s := ((t.len tendsto_const_nhds .rfl).add (tendsto_const_nhds.len t .rfl)).add
    (tendsto_finsetSum univ fun a _ => (tendsto_const_nhds.len ((continuous_apply a).tendsto X) .rfl).const_mul (ρ a))
  filter_upwards [s.eventually_le_const (u := η * k) (by simp; positivity), t.eventually (eventually_within _),
    eventually_all.2 fun a => ((continuous_apply a).tendsto X).eventually (eventually_within _)] with M s ⟨u, v⟩ w Y i
  have y : univ.sup M ≲ Y := ⟨_, i⟩
  have h := h (Y ⊔ twist k (univ.sup X)) le_sup_right
  have a : ∑ a, ρ a * len (X a) (Y ⊔ twist k (univ.sup X)) ≤ ∑ a, ρ a * (len (X a) (M a) + len (M a) Y) := sum_le_sum fun a _ =>
    have y := (le_sup (mem_univ a)).trans_within y
    mul_le_mul_of_nonneg_left ((len_mono_right _ le_sup_left ((w a).2.trans y)).trans (len_triangle _ _ _ (w a).2 y)) (r a)
  generalize univ.sup M = S, univ.sup X = N at *
  have b : (g fun z => len S (Y ⊔ sub (A z))) ≤ g fun z => len N (Y ⊔ twist k N ⊔ sub (A z)) + (len S N + len N S) := g.mono (fun z => by
    have c := len_triangle N (twist k N ⊔ (Y ⊔ sub (A z))) (Y ⊔ sub (A z))
    rw [len_sup, ← sup_assoc, sup_comm _ Y] at c
    linarith [len_triangle S N (Y ⊔ sub (A z)), len_mono_right (twist k N) (le_sup_of_le_left (b := sub (A z)) i), len_twist k N S])
    (bdd_len S fun z => Y ⊔ sub (A z)) ((bdd_len N fun z => Y ⊔ twist k N ⊔ sub (A z)).add (.const _))
  simp only [mul_add, sum_add_distrib] at a
  rw [g.map_add, g.const, Weight.IsMean.mass_eq] at b
  linarith

def Solvable (𝓒 : Class (Data.lin K)) (T : Set Site) (B : K.Mod κ) (J : K.Sub (Unit × κ)) : Prop :=
  ∀ ⦃α : Type⦄ [Fintype α] ⦃X : α → K.Mod Unit⦄ ⦃r r' δ k : ℝ⦄, (∀ a, 𝓒 (X a) ∧ Lies Tᶜ (X a) ∧ X a ≤ ball 0) → 0 ≤ r → r < r' → 0 < k → 0 < δ →
    Semistable T B J r δ k X → ∃ M : α → K.Mod Unit, (∀ a, 𝓒 (M a) ∧ Lies Tᶜ (M a) ∧ twist k (X a) ≤ M a ∧ M a ≤ X a) ∧
      ∀ θ > 0, Semistable T B J r' (3 * r' * δ / (r' - r)) θ M

theorem Solvable.exists_flat [HasLim A] {𝓒 B} {J : K.Sub (Unit × κ)} {w : ℝ} {Θ : Set ℝ} (h : Solvable 𝓒 T B J) (c : T.Countable) (o : ∀ z, On Tᶜ (A z))
    (x : ∀ a, 𝓒 (X a) ∧ Lies Tᶜ (X a) ∧ X a ≤ lat C) (a₀ : α) (w0 : 0 < w) (mem : k ∈ Θ) (depths : Θ ⊆ .Ioc 0 k)
    (reads : ∀ θ ∈ Θ, ∀ S Y, Lies Tᶜ S → Lies Tᶜ Y → twist (k + k) (X a₀) ≤ Y → Y ≤ S → S ≤ lat C → twist θ S ≤ Y →
      |w * len (S ⊡ B) (Y ⊡ B ⊔ sub J) - g fun z => len S (Y ⊔ sub (A z))| ≤ δ / 50 * θ)
    (f : Flat g A ρ δ k X) (hρ : ∀ a, 0 < ρ a) (hδ : 0 < δ) (hγ : γ ∈ Set.Ioc 0 1) :
    ∃ M : α → K.Mod Unit, (∀ a, 𝓒 (M a) ∧ twist k (X a) ≤ M a ∧ M a ≤ X a) ∧ ∀ θ ∈ Θ, Flat g A (fun a => (1 + γ) * ρ a) (10 * δ / γ) θ M := by
  have ⟨γ0, γ1⟩ := hγ
  have hk := (depths mem).1
  replace reads {θ} {S Y : K.Mod Unit} (p : θ ∈ Θ) (s : Lies Tᶜ S) (a : twist k (X a₀) ≤ S) (b : S ≤ lat C) (i : Y ≤ S) (y : Lies Tᶜ Y) (u : twist θ S ≤ Y) :=
    reads θ p S Y s y (by grw [← twist_twist, twist_le_twist (depths p).2 a, u]) i b u
  obtain ⟨u, small, u0 : 0 < u⟩ := ((eventually_all.2 fun a => eventually_le_nhds (div_pos (mul_pos γ0 (hρ a)) four_pos)).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := .Ioi 0))).exists
  let β := (a : α) × Fin ⌈ρ a / u⌉₊
  have ne (a) : Nonempty (Fin ⌈ρ a / u⌉₊) := ⟨0, by simpa using div_pos (hρ a) u0⟩
  have sup (N : β → K.Mod Unit) : univ.sup N = univ.sup fun a => univ.sup fun i => N ⟨a, i⟩ := sup_sigma univ (fun _ => univ) N
  obtain ⟨N, n, s⟩ := h (X := fun a : β => X a.1) (r := u / w) (r' := (1 + γ / 2) * (u / w)) (δ := 1.02 * δ / w)
    (fun a => ⟨(x _).1, (x _).2.1, (x _).2.2.trans (lat_le_ball _)⟩) (by positivity) (lt_mul_left (by positivity) (by linarith)) hk (by positivity) <| by
    simp only [Semistable, sup, sup_const univ_nonempty]
    intro Y i y v
    have a := le_of_abs_le (reads mem (Class.finsetSup _ fun a _ => (x a).2.1) ((twist_le _ hk.le).trans (le_sup (mem_univ a₀)))
      (Finset.sup_le fun a _ => (x a).2.2) i y v)
    have b : ∑ a, ρ a * len (X a) Y ≤ u * ∑ a : β, len (X a.1) Y := by
      simp only [β, Fintype.sum_sigma, sum_const, card_fin, nsmul_eq_mul, mul_sum, ← mul_assoc]
      gcongr; exacts [len_nonneg .., (div_le_iff₀' u0).1 (Nat.le_ceil _)]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀' w0]
    linarith [f Y v]
  choose cls off ge le using n
  obtain ⟨M, e⟩ : ∃ M : α → K.Mod Unit, ∀ a, (univ.sup fun i => N ⟨a, i⟩) = M a := ⟨_, fun _ => rfl⟩
  have big (a : β) : N a ≤ M a.1 := e _ ▸ le_sup_of_le (mem_univ a.2) le_rfl
  have lies (a) : Lies Tᶜ (M a) := e a ▸ Class.finsetSup _ fun _ _ => off _
  have hi (a) : M a ≤ X a := e a ▸ Finset.sup_le fun i _ => le ⟨a, i⟩
  have lo (a) : twist k (X a) ≤ M a := (ge ⟨a, (ne a).some⟩).trans (big _)
  refine ⟨M, fun a => ⟨e a ▸ Class.finsetSup _ fun _ _ => cls _, lo a, hi a⟩, fun θ m => ?_⟩
  have p := (depths m).1
  refine flat_of_off c o lies p.le fun Y i y v => ?_
  have a := neg_le_of_abs_le (reads m (Class.finsetSup _ fun a _ => lies a) ((lo a₀).trans (le_sup (mem_univ a₀))) (Finset.sup_le fun a _ => (hi a).trans (x a).2.2) i y v)
  have b : (1 + γ / 2) * u * ∑ a : β, len (N a) Y ≤ ∑ a, (1 + γ) * ρ a * len (M a) Y := by
    grw [sum_le_sum fun a _ => len_mono_left (big a) Y ((le_sup (mem_univ _)).trans_within ⟨_, v⟩)]
    simp only [β, Fintype.sum_sigma, sum_const, card_fin, nsmul_eq_mul, mul_sum, ← mul_assoc]
    gcongr ∑ _, ?_ * _ with a
    · exact len_nonneg ..
    grw [Nat.ceil_lt_add_one (div_pos (hρ a) u0).le, mul_assoc, mul_add, mul_div_cancel₀ _ u0.ne', small a]
    nlinarith [mul_pos γ0 (hρ a)]
  have s := s θ p
  simp only [Semistable, sup, e] at s
  have s := mul_le_mul_of_nonneg_left (s Y i y v) w0.le
  have r (x) : w * ((1 + γ / 2) * (u / w) * x + 3 * ((1 + γ / 2) * (u / w)) * (1.02 * δ / w) / ((1 + γ / 2) * (u / w) - u / w) * θ) =
      (1 + γ / 2) * u * x + (6.12 * (δ / γ) + 3.06 * δ) * θ := by rw [← sub_one_mul, add_sub_cancel_left]; field_simp; ring
  rw [r] at s
  rw [mul_div_assoc]
  nlinarith [mul_le_mul_of_nonneg_right (le_div_self hδ.le γ0 γ1) p.le, mul_pos hδ p]

theorem len_pencils {M Y : K.Mod Unit} {B : K.Mod κ} (o : Lies T B) (m : Lies Tᶜ M) (y : Lies Tᶜ Y) (v : M ≲ Y) (J : α → K.Sub κ) :
    len (M ⊡ B.right α) (Y ⊡ B.right α ⊔ sub ((Lin.Sub.pi J).reindex (Equiv.punitProd _).symm)) = ∑ j, len (M • B) (Y • B ⊔ sub (J j)) := by
  have w : M • B ≲ Y • B := v.smul .rfl
  have u : M ⊡ B.right α ≲ Y ⊡ B.right α := v.product .rfl
  rw [← len_reindex (Equiv.punitProd _) _ _ (u.trans_le le_sup_left), Lin.Sub.reindex_sup, ← smul_eq_product, ← smul_eq_product, smul_right_eq (I := M),
    smul_right_eq (I := Y), ← len_pi _ _ fun _ => w.trans_le le_sup_left, Lin.Sub.pi_sup]
  simp [Lin.Sub.right]

variable (t : Uniformiser 𝒜)

def Uniformiser.Pencils (Fn : Class K) (C : K.Sub Unit) (g : Weight P) (A : P → K.Sub Unit) : Prop := ∀ d ≥ 0, ∀ ε > 0,
  ∃ (k n : ℕ) (J : Fin n → K.Sub (Fin k)) (c : ℝ) (_ : 0 < c), (∀ j, Fn (J j)) ∧
    Reads 𝒜.sitesᶜ 0 d ε C (.ofFinset univ fun _ => c) (fun j => (t.dilate _).preimage (J j)) g A

variable [PolyClosed R] [Q.Linear]

namespace Uniformiser

theorem len_preimage {M Y : K.Mod Unit} (m : Lies 𝒜.sitesᶜ M) (y : Lies 𝒜.sitesᶜ Y) (v : M ≲ Y) (J : K.Sub κ) :
    len (M.pow κ) (Y.pow κ ⊔ sub ((t.dilate κ).preimage J)) = len (M • t.lattice κ) (Y • t.lattice κ ⊔ sub J) := by
  have f : On 𝒜.sites (t.dilate κ).graph := t.on_dilate
  have e {M : K.Mod Unit} (m : Lies 𝒜.sitesᶜ M) : (t.dilate κ).act (M.pow κ) = M • t.lattice κ := by
    rw [lattice, ← act_smul_eq (t.dilate κ) (ball 0), smul_ball_eq, twist_zero]
  rw [← len_act ((Lin.Map.injective_iff _).2 t.ker_dilate) _ _ (v.pow.trans_le le_sup_left), act_sup, e m, e y, act_sub, Lin.Map.image_preimage, t.range_dilate, top_inf_eq]

variable {t} [HasLim A] (h : t.Pencils Fn C g A)
include h

theorem Pencils.sees {𝓡 : LimitClosedClass K} {N : K.Mod Unit} (fn : ∀ {ι : Type} [Finite ι] {X : K.Sub ι}, Fn X → 𝓡.Mem (sub X)) (n : 𝓡.Mem N)
    (c : Lies 𝒜.sitesᶜ N) (hi : N ≤ lat C) (lo : lat C ≲ N) (s : ∀ k, 𝓡.Stairs 𝒜.sites (t.lattice (Fin k))) (p : 0 ≤ b) :
    𝓡.Sees 𝒜.sites g N (vanish N A fun _ => b) := fun η e => by
  obtain ⟨d, d0, deep⟩ := (within_twist_iff (t := b).2 lo).exists_pos
  have q : 0 < b + 1 := by positivity
  obtain ⟨k, m, J, a, z, j, h⟩ := h d d0.le _ (div_pos e q)
  have l : Lies 𝒜.sitesᶜ (twist b N) := by simpa
  refine ⟨_, _, inferInstance, .ofFinset univ fun _ => a, fun i => twist b N • t.lattice _ ⊔ sub (J i), _, s k,
    fun i => 𝓡.sup ((s k).mem l (𝓡.mem_twist _ n)) (fn (j i)), ⟨b, fun _ => by simp⟩, fun Y i y => ?_⟩
  have le := sup_le i (twist_le _ p)
  have h := h _ q _ _ (Class.sup _ y l) l deep le_sup_right (le.trans hi) (twist_le_twist (by simp) le)
  have e {ι : Type} [Finite ι] (X Y Z : K.Mod ι) : len (X ⊔ Y) (Y ⊔ Z) = len X (Y ⊔ Z) := len_sup_of_le le_sup_left
  simpa only [reading, Lin.Sub.pow_sup, e, t.len_preimage y l (by within), div_mul_cancel₀ _ q.ne', Weight.lenShare, vanish] using h

theorem Pencils.exists_flat [Nonempty α] {𝓒 : Class (Data.lin K)} (o : ∀ z, On 𝒜.sitesᶜ (A z))
    (s : ∀ k n J, Fn J → Solvable 𝓒 𝒜.sites ((t.lattice (Fin k)).right (Fin n)) J) (x : ∀ a, 𝓒 (X a) ∧ Lies 𝒜.sitesᶜ (X a) ∧ X a ≤ lat C)
    (ge : ∀ a, lat C ≲ X a) (f : Flat g A ρ δ k X) (hρ : ∀ a, 0 < ρ a) (hδ : 0 < δ) (hk : 0 < k) (hγ : γ ∈ Set.Ioc 0 1) :
    ∃ M : α → K.Mod Unit, (∀ a, 𝓒 (M a) ∧ twist k (X a) ≤ M a ∧ M a ≤ X a) ∧ ∀ θ > 0, Flat g A (fun a => (1 + γ) * ρ a) (10 * δ / γ) θ M := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨d, d0, deep⟩ := (within_twist_iff (t := k + k).2 (ge a₀)).exists_pos
  obtain ⟨l, m, J, w, w0, j, h⟩ := h d d0.le (δ / 50) (by positivity)
  refine ((s l m _ (Fn.reindex (e := (Equiv.punitProd.{0, 0} _).symm) (Fn.pi j))).exists_flat (Θ := .Ioc 0 k) 𝒜.countable o x a₀ w0 ⟨hk, le_rfl⟩ le_rfl
    (fun θ p S Y s y a i b u => ?_) f hρ hδ hγ).imp fun M h => ⟨h.1, fun θ => flat_of_small h.2 (fun a => mul_nonneg (by linarith [hγ.1]) (hρ a).le) hk⟩
  rw [len_pencils t.lies_lattice s y ⟨_, u⟩, mul_sum]
  simpa only [reading, Weight.ofFinset_apply, t.len_preimage s y ⟨_, u⟩] using h θ p.1 S Y s y (deep.trans a) i b u

end Uniformiser
end RankTwoForms.Integers.Frames
