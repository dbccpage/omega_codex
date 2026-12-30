import Gln.GaussianModel.SteinbergForms.Descent.Angles.Stretch
import Gln.GaussianModel.SteinbergForms.Descent.Angles.Pencil

noncomputable section

namespace SteinbergForms.Descent.Angle
open SteinbergRankThree.Picard.Slices Angles Filter Topology Real Finset Form

variable {I : Type} [DecidableEq I] {C : Type*} [Triangles C] {F G F₀ F₁ : Form I} {ν : ℂ} {k : I} {a b : ℝ}

theorem stable_on (s : F.weight.IsStable) (S) : (F.on S).IsStable := F.on_eq S ▸ s.mul _ (.single _)

theorem stable_add (s : F.weight.IsStable) (t : G.weight.IsStable) (d : Disjoint F.coins G.coins) : (F + G).weight.IsStable := weight_add d ▸ s.mul _ t

theorem stable_add_const (s : F.weight.IsStable) (c) : (F + const c).weight.IsStable := F.weight_add_const c ▸ s.turn _ (exp_pos _).le

theorem Form.on_stretch (F : Form I) (p : 0 < ν.im) (S) : (F.stretch ν).on S = (F.on S).stretch ν := by
  rw [Stretch.eq_tilt p]; funext T; simp [on, tilt, Stretch.ratio, exp_add]

theorem Form.weight_stretch (F : Form I) (p : 0 < ν.im) : (F.stretch ν).weight = F.weight.stretch ν := by simpa using F.on_stretch p ∅

@[simp] theorem Form.stretch_I (F : Form I) : F.stretch Complex.I = F := by
  ext <;> simp [mul_comm Complex.I, Complex.cos_add_sin_I, ← Complex.exp_add]

structure Faces (k : I) (F F₀ F₁ : Form I) : Prop where
  notMem : k ∉ F₁.coins
  coins₀ : F₀.coins = F₁.coins
  coins : F.coins = insert k F₁.coins
  log (S) : F.log S = if k ∈ S then F₁.log S else F₀.log S

theorem sdiff_eq_iff {S T X : Finset I} : T \ X = S \ X ↔ ∀ k ∉ X, k ∈ T ↔ k ∈ S := by simp [Finset.ext_iff]

theorem Faces.same (H : Faces k F F₀ F₁) (S) :
    Same ((F.on S).face k false) (F₀.on (S.erase k)) ∧ Same ((F.on S).face k true) (F₁.on (insert k S)) := by
  have := H.notMem
  classical
  constructor <;> intro T <;> simp only [Weight.face, on, H.log, H.coins, H.coins₀, sdiff_eq_iff] <;> grind

variable [Fintype I] (K : Conditions I C)

theorem at_add_const (s : F.weight.IsStable) (z S) : K.at (F + const z) S = rot z (K.at F S) := by
  rw [Conditions.at, on_add_const, σ_turn K (stable_on s S)]; rfl

theorem at_congr {S T} (h : ∀ k ∉ F.coins, k ∈ S ↔ k ∈ T) : K.at F S = K.at F T := congrArg K.σ (F.on_congr h)

omit [Fintype I] in
theorem val_on (F : Form I) (S T) : (F.on S).val T = (F.log T).exp * if T \ F.coins = S \ F.coins then 1 else 0 := by
  simp only [Weight.val, on]; split <;> simp [← Complex.exp_add]

theorem at_Z (s : F.weight.IsStable) (S E) :
    (K.at F S).Z E = ∑ T, (F.log T).exp * ((if T \ F.coins = S \ F.coins then 1 else 0) * (K.σ (.single T)).Z E) := by
  simp only [Conditions.at, K.Z_eq E (stable_on s S), val_on, mul_assoc]

def spread (G F : Form I) : ℝ := ∑ T, exp ((G.log T).re - (F.log T).re)

theorem spread_pos (G F : Form I) : 0 < spread G F := by unfold spread; positivity

theorem mass_le_spread (s : G.weight.IsStable) (l : G.coins ⊆ F.coins) (S E) : (K.at G S).mass E ≤ spread G F * total K (F.on S) E := by
  grw [Conditions.at, mass_le_total K (stable_on s S), total, total, mul_sum]
  refine sum_le_sum fun T _ => le_of_le_of_eq (mul_le_mul_of_nonneg_right ?_ (mass_nonneg ..)) (mul_assoc ..)
  have := spread_pos G F
  simp only [on, sdiff_eq_iff]; split_ifs <;> try positivity
  · rw [← div_le_iff₀ (exp_pos _), ← exp_sub]
    exact single_le_sum (f := fun T => exp ((G.log T).re - (F.log T).re)) (fun _ _ => (exp_pos _).le) (mem_univ T)
  · grind

def Good (F : Form I) : Prop := ∀ S, IsConservativeStable K (F.on S)

theorem good_zero : Good K 0 := fun S => by simpa using conservative_single K S

theorem Faces.σ_eq (H : Faces k F F₀ F₁) (s : F.weight.IsStable) (S) :
    K.σ ((F.on S).face k false) = K.at F₀ (S.erase k) ∧ K.σ ((F.on S).face k true) = K.at F₁ (insert k S) :=
  (H.same S).imp (·.σ_eq K (stable_face (stable_on s S) ..)) (·.σ_eq K (stable_face (stable_on s S) ..))

theorem Faces.le (H : Faces k F F₀ F₁) (s : F.weight.IsStable) (S) : K.at F S ≤ K.at F₀ (S.erase k) + K.at F₁ (insert k S) := by
  simpa only [H.σ_eq K s S] using! K.le_faces k (stable_on s S)

variable {K}

theorem Good.stable (H : Good K F) : F.weight.IsStable := by simpa using (H ∅).stable

theorem Good.add_const (H : Good K F) (c) : Good K (F + const c) := fun S => F.on_add_const S c ▸ (H S).turn c

theorem Good.stretch (H : Good K F) (p : 0 < ν.im) : Good K (F.stretch ν) := fun S => F.on_stretch p S ▸ (H S).stretch p

theorem Good.cuts_pair (H : Good K F) (n : k ∉ F.coins) (S : Finset I) : (K.at F (S.erase k) + K.at F (insert k S)).HasCuts := by
  let G : Form I := ⟨{k}, 0, fun _ => rfl⟩
  have : G.weight.IsStable := Same.stable (fun T => by by_cases m : k ∈ T <;> norm_num [weight, Weight.turn, Weight.block, G, m, Complex.arg_eq_pi_iff,
    Complex.arg_eq_zero_iff, sub_eq_zero])
    (.turn 0 (.block (J := {k}) (τ := fun _ => 1 / 2) (ζ := Complex.I) (a := 0) (by norm_num) (by simp)) two_pos.le)
  have s := stable_add H.stable this (by simpa [G])
  have f : Faces k (F + G) F F := ⟨n, rfl, by simp [G], by simp [G]⟩
  have e (T) : (F + G).on S (insert k T) = (F + G).on S T := by
    simp [on, G, F.congr (S := insert k T) (T := T) (by grind), insert_sdiff_of_mem]
  have := K.cuts_faces k (stable_on s S) e
  simp only [K.eq_faces k (stable_on s S) one_pos (by simp [e]), f.σ_eq K s S] at this
  exact this (H _).cuts (H _).cuts

theorem Faces.good (H : Faces k F F₀ F₁) (s : F.weight.IsStable) (g₀ : Good K F₀) (g₁ : Good K F₁) (m : ∀ S, Moves (K.at F₁ S) (K.at F₀ S) a b)
    (p : a ≤ 0) (q : 0 ≤ b) (u : b - a < π) (S) : IsConservativeStable K (F.on S) ∧ Moves (K.at F S) (K.at F₁ (S.erase k) + K.at F₁ (insert k S)) (-b) (-a) ∧
      ∀ E, cos ((b - a) / 2) / 2 * (K.at F₀ (S.erase k) + K.at F₁ (insert k S)).mass E ≤ (K.at F S).mass E := by
  have c := g₁.cuts_pair H.notMem S
  have r := Moves.of_le (le_refl (K.at F₁ (S.erase k) + K.at F₁ (insert k S)))
  have x := (r.left.trans (m _)).mono (a' := a) (b' := b)
  have y := r.right.mono p q
  have := spread_pos F₁ F
  refine and_assoc.1 ⟨conservative_of_faces (stable_on s S) (Bool.rec ((g₀ _).same (H.same S).1.symm) ((g₁ _).same (H.same S).2.symm)) c
    (by simp [H.σ_eq K s S, x, y]) (p.trans q) u (N := 2 * spread F₁ F) (by positivity) fun E => ?_, cos_mul_mass_le c (x.add y) (p.trans q) u (H.le K s S)⟩
  have l := mass_le_spread K (F := F) g₁.stable (by simp [H.coins])
  have := H.coins
  grw [add_mass, l, l, F.on_congr (S := S.erase k) (T := S) (by grind), F.on_congr (S := insert k S) (T := S) (by grind)]; linarith

theorem exists_pencil {f : ℂ → Form I} (g : ∀ z, 0 < z.im → Good K (f z)) (e : ∀ z, (f z).coins = (f 0).coins)
    (c : ∀ T z, 0 < z.im → ContinuousAt (fun z => (f z).log T) z) (aff : ∀ T, ∃ α β, ∀ z, 0 < z.im → ((f z).log T).exp = α + z * β) (S) :
    ∃ a b, Pencil (fun z => K.at (f z) S) a b := by
  choose α β aff using aff
  generalize (f 0).coins = X at e
  let Z (α : Finset I → ℂ) (E) := ∑ T, α T * ((if T \ X = S \ X then 1 else 0) * (K.σ (.single T)).Z E)
  have o : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨Z α, Z β, o, fun p => (g _ p S).cuts, fun p E => ?_, fun {z} p => ?_, fun {z} p η q => ?_⟩
  · simp only [at_Z K (g _ p).stable, e, aff _ _ p, Z, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  · obtain ⟨M, _, l⟩ := (g z p S).bound
    refine ⟨(‖fun T => β T / ((f z).log T).exp‖ + 1) * M, by positivity, fun E => ?_⟩
    refine le_trans (le_of_eq (congrArg _ (sum_congr rfl fun T _ => ?_))) ((l (fun T => β T / ((f z).log T).exp) E).trans
      (mul_le_mul_of_nonneg_right (by linarith) (mass_nonneg ..)))
    rw [val_on, e]; field
  · have t : Tendsto (fun y T => (f y).log T - (f z).log T) (𝓝 z) (𝓝 0) := tendsto_pi_nhds.2 fun T => tendsto_sub_nhds_zero_iff.2 (c T z p)
    filter_upwards [t.eventually ((g z p S).near η q), o.mem_nhds p] with y h n
    rw [show tilt ((f z).on S) (fun T => (f y).log T - (f z).log T) = (f y).on S by funext T; simp [tilt, on, e, ← exp_add]] at h
    exact h (g y n S).stable

end SteinbergForms.Descent.Angle
