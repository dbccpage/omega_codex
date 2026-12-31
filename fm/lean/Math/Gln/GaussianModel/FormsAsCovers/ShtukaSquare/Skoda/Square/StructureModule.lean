import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.ReesLatticeAction
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.CountableSpaces

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open GaussianFoundations.Laurent QuaternionForms Grand.Place Filter Topology Finset
open scoped ENNReal

variable {L Λ V : Type} [CField L] [Ring Λ] [AddCommGroup V] [Module Λ V] {G : Gauge Λ} {A : ℕ → ℕ → Set L} {t N l : ℕ} {b c : L}

structure IsGraded (A : ℕ → ℕ → Set L) : Prop where
  const {c : L} : c ∈ consts L → ∀ a, c ∈ A 0 a
  mul {i j a b : ℕ} {s s' : L} : s ∈ A i a → s' ∈ A j b → s * s' ∈ A (i + j) (a + b)
  forget {j a : ℕ} : A j a ⊆ A 0 (j + a)

theorem exists_conj (g : 𝔖) (c : L) : ∃ θ ∈ consts L, ∃ θ' ∈ consts L, g • c = θ * c * θ' := by
  obtain ⟨θ, m, u, -, e⟩ := CField.swaps_const g ∅ (fun _ => c) Set.countable_empty (by simp)
  obtain ⟨θ', i⟩ := ((Const.isUnit_coe (c := .mk θ m)).1 u).exists_right_inv
  exact ⟨θ, m, θ', θ'.mem, by rw [e 0, mul_assoc, show θ * θ' = 1 from congrArg Const.val i, mul_one]⟩

theorem IsGraded.pow (h : IsGraded A) {j a} (m : b ∈ A j a) (p : IsPow b l c) : c ∈ A (l * j) (l * a) := by
  induction p with
  | zero => simpa using h.const (one_mem _) 0
  | succ g _ _ ih =>
    obtain ⟨θ, x, θ', y, e⟩ := exists_conj g b
    simpa [e, Nat.succ_mul] using h.mul ih (h.mul (h.mul (h.const x 0) m) (h.const y 0))

variable (V G A t) in
structure Scene where
  ρ : L →+* Module.End Λ V
  W : ℕ → Submodule Λ V
  X : ℕ → ℕ → Submodule Λ V
  le (j r) : X j r ≤ W (j + r)
  maps {i a s} : s ∈ A i a → (∀ r, (W r).map (ρ s) ≤ W (r + (i + a))) ∧ ∀ j r, (X j r).map (ρ s) ≤ X (j + i) (r + a)
  finite : G (W t) ⊥ ≠ ∞
  pos : G (W t) ⊥ ≠ 0
  stages (α : Type) [Countable α] (Y : α → Submodule Λ V) : (∀ P, Y P ≤ W t) →
    (∀ f : Module.End Λ V, (∀ r, (W r).map f ≤ W r) → (∀ j r, (X j r).map f ≤ X j r) → ∀ P, (Y P).map f ≤ Y P) →
    ∃ S : Window L α, (∀ P, ‖S.Γ P‖ = (G (Y P) ⊥ / G (W t) ⊥).toReal) ∧ ∀ b P R, (Y P).map (ρ b) ≤ W t → S.Excess b P R (G ((Y P).map (ρ b)) (Y R) / G (W t) ⊥).toReal

namespace Scene
variable (S : Scene V G A t) (h : IsGraded A) {m m' : ZMod (N + 1)} {s j r a a' i : ℕ}

def flag (m : ZMod (N + 1)) (s : ℕ) : Submodule Λ V :=
  if s < t then ⨆ (j : ℕ) (r : ℕ) (k : ℤ) (_ : j + r ≤ s ∧ j + 2 * k.natAbs ≤ s ∧ j + k = m), S.X j r else S.W s

def loss (c : L) (l : ℕ) (m : ZMod (N + 1)) (s : ℕ) : ℝ≥0∞ := G ((S.flag m s).map (S.ρ c)) (S.flag (N := N) (m + l) (s + l))

theorem map_flag_le {f : Module.End Λ V} {M} (top : t ≤ s → (S.W s).map f ≤ M)
    (low : ∀ (j r : ℕ) (k : ℤ), j + r ≤ s → j + 2 * k.natAbs ≤ s → j + k = m → (S.X j r).map f ≤ M) : (S.flag m s).map f ≤ M := by
  unfold flag; split
  · simpa only [Submodule.map_iSup, iSup_le_iff, and_imp] using low
  · exact top (by omega)

include h

theorem mono : Monotone S.W := monotone_nat_of_le_succ fun r => by simpa [Module.End.one_eq_id] using (S.maps (h.const (one_mem _) 1)).1 r

theorem le_flag (k : ℤ) (l : j + r ≤ s) (n : j + 2 * k.natAbs ≤ s) (e : j + k = m) : S.X j r ≤ S.flag m s := by
  unfold flag; split
  exacts [le_iSup₂_of_le j r (le_iSup₂_of_le k ⟨l, n, e⟩ le_rfl), (S.le j r).trans (S.mono h l)]

theorem flag_le : S.flag m s ≤ S.W s := by
  simpa using S.map_flag_le (f := .id) (m := m) (s := s) (M := S.W s) (by simp) fun j r _ l _ _ => by simpa using (S.le j r).trans (S.mono h l)

theorem map_flag (k : ℤ) (mem : c ∈ A i a') (l : i + a' ≤ a) (n : i + 2 * k.natAbs ≤ a) (e : m + i + k = m') : (S.flag m s).map (S.ρ c) ≤ S.flag m' (s + a) :=
  S.map_flag_le (fun p => by rw [flag, ite_eq_right (by omega)]; exact ((S.maps mem).1 s).trans (S.mono h (by omega))) fun j r k' _ _ q =>
    ((S.maps mem).2 j r).trans (S.le_flag h (k + k') (by omega) (by omega) (by rw [← e, ← q]; push_cast; ring))

theorem exists_grid (N : ℕ) : ∃ R : Grid L t N, (∀ s ≤ t, ‖R.e s‖ = (G (S.W s) ⊥ / G (S.W t) ⊥).toReal) ∧ ∀ (g : 𝔖) c, g • c ⫫ R.frame →
    (∀ j a, c ∈ A j a → ∃ μ, R.Moves j (j + a) (g • c) μ) ∧ ∀ l μ, c ∈ A 0 l → R.Rep l (g • c) μ →
      ∑ s ∈ range (t - l), ∑ m : ZMod (N + 1), S.loss c l m s = .ofReal (R.excess l μ * (N + 1)) * G (S.W t) ⊥ := by
  obtain ⟨M, M₀, M₁⟩ : ∃ M : Option (ZMod (N + 1)) × ℕ → Submodule Λ V, (∀ s, M (none, s) = S.W (min s t)) ∧ ∀ m s, M (some m, s) = S.flag m (min s t) :=
    ⟨fun P => P.1.elim (S.W (min P.2 t)) (S.flag · (min P.2 t)), fun _ => rfl, fun _ _ => rfl⟩
  have le : ∀ P, M P ≤ S.W t := by
    rintro ⟨_ | m, s⟩ <;> simp only [M₀, M₁]
    exacts [S.mono h inf_le_right, (S.flag_le h).trans (S.mono h inf_le_right)]
  obtain ⟨T, dim, maps⟩ := S.stages _ M le <| by
    rintro f w x ⟨_ | m, s⟩ <;> simp only [M₀, M₁]
    exacts [w _, S.map_flag_le (fun l => by simpa only [flag, l.not_gt, ite_false] using w _) fun j r k l n e => (x j r).trans (S.le_flag h k l n e)]
  have into {c P R} {g : 𝔖} (l : (M P).map (S.ρ c) ≤ M R) (p : g • c ⫫ T.frame) : ∃ y, T.Rel (g • c) (T.Γ P) y ∧ T.Γ R ∣ y :=
    (maps c P R (l.trans (le R)) g p).imp fun y k => ⟨k.1, y, by simpa [G.eq_zero l, sub_mul, sub_eq_zero] using k.2⟩
  have dvd {P R} (l : M P ≤ M R) : T.Γ R ∣ T.Γ P := by
    obtain ⟨y, r, k⟩ := into (c := 1) (g := 1) (P := P) (R := R) (by simpa [Module.End.one_eq_id]) (by simp)
    rwa [← T.eq (by simpa using T.right T.one (T.Γ P)) r] at k
  have step {m m' : ZMod (N + 1)} {s a} (k : ℤ) (n : 2 * k.natAbs ≤ a) (e : m + k = m') : T.Γ (some m', s + a) ∣ T.Γ (some m, s) := dvd <| by
    obtain l | l := le_total (s + a) t
    · simpa [M₁, l, show s ≤ t by omega, Module.End.one_eq_id] using S.map_flag h (s := s) (a := a) (m := m) (m' := m') k (h.const (one_mem _) 0) (by simp) (by simpa) (by simpa)
    · exact (le _).trans (by simp [M₁, l, flag])
  have top : IsUnit (T.Γ (none, t)) := isUnit_iff_rank.2 (by rw [dim, M₀, min_self, ENNReal.div_self S.pos S.finite, ENNReal.toReal_one])
  let R : Grid L t N := ⟨⟨T.toStage, fun s => T.Γ (none, s), fun _ => T.idem _, ⟨fun s => dvd (by rw [M₀, M₀]; exact S.mono h (by omega)), top⟩,
    fun f _ => (T.fixed f _).symm.dvd⟩, fun m s => T.Γ (some m, s), fun _ _ => T.idem _, fun m => ⟨fun s => step 0 (by simp) (by simp), by
      obtain ⟨y, e⟩ := dvd (P := (none, t)) (R := (some m, t)) (by simp [M₀, M₁, flag])
      exact isUnit_of_mul_isUnit_left (e ▸ top)⟩, fun m s => dvd (by rw [M₀, M₁]; exact S.flag_le h), fun m s => step 1 le_rfl (by simp),
    fun m s => step (-1) le_rfl (by simp), fun f _ _ => T.fixed f _⟩
  refine ⟨R, fun s l => (dim _).trans (by rw [M₀, min_eq_left l]), fun g c p => ⟨fun j a mem => ?_, fun l μ mem r => ?_⟩⟩
  · obtain ⟨μ, r⟩ := R.exists_rep (a := j + a) (b := g • c) fun s l => by
      obtain ⟨_, r, y, rfl⟩ := into (P := (none, s)) (R := (none, s + (j + a))) (by simpa [M₀, l, show s ≤ t by omega] using (S.maps mem).1 s) p
      exact ⟨y, r⟩
    exact ⟨μ, .of r fun m s l => into (by simpa [M₁, l, show s ≤ t by omega] using S.map_flag h 0 mem le_rfl (by simp) (by simp)) p⟩
  rw [Grid.excess, ← sum_div, div_mul_cancel₀ _ (by positivity), ← sum_product', ← sum_product', ENNReal.ofReal_sum_of_nonneg (by simp), sum_mul]
  refine sum_congr rfl fun ⟨s, m⟩ q => ?_
  obtain ⟨l', l⟩ : s ≤ t ∧ s + l ≤ t := by simp at q; omega
  have inside := (S.map_flag h (m := m) (s := s) 0 mem (zero_add _).le (by simp) rfl).trans ((S.flag_le h).trans (S.mono h l))
  obtain ⟨y, k, n⟩ := maps c (some m, s) (some (m + _), s + _) (by simpa [M₁, l']) g p
  obtain rfl := T.eq k (r.rel' l (R.le m s))
  refine .trans ?_ (congrArg (ENNReal.ofReal · * _) n.symm)
  rw [M₁, M₁, min_eq_left l, min_eq_left l', ENNReal.ofReal_toReal (ENNReal.div_ne_top (ne_top_of_le_ne_top S.finite (G.mono inside bot_le)) S.pos),
    ENNReal.div_mul_cancel S.pos S.finite, loss]

theorem loss_le {k : ℕ} {c'} (p : IsPow b l c) (q : IsPow b (k * l) c') : S.loss c' (k * l) m s ≤ ∑ i ∈ range k, S.loss (N := N) c l (m + (i * l : ℕ)) (s + i * l) := by
  have stable {θ} (x : θ ∈ consts L) (m : ZMod (N + 1)) (s) : (S.flag m s).map (S.ρ θ) ≤ S.flag m s := S.map_flag h (a := 0) 0 (h.const x 0) le_rfl le_rfl (by simp)
  induction k generalizing c' with
  | zero => rw [zero_mul] at q; cases q; simp [loss, Module.End.one_eq_id]
  | succ k ih =>
    rw [Nat.succ_mul, add_comm] at q
    obtain ⟨x, y, p', q, -, rfl, -⟩ := q.split (z := ()) apart_unit
    obtain ⟨g, rfl⟩ := p.exists_smul p'
    obtain ⟨θ, u, θ', u', e⟩ := exists_conj g c
    rw [sum_range_succ, Nat.succ_mul, loss, Nat.cast_add, ← add_assoc, ← add_assoc, map_mul, Module.End.mul_eq_comp, Submodule.map_comp]
    refine (G.triangle _ _ _).trans (add_le_add ((G.map_le ..).trans (ih ‹_›)) ?_)
    simp only [e, map_mul, Module.End.mul_eq_comp, Submodule.map_comp]
    exact (G.mono (Submodule.map_mono (Submodule.map_mono (stable u' ..))) (stable u ..)).trans (G.map_le ..)

theorem mul_le_loss {η k : ℕ} {c' M} (deg : b ∈ A 0 1) (p : IsPow b l c) (q : IsPow b (k * l + r) c') (short : r ≤ η) (long : k * l + r + 3 * η ≤ t)
    (inside : ∀ j s, k * l + r ≤ j + 4 * η → j + s ≤ k * l + r + 3 * η → S.X j s ≤ M) :
    η * η * G ((S.X 0 0).map (S.ρ c')) M ≤ k * ∑ s ∈ range (t - l), ∑ m : ZMod (2 * t + 1), S.loss c l m s := by
  obtain ⟨x, y, px, py, -, rfl, -⟩ := q.split (z := ()) apart_unit
  calc _ = ∑ _ ∈ Ico (2 * η) (3 * η) ×ˢ range η, G ((S.X 0 0).map (S.ρ (x * y))) M := by simp [show 3 * η - 2 * η = η by omega]
    _ ≤ ∑ z ∈ Ico (2 * η) (3 * η) ×ˢ range η, ∑ i ∈ range k, S.loss c l (z.2 + (i * l : ℕ) : ZMod (2 * t + 1)) (z.1 + i * l) := sum_le_sum fun ⟨s, m⟩ mem => ?_
    _ ≤ _ := sum_comm.trans_le ((sum_le_card_nsmul _ _ _ fun i q => ?_).trans_eq (by rw [card_range, nsmul_eq_mul]))
  · simp only [mem_product, mem_Ico, mem_range] at mem
    rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp]
    refine (G.mono (Submodule.map_mono (((S.maps (h.pow deg py)).2 0 0).trans (S.le_flag h (N := 2 * t) (m := m) (s := s) m (by omega) (by omega) (by simp)))) ?_).trans (S.loss_le h p px)
    refine (Submodule.map_id _).ge.trans (S.map_flag_le (by omega) fun j u i l' n e => ?_)
    have z : (j + i - (m + k * l : ℕ) : ℤ) = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * t + 1)).1 (by simpa [sub_eq_zero] using e)) (by omega)
    simpa using inside j u (by omega) (by omega)
  have := Nat.succ_mul i l ▸ Nat.mul_le_mul_right l (mem_range.1 q)
  rw [← sum_product']
  refine sum_le_sum_of_injOn (fun x : ℕ × ℕ => (x.1 + i * l, (x.2 + (i * l : ℕ) : ZMod (2 * t + 1)))) (fun x a y b q => ?_)
    (image_subset_iff.2 fun x a => by simp at a ⊢; omega) (fun _ _ => le_rfl) fun _ _ _ => bot_le
  simp only [Prod.mk.injEq, add_left_inj, ZMod.natCast_eq_natCast_iff] at q
  exact Prod.ext q.1 (q.2.eq_of_lt_of_lt (by simp at a; omega) (by simp at b; omega))

end Scene

theorem Rules.exists_lt {sec : ℝ → L → Prop} (rules : Rules sec A b) (h : IsGraded A) (dense : Fractions fun s => ∃ q, sec q s) (unit : ∃ σ ∈ A 1 0, IsUnit σ) (u : IsUnit b)
    (deg : b ∈ A 0 1) (secs : ∀ q s, sec q s → ∃ (k a a' : ℕ) (c : L), 0 < k ∧ a ≤ k * q ∧ IsPow s k c ∧ s ∈ A 0 a' ∧ c ∈ A 0 a) {t n η : ℕ → ℕ} {C : ℕ}
    (S : ∀ k, Scene V G A (t k)) (grow : Tendsto η atTop atTop) (range : ∀ k, n k + 3 * η k ≤ t k ∧ t k < C * η k)
    (thin : ∀ a, Tendsto (fun k => (G ((S k).W (t k - a)) ⊥ / G ((S k).W (t k)) ⊥).toReal) atTop (𝓝 1)) {c : ℕ → L} (pow : ∀ k, IsPow b (n k) (c k)) {M : ℕ → Submodule Λ V}
    (inside : ∀ k j s, n k ≤ j + 4 * η k → j + s ≤ n k + 3 * η k → (S k).X j s ≤ M k) {ε : ℝ} (pos : 0 < ε) :
    ∃ k, G (((S k).X 0 0).map ((S k).ρ (c k))) (M k) < .ofReal ε * G ((S k).W (t k)) ⊥ := by
  by_contra! bad
  choose R norm spec using fun k => (S k).exists_grid h (2 * t k)
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt pos (2 * C * C)
  have moves {j a s} (m : s ∈ A j a) : Moves R j (j + a) s := fun g p k => (spec k g s (p.symm.apply k).symm).1 j a m
  have moves₀ {a s} (m : s ∈ A 0 a) : Moves R 0 a s := by simpa using moves m
  refine rules.false_of_grids dense unit u δ0 (⊤ : Filter Unit) (fun _ => R) (tendsto_atTop_mono (fun k => by linarith [range k]) grow)
    (fun _ a => (thin a).congr fun k => (norm k _ (Nat.sub_le ..)).symm) (fun q s m => ?_) (fun _ _ _ m => .of_forall fun _ => ⟨moves₀ (h.forget m), moves m⟩)
    (.of_forall fun _ => moves₀ deg) (.of_forall fun _ l => ?_)
  · exact let ⟨k, a, _, c, z, l, p, x, y⟩ := secs q s m; ⟨k, a, c, z, l, p, .of_forall fun _ => ⟨(moves₀ x).mem, moves₀ y⟩⟩
  have p := isPow_tensorPower default l b
  have m : standardTensorPower default l b ∈ A 0 l := by simpa using h.pow deg p
  refine ⟨_, p, moves₀ m, (grow.eventually_gt_atTop l).mono fun k big g μ a r => ?_⟩
  have e0 : 0 ≤ (R k).excess l μ := by unfold Grid.excess; positivity
  obtain rfl | l0 := l.eq_zero_or_pos
  · simpa
  have e := Nat.div_add_mod' (n k) l
  have key := (S k).mul_le_loss h (η := η k) deg p (e.symm ▸ pow k) ((Nat.mod_lt _ l0).trans big).le (e.symm ▸ (range k).1) (e.symm ▸ inside k)
  grw [← bad k, (spec k g _ a).2 l μ m r, ← mul_assoc, ← mul_assoc] at key
  have key := ENNReal.toReal_mono (by finiteness) ((ENNReal.mul_le_mul_iff_left (S k).pos (S k).finite).1 key)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at key
  rw [ENNReal.toReal_ofReal pos.le, ENNReal.toReal_ofReal (by positivity)] at key
  obtain ⟨x, y, z⟩ : ((n k / l : ℕ) * l : ℝ) ≤ C * η k ∧ ((2 * t k : ℕ) + 1 : ℝ) ≤ 2 * (C * η k) ∧ (0 : ℝ) < C * η k := by have := range k; norm_cast; omega
  refine le_of_mul_le_mul_left ?_ (show 0 < 2 * (C * η k : ℝ) ^ 2 by positivity)
  calc _ = l * (η k * η k * (2 * C * C * δ)) := by ring
    _ ≤ _ := by grw [small, key, ← mul_assoc, mul_comm (l : ℝ), x, y]; exact le_of_eq (by ring)

end FormsAsCovers.Blur.Skoda
