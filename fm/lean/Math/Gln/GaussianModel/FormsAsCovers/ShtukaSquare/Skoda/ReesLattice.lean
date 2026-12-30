import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.FlagLatticeLimit

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open GaussianFoundations.Laurent QuaternionForms Grand.Place Filter Topology Finset

section Bands
variable {K ι : Type} [OpField K] [Fintype ι] [DecidableEq ι] {E : ι → ι → K} {c d : ι → K} {k k' : ι} {x : K}

structure MatrixUnits (E : ι → ι → K) : Prop where
  mul (i j k l : ι) : E i j * E k l = if j = k then E i l else 0
  sum : ∑ i, E i i = 1
  rank (i j : ι) : ‖E i j‖ = (Fintype.card ι : ℝ)⁻¹

theorem exists_matrixUnits (K ι : Type) [OpField K] [Fintype ι] [DecidableEq ι] [Nonempty ι] {γ : Type} [MulAction 𝔖 γ] [Nominal γ] (z : γ) :
    ∃ E : ι → ι → K, MatrixUnits E ∧ z ⫫ E := by
  obtain ⟨E, a, b, c⟩ := exists_matrix_units (R := K) ι
  obtain ⟨g, p⟩ := exists_apart_copy E z
  refine ⟨g • E, ⟨fun i j k l => ?_, by simp [← smul_sum, b], by simpa⟩, p.symm⟩
  simp only [Pi.smul_apply, ← smul_mul', a]; split <;> simp

variable [AddCommGroup ι]

def diagonalSum (E : ι → ι → K) (k : ι) (d : ι → K) : K := ∑ m, d m * E (m + k) m

namespace MatrixUnits
variable (h : MatrixUnits E)
include h

theorem band_const (x : K) : diagonalSum E 0 (fun _ => x) = x := by simp [diagonalSum, ← mul_sum, h.sum]

theorem band_mul_band (p : ∀ m, c m ⫫ E) : diagonalSum E k d * diagonalSum E k' c = diagonalSum E (k' + k) fun m => d (m + k') * c m := by
  rw [diagonalSum, diagonalSum, sum_mul_sum, sum_comm]
  refine sum_congr rfl fun m _ => ?_
  simp [fun i j => (((p m).symm.apply i).apply j).commute.mul_mul_mul_comm, h.mul, add_assoc]

theorem band_zero_dvd_band (i : ∀ m, d m * d m = d m) (p : ∀ m, c m ⫫ E) (l : ∀ m, d (m + k) ∣ c m) : diagonalSum E 0 d ∣ diagonalSum E k c := ⟨diagonalSum E k c, by
  rw [h.band_mul_band p, add_zero]
  exact congrArg _ (funext fun m => by obtain ⟨y, e⟩ := l m; rw [e, ← mul_assoc, i])⟩

theorem rank_band_eq_average (p : ∀ m, c m ⫫ E) : ‖diagonalSum E k c‖ = (∑ m, ‖c m‖) / Fintype.card ι := by
  have q (m i j) := ((p m).symm.apply i).apply j
  unfold diagonalSum
  induction (univ : Finset ι) using Finset.cons_induction with
  | empty => simp
  | cons m s n ih =>
    rw [sum_cons, sum_cons, rank_add_of_blocks (e := E (m + k) (m + k)) (f := E m m), ih, (q ..).symm.rank_mul, h.rank, add_div, div_eq_mul_inv ‖c m‖]
    all_goals simp [mul_sum, sum_mul, mul_assoc, fun m i j => (q m i j).commute.left_comm, h.mul, n]

end MatrixUnits
end Bands

variable {L : Type} [CField L] {b b' : L} {g : 𝔖} {a a' k : ℕ}

variable (L) in
structure Grid (t N : ℕ) extends Level L t where
  f : ZMod (N + 1) → ℕ → K
  f_idem (m s) : f m s * f m s = f m s
  f_chain (m) : Grand.Place.IsChain t (f m)
  le (m s) : e s ∣ f m s
  up (m s) : f (m + 1) (s + 2) ∣ f m s
  down (m s) : f (m + -1) (s + 2) ∣ f m s
  fixed {g : 𝔖} : g • frame = frame → ∀ m s, g • f m s = f m s

namespace Grid
variable {t N : ℕ} (G : Grid L t N)

structure Moves (k a : ℕ) (b : L) (μ : G.K) : Prop where
  rep : G.Rep a b μ
  dvd (m s) : G.f (m + k) (s + a) ∣ μ * G.f m s

def excess (l : ℕ) (μ : G.K) : ℝ := ∑ s ∈ range (t - l), (∑ m, ‖(1 - G.f (m + l) (s + l)) * (μ * G.f m s)‖) / (N + 1)

namespace Moves
variable {G} {μ μ' : G.K}

theorem of (r : G.Rep a b μ) (h : ∀ m s, s + a ≤ t → ∃ y, G.Rel b (G.f m s) y ∧ G.f (m + k) (s + a) ∣ y) : G.Moves k a b μ :=
  ⟨r, fun m s => (le_total (s + a) t).elim (fun l => let ⟨_, q, d⟩ := h m s l; G.eq q (r.rel' l (G.le m s)) ▸ d) ((G.f_chain _).dvd_all · _)⟩

theorem congr (h : G.Moves k a b μ) (r : G.Rep a b μ') : G.Moves k a b μ' := of r fun m s l => ⟨_, h.rep.rel' l (G.le m s), h.dvd m s⟩

theorem dvd' (h : G.Moves k a b μ) (l : a ≤ a') (m s) : G.f (m + k) (s + a') ∣ μ * G.f m s := ((G.f_chain _).dvd (by omega)).trans (h.dvd m s)

protected theorem one : G.Moves 0 0 1 1 := ⟨.one, by simp⟩

protected theorem neg (h : G.Moves k a b μ) : G.Moves k a (-b) (-μ) := ⟨by simpa using (Level.Rep.one.sub .one).sub h.rep, by simpa using h.dvd⟩

protected theorem add (h : G.Moves k a b μ) (j : G.Moves k a' b' μ') : G.Moves k (a + a') (b + b') (μ + μ') :=
  ⟨h.rep.add j.rep, fun m s => add_mul μ μ' _ ▸ dvd_add (h.dvd' (by omega) m s) (j.dvd' (by omega) m s)⟩

protected theorem mul (h : G.Moves 0 a b μ) (j : G.Moves 0 a' b' μ') : G.Moves 0 (a' + a) (b * b') (μ * μ') :=
  ⟨h.rep.mul j.rep, fun m s => by simpa [add_assoc, mul_assoc] using (h.dvd _ _).trans (mul_dvd_mul_left μ (j.dvd m s))⟩

protected theorem smul (h : G.Moves k a b μ) (f : g • G.frame = G.frame) : G.Moves k a (g • b) (g • μ) :=
  ⟨h.rep.smul f, fun m s => by simpa [G.fixed f] using map_dvd (MulSemiringAction.toRingHom 𝔖 G.K g) (h.dvd m s)⟩

theorem exists_fresh {γ : Type} [MulAction 𝔖 γ] {z : γ} (h : G.Moves k a b μ) (p : b ⫫ z) (q : G.frame ⫫ z) :
    ∃ g : 𝔖, G.Moves k a b (g • μ) ∧ g • μ ⫫ z :=
  ((prod_apart.2 ⟨p, q⟩).exists_copy μ).imp fun g ⟨e, o⟩ => ⟨by simpa only [show g • b = b from congrArg Prod.fst e] using h.smul (congrArg Prod.snd e), o⟩

theorem exists_const (h : b ∈ consts L) (p : b ⫫ G.frame) : ∃ μ, G.Moves 0 0 b μ := by
  obtain ⟨μ, r⟩ := G.exists_const h p
  obtain ⟨ν, q, -, e⟩ := G.const h p
  exact ⟨μ, of r fun m s _ => ⟨ν * G.f m s, by simpa using G.right e (G.f m s), by simp [← (q.symm.of fun _ f => G.fixed f m s).commute.eq]⟩⟩

end Moves
end Grid

variable {t N : ℕ → ℕ} (G : ∀ n, Grid L (t n) (N n))

def gridFrames (n : ℕ) : Frame := (G n).frame

def Moves (k a : ℕ) (b : L) : Prop := ∀ g : 𝔖, g • b ⫫ gridFrames G → ∀ n, ∃ μ, (G n).Moves k a (g • b) μ

variable {G} in
theorem Moves.of (p : g • b ⫫ gridFrames G) (h : ∀ n, ∃ μ, (G n).Moves k a (g • b) μ) : Moves G k a b := fun g' q n => by
  obtain ⟨j, e, f⟩ := p.exists_glue (g := g' * g⁻¹) (h := 1) (by simpa [mul_smul])
  obtain ⟨μ, r⟩ := h n
  exact ⟨j • μ, by simpa [e, mul_smul] using r.smul (g := j) (by simpa [gridFrames] using congrFun f n)⟩

variable {G} in
theorem Moves.smul (h : Moves G k a b) (g : 𝔖) : Moves G k a (g • b) := fun j => by simpa only [mul_smul] using h (j * g)

def ring : CSubring L where
  carrier := {b | ∃ a, Moves G 0 a b}
  const_le _ h := ⟨0, fun g p n => Grid.Moves.exists_const (CField.smul_const g h) (p.symm.apply n).symm⟩
  one_mem' := ⟨0, fun g _ n => ⟨1, by simpa using .one⟩⟩
  zero_mem' := ⟨0, fun g p n => Grid.Moves.exists_const (by simp) (p.symm.apply n).symm⟩
  neg_mem' {b} := fun ⟨a, h⟩ => ⟨a, fun g p n => let ⟨μ, r⟩ := h g (by simpa using p.neg) n; ⟨-μ, by simpa using r.neg⟩⟩
  add_mem' {b c} := fun ⟨a, h⟩ ⟨a', k⟩ => by
    obtain ⟨g, p⟩ := exists_apart_copy (b, c) (gridFrames G)
    obtain ⟨p, q⟩ := prod_apart.1 p
    exact ⟨a + a', .of (g := g) (smul_add g b c ▸ p.add q) fun n => ⟨_, smul_add g b c ▸ (h g p n).choose_spec.add (k g q n).choose_spec⟩⟩
  mul_mem' {b c} := fun ⟨a, h⟩ ⟨a', k⟩ => by
    obtain ⟨g, p⟩ := exists_apart_copy (b, c) (gridFrames G)
    obtain ⟨p, q⟩ := prod_apart.1 p
    exact ⟨a' + a, .of (g := g) (smul_mul' g b c ▸ p.mul q) fun n => ⟨_, smul_mul' g b c ▸ (h g p n).choose_spec.mul (k g q n).choose_spec⟩⟩
  smul_mem' g _ := fun ⟨a, h⟩ => ⟨a, h.smul g⟩

theorem exists_rotation (long : Tendsto t atTop atTop) (thin : ∀ a, Tendsto (fun n => ‖(G n).e (t n - a)‖) atTop (𝓝 1)) :
    ∃ (M : Grand.Place.Filtered (ring G)) (ζ : M.E), Within (-2) 2 ζ ∧ ∀ b : (ring G).Ty, Commute (M.act b) ζ ∧
      (∀ k a, Moves G k a b → (-a : ℝ) ≤ v (ζ ^ k * M.act b)) ∧ ∀ l r, Moves G 0 l b →
      (∀ᶠ n in atTop, ∀ (g : 𝔖) μ, g • (b : L) ⫫ (G n).frame → (G n).Rep l (g • b) μ → r ≤ (G n).excess l μ) → .ofReal r ≤ poleAt (-l) (ζ ^ l * M.act b) := by
  choose E U away using fun n => exists_matrixUnits (G n).K (ZMod (N n + 1)) (G n).frame
  have off (n m s) : (G n).f m s ⫫ E n := (away n).of fun _ f => (G n).fixed f m s
  let e (n s) := diagonalSum (E n) 0 ((G n).f · s)
  obtain ⟨Λ⟩ := nonempty_limit (t := t) (e := e)
    (fun n => ⟨fun s => (U n).band_zero_dvd_band ((G n).f_idem · _) (off n · s) fun m => by simpa using ((G n).f_chain m).step s, by
      simp [e, fun m => ((G n).f_chain m).top.mul_eq_left.1 ((G n).f_idem m _), (U n).band_const]⟩)
    fun n s => by simp [e, (U n).band_mul_band (off n · s), (G n).f_idem]
  have bands {n k a μ} (p : μ ⫫ E n) (h : ∀ m s, (G n).f (m + k) (s + a) ∣ μ * (G n).f m s) : Shifts (e n) a (diagonalSum (E n) k fun _ => μ) := fun s => by
    simp only [e, (U n).band_mul_band (off n · s), zero_add]
    exact (U n).band_zero_dvd_band ((G n).f_idem · _) (fun m => p.mul (off n m s)) (h · s)
  let z (n) := diagonalSum (E n) 1 fun _ => 1
  have turn (n) : Shifts (e n) 2 (z n) := bands one_apart (by simpa using (G n).up)
  have pow {n μ} (p : μ ⫫ E n) (k : ℕ) : z n ^ k * μ = diagonalSum (E n) k fun _ => μ := by
    induction k with
    | zero => simp [(U n).band_const]
    | succ k ih => simp [pow_succ', mul_assoc, ih, z, (U n).band_mul_band fun _ => p]
  let Good (k a : ℕ) (b : L) (μ : ∀ n, (G n).K) := ∀ n, (G n).Moves k a b (μ n) ∧ μ n ⫫ E n
  have shift' {k a b μ} (r : Good k a b μ) (n) : Shifts (e n) a ((z ^ k * μ) n) := (congrArg _ (pow (r n).2 k)).mpr (bands (r n).2 (r n).1.dvd)
  have shift {a b μ} (r : Good 0 a b μ) (n) : Shifts (e n) a (μ n) := by simpa using shift' r n
  have maps {a b μ} (r : Good 0 a b μ) (k : ℕ) : Λ.map (z ^ k * μ) = Λ.map z ^ k * Λ.map μ := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ', mul_assoc, mul_assoc, Λ.mul (m' := z ^ k * μ) turn fun n => ((turn n).pow k).mul (shift r n), ih]
  have thin' (a) : Tendsto (fun n => 1 - ‖(G n).e (t n - a)‖) atTop (𝓝 0) := by simpa using (thin a).const_sub 1
  have near {a a' b} {μ μ' : ∀ n, (G n).K} (r : ∀ n, (G n).Rep a b (μ n)) (r' : ∀ n, (G n).Rep a' b (μ' n)) : Tendsto (fun n => ‖μ n - μ' n‖) atTop (𝓝 0) :=
    squeeze_zero' (by simp) ((long.eventually_ge_atTop (a + a')).mono fun n l => by simpa using ((r n).sub (r' n)).rank_le (by simp) l) (thin' (a + a'))
  have (b : L) : ∃ x, ∀ {a μ}, Good 0 a b μ → x = Λ.map μ := by
    by_cases h : ∃ a μ, Good 0 a b μ
    · exact let ⟨a, μ, r⟩ := h; ⟨Λ.map μ, fun r' => Λ.near (shift r') (near (r' · |>.1.rep) (r · |>.1.rep))⟩
    · exact ⟨0, fun r => absurd ⟨_, _, r⟩ h⟩
  choose F hF using this
  have fresh {k a b} {μ : ∀ n, (G n).K} (p : b ⫫ (gridFrames G, E, Λ.frame)) (r : ∀ n, (G n).Moves k a b (μ n)) : ∃ g : ℕ → 𝔖, Good k a b fun n => g n • μ n :=
    Classical.skolem.1 fun n => (r n).exists_fresh ((apart_prod.1 (apart_prod.1 p).2).1.symm.apart_apply_dependent n).symm (away n)
  have rep {k a b} (p : b ⫫ (gridFrames G, E, Λ.frame)) (h : Moves G k a b) : ∃ μ, Good k a b μ := by
    choose μ r using show ∀ n, ∃ μ, (G n).Moves k a b μ by simpa using h 1 (by simpa using (apart_prod.1 p).1)
    exact ⟨_, (fresh p r).choose_spec⟩
  have mem (b : (ring G).Ty) (p : b ⫫ (gridFrames G, E, Λ.frame)) : ∃ a μ, Good 0 a b μ := b.mem.imp fun _ => rep (CSubring.Ty.coe_apart p)
  obtain ⟨τ, -, one, -, copy⟩ := Act.exists_of_partial (fun b : (ring G).Ty => F b) (w := (gridFrames G, E, Λ.frame)) (z := ()) apart_unit
    (fun g f b p => by
      obtain ⟨a, μ, r⟩ := mem b p
      simp only [Prod.smul_mk, Prod.mk.injEq] at f
      rw [CSubring.Ty.coe_smul, hF _ r, ← Λ.smul f.2.2]
      exact hF _ fun n => ⟨(r n).1.smul (congrFun f.1 n), congrFun f.2.1 n ▸ (r n).2.smul g⟩)
    (fun b b' p q => by
      obtain ⟨a, μ, r⟩ := mem b p
      obtain ⟨a', μ', r'⟩ := mem b' q
      rw [CSubring.Ty.coe_add, hF _ r, hF _ r', ← Λ.add (shift r) (shift r')]
      exact hF _ fun n => ⟨(r n).1.add (r' n).1, (r n).2.add (r' n).2⟩)
    (fun b b' p q => by
      obtain ⟨a, μ, r⟩ := mem b p
      obtain ⟨a', μ', r'⟩ := mem b' q
      rw [CSubring.Ty.coe_mul, hF _ r, hF _ r', ← Λ.mul (shift r) (shift r')]
      exact hF _ fun n => ⟨(r n).1.mul (r' n).1, (r n).2.mul (r' n).2⟩)
  replace copy (b : (ring G).Ty) : ∃ g : 𝔖, g • (b : L) ⫫ (gridFrames G, E, Λ.frame) ∧ ∀ {a μ}, Good 0 a (g • b) μ → τ b = Λ.map μ :=
    (copy b).imp fun g h => ⟨CSubring.Ty.coe_apart (c := g • b) h.1, fun r => h.2.trans (hF _ r)⟩
  have bound {k a} {b : (ring G).Ty} (h : Moves G k a b) : (-a : ℝ) ≤ v (Λ.map z ^ k * τ b) := by
    obtain ⟨g, p, e⟩ := copy b
    obtain ⟨μ, r⟩ := rep p (b.mem.choose_spec.smul g)
    obtain ⟨μ', r'⟩ := rep p (h.smul g)
    rw [e r, ← maps r, Λ.near (shift' r') (squeeze_zero (by simp) (fun n => ?_) (near (r' · |>.1.rep) (r · |>.1.rep)))]
    · exact Λ.le_v (shift' r')
    · simpa [← mul_sub] using rank_mul_le_right ..
  have bound₀ {a} {b : (ring G).Ty} (h : Moves G 0 a b) : (-a : ℝ) ≤ v (τ b) := by simpa using bound h
  have : τ.Unital := ⟨by rw [one, ← Λ.one]; exact hF _ fun n => ⟨.one, one_apart⟩⟩
  have stage {b : L} (p : b ⫫ (gridFrames G, E, Λ.frame)) (n) : b ⫫ (G n).frame := ((apart_prod.1 p).1.symm.apply n).symm
  refine ⟨⟨_, τ, fun b => b.mem.imp fun a h g => bound₀ (h.smul g), fun c => ?_, fun b => ?_, fun {b} u => ?_⟩, Λ.map z, ?_, fun b => ⟨?_, fun _ _ => bound, fun l s h k => ?_⟩⟩
  · simpa using bound₀ (a := 0) (b := (ring G).ofConst c) fun g p n => Grid.Moves.exists_const (CField.smul_const g c.mem) (p.symm.apply n).symm
  pick_goal 3
  · have back (n) : Shifts (e n) 2 (diagonalSum (E n) (-1) fun _ => 1) := bands one_apart (by simpa using (G n).down)
    refine within_of_mul_eq_one ((Λ.mul turn back).symm.trans (.trans (congrArg _ (funext fun n => ?_)) Λ.one)) (Λ.le_v turn) (Λ.le_v back)
    simp [z, (U n).band_mul_band fun _ => one_apart, (U n).band_const]
  all_goals obtain ⟨g, p, i⟩ := copy b; obtain ⟨a, m⟩ := b.mem; obtain ⟨μ, r⟩ := rep p (m.smul g)
  · refine i r ▸ le_of_forall_pos_le_add fun ε q => Λ.rank_le ?_
    filter_upwards [long.eventually_ge_atTop a, (thin' a).eventually_le_const q] with n l k
    grw [(r n).1.rep.rank_le (stage p n) l, k, rank_smul]
  · choose μ' un r' using fun n => (r n).1.rep.exists_unit (stage p n) (isUnit_copy_iff.2 u)
    obtain ⟨j, r'⟩ := fresh p fun n => (r n).1.congr (r' n)
    exact i r' ▸ Λ.len_le (shift r') fun n => isUnit_copy_iff.2 (un n)
  · change τ b * _ = _ * τ b
    rw [i r, ← Λ.mul (shift r) turn, ← Λ.mul turn (shift r)]
    exact congrArg _ (funext fun n => Commute.sum_right _ _ _ fun m _ => by simpa using (((r n).2.symm.apply _).apply _).commute.symm)
  · obtain ⟨μ, r⟩ := rep p (h.smul g)
    change _ ≤ poleAt _ (_ * τ b)
    rw [i r, ← maps r]
    refine Λ.le_poleAt (fun n => ((turn n).pow l).mul (shift r n)) (k.mono fun n k => (k g _ (stage p n) (r n).1.rep).trans_eq (sum_congr rfl fun s _ => ?_))
    have c : 1 - e n (s + l) = diagonalSum (E n) 0 fun m => 1 - (G n).f m (s + l) := by simp [e, diagonalSum, sub_mul, (U n).sum]
    have o (m) := (r n).2.mul (off n m s)
    rw [c, Pi.mul_apply, Pi.pow_apply, pow (r n).2, (U n).band_mul_band (off n · s), (U n).band_mul_band o, (U n).rank_band_eq_average fun m => (one_apart.sub (off ..)).mul (o m)]
    simp

end FormsAsCovers.Blur.Skoda
