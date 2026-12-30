import Mathlib

noncomputable section
namespace ShtukaTheory.Abelian.Radius
open PowerSeries Finset Filter Topology

variable {R : Type} [CommRing R] {v : AbsoluteValue R ℝ} {ρ a b c : ℝ} {f g : R⟦X⟧} {K m : ℕ}

def nm (v : AbsoluteValue R ℝ) (ρ : ℝ) (f : R⟦X⟧) (m : ℕ) : ℝ := v (coeff m f) * ρ ^ m

def InitialTermsLe (v : AbsoluteValue R ℝ) (ρ : ℝ) (K : ℕ) (a : ℝ) (f : R⟦X⟧) : Prop := ∀ m < K, nm v ρ f m ≤ a

structure Ok (v : AbsoluteValue R ℝ) (ρ : ℝ) : Prop where
  ultra : IsNonarchimedean v
  pos : 0 < ρ

theorem InitialTermsLe.mono (h : InitialTermsLe v ρ K a f) (le : a ≤ b) : InitialTermsLe v ρ K b f := fun m hm => (h m hm).trans le

@[simp] theorem nm_neg : nm v ρ (-f) m = nm v ρ f m := by simp [nm]

@[simp] theorem nm_zero : nm v ρ 0 m = 0 := by simp [nm]

theorem gaussTerm_C_mul (r : R) : nm v ρ (C r * f) m = v r * nm v ρ f m := by simp [nm, mul_assoc]

theorem nm_C_le (r : R) : nm v ρ (C r) m ≤ v r := by
  rw [nm, coeff_C]; split_ifs with h <;> simp [h]

theorem nm_one_le₂ [Nontrivial R] : nm v ρ 1 m ≤ 1 := by simpa using nm_C_le (v := v) (ρ := ρ) (m := m) 1

namespace Ok
variable (o : Ok v ρ)
include o

theorem nonneg (f : R⟦X⟧) (m) : 0 ≤ nm v ρ f m := mul_nonneg (v.nonneg _) (pow_nonneg o.pos.le _)

theorem add (h : nm v ρ f m ≤ a) (k : nm v ρ g m ≤ a) : nm v ρ (f + g) m ≤ a := by
  have p := pow_nonneg o.pos.le m
  rw [nm, map_add]
  exact (mul_le_mul_of_nonneg_right (o.ultra _ _) p).trans (by rw [max_mul_of_nonneg _ _ p]; exact max_le h k)

theorem sub (h : nm v ρ f m ≤ a) (k : nm v ρ g m ≤ a) : nm v ρ (f - g) m ≤ a := by
  rw [sub_eq_add_neg]; exact o.add h (by simpa)

theorem sum {ι : Type} {s : Finset ι} {f : ι → R⟦X⟧} (ha : 0 ≤ a) (h : ∀ i ∈ s, nm v ρ (f i) m ≤ a) :
    nm v ρ (∑ i ∈ s, f i) m ≤ a :=
  sum_induction f (nm v ρ · m ≤ a) (fun _ _ => o.add) (by simpa) h

omit o in
theorem term {i : ℕ × ℕ} (h : i ∈ antidiagonal m) :
    v (coeff i.1 f * coeff i.2 g) * ρ ^ m = nm v ρ f i.1 * nm v ρ g i.2 := by
  rw [← mem_antidiagonal.1 h, nm, nm, map_mul]; ring

theorem mul (h : ∀ i j, i + j = m → nm v ρ f i * nm v ρ g j ≤ c) : nm v ρ (f * g) m ≤ c := by
  rw [nm, coeff_mul, ← le_div_iff₀ (pow_pos o.pos _)]
  refine sum_induction_nonempty _ (v · ≤ c / ρ ^ m) (fun _ _ x y => (o.ultra _ _).trans (max_le x y))
    ⟨(0, m), by simp⟩ fun i hi => ?_
  rw [le_div_iff₀ (pow_pos o.pos _), term hi]
  exact h _ _ (mem_antidiagonal.1 hi)

theorem le_mul (hf : InitialTermsLe v ρ K a f) (hg : InitialTermsLe v ρ K b g) : InitialTermsLe v ρ K (a * b) (f * g) := fun m hm =>
  o.mul fun i j e => mul_le_mul (hf i (by omega)) (hg j (by omega)) (o.nonneg _ _) ((o.nonneg _ _).trans (hf m hm))

theorem le_mul_succ (hb : 0 ≤ b) (z : constantCoeff f = 0) (hf : InitialTermsLe v ρ (K + 1) a f) (hg : InitialTermsLe v ρ K b g) :
    InitialTermsLe v ρ (K + 1) (a * b) (f * g) := fun m hm => o.mul fun i j e => by
  have ha := (o.nonneg _ _).trans (hf m hm)
  by_cases h : i = 0
  · simpa [h, nm, z] using mul_nonneg ha hb
  · exact mul_le_mul (hf i (by omega)) (hg j (by omega)) (o.nonneg _ _) ha

theorem le_mul_both (ha : 0 ≤ a) (z : constantCoeff f = 0) (z' : constantCoeff g = 0) (hf : InitialTermsLe v ρ K a f)
    (hg : InitialTermsLe v ρ K a g) : InitialTermsLe v ρ (K + 1) (a * a) (f * g) := fun m hm => o.mul fun i j e => by
  by_cases h : i = 0
  · simpa [h, nm, z] using mul_nonneg ha ha
  by_cases h' : j = 0
  · simpa [h', nm, z'] using mul_nonneg ha ha
  exact mul_le_mul (hf i (by omega)) (hg j (by omega)) (o.nonneg _ _) ha

variable [Nontrivial R]

theorem natCast (n : ℕ) : v n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact (o.ultra _ _).trans (max_le ih (by simp))

def ball (K : ℕ) : Subring R⟦X⟧ where
  carrier := {f | InitialTermsLe v ρ K 1 f}
  zero_mem' m _ := by simp
  one_mem' _ _ := nm_one_le₂
  add_mem' h k m hm := o.add (h m hm) (k m hm)
  mul_mem' h k := (o.le_mul h k).mono (by simp)
  neg_mem' h m hm := by simpa using h m hm

theorem le_eval₂ {S ι : Type} [CommRing S] (φ : S →+* R) (G : MvPolynomial ι S) {y : ι → R⟦X⟧} (hb : 0 ≤ b)
    (hy : ∀ i, InitialTermsLe v ρ K 1 (y i)) (h : ∀ d ∈ G.support, v (φ (G.coeff d)) ≤ b) :
    InitialTermsLe v ρ K b (G.eval₂ (C.comp φ) y) := fun m hm => by
  rw [MvPolynomial.eval₂_eq]
  refine o.sum hb fun d hd => ?_
  rw [RingHom.comp_apply, gaussTerm_C_mul]
  exact (mul_le_of_le_one_right (v.nonneg _)
    ((o.ball K).prod_mem (fun i _ => (o.ball K).pow_mem (hy i) _) m hm)).trans (h d hd)

theorem inv (z : constantCoeff g = 1) (hg : ∀ m, nm v ρ g m ≤ 1) (e : g * f = 1) (m) : nm v ρ f m ≤ 1 := by
  suffices ∀ K, InitialTermsLe v ρ K 1 f from this _ m m.lt_succ_self
  intro K
  induction K with
  | zero => intro m h; omega
  | succ K ih =>
    intro m hm
    rw [show f = 1 + (1 - g) * f by linear_combination e]
    exact o.add nm_one_le₂ ((o.le_mul_succ zero_le_one (by simp [z]) (fun m _ => o.sub nm_one_le₂ (hg m)) ih m hm).trans (by simp))

theorem root {N : ℕ} (hN : (N : R) ≠ 0) (z : constantCoeff f = 1) (h : ∀ m, nm v ρ (f ^ N) m ≤ 1) (m) :
    nm v (ρ * (v N * v N)) f m ≤ 1 := by
  have pos := v.pos hN
  have le := o.natCast N
  have o' : Ok v (ρ * (v N * v N)) := ⟨o.ultra, by have := o.pos; positivity⟩
  obtain ⟨y, rfl⟩ : ∃ y, f = 1 + y := ⟨f - 1, by ring⟩
  have y0 : constantCoeff y = 0 := by simpa using z
  suffices ∀ K, InitialTermsLe v (ρ * (v N * v N)) K (v N) y from o'.add nm_one_le₂ ((this _ m m.lt_succ_self).trans le)
  intro K
  induction K with
  | zero => intro m h; omega
  | succ K ih =>
    have hy : y ∈ o'.ball K := ih.mono le
    have (n : ℕ) : ∃ Q ∈ o'.ball K, (1 + y) ^ n = 1 + n * y + y * y * Q := by
      induction n with
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | succ n k =>
        obtain ⟨Q, hQ, e⟩ := k
        exact ⟨n + Q + y * Q, add_mem (add_mem (natCast_mem _ n) hQ) (mul_mem hy hQ), by
          rw [pow_succ, e]; push_cast; ring⟩
    obtain ⟨Q, hQ, e⟩ := this N
    intro m hm
    refine le_of_mul_le_mul_left ?_ pos
    rw [← gaussTerm_C_mul, show C (N : R) * y = (1 + y) ^ N - 1 - y * y * Q by rw [e, map_natCast]; ring]
    refine o'.sub ?_ ((o'.le_mul_succ zero_le_one (by simp [y0]) (o'.le_mul_both pos.le y0 y0 ih ih) hQ m hm).trans (by simp))
    by_cases m0 : m = 0
    · simp [m0, nm, y0, mul_self_nonneg]
    rw [nm, map_sub, coeff_one, if_neg m0, sub_zero, mul_pow, ← mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) (h m)).trans (pow_le_of_le_one (by positivity) (by nlinarith) m0)

def bounded : Subring R⟦X⟧ where
  carrier := {f | ∃ M, ∀ m, nm v ρ f m ≤ M}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, fun _ => nm_one_le₂⟩
  add_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨max a b, fun m => o.add (le_max_of_le_left (h m)) (le_max_of_le_right (k m))⟩
  mul_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a * b, fun m => o.le_mul (fun m _ => h m) (fun m _ => k m) m m.lt_succ_self⟩
  neg_mem' := fun ⟨a, h⟩ => ⟨a, by simpa⟩

theorem le_iSup (h : f ∈ o.bounded) (m) : nm v ρ f m ≤ ⨆ m, nm v ρ f m :=
  let ⟨M, k⟩ := h; le_ciSup ⟨M, Set.forall_mem_range.2 k⟩ m

omit o [Nontrivial R] in
theorem gaussTerm_radius_mul (θ : ℝ) : nm v (ρ * θ) f m = nm v ρ f m * θ ^ m := by simp [nm, mul_pow, mul_assoc]

theorem exists_first (h : f ∈ o.bounded) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (pos : 0 < nm v (ρ * θ) f m) :
    ∃ i, (∀ j, nm v (ρ * θ) f j ≤ nm v (ρ * θ) f i) ∧ ∀ j < i, nm v (ρ * θ) f j < nm v (ρ * θ) f i := by
  classical
  obtain ⟨M, k⟩ := h
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).const_mul M
  rw [mul_zero] at t
  have ex : ∃ i, ∀ j, nm v (ρ * θ) f j ≤ nm v (ρ * θ) f i := continuous_of_discreteTopology.exists_forall_ge' m <| by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    filter_upwards [t.eventually (ge_mem_nhds pos)] with j hj
    exact le_trans (by rw [gaussTerm_radius_mul]; gcongr; exact k j) hj
  exact ⟨Nat.find ex, Nat.find_spec ex, fun j hj => lt_of_not_ge fun le =>
    Nat.find_min ex hj fun i => (Nat.find_spec ex i).trans le⟩

theorem mul_le_iSup (hf : f ∈ o.bounded) (hg : g ∈ o.bounded) (i j) :
    nm v ρ f i * nm v ρ g j ≤ ⨆ m, nm v ρ (f * g) m := by
  have top := o.le_iSup (mul_mem hf hg)
  have t : Tendsto (fun θ => nm v (ρ * θ) f i * nm v (ρ * θ) g j) (𝓝[<] 1) (𝓝 (nm v ρ f i * nm v ρ g j)) :=
    (Continuous.tendsto' (by unfold nm; fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto t ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with θ ⟨h0, h1⟩
  have o' : Ok v (ρ * θ) := ⟨o.ultra, mul_pos o.pos h0⟩
  rcases (o'.nonneg f i).eq_or_lt with e | pf
  · rw [← e, zero_mul]; exact (o.nonneg _ 0).trans (top 0)
  rcases (o'.nonneg g j).eq_or_lt with e | pg
  · rw [← e, mul_zero]; exact (o.nonneg _ 0).trans (top 0)
  obtain ⟨k, fk, fk'⟩ := o.exists_first hf h0 h1 pf
  obtain ⟨l, gl, gl'⟩ := o.exists_first hg h0 h1 pg
  have pk := pf.trans_le (fk i)
  have pl := pg.trans_le (gl j)
  have mem : (k, l) ∈ antidiagonal (k + l) := by simp
  have pw := pow_pos o'.pos (k + l)
  have lt : v (∑ x ∈ (antidiagonal (k + l)).erase (k, l), coeff x.1 f * coeff x.2 g) < v (coeff k f * coeff l g) := by
    refine sum_induction _ (v · < v (coeff k f * coeff l g)) (fun _ _ x y => (o.ultra _ _).trans_lt (max_lt x y)) ?_
      fun x hx => ?_ <;> refine lt_of_mul_lt_mul_right ?_ pw.le <;> rw [term mem]
    · simpa using mul_pos pk pl
    obtain ⟨ne, hx⟩ := mem_erase.1 hx
    rw [term hx]
    have := mem_antidiagonal.1 hx
    rcases (by rw [Ne, Prod.ext_iff] at ne; dsimp at ne; omega : x.1 < k ∨ x.2 < l) with h | h
    · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (fk' _ h) (gl _) (o'.nonneg _ _) pl
    · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (fk _) (gl' _ h) (o'.nonneg _ _) pk
  have ge : v (coeff k f * coeff l g) ≤ v (coeff (k + l) (f * g)) := by
    have := o.ultra (coeff (k + l) (f * g)) (-∑ x ∈ (antidiagonal (k + l)).erase (k, l), coeff x.1 f * coeff x.2 g)
    rw [v.map_neg] at this
    nth_rw 1 [coeff_mul, ← add_sum_erase _ _ mem, add_neg_cancel_right] at this
    exact (le_max_iff.1 this).resolve_right lt.not_ge
  calc _ ≤ nm v (ρ * θ) f k * nm v (ρ * θ) g l := mul_le_mul (fk i) (gl j) pg.le pk.le
    _ ≤ nm v (ρ * θ) (f * g) (k + l) := by rw [← term mem, nm]; gcongr
    _ ≤ _ := by rw [gaussTerm_radius_mul]; exact (mul_le_of_le_one_right (o.nonneg _ _) (pow_le_one₀ h0.le h1.le)).trans (top _)

def gauss : AbsoluteValue o.bounded ℝ where
  toFun f := ⨆ m, nm v ρ f.1 m
  nonneg' _ := Real.iSup_nonneg (o.nonneg _)
  eq_zero' f := ⟨fun h => Subtype.ext <| PowerSeries.ext fun m => by
    simpa [nm, o.pos.ne'] using le_antisymm ((o.le_iSup f.2 m).trans_eq h) (o.nonneg _ _), fun h => by simp [h]⟩
  add_le' f g := ciSup_le fun m => o.add (le_add_of_le_of_nonneg (o.le_iSup f.2 m) (Real.iSup_nonneg (o.nonneg _)))
    (le_add_of_nonneg_of_le (Real.iSup_nonneg (o.nonneg _)) (o.le_iSup g.2 m))
  map_mul' f g := by
    refine le_antisymm (ciSup_le fun m =>
      o.le_mul (fun m _ => o.le_iSup f.2 m) (fun m _ => o.le_iSup g.2 m) m m.lt_succ_self) ?_
    rw [Real.iSup_mul_of_nonneg (Real.iSup_nonneg (o.nonneg _))]
    refine ciSup_le fun i => ?_
    rw [Real.mul_iSup_of_nonneg (o.nonneg _ _)]
    exact ciSup_le (o.mul_le_iSup f.2 g.2 i)

theorem le_gauss (f : o.bounded) (m) : nm v ρ f.1 m ≤ o.gauss f := o.le_iSup f.2 m

theorem gauss_le {f : o.bounded} (h : ∀ m, nm v ρ f.1 m ≤ a) : o.gauss f ≤ a := ciSup_le h

theorem gauss_ultra : IsNonarchimedean o.gauss := fun f g =>
  o.gauss_le fun m => o.add (le_max_of_le_left (o.le_gauss f m)) (le_max_of_le_right (o.le_gauss g m))

theorem gauss_natCast (N : ℕ) : o.gauss N = v N := by
  have e : (N : o.bounded).1 = C (N : R) := by simp
  refine le_antisymm (o.gauss_le fun m => e ▸ nm_C_le _) (le_trans ?_ (o.le_gauss _ 0))
  rw [e, nm, coeff_zero_C]; simp

theorem C_mem (r : R) : C r ∈ o.bounded := ⟨_, fun _ => nm_C_le r⟩

end Ok

def hasse (i : ℕ) (f : R⟦X⟧) : R⟦X⟧ := mk fun m => (m + i).choose i * coeff (m + i) f

@[simp] theorem hasse_zero : hasse 0 f = f := by ext; simp [hasse]

theorem derivative_hasse (i : ℕ) : derivative (hasse i f) = (i + 1) • hasse (i + 1) f := by
  ext m
  rw [map_nsmul, coeff_derivative, hasse, hasse, coeff_mk, coeff_mk, nsmul_eq_mul, show m + 1 + i = m + (i + 1) by omega]
  have := Nat.choose_succ_right_eq (m + (i + 1)) i
  rw [show m + (i + 1) - i = m + 1 by omega] at this
  have := congrArg (Nat.cast : ℕ → R) this
  push_cast at this ⊢
  linear_combination (-coeff (m + (i + 1)) f) * this

theorem Ok.gaussTerm_hasse_le [Nontrivial R] (o : Ok v ρ) (i m) : nm v ρ (hasse i f) m ≤ nm v ρ f (m + i) / ρ ^ i := by
  rw [le_div_iff₀ (pow_pos o.pos _), nm, hasse, coeff_mk, map_mul, mul_assoc, mul_assoc, ← pow_add]
  exact mul_le_of_le_one_left (o.nonneg f _) (o.natCast _)

theorem Ok.hasse_mem [Nontrivial R] (o : Ok v ρ) (i) (h : f ∈ o.bounded) : hasse i f ∈ o.bounded :=
  let ⟨M, k⟩ := h
  ⟨M / ρ ^ i, fun m => (o.gaussTerm_hasse_le i m).trans (div_le_div_of_nonneg_right (k _) (pow_nonneg o.pos.le _))⟩

theorem Ok.derivative_mem [Nontrivial R] (o : Ok v ρ) (h : f ∈ o.bounded) : derivative f ∈ o.bounded := by
  have := derivative_hasse (f := f) 0
  rw [hasse_zero, zero_add, one_smul] at this
  exact this ▸ o.hasse_mem 1 h

section Field
variable {k : Type} [Field k] [CharZero k] {v : AbsoluteValue k ℝ} {f g : k⟦X⟧}

theorem hasse_succ (i : ℕ) : hasse (i + 1) f = C ((i : k) + 1)⁻¹ * derivative (hasse i f) := by
  rw [derivative_hasse, nsmul_eq_mul, ← mul_assoc, ← map_natCast (C (R := k)), ← map_mul, Nat.cast_succ,
    inv_mul_cancel₀ (Nat.cast_add_one_ne_zero i), map_one, one_mul]

theorem hasse_mul (n : ℕ) : hasse n (f * g) = ∑ x ∈ antidiagonal n, hasse x.1 f * hasse x.2 g := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ne : ((n + 1 : ℕ) : k⟦X⟧) ≠ 0 := fun h => Nat.cast_add_one_ne_zero (R := k) n (by simpa using congrArg constantCoeff h)
    refine mul_left_cancel₀ ne ?_
    rw [← nsmul_eq_mul, ← derivative_hasse, ih, map_sum, mul_sum]
    trans ∑ x ∈ antidiagonal (n + 1), x.1 * (hasse x.1 f * hasse x.2 g) +
      ∑ x ∈ antidiagonal (n + 1), x.2 * (hasse x.1 f * hasse x.2 g)
    · rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']
      simp only [Nat.cast_zero, zero_mul, zero_add, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [Derivation.leibniz, derivative_hasse, derivative_hasse]
      simp only [smul_eq_mul, nsmul_eq_mul]; ring
    · rw [← sum_add_distrib]
      exact sum_congr rfl fun x hx => by rw [← mem_antidiagonal.1 hx]; push_cast; ring

def translate : k⟦X⟧ →* k⟦X⟧⟦X⟧ where
  toFun f := mk (hasse · f)
  map_one' := by
    ext i m
    rcases i with _ | i <;> simp [hasse, coeff_one]
  map_mul' f g := by ext1 n; simp [coeff_mul, hasse_mul]

theorem Ok.kummer (o : Ok v ρ) {N : ℕ} (hN : N ≠ 0) (hu : f ^ N ∈ o.bounded) (g0 : constantCoeff g ≠ 0)
    (h : ∀ i, hasse i f * g ∈ o.bounded) : ∃ M, ∀ m, nm v (ρ * (v N * v N)) f m ≤ M := by
  by_cases f0 : f = 0
  · exact ⟨0, by simp [f0]⟩
  let H (i) : o.bounded := ⟨_, h i⟩
  have H0 : H 0 ≠ 0 := fun e => mul_ne_zero f0 (fun e : g = 0 => g0 (by simp [e])) (by simpa [H] using congrArg Subtype.val e)
  have pos := o.gauss.pos H0
  have o' : Ok o.gauss (ρ / o.gauss (H 0)) := ⟨o.gauss_ultra, div_pos o.pos pos⟩
  let Q : o.bounded⟦X⟧ := PowerSeries.mk fun i => if i = 0 then 1 else H i * H 0 ^ (i - 1)
  have e : C f * map o.bounded.subtype Q = rescale (H 0).1 (translate f) := by
    ext1 i
    rw [coeff_C_mul, coeff_map, coeff_rescale]
    rcases i with _ | i <;> simp [Q, H, translate]
    ring
  have e' (i) : ⟨_, hu⟩ * coeff i (Q ^ N) = H 0 ^ i * ⟨_, o.hasse_mem i hu⟩ := Subtype.ext <| by
    have := congrArg (fun F => coeff i (F ^ N)) e
    rw [mul_pow, ← map_pow, ← map_pow, ← map_pow, ← map_pow, coeff_C_mul, coeff_map, coeff_rescale] at this
    exact this.trans (by simp [translate])
  have N0 : (N : o.bounded) ≠ 0 := o.gauss.pos_iff.1 (by rw [o.gauss_natCast]; exact v.pos (Nat.cast_ne_zero.2 hN))
  have key := o'.root (f := Q) N0 (by simp [Q]) fun i => by
    have pu : 0 < o.gauss ⟨_, hu⟩ := o.gauss.pos fun e => pow_ne_zero N f0 (congrArg Subtype.val e)
    have le : o.gauss ⟨_, o.hasse_mem i hu⟩ ≤ o.gauss ⟨_, hu⟩ / ρ ^ i := o.gauss_le fun m =>
      (o.gaussTerm_hasse_le i m).trans (div_le_div_of_nonneg_right (o.le_gauss ⟨_, hu⟩ _) (pow_nonneg o.pos.le _))
    rw [le_div_iff₀ (pow_pos o.pos _)] at le
    refine le_of_mul_le_mul_left ?_ pu
    rw [nm, ← mul_assoc, ← map_mul, e', map_mul, map_pow, mul_one, div_pow]
    exact le_trans (le_of_eq (by field_simp)) le
  refine ⟨o.gauss (H 0) / v (constantCoeff g), fun m => ?_⟩
  have le : v (coeff m f) * v (constantCoeff g) ≤ o.gauss (H m) := by simpa [nm, H, hasse] using o.le_gauss (H m) 0
  rw [le_div_iff₀ (v.pos g0), nm, mul_right_comm]
  refine (mul_le_mul_of_nonneg_right le (by have := o.pos; positivity)).trans ?_
  rcases m with _ | m
  · simp
  have := mul_le_mul_of_nonneg_left (key (m + 1)) pos.le
  rw [nm, coeff_mk, if_neg m.succ_ne_zero, map_mul, map_pow, o.gauss_natCast, Nat.add_sub_cancel, mul_one] at this
  refine le_trans (le_of_eq ?_) this
  rw [mul_pow, mul_pow (ρ / _), div_pow]; field_simp; ring

end Field
end ShtukaTheory.Abelian.Radius
