import Gln.GaussianModel.TensorProducts.Polarisation.QuadraticErrorBoundsCost.Defs
import Gln.GaussianModel.TensorProducts.Base.Fibres

noncomputable section
namespace GaussianTensorProducts
open Grand.Limit Filter Real Finset

variable {I P ι J : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R a t Q : ι → ℝ} {u v B B' H K Y Y' L : ι → P → ℝ} {x y : ι → Cls P} {c : ι → ℂ}
  {G : ι → Set P}

namespace IsLinear

theorem congr (h : IsLinear R u) (e : ∀ i p, u i p = v i p) : IsLinear R v := funext₂ e ▸ h
theorem of_unit (m : ∀ i, u i ∈ units P) (b : BoundedSize R u) : IsLinear R u := ⟨b, _, _, .const 0, .const 0, by simpa⟩
protected theorem zero : IsLinear R fun _ (_ : P) => 0 := of_unit (fun _ => zero_mem _) NegligibleSize.zero.boundedSize
theorem fibre : IsLinear R fun _ (p : P) => z p := ⟨size_z, _, _, .const 1, .const 0, fun _ => by simp [← Pi.zero_def]⟩
theorem fibre' : IsLinear R fun _ (p : P) => z' p := ⟨size_z', _, _, .const 0, .const 1, fun _ => by simp [← Pi.zero_def]⟩

protected theorem add : IsLinear R u → IsLinear R v → IsLinear R fun i p => u i p + v i p
  | ⟨s, _, _, a, b, m⟩, ⟨s', _, _, a', b', m'⟩ => ⟨s.add s', _, _, a.add a', b.add b', fun i => by convert add_mem (m i) (m' i) using 1; ext; dsimp; ring⟩

theorem const_mul (h : IsLinear R u) (k : Bounded R a) : IsLinear R fun i p => a i * u i p :=
  let ⟨s, _, _, b, b', m⟩ := h; ⟨s.mul k, _, _, k.mul b, k.mul b', fun i => by convert (units P).smul_mem (a i) (m i) using 1; ext; dsimp; ring⟩

protected theorem neg (h : IsLinear R u) : IsLinear R fun i p => -u i p := (h.const_mul (.const (-1))).congr (by simp)
protected theorem sub (h : IsLinear R u) (k : IsLinear R v) : IsLinear R fun i p => u i p - v i p := (h.add k.neg).congr fun _ _ => (sub_eq_add_neg ..).symm

protected theorem sum {s : Finset J} {u : J → ι → P → ℝ} (h : ∀ j ∈ s, IsLinear R (u j)) : IsLinear R fun i p => ∑ j ∈ s, u j i p :=
  (sum_induction u (IsLinear R) (fun _ _ => .add) .zero h).congr (by simp)

protected theorem comp (e : J → ι) : IsLinear R u → IsLinear (fun k => R (e k)) fun k => u (e k)
  | ⟨s, _, _, a, b, m⟩ => ⟨s.comp e, _, _, a.comp e, b.comp e, fun _ => m _⟩

theorem exists_cl (h : IsLinear R u) : ∃ a b : ι → ℝ, Bounded R a ∧ Bounded R b ∧ ∀ i, cl (u i) = cl fun p => a i * z p + b i * z' p :=
  let ⟨_, a, b, x, y, m⟩ := h; ⟨a, b, x, y, fun i => by rw [← sub_eq_zero, ← cl_sub]; simpa only [sub_sub] using cl_unit (m i)⟩

theorem dominated (h : IsLinear R u) (b : Bounded R Q) (d : ∀ i, Dominates (fun p => Q i * Y i p) z ∧ Dominates (fun p => Q i * Y i p) z') :
    ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i, Dominates (fun p => Q i * Y i p) (u i) :=
  let ⟨_, a, a', x, y, m⟩ := h; ⟨_, (x.abs.add y.abs).mul b, fun i =>
    ((((d i).1.mul (le_refl |a i|)).add ((d i).2.mul (le_refl |a' i|))).add_unit (m i)).congr (fun _ => by ring) fun _ => by ring⟩

theorem exists_dominates (h : IsLinear R u) : ∃ Q : ι → ℝ, Bounded R Q ∧ (∀ i, 0 ≤ Q i) ∧ ∀ i, Dominates (fun p => Q i * (z p + z' p)) (u i) := by
  obtain ⟨Q, b, d⟩ := h.dominated (Y := fun _ p => z p + z' p) (.const 1) fun _ => by
    simpa using And.intro (convex_z.dominates.add_convex (convex_z' (P := P))) ((convex_z (P := P)).add_dominates convex_z'.dominates)
  exact ⟨_, b.big, fun _ => (big_pos _).le, fun i => (d i).mono (((convex_z.add convex_z').const_mul (sub_nonneg.2 (le_big (Q i)))).congr fun _ => sub_mul ..)⟩

theorem normed (h : IsLinear R u) : Normed R u :=
  let ⟨_, b, _, d⟩ := h.exists_dominates
  have s := ((fibre.add (fibre' (P := P))).const_mul b).size
  ((Normed.of_convex (fun i => (d i).1) (s.add h.size)).sub (.of_convex (fun i => (d i).convex) s)).congr (by simp)

end IsLinear

namespace Polar

theorem Sums.mono' {S T : Set (Cls P)} {k x} (h : Sums S k x) (s : 1 ≤ k → S ⊆ T) : Sums T k x := by
  induction h with
  | zero => exact .zero
  | of c m => exact .of c (s (le_max_left ..) m)
  | add p q a b => exact (a fun l => s (le_add_of_le_of_nonneg l q.nonneg)).add (b fun l => s (le_add_of_nonneg_of_le p.nonneg l))
  | le _ e a => exact (a fun l => s (l.trans e)).le e

theorem convex_of_mul {H : P → ℝ} {c : ℝ} (h : IsConvex fun p => c * H p) (z : 0 < c) : IsConvex H :=
  (h.const_mul (inv_pos.2 z).le).congr fun _ => inv_mul_cancel_left₀ z.ne' _

theorem Sums.enlarge {H B B' : P → ℝ} {k l x} (h : Sums (products (fun p => k * H p) B) k x) (e : k ≤ l) (b : ∀ p, B p ≤ B' p) :
    Sums (products (fun p => l * H p) B') k x := h.mono' fun o _ ⟨V, x, d, v, q⟩ =>
  ⟨V, x, d.mono (((convex_of_mul d.2.convex (one_pos.trans_le o)).const_mul (sub_nonneg.2 e)).congr fun _ => sub_mul ..), fun p => (v p).trans (b p), q⟩

namespace Kills

theorem of_cl (h : Kills R G B u) (e : ∀ i, cl (u i) = cl (v i)) : Kills R G B v := let ⟨Z, a, b, o⟩ := h; ⟨Z, a, fun i => (b i).trans (e i), o⟩
theorem congr (h : Kills R G B u) (e : ∀ i p, u i p = v i p) : Kills R G B v := funext₂ e ▸ h
theorem of_min (h : Normed R u) (o : Over R G fun i p => min |B i p| |u i p|) : Kills R G B u := ⟨u, h, fun _ => rfl, o⟩

theorem of_over (h : Normed R u) (o : Over R G u) : Kills R G B u :=
  of_min h (NegligibleOn.of_le o fun _ _ _ => (norm_of_nonneg (by positivity)).trans_le (min_le_right ..))

protected theorem zero : Kills R G B fun _ _ => 0 := of_over (.const .zero) (.of_zero fun _ _ _ => rfl)
theorem of_unit (m : ∀ i, u i ∈ units P) : Kills R G B u := Kills.zero.of_cl fun i => by simp [cl_unit (m i)]

protected theorem add : Kills R G B u → Kills R G B v → Kills R G B fun i p => u i p + v i p
  | ⟨Z, a, e, o⟩, ⟨Z', a', e', o'⟩ => ⟨_, a.add a', fun i => by rw [cl_add, cl_add, e, e'], (NegligibleOn.add o o').of_le fun i p _ => by
    rw [norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)]
    have := abs_add_le (Z i p) (Z' i p); have := abs_nonneg (B i p); have := abs_nonneg (Z i p); have := abs_nonneg (Z' i p)
    simp only [min_def]; split_ifs <;> linarith⟩

theorem const_mul (h : Kills R G B u) (b : Bounded R a) : Kills R G B fun i p => a i * u i p :=
  let ⟨Z, k, e, o⟩ := h; ⟨_, k.const_mul b, fun i => by rw [cl_mul, cl_mul, e], (NegligibleOn.mul o b.big).of_le fun i p _ => by
    refine (norm_of_nonneg (by positivity)).trans_le (le_trans ?_ (le_abs_self _))
    rw [mul_min_of_nonneg _ _ (big_pos _).le, abs_mul]
    exact min_le_min (le_mul_of_one_le_left (abs_nonneg _) (one_le_big _)) (by grw [abs_le_big (a i)])⟩

protected theorem neg (h : Kills R G B u) : Kills R G B fun i p => -u i p := (h.const_mul (.const (-1))).congr (by simp)
protected theorem sub (h : Kills R G B u) (k : Kills R G B v) : Kills R G B fun i p => u i p - v i p := (h.add k.neg).congr fun _ _ => (sub_eq_add_neg ..).symm

theorem mono (h : Kills R G B u) (l : Under R B' B) : Kills R G B' u := by
  obtain ⟨⟨Z, k, e, o⟩, Q, δ, q, d, l⟩ := And.intro h l
  refine ⟨Z, k, e, Under.isOver ⟨_, _, q.big, d.abs, fun i p => ?_⟩ o⟩
  have m := (majorant_pos p).le
  rw [abs_of_nonneg (a := min _ _) (by positivity), abs_of_nonneg (a := min _ _) (by positivity), mul_min_of_nonneg _ _ (big_pos _).le, ← min_add_add_right]
  exact min_le_min (by grw [l, ← le_big, ← le_abs_self (δ i)]) (le_add_of_le_of_nonneg (le_mul_of_one_le_left (abs_nonneg _) (one_le_big _)) (by positivity))

protected theorem comp (e : J → ι) : Kills R G B u → Kills (fun k => R (e k)) (fun k => G (e k)) (fun k => B (e k)) fun k => u (e k)
  | ⟨_, a, q, o⟩ => ⟨_, a.comp e, fun _ => q _, NegligibleOn.comp o e⟩

theorem of_linear (h : IsLinear R u) (k : Kills R G B fun _ => z) (k' : Kills R G B fun _ => z') : Kills R G B u :=
  let ⟨_, _, a, b, e⟩ := h.exists_cl; ((k.const_mul a).add (k'.const_mul b)).of_cl fun i => (e i).symm

theorem err (h : Kills R G B u) (k : Err R G B x) : IsNegligibleClass R fun i => cl (u i) * x i :=
  let ⟨_, a, e, o⟩ := h; (k.kill (.cl a .refl) o).congr fun i => by rw [e, mul_comm]

end Kills

namespace Admits

theorem congr (h : Admits R H x) (e : ∀ i, x i = y i) : Admits R H y := funext e ▸ h
theorem admits_of_isNegligibleClass (h : IsNegligibleClass R x) : Admits R H x := ⟨_, _, 0, .const 0, .zero, by simp, fun _ => .zero, by simpa⟩
protected theorem zero : Admits R H fun _ => 0 := admits_of_isNegligibleClass .zero
theorem near (h : Admits R H x) (k : IsNegligibleClass R fun i => y i - x i) : Admits R H y := let ⟨Q, L, x, q, l, z, s, e⟩ := h; ⟨Q, L, x, q, l, z, s, k.trans e⟩

protected theorem add : Admits R H x → Admits R H y → Admits R H fun i => x i + y i
  | ⟨_, _, _, q, l, z, s, e⟩, ⟨_, _, _, q', l', z', s', e'⟩ => ⟨_, _, _, q.add q', l.add l', fun i p => add_nonneg (z i p) (z' i p), fun i =>
    ((s i).enlarge (le_add_of_nonneg_right (s' i).nonneg) fun p => le_add_of_nonneg_right (z' i p)).add
      ((s' i).enlarge (le_add_of_nonneg_left (s i).nonneg) fun p => le_add_of_nonneg_left (z i p)), (e.add e').congr fun _ => by ring⟩

theorem of_sums (q : Bounded R Q) (pos : ∀ i, 0 < Q i) (b : Bounded R a) (l : IsLinear R L) (z : ∀ i p, 0 ≤ L i p)
    (s : ∀ i, Sums (products (fun p => Q i * H i p) (L i)) (a i) (x i)) : Admits R H x :=
  ⟨_, L, x, q.add b, l, z, fun i => ((s i).mono (T := products _ _) fun _ ⟨V, x, d, v⟩ =>
    ⟨V, x, d.mono (((convex_of_mul d.2.convex (pos i)).const_mul (s i).nonneg).congr fun _ => by ring), v⟩).le (le_add_of_nonneg_left (pos i).le), .of_eq (by simp)⟩

protected theorem smul (h : Admits R H x) (b : Bounded R c) : Admits R H fun i => c i • x i :=
  let ⟨_, L, _, q, l, z, s, e⟩ := h; ⟨_, L, _, b.norm.big.mul q, l, z, fun i =>
    ((s i).enlarge (le_mul_of_one_le_left (s i).nonneg (one_le_big ‖c i‖)) fun _ => le_rfl).smul (one_le_big _) (le_big ‖c i‖), (e.smul b).congr fun _ => smul_sub ..⟩

protected theorem neg (h : Admits R H x) : Admits R H fun i => -x i := (h.smul (.const (-1))).congr (by simp)
protected theorem sub (h : Admits R H x) (k : Admits R H y) : Admits R H fun i => x i - y i := (h.add k.neg).congr fun _ => (sub_eq_add_neg ..).symm

protected theorem sum {s : Finset J} {y : J → ι → Cls P} (h : ∀ j ∈ s, Admits R H (y j)) : Admits R H fun i => ∑ j ∈ s, y j i :=
  (sum_induction y (Admits R H) (fun _ _ => .add) .zero h).congr (by simp)

theorem scale (h : Admits R H x) (b : Bounded R Q) (pos : ∀ i, 0 < Q i) (k : ∀ i, IsConvex fun p => Q i * K i p - H i p) : Admits R K x := by
  obtain ⟨a, L, y, q, l, z, s, e⟩ := h
  exact (of_sums (H := K) (q.big.mul b) (fun i => mul_pos (big_pos _) (pos i)) q l z fun i => ((s i).enlarge (B' := L i) (le_big _) fun _ => le_rfl).mono <| by
    rintro _ ⟨V, x, d, v⟩; exact ⟨V, x, d.mono (((k i).const_mul (big_pos (a i)).le).congr fun _ => by ring), v⟩).near e

theorem mono (h : Admits R H x) (k : ∀ i, IsConvex fun p => K i p - H i p) : Admits R K x := h.scale (.const 1) (by simp) (by simpa)

end Admits

namespace Based

theorem congr (h : Based R H Y x) (e : ∀ i, x i = y i) : Based R H Y y := funext e ▸ h
protected theorem zero : Based R H Y fun _ => 0 := negl .zero
theorem near (h : Based R H Y x) (k : IsNegligibleClass R fun i => y i - x i) : Based R H Y y := (h.add (.negl k)).congr (by simp)

protected theorem smul (h : Based R H Y x) (b : Bounded R c) : Based R H Y fun i => c i • x i := by
  induction h with
  | negl h => exact negl (h.smul b)
  | mul q s d h => exact (mul q s d (h.smul b)).congr fun _ => mul_smul_comm ..
  | add _ _ h k => exact (h.add k).congr fun _ => (smul_add ..).symm

protected theorem neg (h : Based R H Y x) : Based R H Y fun i => -x i := (h.smul (.const (-1))).congr (by simp)
protected theorem sub (h : Based R H Y x) (k : Based R H Y y) : Based R H Y fun i => x i - y i := (h.add k.neg).congr fun _ => (sub_eq_add_neg ..).symm

protected theorem sum {s : Finset J} {y : J → ι → Cls P} (h : ∀ j ∈ s, Based R H Y (y j)) : Based R H Y fun i => ∑ j ∈ s, y j i :=
  (sum_induction y (Based R H Y) (fun _ _ => .add) .zero h).congr (by simp)

theorem scale (h : Based R H Y x) (b : Bounded R Q) (pos : ∀ i, 0 < Q i) (k : ∀ i, IsConvex fun p => Q i * K i p - H i p) : Based R K Y x := by
  induction h with
  | negl h => exact negl h
  | mul q s d h => exact mul q s d (h.scale b pos k)
  | add _ _ h k => exact h.add k

theorem mono (h : Based R H Y x) (k : ∀ i, IsConvex fun p => K i p - H i p) : Based R K Y x := h.scale (.const 1) (by simp) (by simpa)

theorem mono_base (h : Based R H Y x) (c : ∀ i, IsConvex (Y i)) (k : ∀ i, IsConvex fun p => Y' i p - Y i p) : Based R H Y' x := by
  induction h with
  | negl h => exact negl h
  | @mul Q _ _ q s d h =>
    exact mul q.big s (fun i => (d i).mono ((((c i).const_mul (sub_nonneg.2 (le_big (Q i)))).add ((k i).const_mul (big_pos (Q i)).le)).congr fun _ => by ring)) h
  | add _ _ h k => exact h.add k

theorem linear (l : IsLinear R u) (h : Admits R H x)
    (d : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i, Dominates (fun p => Q i * Y i p) z ∧ Dominates (fun p => Q i * Y i p) z') : Based R H Y fun i => cl (u i) * x i :=
  let ⟨_, b, d⟩ := d; let ⟨_, b, d⟩ := l.dominated b d; mul b l.size d h

end Based
end Polar
end GaussianTensorProducts
