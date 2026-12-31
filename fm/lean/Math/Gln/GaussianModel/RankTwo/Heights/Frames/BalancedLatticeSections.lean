import Gln.GaussianModel.RankTwo.Heights.Frames.Defs
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Product
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.BalancedLattices
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Rank

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Set
variable {K : Lin} [Tensor K] {P : Type} {v : Weight P} {m m' : P → ℝ} {θ θ' η η' μ μ' H r : ℝ} {T : Set Site} {R Γ : K.Sub Unit}

namespace Heights.Space
variable {N M : Space K P}

theorem Valid.hasLim (n : N.Valid) : HasLim N.kernel := .of_on n.countable n.kernel_on

protected theorem Valid.one : (1 : Space K P).Valid := by constructor <;> simp

protected theorem Valid.mul (n : N.Valid) (k : M.Valid) (d : Disjoint N.sites M.sites) : (N * M).Valid := by
  obtain ⟨⟨c, a, b, r, p⟩, c', a', b', r', p'⟩ := And.intro n k
  exact ⟨c.union c', Class.inf _ (On.inl a) (On.inr a'), fun z => Class.sup _ (On.inl (b z)) (On.inr (b' z)),
    fun z => (excess_inf_sup_of_on_compl₂ a (b z) (On.compl a' d) (On.compl (b' z) d)).trans (by simp [r, r']), mul_pos p p'⟩

theorem isConst_const (c : T.Countable) (o : On T Γ) (p : 0 < rk Γ) : (const T Γ : Space K P).IsConst := ⟨by constructor <;> simp [*], rfl⟩

@[simp] theorem samp_one_eq_one : (1 : Space K P).toSample₂ = 1 := rfl

theorem toSample_mul (n : N.Valid) (k : M.Valid) (d : Disjoint N.sites M.sites) : (N * M).toSample₂ = N.toSample₂ * M.toSample₂ :=
  have := n.hasLim; have := k.hasLim; (sampled_mul_of_disjoint d n.source_on n.kernel_on k.source_on k.kernel_on).symm

theorem Valid.rank_toSample (n : N.Valid) : N.toSample₂.rank = fun _ => N.rank := by have := n.hasLim; ext z; simp [toSample₂, n.rank_eq]

theorem Valid.hasRank (n : N.Valid) (v : Weight P) : N.toSample₂.HasRank v N.rank := .of_forall (congrFun n.rank_toSample)

theorem exists_off {X : Samp K P} (h : ∀ z, X.rank z = r) (p : 0 < r) (c : T.Countable) :
    ∃ N : Space K P, N.Valid ∧ Disjoint T N.sites ∧ N.rank = r ∧ N.toSample₂ = X := by
  obtain ⟨N, A, U, u, d, n, a, -, rfl⟩ := X.exists_off c
  have := HasLim.of_on u a
  exact ⟨⟨U, N, A, r⟩, ⟨u, n, a, by simpa using h, p⟩, d, rfl, rfl⟩

variable [ValuedField K] {X Y J : K.Mod Unit}

theorem Valid.lies (n : N.Valid) : Lies N.sites N.lat := lies_lat.2 n.source_on

theorem lat_mul (n : N.Valid) (k : M.Valid) (d : Disjoint N.sites M.sites) : (N * M).lat = N.lat * M.lat :=
  (lat_mul_lat (by sites [n.source_on, k.source_on])).symm

theorem mul_le_lat (n : N.Valid) (k : M.Valid) (d : Disjoint N.sites M.sites) (i : X ≤ N.lat) (j : Y ≤ M.lat) (x : Lies N.sites X) (y : Lies M.sites Y) :
    X * Y ≤ (N * M).lat := by
  have := n.lies; have := k.lies
  rw [lat_mul n k d]; exact mul_le_mul_of_apart i j

namespace Valid
variable (n : N.Valid) (v : Weight P)
include n

theorem lenShare_eq (m X) : v.lenShare (N.vanish m) X = N.rank * N.share v m X := (mul_div_cancel₀ _ n.rank_pos.ne').symm

theorem share_nonneg (m X) (w : X ≲ N.lat := by within) (b : Bdd m := by fun_prop) : 0 ≤ N.share v m X :=
  div_nonneg (v.lenShare_nonneg _ _ (.vanish b w)) n.rank_pos.le

theorem share_mono (i : X ≤ Y) (h : ∀ z, m z ≤ m' z) (w : Y ≲ N.lat := by within) (b : Bdd m' := by fun_prop) : N.share v m X ≤ N.share v m' Y :=
  div_le_div_of_nonneg_right (v.lenShare_vanish_mono i h) n.rank_pos.le

theorem share_sup_le (m X Y) (w : X ⊔ Y ≲ N.lat := by within) (b : Bdd m := by fun_prop) : N.share v m (X ⊔ Y) ≤ N.share v m X + N.share v m Y := by
  simp only [share, ← add_div]; exact div_le_div_of_nonneg_right (v.lenShare_sup_le _ _ _ (.vanish b w)) n.rank_pos.le

theorem share_self (h : ∀ z, 0 ≤ m z) : N.share v m N.lat = v m := by
  rw [share, v.lenShare_vanish_self _ _ h]; simp [n.rank_eq, n.rank_pos.ne']

theorem share_le (i : X ≤ N.lat) (h : ∀ z, 0 ≤ m z) (b : Bdd m := by fun_prop) : N.share v m X ≤ v m :=
  (n.share_mono v i fun _ => le_rfl).trans_eq (n.share_self v h)

theorem lenShare_quot (i : X ≤ Y) (m) (w : Y ≲ N.lat := by within) (b : Bdd m := by fun_prop) :
    v.lenShare (fun z => N.vanish m z ⊔ X) Y = N.rank * (N.share v m Y - N.share v m X) := by
  rw [v.lenShare_quot i _ (.vanish b w), n.lenShare_eq, n.lenShare_eq, mul_sub]

theorem share_rel_le (R) (h : ∀ z, m z ≤ H) (p : 0 ≤ H := by positivity) (b : Bdd m := by fun_prop) :
    N.share v m (N.lat ⊓ sub R ⊔ twist H N.lat) ≤ H * (v.share N.kernel R / N.rank) := by
  rw [share, v.lenShare_sup_of_le fun z => twist_le_vanish (h z), ← mul_div_assoc]
  have := n.rank_pos
  gcongr
  refine (v.lenShare_vanish_le inf_le_left _ h).trans ?_
  gcongr; exact span_le_iff.2 inf_le_right

end Valid

theorem share_mul_left (n : N.Valid) (k : M.Valid) (d : Disjoint N.sites M.sites) (v m) (x : Lies N.sitesᶜ X) (w : X ≲ M.lat := by within) :
    (N * M).share v m (N.lat * X) = M.share v m X := by
  have := v.lenShare_smul_vanish (S := N.sitesᶜ) (A' := N.kernel) (fun z => On.compl (k.kernel_on z) d) (by simpa using n.kernel_on) N.lat M.lat X m
    (by within) w (by sites [k.lies]) x (by simpa using n.source_on)
  simp only [← mul_eq_smul, ← lat_mul n k d, span_lat, n.rank_eq, Weight.const_mul, Lin.Sub.pow_unit, sup_comm (M.kernel _)] at this
  exact (congrArg (· / _) this).trans (mul_div_mul_left _ _ n.rank_pos.ne')

theorem share_mul_right (n : N.Valid) (k : M.Valid) (d : Disjoint N.sites M.sites) (v m) (x : Lies M.sitesᶜ X) (w : X ≲ N.lat := by within) :
    (N * M).share v m (X * M.lat) = N.share v m X := by rw [mul_comm N, mul_comm X, share_mul_left k n d.symm v m x]

end Heights.Space

variable [ValuedField K]

namespace Samp
variable {X Y : Samp K P}

theorem balancedAt_samp_iff_balanced {N : K.Sub Unit} {A : P → K.Sub Unit} [HasLim A] : (sampledSystem₂ N A).BalancedAt v θ η μ ↔ v.Balanced θ η μ (lat N) A := by
  simp [BalancedAt, Weight.Balanced]

namespace BalancedAt
variable (h : X.BalancedAt v θ η μ)
include h

theorem mono (o : θ ≤ θ') (e : η ≤ η') (p : 0 < θ := by positivity) (l : 0 ≤ μ := by positivity) : X.BalancedAt v θ' η' μ := by
  induction X using ind; exact balancedAt_samp_iff_balanced.2 ((balancedAt_samp_iff_balanced.1 h).mono o e)

theorem of_le (k : μ' ≤ μ) (p : 0 < θ := by positivity) (l : 0 < μ' := by positivity) : X.BalancedAt v θ η μ' := by
  have q := l.trans_le k
  have := v.mul_lenHull_le μ (lat X.source) (vanish (lat X.source) X.kernel fun _ => θ) ((div_le_one q).2 k)
  rw [div_mul_cancel₀ _ q.ne'] at this
  calc _ = μ' / μ * ((1 - η) * (μ * v X.rank)) := by field_simp
    _ ≤ μ' / μ * X.hullAt v θ μ := by gcongr; exact h
    _ ≤ _ := by simp only [hullAt, Weight.hullAt, ← mul_div_assoc]; gcongr

theorem raise {τ} (k : (1 - τ) * μ' ≤ μ) (t : 0 ≤ τ := by positivity) (e : 0 ≤ η := by positivity) (p : 0 < θ := by positivity)
    (l : 0 ≤ μ := by positivity) (l' : 0 < μ' := by positivity) : X.BalancedAt v θ (η + τ) μ' := by
  obtain o | o := le_total μ' μ
  · exact (h.of_le o).mono le_rfl (by linarith)
  · refine le_trans (le_trans ?_ h) (X.hullAt_mono v le_rfl o)
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (v.nonneg fun _ => exc_nonneg ..)

protected theorem mul (k : Y.HasRank v r) (p : 0 < θ := by positivity) (l : 0 ≤ μ := by positivity) (q : 0 ≤ r := by positivity) : (X * Y).BalancedAt v θ η μ := by
  obtain ⟨N, A, N', A', _, _, S, -, n, a, n', a', rfl, rfl⟩ := exists_pair X Y
  have := (balancedAt_samp_iff_balanced.1 h).smul (N := lat N') a a' (by simpa using hasRank_iff.1 k) (p := q)
  rw [sampledSystem_mul n a n' a', balancedAt_samp_iff_balanced]
  simpa [lat_mul_lat (Q := N') (Q' := N), inf_comm] using this

end BalancedAt

theorem _root_.RankTwoForms.Weight.hullAt_le_add_dist (v : Weight P) (θ μ : ℝ) (N : K.Sub Unit) (A B : P → K.Sub Unit) (p : 0 < θ := by positivity) (l : 0 ≤ μ := by positivity) :
    v.hullAt θ μ (lat N) A ≤ v.hullAt θ μ (lat N) B + μ * v fun z => dist (A z) (B z) := by
  have k : (v fun z => len (lat N ⊓ vanish (lat N) B (fun _ => θ) z) (vanish (lat N) A (fun _ => θ) z)) ≤ θ * v fun z => dist (A z) (B z) := by
    rw [← v.const_mul]
    refine v.mono (fun z => ?_) (bdd_len_of_le (M := lat N) (fun _ => inf_le_left) _)
    rw [vanish_apply _ B, inf_comm, sup_inf_assoc_of_le _ (twist_le _ p.le), sup_comm, len_sup_of_le (by simp)]
    refine (len_le_of_sub_le p.le ((twist_le_twist le_rfl inf_le_right).trans le_sup_left) le_sup_right).trans ?_
    gcongr
    exact le_trans (by gcongr; exact span_le_iff.2 inf_le_left) (dist_comm (B z) _ ▸ excess_le_dist₂ (B z) (A z))
  refine le_of_mul_le_mul_left ?_ p
  rw [mul_add, v.mul_hullAt θ, v.mul_hullAt θ]
  linarith [v.lenHull_le_add_kernel μ (lat N) (vanish (lat N) A fun _ => θ) (vanish (lat N) B fun _ => θ), mul_le_mul_of_nonneg_left k l]

def Close (X : Samp K P) (v : Weight P) (Y : Samp K P) : Prop :=
  ∃ (N A B : _) (_ : HasLim A) (_ : HasLim B), sampledSystem₂ N A = X ∧ sampledSystem₂ N B = Y ∧ (v fun z => dist (A z) (B z)) = 0

namespace Close
variable (h : X.Close v Y)
include h

protected theorem symm : Y.Close v X := let ⟨N, A, B, a, b, x, y, d⟩ := h; ⟨N, B, A, b, a, y, x, by simpa only [dist_comm]⟩

protected theorem mul (Z : Samp K P) : (X * Z).Close v (Y * Z) := by
  obtain ⟨N, A, B, _, b, rfl, rfl, e⟩ := h
  obtain ⟨⟨S, s, n, a⟩, T, t, b⟩ := And.intro (exists_common_sites N A) b.out
  obtain ⟨M, C, U, u, d, m, c, -, rfl⟩ := Z.exists_off (s.union t)
  have := HasLim.of_on u c
  rw [sampled_mul_of_disjoint d (On.inl n) (fun z => On.inl (a z)) m c, sampled_mul_of_disjoint d (On.inl n) (fun z => On.inr (b z)) m c]
  exact ⟨_, _, _, inferInstance, inferInstance, rfl, rfl,
    le_antisymm (e ▸ v.mono fun z => by simpa using dist_sup_sup (A z) (C z) (B z) (C z)) (v.nonneg fun _ => dist_nonneg)⟩

theorem mul_left (Z : Samp K P) : (Z * X).Close v (Z * Y) := by simpa only [mul_comm Z] using h.mul Z

theorem balancedAt (b : X.BalancedAt v θ η μ) (p : 0 < θ := by positivity) (l : 0 ≤ μ := by positivity) : Y.BalancedAt v θ η μ := by
  obtain ⟨N, A, B, _, _, rfl, rfl, e⟩ := h
  have r : v.share B N = v.share A N := by
    rw [← sub_eq_zero, ← abs_nonpos_iff, Weight.share, Weight.share, ← v.map_sub, ← e]
    refine v.abs_le.trans (v.mono fun z => abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [excess_triangle₄ N (A z) (B z), excess_triangle₄ N (B z) (A z), excess_le_dist₂ (A z) (B z), excess_le_dist₂ (B z) (A z), dist_comm (A z) (B z)]
  rw [balancedAt_samp_iff_balanced, Weight.Balanced, span_lat] at b ⊢
  exact r ▸ b.trans (by simpa [e] using v.hullAt_le_add_dist θ μ N A B)

end Close
end Samp

namespace Heights.Space.Valid
variable {N : Space K P} (n : N.Valid) [v.IsMean] {J X : K.Mod Unit}
include n

theorem mean_share : v.share N.kernel N.source = N.rank := by simp [Weight.share, n.rank_eq]

theorem balancedAt_iff (p : 0 < θ := by positivity) :
    N.toSample₂.BalancedAt v θ η μ ↔ v.lengthDeficit μ N.lat (N.vanish fun _ => θ) ≤ θ * η * μ * N.rank := by
  have := n.hasLim
  rw [toSample₂, Samp.balancedAt_samp_iff_balanced, Weight.balanced_iff p, ← v.mul_deficitAt θ, span_lat, n.mean_share, mul_assoc, mul_assoc, mul_le_mul_iff_right₀ p]

theorem lengthDeficit_le (h : N.toSample₂.BalancedAt v H η μ) (k : ∀ z, m z ≤ H) (p : 0 < H := by positivity) (l : 0 ≤ μ := by positivity) :
    v.lengthDeficit μ N.lat (N.vanish m) ≤ H * η * μ * N.rank :=
  (v.lengthDeficit_mono le_rfl fun z => vanish_le_vanish (k z)).trans ((n.balancedAt_iff p).1 h)

theorem le_len (h : N.toSample₂.BalancedAt v H η μ) (k : ∀ z, m z ∈ Icc 0 H) (i : J ≤ N.lat) (w : N.lat ≲ J := by within)
    (p : 0 < H := by positivity) (l : 0 ≤ μ := by positivity) : μ * N.rank * (v m - N.share v m J - H * η) ≤ len N.lat J := by
  have b := Bdd.of_mem k
  have := v.mul_lenShare_quot_le μ N.lat J (N.vanish m)
  rw [n.lenShare_quot v i m, n.share_self v fun z => (k z).1] at this
  linarith [n.lengthDeficit_le h fun z => (k z).2]

theorem balancedAt_of_le_len (h : ∀ J ≤ N.lat, Lies N.sites J → twist θ N.lat ≤ J → μ * N.rank * (θ - N.share v (fun _ => θ) J - θ * η) ≤ len N.lat J)
    (p : 0 < θ := by positivity) (l : 0 ≤ μ := by positivity) : N.toSample₂.BalancedAt v θ η μ := by
  have k := v.isLenMinimiser μ N.lat (N.vanish fun _ => θ)
  have := h _ k.le (v.lies_lenMinimiser μ n.countable n.lies fun z => Lies.vanish n.lies (n.kernel_on z)) k.twist_le
  rw [n.balancedAt_iff, k.lengthDeficit_eq, n.lenShare_quot v k.le fun _ => θ, n.share_self v fun _ => p.le]
  simp; linarith

theorem len_le (h : N.toSample₂.BalancedAt v H η μ) (k : ∀ z, m z ∈ Icc 0 H) (i : J ≤ N.lat) (x : X ≤ N.lat) (w : N.lat ≲ J := by within)
    (p : 0 < H := by positivity) (l : 0 ≤ μ := by positivity) :
    len X J ≤ len N.lat J + μ * N.rank * (N.share v m X + N.share v m J + H * η - v m) := by
  have b := Bdd.of_mem k
  have := mul_le_mul_of_nonneg_left (n.share_sup_le v m X J) (mul_nonneg l n.rank_pos.le)
  linarith [n.le_len h k (sup_le x i), len_eq_of_le_left x J]

end RankTwoForms.Heights.Space.Valid
